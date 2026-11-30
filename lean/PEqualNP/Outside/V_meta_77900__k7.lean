import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

-- Gate elimination and input relabeling: adapted from odinfree (open-goat/pequalnp-proofs PR 73804) via foudress
-- (PR 74916), Apache License 2.0.
namespace PEqualNP.Outside.V_meta_77900__k7
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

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

end PEqualNP.Outside.V_meta_77900__k7

namespace PEqualNP.Outside.V_meta_77900__k7
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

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

end PEqualNP.Outside.V_meta_77900__k7

namespace PEqualNP.Outside.V_meta_77900__k7
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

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

end PEqualNP.Outside.V_meta_77900__k7


namespace PEqualNP.Outside.V_meta_77900__k7
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

open PEqualNP.CircuitLowerBounds

-- Two-gate elimination (koolkao, 29 Nov): if f reads its last input and both restrictions are nonconstant, a circuit
-- of size s + 2 for f yields a circuit of size s for one of the two restrictions.

def Drops (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : Prop :=
  (simplify g.op (n + acc.2.length) (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1 = none

theorem elim_append (n : ℕ) (A B : List Gate) (acc : List Stat × List Gate) :
    elim n (A ++ B) acc = elim n B (elim n A acc) := by
  simp [elim, List.foldl_append]

theorem elim_len1 (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).1.length = acc.1.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, ih]; simp [elimStep]; omega

theorem elim_split (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) (p : ℕ) (hp : p < gs.length) :
    elim n gs acc = elim n (gs.drop (p + 1)) (elimStep n (elim n (gs.take p) acc) gs[p]) := by
  conv_lhs => rw [← List.take_append_drop p gs, List.drop_eq_getElem_cons hp]
  rw [elim_append]; rfl

theorem elim_take_succ (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) (p : ℕ) (hp : p < gs.length) :
    elim n (gs.take (p + 1)) acc = elimStep n (elim n (gs.take p) acc) gs[p] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hp, elim_append]; rfl

theorem elimStep_len_drop (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (h : Drops n acc g) :
    (elimStep n acc g).2.length = acc.2.length := by
  unfold Drops at h
  simp only [elimStep, List.length_append, h]; simp

theorem elim_len_one (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) (p : ℕ) (hp : p < gs.length)
    (hd : Drops n (elim n (gs.take p) acc) gs[p]) :
    (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  rw [elim_split n gs acc p hp]
  have h1 := elim_len n (gs.take p) acc
  have h2 := elimStep_len_drop n _ _ hd
  have h3 := elim_len n (gs.drop (p + 1)) (elimStep n (elim n (gs.take p) acc) gs[p])
  simp only [List.length_take, List.length_drop] at h1 h3
  omega

theorem elim_len_two (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) (p q : ℕ) (hpq : p < q)
    (hq : q < gs.length)
    (hdp : Drops n (elim n (gs.take p) acc) (gs[p]'(by omega)))
    (hdq : Drops n (elim n (gs.take q) acc) gs[q]) :
    (elim n gs acc).2.length + 2 ≤ acc.2.length + gs.length := by
  rw [elim_split n gs acc q hq]
  have h1 := elim_len_one n (gs.take q) acc p (by simp; omega)
    (by rw [List.take_take, Nat.min_eq_left (by omega), List.getElem_take]; exact hdp)
  have h2 := elimStep_len_drop n _ _ hdq
  have h3 := elim_len n (gs.drop (q + 1)) (elimStep n (elim n (gs.take q) acc) gs[q])
  simp only [List.length_take, List.length_drop] at h1 h3
  have : min q gs.length = q := Nat.min_eq_left (by omega)
  omega

def ctrl (op : GateOp) : Bool :=
  match op with
  | GateOp.or => true
  | _ => false

theorem simplify_const (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : Stat.const (ctrl op) ∈ ins) :
    ∃ c, (simplify op m ins).2 = Stat.const c := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd, ctrl]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr, ctrl]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot, ctrl]

theorem supp_noread2 (n p : ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ q (g : Gate), gs[q]? = some g → (n ∈ g.inputs ∨ n + 1 + p ∈ g.inputs) → L.length + q = n + 1 + p) →
    (∀ j : ℕ, j ≠ n → j ≠ n + 1 + p → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ≠ n → j ≠ n + 1 + p → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g])
      (fun q g' hg' hr => by have := hno (q + 1) g' (by simpa using hg') hr; simp; omega)
    intro j hj1 hj2
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      have hn : a ≠ n := fun e => by
        have := hno 0 g rfl (Or.inl (e ▸ ha)); omega
      have hp : a ≠ n + 1 + p := fun e => by
        have := hno 0 g rfl (Or.inr (e ▸ ha)); omega
      exact h a hn hp hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj1 hj2

def Rd (gs : List Gate) (q a : ℕ) : Prop := ∃ g, gs[q]? = some g ∧ a ∈ g.inputs

theorem gate_elim2 (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc0 : ∃ y y' : Fin n → Bool, f (Fin.snoc y false) ≠ f (Fin.snoc y' false))
    (hnc1 : ∃ y y' : Fin n → Bool, f (Fin.snoc y true) ≠ f (Fin.snoc y' true))
    (h : HasCircuitSize (n + 1) f (s + 2)) :
    HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y false)) s ∨
      HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y true)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s + 2 := hsz
  set gs := C.gates.map normGate with hgs
  have hl : gs.length = C.gates.length := by simp [hgs]
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  have hnc : ∀ b : Bool, ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b) := by
    intro b; cases b
    · exact hnc0
    · exact hnc1
  have hval : ∀ (b : Bool) (y : Fin n → Bool),
      ((elim n gs (initStats n b, [])).1.getD C.output (Stat.const false)).val
        (wiresFrom (elim n gs (initStats n b, [])).2 (List.ofFn y)) = f (Fin.snoc y b) := by
    intro b y
    have hinv : Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool)))
        (elim n gs (initStats n b, [])) := by
      rw [ofFn_snoc]
      exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
    rw [((hinv).2 C.output).2, hevg]
  have outc : ∀ (b c : Bool), (elim n gs (initStats n b, [])).1.getD C.output (Stat.const false) ≠ Stat.const c := by
    intro b c hst
    obtain ⟨y, y', hne⟩ := hnc b
    apply hne
    rw [← hval b y, ← hval b y', hst]; rfl
  have fin : ∀ b : Bool, (elim n gs (initStats n b, [])).2.length ≤ s →
      HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s := by
    intro b hlen
    cases hst : (elim n gs (initStats n b, [])).1.getD C.output (Stat.const false) with
    | const c => exact absurd hst (outc b c)
    | wire j =>
      refine ⟨⟨(elim n gs (initStats n b, [])).2, j⟩, elim_ok n gs _ (by simp), hlen, ?_⟩
      intro y
      have := hval b y
      rw [hst] at this
      exact this
  have pick : ∀ b : Bool, (elim n gs (initStats n b, [])).2.length ≤ s →
      HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y false)) s ∨
        HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y true)) s := by
    intro b hb; cases b
    · exact Or.inl (fin false hb)
    · exact Or.inr (fin true hb)
  -- stat facts
  have len0 : ∀ b : Bool, (initStats n b).length = n + 1 := by intro b; simp [initStats]
  have statN : ∀ (b : Bool) (A : List Gate), (elim n A (initStats n b, [])).1.getD n (Stat.const false) = Stat.const b := by
    intro b A
    rw [elim_getD n n _ A _ (by simp [initStats])]
    exact getD_snoc_len _ _ _ _ (by simp)
  have dropN : ∀ (b : Bool) (q : ℕ) (hq : q < gs.length), n ∈ (gs[q]).inputs →
      Drops n (elim n (gs.take q) (initStats n b, [])) gs[q] := by
    intro b q hq hr
    have hk := hnok _ (List.getElem_mem hq)
    apply simplify_count _ _ _ hk.1.1 (by simpa using hk.1.2) (fun e => by simpa using hk.2 e)
    exact ⟨b, List.mem_map.2 ⟨n, hr, statN b _⟩⟩
  have rdE : ∀ q a, Rd gs q a → ∃ hq : q < gs.length, a ∈ (gs[q]).inputs := by
    intro q a ⟨g, hg, ha⟩
    obtain ⟨hq, he⟩ := List.getElem?_eq_some_iff.1 hg
    exact ⟨hq, he ▸ ha⟩
  have rdI : ∀ q a (hq : q < gs.length), a ∈ (gs[q]).inputs → Rd gs q a :=
    fun q a hq ha => ⟨gs[q], List.getElem?_eq_getElem hq, ha⟩
  have hfin : ∀ b : Bool, (elim n gs (initStats n b, [])).2.length + 2 ≤ gs.length →
      HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y false)) s ∨
        HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y true)) s :=
    fun b hb => pick b (by omega)
  by_cases two : ∃ p q, p < q ∧ Rd gs p n ∧ Rd gs q n
  · obtain ⟨p, q, hpq, hp, hq⟩ := two
    obtain ⟨hp', hpr⟩ := rdE p n hp
    obtain ⟨hq', hqr⟩ := rdE q n hq
    apply hfin false
    have := elim_len_two n gs (initStats n false, []) p q hpq hq' (dropN false p hp' hpr) (dropN false q hq' hqr)
    simpa using this
  by_cases one : ∃ p, Rd gs p n
  · obtain ⟨p, hp⟩ := one
    obtain ⟨hp', hpr⟩ := rdE p n hp
    have uniq : ∀ q, Rd gs q n → q = p := by
      intro q hq
      rcases Nat.lt_trichotomy p q with h1 | h1 | h1
      · exact absurd ⟨p, q, h1, hp, hq⟩ two
      · exact h1.symm
      · exact absurd ⟨q, p, h1, hq, hp⟩ two
    set b := ctrl (gs[p]).op with hb
    have hk := hnok _ (List.getElem_mem hp')
    -- the stat of gate p is constant
    have gconst : ∃ c, (elim n (gs.take (p + 1)) (initStats n b, [])).1.getD (n + 1 + p) (Stat.const false)
        = Stat.const c := by
      rw [elim_take_succ n gs _ p hp']
      have hlen1 := elim_len1 n (gs.take p) (initStats n b, [])
      rw [len0, List.length_take, Nat.min_eq_left (by omega)] at hlen1
      simp only [elimStep]
      rw [getD_snoc_len _ _ _ _ hlen1]
      apply simplify_const _ _ _ hk.1.1 (by simpa using hk.1.2) (fun e => by simpa using hk.2 e)
      exact List.mem_map.2 ⟨n, hpr, statN b _⟩
    obtain ⟨c0, hc0⟩ := gconst
    have finalG : (elim n gs (initStats n b, [])).1.getD (n + 1 + p) (Stat.const false) = Stat.const c0 := by
      have e : gs = gs.take (p + 1) ++ gs.drop (p + 1) := (List.take_append_drop _ _).symm
      rw [e, elim_append, elim_getD]
      · exact hc0
      · rw [elim_len1, len0, List.length_take, Nat.min_eq_left (by omega)]; omega
    by_cases r : ∃ q, q ≠ p ∧ Rd gs q (n + 1 + p)
    · obtain ⟨q, hqp, hq⟩ := r
      obtain ⟨hq', hqr⟩ := rdE q _ hq
      have dq : Drops n (elim n (gs.take q) (initStats n b, [])) gs[q] := by
        have hkq := hnok _ (List.getElem_mem hq')
        apply simplify_count _ _ _ hkq.1.1 (by simpa using hkq.1.2) (fun e => by simpa using hkq.2 e)
        rcases Nat.lt_or_gt_of_ne hqp with h1 | h1
        · refine ⟨false, List.mem_map.2 ⟨n + 1 + p, hqr, ?_⟩⟩
          apply List.getD_eq_default
          rw [elim_len1, len0, List.length_take, Nat.min_eq_left (by omega)]; omega
        · refine ⟨c0, List.mem_map.2 ⟨n + 1 + p, hqr, ?_⟩⟩
          have e : gs.take q = gs.take (p + 1) ++ (gs.take q).drop (p + 1) := by
            conv_lhs => rw [← List.take_append_drop (p + 1) (gs.take q)]
            rw [List.take_take, Nat.min_eq_left (by omega)]
          rw [e, elim_append, elim_getD]
          · exact hc0
          · rw [elim_len1, len0, List.length_take, Nat.min_eq_left (by omega)]; omega
      apply hfin b
      rcases Nat.lt_or_gt_of_ne hqp with h1 | h1
      · have := elim_len_two n gs (initStats n b, []) q p h1 hp' dq (dropN b p hp' hpr)
        simpa using this
      · have := elim_len_two n gs (initStats n b, []) p q h1 hq' (dropN b p hp' hpr) dq
        simpa using this
    · exfalso
      push Not at r
      have hout1 : C.output ≠ n + 1 + p := fun e => outc b c0 (e ▸ finalG)
      have hout2 : C.output ≠ n := fun e => outc b b (e ▸ statN b gs)
      obtain ⟨x, hx⟩ := hdep
      apply hx
      have hns := supp_noread2 n p gs (inputSupps (n + 1))
        (by
          intro q g hg hrd
          have hq : q = p := by
            rcases hrd with hrd | hrd
            · exact uniq q ⟨g, hg, hrd⟩
            · by_contra hne; exact r q hne ⟨g, hg, hrd⟩
          simp [inputSupps]; omega)
        (by
          intro j hj1 _
          exact inputSupps_noread n j hj1) C.output hout2 hout1
      have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
        (agree_inputs _ _)).2.2 C.output (by
          intro k hk
          have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
          simp [Function.update_of_ne this])
      rw [← hevg, ← hevg]
      exact hag
  · exfalso
    push Not at one
    have hread : ∀ g ∈ gs, n ∉ g.inputs := by
      intro g hg hn
      obtain ⟨q, hq, he⟩ := List.getElem_of_mem hg
      exact one q (rdI q n hq (he ▸ hn))
    have hout : C.output ≠ n := fun e => outc false false (e ▸ statN false gs)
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

end PEqualNP.Outside.V_meta_77900__k7

namespace PEqualNP.Outside.V_meta_77900__k7
open PEqualNP.MetaComplexity

theorem mono {m : ℕ} {f : (Fin m → Bool) → Bool} {t t' : ℕ} (h : HasCircuitSize m f t) (ht : t ≤ t') :
    HasCircuitSize m f t' := by
  obtain ⟨C, hf, hs, he⟩ := h
  exact ⟨C, hf, le_trans hs ht, he⟩

end PEqualNP.Outside.V_meta_77900__k7

namespace PEqualNP.Outside.V_meta_77900__k7.PermInputs
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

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

end PEqualNP.Outside.V_meta_77900__k7.PermInputs

namespace PEqualNP.Outside.V_meta_77900__k7

open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def fw (c : List Nat) : Nat := List.foldl (fun a x => Nat.lor (Nat.shiftLeft a 64) x) 0 c

def g0 (x : Fin 5 → Bool) : Bool := (56098815 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def B0rows : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31]

def B0F : List (List ℕ) := enc2 5 4 (rowFun 5 g0) B0rows

set_option maxRecDepth 100000 in
def B0cK_0 : List (List Nat) := [
[0x1000000022021000,0x2001f0000000000,0x0,0x0,0x1e0000000000000,0x0,0x1d01c000,0x1b0000,0x1a00000000001900,0x18,0x170000000000,0x1600000001501,0x4013000012000011,0x1000f00e00d00c0,0xb00a00900800700,0x6005004003002001],
[0x103c03b00000003a,0x390000380,0x3700000000000003,0x6035000000000000,0x0,0x3400000003300,0x32000031000,0x3002f02e0,0x2d00000,0x2c00000002b000,0x2a0000290,0x2802702602500000,0x0,0x0,0x0,0x24023000],
[0x1067066000000065,0x640000,0x6300006206100006,0x5f05e000000000,0x5d0,0x5c00005b00000005,0xa000059058000000,0x570560000000,0x5500005405305205,0x105004f04e00004d,0x4c04b04a0490000,0x4804704604500,0x44043,0x420,0x4100000000004000,0x3f03e03d],
[0x100007b00007a079,0x780770760000000,0x0,0x0,0x0,0x0,0x75,0x740000000000730,0x7207107006f06,0xe000000000000000,0x6d0000000000,0x0,0x6c00006b06a,0x690000680000000,0x0,0x0],
[0x10000000000a1000,0xa009f09e0,0x9d09c09b00000000,0x9a000000000099,0x980970,0x0,0x96000000095000,0x0,0x9409300000000000,0x92000091090000,0x8f08e0,0x8d08c08b00000008,0xa089088087086085,0x840000830820,0x8100000008000,0x7f07e00007d07c],
[0x10000000000c50c4,0xc30c20c10c00bf0,0xbe0000b,0xd0000000bc0bb000,0xba0b90b80,0xb700000000,0xb6000000000,0xb50000b40,0xb30b20b10b,0xaf0ae0000ad0ac,0xab0aa0a90a80a70,0xa600,0xa5000000000000,0x0,0xa400000000,0xa30a2000000000],
[0x1000000000000000,0xd00000,0x0,0xcf0ce0cd,0xcc0000000000,0x0,0x0,0x0,0x0,0xcb0000000ca000,0x0,0x0,0xc9,0x0,0xc800,0xc70000c6000000],
[0x10000000000f40f3,0xf20000f10f00000,0xef0ee0e,0xd000000000000000,0xec0eb0ea0e90,0xe80e70e60e50000e,0x40000e30e20e10e0,0xdf0000000000000,0xde0dd0dc0db0d,0xa0000d90000d8000,0xd70d60d50d40d30,0xd20d100000000000,0x0,0x0,0x0,0x0],
[0x100000010c000000,0x10b0,0x0,0x10a109000,0x0,0x0,0x108000000,0x1070001061051041,0x310210100000000,0x1000000000ff000,0x0,0xfe0fd0fc00000000,0xfb0fa,0xf90f80f70000,0xf600,0xf5000000000000],
[0x1000135134000000,0x0,0x13300013213113,0x12f00000012e000,0x12d00012c0,0x12b00000000,0x12a000,0x1291281270000000,0x12600000012,0x5000124123122121,0x1200,0x11f00011e11d11,0xc11b11a119118117,0x1160001150001141,0x1311211111010f10,0xe00000000000010d],
[0x1145000144000000,0x0,0x14300014214,0x1000140000000000,0x13f0000,0x0,0x0,0x0,0x0,0x13e00013d13c13b,0x13a0001390000000,0x0,0x0,0x1380001,0x3700000000000000,0x136],
[0x100000015c15b15a,0x1591581570000001,0x5615500015400015,0x3152000151000000,0x1500,0x14f14e14d14c00,0x0,0x14b00014a1491481,0x4714600000000000,0x0,0x0,0x0,0x0,0x0,0x0,0x0],
[0x1000000000179178,0x1771761751741730,0x17200,0x171170000000000,0x1,0x6f00016e16d00000,0x0,0x16c16b16a1,0x6916800000000000,0x167000000,0x1660000000000000,0x16,0x5164163000162161,0x1600000000001,0x5f00015e15d00000,0x0],
[0x1000000000000000,0x0,0x0,0x0,0x19219119018f18e0,0x18d18c18b18,0xa189188187186185,0x1840000001831820,0x18100000000000,0x180,0x17f0000000,0x0,0x17e17d17c000000,0x0,0x17b00017,0xa000000000000000],
[0x100019d00000019c,0x19b0001,0x9a19919819719600,0x0,0x0,0x0,0x0,0x1950000,0x19419300000000,0x0,0x0,0x0,0x0,0x0,0x0,0x0],
[0x11b21b11b01af1ae,0x1ad1ac1ab1aa1a90,0x0,0x0,0x0,0x0,0x1a81a7,0x1a61a50000000,0x0,0x1a4000000000000,0x0,0x1a300,0x1a2,0x1a10,0x1a019,0xf00000000019e000],
[0x1000000000000000,0x1be0000000000000,0x0,0x1bd000,0x1bc0000000000000,0x0,0x0,0x1bb0000000000,0x0,0x0,0x1ba0000000000,0x1b,0x90000000001b8000,0x1,0xb70001b600000000,0x1b51b41b3],
[0x11dd0001dc0001db,0x1da1d91d80,0x1d70000000001d,0x61d51d41d31d21d1,0x1d00001cf1ce1cd0,0x1cc0000001c,0xb1ca1c9000000000,0x1c80001c71c61c51,0xc41c31c21c100000,0x0,0x0,0x0,0x0,0x0,0x0,0x1c00001bf000000],
[0x11f41f31f20001f1,0x1f01ef1ee1ed1ec1,0xeb00000000000000,0x0,0x0,0x0,0x1ea000000000,0x0,0x1e90001e,0x81e70001e6000000,0x1e50000000000,0x1e41e31e21e,0x1000000000000000,0x1e00000001df0000,0x1de00,0x0],
[0x1000000000000207,0x0,0x0,0x206000,0x0,0x20500000,0x0,0x2042030000,0x20200000,0x201000000000,0x0,0x2001ff0000001f,0xe0000001fd000000,0x1fc1fb0000000000,0x1fa0001f,0x91f81f70001f61f5],
[0x1000000215000214,0x2130002122112102,0xf20e20d00000000,0x0,0x0,0x0,0x0,0x0,0x20c00000000,0x0,0x20b20a0000000,0x0,0x209000000000000,0x0,0x0,0x208],
[0x1000000000000000,0x2332,0x3200000000023100,0x23022f,0x22e22d00022c2,0x2b22a00022900000,0x0,0x2282272260,0x22500000022400,0x223222000000,0x2210000000,0x22021f21e00021,0xd21c21b000000000,0x21a2190000000000,0x21800000021,0x7216000000000000],
[0x1252251000250000,0x0,0x24f24e00024,0xd00024c24b24a249,0x2482470002462452,0x4400024324224124,0x23f000000000000,0x23e0000,0x0,0x0,0x23d0000000,0x0,0x0,0x23c0002,0x3b23a23923823723,0x6000235000000234],
[0x100026126000025f,0x0,0x0,0x0,0x25e0,0x25d00000000,0x0,0x25c25b00025a0000,0x0,0x259258000257,0x0,0x25625500,0x254000000000000,0x2,0x5300000000000000,0x0],
[0x1000000000000000,0x0,0x0,0x0,0x0,0x0,0x0,0x2660000002650,0x0,0x264263000,0x2620000000000000,0x0,0x0,0x0,0x0,0x0],
[0x1000000000000000,0x0,0x27,0xc27b27a000279000,0x0,0x27827700027600,0x0,0x2752742730,0x27200000000000,0x271270,0x26f0000000000,0x26,0xe26d00026c00026b,0x0,0x26a26900026800,0x267000000000000],
[0x1000000000000000,0x0,0x0,0x28f28e28d000000,0x0,0x28c00000000,0x0,0x28b28a2,0x8900028800000000,0x287,0x2860002850000000,0x0,0x284283000282000,0x0,0x28128027f27,0xe27d000000000000],
[0x1000000000000000,0x2a70000000000,0x2a,0x60000000002a5000,0x2a40000,0x0,0x2a30000002a2,0x2a10000000000002,0xa000000000000029,0xf00000000029e000,0x29d00029c0002,0x9b00000000000029,0xa000299298297000,0x2962952942,0x9329200029100029,0x0],
[0x12b32b20002b12b0,0x0,0x0,0x0,0x0,0x0,0x0,0x2af0000000002ae2,0xad0000000002ac2a,0xb2aa000000000000,0x0,0x0,0x2a9,0x2a80,0x0,0x0],
[0x1000000000000000,0x2d10000000002d00,0x2cf00000,0x2ce2cd000,0x0,0x2c,0xc0000000000002cb,0x2ca0000000000000,0x2c92c82c700000,0x2c62c5000000,0x2c42c32c22c10,0x2c02bf2b,0xe0000000002bd2bc,0x2bb0000002ba0000,0x2b90002b800,0x2b72b62b52b4],
[0x12f12f00000002ef,0x2ee0002ed0,0x2ec2eb00000,0x2ea2e92e8000000,0x2e72e62e50002e42,0xe30000000002e22e,0x10002e00002df000,0x2de0000002dd2dc0,0x0,0x2db2da000000,0x0,0x2d900000000000,0x2d80002d7,0x0,0x2d62d500000,0x2d40000002d32d2],
[0x1000000000000303,0x3020000,0x3013002ff00000,0x0,0x2fe0000000,0x0,0x2fd000,0x2fc2fb0000000,0x0,0x0,0x2,0xfa2f90000002f800,0x2f7000,0x2f62f50000,0x2f42f30000002f,0x2000000000000000],
[0x100000000000032a,0x3290003280003,0x2732632500000032,0x4323322321320000,0x31f31e31d31c31b3,0x1a31931831731600,0x315000314313,0x3120003110000003,0x1030f30e30d30c30,0xb30a000000309308,0x3073063053040000,0x0,0x0,0x0,0x0,0x0],
[0x1000000000346345,0x0,0x34400000000,0x0,0x3,0x4300034200000000,0x341000000000,0x3400000000,0x33f33e00033d00,0x33c33b33a339338,0x3,0x3700000033600000,0x335334333332,0x3310000000000,0x33032f32e00032,0xd00000000032c32b],
[0x1000000366000000,0x3653643630000,0x0,0x0,0x3620003,0x6100000000000000,0x36035f000,0x35e35d0000000003,0x5c35b35a35935800,0x357356,0x3550003543530000,0x35235100035000,0x34f000000000,0x34e34d0000000003,0x4c34b00000034a00,0x349348347000],
[0x138037f37e37d37c,0x37b00000037a3,0x7937837737600037,0x5374000373372371,0x37036f36e0000000,0x0,0x0,0x0,0x0,0x0,0x36d0,0x36c00000000,0x36b36a369368,0x3670,0x0,0x0],
[0x13aa000000000000,0x3a93a80000000003,0xa73a60000003a53a,0x43a33a23a13a0000,0x39f39e0000,0x39,0xd39c00039b000000,0x39a3990000003980,0x39739600000,0x395,0x3940000,0x39339239139038,0xf38e00000038d38c,0x38b00038a0003,0x8938838738638538,0x4383382381000000],
[0x1000000000000000,0x3c90000003c80000,0x3c73c63c500,0x0,0x3c43c33c20000000,0x3c13c,0x3bf000000000000,0x3be3bd3bc0,0x3bb00000000,0x3ba3b93b8000000,0x3b73b63b53b43,0xb30003b20000003b,0x13b00000003af000,0x0,0x3ae0003ad00,0x3ac0003ab],
[0x1000000000000000,0x0,0x0,0x3d5000000,0x0,0x3d40000003d300,0x3d23d13d0,0x0,0x0,0x0,0x3cf0000000000,0x3ce3cd00,0x0,0x3cc0000,0x0,0x3cb0000003ca],
[0x1000000000000000,0x3f30000003f23f13,0xf00000003ef00000,0x0,0x3ee0003ed0000003,0xec3eb3ea0000003e,0x90000003e8000000,0x3e70000003e63,0xe50003e43e33e200,0x3e10000003e0,0x3df3de3,0xdd0000003dc00000,0x3db3da3d9000,0x3d80000000003,0xd73d600000000000,0x0],
[0x1000000000000000,0x4134120000000,0x41141040f40e40,0xd40c00040b000000,0x40a4094080000000,0x40700000040640,0x5404000000000403,0x4020000,0x40100000,0x4003ff000000000,0x3fe3,0xfd3fc0000000003f,0xb0000003fa3f93f8,0x3f70000003,0xf600000000000000,0x3f50000003f4000],
[0x100000041c000000,0x41b0,0x0,0x0,0x41a0,0x0,0x0,0x4190,0x0,0x418000000000,0x4170,0x0,0x416000000,0x4,0x1500000000000000,0x414000],
[0x1000000000000000,0x4270000000000000,0x42600000000000,0x425000,0x4,0x2442342242100000,0x420000000,0x4,0x1f00000000000000,0x41e000000,0x0,0x0,0x0,0x0,0x41,0xd000000000000000],
[0x143e43d43c000000,0x43b43a4394380000,0x43743643543443,0x3000432431430000,0x0,0x42f00000000,0x42e,0x0,0x42d00000000,0x42c000,0x0,0x42b00000000000,0x42a000,0x4,0x2900000000000000,0x428000000000],
[0x147f47e47d47c47b,0x47a4794784774764,0x7547400047347200,0x0,0x47147046f46e4,0x6d46c46b46a46946,0x8467466465464463,0x46200046146045f4,0x5e00000000000000,0x45d45c45b45a,0x4590004584574560,0x45545400045345,0x245145044f44e44d,0x44c44b44a4494484,0x4744644544444344,0x244144000000043f],
[0x14b64b54b4000000,0x4b34b24b14b04af0,0x4ae4ad4ac4a,0xb4aa4a94a8000000,0x0,0x4a74a64a54a,0x44a34a24a14a0000,0x49f00049e49d49c4,0x9b00000049a49949,0x8497000496495494,0x4930004924914900,0x48f48e00048d00,0x0,0x48c48b4,0x8a48948848748648,0x5484483482481480],
[0x1000000000000000,0x4cc4cb0,0x0,0x0,0x0,0x0,0x0,0x4ca0000000000000,0x0,0x4c9000000,0x4c80000000,0x4c70000004c600,0x4c54c44c34c2,0x4c14c00000004bf4,0xbe4bd4bc4bb4ba4b,0x90000000004b84b7],
[0x1000000000000000,0x0,0x0,0x0,0x0,0x0,0x4d24d14d04cf000,0x0,0x0,0x0,0x0,0x0,0x4ce4cd000000000,0x0,0x0,0x0],
[0x1000000000000000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],
[0x1000000000000000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],
[0x1000000000000000,0x0,0x0,0x0,0x0,0x0,0x0,0x4de4dd4dc4db4,0xda00000000000000,0x4d94d8,0x4d70000000000000,0x0,0x0,0x0,0x4d64d,0x54d44d3000000000],
[0x1000000000000000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],
[0x1000000000000000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],
[0x1000000000000000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],
[0x1000000000000000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],
[0x10000000000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]]

def B0cK : List Nat := List.map fw (B0cK_0)

set_option maxRecDepth 100000 in
def B0cP_0 : List (List Nat) := [
[0x14604624e00072b9,0x1382b74ba2b54b92,0xb34b87cd3ce10a00,0x31053b92bb49596b,0x2494664de4714412,0xc3440cc743e0002c,0x46e2be46c2bc46a,0x60f61f62f1081064,0x604624644df0072b,0xb1452b94bb2b74ba,0x2b54b92b34b87dd3,0xd810a0031053b996,0xb24a46800b0002c0,0x46e2be46c2bc46a6,0xf62f1082c247010,0x64604624644664de],
[0x161761f62f108106,0x4e20072b51252b34,0xb87c13c110a00310,0x53b92bb4932b9490,0x2b748e96b2474624,0xe02c3440cc743e00,0x2c046e2be46c2bc,0x46a60f61361761f6,0x2f1081064604e100,0x72b712d2b54b92b3,0x4b87c53c810a0031,0x53b92bb4942b949,0x196b2484644df2c3,0x440cc743e0002c04,0x6e2be46c2bc46a60,0xf61761f62f108106],
[0x140ba214205322c1,0xa2342146b44c2bd4,0x4b00643158831ca2,0x542246d44e2bf44d,0xbc444205c4365de3,0x8746f4502c144fc1,0xa4430b243aa1b40e,0xa1d40fa1f410a174,0xca1940da2941200,0xc714e33be7be11f,0x10a0032b20071053,0xb92bb4922b948f2b,0x748d2b548c96b246,0x4604e12c3440cc74,0x3e0002c046e2be46,0xc2bc46a60f611613],
[0x1cc74e70002c34ea,0x43fcc74e70001094,0xe9430cc74e7000a2,0x64e8444c714e3000,0xcc74e743dc714e30,0x4194e643cc714e,0x300026b4e543bc71,0x4e30000b34e40072,0xb91722b715f2bb15,0x62b51552b31547f1,0x3f87e73ea7e33e21,0x64e22c3440cc743,0xe1093e464342a639,0x42563542362e41d6,0x1e41961641661241,0x461041360e411a26],
[0x141ea264e8000630,0x4f841da264e80006,0x2e4f741ca264e800,0x6264f641ba264e8,0x6244f541aa264,0xe80006224f4419a2,0x64e800061e4f3418,0xa264e800061a4f24,0x17a264e80006184f,0x1416a264e8000616,0x4f0415a264e80006,0x144ef414a264e800,0x6124ee413a264e8,0x6104ed411a264,0xe800060e4ec441cc,0x74e70004714eb440],
[0x150742fa264e8000,0x64d50642ea264e80,0x64b50542da264e,0x800064950442ca26,0x4e800064750342ba,0x264e800064550242,0xaa264e8000643501,0x429a264e80006405,0x428a264e800063,0xe4ff427a264e8000,0x63d4fe426a264e80,0x63a4fd425a264e,0x80006394fc424a26,0x4e80006364fb423a,0x264e80006354fa41,0xfa264e80006324f9],
[0x14e964350160e4ec,0x4662b950b0031,0x73ea1053b810b4b,0xa7e615f7bd117109,0x4e96394fc60e4ec0,0x4642b750a00310,0x73e21053b810b4b9,0x7e21557bd1161094,0xe96354fa60e4ec00,0x4622b5509003107,0x3e21053b810b4b87,0xe21547bd1151094e,0x96354fa60e4ec000,0x4602b350840a10a4,0xa67fb18c64d506cc,0x74e700046f5f62c1],
[0x100310b3d81053b8,0x7dc1457bd1191094,0xe962e4f760e4ec00,0x1062bb50d003107,0x3e21053b810b4bc7,0xe21567bd1192ba00,0x72b950b2b750a2b5,0x5092b35082c15075,0xf729846e00b46929,0x5467294465293463,0x2924612911094e96,0x354fa60e4ec2c34e,0xa4714eb0002be46c,0x2bc46a9a850c0031,0x73f81053b810b4b,0xb7f01727bd118109],
[0x126347626147325f,0x47225d47126b4e5c,0x714e30002682660b,0x440b51000a413242,0x41124140f24040d2,0x3f40b23e4194e600,0x41641495250f4a6,0x46e00b2c00074692,0x4a46724946524846,0x32474612462b9118,0x2b71172b51162b31,0x1596a3b97bc3b810,0x40032bb50dcc74e7,0x4714eb2c34ea60e4,0xec1094e90002be46,0xc2bc46a10610a50e],
[0x126b4e50b34e4c71,0x4e34194e62c34ea6,0x435016394fc6354f,0xa62e4f761e4f3616,0x4f06124ee6104ed6,0x4d506000c1b51400,0x20af3820b136493b,0x21b9242060b34e40,0xb45c85df41151,0x30020af3820b135b,0x93b21a91c2010b34,0xe40000b45c05df40,0xf5120020af38f0b1,0x35093f2239181fc0,0xb34e40000b45bc5e,0x340d51100626547a],
[0x10020b137126547e,0x93421041200a4115,0x1340f51240d51140,0xb5105ec1785e2164,0x5de15b5d914a5c91,0x3d5c11325bd1290b,0x54c42c00072b9138,0x2b712d2b51252b31,0x1f7f03fa7e63ec7e,0x23e57dd3d87cd3ce,0x7c53c87c13c17bf3,0xbe10a50e2bb50d10,0x74099a850c46b44c,0x2bd44b4154482674,0x4746d44e2bf44d41,0x744a269449bc4442],
[0x146f2bd51a00625d,0x10025f0ef2630e72,0x610e679a3a079038,0xe78c3810ae002265,0x47e2694892674832,0x6b4e50b34e4c714e,0x30004135df5e35ed,0xb00b45194a82bf4,0xbec1b51400041626,0x810b46c518439c1b,0x5140003c1517438c,0x1b51400021351643,0x7c1b51400005d515,0x625d10025f0ef2,0x630e72610e679a3a,0x79038e78c3810ae],
[0x126400676634a263,0x4b62614b525f4b42,0x5d4b30b45190b137,0x15ec2895e227a5de,0x2735d92695b924e9,0x9e28799427899027,0x198b26696b24b46a,0x4bd5401745361615,0x3215752d14750d11,0xb7f03fa7e63ec7e2,0x3e57dd3d87bd3bb2,0x6948926748393421,0x26b4e5c714e360e,0x4ec62e4f76354fa6,0x394fc64350100041,0x340a40c40e41010b],
[0x115958314956311d,0x2be0072bd51a46e4,0xa92c14a546c5182b,0xb1452b91382b712d,0x2b51252b311f7f03,0xfa7e63ec7e23e57d,0xd3d87cd3ce7c53c8,0x7c13c17bf3be7bd3,0xbb26948926748393,0x421026b4e52c34ea,0xc714e3cc74e76435,0x16394fc6354fa62,0xe4f761e4f36164f0,0x6124ee6104ed60e4,0xec00041641340a40,0xc40e41010b51b0b1],
[0x130305f4b0731077,0x5d5150005833b80,0x5a20b51e00105930,0x305f4af73107605d,0x51500058305a3b62,0x951d00105930305,0xf4ae73107505d515,0x58305a3b42075,0x1c0b126400676634,0xa2634b62614b525f,0x4b425d4b30b45190,0xb13715ec2895e227,0xa5de2735d92695b9,0x24e99e2889942799,0x9027298b26796b24,0xc59617658c162588],
[0x15883b43b63bc20c,0x5f5220052090802,0x707b20f07973531,0x573331073130905e,0x105952020d51f2,0xb51e05b31a3bb1d,0x23b91d121351605d,0x5150002105835855,0x875888e552100520,0xf088209076207075,0x7373187303032135,0x160002105835888e,0x520a20c059520001,0x5930305f4b17310,0x7805d5150005833b,0xa05a20d51f001059],
[0x158358858c3b43b6,0x3bc20e20c5270093,0xbf4d63bb4693b946,0x82694893c1517c1b,0x514c714e30004164,0x132653b43b63bc20,0xf52632705a51e3b9,0x46173a090c1b5140,0x58358c05e20b52,0x531905a51d736085,0x5835883b62095,0x2431905a51c73608,0x40005835883b4207,0x52300520b08620f4,0xb22094af2074ae73,0x631d213516000210],
[0x158405820752a005,0x20f05120b04f2090,0x4e20704d21351600,0x21020c711529001,0x5b33b05f31d0593,0x374409d73708773,0x107820c52720f526,0x3bd1d33b71d03b51,0xcf8e552159717758,0xd16358915a586151,0x58414d58214805d5,0x1500041641326521,0x7e27e67f07dd7e1,0x7df2bf52852520a0,0x505f52220952420,0x7523213516000210],
[0x10431b14aa6f42d9,0x80000032b01b94,0x591b74561b545488,0x91961bb43400052d,0x546bc400600435e3,0x6152d2db6f704400,0x80001b00040032b0,0x1b94581b74551b54,0x531b34528891951b,0xb43400052d548bc4,0x600435f52c0083,0x671ac3651ab3631a,0xa3611a935f1a8000,0x3688a652b00105b3,0xd05f2ea73207b71,0x205405d515000565],
[0x152d0060043601b3,0x5310000032af0094,0xaa6db02400052d00,0x600435e1b1530004,0x1b70341b14aa1b54,0xac1b34ab6e82cc00,0x80000032b01b945b,0x8891981bb4340005,0x2d53abc400600435,0xe36036236552f004,0x1b503f1b14aa1b34,0xab6f02d600800000,0x32b01b945a1b7457,0x8891971bb4340005,0x2d542bc400600435,0xe36036352e0041b3],
[0x126f98d26c98b268,0x96a24e2c14a62c34,0xea6304f86324f962,0xe4f764d50664b505,0x6495046455026435,0x163d4fe6394fc63,0x54fa1094e9cc74e7,0x41641310a2652,0x105b95d85da5dc46,0xf5340000032af009,0x4ad6db02700052d0,0x60043641b753300,0x32af0094ac6db,0x2600052d0060043,0x621b55320000032a,0xf0094ab6db025000],
[0x136600836552f363,0x52e36152d35f52c0,0x52de8a652b36943,0x51bb4340072c1bc5,0x44b54b1895491805,0x4717e54317953b16,0x853315852c1462bc,0x72bf5282bb1567,0xde3db7e03df7dc3d,0x77fb4087f94047f7,0x4017f33fc7f13f87,0xeb3f07e73ea7e33e,0x21060032b950b2b7,0x50a2b55092b35081,0x53d646724946524,0x846324746124698f],
[0x15ec5f65d95db5dd,0x2102655373048df1,0xc50580013be00905,0xb3193bb4693b9468,0x73608805f52220e5,0x2705d5153c1517c1,0xb51400052c210583,0x58858c3b43b63bc2,0xc53600b46d4a546,0xb4a44694a34674a2,0x4654a14634a04614,0x9f2c04a94714ebcc,0x74e7c714e300046e,0x5352b600845c6da0,0x281b80041b75331b,0x55321b35311b1530],
[0x18de8e48e08e28e6,0x8bf05b53800105b3,0x3b05f31d05930374,0x409d737087731078,0x20c5363bd1d33b71,0xd03b51cf8e552159,0x723a58d22758921f,0x5862185842155822,0x1241650f41521193,0xf39093b3839493a2,0x9533b493837b9363,0x7593436e0ae0020b,0x13840b53747a4111,0x79a1047900f178c0,0xe87860d405d5150b,0x34e400052c5de5e2],
[0x126b4e50005de009,0x26458840a40c40e4,0x100b55390eb26800,0x678c3882634b6261,0x4b525f4b425d4b32,0x674c00b40024111f,0x40b13a440f22040d,0x21740b2140af36e9,0x141f894823a93d22,0x1939218937215935,0x2125622e259633b5,0x8b32358931b58731,0x458530f58330826b,0x4e50b34e40005de5,0xec5d900926441773,0x732734736738745],
[0x105b53805f4b13bb,0x1e78be1b48ef1e28,0xe71d88e31cd8e11c,0x98f31e88e51d48df,0x1c53be4d174409d7,0x3908d73708773508,0x173307d731078719,0x5f7150597130552,0x6b4e5c714e30b34e,0x405d515000bc452c,0x5325de5405ec5d91,0xb900952e53053453,0xc50d21026441720d,0x53a0eb26800678c3,0x882634b62614b525,0xf4b425d4b32674c0],
[0x13840af36d78c0e5,0x7870d10b34e40000,0xb45d95de25f53c00,0x20b13840af36d78c,0xe47870d00b34e40,0xb45d95de25d53,0xb0062670d52630d3,0x2610d225f0d125d0,0xd078637226948b0b,0x20b5539411230,0x40f20140d1fc40b1,0xf994523191d20291,0x91fe9171fa0af36e,0x59333158931656b2,0xf15672eb5652e693,0x521205800158351f],
[0x12640b45d95dd5db,0x5de26826653e0093,0xbd1d33bf1c53bb1c,0x33b91c23b71c13b5,0x1c08e55218de3045,0x8621858421558221,0x241600a41321c415,0x21141120f93b3859,0x3837f93637993437,0x20b00020af36d40f,0x47540d47478b0de7,0x890d97870d23c151,0x74194e60b34e4c71,0x4e300052c2100595,0x880b45d95dd5db5d,0xe40a26153d0020b1],
[0x151600052c210059,0x58353f0093bd1d33,0xbf1c53bb1c33b91c,0x23b71c13b51c08e5,0x5218de3045862185,0x8421558221241600,0xa41321c41521193b,0x38593837f9363799,0x343720b00020af36,0xd41147940f47840d,0x47778b0df7890da7,0x870d326200626153,0xd40b51025f53c25d,0x53b3c15174194e60,0xb34e4c714e326b4e,0x500052c210059588],
[0x11094e96354fa46e,0x53500058593793b1,0x40af2ba2b22b42b,0x62b825d5420020b1,0x3720af36e0b34e40,0x9340b47865d954,0x10062670d52630d3,0x2610d225f0d125d0,0xd026b4e500052c26,0x426878754046a3bc,0x920e0053bf1c53,0xbb1c33b91c23b71c,0x13b51c005f30920d,0x7820b0772090762,0x70758de30473030,0x3c1b5143c1517213],
[0x17f03fa7bf3be99f,0x2892c34ea6435016,0x104ed46e5350005e,0xc2b42b62b82ba10b,0x54528754017446a4,0xbd7f03fa64350100,0x99e10b2bd544542,0x5842150004170af2,0x5d1042b42b62b82b,0xa93b2b293754326a,0x52f14c46a4bd2bc0,0x72bf14e2c114f7d,0xf3dc10a0031073e3,0x99027498c26d5de3,0x835da37678c0e478,0x80d82c34ea6304f8],
[0x124d5f63b45b9347,0x1094e964d50660e4,0xec46e5350007667a,0x595310a0af54800a,0x41548a4134894114,0x8840f48740d48640,0xb4854194e6c714e3,0x41626954721d9,0x3b3835320e978c38,0x80b448441400a413,0x48341148240f4814,0xd48040b47fc714e,0x34194e60005de0af,0x41626754628846c4,0xbe5961762be0072b,0xd5442c11782b311f],
[0x14c246c5187bd3bb,0x96a24e2695472c34,0xea60e4ec46e53500,0x4160095b92b22b4,0x2b62b82ba10b54a0,0x31053c01073e396,0xf2529902745bd351,0x5de3850b00020af5,0x4810b51b93a21c91,0x91fd95250f41200a,0x1094e96124ee6354,0xfa46e5350b34e441,0x94e600041676676a,0x7a541040e40c40a0,0xb441454900310740,0x91053b99a829896b],
[0x17900f178c0e86db,0x2b626400652c2112,0x630d32610d293436,0xe78636d25f53c267,0x48426b4e5c714e30,0x2681ba0094155d,0xe5e25ec25c0b40af,0x5d954d00520b0902,0xf08820908573b32,0x7737319213516000,0x58858c21020c2060,0x5b54c00105f33d05,0xb31974509a736084,0x5d5150005885960,0x5820754b11d2be00,0x756224c2c111e2bd],
[0x15500062634d5261,0x4d425f4d326b4e5c,0x1b51400025c26826,0x441626620f54f005,0x20f07920908f20b0,0x8673130973a32973,0x631d05e00105b54c,0x20754b05953f2135,0x1605d51500058859,0x652c21020c58c583,0x54e0041b103a1b30,0x321b702e1b502d6e,0xe2d46e42c96e02c2,0x5412385372255332,0x1d9493a293f39093,0xb3831b902879a104],
[0x153a55448426654f,0xb53a62654d879a3,0xa025d4d2c714e3c1,0xb5140002684165ed,0x3bf20f4150af5530,0x521146f20f46a21,0x3516c1b514000206,0x20a05e20c2083bd5,0x5227c53a16746a4b,0xd2bc00799927d2bf,0x1692c14a57ea3f22,0xc34ea63d4fecc74e,0x70002ba10b46d2b2,0x2b42b62b85905510,0x41b30251b102400,0x1ba1b81b41b66db],
[0x14194e6c714e3cc7,0x4e763d4fe62e4f76,0x1e4f36164f06124e,0xe6104ed000268416,0x3bf21020f05e10b5,0x564840b539941400,0xa7940f9413483411,0x48240f48140d4804,0xb47fc714e34194e,0x60004165e753b267,0x55530605a0015831,0x4905932d2be0078e,0xd1df2bd1672bb145,0x5d5152c34ea0003,0xbf73105e7dc7eb2b,0x22b42b62b82c0591],
[0x126798a2695d8370,0x580010b000205b4,0xd70af55341400a0b,0x53994134d641147d,0x40f47c40d47b40b4,0x7a7940f87860d426,0x454f26755553a554,0x5e627f99827e5905,0x515ec5452c14a52b,0xb1452b91382b712d,0x2b51252b311f46c5,0x187ea3f27dd3d87c,0xd3ce7c53c87c13c1,0x7bf3be25d4d27300,0x792c34ea46e53505,0xd5150b34e4c1b514],
[0x10085145331b555b,0x32c700529f6,0xe50326be01500000,0x60085105371b355a,0x32d100529d6,0xef03a6bc01100000,0x650e5410081b1559,0x62610c525f0bb2,0x5d0ba2650d477135,0xf76d35578737026b,0x4e50002662682625,0xbe5c25d80b155855,0x6269547211470c1b,0x5140003bf05e20f1,0xb4165570072bd14,0x72bf14952c53f582],
[0x155a1b1559540174,0x53616153215751d1,0x3a51512f51112650,0xf1210094c2369435,0x1bb4340074337f03,0xfa7e63ec7e23e57c,0xd3ce7c53c87c13c1,0x7bf3be6104ed6124,0xee6164f061e4f363,0x54fa6394fc643501,0x10bbc42bd55d0,0x32be0052a76e,0x102e6ca01d000006,0x851c5331b755c0,0x32be0052a36e,0x102d6c2018000006],
[0x140f22b40d22a40b,0x2299141f69492379,0x4322d26948a5ec54,0x526b4e50b34e4c71,0x4e300010b2b22b42,0xb62b82ba2bc00953,0xa54050d41555f169,0x2be00759122f2c11,0x1e41654a7ea3f27b,0xd3bb2c34ea60e4ec,0x63d4fe00010b2b22,0xb42b62b82ba2bc00,0x99425b955e008367,0x45c36545b36345a3,0x6145935f4581b800,0x41b755c1b555b1b3],
[0x11d88e31cd8df1c5,0x21351600000953a5,0x2c53053253453653,0xc59158958d582584,0x5653bf56100520f0,0x7920908f20d08720,0xb08673130673a328,0x73631b05a0012114,0x7021351605d515c1,0xb51400058958d582,0x3bf8e48e80582060,0x5e5600062654b726,0x34b62614b525f4b4,0x25d4b32674c00b40,0x20b13495b955e0a,0xf3a141123541322c],
[0x163d4fe00010b2b2,0x2b42b62b82bcbc40,0x953a54052c50f52,0xe53053253453653c,0x46a4140b09155630,0x93bd46f3bb46e3b,0x946d3b746c3b546b,0x2104a7c1b5143c15,0x1700046a2bc414bc,0x42663be56200520b,0x4b020f4b22094af2,0xd4b12114bf05e56,0x20752a05932d3bb,0x1e03b91d63b71cb3,0xbd1c48e91dc8e51d,0x48ed1df8ef1e28e7],
[0x138f79038e93a382,0x94239679439579a3,0xa00ae00226948b5e,0x616b5e21645de15b,0x5db14f5d914a0b54,0xc42c00072bf11d56,0x21f741600a4131f5,0x4111f440f1f340d1,0xf240b1f15ec5452b,0xb1457ea3f27e63ec,0x7e23e57df3dc7dd3,0xd87bd3bb21351605,0xd51526b4e50b34e4,0xc714e32c34ea4194,0xe660e4ec62e4f763,0x4f86354fa6394fc],
[0x13bc3b63ba3b83b4,0x5f56400520b4b02,0xf4b22094af2074a,0xe20d4b12114bf05e,0x105b2e805932d3,0xbb1e03b91d63b71c,0xb3b51c73bd1c4565,0x5618c01b68ed1df8,0xef1e28e71d88e31c,0xd8e11c98df1c53be,0x5625852165832139,0x3737693536f7880d,0xb7860d426400658c,0x22625f0ef58821e5,0x9022e2630f726710,0x526110225d10093e],
[0x10072bb1452b9138,0x2bf1312b712d2b51,0x252b311f7e23e57d,0xd3d87cd3ce7c53c8,0x7c13c17bf3be0b34,0xe42c34ea6354fa62,0xe4f761e4f36164f0,0x6124ee6104ed0002,0xbc56b93a91d10b56,0x645c36600800929e,0x36545b36345a3614,0x5935f4586bd01436,0x9435000bc450e1b9,0x56500520b4b020f4,0xb22094af2074ae20,0xd4b1213516000210],
[0x17670b01094e9635,0x4fa61e4f346e5350,0xb52635695662b,0xd55d10a0031073e3,0x1053c656a2029902,0x7497325793b21a91,0xc2015de3885c135c,0x40e4b578d0e676e0,0xc01094e96354fa61,0x64f046e535000bc4,0x4170b52615685501,0xb70131b50126da2a,0xf6bc29c0001ba50f,0x52d1b80035670020,0xaf3820b135b5de15,0xb5c11320b54c42c0],
[0x11073eb1053c0467,0x2494652484632479,0x9427b96f25296a24,0xe5ed3a65e23935bd,0x3525b834a79a1017,0x910ef76a0b67670a,0xe1094e96394fc612,0x4ee46e5350000b52,0x5f56a54510a0032b,0xb50d2b950b2b750a,0x2b55091073e31053,0xcd46724946524846,0x324799027497b25f,0x96a24e5ed3a65de3,0x885c93655b834a79,0xa10378d0e77760c9],
[0x12b55092b3508107,0x3e31053c64672494,0x6524846324746124,0x62c150799927f990,0x27497325796a24e5,0xf73b75e73995de38,0x85c135c5b834a7a4,0x10f7940f678d0e67,0x6e0c07670af2c34e,0xa1094e96354fa616,0x4f046e5350000b52,0x6826156c55159127,0xe0009982b22b42b6,0x2b82ba10b46d56b5,0x4510a0032bb50d2b,0x950b2b750a2b5509],
[0x11b153035f52c005,0x2de54b1895491805,0x4717e54317953b16,0x852c1468a652b369,0x4351bb4340074330,0x7ea7f27f67f87f,0xa7ddbc42bd56e003,0x1073f91053bd99e2,0x8a96d2505ec3a55b,0xb34e79b1007680b4,0x1094e96435016104,0xed46e53500010a0b,0x525d56d44b2bc007,0xbc45682bf4be4165,0x1846d56b10a0032b,0xb50d2b950b2b750a],
[0x100625d56d26156c,0x25f56a2635692c14,0xa62c34ea62e4f764,0xd50664b505649504,0x64550263d4fe6394,0xfc1094e946e53526,0xb4e5cc74e7000268,0x10a2b82b42b62ba2,0xb22660b557053421,0x14dd46e535c1b514,0x26810a2654135,0xb95d85da5dc41656,0xf2b600845c6da028,0x1b80041b75333660,0x81b553236552f36,0x352e1b353136152d],
[0x15735501b70271b5,0x260001ba1b86db5,0x7245c3660080092b,0x636545b36345a361,0x45935f4586da0283,0x69435000bc452d1b,0x957156ebc544b2bc,0x72bf16358c2264,0x1656f7dc3d77fb40,0x87f94047f74017f3,0x3fc7eb3f07e73ea1,0x60031053d698b26,0x893e2245dd3805db,0x37a5d93745b834a4,0x124b778a0e07880d,0xb7860d47670b1264],
[0x164d5066354fa000,0x5335891075785474,0x1748bc714e30000b,0x42695770fe79939d,0x2625580002665be5,0xc25d85ea2680b157,0x655dbc544b00010b,0x2bd5750062650b12,0x630d32610d276634,0x778636d0ae00225d,0x53b25f53c0b55702,0x6b4e50b34e400026,0x62b22b42b62b810a,0x2ba5b95d90b05de2,0x685744bf05e470c1,0xb5140000093bf211],
[0x154054a5136ee57b,0x72b91182b71172,0xb51162b31157bc3b,0x81040032bb50d107,0x5792c14a62c34ea6,0xe4ec1094e946e53,0x5cc74e700010a2bc,0x2be57a0072b91722,0xb715f2bb1562b515,0x52b31547f13f87e7,0x3ea7e33e22c34ea6,0x435016394fc6354f,0xa0002c02bc2be107,0x57950c46d27246b2,0x712bf15a2bd1589a,0x94099913e37e33e2],
[0x13b557f0093bd46f,0x3bb46e3b946d3b74,0x6c3b546b3c1517c1,0xb5140003be21157e,0x92cd0052b15,0x2d5716e80356da02,0x8007433000bc453b,0x21b957d2809993,0xef5e63977ea16a94,0x222f46e53563d4fe,0x2bf1054170b15,0x9157c0041b10481b,0x50176f92dd6c02a1,0x20000092d41b90,0x3e1b703d1b303b00,0x52de0000061ba8a7],
[0x1582003107408105,0x3d57fa1897dd1462,0xbc57a1094e964d50,0x662e4f700052c2be,0x54b10a5810041b30,0x491b10480001ba1b,0x41b61b86f8580008,0x3674c83614c53654,0xc73634c635f45100,0x92b51b00046db572,0x1b74cc1b54ca1b34,0xc91b94ce20600520,0xf46620d46220b460,0x20945e21157e3694,0x351bb434213516c1,0xb51400052cbc43be],
[0x13b658858558256a,0x2f458931e5913300,0x71873773f2be10,0xb05f5840000032dd,0x52de0000068a76,0xf900854a58356691,0xc20393b21e416518,0x2695770b54c42c00,0x746d5512bb1452b,0x91382b712d2b5125,0x2b311f2bd5757dd3,0xd87cd3ce7c53c87c,0x13c17bf3be2c34ea,0x62e4f761e4f36164,0xf06124ee6104ed00,0x59058856b2be10b],
[0x146a0b45bc5be5d8,0x5dc5e341705e3bd5,0x870020b137e0af38,0xf93821993f226586,0x31258d3250b34e40,0x73573a0b45dc5e,0x34178e3059586009,0x3bb1bd3b91ba8d32,0xfd8cb2f857720856,0xf205929366921361,0x3bd1d30b00028e53,0x180af38205800193,0xb21e05b3193c1517,0xb34e405d5150007,0x1d7257373b43be0b,0x45c45cc5df41705e],
[0x15e35e741705b588,0x32d10052a26,0xef03a6c00161b000,0x41b355a5110b9513,0xbd5401055360f27,0x6b34f76d35479038,0xe79a3a02665620ae,0x24152110b13719,0x1a2009181ff93421,0x35682f05662ec582,0x30705a0010595868,0xe21cc8de1c41bb43,0x4bc54310072b40b3,0x4e405d51500052c7,0x1571773573a3be1b,0x41b61b80082bc5ed],
[0x154b2be589000003,0x2d10052a26ef03a6,0xc00161b00041b355,0xa5110b95130bd540,0x1055360f22660062,0x650e025f0ef2630f,0x726110225d10078b,0x37c76b34f76d3547,0x9038e79439579a3a,0xae0020b137e91a,0x2009181ff9382195,0x682f05662ec58631,0x326957726b4e50b3,0x4e40000061ba7157,0x177351b41b61b800,0x85ed0b45bc5be5dc],
[0x17e13e07dd3d87d1,0x3cf7cd3ce7c93cb7,0xc53c87c33c47c13c,0x17bf3be10a5813b5,0x45e73e09473b08f7,0x3608573408072406,0xc71c06571905d716,0x5c7140580072b43,0xc151705d515c1b51,0x4cc74e72c34ea63d,0x4fe6394fc6354fa6,0x324f962e4f76224f,0x461e4f361a4f2616,0x4f06144ef6124ee6,0x104ed00052c1ba20,0x93be1b41b61b8008],
[0x17e63ec7c13c105d,0x5156394fc6124ee0,0x71573a2bf10b58,0xa0093bb1d23b91d1,0x8e431705800105b5,0x883bd5875885853b,0x745f05f584416518,0x2695775e616b5e21,0x645de15b5dd1535d,0x914a5cd13e5c5137,0x5bf12c5bd1290b54,0xc446d4a546b4a42c,0x75ec5452bb145,0x2b91382b712d2b51,0x252b311f2bd5757e,0xa3f27e63ec7e23e5],
[0x13b745f05f32958d,0x1637e758b3b545e7,0x4409b73e09473c09,0x273b08f7360853c1,0x51764350163d4fe6,0x354fa1094e962e4f,0x705d515c1b514000,0x2093be2bf10a05a5,0x8c32c58e16505e00,0x17e83ed059325104,0x358c1621073ea0,0x5d51563a4fd1094e,0x96394fc00073a73d,0x2bf10a05a7e758b0,0x105932505b2ec58,0xc16256712805f4c3],
[0x12be58954a583009,0x2b56f85806db5721,0xb94cf1b74cd1b54c,0xb21157e3b545e73b,0x8f7360857140587,0x1104e1bb434bc543,0x10072b43c151760e,0x4ec1094e9c1b5146,0x354fa00052c8a720,0x93be58d0093bb1e7,0x3b91de3bd1d38f33,0x3a8ed32e8e531859,0x717759116a58915a,0x7f13f87eb3f07e33,0xe21060031053d57d,0xd14858351d058001],
[0x14164a8269577c1b,0x51400052c5822be4,0x6c5d92640b459058,0x1b704b1b504a6f9,0x5830092b56db5720,0x72b400052c1ba8a,0x754a1b858f003105,0x3d51073e27dd1487,0xe215a1094e962e4f,0x76354fa00010a589,0x5822bf58e0093bd1,0xb23bb1b13b91b08b,0xe2e356211c7bc3b8,0x1040033b745f1073,0xe205f31e7e215a58,0x831905a58c10b58a],
[0x127498a3d79a9409,0x99f3f99953eb9913,0xe31060031053d52b,0xb1872b91862b7185,0x2b51842b31837dd1,0x467fb1882bc57a54,0xb5812bf58e211470,0x5f31e5833085863,0x135883198df1c500,0x72b446e5356324f9,0x6304f862e4f764d5,0x66435016394fc63,0x54fa1094e9c1b514,0x52c1ba8a77307,0x357373bf10a05b59,0x1541935212787540],
[0x10a70072b446e535,0x6324f96304f862e4,0xf764d50664350163,0xd4fe6394fc6354fa,0x5d5151094e9c1b5,0x1400052c1ba8a720,0x93bc10a05a2be592,0xe326857078b3802,0x674c00b459026553,0x75dc26f5da26c98e,0x3df98c3db7e11507,0xdf14b5312bd52f2b,0x90085836f804c6de,0x2c6dc02a1b858f5,0xd82685f72985ed28,0xa5e327b46d2725df],
[0x15e72805e327b5df,0x2747e11507df14b8,0xed1df98a3d79a940,0x999f3f99993f1995,0x3eb9913e35312bd5,0x2f2b953b2cd05800,0x1106003008583583,0x51d05f5641053d56,0xf804c6e80356de02,0xc6dc02a3bb1ed3b9,0x1ec3b71eb2bb1872,0xb91862b71852b518,0x42b31837dd1461b8,0x58f2110ab8fd1ef7,0xfb1882bc57a54b58,0x13be58d3b545e74e],
[0x14e6c714e346e535,0x6324f96304f862e4,0xf764d50664350163,0xd4fe6394fc6354fa,0x1094e905d515c1b5,0x14cc74e700052c1b,0xa8a72093bc10a594,0x5702690fa2674c07,0x9439800010a2b22b,0x42b62b82ba5905e6,0x90b55935702690,0xfa2674c07943980b,0x45902655375dc26f,0x5da26c98e3df98c3,0xdb59132d46d2675d,0x82685f72985ed28a],
[0x198c3db98a3d79a9,0x4097fb40899f3f99,0x993f17eb3f09953e,0xb9913e3106003105,0x3d57df14d7dd1485,0x8958e58530a58351,0xd0580013b745f211,0x47005f32958d1632,0xbb1602b950b2b750,0xa2b55092b35087e7,0x58b46749d46549c4,0x6349b46149a2be59,0x205b5913be58d74e,0xa773c09273b08f7,0x3608573408073307,0xc7310760072b4419],
[0x10af38177c0ce78d,0xe90b34e40000b45,0xce5df53252326759,0x521241600a934541,0x4154844134834114,0x8240f48140d48040,0xb47f78754026653e,0x2695770b55932655,0x375dc26f98e3df7e,0x11515873118e31cd,0x5312bd0085836f80,0x4c6de02c1b858f54,0xb1f08fd3445da26c,0x5d82685f72985a11,0x8b5ed28a5e728059,0x116a5e327b5df274],
[0x15352c65312bd52f,0x2b95222ac50c29b5,0x412d553b2cd5332c,0x300858350e5656f8,0x4c6ee03e6ea0376,0xe80356e40336e203,0x16e002f6de02c6dc,0x2a6d10216bb0101,0xb858f2695775ec54,0x52bd5751bb434bc5,0x4310072b405d5150,0xb34e400052c8a73b,0xf10b2b22b42b62b8,0x2ba05e46a0b45be5,0xc25ce5d85df5ea41,0x754a5960020b136a],
[0x108720b08673330d,0x7353137313067363,0x1b05a00105931721,0x351605d51500005e,0x2105895825845868,0xe45995801b904c1b,0x704b1b504a0001ba,0x6f859804c1b85501,0xb70271b50266f92e,0x6da2b500052c1ba,0x54b0095970010593,0x3905b2e259623956,0x31f89483a1915563,0xae0020b15762675,0x958be1b48f31e853,0xd2cf41555f5372ca],
[0x121e59623994c3aa,0x93a3829483a12135,0x1600021041705920,0xe5ed5df5f10af59d,0x836519f36319e0,0x36835e36036688,0xf59c0041b301f1b1,0x1e0001ba1b81b61,0xb46d059b00520707,0xb20b08c20d096209,0x8020f07973330d7,0x3932174133373531,0x3731306213516000,0x21058258458658a5,0x9205b59a00520707,0xb20908020f07920d],
[0x10052a66e50326c6,0x1b0005185370060,0x81b359f0020af3a,0xa0b134d5f017d5bb,0x1240b54c42c00079,0x4d23c9161fb2bf12,0x359b3415642e7749,0xa17120542b311f2,0xbd5757f44007bf3b,0xe0b34e42c34ea610,0x4ed64750300010b2,0xb42b62b82ba41705,0xb8f620759e005209,0xa220d08720b09c2,0x709a74834073631,0x674433859a23c588],
[0x12b712d2bd5757e9,0x3ee7e63ec7e23e57,0xd53d47c93cb7c73c,0xa7c53c826b4e50b3,0x4e446e5352c34ea6,0x164f06184f161a4f,0x26264f66354fa639,0x4fc63a4fd00010b2,0xb22b42b82ba41705,0xb20b5a20000032be,0x52ae6e102e6d20,0x2300053352400600,0x81b75a10000032d1,0x52a56ef03a6c40,0x1900051654100600,0x81b15a00000032c7],
[0x10ef2630e7261102,0x25d10076f3597933,0x9477336077135e77,0xf36c79038e7a43b2,0x78c38179a3a00ae0,0x20b135b2695775e,0x51665e21645de15b,0x5d11445c51375c31,0x355c11320b54c45f,0x65072c0007940228,0x92c20b92020591e2,0x491c2032bf13158,0xe32a57a30256e2f9,0x56c2f656a2f273c0,0x9372807371c06671,0xa06371805e5ec545],
[0x14ea0007777cc2bc,0x2b22b42b62ba0b44,0x175735a400836745,0xc36545b36345a361,0x45935f4583694350,0x8bc41b95a300,0x836745c36545b363,0x45a36145935f4581,0xb80041b75a11b15a,0x1b359f1b555b009,0x2e06f85983694351,0xbb43400743354010,0x55360f25250cf517,0xc75150c45190c85,0x4a1125320e9bc544,0x72660062650f425f],
[0x11073f87f0175369,0x4351bb4340074336,0x2e4f76244f56164f,0x6104ed60e4ec109,0x4e9643501000bc45,0x4110a2bd5a700836,0x7191365198363197,0x36119635f1958682,0x9a8882b300036850,0xd52d6da6ba0055a6,0x41b700f1b500e1,0xb300d1b100c0001b,0xa1b86bb5a50020af,0x3620b13635c913d2,0xc00079242072bf13,0xc2b91380b34e42c3],
[0x17373191bb434bc5,0x4462135160000095,0x8305b21020c5793b,0x43b63bf5885a9385,0x5df27493a21f9913,0xe158815946e53563,0x54fa0002bf417105,0xb17e35a859b1b50,0x181b703d6d12ad6c,0x32a46ef2d5008000,0x55a66bb5a56db5,0x720035671b957152,0xc14652213f51412e,0x50e12050c11a7dc3,0xd57d23d07c43c57b,0xe3bc7bc3b8104003],
[0x12650bc2630d3261,0xd225f0d125d0d07,0x8e38977c36776c35,0x378636d26b4e5000,0x91ba1b85bf5cf5,0xd95e12680af5ab0b,0x326857076734b267,0x4c00002b22b42b62,0xb800910a2ba5635b,0x90b55aa59b1b9571,0x6d12ad52c1c55221,0xbf8de3088d43001b,0x702e1b502d731077,0x72706f6e02c220a0,0x55331d520f08820,0x95242075238e531a],
[0x12905ed28a5e327b,0x5df2749a740599f3,0xf99953eb9913e326,0xb4e546e53564b505,0x6435016394fc6354,0xfa0005330b11075a,0xe0a574d34320c54c,0x21059e58c5882,0x605b5ad0041b104,0x21b70471b50461b3,0x456f52da6f72dc5,0x4610a54810c0007a,0x37a10091ba1b8267,0x5ac0301b459b1b70,0x206e32c66d12ad53,0x40ed5220cd266006],
[0x141600a0ae002415,0x4840b535c76e0c44,0x1348341148240f48,0x140d48040b47f419,0x4e60b34e4c714e30,0xb051556a5c126,0x75b00041b30411b1,0x3a6f22d76ee2d10,0x20000052ab6d059,0xb0000061ba0081b8,0x5415451b65221b45,0xaf00626957726310,0x32610f02670ea265,0xe825f0e525d0e40,0xb53b17a33af79b3a,0x379139178d3845f5],
[0x11999723c771a064,0x36659c7c51305162,0xa588e2c056b2f500,0x40007180610032be,0x51455b36145435f4,0x536e102d6c401a0b,0x15ae10b4c3369435,0x7433bc544526b4,0xe50b34e446e53562,0xe4f76184f16164f0,0x2bf2b22b42b62,0xb821100805f2ba10,0x75de5331b55b24c1,0x2685700002b22b42,0xb62b805f10a2ba26,0x60b55b120291c358],
[0x10c125f0bf25d0be,0x46d25691c35876e3,0x579722586354fa10,0x94e96164f0213516,0xc1b51426b4e546e5,0x3500005f56a20620,0x820c20e2662680af,0x5c15b30062650c62,0x630d32610d277035,0xd78636d25d53b0ae,0x225f53c2695770,0xb55b12675b05d826,0x898a3d77dd1485c2,0x25a5833099743c97,0x3007a7c713352c2b,0x25c025756d2f7888],
[0x17f94047f74017f3,0x3fc7eb3f0bc544b1,0x60032bc57a21351,0x664d50664b505649,0x50464550263d4fe1,0x94e900005f20620,0x820c20e1042be10a,0x5b53c71060037c51,0x3010b4c31053c661,0x64f01094e900005f,0x56a9722bf5b415a7,0xe33e258831d10600,0x37370861053c520a,0x57c51302114db2,0xbe4a810b51826000,0x64172022650c2263],
[0x14f36184f16164f0,0x6144ef6124ee6104,0xed0005a05152be10,0xb5b75838a652b6f8,0x5983694351bb4340,0x743354b0ac0094b,0xfbc544521000520b,0xa821351600005f2,0x620820c20e74e5b,0x61b48bf1b03be4d0,0x3b84b050c29b20a0,0x56bb0102114bf1b,0x858f00858352d147,0x8a652b6f85987dd5,0x6e54b1893694351b,0xb4340074337fb408],
[0x120c20e6da6ba54b,0x5a05152be5b80c42,0x6657676f35a0b000,0x20af3b3953244416,0x4a82695775eb1715,0xd914a5c31355c113,0x25bf12c0b54c45f6,0x50746d4a52c00072,0xbb1452b91382b712,0xd2b51252b311f2bd,0x5757ef3f67dd3d87,0xcd3ce7c73ca7c53c,0x87c33c47c13c17bf,0x3be0b34e4c1b5144,0x6e535cc74e72c34e,0xa64050062e4f761e],
[0x12b950b2b750a2b5,0x5092b35089725b47,0xfb18a7c513010b4c,0x346749d46549c463,0x49b46149a2be5b85,0x6b2f55140600094b,0xf0b34e46354fa109,0x4e946e5356164f0c,0xc74e700005f21100,0x636820620820c20e,0x6da6ba54b5a07195,0xb95a600400050c11,0xa0032af7bc3b852c,0x5811045b52bc57a1,0xb5b760e4ec00005,0xf008006368206208],
[0x12bf2b22b42b62b8,0x2ba2670b51075bc0,0x32be0052ab6e,0x102e6d00201b65af,0x80061ba1b85,0x335415451b45225b,0xb3d27d3140981262,0x5793015cf36b7260,0x7277c0ce6244f546,0xe53500005f2112bf,0x1072670b55235ba5,0xb30ae0022695770b,0x55b12675b00b15ae,0x53208973631d5891,0x5a7e33e21060035c,0x2572bb1871053c5],
[0x100836119335f192,0x36519f36319e87f2,0xaa88e2bf00200000,0x52ab6d059b1b755c,0x1b555b0000080061,0xba3681b851451c52,0x252e5305335bd5bb,0x1b55b25440a35400,0x9f53208974834274,0x433d73631d59b17c,0x5971775df2745891,0x5a5235ba7f53fe7f,0x13f89913e37e33e2,0x94bf46e5356475,0x36435016354fa00,0x5f2110061ba1b8],
[0x153108352f07f523,0x7251d06b7353157,0x333107273017212f,0xc58615158414d578,0x14057213b7e03dd7,0xde3d97d23d07cc3c,0xc1040031075bc10b,0x4c30094bf6354fa4,0x6e5356324f96304f,0x86244f561e4f3109,0x4e900005f2110061,0xba3681b85142bf2b,0x22b42b62b82ba267,0xb55be0041b302b1,0xb10296df2ba6dd2b,0x788c19d88a19b366],
[0x11094e9cc74e7000,0x5f2110061ba3681,0xb854b5a05145892b,0xf5c05a80b0002416,0x5494154840af3577,0x6b0b87670b20b55b,0xe76f0c37a4113411,0x48240f48140d4804,0xb47f0b34e4c714e,0x300005f2110061ba,0x3681b854b5142bf7,0xe32b22b42b62b82b,0xa1055c150c510267,0x5bf3e19902747e21,0x5a5de38858831d78,0xd0e97370895335bd],
[0x153c25d53b269577,0xb55b12675bf5110,0x5a50d0537152ee71,0x12e55df2745d8268,0x5c02575661275b82,0x4d56211c9913e198,0xa3d69723c67c03bf,0x96a3b97bc3b81040,0x31073e22bb1872b,0x950b2b750a2b5509,0x2b35087e215a7fb1,0x8a10b4c346749d46,0x549c46349b46149a,0x26b4e5c1b51446e5,0x356354fa62e4f761,0x64f06124ee60e4ec],
[0x17bf3be10a5c22bb,0x50d1074087fa5c10,0xb34e446e535cc74e,0x72c34ea61e4f3616,0x4f06124ee6104ed6,0x4d50600005f20620,0x820c20e54b5a056b,0x5142be5c33c57c51,0x2e1045b52bc57a61,0x64f000005f206208,0x20c20e5142be10a5,0xc257a2bd18910b40,0xa64d50600054b2be,0x7fa5c10062614db2,0x634dc2650e84175a,0x878d3840b057425f],
[0x1735315733310727,0x3017212fc5861515,0x8414d57814057213,0xb7e03dd7de3d97d2,0x3d07cc3cc0094bf6,0x324f96304f86244f,0x561e4f300005f211,0x61ba3681b85142,0xbf5331055c40020a,0xf3b30b135b953244,0x91c2034165182695,0x775c11320b54c45f,0x650746d4a52c0007,0x2b91382b712d2b51,0x252b311f2bd5757c,0xd3ce7c53c87c13c1],
[0x14ae3694351bb434,0x74330094bf3bd4,0x6f3bb46e3b746c3b,0x546bbc544546e535,0x6244f56475036435,0x16354fa1094e9cc,0x74e7c1b51400005f,0x2115c60062675462,0x634dc25f4da25d4d,0x94172092650cc261,0xcb92a36877c3670,0xae00226957726b4e,0x5c1b5140b34e4000,0x2110b05de5785cf0,0xb45c55bd53108352,0xf07f52307251d06b],
[0x154009f748342744,0x33d59b17c5971775,0xdf2740b15ae7f53f,0xe7f13f89913e3106,0x31055c41b555b5,0x3208973631d2bb18,0x72b950b2b750a2b5,0x5092b35085895c07,0xfb18a10b4c346749,0xd46549c46349b461,0x49a2be5c35150615,0x6a2f47195b95a134,0x654a5836bb5a56db,0x57274e5b68a652b6,0xf85981b95a320f4b,0x220d4b12094af207],
[0x12665b1009593000,0x5f2b22b42ba10a2,0xb65e25e62b85ec5f,0x5335905dd5e15eb,0xb55c900835f1a43,0x611a136719436519,0xf36319e89c2d2892,0x2c887e2a988e2bf0,0x53353754136852,0x30035c80000052c4,0x32be6e20306e10,0x2d00053300853400,0x61b55c75bc2665b1,0xb45c55ce2629803,0xd27d314057930172,0x60725225bb5440a3],
[0x10b34e446e535640,0x5006364fb6324f96,0x2e4f72135166354f,0xa6394fc63d4fe643,0x50100005f1075de5,0xe25e65ec5f05335c,0xa0041b302b1b7039,0x1b10386df2bb6ed2,0xd00040000035c852,0x25bb1b55c71b95a3,0x3694351bb4340074,0x3354410854010553,0x60f253f0ff5350ee,0x5310e2bc544779e3,0xac79a3a579039379,0x939f78f38d78b380],
[0x13f59923e798e3df,0x98a3d77ef16f7e51,0x5c7e11517dd14859,0x533758b324587315,0x5833097420997380,0x8e73408273007920,0xe00520709a20908f,0x74433d73a32920d0,0x8720b08659717759,0x116a58d16373631d,0x2be57a0b15ae5895,0x782bd1582b91722b,0x715f10b3e52bb156,0x2b51552b31547f13,0xf87eb3f07e73ea7e,0x33e22115c626b4e5],
[0x10d293436e78636d,0x25f53c25d53b40b5,0x102695776f859826,0xb4e500010a5de5e2,0x5ec0061ba8a72660,0xb45825d90af5cb21,0xd93b3834145497a4,0x11178c0e876b0b77,0x670b126400626754,0x641721241120f40f,0x20e40d20d40b20c2,0x630d32610d293436,0xe78636d25f53c25d,0x53b0ae0022695770,0xb55c95ea2855e027,0x65dc26f5d826899c],
[0x120b08620754b73a,0x32973631d5971775,0x8d16358915a26957,0x710b3e57f13f87e7,0x3ea7e33e22115c62,0x6b4e50b34e446e53,0x562e4f7213516635,0x4fa6394fc6435010,0x5f1075de5e25e,0xc0061ba8a72660b4,0x20c0582bf5cc5830,0x954d54b24341454,0x99535487a411176b,0xb77670b12640064,0x1721241120f40f20,0xe40d20d2630d3261],
[0x11bb434bc54317fb,0x4087f94047f74017,0xf33fc7eb3f026b4e,0x50b34e446e535632,0x4f96304f862e4f76,0x3d4fe64550264950,0x464b50564d506000,0x2101075de5e25ec5,0xf62c00068a72660b,0x42be5cd006263103,0x2610f02650e879b3,0xa379139178d3840b,0x20af5cb25f53c,0x25d53b5d826898a3,0xd77dd14858330973,0x7920e00520908f],
[0x17e33e22115c6635,0x4fa46e535cc74e70,0x5f1075de2b65e,0x22b85ec5f60061ba,0x8a72665ce0062631,0x32610f079b3a379,0x13910b00020af36d,0x7875402655375dc2,0x6f5da26c98e3df98,0xc3db7e11507df14b,0x5312bd52f2b925f5,0x3c25d53b6de02c6d,0xc02a5d82681b858f,0x98a3d752d1477dd5,0x6e0085832bc57954,0xb5c12695776f8598],
[0x173631d59717758d,0x16358915a2695776,0xf85981bb434bc543,0x17f13f87e73ea7e3,0x3e22115c60b34e44,0x6e53563e4ff6364f,0xb6324f96304f862e,0x4f72135166354fa6,0x394fc64350100005,0xf1075f60068a7267,0x2640b44172bf5cf2,0xe15622e40585cc71,0x152920d08773631d,0x58915a2be5cd0b55,0xb12c14a610b3e52b,0xb1562b51552b3154],
[0x13797a53b552c540,0xb00027865410af3,0x6e5e82825e02765d,0xc26f5da26c5d8268,0x99a3f39923e798e3,0xdf98c3db98a3d794,0x52317ed16c93d221,0x7e515c9392187e11,0x519372157df14d93,0x52127dd148593335,0x58b3245873155853,0x1058330974009773,0x808e73408273207e,0x73007920e0052070,0x9a20908f20d08720,0xb08674433d73a329],
[0x13f17eb3f09953eb,0x7e73ea9913e37e33,0xe22115c60b34e446,0xe53562e4f74194e6,0xc714e3cc74e76354,0xfa64d50664b50564,0x9504647503645502,0x64350163d4fe6394,0xfc00005f1075d000,0x41b70361b50301b3,0x2b1b10296eb2cf6,0xe32c66df2bd6dd2b,0x900858353c0fc534,0xed5300e152e0dc5,0x4b1131b957179639,0xc78e38c78a37f788],
[0x17dd56e5415a7008,0x5832bc57954b5c12,0xbf5cf41600a41548,0x40b53882650e878d,0xe94134834114824,0xf48140d48040b47,0xf2665ce8a652b6f8,0x5983694351bb434b,0xc54310072c15335c,0xa2c14a65f72985f1,0x28e5ed28a2b91725,0xe72805e327b2b715,0xf5df27410b3e59a9,0x4097fb4087f94047,0xf74019a33ff7f33f,0xc99f3f97f13f8999],
[0x133e5a0244596239,0x9523b39483a10ae0,0x20b13499141f856,0x22e47115292115c6,0xb34e400005f5ed5,0xf70b45b841720c5d,0x154e59723a58d227,0x58921f9493a493f3,0x9293b38520d53a58,0x22120b000253d2cf,0x5352c65312bd52f2,0xb950c29b9345410a,0xf36d6ea0376e2031,0x6de02c6dc02a6bb0,0x105d82687870d51b,0x858f98a3d752d147],
[0x15452c00072b9138,0x2b712d2b51252b31,0x1f2bf4c32bd5757c,0xd3ce7c53c87c13c1,0x7bf3be7bd3bb46e5,0x35cc74e72c34ea61,0xe4f36164f06124ee,0x6104ed60e4ec0000,0x5f2ba10b5d30020a,0xf3a10b1349949239,0x9141f859733e5622,0xe474409d71105020,0xc5d10b34e40005ed,0x5f70b405f5b84175,0xd25b62070a620f09,0xe20909b74f346745],
[0x10093c15170003b4,0x3bc3b63b83be3ba5,0xda0072c34ea0002b,0x42ba2c02b22b82b6,0x2bc2be5d900626b4,0xe500025c26626826,0x25e2642625d8005,0x21351600020c2062,0xa21020820e5d700,0x31094e900010610a,0x1045d60020b34e40,0xb40b00ae5d500,0x105d51500005a05e,0x585d45d24165182,0x695775b911e0b54c,0x45f650746d4a55ec],
[0x15d19825e626346e,0x5350005cf9805e52,0x6246e5350009815c,0xe5e426046e535000,0x5c997a5e325d46e5,0x350005c59765e225,0xb46e5350005c3974,0x5e125846e5350005,0xc19725e025546e53,0x50005bf9705df254,0x46e5350009715be5,0xde25146e5350005b,0xb96c5dd24d46e535,0x5b896b5dc00a4,0x194e600040e41240,0xc40a4104144165db],
[0x10009945e35f227a,0x46e5350005e29955,0xf127746e53500099,0x25e15f027646e535,0x5e09935ef2744,0x6e5350009905df5e,0xe27346e5350005de,0x9915ed27046e5350,0x98e5dd5ec26f46,0xe5350005dc98f5eb,0x26d46e53500098c5,0xdb5ea26c46e53500,0x5da98d5e926946e,0x53500098a5d95e82,0x6846e5350005d898,0xb5e726546e535000],
[0x14ec00096a1055fe,0x3b860e4ec0007bc1,0x55fd29846e53500,0x5f79a85fc29746e,0x5350005f69a95fb2,0x9046e5350009a65f,0x55fa28e46e535000,0x9a25f15f928d46e5,0x350005f09a35f828,0xb46e5350009a05ef,0x5f728a46e5350009,0x9e5ed5f628646e53,0x500099c5eb5f5283,0x46e53500099a5e95,0xf428046e53500099,0x85e75f327b46e535],
[0x14f10007c710b60a,0x3c86164f00007c51,0xb6093c56164f000,0x7c41056083c4614,0x4ef0007c310b6073,0xc36144ef00097010,0x56063c26144ef000,0x7c21056053c16124,0xee0007c110b6043b,0xf6124ee0007c0105,0x6033be6104ed0007,0xbf10b6023bc6104e,0xd0007be1056013bb,0x60e4ec0007bd10b6,0x3ba60e4ec00010,0x77bc96a5ff3b960e],
[0x14f800098c105616,0x3d862e4f70007dd1,0xb6153d762e4f700,0x1077dc98a6143d6,0x62e4f700098a1056,0x133d562e4f70007d,0xc1056123d46264f6,0x7d510b6113d36,0x244f50007d310b61,0x3d16244f5000980,0x10560f3d06244f50,0x7d210560e3ce61,0xe4f30007cd10b60d,0x3cc61e4f30007cc1,0x560c3cb61a4f200,0x7c910b60b3ca618],
[0x19957e76223e8636,0x4fb0007e510b6213,0xe66364fb00099210,0x56203e56354fa000,0x7e210b61f3e36354,0xfa00099110761e3e,0x26354fa0007e3107,0x61d3e16354fa0001,0x57e399161c3e063,0x24f90007e110b61b,0x3df6324f90001077,0xe098e61a3de6324f,0x900098e1056193dc,0x6304f80007df10b6,0x183db6304f800010,0x77de98c6173da630],
[0x110762e3f8643501,0x7f110762d3f76,0x435010001057f199,0xf62c3f6640500000,0x7ef10b62b3f463e4,0xff0007ed10b62a3f,0x263d4fe0007ea10b,0x6293f163d4fe0009,0x991076283f063d4f,0xe0007eb1076273ee,0x63a4fd0007e910b6,0x263ec6394fc0007e,0x610b6253eb6394fc,0x9951076243ea6,0x394fc0007e710762,0x33e96394fc000105],
[0x163a40564b505000,0x9a710763940464b5,0x50007f910763840,0x364b5050001059a7,0x7f96374026495040,0x7f610b63640164,0x95040007f7107635,0x4006475030007f41,0xb6343ff64750300,0x9a31076333fd645,0x5020009a11076323,0xfc6455020007f310,0x76313fb645502000,0x1059a17f36303fa6,0x435010007f010b62,0xf3f964350100099f],
[0x15140003b920d645,0x463c1b5140003b72,0xd644462c1b51400,0x3b520d643461c1b,0x51400005e20b3b96,0x4245fc1b51400005,0xe2093b764145ec1b,0x5140003b52096404,0x5dc1b51400005e3b,0x520763f40a64d506,0x7fa10b63e4096,0x4d5060009a910763,0xd40864d5060007fb,0x10763c40764d5060,0x1057fb9a963b40,0x664b5050007f810b],
[0x14612bf651499cc7,0x4e70004672bd6504,0x98cc74e70004652b,0xd64f497cc74e7000,0x4632bd64e496cc74,0xe70004612bd64d48,0x4c714e30000b4267,0x41564c470c1b5140,0x2113bf05e64b46,0x9c1b5140003bb20f,0x64a468c1b5140003,0xb920f649467c1b51,0x40003b720f648466,0xc1b5140003b520f6,0x47465c1b51400020,0xd05e3bb646464c1b],
[0x152213f51c139512,0x12a5415a7bc544b5,0x4b5c12bc57a00010,0xa7c37cd7d37dd7fa,0x2be65a50746e5350,0x5f62c16594a8c1,0xb5140002be46c268,0x4166584a5cc74e70,0x46d2c16574a4cc,0x74e700046b2c1656,0x49ecc74e700046b2,0xbf65549dcc74e700,0x4672bf65449ccc7,0x4e70004652bf6534,0x9bcc74e70004632b,0xf65249acc74e7000],
[0x16037be6017bc5fd,0x1045d610b5d32bb5,0xd1075d000005f65,0xc5d720f07920d069,0x20b05e2090582070,0x547313097212fc71,0x92f57152ee7132ea,0x58214857213b56a1,0x3056612756412221,0x15c600005f7bf7c1,0x7c57cd7dd2bf65b5,0x9b1b701d1b503c6d,0x12ad6cb2a86ee57b,0x85838a652b6f85,0x981b95713694351b,0xb4340072df52c146],
[0x17dd65e2e0008000,0x54a1880055a67fa6,0x5a50c11a7d260e7c,0x26057bc5fd0032af,0x52c1462bc57a0001,0xa2be0063686f97c,0xd7dd6da6ba10565d,0x55a60092e00,0x35676bb5a56db57,0x26f85981b9571369,0x4351bb4340074335,0x4a18852c14650e12,0x50c11abc544b7fa,0x65a2bc57a2bf65b7,0xdc6127d260e7cc60,0xc7c46087c26057c0],
[0x11df8df1c53be4d0,0x74509c5d85e705f6,0x5c00010a2bebc454,0x2b22b42b62b82ba,0x52c1b998b00953a5,0xe65ec21026420b66,0x30805a51e3b9642,0x73107705f65c0002,0xb8de58365f56e7f,0xb63c7f96387f7635,0x7f36317eb6271065,0xd610565d6bb5a56d,0xb5721b957152c146,0x6f85983694351bb4,0x34007433bc544b2b,0xc57a00010a2be7cd],
[0x100953a5e620c210,0x26420a2062086635,0x702690d72674c078,0x737400010a2b22b4,0x2b62b82ba0095d95,0x830b566259359132,0xd0b45900585d446d,0x26705b3065d85e70,0x5f65c00010a2be2b,0x22b42b62b82ba52c,0x98b0095e62647318,0xec58266133c59610,0x605a5d4268570059,0x32d2674c079a3a55,0x905930b459046d26,0x758365f8f31e88ed],
[0x10008de3b4207583,0x6651ee8fd1ef3bc5,0x943be58d00010a1b,0xa8a752c54a209664,0x3970b05d594222f0,0xaf36d41665878754,0x2695770b566246d,0x27959032f58c3270,0x5a5d405953f58266,0x18ed1df3be5da3bb,0x64a3b96493b76483,0xb564773e09573a09,0x17300793bd55220e,0x5d75d85e705f65c0,0x10a2be2b22b42b,0x62b82ba52c99498b],
[0x15df5ee00010a2be,0xbc45402b22b42b62,0xb82ba52c1b999099,0x49a698b00953a532,0x5e65ec50d52e5305,0x3453c2082642103b,0xf66733c59610605a,0x5d426857005932d2,0x674c079a3a559059,0x30b459046d267583,0x66574509a5d85e70,0x5f65c00010a2be2b,0x22b42b62b82ba52c,0x98b0095e65ec2648,0xde8ec8f23b420766,0x651c05b308731075],
[0x17dc66a5733be57e,0x92116696632,0x74ce20d4d13bf66,0x720b66000010a2be,0xbc45402b22b42b62,0xb82ba52c1b999099,0x49a698b00953a532,0x5e65ec50d52e5305,0x3453c20826421066,0x851f05b5ad59f28f,0x58226758d2795892,0x7246c65826954741,0x753a20c663207666,0x3bb1b13b51ae8f31,0xe88ed1df8df1c58b,0xe1b420b6605d85e7],
[0x15352c65312bd52f,0x2b950c29b5d85e75,0xf75fc5ed5f65e75f,0x35e35f25df5ee533,0x15853b57d6ea0376,0xe20316de02c6dc02,0xa6bb010008583003,0x2dd98a6149a963d9,0xa763999f62e99962,0x899562499161e7e3,0x61d1b858f54b5811,0x65d652d14710561,0x26f85981bb434007,0x4335415a7bc544b2,0xbc57a00010a2be2b,0x22b42b62b88a72ba],
[0x10a920b0a82090a7,0x2070a600021074e6,0x6c56e7fb63c7f963,0x87f76357f36317eb,0x6271065d610560c7,0xcd65e7dc66a2bb17,0x38a652b7f11742b9,0x50b2b750a2b55092,0xb35083694355415a,0x746765046564f463,0x64e46164dbc544b2,0xbc57a00010a2be66,0xb668265537211669,0x2096645dc5eb5da5,0xe998e61a98c6177e,0x11507df14b53d2cf],
[0x19533b64152110b0,0x5d59345410af36d7,0x8754026553752d57,0x11b859b5ed5f65e3,0x5f21b701d99f62c9,0x956226d12ad6cb2a,0x87f01777e6163522,0x1bf51c1bc59633b5,0x8c3278d43008ce2f,0xb74409e73a091727,0x7172106a2695772,0x116691bb4340002b,0xfbc41055735795d9,0x5db5dd0090b41b40,0x5b3bf5f67e35de20,0xf66d5d720f0aa20d],
[0x11b03b71af3b51ae,0x7fa18b8be2e35a03,0x4505a5d40592e171,0x152974e66c211669,0x1bb43405f65c0002,0xbfbc458310556356,0x75735795d95db5dd,0x90b41b01b42082,0xc66f01d1b659b6d,0x12ad6cb2a81b9571,0x5221bf51c1bc52c1,0xc58d43008ce2fb8d,0xe65f72706f721068,0x1bb434000bc45835,0x735790091b405b3b,0xf20b66e50f4175a8],
[0x13bb6463b96453b7,0x6443b56437310787,0x130552695771bb43,0x405f65c0002bfbc4,0x5831055655bf5cf5,0xd95e10090b474f20,0xd6700041b701d1b3,0x156cb2a86bf2a01,0xb957151c1bc5101b,0x752c1c58ce2fb8c2,0x2ed8de6657210677,0x150572065d720b66,0xe20f66d5df5ee991,0x61c7e215a5885a95,0xf75fc3be5da9a963,0xb3bd1b23bb1b13b9],
[0x16ee2d454b2e06f8,0x5981bb4342be66b0,0x5f65c00010a2b22b,0x42b62b82ba8a7bc4,0x5831055635b95655,0x675bf5735795cf5d,0x95db5dd5e1540009,0x67164c2665d84145,0xf41724526511126,0x311026110f25f10e,0x25d10d9533b67a53,0xb50b05d50af5ab1b,0x95715f75fc52c1c5,0x9a963b3be5da7fa1,0x8b3bd1b55a03458d,0xe3088c02e905a51f],
[0x153c25d53b41757c,0x9513b07a33af94b3,0xa89493a479b3a35f,0x55fa5ef5f75ed5f6,0x5df5ee0b05d59a76,0x379a163099f62c99,0x161c0af5ab7f8181,0x7f217a7f01777e21,0x5a1b957159e34359,0x833f59633b59032f,0x5a51d58852452c6,0x643b764174c0a474,0x60a074409b73e094,0x20866f20d67074e6,0x6c2695771b503c1b,0x103a0b55aa211669],
[0x157f21157e3bf673,0xbc456352c50c0,0x5b67552920d05000,0x21071167452920d,0x507102e38bf1b32,0x1164b05f65c00056,0x350c05b3bf673008,0x36319735f1953671,0xa73651a63611a588,0x82b389d2d3004000,0x32af0003680065,0x400086da52d67264,0xc4145db2665d840f,0x23d26110b40b23b4,0x1323641123540d23,0x426510426310325f],
[0x11a586829a89d2d3,0x400000329950c6,0x7652d6726bb5a56d,0xb5721b95a3009671,0x1bb434007433bc54,0x323691ad00010a2b,0x22b42b62b82ba8a7,0x5831055635b95655,0x675bf5735795cf5d,0x95db5dd5e1540677,0x5221053f7102e10,0x585d405b67505f65,0xc000bc458356352c,0x50c6765da3bd1b23,0xbb1b13b91b03b71a,0xf8be2e37116743b5],
[0x100054b74e67c0ac,0x2105ad74f3452075,0x4b05a5d405f65c00,0x54b58858c59659e,0x5a005867b5da3bd1,0xb23bb1b13b91b03b,0x71af3b51ae8be2e3,0x3bf67305a5d40592,0xe171167905f65c00,0x50c56367a529211,0x5220d05000050c7,0x1167900836719136,0x519036318f36118e,0x35f18d0003688696,0x7800836318f35f18,0xd3671a73651a6361],
[0x100454b67f67d5a1,0x18b59f1815971775,0x8d16358915a7fb63,0xc7f96387f162d7e7,0x6237e361d1065d61,0x55fd7bd11c56367,0xa50d29a6bb5a51b9,0x5a30092e054a2de6,0xf85981bb4342be66,0xb00010a8a7bc4868,0x567e5da3bf1f03,0xbd1ee3bb1ed3b91e,0xc3b71eb3b51ea8fd,0x34474e67c05867b0,0x58858c59654b59,0xe5a067d66c2110ac],
[0x12b22b42b62b82ba,0xbc40090596815462,0x665d84171f72650b,0x12630b02610af25f,0xae25d0ad9143487,0x663470005625de5b,0x92680af68067d5a1,0x18b59f1815971775,0x8d16358915a7fb63,0xc7f96387f162d7e7,0x6237e361d1065d61,0x55fd7bd11c56367,0xa50d2996bb5a5002,0x1b95a30092e06,0xf85981bb43400743,0x32be66b00010abc4],
[0x110325f1016e02c2,0x79f3ab7913919513,0xb07a33af94b3a879,0xd3a79493a479b3a3,0x5335ae0b05d50af6,0x802695770b55935b,0x85dc5f55fa5f15f9,0x5ef5f75ed5f65e75,0xf359116a5e35f25d,0xf5ee96a5ff9a7639,0x9a36339a163299f6,0x2e9996287eb62799,0x562499161e1065d6,0x1055fd7bd11c5632,0xe17116742116691b,0xb4342be66b00010a],
[0x154b67f00567e869,0x6786f85981bb4340,0x7433bc54323691a,0xd2be66b05f65c000,0x10a2b22b42b62b82,0xba8a76825e75d954,0x198a6149352127dd,0x14878754058353f5,0x2d5711b80041b104,0x1b30326f22d86e4,0x2c94165db5451095,0x370f341564c2665d,0x81b702e1b502d40f,0x23d26110b40b23b2,0x5d10741323641123,0x540d234265104263],
[0x11ae20d670540677,0xb55aa8be2e35f75,0xfc5e05ef5dc5eb5d,0xa5e95d85e7582148,0x5ce5e45781405721,0x3b5be5de56612756,0x41225b85dc56211c,0x9a963b99262098e6,0x1998c61698a6137d,0xc61298060f7d260e,0x7cc60c9706067c06,0x37be60196a5fe7b,0xc5fd1045d610763c,0x7fa18b5a034505a5,0xd405968171167474,0xe66c211669008583],
[0x13bf446211445006,0x4312be66b00010ab,0xc56855d405b2e305,0x92e105f65c000710,0x8be5636845da3bd1,0xb23bb1b13b91b03b,0x71af3b51ae0003be,0x8bf6835d826764c2,0x6511126311026110,0xf25f10e25d10d414,0x50f9533b67a53b54,0x175a80b05d57e215,0xa0af5ab5885a91b9,0x3e3be5da6ef2d52,0x695773bd1b23bb1b,0x13b91b03b71af3b5],
[0x162a7e66257e5621,0x7e261f7e161b7df6,0x187dd61510a6822b,0x950b2b750a2b5509,0x2b35084676544656,0x5346365246165121,0x157e05f65c2bb686,0x3be8a72bf6876,0x1d10650d7e215600,0x2bb68667d5a118b,0x59f18159717758d1,0x635895787fb63c7f,0x96387f162d7e7623,0x1065d61055fd7bd1,0x1c5636848bf68371,0x167454a2df5322c1],
[0x120709a20908f3bb,0x1db3b71da20d0872,0xb0868f233974433,0x873a3258e8326736,0x31605f65c0003be5,0x8959758d0596885d,0xa3bd5523b51e5207,0x9a20908f3b71da2,0xd08720b0868f233,0x974433873a3258e8,0x3267363163bb1d23,0xb91d10585d48e459,0x905b59a596176593,0x16d58c16258b15d5,0x8815958715258514,0xe5831497f062f7ed],
[0x13ae7a03ad79038e,0x78c38179a3a01b94,0xcf1b54cb1b74cd73,0x408071605c714058,0xae5d52085d70b13,0x5b20709a93c22291,0xc20374433c58a322,0x56a2f320f64920d6,0x458f31e68e61d68c,0x61b92695771bb434,0x743321157e0003,0xbebc45ed0b45bc5b,0xe5c05dc5df5e05e3,0x5e75f35f54175970,0x5b20a3b96895da3b,0xd5523b91e63b51e5],
[0x10b1371944232940,0x22893c2229362169,0x3421359233458e32,0xb58a32258430e582,0x3078ee1e18ea1dd8,0xe61d78e01c88de1c,0x42695776f8598369,0x4351bb4340074332,0xbb686000bc41042b,0x22b42b62b85ed5f7,0xb45d85da5df5e05,0xe35e45e85f141793,0xb05b3bd68a5d8265,0xec2675ac25f0ef2,0x630e726110225d10,0x858878f38a7a2],
[0x11a335f19a3611a2,0x3631a03671998992,0xce88b2b88952cb89,0x12c58892b2004000,0x35c85225bb1b95,0xa31b55c70092e053,0xd0fd52f0dd5390f5,0x5350ee52d0d65441,0x85360f254a11254,0x1055320e92665d8,0x2650ec25f0ef2630,0xe726110279739a25,0xd54378937678736f,0x79339478f38a79e3,0xa979038e78c3817a,0x43b279a3a00ae5d5],
[0x138e78c38179a3a0,0x1b54ca1b94ce0ae5,0xd52065d70b136426,0x30c994423220908f,0x92a20a9242077775,0xa459233473a32857,0x82ff5722fa20d646,0x20f64a8ee1e08e91,0xdb8d41be8ce1bb26,0x95771bb434007433,0x21157e2bb68605f6,0x5c0003bebc47cc2b,0xc2b22b42b65ed0b4,0x5c85ce5df5e35e85,0xf15f35f541758d05,0xb20a3bb68b008365],
[0x157e2bb68605f65c,0x3bebc410b1042,0xb22b42b65f70b45c,0x85bc5be5c05ce5d8,0x5da5dc5df5e05e35,0xe45e75e85f15f35f,0x541758959758d68d,0x5d720763f20f6472,0xd64320964005f65,0xc00021020a3b568c,0x5bb5230ce0095ac5,0x441085401055320e,0x92665d82650fb25f,0xef26110225d1007,0x7d36979739a7a23a,0xe7a03ad79e3a9790],
[0x15d50af38f93f226,0x58d68d2695772115,0x7e05f65c0003bebc,0x48a710b1042b22b4,0x2b65f70b45c85bc5,0xbe5c05c25ce5d85d,0xa5dc5df5e05e35e4,0x5e75e85ea5f15f35,0xf541758959768e5d,0x720759e20964120f,0x64820d6448f71e93,0xb65da3b568c3bb68,0xb3bd68a3b968920b,0x5a205a5d40596889,0x3a21f5ec5452b913,0x82bd5757cd60d211],
[0x15e45e75e85ea5f1,0x5f35f54175896900,0x987433362065528f,0x1e405f65c000594,0x20805920a20c3bd6,0x8f5da3b76483bd55,0x220e5d720709a20d,0x8720b0867443387,0x363163bb1d23b91d,0x10585d48e459905b,0x59a20958d3b557f5,0x9323258b22258721,0x958521658321352d,0xd694539b93d38b9,0x3937e93737893537,0x17873702665760b0],
[0x11d23b91d10585d4,0x8e459905b59a2095,0x8d3b557f59523359,0x323258b222587219,0x58521658321352d0,0xd656920094739e94,0x539b93d38b93937e,0x9373789353717873,0x7091b3562665760b,0x5d50af3a1949239,0x59768e2695772115,0x7e05f65c0003bebc,0x48a710b1042b22b4,0x2b65ed5f70b45c85,0xbc5be5c05c25ce5d,0x85da5dc5df5e05e3],
[0x111f1055fd2bd575,0x7f863a7f66367f46,0x347ef62b7ed62a7e,0xa6297e96267e6625,0x7e56217e261f7e16,0x1b7df6187dd6157d,0x36107cd60d7c760a,0x7c56097c36077c16,0x47bf6027bd60010,0xa66b2bf6878a652b,0x3694351bb4340074,0x332bb6860003bebc,0x469105b2065d7717,0x2ef20f6488c41b83,0xb65da3bd68f20d08,0x720b0867363163bb],
[0x178b37d789377787,0x37077d36a7773637,0x6f35a76934c26657,0x60b05d50af38293b,0x21e5896904165182,0x695775f41825f217,0xf5f017d5eb1715e9,0x16e5e616b5e51665,0xe21645e115e5de15,0xb5dd1535db14f5d9,0x14a5cf1425c31355,0xc11325bf12c5bd12,0x95bb1245c913d0b5,0x4c45f665946d6575,0xec5452c05d92b913,0x82b712d2b51252b3],
[0x126110225d10093e,0x38f79038e93a3827,0x8c3819483a179a3a,0xae5d50b15765eb,0x1715e916e5e115e5,0xdd1535db14f5d914,0xa5c31355bf12c269,0x57721157e05f65c0,0x3be2667c27c67d,0xc7de7e07e47ec7ee,0x5ed4170b45df5e32,0xc16925bd00959754,0xa58f1b95655320e9,0x5310e252d0d65150,0xc450f0b55230ce51,0xd0ca52f0dd78c386],
[0x16945d405968805b,0x59a59617659316d5,0x8c16258b15d58815,0x958715258514e583,0x14921157e05f65c0,0x3be7dc7de7e07e,0x37e47e77ec7f12bf,0x69359a59323258b2,0x2258721958521658,0x321394539a93d38a,0x93937c9373769353,0x6f05a5d47960fb78,0xe0ec78a0e07880db,0x7860d40596882645,0xd858c22625f0ef58,0x821e2630e7596239],
[0x100769764b05f65c,0x3be6940002116964,0x463be694000bc569,0x5518417692269577,0x5e21645de15b0b54,0xc446d6572c05d92b,0xf6935ec5452b9138,0x2b712d2b51252b31,0x1f7f062f7ef62b7e,0xd62a7e66257e5621,0x7e261f7e161b7df6,0x187dd6157cd60d7c,0x760a7c56097c3607,0x7c16047bf60210a6,0x852bd44b267447bc,0x46912bb6860003be],
[0x12b22b42b62b846a,0xb45be5c25ce5d85,0xdf5ea41705920a20,0xc53320654159258a,0x58258458658d69d0,0x83651a336119c35,0xf19a3631a0367199,0x8992ce88d2bc88b2,0xb88912c58892b236,0x969900052c52e530,0x53453c00569c52b3,0x696990008a669b59,0x81bb6980006f869a,0x435bc56950003696,0x99434bc56950001b,0xb698433bc5695000],
[0x10b169e0041b3032,0x1b103a1b702e6e42,0xc76ee2d16e02be00,0x200000569c1b95a3,0x1b55c700959754a5,0x9653d1e35351d953,0x11ce52f1ca52d1c6,0x8ef3328e73208e33,0x128e130c8df30574,0x9773808e734082,0x73207e73007920e5,0xd720908f5361dc73,0xa3258e83261bb698,0x7697bc569505f6,0x5c2bb6868a669b3b,0xe69421169600010b],
[0x10005e04170590af,0x73926753569f5975,0x4a5960085bd1b956,0x55310e252d0d6523,0xce5150c450f0b55,0x1d0ca52f0dd78b37,0xd78937778737077d,0x36a77736376f35a7,0x6934c26657626957,0x71bb69805f65c2bb,0x6868a669b3be6943,0x69699007697bc569,0x500010b2b22b42b6,0x2b846a0b45c85ba5,0xbe5c05c25ce5d85d,0xa5dc5df5ea417533],
[0x15ce5d85df5e05e8,0x5ea41705920a20c5,0x330af25c26026225,0xe58d739206541582,0x5845866a10fd7973,0x9a53c1e29442328e,0xe33159269d58b31f,0x8e71d853569f3be6,0x9400010b2b22b42b,0x62b846a0b45be5c2,0x5ce5d85df5e05e85,0xea41705920a20c53,0x30af58d739206541,0x5825845862676a02,0x2293d38a58a32078,0xe0ee8e61d93be694],
[0x12b846a0b45be5c2,0x5ce5d85da5df5e05,0xe85ea41705920a20,0xc5330af25c260262,0x25e58d7392065415,0x862656a35d82670e,0x22650e078b37c530,0x1cd9382198e23113,0xbe6940005dc26841,0x70590af25c260262,0x25e5876a269d5932,0x3258b22294539a93,0xd38a7960fb78e0ec,0x2645d82676a02695,0x7700010b2b22b42b,0x62b846a0b45be5c2],
[0x169e5321d420d087,0x20b0868e43177363,0x162695775ec54521,0x16963be6942bb686,0x10b2b22b42b62,0xb846a0b45c85ba5b,0xe5c05c25ce5d85da,0x5dc5df5e05e35e85,0xea5f14175890596a,0x50dd78937652e1c9,0x9362168e030b3be6,0x940005da4170590a,0xf2675856a46a1585,0x2165832139373769,0x3536f7880db7860d,0x400010b2b22b42b6],
[0x108a1b95a3007697,0x3696991bb6982116,0x96bc56950005d85d,0xa5dc5e05e841705b,0x20a5330af2675415,0x375450087396a636,0xf7860d693421352c,0x53f5826a15856a42,0x665d82656a35876a,0x25401e82070548f2,0x33973808e7130565,0x8c22625f0ef2630e,0x759623926110225d,0x10020e59d93e38f7,0x9038e78c3819483a,0x179a3a00ae5d50b1],
[0x11b95a30076971bb,0x698bc56950005c45,0xce41705b5330af26,0x75415450082096a7,0x569c0035c85,0x3d0fd5310e252f0d,0xd52d0d65225bb797,0x39a78b37c7893767,0x8736f1b55c794423,0x2938219936216934,0x2135350ee5923335,0x8631358430d58230,0x678f38a740097734,0x8273207e7300799,0x3c22220e5d758a32,0x120d08d20908b207],
[0x12676a90000032be,0x52a56e102d6c40,0x1a1b45bb5230ce51,0x70c777d36977135e,0x92a20a91e2045782,0xfe56c2f672606d71,0xa0621b95a3007697,0x1bb698bc56950005,0xc25ce41705b5330a,0xf267541545008207,0x6a80000032be0052,0xa66e102d6c601c1b,0x45bb5230ce5190c8,0x77d36977336092a2,0xa9202055782fe56,0xe2f972606e71c065],
[0x105b5336aa000003,0x2be0052ae6e102d6,0xd20221b45bb5250c,0xf5230ce77f36c77d,0x36992c20b92a20a5,0x7a3025782fe72807,0x472607020c5d7207,0x6a82096a720f08e7,0x396a61b95a30092e,0x5441085360f254a,0x1125401050076971,0xbb698211696bc569,0x56f869a0005c25c4,0x5ce5d05d85da5dc5,0xe05e841705b20a53,0x30af79b7a579179f],
[0x158321394539a93d,0x38a93937c9373769,0x3536f7960fb78e0e,0xc78a0e07880db786,0xd42645d82676a92,0x5f0ef2630e726110,0x225d10079e3a9790,0x38e78c3817a43b27,0x9a3a00ae5d50b169,0xe20b5a22695775ec,0x5452116962bb6860,0x10b2b22b42b62b,0x846a5f70b45c85ba,0x5be5c05c25c45ce5,0xd05d85da5dc5df5e,0x5e35e85ea5f1417],
[0x15be5c05c25c45ce,0x5d05d85da5dc5df5,0xe05e35e85ea5f141,0x75896ac599587219,0x5852165832139393,0x7c93737693536f78,0xa0e07880db7860d4,0x2645d825f0ef2670,0xe92630e726110225,0xd10079038e78c381,0x79a3a08e51d42116,0x9605f65c3be69400,0x5ed5d85da5dc5df,0x5e32684175895320,0xaf6ab59a59323258,0xb222587219585216],
[0x17ef62b7ed62a7e6,0x6257e56217e261f7,0xe161b7df6187dd61,0x57d56117d36107cd,0x60d7c960b7c760a7,0xc56097c36077bf60,0x200010b2b42c16ad,0x5995872195852165,0x8321393937e93737,0x89353710b05d50af,0x6ab8e51d45336aa0,0x5a5d40596a526957,0x75ec54521169605f,0x65c3be6942bb6860,0x10b2b22b42b62b,0x846a5f70b45c85ba],
[0x16077c16047bf602,0x3be69405f65c2116,0x962bb68600010b6a,0xe0e953369e78c386,0x2665760b05d50af3,0x8293b21e5896ac41,0x65182695775f017d,0x5eb1715e916e5e21,0x645e115e5de15b5d,0xd1535db14f5d914a,0x5d11445cf1425c51,0x375c31355c11325b,0xf12c5bb1245c913d,0xb54c45f665946d6,0x5746b6562b91382b,0x712d2b311f7f4634],
[0x159517059316d58c,0x16258b15d5881595,0x8715258514e58314,0x957b143579141573,0x13c56f13656d1345,0x6b13156912b56512,0x346c4be46b6552be,0x5d92c16ad2b91382,0xb712d2b51252b311,0xf2bd5757fa63e7f4,0x6347f062f7ef62b7,0xed62a7e66257e562,0x17e261f7e161b7df,0x6187dd6157d56117,0xd36107cd60d7c960,0xb7c760a7c56097c3],
[0x13257363165f05f8,0x5eb5f55e95f45e25,0xf10585d45e15f05d,0xe5ed5dd5ec5db5ea,0x5d95e85d15e65cf5,0xe55c95e35c55e25c,0x35e15c15e05bf5df,0x5bb5dd5f65fb9a22,0x8c99d28499b28199,0x427905b59a993275,0x99027298f26e98d2,0x6b98b26798326498,0x126197b25e97725c,0x9752599732569712,0x5396d24f9a82965a,0x18a59a17b596176],
[0x14676b30002b96b7,0x50a4656b20002b76,0xb65094636b10002b,0x56b55084616b0000,0x2b36b46542be6af0,0x4676b36532be6a,0xf0004656b26522be,0x6af0004636b16512,0xbe6af0004616b066,0xb10b6ae0002be6af,0x5402691142651117,0x863737a53b752d1c,0x60b46ac8df305416,0x55773007920e5d72,0x709a20908f20d08,0x720b08674433873a],
[0x168210b,0x6ae2b36b42b56b58,0xa669b2bb6862b76b,0x62b96b70006b850b]]

def B0cP : List Nat := List.map fw (B0cP_0)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem B0unsat : ¬ FormulaSat B0F :=
  checkW_sound B0F (unpack 12 B0cK) 12 B0cP (by decide +kernel)

theorem L0 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 g0 t → 5 ≤ t :=
  size_of_unsat2 5 4 g0 B0rows (by decide) B0unsat

def g1 (x : Fin 5 → Bool) : Bool := (56034303 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def B1rows : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31]

def B1F : List (List ℕ) := enc2 5 4 (rowFun 5 g1) B1rows

set_option maxRecDepth 100000 in
def B1cK_0 : List (List Nat) := [
[0x1024000023000022,0x2102000001f01e0,0x1d01c01b00000001,0xa000000019000000,0x180000000000000,0x0,0x17000,0x0,0x1600000000001500,0x0,0x140000000000,0x1300000000000,0x12000011,0x1000f00e00d00c0,0xb00a00900800700,0x6005004003002001],
[0x100000000003c03b,0x3a0000000,0x0,0x39000000000000,0x380000,0x3703600,0x0,0x350340330,0x3203100000000000,0x30000000000000,0x2f00002e0,0x2,0xd000000000000000,0x2c02b0,0x2a02,0x9000028027026025],
[0x105e05d000000000,0x5c0000000000,0x5b00005a00005900,0x58057056000000,0x550,0x5405305205,0x105004f04e000000,0x4d04c04b04a0,0x4900004804704604,0x5044043042000000,0x410000000,0x0,0x40000,0x0,0x3f00,0x3e03d],
[0x100007e00007d000,0x7c0000000000000,0x7b07a00000,0x0,0x790780000000000,0x7700000000000007,0x6000075074073072,0x7107006f0000000,0x6,0xe00006d06c06b06a,0x690680670000660,0x0,0x65000064063,0x620610600000000,0x0,0x5f000],
[0x109e09d00009c09b,0x9a0000990,0x9800000009700,0x96000095094,0x930000000000,0x9200000000,0x9100009000008f,0x0,0x8,0xe00000008d000000,0x8c0000,0x8b00000000000008,0xa089088087086085,0x840830,0x8208108000007f00,0x0],
[0x10000000000b90b8,0xb70000000,0xb600000,0x0,0xb50000000,0xb400000000,0xb3000000000,0xb20000b10,0xb00af0ae0ad0ac0a,0xb0aa0a90000a8000,0xa70a60a50a40a30,0x0,0x0,0xa20a10a000009f0,0x0,0x0],
[0x1000000000000000,0xd30000d20d10,0xd00cf0ce0cd0cc00,0xcb000000,0xca0000,0xc90c80c70c60c,0x50c40c30c2000000,0xc10000c00000,0x0,0xbf0000000be000,0x0,0x0,0xbd,0xbc0000000000000,0xbb0b,0xa000000000000000],
[0x10000000000000e6,0xe50000e40000000,0x0,0xe3000000000,0xe20000e10e00df0,0xde0dd0dc0db00000,0xda000000000,0x0,0xd90000000d800,0x0,0xd70000d60000000,0xd,0x5000000000000000,0x0,0xd400,0x0],
[0x1000000000000000,0x0,0x0,0x0,0x0,0xf000000000,0x0,0xef0ee0,0x0,0xed000000000000,0x0,0xec0eb0e,0xa0e90000000000e8,0x0,0xe700,0x0],
[0x1000000112000000,0x0,0x11100011010f10,0xe10d00000010c000,0x10b0000000,0x0,0x10a000,0x1091081071060000,0x10500000010,0x4000103102000101,0x1000,0xff0000fe0fd0f,0xc0fb0fa0f90f80f7,0xf60000000000f50,0xf40f30000f20f100,0x0],
[0x100013012f12e12d,0x12c00000012b0000,0x12a00,0x129000000000000,0x1280000001271,0x2612512412312212,0x112011f11e00011d,0x11c0000000,0x0,0x11b00011a119118,0x1170001160000000,0x0,0x0,0x1150000,0x11400000000000,0x113],
[0x1000000144143142,0x14114013f0000000,0x13e00000,0x0,0x13d0,0x13c00000000,0x0,0x13b00013a1391381,0x3700000000000000,0x136000,0x1350000000000000,0x13,0x4000133000000000,0x0,0x13200013100000,0x0],
[0x1000000000000150,0x14f0000000000,0x14e00,0x14d000000000,0x0,0x14c00000,0x0,0x14b0000,0x0,0x14a000000,0x0,0x14,0x9148000147000000,0x1,0x4600000014500000,0x0],
[0x1000000000000000,0x15c0,0x15b00000015,0xa000000000159000,0x1581571561550000,0x15415300000,0x0,0x0,0x0,0x0,0x1520000000000000,0x0,0x0,0x0,0x15100000,0x0],
[0x100000000000016b,0x1,0x6a00000000000000,0x0,0x1690000,0x16800,0x167166000,0x1650000000001640,0x16316,0x2161000000000000,0x1,0x6015f00000000000,0x0,0x0,0x0,0x15e00015d],
[0x117a179178177000,0x0,0x0,0x0,0x0,0x0,0x176000,0x1751,0x7400000000000017,0x3000000000000000,0x0,0x17200000000000,0x171170000000,0x0,0x16f16e16,0xd16c000000000000],
[0x100000019119018f,0x18e18d18c18b0000,0x18a00018900000,0x188000,0x0,0x0,0x187000,0x1860000000000,0x18500000018400,0x183000,0x0,0x18,0x2000000181180000,0x17f0000001,0x7e17d00000000000,0x17c17b],
[0x10001ae1ad1ac000,0x1ab0,0x1a,0xa1a91a81a70001a6,0x1a50000000001a40,0x0,0x1a31a2000000000,0x1a11a00000,0x19,0xf000000000000000,0x19e0000000,0x19d00000000019,0xc00000000019b000,0x19a1991981,0x9719619500000019,0x4000000193000192],
[0x11c11c01bf0001be,0x1bd1bc1bb1ba1,0xb900000000000000,0x1b8,0x0,0x0,0x1b7,0x1b61b50000000,0x1b40001b31b,0x2000000000000000,0x1b10000000000000,0x0,0x1b0,0x0,0x0,0x1af],
[0x11d60000001d51d4,0x0,0x0,0x1d3000,0x0,0x1d200000,0x0,0x1d10000000,0x1d00001cf00000,0x1ce000000000,0x0,0x1cd1cc0000001c,0xb0000001ca000000,0x1c90000000001c80,0x1c70001c,0x61c50001c41c31c2],
[0x10000000000001ee,0x1ed1ec1,0xeb1ea1e90001e800,0x0,0x0,0x1e,0x70000000000001e6,0x0,0x1e51e41e300,0x1e21e11e0000,0x1df0000000000,0x0,0x1de1dd1dc0001db,0x1da0000000001,0xd91d800000000000,0x1d7],
[0x1000000000000000,0x1,0xfc00000000000000,0x0,0x0,0x0,0x0,0x1fb1fa0,0x1f900000000000,0x1f8000000000,0x0,0x1f71f61f50001f,0x41f30001f2000000,0x1f10000000000000,0x1f,0x1ef000000000000],
[0x121121000020f000,0x0,0x20e20d00020,0xc00020b20a209208,0x2072060000002050,0x20420320220,0x1200000000000000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1ff0001fe00,0x1fd],
[0x100021c21b00021a,0x0,0x0,0x0,0x2,0x1900000000000000,0x0,0x2180000000000,0x0,0x217216000215,0x0,0x0,0x0,0x2142,0x1300021200000000,0x0],
[0x100000022a000000,0x0,0x22900,0x0,0x2,0x2800000000000000,0x0,0x2272262250002,0x2400000000000000,0x223000000,0x2,0x2200000000022122,0x21f00021e000000,0x0,0x21d00000000000,0x0],
[0x1000000000000236,0x0,0x23,0x5000000000000000,0x0,0x23400000000,0x0,0x2332322310,0x23000000000000,0x0,0x0,0x0,0x22f000000000000,0x0,0x22e22d00022c00,0x22b000000000000],
[0x1000000000000000,0x0,0x0,0x0,0x0,0x23b00000000,0x0,0x23a0000,0x0,0x0,0x2390000000000000,0x0,0x238000000000,0x0,0x23700000000,0x0],
[0x1000254000000000,0x2530000000002,0x5200000000000025,0x1000000000250000,0x24f24e0000,0x0,0x24d000000000,0x24c00000000024b2,0x4a00000000024900,0x248000,0x2472462,0x4500000000000024,0x4000243242241000,0x24023f23e2,0x3d23c00000000000,0x0],
[0x1271000000000000,0x2700000000000,0x26,0xf00000000000026e,0x26d0000,0x26c00000,0x26b26a269000000,0x2682672662650002,0x6400000000026326,0x2000000000261260,0x25f00025e25d25c2,0x5b25a00000000000,0x259000000000258,0x2572560,0x25500000000000,0x0],
[0x1287000000000286,0x2850000000000,0x28400000,0x283000,0x0,0x28,0x2281000000000000,0x2,0x8027f27e00000000,0x0,0x27d27c00027b2,0x7a27927827700000,0x276,0x2750000,0x27427300000,0x272000000000],
[0x129d00000000029c,0x29b00000029a2990,0x29829729600000,0x295294000293,0x29229129000028f0,0x28e00,0x28d00000028c,0x0,0x0,0x28b000000,0x0,0x0,0x28a,0x0,0x28900000,0x288000000],
[0x12c20002c12c02bf,0x2be2bd2bc0000000,0x2bb2ba2b900,0x2b82b72b62b5,0x2b42b32b22b12b02,0xaf0000000002ae00,0x2ad0002ac000,0x2ab0002aa0000,0x2a900000000000,0x0,0x2a80000002a72a62,0xa50000000002a400,0x2a32a2000000,0x2a10000002,0xa000029f00000000,0x29e],
[0x10000000000002e2,0x2e12e02df2,0xde0002dd00000000,0x2dc000000,0x2db0002da2d92,0xd82d72d62d500000,0x2d42d32d2,0x2d10000000,0x2d00000002cf00,0x2ce0000000002cd,0x2cc0002cb2ca0000,0x2c92c,0x8000000000000000,0x2c72c60000,0x2c500000000,0x2c40000002c3],
[0x10000000002f12f0,0x0,0x0,0x0,0x2ef0000000000,0x0,0x0,0x2ee0000,0x2ed0000002e,0xc2eb2ea0000002e9,0x2e80,0x2e72e62e500000,0x0,0x2e40000000000000,0x2e300000000,0x0],
[0x1000000310000000,0x30f30e00030d0,0x0,0x0,0x3,0xc00030b00000000,0x30a000,0x3093080000000003,0x730600000030500,0x304000,0x3030000003020000,0x3013002ff2f,0xe0002fd000000000,0x2fc2fb2fa0000002,0xf92f80002f72f62f,0x50002f42f32f2000],
[0x1000334000333000,0x3320,0x33100000033,0x32f32e,0x32d32c0000000000,0x32b32a00,0x0,0x3293280000000000,0x32700,0x326325,0x3243233223213,0x2031f00000000000,0x31e31d31c000000,0x31b31a3193183173,0x1631531431300000,0x312000000311],
[0x1000000000000000,0x34d0000000000,0x34,0xc34b00000034a000,0x3493480,0x34700000034,0x6000000000000000,0x3,0x4500000000034400,0x343000,0x3420003,0x4100034033f00000,0x33e00000000033d,0x33c3,0x3b00033a33933833,0x7336335000000000],
[0x1000000000365364,0x3630000003620000,0x36136035f00,0x0,0x35e0000003,0x5d00000000035c35,0xb35a000000359000,0x3583570,0x35600000000,0x355354353352000,0x35135000034f3,0x4e00000000000000,0x0,0x0,0x0,0x0],
[0x100000000000037f,0x37e0000000000000,0x37d37c00,0x37b000,0x37a3793780000,0x37,0x7376375000000000,0x3743730003723713,0x7000000036f00000,0x36e000000000000,0x36d00000036c0,0x36b36a00,0x0,0x3690000,0x36,0x8367366000000000],
[0x1000000399000000,0x3983970,0x39600000,0x395,0x3940000003,0x9339239100000039,0x0,0x38f38e00038d0,0x38c38b38a00,0x389000000000,0x3,0x8800000038700000,0x386000,0x3850000000003,0x8438300000000000,0x382381380000000],
[0x1000000000000000,0x3af3ae0000000,0x3ad3ac3ab3aa3a,0x93a80003a7000000,0x3a63a53a40000000,0x0,0x0,0x3a30000,0x0,0x0,0x3a23,0xa100000000000000,0x3a039f39e,0x39d0000000,0x39c39,0xb00000000039a000],
[0x10000000003bc000,0x3,0xbb3ba3b93b800000,0x3b7000000000,0x3b60,0x0,0x0,0x3b50,0x0,0x3b4000000000,0x3b30,0x0,0x3b2000000,0x3,0xb100000000000000,0x3b0000],
[0x1000000000000000,0x3c70000000,0x3c600000,0x0,0x3c50000000000000,0x3c400000000,0x3c3,0x0,0x3c200000000,0x3c1,0x0,0x3c000000000,0x3bf,0x0,0x3be00000000000,0x3bd000000],
[0x10003dc3db3da3d9,0x3d83d73d63,0xd50000003d43d33d,0x23d10000003d03cf,0x3ce0000000000000,0x0,0x0,0x3cd0000000000,0x0,0x0,0x3cc0000000000000,0x3cb00000,0x0,0x3ca0000000000000,0x3c900000000,0x3c8000],
[0x1419418417000000,0x4160000000004,0x1500000041400041,0x3412000000000000,0x4114104,0xf40e40d40c40b40,0xa409408407406405,0x4044034024014003,0xff3fe3fd00000000,0x3fc3fb,0x3fa3f93f83f73f63,0xf53f43f33f23f100,0x3f03ef3ee3ed3ec,0x3eb3ea3e93e83e73,0xe63e53e43e33e23e,0x13e03df3de3dd000],
[0x144b44a449448447,0x4464454440004,0x4344200044144043,0xf43e43d43c43b000,0x0,0x43a43,0x9438437436435434,0x4330000000004324,0x3143042f00000000,0x42e,0x42d42c42b00042a4,0x2942800042742600,0x425000000000000,0x4,0x2442342242142041,0xf41e41d41c41b41a],
[0x1000000000000000,0x4,0x6045f00000000000,0x0,0x0,0x0,0x0,0x45e0000000,0x0,0x45d,0x45c0,0x45b00000,0x45a000000459458,0x4574564554540000,0x45345245145044,0xf44e44d00000044c],
[0x1000000000000000,0x0,0x0,0x0,0x0,0x0,0x466465,0x4640000000000000,0x0,0x0,0x0,0x0,0x463462461000,0x0,0x0,0x0],
[0x1000000000000000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],
[0x1000000000000000,0x0,0x0,0x0,0x0,0x0,0x46b46a,0x0,0x46900000,0x0,0x0,0x0,0x0,0x4684670,0x0,0x0],
[0x1000000000000000,0x0,0x47200,0x0,0x0,0x0,0x0,0x4714704,0x6f46e46d00000000,0x0,0x0,0x0,0x0,0x0,0x0,0x46c000000],
[0x1000000000000000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],
[0x1000000000000000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],
[0x1000000000000000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],
[0x1000000000000000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],
[0x10000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]]

def B1cK : List Nat := List.map fw (B1cK_0)

set_option maxRecDepth 100000 in
def B1cP_0 : List (List Nat) := [
[0x14740072b91152b7,0x44e2b544d2b344c7,0xcd36c10a00310535,0x42bb42d96b208466,0x4724713de2c33ddc,0xc73db1093720002c,0x46e2be46c2bc46a,0x60f61f6221064604,0x624644730072bb12,0x12b944f2b744e2b5,0x44d2b344c7d03731,0xa00310535496b20,0x946800b109372000,0x2c046e2be46c2bc4,0x6a60f6222c247010,0x6460462464466472],
[0x11064760072b5104,0x2b344c7c135d10a0,0x31053542bb42b2b,0x94282b742696b206,0x4624742c33ddcc73,0xdb1093720002c046,0xe2be46c2bc46a60f,0x61361761f6221064,0x604750072b710b2b,0x544d2b344c7c5362,0x10a0031053542bb4,0x2c2b942996b20746,0x44732c33ddcc73db,0x1093720002c046e2,0xbe46c2bc46a60f61,0x761f622106460462],
[0x1a233b846b3e92bd,0x3e80063cf5762b5a,0x253b946d3eb2bf3e,0xabc43df05c3d35cc,0x31846f3ed2c13ecc,0x1a3e00b23d7a1b3a,0xaa1d3aba1f3aca17,0x3a8a193a9a293ae0,0xc714773597be0f,0xf10a0032b2007105,0x3542bb42a2b94272,0xb74252b542496b20,0x54604752c33ddcc7,0x3db1093720002c04,0x6e2be46c2bc46a60,0xf61161361761f622],
[0x147b00010947d3ce,0xcc747b000a2647c3,0xe1c71477000cc747,0xb3dac71477000419,0x47a3d9c714770002,0x6b4793d8c7147700,0xb34780072bb13e,0x2b712a2b31272b91,0x202b511e7e338a7d,0x53787d33757d1370,0x1064762c33ddcc73,0xdb1093726353c362,0x73bc6253bb6233ba,0x61e3b56163b26123,0xb06103af60e3ada2,0x63a7a213b752025f],
[0x1a2647c00062748b,0x3bba2647c0006254,0x8a3baa2647c00062,0x34893b6a2647c000,0x6204883b5a2647c0,0x61e4873b4a2647,0xc00061a4863b3a26,0x47c0006184853b2a,0x2647c0006164843b,0x1a2647c000614483,0x3b0a2647c0006124,0x823afa2647c00061,0x4813ada2647c000,0x60e4803decc747b0,0x47147f3ddcc747,0xb0002c347e3dccc7],
[0x13caa2647c000643,0x4993c9a2647c0006,0x404983c8a2647c00,0x63e4973c7a2647c,0x63d4963c6a264,0x7c00063a4953c5a2,0x647c0006394943c4,0xa2647c0006364933,0xc3a2647c00063549,0x23c2a2647c000632,0x4913c1a2647c0006,0x304903c0a2647c00,0x62e48f3bfa2647c,0x62d48e3bea264,0x7c00062b48d3bda2,0x647c00062948c3bc],
[0x10f710947d62748b,0x60e4800004642b74,0xa000310737010535,0x310b44d7d011e7bd,0xf610947d6234896,0xe4800004622b549,0xf003107375105353,0x10b44c7d21277bd0,0xf510947d62548a60,0xe4800004602b349e,0x3a610a4397fb1536,0x4d49ccc747b00046,0xf5f62c149d3cda26,0x47c00064d49c3cca,0x2647c00064949b3c,0xba2647c00064549a],
[0x100310738a105353,0x10b4507e213e7bd0,0xf92ba0072b94a12b,0x74a02b549f2b349e,0x2c149d5f724246e0,0xb46923f46723e46,0x523d46323c46123b,0x10947d63549260e4,0x802c347e47147f00,0x2be46c2bc46a9a8,0x4a20031073701053,0x5310b44f7d01207b,0xd0f810947d623489,0x60e4800004662b94,0xa100310737810535,0x310b44e7d412a7bd],
[0x141320341120240f,0x20140d20040b1ff4,0x1947a00041641495,0x24a543946e00b2c0,0x74692094672084,0x6520746320646120,0x52b90f82b70f72b5,0xf62b30f596a3547,0xbc3531040032bb4a,0x3cc747b47147f2c3,0x47e60e48010947d0,0x2be46c2bc46a10,0x610a4a400310b373,0x1053537d11217bd0,0xf910947d62348960,0xe4800001062bb4a3],
[0x1487616484612482,0x61048164d49c000c,0x1b4aa0020af3350b,0x130e93b1f29241d3,0xb34780000b45c85,0xdf4114a90020af31,0x30b13069291d991c,0x1ce0b34780000b45,0xc05cd40f4a80020a,0xf31f0b130092d1df,0x9181c90b34780000,0xb45bc5d140d4a700,0x6265415263414261,0x41325f41225d4112,0x6b479c7147700026,0x82660b440b4a600a],
[0x140b4a65de1435d9,0x13a5d012f5cc1265,0xc911a5c11105bd10,0x90b54582c00072b9,0x1152b710b2b51042,0xb30ff7e238c7dd38,0x57d437a7d03737cd,0x36c7c53627c135d7,0xbf35910a4a42bb4a,0x31073a59a84a246b,0x3e92bd3e84153e52,0x673e446d3eb2bf3e,0xa4173e72693e6bc4,0x3df0b347841947a2,0xc347e63549262e48,0xf62748b62348961e],
[0x196b20a46a45152d,0x13752012250d0fb7,0xdd3857d03737bd35,0x626b4790b347860e,0x48062348962e48f0,0x92893526626840,0xa40c40e41010b46f,0x2bd4af43a2bf452c,0x1b4aa00041626810,0xb46c4ae3d6c1b4aa,0x3c14ad3d5c1b4,0xaa0002134ac3d4c1,0xb4aa00005d4ab002,0xb132e0af3139341,0xec9291da41200a41,0x14a940f4a840d4a7],
[0x12b710b2b51042b3,0xff7dd3857d03737,0xcd36c7c53627c135,0xd7bf3597bd35626b,0x4790b34782c347ec,0x71477cc747b62e48,0xf62348961e487616,0x4846124826104816,0xe48000041692893,0x526626840a40c40e,0x41010b4b00ac2640,0x67662f726344926,0x144825f44725d446,0xb40020b132e0af3,0x135d922d5cc21f5b,0x920d98b22a97e21d],
[0x13197860d577b0c5,0x2640062634492614,0x4825f44725d44610,0x947d62e48f623489,0x26b4790002662684,0xa40c40e41010a46,0xf0b54b10ac264006,0x7662f72634492614,0x4825f44725d4460b,0x40020b132e0af313,0x5d922d5cc21f5b92,0xd98b22b97e21e96,0xb20b583139576124,0x5630fd2be0072bd4,0xaf46e43b2c143846,0xc4ae2bb1212b9115],
[0x110947d60e480000,0x91493b10a46f0b42,0x5d4b40020b12f60a,0xf2f30b3478000914,0xb47665b94b30062,0x630ab25f0a97662f,0x65b820c2610c325d,0xc196a35477a3171,0x40030b000210737,0x10af31397e22026b,0x47960e48010947d0,0xb347862348900091,0x492826626810a46f,0xb42645cd4b20031,0x538310737198b22,0xc97e2205d932f5cc],
[0x10db79b34a79133e,0x78d3365ed2395e32,0x345df23299f39f99,0x539299138b106003,0x10535496b20c5b92,0xf326b47964349963,0x949463549210947d,0x60e48000091493b9,0x3f94926626810a46,0xf26425c0af4b5002,0xaf3360b131c5df2,0x325cf22299138b98,0x1376106003105354,0x96b20c5b94b378c0,0xda77c0c97670a80b,0x347863549262548a],
[0x147fcc747bc71477,0x46e4b720c96a3,0x545b94b310400376,0x70aa1073a5260006,0x9a82422630c425f0,0xc25f635077b3150b,0x20af4b525d4b4,0x5cd4b22654160b54,0xb126942126741b94,0x81fd93e1f893a1f3,0x9291da9151c260e4,0x8010947d64d49c26,0xb4790b3478c71477,0x95341340a40c4,0xe41010a46f4b600,0x62630ed2610e325f],
[0x12bd4af4164b07dd,0x3857d03737cd36c7,0xc53627c135d7bf35,0x910a4b64111d340f,0x1ce40d1c940b1c62,0x6942126741b95220,0x39341ec9291da925,0x1d491d1cf9191ca9,0x171c70b34782c347,0xe46e4b762e48f623,0x48961e4876164846,0x12482610481c7147,0x70004134b800b46d,0x43846b4374694364,0x6743546543446343,0x34614322c043b471],
[0x148b00010b2b22b4,0x2b62b82ba2c09824,0xbb22346a45152412,0xb7d437a62748b000,0x10b9822bd4ba0062,0x630dd25f0cc2650c,0x52610c378c33477e,0x31e77a3125de1435,0xd012f5cc12626b47,0x90007d17d57e3268,0x26625c0af2c14b90,0x20b132e0af3135d,0x913a5cc1260b5458,0x2c00072bf1245771,0xdd2bb1212b91152b,0x710b2b51042b30ff],
[0x14bc2650cf25f0cc,0x77e31e5d02259824,0xbb2c14b92bb1217e,0x238c7d437a7d0373,0x2c347e46e4b76234,0x8962748b63549200,0x10b2b22b42b62b8,0x26826625c0af4be2,0x3058814146c4527e,0x238c63549200010b,0x9902bf4bd0062630,0xdd2610dc26b47900,0x26826625c25e264,0x78d4bc22457a12d4,0x6c4522be0072bd4b,0xa7d437a2c347e627],
[0x13250b40020b14c0,0x26b4790b34780005,0xd15c05c826826625,0xc0ae26425e4c1006,0x2630bd2610b67773,0xd76f30526b47900,0x5c05c826826625c,0x26425e0b14c022f4,0x6a45153213f2bc00,0x72bf4bd2c1143991,0x2317e238c2c347e4,0x6e4b763549200010,0xb2b22b42b62b82ba,0x5de4bf22f46a4515,0x3213f2bc0072bf4b,0xd9912315df33478d],
[0x13b51b83c14ad000,0x54b8fc4c50020af3,0x120b12fa0b52f777,0xb0c17680b17670a8,0xb34780005b85ba5,0xcd25d4c40020b132,0xd0b544a7860d5264,0x4c125f4c20af4be0,0xb34784134b800010,0xb2b22b42b62b85d1,0x5b85bc5c05c85d82,0x6826625c4c30020b,0x12ff0b52f776a0b3,0x7670a90b34780005,0xb85bc0ae25f4c200,0x62630ce2610cd77f],
[0x186c15a000510525,0x80063614c80041,0xb13ee1b93f71b73f,0x31b53f01b33ef1bb,0x3d1000bc400835f4,0xc700836745c36545,0xb36345a36145935f,0x3ee1b00041b94631,0xb74601b545e1b345,0xd20600521140b20f,0x40620d40220b3ff2,0x93fd3693d21bb3d,0x12134acc1b4aa000,0xbc40083be3b54c60,0x93bf1bd3bd1bc3b,0xb1bb3b91ba3b71b9],
[0x152012251d117515,0x10d51110650d0fb7,0xe238c7dd3857d437,0xa7d03737cd36c7c5,0x3627c135d7bd3566,0xe48061248261648,0x461e487623489627,0x48b62e48f6354920,0x10b2bd4cb00000,0x327600525688f16d,0x87815e00051c5330,0x80063654ca00000,0x325b00524e87d160,0x87015c0005145210,0x80063634c900000,0x326500524a881164],
[0x133b2c14580b44cc,0x41142040f41f40d4,0x1e2bd4cb5de4bf7e,0x238c2c347ec71477,0x63549200010b2b22,0xb42b62b82ba2694c,0xd00a417423415422,0x40b41d4134b84194,0x7ac714770000b440,0xc41040e2694cc000,0x527000325b8881,0x6987d16236600836,0x54ca3634c93614c8,0x35f4c73693d20072,0x45009456bc53e853,0x213f52d13752412b],
[0x13e45250d17662f7,0x2660065b920d2630,0xce2610cd96b20b77,0xf3255630fd46c452,0x5d022525f0db25d0,0xda2be0079824bb78,0xd33b2c145826544a,0x2694cd2bd4cb5de4,0xbf7bd35626b47946,0xe4b72c347e4134b8,0x60e48000010b2b22,0xb42b62b82ba0b54c,0xf0041b90101b700f,0x1b500e1b300d1b10,0xc0001ba6bb4ce14,0x15890e12be00778d],
[0x14d20041b70261b5,0x251b30311b10306,0xd326a6e127c1b944,0x84d06bb4ce1bb,0x3d1000002bc450d5,0x335253664d100836,0x5156363155361154,0x86824400400035f4,0xc73693d20073d000,0x2bc46ba50d366,0x84d00083671573,0x6515636315536115,0x4868244004000003,0x2436bb4ce35f4c73,0x693d21bb3d100726,0x850c0ad009454bc5],
[0x1139576124573119,0x56b10f5671085651,0x25630fd46c4525d,0x2252be0079824bb,0x6bb4ce1bb3d10073,0xd00b54cf2694cd2b,0xd4cb5de4bf2bb121,0x2b91152b710b2b51,0x42b30ff7dd3857d,0x3737cd36c7c5362,0x7c135d7bf3597bd3,0x560b347846e4b72c,0x347e60e480610481,0x61248261648461e4,0x8762348962e48f00,0x10b002bc450d2c0],
[0x14d30341b80046e1,0x27c1b743f1b543e1,0xb343d1b143c00800,0x36515e36315c361,0x15a35f1580052448,0x7915f87115d86d15,0xb86b159869157366,0x4d15240d05320df7,0x7e31e78c3340ae00,0x20b12f47660ae266,0x4c325d4c45d922d5,0xcc21f5c921b5c121,0x65bd2135bb2105b9,0x20d98b22b97e21e9,0x7b21997321496f21,0x196d20e96b20b583],
[0x13340ae0020b12f4,0x7660ae2664c325d4,0xc45d913a5d012f5c,0xc1265c911a5c1110,0x5bd1095bb1035b90,0xfe2c04d26bb4ce1b,0xb3d10073d02b9115,0x2b710b2b51042b30,0xff7dd3857d437a7d,0x3737cd36c7c5362,0x7c135d7bf3597bd3,0x560b347860e48061,0x481612482616484,0x61e4876234896274,0x8b62e48f00010b5d,0xf2680b4002bc450d],
[0x136f96a3542be007,0x1040032bd1221073,0x702bb1212c14390b,0x347846e4b7623489,0x60e4802c347e1094,0x7dcc747b00076652,0x10a2b82b62b42b2,0xb44177d14d40341,0xb80046e127c1b743,0xf1b543e1b343d1b1,0x43c00800036515e3,0x6315c36115a35f15,0x800524487915f871,0x15d86d15b86b1598,0x691573664d15240d,0x5320df77e31e78c],
[0x162e48f00026610b,0x2682c14d80083671,0x6636116436516d36,0x316c88026588e276,0x5240d05320df77e3,0x1e78c33400000336,0x835e5df5d12670af,0x4d70031073701053,0x9a7d01257ef14c10,0x947d623489640498,0x59410a5772bf4,0xd600000328400528,0x50000066ed00889b,0x53e4d50020b13160,0xaf2f29281dd5cd22,0x5b820c57612497f],
[0x17c135d7bf3597bd,0x35646e4b72c347e6,0x2e48f62348961e48,0x7616484612482610,0x48160e4800002661,0xb4d94c325d4c45d,0x913a5d012f5cc126,0x5c911a5c11105bd1,0x95bb1035b90fe2b,0x91152b710b2b5104,0x2b30ff7dd3857d43,0x7a7d03737cd36c7c,0x53627c135d7bf359,0x7bd35660e4806104,0x8161248261648461,0xe48762348962748b],
[0x105d4ab000576563,0x5e2094da4c425c4,0xc35cc21f5d922d5c,0x921b5c12165bd213,0x5bb2105b920d97e2,0x1e98b22b97b21997,0x321496f21196d20e,0x96b20b57612446c4,0x5258313957311956,0xb10f567108565102,0x5630fd5d02252be0,0x79824bb2c14d826,0x94cd2bb1212b9115,0x2b710b2b51042b30,0xff2bd4cb7dd3857d,0x3737cd36c7c5362],
[0x136115a35f158005,0x24487915f87115d8,0x6d15b86b15986915,0x70032436bb4ce000,0x50d0061ba52a3674,0xdd0041b10231b703,0x81b503e1b303f1b9,0x4406d22696e82826,0xf02896f428a0084d,0x32436bb4ce1bb,0x3d1000bc450d53a5,0x425465243664dc00,0x20af31b0b131d0b3,0x47800092b77d0b45,0xce4db00105b2b205,0x928d724067711042],
[0x14870002bd0091b7,0x4e00031073701053,0x5f7d01237c510c52,0x26051524f6cf01c,0x6c201410b4cb1094,0x7d62348961648400,0x2bd0091b54df003,0x10737810535a7d41,0x2c7c110552426951,0x124b6d30246be012,0x10b4cb10947d6274,0x8b6124820002bd00,0x91b34de02c1b8004,0x6d826f1b743f1b54,0x3e1b343d1b143c00,0x800036515e36315c],
[0x14cbbc53e8635492,0x62748b62548a6234,0x8910947d60e48000,0x2bd0023664e2003,0x1073701053577d01,0x237bf10052026050,0xf2486cf01a6bc011,0x1b00041b74e01b54,0xdf1b34de1b944010,0xb4cb10947d623489,0x6104810002bd1ba3,0x660094e100310738,0xa1053697e21407cd,0x11653227b51d2576,0xe10336ca01710b4c,0xb10947d63549261e],
[0x138a7e2140106003,0x5322791053530040,0x7bd0fa00924610,0xb4cb63549210947d,0x60e4800002bd0066,0xba00288f50c4e300,0x41b90341b50251b1,0x1f1b701d1b301b6,0xe12786d32676d126,0x26cf25d533140525,0x12c5231285211237,0xe338a7d53787d337,0x57d1370106003105,0x3537bd0fa0040005,0xd4d00094e16bb4c,0xe1bb3d10073d010b],
[0x10311b10306ef287,0x6e527f6e12771b93,0xfb89c17589217088,0xe16e1bb3d1000bc4,0x30085325365403,0x674e527152c1366d,0xa02d7dc3821b8004,0x1040031b143c1b74,0xe01b54df1b34de10,0x73800080007da134,0x524452a4dd50c4,0xe335f15888e16e86,0xb1598691573664e2,0x6bb4ce10b4cb62e4,0x8f10947d62d48e00,0x2bd0061ba0024e4],
[0x13601b74e9165364,0x88812663633f26,0xd202535f4c73693d,0x2000bc4003008524,0x3663601b54e80083,0x6316836516188526,0xd87d25c6d602b6ce,0x1b00036800335e5,0x205283663601b34e,0x70041b73f41b53f1,0x1b90341b30311b10,0x303600086e127736,0x516d36316c3693d2,0x1bb3d1000bc40033,0x5e53236688f4e600,0x41b703d1b50361b3],
[0x137d7d737b7d5378,0x7d33757d13701060,0x310535335f4c77b,0xd0fa00924650d243,0x24e46bb4ce3693,0xd21bb3d10073d010,0xb4cbbc53e8643499,0x63949463549262b4,0x8d62948c62748b62,0x548a62348910947d,0x60e4800002bd4eb0,0x83653fa3633f936,0x93d2000bc435e366,0x3601b94ea0083653,0xf63633f535f4c736,0x93d2000bc4008366],
[0x10005ce5b95bb25d,0x4ed0062670ad2650,0xac2630ab2610aa25,0xf0a97664b32694cc,0x26b47900050c5b99,0x1440c41040e25c0b,0x44ec008363167365,0x16388326b87f2616,0xd40286d001f1b000,0x41b94ea1b74e91b5,0x4e81b34e736116b8,0x8f4e63674e554114,0xe537146533140529,0x13252713052512c5,0x231285211237f139,0xe7e73917e338a7d9],
[0x17cc4f14bc25f0cc,0x2690c82670c625d0,0xc178c33a77e32477,0xa31926544a4134b8,0x5205765cc5d05,0xde0b54f00062690a,0xf2670ad2650ac263,0xab2610aa25f0a92,0x6b47900050c56225,0xc7674ef00a4151c3,0x4111c140f1c040d1,0xbf40b1be4134b841,0x947a00050c416915,0x4ee0020b131c0b52,0xfc0af2f277c0c976,0x80b17670a80b3478],
[0x146e4b70002be2b2,0x2b62ba10610a4f40,0x31073a01053537f,0x21507bd0fc5982ed,0x56328d05800110b3,0x7305b2b27d112410,0x947d64549a60e480,0x5d4ab6234890008,0xf571072574705e2b,0xf5764f30093bd40f,0x3bb40e3b940d3c14,0xadc1b4aa0003be3b,0x63b42114f230c925,0x1d55c821a5731199,0x7a36b46e4b761e48,0x70004170af1072bf],
[0x17d33751064f52c1,0x43910b3732b91202,0xb511e2bd4eb2c347,0xe63549262748b625,0x48acc747b46e4b76,0x234890002be7d04f,0x60072b70f72b30f5,0x7bc3531040032bb4,0xa32c14392bd4eb2c,0x347e60e48010947d,0x46e4b7cc747b0002,0xbe2b42b810a1064f,0x50072b90f82b50f6,0x7bc3531040032c14,0x392bd4eb2c347e60,0xe48010947dcc747b],
[0x120f07c3613f46ec,0x3a3693d20073d0b,0xc53e42134ac0b347,0x80002675df0b45d1,0x5ea41705b35e1b78,0xde7300084f816988,0x92703664e9004000,0x926a52d0d65240,0xd078732c0034d777,0xe31e0ae0020b132e,0x3613f43693d20073,0xd0bc53e40b347800,0x2675df0b45d15d8,0x35e6d31b79354f70,0x72bb13e2b712a2b,0x31277e338a7d5378],
[0x13bb4093b94083b7,0x4073c14adc1b4aa0,0x3bc3be3b420f4f,0xb4f87312cb8df2cc,0x2675df0b45d15,0xea41700835e5821b,0x705b4fa4d3003243,0x10bbc45df2680,0xb46ba50d4f900520,0xb46220946120d095,0x20709321107d3bf1,0xa07432e752c27059,0x51fc004000947347,0x34d70ae0020b13,0x487980ec53e4d589,0xa1748881693664e9],
[0x10b44172bf1075ce,0x57a5805905ee59c0,0x593bf20b4fe41021,0x53be00920f088,0x20b07820706d05f2,0xb620d0692090673b,0xb1b13b91ab3bd1a7,0x3b71a53b51a47372,0xd772d2c67272b972,0x52b28f32eb8e92e0,0x8e52d8c1b4aa2134,0xac3c14ad00057657,0x857e58858c59605b,0x4fd3701064f47d04,0xf662348900010a2b,0x22ba2b62be4fc009],
[0x125f0a979d34c25d,0x4ed7664b30b00025,0xba20f5b820c0af4f,0x196c35896a355547,0x1b753b1af52b19e5,0x251997cd1187bf10,0x17bd0fc9151c48f9,0x2ee8ed2e28dd2c78,0xd72bd5732a856529,0x156328d74a09f73e,0x8f72e0797280707,0x2106171304a71104,0x31bb3d10073d0bc5,0x3e326942326b4790,0xb347846e4b761048,0x160e480c71477000],
[0x126942226b479c1b,0x4aac714770003bf2,0xb5b925c41626641,0x50af50100a4111eb,0x40f1ea40d1e940b1,0xe893432b0ae0020b,0x13509524a54134b8,0x41947a0b34780005,0xf65d90b441641450,0xa41541c41141a,0x40f41940d41840b4,0x174134b841947ac7,0x14770000b4416267,0x4ff4dc5430ef3674,0xdd26600650c4ef26,0x50ac2630ab2610aa],
[0x164549a63d496635,0x49262d48e62748b6,0x2548a62348910947,0xd0002bf0593bf20b,0x5030062650f22610,0xf12630c47a534f77,0xb3150b00020af501,0x25f4672694224145,0x2674ff4174fe26,0xb4790b3478c1b4aa,0xc714770002bf0593,0xbf20b1075cc5ce57,0xa5805905ee59c5f6,0x5b95d925c0b45020,0x62650ac2630ab26,0x14687662f225f467],
[0x114a5df232581135,0x5d122657b12e5cf2,0x225cd22098a38496,0xc35896a3559a93a5,0x7f73a29a13a17eb3,0x9699138b7db38098,0x33797d5378981376,0x97f37110600310b3,0x731053537dd1387d,0x11247bf1017bd0fc,0x5832c95772af5652,0x9156328d73107b72,0x807072506871304a,0x7110434134b846e4,0xb762e48f61048160,0xe48064d49c64949b],
[0x15bc21251005296e,0x35c71429a7c11074,0x6e4b76124820002b,0xf1070b526705f211,0x56650500520f0a62,0x70a221106c20d06,0x920906774f2ef725,0x2b12134ac00020a5,0x765a05218d38fd05,0x95044bc2670d025f,0xcc2690c878c33a7,0x7e32477a31926544,0xa0b450252519925d,0x4ed8d72bd5d822c5,0xba20f5b820c5f724,0x259d1515ef23a591],
[0x144a3693d21bb3d1,0x73d0bc53e32134,0xac05d4ab4134b800,0x2bf3bf20a107576,0x5cc5d05de5e25a05,0xf605a0b550836b7c,0xd11897b21a5732ab,0x5c930f7200647760,0xbe61e48746e4b700,0x2bf1070b526705f,0x21151d5073617c51,0xe97321556b2a05c,0x130771805976e0b8,0x61648446e4b70002,0xbf1070b526705f21,0x151550630176a0b4],
[0x11b93fb87d162366,0x83654ca51d5073,0x634c95155063614c,0x851105371529b566,0x50521000520d4432,0xf44420944220744,0x105e0010595043bb,0x1ac3b719435f4c78,0xe81ae8d61998fc4c,0x55320df009454536,0xe55240d054a0f33,0xbd18e3b518a2664b,0xc8d219025f0cc269,0xc825d0c15204f07,0xa435179034178c33,0xa77e32477a319265],
[0x150b2125bd2fd96e,0x35c9191cb7c11074,0x6e4b76124820002b,0xf1074170af56650a,0x41b501c1b101a1,0xb30121b70176ce25,0xe6bf2496cb255004,0x325b1b93fb8,0x7d1623660083614c,0x835f4c73693d21bb,0x3d10073d0000bc40,0x852152551c36436,0x25105090041b501c,0x1b101a1b30121b70,0x176ce25e6bf2496c,0xb25500400000325b],
[0x13f91b73f51b53f2,0x87d1601bb3d10073,0xd0000bc400852151,0x36350c0041b101a,0x1b30126ce25e6bf2,0x4900400000325b1b,0x93f91b73f51b53f2,0x87d1603625095110,0x5371529b56650a36,0x54ca51d0647212ab,0x5721187cc4f10ae0,0x20b131577a0c741,0x64ff0094531bb3d1,0x73d00b34780002,0xbfbc41075cc0b405,0xf211521525533267],
[0x163e49762e48f000,0x5f2bf0b41075d25,0xf621152152552753,0x3537541510266364,0x50e0062650bf2630,0xd72610ea25f0e925,0xd0e8778311788331,0x7963450b00029271,0xd79371ee9451fb0a,0xf4f126942326b479,0xb3478c714770002,0xbf0b41072667cc59,0x25845e95db5745cb,0x41750d0041b101a1,0xb30126ce25e6bf24,0x900400000325b1b9],
[0x12cd73207e740092,0x1b501c1b101a1b30,0x1273007d52e27353,0xc2836ce25e6bf249,0x52c27050d2440040,0x7cd11800325457,0x32ab1b93fb898172,0x88a16a88816987d1,0x6287915f86915772,0x6436600851c509,0x36350c6bb4ce3614,0xc835f4c73693d21b,0xb3d10073d0009453,0xbc53e210b4570b34,0x7846e4b7c1b4aac7,0x1477620488630490],
[0x141ec714770000b4,0x2695104a54151db9,0x5335092931600052,0x15cc5f64160b150f,0x20af4b52654702,0x5d46c0b13269481f,0xe93a1f493e1f9269,0x42292e1e59154ee4,0x1450041750d5ca21,0xc97c36d7cf11b575,0x2ae5da22e5e82377,0x220655d822c98c38,0x699a39951e25898a,0x3847df13b7ed14b6,0xcc0197dd1385852d,0x5932e41b6004583],
[0x173a2e17362da72a,0x2c471529b5721185,0xf724259714f58d14,0x75891425d322757d,0x13156650a7cc4f19,0xa93a57f139e7e739,0x17e338a98537c7d7,0x37b1060031053549,0x6b20c5b92f210b45,0x700945346e4b764d,0x49c6434996394946,0x3549262948c10947,0xd60e48000005f211,0x65215252bf0b42,0x667664170af5114c,0xc41142040f41f40d],
[0x17e73907cc3697c0,0x35a1040031073a59,0x942349a82425e233,0xf5f634f0b00020af,0x51141646e7a40f17,0x900e37670aa26951,0x10b4570073d0009,0x453bc53e26394946,0x1e48761248210947,0xd64d49c46e4b70b3,0x478c1b4aa00005f2,0x115215252bf0b426,0x62615124ca36450e,0x51d0645400995360,0x8d53208952607651,0x10537212ab7442ec],
[0x112e46e4b762748b,0x4170b11052bf5,0x7b5140041b30241b,0x501c6d22646ce25a,0x1b10390020006ed4,0xd50052561b93fa1b,0x73f689a17387815e,0x36450936350c1bb3,0xd10073d0000521bc,0x400851051c53e525,0x51300000327e0052,0x5689316f87815e36,0x450936350c53608d,0x51d06451105373a2,0xe17212ab71529b58,0xd147572118566107],
[0x14134b80005635b9,0x40a40c40e41050d0,0xb55174f23bf4103b,0x740c3b540bc1b4aa,0x5e2115165135,0x2407353f09651d06,0x4511053009453bc5,0x3e221000520f07c2,0xd06220b05720904,0xe2070487282c1743,0x2e87312cd7212ab7,0x192a071529b71329,0x52134ac000521565,0x56756b5735835955,0x7a05f5152265d032,0x298337792c1e47d4],
[0x13be0095802c88be,0x28e3b940172e0797,0x1104320a0053bb18,0xd20d0698d32b3725,0x2b23bd1a73b71a53,0xb51a421151626b47,0x90b347846e4b762d,0x48e3c14adc1b4aa2,0x134ac0004172bf10,0x55635b95c15c35c5,0x40a40c40e4100b00,0x5b20620820e05e8e,0x45765180062690b0,0x2670ae2634492614,0x4825f44725d44676,0x72f826544a26b479],
[0x13bf53250d519004,0x1b70331b30161b10,0x151b50146e027b6c,0x72536c52516c324f,0x1b94400084d03674,0xdd5180bb5160b951,0x40b752b0d4266006,0x2650ac2630ab2610,0xaa25f0a925d0a878,0x532977230a770308,0x76e3047662f20ae0,0x22695100b551700,0x32436bb4ce5d7229,0x1bb3d10073d09893,0x7f5331a9bc53e37d,0xa1359321e750c17b],
[0x120b0687242b48d3,0x18f5180bb5160b95,0x140b75210c726600,0x62650ac2630ab261,0xaa25f0a925d0a87,0x7b31477230a77030,0x876e3047662f20ae,0x22695100032430,0xb55176bb4ce1bb3d,0x10073d0bc53e3928,0x1dd46e4b762d48e2,0x134ac26b4790b347,0x80004172bf105563,0x5b95c15c35c540a4,0xc40e4100b005b20,0x620820e2105775cc],
[0x120f088209085207,0x843c14ad46e4b76,0x234890004172bf10,0x55635b95c15c35c5,0x40a40c40e4100b00,0x5b73658851b00520,0xd04420b0432134ac,0x20620820e2107,0x1151a0041b70331b,0x30161b10151b5014,0x6e027b6c72536c52,0x516c324f1b944000,0x84d03674dd52b0d4,0x7853295d72299893,0x7f7da1359321e758,0x2c872e07a20c005],
[0x11a89913898e42d9,0x7e214293a1f65885,0x1b5c42185c22175c,0x215976367974364,0x97236046e4b76354,0x9261a48661848561,0x64840005633bf05b,0x7362bf0b05b94104,0xe40c40a0af26741,0x710551c51950c17b,0x5331a93be0093bb1,0x793b91788be28e71,0x151a5cd22097f36f,0x7d01255765183bd1,0xa73b71a53b51a421,0x15168e52d805f2da],
[0x12b62b80b52be51f,0x520d06220b0577,0x212ab7192a057211,0x856a10e7cc3697c4,0x35f2134ac61e4876,0x1648400005f21020,0x820620e2bf10551e,0x4fd59714f58d1475,0x8914257f13357912,0x95771257f139e7e7,0x3917e338a7d937d7,0xd33757d137064349,0x963949463549262b,0x48d62548a6234890,0x5b2bf10751d33,0x678c0e05df232532],
[0x15e659659c5a05f6,0x5b920a5220062674,0xff2650ac2630ab26,0x10aa25f0a941750a,0x7662f226951026b4,0x790002bf1075b956,0x60b425c0af521005,0x20d08720b0687362,0xda7242b658914257,0x71257e338a7d1370,0x10600310551e10b4,0x572134ac63549262,0x348910947d000210,0x20820620e2bf05f5,0x204cf10a4fc2bb12,0x17d04f60002b22b4],
[0x18fd2ef8f92ee8f5,0x4f38f32e98dd2c78,0xd72bd56729656529,0x13bb4053b94043b7,0x4033b540274e0a57,0x4a0a074609c74409,0x872e07a728071724,0x6971505071304b2,0xc00556328d05800,0x105f52071151a26b,0x4790b347846e4b73,0xc14ad610481c1b4a,0xa2134ac05d4ab000,0x5a21020820620e2,0xbf1075765cc5ce57,0xa5d05d45805de5e2],
[0x100005a210208206,0x20e2bf7bc1075234,0xdc3674dd50c4ec91,0x51c453b0e74164ff,0x2660062650e440d1,0xe625f0d34111e140,0xf1e02630ce2610cd,0x79534479133f9313,0x2878332792d32277,0xf3210b00020af521,0x2695101bb3d125d4,0xed5471b75431b652,0xb19e5251990b5508,0xbc53e35ba20f0072,0x8c3be00996c35854,0xb4c53bd1b27bf101],
[0x11475df232581135,0x5d52285d122657b1,0x2e5cf2225cd22057,0x712596a3559a93a5,0x7fb3a47f73a27f13,0x9e9993979953927e,0x739199138b7db380,0x98737e9833797d53,0x7898137697f3717d,0x137005800105f520,0x3c14adc1b4aa46e4,0xb760e48064d49c64,0x949b64349963d496,0x63949463549262d4,0x8e62b48d62748b62,0x548a62348905d4ab],
[0x12d47242af588141,0x5761247e238c7d03,0x7310a00310752310,0x53537bd0fc56328d,0x5800105f5207115,0x1a2134ac63549262,0x348910947d60e480,0x5d4ab00005a2102,0x820620e2bf52400,0x93bd1ad3bb1968e9,0x2de8d72bd3bf5033,0xb94013b74003b53f,0xf73a08c72807020a,0x5225b820c5f72425,0xa115259d15159714,0xf5e72365e323458d],
[0x115c000006008514,0x5333635261e392c3,0x2357b2bc77f0d08d,0x719852551353f0ec,0x51d0be5110b47993,0x4877730d76b2ff0b,0x20af33552018f,0x93b1f53be0095892,0xd43bb4053b740373,0x70873bd18e3b918c,0x3b518a4164ffbc53,0xe40b34783c14adc1,0xb4aa0002675df0b4,0x5bc5c85d15ea0080,0x598d305e20d52500,0x520d08720b068736],
[0x179934878732d777,0x30d76f30576b2ff0,0xb00020af31f92d1e,0x357b2bb3b73fe729,0x6f20800520d5252,0x1151605f2b720f06,0xa2070663bd18e3b9,0x18c3b518a7242af8,0xd22b035f4c74164f,0xf3693d20073d0bc5,0x3e43c14ad0b3478c,0x1b4aa2134ac00026,0x75df0b45bc5c05c8,0x5d15d85ea00820a5,0x7705952700000327,0x600524e88f16c870],
[0x10031073700592af,0x7d01253b74003b53,0xff72506871805771,0x10433c14ad05d4ab,0xc1b4aa61648460e4,0x8010947d62348900,0x50c2bf10a20b577,0x5280000052700032,0x6588816988116636,0x60083635263654ca,0x5320df78c33993b1,0xf55892d58e51a63b,0xa0093bf18f521513,0x3614c85240d053f0,0xec52d0d651d0be51,0x50b85110b477e323],
[0x117b3bd17a8be28e,0x5620fc7bc3533bb1,0x8d1040038d32b310,0x751d05a5243b9401,0x21151605f2b65775,0x2820f05820904e20,0x70483b74003b53ff,0x7250687180577150,0x4f71304a7110433c,0x14ad60e48010947d,0xc1b4aa00050c2bf1,0xa20b5290093bf17,0xb3bd17a3bb1798be,0x28e05a0013b94010,0x5f2a056a10e5620f,0xc7c435f7bc353104],
[0x14cd5de1430b5458,0x2b91152b51042c04,0xd27e238c7cd36c7c,0x135d10a4fc2bb121,0x2b711f2b311d7d04,0xf600324363549261,0xe487612482000bc4,0x50d6ba2be52c51c0,0xae0020b15144164f,0xf0b551741141a40f,0x41940d4180b3478c,0x7147700005b5633b,0xf50d73640a57b2bf,0x1055b926752b51a2,0xf04520704100021,0x20871152a0093bf],
[0x14aa000268211266,0x4165310020af2f20,0xb15147670ad4164f,0xf0b34780002bf57b,0x1055b90b450c2675,0x300052090a32070a,0x22134ac00020c20a,0x21020e74e52f4bc2,0x5f0cc25d0cb2690b,0x78c33a77e324767,0x2f826544a4134b80,0x5635b95d02665d,0xe0b552e52b40b417,0xc7147700005b2bf3,0xbf57b7361055635b,0x950d26752d4f9269],
[0x15100b34780002bf,0x57b1055b90b450c5,0x340062650ac2630a,0xb2610aa25f0a925d,0xa826b4790002682,0x667675330062650a,0xc2630ab2610aa25f,0xa925d0a87662f20,0xae0020b151441653,0x126753050d047711,0x29005e5162695102,0x6b4790b34780002b,0xf57b1055635b90b4,0x21153200625d46c2,0x6547026146e25f46,0xd26346f26b479c1b],
[0x105f53505b2f05a1,0x1525771257fb3a37,0xd136f9a824297e22,0x74e52f5f634f5cc,0x31520f46b20d46a2,0xb4677a40f077a0c,0x205d4ab64d49c623,0x48946e4b7c1b4aa0,0x2bf10556356d56,0xf2682100b141625f,0x53652020905c2070,0x5a71d2a771b2a300,0x2bf56d56f21020e,0x5f5355144164ee0,0xb00029144b30af2f,0x2767533267530269],
[0x120641653952f20d,0x9820b08c74f2f07,0x452ea73b2df5a115,0x259714f58d1477fb,0x3a37f139d7e73909,0xa824299e23999423,0x45f634f5ec34b5e2,0x33f7a40f279a0ee7,0x900e464d49c64349,0x963949446e4b7000,0x2bf10521005b20e0,0xb126553851a20f07,0x220906f20706e710,0x28d7282bb00057b5,0x6321005953752a71,0x28d2094da058001],
[0x152d2665337662f2,0xae0020b15144165,0x3950c53421153226,0x95102134ac0b3478,0x2bf57b1055635,0xb956d56f5d00b405,0xb20e2083bf20653a,0x520b46620d4692,0x5c0062655382630c,0xe2610cd25f53677f,0x3210b00020af2f27,0x675332674ff26951,0x2134acc1b4aa26b,0x4790b34780002bf1,0x55635b956d56f5d,0xb421005b20e208],
[0x10b453d2c072906e,0x8d719820653a3be0,0x93bd17a3bb1793b,0x91783b71773b5176,0x8be28e71152a2095,0x3b2115323c14ad00,0x2bf57b1055635b9,0x56d56f5d00b405e0,0x5b20e52453c0093b,0xf1983bd17a3bb179,0x3b91788d62c08be2,0x8e3b73fe3b53fd72,0x906f7110423c14ad,0xc1b4aa00057b5630,0x5e05b52420953b00,0x520d08720b086736],
[0x10be5110b453f0ec,0x5240d050d5177773,0xf76b30179934900,0x945477e3240b453d,0x41141a40f41940d4,0x1840b417bc53e43c,0x14ad62348946e4b7,0xc714770002bf57b2,0x105631055b95bd56,0xd56f5c95eb5d005e,0x5b20e26753e0020,0xaf32092c1e40b151,0x477e0d14164ff524,0x53c0b34780002bf5,0x7b5631055b956d56,0xf5d005e05b20e267],
[0x10ae0022695100b5,0x53f0b13212650cf2,0x5f0cc25d0cb0b347,0x80005635b95e15e9,0x5d026677f5400062,0x630eb2610e22690b,0x79734678f33d767,0x2f826b4790005635,0xb95e15e926625c25,0xe2640b553f0093bf,0x17b3bd17a3b91783,0xb51768be28e3bb18,0xd3b718b71152a8d3,0x2b32094da5771257,0xd136f97e2205cc31,0x977b0c652151351d],
[0x10d20b552e77f540,0x4134b841947a0b34,0x780002bf57b56310,0x55b95e15e95d0525,0x5de2665421e24140,0xa92d32241751441,0x11c140f1c040d1bf,0xb00029144b30af2,0xf240b4a652453c76,0x75330b53242690d2,0x77f54026753e4134,0xb841947a0b347800,0x2bf57b210563105,0x5b95bd56d56f5c95,0xe15e95eb5d005e05,0xb20e5412f2767533],
[0x117b7e2142524198,0x3be0095882d78d62,0xc08be28e3bd40a3b,0xb4093b94083b7407,0x3b54067360887290,0x7271104520e541c1,0xb4aa3c14ad635492,0x46e4b7c714770b34,0x7800057b21056310,0x55b95bd56d56f5c9,0x5e15e95eb5d02bf0,0x5e05b5431e241400,0xa92d322417514411,0x1c140f1c040d1bf0,0xb00029144b30af2f,0x276753340b4a6269],
[0x13787d412e2134ac,0x46e4b762748b6404,0x9863e49763649361,0xe48761a486618485,0x61248260e4801094,0x7d0002bf57b56354,0x554305a001059537,0x21151605d4ab0002,0xbf57b5631055b95b,0xd56d56f5c95e15e9,0x5eb5d005e5443209,0x2c1e40ae0024164f,0xf0b13210b551777e,0xd141141a40f4194,0xd41840b41726654,0x25df23299138950c],
[0x157b05e56456620e,0x7285465402670d07,0x7e3245250740b453,0x221000520f08b209,0x5c20705a20d0712,0xb0707392dc71d2a,0x771b2a37292c205e,0x5445d12265ea2385,0xe82375e023358a14,0x45c821a56e11356c,0x1115bc2125b820c9,0x8337799c39b99a39,0x899238e7e438d97a,0x36a7c83667c63639,0x6e35b96a35410400,0x310b3567bc0fd107],
[0x15635451073787d4,0x12e62748b60e4801,0x947d61048161248,0x261648461e487623,0x48962e48f05d4ab0,0x2bf57b54800520,0xd06220b0577212a9,0x71929e05a5242090,0x6f20706e72854621,0x15162134ac0002bf,0x57b05e56456656a5,0x7220e54700520904,0xe207048715298713,0x29305a0010592bb2,0xd07120b07021151,0x62134ac05d4ab000],
[0x148160e48064d49c,0x64949b64549a63d4,0x9663949463549262,0xd48e62748b62548a,0x62348910947d05d4,0xab0002bf10a05e71,0x71271472473f747,0x74b20a3bf05a5490,0x105b2cb0592af73,0x7c72506a20e547,0x5831395761245731,0x1956b10f56710856,0x510205f4577dd385,0x7d03737cd36c7c53,0x627c135d7bf35910,0xa0031053537bd0fc],
[0x125d4ed5ba20f5b8,0x20c5f72425a11525,0x9d15159915059114,0xa5e32345df2325d7,0x2295d12265cf2225,0xcd22096c35896a35,0x59a93a57fb3a47f7,0x3a27f33a07eb3969,0x9539299138b98938,0x198337998137697f,0x3711060031053537,0xbf1017bd0fc5772a,0xf567296565291563,0x28d0580011bb3d10,0x73d0bc53e326b47,0x90b347846e4b7610],
[0x115a35f158005244,0x87915f87115d86d1,0x5b86b15986915700,0x32436bb4ce000006,0x1ba50d52036754a4,0xdd3664dc50c4ec91,0x51c452b0d45250d1,0x4164ff26600640d1,0xf12650de25f0db41,0x11e140f1e02630ce,0x2610cd78532a93b3,0x3878d33792d32277,0xf3210b00025471b7,0x5431b653b1af2695,0x100af5218f92ee8f,0x52ed8ed2e20b5508],
[0x105171304c711045,0x57b54861e48761a4,0x8661848561648460,0xe48010947d3c14ad,0xc1b4aa0002bf10a0,0x5e20f54c0041b701,0x71b30161b10151b5,0x146cb2576c72536,0xc52516c324f1b944,0x84d00032436bb,0x4ce1bb3d1000bc45,0xd51551751951d36,0x654b01e1b80046ce,0x2601b743f1b543e1,0xb343d1b143c00800,0x36515e36315c361],
[0x151618451418250c,0x17b8ce2aa8ca2a68,0xc82a28c629f8be28,0xe57211856e11356c,0x11156a10e5620fc7,0xcc3697c83667c636,0x37c435f7bc353525,0x1991040038d72bf1,0x751d05a5496bb4c,0xe1bb3d10073d0bc5,0x3e33be00920b0573,0xbd40a3bb4093b940,0x83b74073b540674a,0xa174609d73e0907,0x2506a72106371d05,0xe71b05b719058715],
[0x17d3375209067106,0x37252b11053825,0x774d67dd1385952e,0x65832ca05800120f,0x54c21151662548a1,0x947d62e48f05d4a,0xb0002bf10a8d38d5,0x8de8f005a05e54d0,0x271b80046d22691b,0x743f1b543e1b343d,0x1b143c0080003651,0x5e36315c36115a35,0xf15800524487915f,0x87115d86d15b86b1,0x5986915736654b00,0x324351c187518186],
[0x18f11b08df19f8d6,0x1998d419353f2865,0x2d27152426952226,0x36ec03b6da02d6d3,0x276d10221b80041,0xb743f1b543e1b343,0xd1b143c0080008d2,0x19036515e36315c3,0x6115a35f15800524,0x452054a87915f871,0x15d86d15b86b1598,0x6915757b54800324,0x36bb4ce0003bf006,0x1ba50d2bf3b43b63,0xbc10a36754e2b872,0x606d579129206524],
[0x156a10e5620fc7cc,0x3697c435f7bc3533,0xbb1963b919510400,0x38d72bf10751d57b,0x5482be52c0032436,0xbb4ce1bb3d10073d,0x3c14ad61e487616,0x48460e48010947d0,0x50dbc410a71071,0x87203b405b550005,0x20d07120b0707292,0xbe05a52457b54821,0x34ac0002bf21020e,0x20820654f5202114,0x5320f44420944220,0x744105e54d05b2bf],
[0x1490620488610481,0x3c14ad60e48063e4,0x9764d49c64949b64,0x549a63d496639494,0x63549262948c6274,0x8b62548a62348910,0x947d05d4abc1b4aa,0x50dbc410a05e2,0x85510041b70171b,0x50141b30241b1023,0x1b94406cb2576c32,0x4f6d22690084d051,0xc187514182525199,0x36754e3be0093bd1,0x7a3b71778ce2aa8c,0x629f8be28e572118],
[0x17d737b983379981,0x3767d337597f3711,0x60031053537ed14,0xb7cd1187bd0fc593,0x2e35772af5732a85,0x6729656328d05800,0x105b55020b04a3b5,0x3fc74a09e74609a7,0x4109173e08e73608,0x472a07572606d725,0x6672105f7190557,0x1504d71204820654,0xf71152a20f54c211,0x5162be52c0032436,0xbb4ce1bb3d10073d,0xb347846e4b7630],
[0x11b653b1af5331a9,0x52719b5231930b55,0x836754e3be0093b,0xd1a73b919a3bb192,0x3b71918f92ee8f52,0xed8ed2e28e52d68d,0x92c38d52b85b820c,0x5e82375f72425a11,0x5259d15159915059,0x114a5e32345df232,0x58914257d1315d12,0x265cf2225791295c,0xd22096a35599a399,0x9a93a57fb3a47f73,0xa27f33a07eb39699,0x539299138b7e338a],
[0x110a05e55250d267,0xd141650f77f3210,0xb00020af52125d4e,0xd5da22e5ca21c5ba,0x20f98c38697c36d9,0x6c3587df13b7cf11,0xb7bf1015852ce575,0x2ac5652928e11a28,0xd11898c117c52f27,0x452026051f25950f,0x2486dc02e6cf01a6,0xcc0186bc0111b000,0x41b70331b30291b5,0x211b94405244dc6,0xe027b6d426c6d026,0x30084d05471b7543],
[0x156529156328d058,0x105b55020b04f3,0xb73fe3b53fd74609,0xb744097743094736,0x8572c0777240677,0x2106071905671404,0xe713049711042208,0x5512be52c0032436,0xbb4ce1bb3d10073d,0x26b4790b34783c1,0x4ad46e4b76104816,0xe48064d49c64349,0x963949463549262b,0x48d62748b62548a6,0x2348910947d05d4a,0xbc1b4aa00050dbc4],
[0x119d36754e5331a9,0xb55083be0093b91,0x9c25d4ed8f32e98e,0x52d68db2c55ba20f,0x5b820c5f72425a11,0x5259714f5e32345d,0xf23258914257f133,0x5d12265cf2225cd2,0x2096c35896a3559a,0x93a57fb3a47f139e,0x99539299138b7e33,0x8a7d937d98337998,0x137697f3713bd1b5,0x3bb1b41060038f54,0xf31053535774d67b,0xf1017bd0fc5952e5],
[0x106f20706e7282c1,0x5e55210b37a7d51,0x2d57b5482be52c00,0x32436bb4ce1bb3d1,0x73d0c1b4aa6274,0x8b00050dbc455300,0x62650de25f0db267,0xd12630ce2610cd7,0x8d33777f3210b000,0x20af5215672978c3,0x17f52426951124b6,0xd30246be0121b200,0x41b70331b503c1b1,0x2a6e027b1b94406,0xee2886d626e0084d,0x2695105411b3529],
[0x120f54c05f55457b,0x5483c14ad60e4801,0x947d05d4abc1b4a,0xa0002103be10a8fd,0x2bf2085560031073,0xa41053537fa1527b,0xd0fc5a02ef56328d,0x10947d64d49c60e4,0x8000010a8fd2bf71,0x74f05955552020f,0x7220906f20706e7,0x282c157b54800021,0x2bf05f5544d0367,0x54e0094533be4453,0xbd40f3b740c3b540,0xb21052020f072209],
[0x117a5620fc3bc009,0x7bc3533bb1963b91,0x951040038d72bf10,0x751d05a001059555,0x3b73fe3b53fd74e0,0xa371104220855605,0xf55457b5483c14ad,0x60e48010947d05d4,0xabc1b4aa0002103b,0xe10a8fd2bf557009,0x3bd17a3b71778be2,0x8e5620fc7bc3533b,0xb1963b9195104003,0x8d72bf10751d05a0,0x10595553b53fc74,0xe0a271152a20654f],
[0x105b5614c7bc5559,0x955f00035f5602,0x466bb55e50d55d00,0x955f4ce1bb55b,0x6bb55e553bc55,0x5900050d55d3d2bc,0x555900036955c3d1,0xbc55590001bb55b3,0xd0bc555900000755,0xa5588fc4c510b4d9,0x54a28c2673e43bf3,0xe32113e20063cf00,0xbc55594fc2bb121,0x2b711f2b311d7d04,0xf62bf5570003be21,0x10a8fd55828e8bf],
[0x100955fbc55590b3,0x47805d4ab0002675,0xdf0b45bc5be5c05c,0x85cd5d15d85dc5ea,0x2103be05e2095620,0x41b10131b302f6c,0x124c6df2755130b5,0x5310d900400076d3,0x278b3320034d70a,0xe0020b13039381f0,0x91a1cd5862d25682,0x9c4164ff1bb55b00,0x955f00755a35f560,0x36955c0b34780002,0x675df0b45be5d15d,0xc7177351b61b41b8],
[0x15644fb3bd1a320e,0x58e32d120d0822,0xb08120707f3b54c,0x62134acbc5559009,0x55f0002103be2080,0x5958673556351353,0xf0ec5200c65240d0,0x51d0be5110b47993,0x4877a31777e32377,0x730d76b2ff0b0002,0xaf31f9291dc92d1,0xe357752757b2bb05,0x800105b56120b04f,0x1b94641b545f1b74,0x6173408072906f71,0x605471404e4164ff],
[0x115a89528186d24a,0x36955c35f5600005,0x1053836236400556,0x50093bb4053b9404,0x20c0053bd1973b71,0x9420706e8d62bc72,0x82bb57a1e392c323,0x77f0d05255135200,0xc677a3179291dc57,0x75273b54c64164ff,0x3c14adc1b4aa2134,0xac00955fbc555900,0x2675df0b45bc5c0,0x5c85cd5d15d85ea2,0x103be05e2080590b,0x151051c53e20e20a],
[0x13b94013b7400738,0x8a7370867250682,0xa56420f08373556,0x353f0ec5390e658b,0x1f75871f051d0be5,0x110b479934879334,0x293d33c939333777,0x30d76b2ff3b54c64,0x164ff1bb55b00955,0xf00755abc55593c1,0x4adc1b4aa0002675,0xdf0b45bc5c05c85c,0xd5d15d85dc5e05e3,0x5e45ea2103be05e2,0x80591b61b41b80b,0x1566008367171361],
[0x13be05e208059568,0x8620a5277362d45,0x761dc5881f592831,0x393a3354164ff009,0x55f0002675df0b45,0xbc5c05c85cd5d15d,0x85ea0590af567004,0x1b30351b101a6e42,0x7d6ce25a00200000,0x55655360e5790340,0x93f1fa58d2dd3654,0xca36350c8e91ac53,0x20df5200c63ba009,0x78c33977a3173bd1,0xaa93b1f59291dc8e,0x72db5892d45772af],
[0x10af0051b156925a,0x20005200c60052,0x4d77a3176cf01c6c,0x20149291dc1b4566,0x5772af1b74621b94,0x6572506820a56420,0xf08373556353f0ec,0x5871f051d0be5150,0xb85110b479934893,0x933377730d76f305,0x76b2ff0b00020af5,0x674164ff00955f00,0x755abc55590b3478,0x2675df0b45bc5,0xc05c85cd5d15d85d,0xc5e05e35e45ea210],
[0x15dc2103be05e208,0x5b20a0af0051b35,0x6a0093bd1a13bb18,0x83b91833b71818e1,0x2cf8d12ad8c92a18,0xc529d5851ef5751d,0x856d1d15691cd937,0x33092731091f3099,0x1b3027880d87780c,0x7700ba76c0b552e,0x27251e2585162505,0x1224c6dc02e6cc01,0x86c40156c00133b5,0x4c63c14adbc55590,0x955f0002674175b,0xe5c25ca5da3be05b],
[0x156c4ea3673fb361,0x3f835f560bc55590,0x955f0001b956b40,0x53ba00920c0053bd,0x1a320f0833b91853,0xb717e8e32d37352d,0x28cb2a58c3299587,0x1f056f1d25671cc9,0x3933292130b9192f,0xe78a0d97720bc76a,0xb45302755182525,0x1024920745d6de02,0xf6c60166be0123b5,0x4c6c1b4aa3c14ad2,0x134acbc555900955,0xf0002674175bc5c4],
[0x10b34782bd4eb2c3,0x47e63249162748b6,0x2348961e48761a48,0x6616484612482610,0x4810002670051b35,0x1177305b0b405e10,0xb56e12d57b548000,0x7d52bf56d56a20b0,0x5d20904e3bf18071,0xd2a47152988c3299,0x56f1d25671cc9213,0xb9192fe5dd13d5c,0x51145bd109211516,0x76a0b40002670051,0xb351177305b41705,0xe7c07c87e00af2c1],
[0x1107376465221980,0x2225ce4db92a1de5,0x782ba8d41933be55,0x810b56e211516416,0x4ff77c0ca62548a6,0xe48010947d46e4b,0x70002670051b3511,0x5237738fd05b0b40,0x5e56f0020b12ff0a,0xf56c5bd1092c0007,0x2bf56d2bb1212b91,0x152b710b2b51042b,0x30ff7e13887d437a,0x7d03737cd36c7c93,0x687c53627c135d7b,0xf3594164ff76a0b4],
[0x153374f05f572002,0xaf34e0b12ff9532,0x45bd1095f649d41,0x64ff2c00070b551f,0x2b91152b51047cd3,0x6c7c135d10a4fc2b,0xb1212b711f2b311d,0x7d04f60b347846e4,0xb72bd4eb2c347e61,0xe487612482000267,0x76b5a02be57152f2,0x110a720f0a620d0a,0x520b0a400054b74e,0x5704fc2bf1292b30,0xf57d33747bc35310,0x40032bb4a32b74a0],
[0x174f05e8fd05910a,0x57551a2090422070,0x4120f54c71055521,0x15160008fd74f05e,0x5910a2bf5740010,0x592ef05b2f005d4a,0xb0008fd74f05e5a0,0x5732205cc50b0b55,0x597f37110600310,0x535a7c110756729b,0x7140535240737282,0xc110b45721055457,0xb5482be5715a12f1,0x76a0b446e4b7bc55,0x5962348910947d61,0x2482000267511521],
[0x11265c911a5c1110,0x5bd1092c00070b55,0x1f5de4bf2bf56d2b,0xb1212b91152b710b,0x2b51042b30ff7ef3,0x9c7dd3857d437a7d,0x3737cd36c7c5362,0x7c135d7bf35910a5,0x750b34782bd4eb2c,0x347e64049862e48f,0x62748b62348961e4,0x8761648461248261,0x48100026776b8fd,0x74f05e0595764fc2,0xbb1212b711f2b311,0xd7d04f62bf574000],
[0x15b82f70b456f05a,0x10595765a05730,0x5f57274e5707a40f,0x48fc4c57920e678c,0xe07720bc76a0b45,0x4a28b53828053227,0x852226252025d518,0x2525102496f80406,0xe60376e00316d002,0x6ce01b6c60166be,0x127670ad10947d2,0xbd4eb63a49550d55,0xd46e4b705d4ab000,0x2670051b35770020,0xaf5670b12ff5eb14,0xd5d913a5d012f5cc],
[0x155821151650d55d,0x5e8fd05b10a5,0x7a4fc2bb1212b711,0xf2b311d7d04f62bf,0x57800005b05e10a8,0xbe57951a20904220,0x704171028e5620fc,0x7bc35310400320f5,0x4c10751d21151660,0xe48010947d00005e,0x5b10a8be2bf5780,0x310b4bd10751d2b,0xe4a246d240105394,0x46b20a9a92419912,0x3199723596a20d5f,0x73525df33b5e5343],
[0x10072c347e2bd4eb,0x2b82b42b22b62,0xbe2c02ba58200626,0xb47900026225c266,0x26826426025e5810,0x52134ac00020620,0x820e21020a20c580,0x41bb55b1b956b0,0x1b61b21b41b057,0xf00310947d00010a,0x10410657e0020b34,0x780000b40b00ae57,0xd00105d4ab00005e,0x5a05857c0000075,0x5a00955f00000200,0x457b5798bf17b3be],
[0x122746e4b7000984,0x5d358d22646e4b70,0x9825d158c22046,0xe4b700097e5cd58b,0x20d46e4b700096a5,0xb958a20c46e4b700,0x96b5b85891c350d,0x55d0009154155881,0x7b50d55d0003bf8b,0xf5870ad50d55d000,0x26776758604650d5,0x5d00021171158500,0x93c14ad0003ba3b8,0x3b43be3b63bc5840,0x835f56036955c00,0x360362364366583],
[0x135f6164840007c4,0x10559935e6144830,0x7c310b59835d61,0x24820007c110b597,0x35a6124820007c01,0x559635961048100,0x7bf10b595357610,0x4810007be1055943,0x5660e4800007bd10,0xb59335560e480000,0x7bc10796a5923536,0xe4800007bc10559,0x124246e4b70005f7,0x9a859023446e4b70,0x9945e358f23246,0xe4b70009905df58e],
[0x137b62948c0007d7,0x1075a537a62748b0,0x7d410b5a437962,0x748b0009831075a3,0x3736234890007d01,0xb5a237162348900,0x97f1075a1370623,0x4890007d11075a03,0x6f6234890007d110,0x597f59f36e620488,0x7cf10b59e36c6,0x1e4870007cd10b59,0xd36961e4870007cc,0x10559c3656184850,0x7c710b59b36261,0x64840007c510b59a],
[0x15b239563a495000,0x7e910b5b13936394,0x940007e610b5b039,0x2639494000995107,0x5af3916394940007,0xe71075ae38f63649,0x30007e510b5ad38b,0x6354920009911075,0xac38a6354920007e,0x31075ab388632491,0x7e110b5aa3876,0x304900007df10b5a,0x938562e48f0007dd,0x10b5a838262e48f0,0x7dc1055a737c62,0x948c0009851075a6],
[0x1cc747b0004672bf,0x5bd430cc747b0004,0x652bf5bc42fcc747,0xb0004632bf5bb42e,0xcc747b0004612bf5,0xba3fcc1b4aa00005,0xe2073b55b93f2009,0x55fbc55590001b53,0x635b83f1bc555900,0x3611b55b73a564d,0x49c0009a91075b63,0xa464d49c0007fb10,0x75b539e643499000,0x7f11075b439c6404,0x980007ef10b5b339,0xa6404980007ee105],
[0x15d85df9351b75c6,0x4ee50d55d0004169,0x155c54d736955c35,0xf5600005d15df267,0xaf0035c44ca0095,0x5f00755a00053351,0xc3655c34c6bc5559,0x955f0003be3b55,0xc24b146e4b700040,0xe26640a40c268410,0x10a0b55c149d46e4,0xb70005f62c15c047,0x1c1b4aa000416268,0x5b3bf2672114155,0xbf43946e4b7cc747,0xb00010a2c15be431],
[0x1000005360533521,0x3621b55cc1c89172,0xf95642947680b28c,0x17d00026705b417,0x5ba3bf0af50f5cb5,0x2950d55d00010a2b,0xf20b5ca513bc5559,0x955f0005255105,0x2151c53e5c950bbc,0x55590002bf21105f,0xb45255335212671,0x75cc5c84fa00955,0xf35f5600002675df,0xb45d15ea41705b5,0x821b75c74f735f56,0x2676d30b45d1],
[0x15a27cf59e7cd59d,0x7c759b7c559a7c35,0x987c15977bf59510,0xa57a1b3577000267,0x505e8fd05b5cf5,0xcb3be5690ae57d0b,0x12fa7680b250e247,0x6bc0114164ff0002,0x6700505b0b45ba5b,0xe5c25ca5da1b15ce,0x1ed9355c65825c76,0xd20264164ff00026,0x705b0b45df5d15d8,0x5ea1b75cd5833651,0x6d36716288e27a87,0xc25e6e10326cf01c],
[0x120f045209042207,0x410007115d05cc5,0x200c65320df77a31,0x278c3340ae57d0b1,0x30576e0b851424d3,0x635b83615b76c201,0x41b457f1b15ce1b7,0x5cd5eb14d5db13c5,0xd913a5d012f5cc12,0x65cb11c5c31125c1,0x1105bf10a5bb1035,0xde4bf2c05820b551,0xf2bf56d2bb1212b9,0x1152b710b2b51042,0xb30ff7ef5b37df5a,0x97dd5a87d45a47d0],
[0x10b441710a2b22b4,0x2b62b87d15d44fc2,0xbb1212b711f2b311,0xd7d04f600010a2be,0x5d35822bb1212b91,0x152b710b2b51042b,0x30ff2bf4577d05a2,0x7cd59d7c559a7c15,0x977bf59500005f2c,0x10b5d22f174e570,0x5a020454a0f39523,0x4e7a434d0ae57d0b,0x12f55b90fe7bd593,0x5f65c010a5be4164,0xff00026705f0b491,0x52c15d151a211585],
[0x17d15d4524073728,0x2c12b94a12b74a02,0xb549f2b349e21055,0x457b5484675bd465,0x5bc4635bb4615ba2,0xbe5d310b5d22c15d,0x19141c54164ff562,0x28f7675867115d00,0x26705f0b45d608,0x97362da5335c8589,0x1425cd58b7e35ab9,0x7f5a121055400026,0x705f0b42bf525521,0x1075d506c7252b75,0x204d457612421055,0x42be5d300076605f],
[0x144520b5ca10b457,0x2105540b45d60002,0x6705f2bf05a5d052,0x15d851559414c582,0x13857211856a10e5,0x661075641017ee5b,0x27dc5a77cc59c7c4,0x5997c05967be5945,0x7b54800005f2bf52,0x11055d751559414c,0x58213857211856a1,0xe5661075641017e,0xe5b27dc5a77cc59c,0x7c45997c05967be5,0x9410457e1075d552,0x6b7242b6577125],
[0x107305b5bf3be445,0x7282c110b4572105,0x5457b5482be51f2b,0x94a12b74a02b549f,0x2b349e4171c54672,0x846520746320646,0x120591558896a58a,0x41444b5b82f70b45,0xd62690b056228f76,0x75867115d0000267,0x5f5d95085f75905,0xa11525e358f5df58,0xe9a95b67fb5b5995,0x5af9915ac10657e1,0x55d75772b75cd31,0xa72406c77a0c73be],
[0x11b93b51b88be579,0x8fd57a00005e10a0,0x5b5db5843bf5873b,0xd1bc3bb1bb3b91ba,0x3b71b93b55b98be5,0x798fd57a20654f05,0xa57c2094da05928d,0x5771255620fc7d15,0x9f7bc59110457e10,0x75a120f54c211516,0x7115d000005e2bf1,0xa97f5da57e10559,0xf1075a097e58b7d0,0x1255cc3195762b67,0x7b0c672506b5215d,0x85d132577e0d1524],
[0x11525e358f5df58e,0x5d158c57712596a5,0x929a95b67fb5b599,0x55af9915ac9835a3,0x7d15a010657e1055,0x917bd0fc56328d05,0x857c05b5db5cd58b,0x97f5da20b5ca10b5,0xa47d556d21151605,0xf5d97675867115d0,0x2672bf5dd5843,0xbd1bc3bb1bb3b91b,0xa3b71b98fd5583b5,0x5c200021010a3be5,0xdc5843bf5873bd1b,0xc3bb1bb3b91ba3b7],
[0x15ba5bc5c05c85d8,0x5b0b15e01dc5772,0xb09283178d318f77,0xb0c65215c95245de,0x53f0ec51d0be5110,0xb479934877730d76,0xb2ff0b057d0af567,0x4164ff0002675df0,0xb45cd5bc5c05c85d,0x15d85ea3bf0595df,0x1e357b2bc92c3238,0xd719877f0d000026,0x74175d13bf0590b1,0x5245de1c49144b34,0x164ff0b55083be5d,0xc5b85895f75905a1],
[0x121151605f5d9000,0x2675e24c58fd5cf5,0x4a0f300457b7a434,0xd0035c40ae57d0b1,0x5e04164ff2115160,0x5f5d90002675df0b,0x45f75ba5bc5c05c8,0x5d15d805b5e15802,0xf07c20d06220b05,0x720904e207048731,0x2cb7212a971929e7,0x152987132935831e,0xd5731d656b1d0567,0x1cc5651c893532e9,0x2530e91d30691930,0x9172fb000210417],
[0x110b5e3568209562,0x3bf5df05857c05b5,0xe15eb14d5e51495e,0x21485e11455dd13d,0x5d913a5d012f5c91,0x1a5c11105bf10a5b,0xd1095bb1035cc126,0x5f65c02c05820b55,0x1f5de4bf2b91152b,0x51047ef5b37e95b1,0x7e65b07e55ad7e15,0xaa7dd5a87d45a47c,0xd59d7c559a7c3598,0x7c15977bf5952bb1,0x212b711f2b311d10,0xa5d37d04f62bf5dd],
[0x12675e220b5e52be,0x5e410b5e37115d00,0x5e5ef4a14675e,0x90002b95ee4a0465,0x5e80002b75ed49f4,0x635e70002b55ec49,0xe4615e60002b35eb,0x5482be5e400057b5,0xea5bd2be5e400046,0x75e95bc2be5e4000,0x4655e85bb2be5e40,0x4635e75ba2be5e,0x40004615e65ca2be,0x5e410b5e300020b5,0xe55d310b5e30002b,0xe5e44d92675e2000],
[0x15245f32c157b5ea,0x5e5ef0007285f25,0x542be5e405e5ef00,0x2105f128f7115d0,0x5e5ef0005625f01,0xc44165c59144b376,0x75332695100b5508,0x5b85895f75905a11,0x525e358f5df58e5d,0x158c57712596a592,0x9a95b67fb5b59955,0xaf9915ac9835a37d,0x15a010657e105591,0x7bd0fc56328d0585,0x7c5cd58b3be5dc05,0xb5db97f5da211516],
[0x17f15b47e75ae991,0x5ac7e35ab9855a67,0xd75a59835a310657,0xe2615121055d7520,0x6b7242b65771257,0xd15d441653176753,0x32695102105f1267,0x5e25245f32be5e40,0x5e5ef10b5e32b75e,0xd2b55ec2b35eb2b9,0x5ee0000b45f55812,0x650de25f0db25d0d,0xa2630ce78d33777f,0x3212675e20002682,0x605d05de0b15f407,0x32105f17285f2000],
[0x15f70009145f91e3,0x57b5ea4165f70009,0x2d5f85312105f126,0x75e22695f6000416,0x5f745505e5ef0b45,0xf50002695f65c351,0xd06436450e7212ab,0x5110535721187152,0x9b7cc4f156650a0a,0xe57d0b15f4540099,0x53608d5320895260,0x767442ec73a2e173,0x62da72a2c45f7590,0x59714f58d1475df5,0x8e5891425d358d57,0xd1315d158c9a95b6],
[0x15c110b5e32675,0xe240b5fc40d5fd26,0x95f60b45f54115fb,0x40f5fa0005fe1bf9,0x145f900040d5fd1b,0xe9145f900040b5fc,0x1e192d5f80004115,0xfb1e092d5f800040,0xf5fa1c55625f0416]]

def B1cP : List Nat := List.map fw (B1cP_0)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem B1unsat : ¬ FormulaSat B1F :=
  checkW_sound B1F (unpack 12 B1cK) 12 B1cP (by decide +kernel)

theorem L1 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 g1 t → 5 ≤ t :=
  size_of_unsat2 5 4 g1 B1rows (by decide) B1unsat

def g2 (x : Fin 6 → Bool) : Bool := (4278471758970879 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def g3 (x : Fin 6 → Bool) : Bool := (240665498895253503 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem L2 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 g2 t → 7 ≤ t := by
  intro t ht
  by_contra hlt
  have h0 : PEqualNP.MetaComplexity.HasCircuitSize 6 g2 6 := mono ht (by omega)
  have h1 := PermInputs.relabel_size (![5, 0, 1, 2, 3, 4] : Fin 6 → Fin 6) g2 6 h0
  have e1 : (fun x => g2 (x ∘ (![5, 0, 1, 2, 3, 4] : Fin 6 → Fin 6))) = g3 := funext (by decide +kernel)
  rw [e1] at h1
  have h2 := gate_elim2 5 g3 4 ⟨fun i => (10 : ℕ).testBit i.val, by decide⟩ ⟨fun i => (0 : ℕ).testBit i.val, fun i => (19 : ℕ).testBit i.val, by decide⟩ ⟨fun i => (0 : ℕ).testBit i.val, fun i => (10 : ℕ).testBit i.val, by decide⟩ h1
  have e0 : (fun x => g3 (Fin.snoc x false)) = g0 := funext (by decide +kernel)
  have e1 : (fun x => g3 (Fin.snoc x true)) = g1 := funext (by decide +kernel)
  rw [e0, e1] at h2
  rcases h2 with h2 | h2
  · have := L0 4 h2
    omega
  · have := L1 4 h2
    omega

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4278471758970879 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t :=
  L2

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [11]⟩], 12⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4278471758970879 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_77900__k7

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_77900__k7 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4278471758970879 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4278471758970879 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_77900__k7.upper, PEqualNP.Outside.V_meta_77900__k7.lower⟩
