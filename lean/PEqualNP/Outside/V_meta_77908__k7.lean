import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

-- Gate elimination and input relabeling: adapted from odinfree (open-goat/pequalnp-proofs PR 73804) via foudress
-- (PR 74916), Apache License 2.0.
namespace PEqualNP.Outside.V_meta_77908__k7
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

end PEqualNP.Outside.V_meta_77908__k7

namespace PEqualNP.Outside.V_meta_77908__k7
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

end PEqualNP.Outside.V_meta_77908__k7

namespace PEqualNP.Outside.V_meta_77908__k7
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

end PEqualNP.Outside.V_meta_77908__k7


namespace PEqualNP.Outside.V_meta_77908__k7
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

end PEqualNP.Outside.V_meta_77908__k7

namespace PEqualNP.Outside.V_meta_77908__k7
open PEqualNP.MetaComplexity

theorem mono {m : ℕ} {f : (Fin m → Bool) → Bool} {t t' : ℕ} (h : HasCircuitSize m f t) (ht : t ≤ t') :
    HasCircuitSize m f t' := by
  obtain ⟨C, hf, hs, he⟩ := h
  exact ⟨C, hf, le_trans hs ht, he⟩

end PEqualNP.Outside.V_meta_77908__k7

namespace PEqualNP.Outside.V_meta_77908__k7.PermInputs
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

end PEqualNP.Outside.V_meta_77908__k7.PermInputs

namespace PEqualNP.Outside.V_meta_77908__k7

open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def fw (c : List Nat) : Nat := List.foldl (fun a x => Nat.lor (Nat.shiftLeft a 64) x) 0 c

def g0 (x : Fin 4 → Bool) : Bool := (61160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def B0rows : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]

def B0F : List (List ℕ) := enc2 4 4 (rowFun 4 g0) B0rows

set_option maxRecDepth 100000 in
def B0cK_0 : List (List Nat) := [
[0x8310000c01782e05,0xa000000000000000,0xb0000000,0x560a800029000000,0x28,0x9c0002600009,0x4000000480000002,0x3000000000000000,0x11021000080000,0x1f03c07400000000,0x700001b0000680c,0x81802e0000b01502,0x804c000000240000,0x880002003c0700d0,0x1802c0500901001c,0x300500800c01001],
[0x8000000000000000,0x16c2d0000000000,0x0,0x590b0000,0x2b8000000002b055,0xa8000000000a614,0x8288000000000000,0x0,0x5009e138268,0x2604b094,0x1240000000000024,0x4708c0002284408,0x6108208400000000,0x3f07c0f41e0000,0xec1d0390700dc,0x3606a0d019832],
[0x8000000000000000,0x0,0x112000440871,0xc00000085000210,0x831042044007f,0x7e0fa1f,0x7b0000000007,0xa0f21e03b8760ea1,0xd0398000001c8388,0x700de1b83686c000,0x3586a0d21a033,0x8660ca000320630c,0x41843005f0bc1740,0x5c000000000000,0x0,0x0],
[0x8b0000000000af15,0xc2b4560ab0000000,0xaa000000548a81,0x4e298528a4146288,0x508001400004f89e,0x4e89c00000,0x0,0x136000000001340,0x0,0x2640009812e,0x0,0x0,0x258000951280004,0x9800124000488000,0x2404788e11a000,0x2304588a],
[0x8d50003500000000,0xd30003486,0x88001a0000000000,0xcf19c334,0x6600019600000000,0x0,0x0,0x194000648c80003,0x1c00000000318000,0xc500031061800184,0xc100000000,0xc017e0005f00000,0x2f4000000002f00,0xbb1742e45c0b71,0x6c000000000002d4,0x5a0b31642c400000],
[0x8ec000000758001d,0x4000748000000007,0x4000000000738e60,0x394,0x1c8000000e3,0x388708e000000,0x6f8001bc3746e0d,0xb000000000000000,0x0,0x1b4,0x6c80000000000,0x0,0x3606b8000000000,0x0,0x0,0xd6],
[0x91722c0000000000,0x8a91400044c8,0x90002224408790e2,0x1a43000000216428,0x8490820e00083105,0x20840c8100000040,0x4000000000008000,0x1fe3f87e8fc1f63,0xe8000f91f03dc7b0,0x0,0x7a,0x8f40000000000000,0x1e63c80,0xf1000000780ef0,0x770001da000,0x0],
[0x8000004bc9712d25,0x84ac951290000009,0x412724c000000000,0x49400124246488,0x0,0x4840000000000,0x0,0x0,0x480001,0x1f23c00000000000,0x0,0x23a0008e00000,0x11b2344640,0x1180,0x0,0x0],
[0x8000000000000029,0xc000a68000000000,0x0,0x0,0x14c29652800149,0x14828e51,0x8a29442865080000,0x282000000000000,0x0,0x0,0x1400004fc9f,0x13d27,0x84ec9d1390000000,0x2700009b9360,0x4d4,0x9a1332644c498000],
[0x800000000b78002d,0xc5b4b616b0000000,0x2d4000001690,0x0,0xb4167,0x598001652c858,0xcb1161000580af95,0xe000574000000000,0x2b856cad0,0x2b256000000000,0x1572ac55400,0x1540000000000000,0x54ca,0x91512a053c000000,0x0,0x0],
[0x9810000000000000,0x6000,0x2fe000000000,0x2fc5f4,0xbe00000000000000,0x0,0x0,0xbd97a0005,0xe400000000000000,0x5e0bb8002ec,0x0,0x2ea5d0b980000,0x0,0x0,0x0,0xb91710005c000000],
[0x8000006a0d380000,0x0,0x0,0x698001a5000690,0x1a334468400000,0x340000cf80033c67,0x4ce000000000cd80,0xcd1993306,0x5ccb00032a000ca1,0x9332464400000320,0x63c0000000063800,0x18d31862cc500000,0x18931061c0,0xc30003,0xa61000183304000,0x0],
[0x9cc3960000000039,0x4724e41c7000718e,0x29c4000000e19c23,0x82000e000037e6f8,0xde9bc000000dd9ba,0x372000000003706d,0xcdb0000000000000,0x0,0x1b5000000000,0x368,0x1b336400000,0x0,0x0,0x3626c0000003,0x5e6b8d68000006b0,0x6acd51a9],
[0x8000000000000000,0x3dc7b40,0x0,0x0,0x7b0001eb,0xf51e900000,0xf41e73cc000f29e,0x43c6788000003c27,0x8000000000000000,0x0,0x77c00,0x1de000774ee1db00,0xed1d93b0000e,0xb9d6000754001d43,0xa6748000003a2740,0x39e738e6800],
[0x8000000000000000,0x21e43a0010,0xe0004360010d2194,0x3085c0021642a850,0x21342400108800,0x8410780000083,0x906a0c00082d0520,0x941081d032054080,0x101a02402800001,0xff3fc7f4001fc3f6,0x7e8fc8003f07dcfb,0x1f50007d0f99f200,0x7c4f80000000000,0x7bc000000,0x0,0x0],
[0x8000000011f00000,0x8f51e23b0000000,0x23a4720011c2374,0x6c00000235000000,0x23446600119231,0x0,0x4600000000,0x1178000000,0x11700000000116a,0x2c45600000000000,0x0,0x4548a40022800,0x22744c8940,0x448001118000,0x88800000000001,0x10a200000010f800],
[0xa614c097c0000000,0x0,0x978000004,0xba000000004b896d,0x2d00000096400000,0x9612b8004ac00,0x2554a894c0000,0x0,0x948000,0x4a2000000004a0,0x93d2700000093400,0x9312580049,0x40000024949091c0,0x48c000002450,0x244486001,0x210000009052023f],
[0x8000000000027a00,0x9e40,0x0,0x9e0,0x0,0x4ee0000000000000,0x13b0000000000027,0x54e8000000004e69,0xc938800000001382,0x6f0000000026e4da,0x9b135a6a4d29a000,0x4ce000000004c,0xc994000000000000,0x990002630,0x0,0x98800000],
[0xaac556aa954aa800,0x0,0x2a754ca95522a35,0x44a855029f53ca75,0x4e29b534a654c297,0x52ca554a293524a4,0x54828f51c0000028,0xd518a2d45000000a,0x254428750c000002,0x85508a0d41000000,0xa05400004fe00000,0x9f80000000,0x27d0000000,0x4f8000000000,0x0,0x9ec00000],
[0x800000b8970ae000,0xb7d6,0xf2dd000000000000,0x5b8b6d,0x6d2d95b0b5d6b000,0x5aab5000000000b4,0xd69000000000002d,0x15a0b3c002ce59a0,0x166000000000000,0x2cb594,0xb25642c758cb1562,0x2c3584b05602bf57,0xcaf55e2bb574ae55,0xc2b7000000000000,0x15b2b5568acd,0x592b1560abd572ad],
[0x8000000000000000,0x17b0000000000,0x0,0x0,0x0,0x5ea0000000000000,0x0,0x0,0xbd0000,0x0,0x2f300000000,0x2f2000bc57800000,0x177aee5dabb17,0x5aea00000174ae85,0xceb9972ae4000001,0x7180000000000000],
[0x8000000000000000,0x0,0x0,0x0,0xbdc00000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],
[0x8000000000000000,0x0,0x0,0x0,0x0,0x2fd00000,0x0,0x0,0x0,0x0,0x2fc5f6be800,0x0,0x0,0x0,0x0,0xbe57c000],
[0x8000000000000000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],
[0x8000000000000000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],
[0x8000000000000000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],
[0x800000000000000,0x0,0x0]]

def B0cK : List Nat := List.map fw (B0cK_0)

set_option maxRecDepth 100000 in
def B0cP_0 : List (List Nat) := [
[0xa479668fe58a3b00,0x6b8d61aa758eb9d,0x93ba3602857f8073,0x4e288d2ae4346b8e,0x5723914800c4fa43,0x352b42dc962554bf,0x55aa8f362a3bdda8,0xc1468e0001ae5646,0xb1581aa55cea9d8a,0xa65502817f007352,0x28cd3ae534ab90d1,0xae395c8e45200313,0xe90edc96355802c5,0x1a380006b9591ac5,0x606a9573aa7626c1,0x5a2a6550281552fd],
[0xe284d188d34b0e30,0xf895352af5346ad4,0xc806500d08dee274,0xd6ac54e1ad537c79,0x4803a508dd8fa2b3,0x53c6bd4ef525221b,0x94461f4e38853961,0xb4db87537e2b4e80,0x3c3b014732bc500,0xa40066880389f49e,0x6a5671a759869565,0xdbf2dc6c5477bb51,0x828d1c00035c6b0d,0x53aa76e28153b000,0xe6a4651a7178694,0x579a31532fd29cb7],
[0xa8ff76c14002b561,0x2a3bddb050006c58,0x428df76c14000a36,0xe9ffddb050018a1,0x83292f0ec04007bb,0x60aa2fc3b010009f,0xd8228af0ec040017,0xb606a27c3b010001,0xbd8100734a284d1a,0xe395c8e45200313e,0x92cd4acf34eb36de,0x969550bf953b0014,0x2bfcd8a8ef76a305,0x1a387769e1db2777,0x689d9d9a757609cd,0xd7a7075a9b9d5a6c],
[0xfbb60be1d8080056,0xab9593184fd8a18,0x3000790c5d3ee286,0xc001e33164f98a1,0x83000788c553de28,0x60c001e1b144f58a,0x18300077cc4d3ce2,0x860c001de3124f18,0xa183000776c453be,0x2860c001db3104ed,0x8a183000768c3d3a,0xe2860c001d9b0e4e,0x78a183000760c353,0x862860c001d7b0c4,0xdd8a18300075ac2d,0x3662860c001d5b0a],
[0xbb361cebd863ad61,0x6000d61aa550a98d,0x731d00627d210a54,0x732d45acaf14428d,0x83bb061aead85000,0x14069d8e00313e92,0x852ae497230051b0,0x7768c3c002a81406,0x958d80313e93852a,0xe397631451b0776c,0xc40002a614068d8d,0xa4f25453b9504e,0xa53d3994e4fec100,0x27c4f56718c80b5,0x5ab6155ad7552b59,0x53ad535cb795ab09],
[0xbab615eed82800ea,0x6c818f0a15fe6c58,0x43ad616ebd863b36,0x1ceed888003546b0,0xd731f4732bc508a4,0x66900389f4966a,0x567dbd2d2aa18e9a,0x763868d8d2a7600e,0xd9887bb60aed1879,0xb161028d83bab614,0xd61aa35c2818f,0x313e90852a3996,0xa2da578a335001cd,0x3b1c34ac6cd1b1a1,0x42bfc51b07760c35,0xd5b0a362c21ddb11],
[0xf876029fd8217b60,0x6000382744ec9e13,0x916e2e05c8ba71f6,0x48a1fa9b20000925,0x91a86ea6c8000145,0x644a17a9b200000e,0xd908062ea17cb985,0xe2e2174b785c8f47,0xc0350020da8cdca8,0xde6ec2a038aee99a,0x99e57239148b6cd7,0x31fb38c655931855,0xea68d5a994f6a58b,0xba95562a70d6a9b4,0xfaa60bca97e3ca40,0xbdb030dec09e4317],
[0xc4f6520041c9bc07,0xab822383106e6e81,0xdb21000d0d2054a2,0x7aca0008393780f5,0x6fc470600dcdd03b,0x642001a1a3ea944e,0xd93809486acd20ab,0x2492c8fa9b200008,0xf922246286c98029,0x410a24ec1b4573c5,0x124e213f5c24f570,0x3c0020dcdc94306,0xa5159103b642001a,0x1b456a6c3d202420,0x7111992aca4f8028,0xbc0064f6a58bba95],
[0xaddf0ec053fb04ea,0x6c80002b03589d13,0xb2784e49f1962ca2,0xf00193e00a2ee1a1,0x3d9316226358a998,0x10a7e0c01682804,0x8300421aa9485aa,0x2212a8087a82e3ec,0x913c9304ee4bfc3b,0x12f6c0d3fb04000,0x1c13a5854e51f4b7,0x1702e45d105b2b01,0x8447c20f1ee8347,0xb20b1ea001095346,0x540149e846276114,0xa2b220004f8a1140],
[0xc800e71ec2e86f60,0x4000383776f85c59,0x932f4eab1939ac5f,0xec04002b00e06b0,0xbcb310041b50406b,0x3e12003947b0b81b,0xd810000e0dddbe16,0xf660cb13eaca4f2b,0x213bac7f0ec04002,0xb00e06b13a2722f2,0xcbc0106b43c1b504,0x48b1152003b86f60,0x40003837c70ec558,0xf17765c021088e14,0x1e38000212414832,0x8bb2d5929e805178],
[0xf1f52a1bd810000e,0xdddbe3877285de1,0x8907004cb59b8020,0xda8c8359f093027a,0x3d8606586d587985,0xdec08000706eee5,0xbbd3586304801b3,0x60084341790b05c4,0x2416907058000874,0x3066a00836a220d6,0x7c24608e8f617c37,0xb020001c1bbb882e,0xacd00106d4261acf,0x84840ff1ec2f06f6,0x4000383777005cd,0x998020da820359f0],
[0xc81411255170006f,0x8e40bb90e20c0243,0x6b390041acfb86d4,0x351f43448610ec44,0xc6b1a34a02000005,0x36ecb59b80366d07,0xc0fc1402104c0606,0xf604000383776f2d,0xf1c13877285dc035,0x3586241d9c32da2c,0x619068ec61c18293,0x1a78f47c18f32e0d,0x40098a1940da8c90,0x5a9f0080024c09e0,0x126e21182283005a,0x980c426a0c03a81],
[0xb2da2c61906aa341,0x6a8a0980e426a0c0,0x71e00ac3c85b3c6,0x5b458c320d54282d,0x5041301a84d41800,0xe3c02002b0f212ce,0xc0210d04642c0d90,0x902708cd441b3370,0x5cc8b1e114c583db,0x120df2290f48241b,0x1f8ff06a0041b59c,0x86f6040003837b6f,0x8dfdc3b902ee4388,0x3009674010868192,0x160608482b83065e,0x161b462a1dd94899],
[0x8a45b6ac805ab15b,0x4abd6caad5b0aad6,0xbaa95aca9d6a97b6,0x6f218bbc462aef1,0x893bb622ed9883b4,0x61eecd873b061aeb,0xd863ad616ead857b,0xb60aad58480035ec,0xf996d1630c835532,0xb54b04c0790c008,0x42d9e109676c3830,0x47a3e01a80106d46,0x52604f32c36d0c19,0xaa1350643d4171f5,0x2a1bd810000e0ddd,0xca17720c02002b3d],
[0xb3e000ac99f80421,0xa03c8580e2120360,0x933600400002b3d0,0x12ce883b38860cd6,0x9a32a426a0c87a82,0xea078fa952ec01,0x8bab342e6cccb8b3,0x22f2cc4b7b3072a3,0x79c88d9712349c30,0xce706325c08c46fc,0x2fdbe8bb6f42d1bc,0xae6ec2a0d6ae80e,0x2bba66a6799298a6,0xa5997c9565da519,0x729365b24996a916,0x592419608f657239],
[0xa479668fe58a3b14,0xc52b406a6501a,0x493462a1dec7a20b,0xa82640a0813e90d,0x5496154e582dc966,0x362c20d7b3e760c3,0x5ddb11766c39d7b0,0xc75ac2c51b07564c,0xfc0017761c9f5be3,0x865581b5a080735a,0x330d58a434e288d4,0xae634ab90d1ae397,0xc95657239362c20d,0x7b3e776c45d5b0a0,0xc39532a8558d48,0x52b405bde1d809af],
[0x80148ed081db2100,0xd11a3349694d498,0xa036078d1004a432,0x1a8fc7fa4522f54c,0xe954d38556cf0249,0x646001a234a6a490,0x1230396860149e83,0xc2760d8a084227e1,0x6259c7892706261,0xce0700041b9cb286,0xad6a890a28ac881d,0xb21ea6c800034468,0xcd258a03c48ed080,0x39ad1726ac5b9a91,0x9469c5e1a515e68c,0x54cb44892fd29cb7],
[0xa775849d560a7358,0x9fd8206f605e1d8,0xab267eead850a36,0xeec1868002ef1ea,0x401ad148df5a4348,0x108447320f1ca00,0x10920a419475a396,0x56922e9582e896a9,0x15d830d0016e4d68,0xa568c0149daf327a,0x124a18432821089f,0x8418a0756261ca06,0xcd1123b4228ac880,0x71e212d11a33496,0x94d35a9314078d14,0x80a4068753ce4038],
[0xb4c2776210ab8069,0x2d4c66b4b17cd1c5,0x9b4515ad0c53cbf4,0xa72dd23cb347f2c5,0x1dcaf46ceed88bb3,0x61cebd863ad616ea,0xd85000e3c4258f48,0x46286b5a4a7d0da2,0x85a50c269a4f25c2,0x4cb12852de96c768,0xc3d5933f0006b53e,0x86d142e01a4933b0,0x88293e00a0d80093,0xdac40e27d5bb956b,0x668dc5000313e90a,0x5a8b90d68153cac3],
[0xbb361cebd863ad61,0x6000d6b49628d481,0xe23e480285a695f6,0xf4806dba3eb044ba,0x590b368c71c1c001,0x6e755a60c297092,0x95933f75ec301db2,0x1768c3c001ad0791,0x2e2827d0da27da60,0x52820cca185227e,0x1409e8402760fe23,0x1be8ac786269cf28,0xac880031e692d49a,0x103d696ca4a08332,0x861489f85089c752,0x231be8ac7841e345],
[0x8714532384a32223,0x8de4ada460136d51,0xd2432372c056d5e3,0xd6d10e0c5b0ad120,0x1b2795869dd61275,0x5829cd6027f6081b,0xd81787602ac99fa4,0x9646eb58580035a2,0x7dabb8b2ee1a81ca,0x444808f89db4f64c,0x91d5af536400001e,0x24447c50da700948,0xa42521908aa072c1,0xb34448ed09a58be6,0x8e2cda28ad96e91e,0x59a3f9628ed24b23],
[0x8a56a801084af321,0xabd485af421ea080,0x142277c78832466,0xa6000019b500a6dd,0x9689e9328d004aea,0xe54bb8068634d,0x438b5224f604fd27,0xc0141b00127b5889,0xe561a775849d560a,0x735809fd8206f605,0xe1d8080068ade0bb,0x86a0e0d440294356,0x24fd5513b54e5159,0x17536400001e13c2,0x808fda8127b027e9,0x3e00a0d80093dac4],
[0xae2706874380020d,0xad564208235ecf85,0x1b0776cc415933f0,0xdec08001770d4de4,0x5031962921e3e2ae,0x4fad598f9ad15a6a,0xc5bcb14752d12109,0xe006295aa34424d6,0xf0b6d803f6e01098,0xa14796d0ad9af67c,0xeb585bb061a28d83,0xab267e001bcb1490,0xb1f15727d0dad54b,0x534d186ac1741ac6,0x3e6ad73cb949a6bd,0x9f3b461e001575bd],
[0x8e342002107aa490,0x21da430870126e18,0xa9956306798d1a36,0x586d850a3cb6856e,0x8eb4741aa8d05aa2,0x83c0820e01d83206,0x20a811426a0d3cac,0x34eeb093aac14e6b,0x38fa9535ecf851b,0x776cc415933ff0e,0xc053fb0475ac2c00,0x17786242c3537900,0xad5d8f9ab5ce6b57,0x40a4006ac4b5b4c2,0x7627d27dbd2d9620,0x9d5bf2e0e050ba7a],
[0x8020e2d629a32a86,0xcd437b02000de40,0x310e424e01be3777,0x4e41ca38a70e5dc,0x350046b2d1d058f0,0x41a3a28e193a546b,0xa9019d64424d8c08,0x16281d80100091c8,0xa24221690082c04a,0xea000019093806f8,0xe28bb8040e2d618f,0x9ad68c6ad738a400,0x627d27dbf2e16e0b,0x3b8343adf1058705,0x889e80527d6acabc,0xabc7d0d0c44c5d19],
[0xab267e0018832d0e,0x2278b7b5c63e6ac5,0x51ad5d12c11e9af6,0x7ceb585800620ac0,0x52b5b00843415109,0x270acd8c1731cc9,0xc4c3130e124d16c7,0xf4081c19e9070200,0x24dc10b6af054c4b,0x2c36c011ac86b3ef,0x1f43443066a01cc6,0x6f2c408721270,0xdf1bbb82720e51c,0x537b70ee3cbbb5a3,0x6a0080032d13c025,0x9cc9946441d9c06c],
[0xb0d75ec31d6b0b75,0x6c280031021c8485,0x2b5e0149f56527b5,0x929e56427758e9d5,0x6327358a5e003175,0x6685cd999716645b,0xd9827f609e1d8097,0xb606001be3806eee,0x20bb0706ba321a71,0x6f358c7d5835b976,0x944d5ae714800d57,0x9811428dee8983b7,0xc5c6d915672a8d1c,0x121c6ec7d64c09b9,0xe2123d85c35ecf9,0xdb310146c1dd5b0a],
[0xdb62bb71cbc5d130,0x5734bf5c52eb6fcb,0x7db22a96f5aa5b96,0x8cd686b352198d10,0x56346164d5c6ab61,0x1bad746c3551a2d3,0xc64349174d08532a,0xf5a86b18f9ab154a,0xc1adccd4cf325314,0xc64c330d2ecc14b3,0x2f92acbb4a32d522,0xcb24832c11ecae47,0x25ed81ab267feed8,0x29af67cf218bbc46,0x2af0d8a3be626ef1,0x893bb622ed9883b0],
[0x804414d1c8481c41,0xa3a20e19ca406750,0x9a8321ea080071e0,0x1000e8e90a218c65,0xb03474163c1068e8,0xa3864e951aea4067,0x40021262ac659180,0x36be018b78842e21,0xf8bc8782ea1d4b98,0x7490c87242216900,0x82c3835d2eed69c7,0x17c70c5cdbc15a6f,0x4579c597a72a611c,0x897f7125ddc19716,0xec555c096d6fa59e,0xe517bb845cada159],
[0x87d6841881eaeb2f,0x18b885d2ea1d4b,0x98742ded72412108,0xf47d64020b95e8d9,0x9a8321ea08a2b22,0x76c855933f76cc4,0x1de312768c3cd7b3,0xe2f6c0dd5b0a001c,0x780400365ac404f3,0x7c1432d5bb37e2ec,0x1c5b1b292860d0a0,0x83327e0ca271d088,0xc6e400343696c381,0xbb6200841d4f9095,0x4043d41000e3c020,0x8510c416d854f906],
[0x94369c5042aa4523,0x24f42693f0944ec2,0x423f223164f2d5d3,0xcd14ceec513af554,0xec0380020ddb134f,0x11121d0eb822e0d5,0x4485be4a1235124b,0xb18ce20bb31b3437,0x112c41f03f304679,0x6008c84d5109543,0x4a47720c68e82db0,0xb4d1072150bb802d,0x96f1264b9182c65b,0x10d03242c0c51c3,0x27060c931416ec3c,0x529aa63e6b453b4a],
[0xb07756c280030f55,0xc278d5b6800a4f41,0x893b060515910002,0x7c508a04476ce3f5,0x23009a946f122ab0,0x486abd20aae47eab,0x623833492c8fa9b2,0xf1873430725,0x5b300948e3f5218,0xfba94d912290e482,0x4311f90baa474e27,0xb29492c8c0030e68,0x60e5a593e284501b,0x280527aca09db272,0x8ac880034327c508,0xa023e481529b2005],
[0x85827e1389e84027,0x60fe2d9ea8a67762,0x69cc28ac88003486,0x9cd58a10396d48d8,0x5000395c29c52ae8,0x358c7cd5b6813e90,0xd57953562552dc96,0x6b66555bea0c6ee7,0xd8382ca4f802a400,0x798f418d3dac94f2,0xb213bac74eab1939,0xac5756c2851b0735,0xecf9d830d564cffc,0x3b014fec10003436,0x92c3cbcb69006285,0x1b0a55cf2b8528a3],
[0x98aa3663c0021262,0xc598931e00adb40,0x317511c5cc3f9770,0xee5c43996f0e5235,0x1248542f2050617b,0x606001c0b8962adf,0x4bc0716d8d9ca083,0x327e0ca23325072d,0xa8a1b4e6ae355a90,0xcc69e321a48ba688,0x2b01eaed9869765f,0x2559769465aa4596,0x8f5df313776c45d,0xb310760c35d6b0b0,0x8f920242488c3c,0xd6b4314adac02941],
[0x93b5bf144ed1435d,0x3134e7a3f6e05159,0x1000012d25a69400,0x7adc4e7c4c07e0f1,0xa813a00a50d58941,0x55a4fd5513d55051,0x591753640001a4a3,0xf6e0d909faac282a,0xbea58fb286d39213,0x6b07abb7a9b20000,0xc3cd6b4314a8f920,0x2446de0108680f21,0x60388480d20e0300,0x10e826db8042111,0xda83c73a0b1c4834,0x7252734d47ccd519],
[0xa4756a9155a75364,0x11f03c286dd4b,0x437e41f6ed235862,0x6f2d85f34a3a20e0,0x8373949f17bc4e,0x8f13420ab267eec,0xd8703b643d4d9000,0x2f05bc369ad13ed,0x241e13f6e80041b9,0xdb0727062984c890,0xd81db21000d3da2,0x3c276dcc0106b43,0x1b4fc8713eb21c4,0x247c0c91ec2e06f6,0x4001c1b766f05bd,0xb900527e1289e840],
[0xb4f2f0d85a237800,0xcda80536d4d19,0x543066a84d4190f5,0x401d40b2d0b7c7d,0x4994200a4fc2513d,0x80025b893b5bf19,0x4f7c513b5134e783,0xc6ec8fdb81456440,0xbc16f0da6b44fb,0x4969ad3db0b44280,0xddda627c5ed14424,0xc4a0784f0029436e,0xa4fdba13b6e68fdb,0x8753640515910002,0xf05bc369ad13ed25,0xa7b442800f1bb326],
[0x906414c99bd37868,0xa2b5b00dc69c31da,0x60c26902e658a3a9,0x989925d24e97092a,0x5a24213c00c52b46,0x1428f1d6b0b790c5,0xddb310768c3dd830,0xd146c1c001782de1,0xb6dcdb535ade4beb,0x8e45972d2f59629b,0x3186bb5a3d80e000,0x8373940f4e1a7c5f,0x31782d44d0851241,0xc9406efd4d9003b6,0x42f0d8a2b267e000,0xb786d35a27da4b4d],
[0xcb84952d12143066,0xa84d4190f50401d4,0xf1f532eb585bc86,0x2eef989bbc624ed1,0x87bb061a000d5db5,0x13edf40210d03242,0xc0c00021c4188441,0x96f8021078ef4223,0xa6941aba4067d06a,0xa184a0920e81c426,0xa0c0071e632c8404,0x5414425bdaa121,0x110600821a0a88,0x58294223d1078f38,0x566c6979b2426a0c,0x87a82001c7804005],
[0xb0275ac2c001ab8f,0xb1f83609e6f2dfcb,0x2315170ab973cb54,0x8a2900189f6fa285,0x1e5b42b76e0b3b78,0x3f2df1043b061a28,0xd83bad616ac99f80,0x3571f64086d6fc0,0x1086aa6216a8d063,0x47a386560cb7c212,0xded058e220e0428c,0x98a82a6240200001,0x26e001b5f6222ad9,0x60da64434d900cf6,0x303058a0b79628ea,0x6626498496a60256],
[0x80314ae02da95a6f,0x2dfe478918fe1ae3,0xe0648f617209b6e4,0x26a0c87a8200ea07,0x8fa9977cc4d5933f,0x76cc4037b02776c4,0x5d9b0e75ec31d6b0,0xb756c2bddb05146c,0x1c001ab2de1b04f3,0x812b0ab973b106bc,0xd590e4256d052,0xb802b8c48585b72b,0xcab973cb2482decf,0xf0a40061a8010a14,0x781c4fedb42b6ac9,0x9fbaf61828d8386f],
[0x86f604ac99fbbc62,0x4ed9883b461eec18,0x68003565e0b7b825,0x428300410800883c,0x7890b04f4a8d7426,0x35ac8869a111d682,0xc7510d04241c0fcc,0x24b9488d141e3437,0x1cbcb1a18ce2d12c,0xba4a00080006a005,0x6fcb80056da1c4fa,0xb836e4024c431f19,0x6c5c5eb13162c445,0x5b772acc3db44bf4,0xa72dd23cb347f2c5,0x1ddb346eabd690a0],
[0xab006e7281e9c348,0x6abd20aae89a10a2,0x483947edc124b230,0x76c87a9b20000d25,0xa231368c505c2008,0x41e3c5088eba546c,0x2911a484e09a0f81,0xf20cdf20c195a3ad,0x1c0010e424c558db,0x2300a8288420c706,0x835a180e2db1c4,0x1767045c1c016c6f,0x85998a0b7b8895ed,0xf24fb7892edc2439,0x689084f3810dadfa,0x438849001ca3e064],
[0xa724e85dd3eb4f69,0xb1f5c380106e7541,0xc9c78a21262503c2,0x780149f841898e14,0xa1b75276dcd1fb70,0x76c84a2b22000d2,0x5a7b4d622d11a314,0x78e1804a452129,0x1c8055039d534e12,0x4355890555838002,0x4f8028373944f420,0x1436ea8fdb824964,0x7d4d9003b6425159,0x1000692c45a21400,0x784ea2638520b53c,0xe42460120e000a45],
[0xa1350643d41000e3,0xcc558cb1b642c8c0,0x4005620e200293f0,0x9450c2213d0804ed,0x6fc513b5134e783c,0x70c505c234725d60,0xcffb7b2bf6dd1f47,0xe0e12c858b1231f4,0x687220c706425bdb,0x4524ec403420b657,0x604fc21350643d41,0x71f5328fdb814564,0x4ac99fbaf618001a,0x49ab2dc27d8ab196,0x36c8591b780e0020,0x286bb0a5c8ba170],
[0xc8040a5ed818002f,0x5b9beb812ec1adc,0x600948e415229094,0x86422a79c6aa072c,0x1b00107271d1fb70,0x492c8c1db21000d2,0x58983c896901a338,0xb70a4ec1f800692c,0x45a2140079131c50,0x527e0e0a184427a,0x102241c3276b7e26,0x9cf47edc0a2b2200,0xd258ab442800f5c,0x480421aa9885aa34,0x18e0c84b7b416388,0x83810a3262a0a989],
[0xb8e27e1062638a28,0x6dd41eb89282e11a,0xb14b68e4b9a29274,0xf80293c930b2489e,0xc220a4eeaee47892,0x9021d13a9284f649,0x53992447edc01db2,0x128ac893fb04f0ec,0x40034962adf5c58,0x70622c4c36d80b04,0x5cdc7b8b482aa625,0x3cea6c800034962,0x6d181e13d71cd848,0x6aa5216a880071e0,0x1082dc68062e21f8,0xba8752e61d242211],
[0xbb061a001a49ab2f,0x27dc8b8607ae24a,0xb8468e4b9a29276,0x9c4fda613b4f802a,0xc521bb108553cabf,0x4eeafa4388590a20,0xba0062e6e3d3a92,0x82e21b13d9254e64,0x92c1a018fe802c09,0xfa0d800835b8c4fe,0xc13c3b012f6c0c37,0xb02000d24bc16e62,0xadf5c0b83716de03,0x8311626de8bb3900,0x20dcf483938316c,0x2b44806c4e80293d],
[0xb7b416e358838800,0x8000049b8006d7c3,0x8b6c6f256d960da7,0x145e5910d37105d9,0x900cf7045c18d0c6,0x7005b18c0c16f859,0x98a0b7b6adf66626,0x4b8c96e6125ab889,0x5e60256b7c93e5d2,0x4eb7892e5c24ab70,0x90e5a2422dee0a18,0x335426a0c87a8200,0xea078fa990dec093,0xfb04f0ec055933f7,0x5ec31e431777cc4d,0xde31276cc41da30f],
[0xb1a7069f4bbb9400,0x20dcea83938f1442,0x4c4a0780ed908006,0x8cd341e13d726004,0x1c9d106e72a27047,0x89a1041db21000d2,0x5a503c27ee49c3b4,0xc276d389fd884256,0x290c86a0056109a1,0x710fc1b5bf1750ea,0x5cc3a27c0151f034,0xc841049ed624800e,0xe9e561a775849d56,0xa735805d9c837b2,0xbf6dd1f4b2162c48,0xc7d1a1c8831c1909],
[0x89e62b2d450b7662,0xdf80400365ae05c,0x49760e2e54008393,0xbe0dce54560a3134,0x2114000a4f5c993f,0x7244edb99436ea0f,0x5a5b4c276d389fb5,0x3280d2c9bb43246d,0x1c9758842b6290dd,0x8f44161d07d7f3e7,0x60d00b456a21b001,0x713ea1ad0c47b0c,0x121440c8710c8fdb,0x803b6425159106f6,0x4001a4b0e6ecde1,0xbd37e63ce198c381],
[0xb0f776c45d9b0e75,0xec31d6b0b756c2bd,0xdb05146c1dd830d0,0xd24d597862ae60,0x31751125cc3d171,0xd922d0fc8341d1f,0xd0006c0041adcb07,0x172a5ed8186f6040,0x38f1782dc2798ac,0xb5142dd98837a6fc,0xe180400365ae05c4,0x97672e018b988d2e,0xa200b887e9188864,0x22112f6c0c001782,0xdce05c49760d6e59,0xb1b7d6d80038f178],
[0x90d03242c0c51c32,0x7060c932c36a0080,0x20b71a015b68093,0x10e1cba31f196dfc,0xb431717adecafb13,0x162de4adb11156dd,0xcab30f6d170d2a4b,0xf4a76ed244b748f6,0xdd204b347f6d51e4,0xb14776cd1baaf5a4,0x280018a548b2d05c,0x9f7225bdc153465,0x504db743066a84d4,0x190f50401d40f1f5,0x33e1d80a7f608ac9,0x9fbb6620ef1893b4],
[0x9ab00d0c6090a573,0x6025229034864092,0x4b230008f920246a,0x9ee680420f5e2845,0x7924720953880a13,0x5060038f31241483,0x83942276905ccac,0x44f4028389f54fae,0x523d8604f2b0d3ba,0xc24eab0539ac02ec,0xe5dc1170b7c9425d,0x8c67105d98d9a1b8,0x8961c016c83e07e6,0x8cfb789308337c6,0x426aa5c8c1212a86,0x948ee632d8106347],
[0x89e007c7996b0e01,0x285bb37a6fc1c5c,0xf39c6fa830bbae20,0xe0b293e00a9001e5,0x3dac94f2b213bac7,0x4eab1939ac5f0ec0,0x53fb04001c784f0a,0x1010dd98837e006c,0xb5a497973a912dc9,0x6696ad8d5933f760,0xc3400008142279be,0x71e006df9bb32d62,0x5d838b9c000014d,0xb00330acb46db0e1,0x48025764cd4cf2b9,0x1cbc862eead85000],
[0xac94f2b213bac74e,0xab1939ac54fec13c,0x3b010001c0bcb9f7,0x3491c7ed4e393528,0xde44b07b11c1913e,0x6ca50dbaa4120e8f,0xc8355139ad25ce94,0x16ccc44558380026,0xa98f8376c46b453b,0x4a0fad1838b420c4,0xf57597800c5dc30,0x1750be5cc2f1710b,0xa5bc2e4824211f90,0x1c7a3eb2c51dcaf4,0x6c0ed909af67c5ed,0x81bab614eb585800],
[0x9c18b615a2403607,0x6c84003446ae0f09,0xdba36e6d386383d5,0xbf2e92813a00b6fc,0xb81435f85057c93f,0x5ee4f57b3836e4ed,0x988145644ac99ff5,0x364000050b766f06,0xb5a217847c9f0b7b,0xa26bec6060b1416e,0xc886980000684a61,0xcb59726add08062d,0xead8bbac02eaaf0b,0x9ab92e2adcbcb9f2,0xf6c0fc3b010001c1,0x39ba00149f56527b],
[0x83927e0e09e83789,0x70c52aed756c285,0x1b070006b41eb447,0x4c000019b500a6da,0x9a32a860cd509a83,0x21ea099685be3ea0,0xa100500e6589dad,0xf8ca7bc04b7162ae,0x251fb706c0371a60,0xc26902e666264970,0x92a5a24228ac89e4,0x317768c3dd830d00,0x6b41eb442784f8a,0x9f74a6f81e3928,0x8e0c800342694d24,0x9fba40020dcf4839],
[0x9ef8b27a2289da89,0xa73db00dc6a8341a,0x60c26902e6662649,0x8095a5c24a968908,0x4f0031428ec9d836,0x9602b6249c4688e9,0x852aed75ac2c51b0,0x7760c35da30f778c,0x49e431728ac88001,0xad07ae9d96a0d1bf,0x458c300400000cc2,0xc136dc82dc6a1350,0x643d41007502c381,0xa0095d3c7d499426,0xcf118df34314f2bd,0x1b0a000627dd2941],
[0xb481733012b4b448,0x4278018a54732bc5,0x33436515748c5512,0x1152c7da42012905,0x54c590a60f5d383b,0x642ef1893b061a28,0xd83bab61492591f5,0x3640000d6a3e48c9,0x105013d752c9923a,0xb548aad11fab1ea6,0xc800003c286ea000,0x336a014db53465,0x50c19aa1350643d4,0x1007502cb42df1f5,0x26025b894200a504,0x2a93f0944f420465],
[0x8762ecb713dbac00,0xab8a12466fae55a,0x2b786f5c798a32c6,0x266a8383ad0041b5,0x86b4636089659d,0x2a41bd8100072ade,0x9963130e09edd600,0xa4f6b113cac34eeb,0x93aac14e6e813fb,0x4f0ec04000704f8,0x5ddd580841abbd05,0xb8d00800107af142,0x2bc883353426a0c0,0x3a810005092313b4,0x8200b8f008754004,0x1c9e706e72daa0d0],
[0x86e2e61b4b786b14,0x6c1de431775ec30b,0xdb030005d8d6db68,0xff261d78062f21e4,0xb786b2ea19cb9866,0x2e2194bbb5290283,0x23f2038f87f0383a,0xd3562958919065a6,0xe18a99861c620043,0xaa83005a0b812a68,0xcaa09b6e860cd483,0x353426a0c87a8200,0xea04bdb03000ab8a,0x1246276d25beb956,0x8ade120cae6f400b,0x8f3ae40a1a9a8c81],
[0xdb346f1ec2e8a000,0x65c0030a54825e43,0x8cb3164d1dd809f4,0xcb744c1b95469261,0xd79750dc5cc3696f,0xd71f901db72bcac,0x99fbab61428d8397,0xb606ebd863c862e0,0xbb1ad0e2de9d88,0x314aba050a3f562,0x576590b3146c1dd7,0xb0c0006b6db09e68,0xeec00189f4c82957,0x40a147f3346e2b12,0xbb2c859b6113ed18,0x3897800c5c44e175],
[0x97557a5cd5d27401,0x49e4952772529ec9,0xa7d24f6090157f3,0xe7604fd06c0049cd,0xd00717665dda786b,0x3fc5c43617b607e1,0xd80a7f6081bd8100,0x35a0e51f240488c,0x3c4fb81712d5dc5b,0x762f0dec9db456f0,0x5ba3f3b400c5d447,0x1730ff2351248542,0xe5ed81800702e24b,0xc16e2e05d838bb36,0xce5041993f064000,0xa1447764559bb1f5],
[0xa150d80093aab891,0xa2324287e0d6e313,0x9ba02e0018bb86f0,0xe2810ba86e2e61b6,0x3f3b42dedc9bc95b,0xb6a8ea580ad688dc,0xc9d0056264149eb9,0x3a9e721a38b39668,0xfadb15f286ea01eb,0xa74fec1037b02f0e,0xc04bdb03564cfdd6,0xb0b28ac89d7b0c00,0x6b4a013e0728f92,0x24448ec3c4fb7d6,0x9ae05a7b83712d5d,0xc5b762f0dedda806],
[0xb04f0ec04bdb0300,0xd0d87b7d702dd8b,0xc37a0e05d8b73b92,0x609e0055844149dd,0x5dc810e89cdd027f,0x609e1d808006fa1c,0x36a744f89e8b9bb,0x87625dda900035a0,0x1a18d3572ade838b,0xb72475fcf8a7c757,0x1e8309767181a801,0x6f604001a1b0f6f,0xae05bb1782dc1b03,0x83b60149ec90a7d2,0x4e9dca12792715fc,0xf9d813f564111d88],
[0xd4a3780e0008a146,0xc0dcdccae14e0f5d,0x3ab267eead853c86,0x2eef989bbc624ed9,0x883b461eec1868a3,0x60e9259183b64200,0xd6c462804f9a1bb,0xb6f21b0015b42b61,0xad0c3786e521c420,0x6f604ac99f80035b,0x6e5c1b762f01c0b7,0xbba0149e55fa7757,0xc5d0031737709ec9,0xa7d2469d4941710,0xd95fcf9d834031fd,0x6c76c9cdd027f],
[0x800e3d0498780877,0x81863d9f22ecee43,0x63b62deee838bb76,0xf6ed4bcb696ee559,0xca1837145e5ab0d4,0x7105d9c117069c31,0xdc016c698309be16,0x66902e6d9a35ba09,0x96e325b98496ae22,0x57b7c93e5d24eb78,0x92e5c24ab7090e5a,0x24213c00e9a32a86,0xcd452b6f426a0c8,0x7a8200ea05870fde,0x3ea512300948a3f1,0x218fb4823e91f8f9],
[0xf1f52a50dd403d74,0xeac99fbb66205159,0x13af618eb5858a36,0xef218b86f604000,0xd694027c29038177,0x863049bb30f77e5b,0x1c0a12b78932c493,0xb9723095933f768c,0x3c001ad4fa1ac50b,0x4c77c7b81b001ad2,0x4801c9c148cd4e24,0x36286ea01db2100,0xf38f32c688d848,0x313b77acb5068dfa,0x2c61905b8d008000,0x1985426a0c03a81],
[0xb10768c3dd830d14,0x6c1c001ad1485dd3,0xe8082761ade09707,0x6866df250b164fe,0x5d8c769edcda28ad,0x9628ec1eba7564cf,0xddb31075ac2c001a,0xd4fa4ec358a17805,0xc1c1a19b7c942c59,0x3f97631da7b73274,0x149eb93698ef9a3,0x8b368a2b659a3f96,0x28ec5000313e996e,0x898372a8c24c89d6,0x5a6e0043bc0d4008,0x369f28f41853e3ab],
[0xb100006b43817727,0x61a84fbc20d31f4f,0xc310710de4ad8040,0x16d51d0036bec88,0x49b2011ec6843580,0x24f2c056b18102c5,0x3b48e44b23110c8,0x6430d11b9c844232,0x102b8a2f2e20bb3,0x822e0d3863b802d8,0xdf0b35c64b77112b,0xdbe49f2e9275bc49,0x76e12189e006285e,0x21350601d40f1f5,0x2a0f5d3ab267eeb5,0x85bbe626ef1893b6],
[0x9f96aee8da7b7370,0xe5d1bf9686f657db,0xc95b68a2b6e1a54b,0x76922dba40b6a8f2,0x58a3b14000c4fbc2,0xd800835bc1416e3,0x509a8321ea0803a8,0x14f8eaf8fa9507ae,0x9d5933f77cc4ddb3,0x10776c45d9b0e75e,0xc31d6b0b146c1c37,0xb020006b4520702e,0xe0209dbc32b76d51,0xd3786a32c056b446,0xe6d3863cba49c0f5,0xd3ab267eeb585bb6],
[0xb120dec09da30f07,0x6c85ddb11766c39d,0x7b0c75ac2dd5b0a0,0x5de18c1235a4f4,0x52070142f1150a0c,0x104200220f1e242,0xc13a111d64341090,0x703f4a8d742635b4,0x88d141e342c8849b,0x1a10d23913c86436,0x80038a2f2e08b8,0x56db7192e5be4a,0xc7c45b170f8c4c3,0x83110d364ca5cc31,0xa962c9fcbb18f22d,0xfc8341d1fd0047d],
[0xb1f116c5c3e3130e,0xc4434d9128d3046,0x848442b22d0fc834,0x1d1fd0047d3f2e00,0xb63553c61b0015bc,0x49882dc68360021a,0xddf5892772e46100,0x93100e4e3b4d726c,0x3ddfb872e8dfcb43,0x7b2bed1c59b792b6,0xddcab5c34a96ed24,0x5b74812cd1fdb547,0x96cd1ba7c7565041,0xf13f07b16429c4a0,0x780f5d3a1350601d,0x40f1f52aac99fbbc],
[0x9660dad32e8265b8,0xc96ee2257b7c93ed,0xe24b97092adc2431,0x3c00c50bc44f8eae,0x288498940f01eba7,0x826dba18335426a0,0xc87a8200ea078fa9,0x5564cfdd7b0c0dec,0x9e431777cc4dde3,0x1276cc41da30f760,0xc3451b070005dcd6,0x93d1481c1e28ef41,0xc022941aa4223a50,0x68e864023e9019d9,0x1888c010007105d8,0x2b6db889618c081],
[0x93f07b1281e00750,0x3c7d4aab267eead8,0x50a360ef218b8002,0xef0c60953535b118,0x9ebc61c946cc7a0c,0x706c4c381096f71f,0xcffa0b71a0100037,0xb2be024dc0036bf6,0xdd1f32c13ac8849b,0x2011ec6843318103,0x608974b2166c503b,0x49846123912c8c44,0x32190c484422d19c,0x9c8040a1a8013943,0x6e28bcb882ece08,0xb83802d8d306137c],
[0xa82001c780410621,0x8835e486061eef23,0xd1f5012bab8fa950,0x5de093760e2f20,0x8396d40dcdcb57,0x1aad3c64349174d0,0x8534c34bb2ed28cb,0x548b2b91cc477645,0xdd403d74e0ed90b,0xbe626ed9883b061a,0xead8500035a295e3,0x956b668ddbb1f514,0xe3d86013e9958,0x7bbcba260c04aea7,0x2ad48383c514a8e6,0x578a6686eeca083e],
[0xa111d64341090703,0xf488d141e3420080,0x56dac684331f1,0x16c5c3e3130e0c44,0x34c86436df1a0c8b,0x43f20d0747f4011f,0x4fc86c0041ad0cb8,0x22e16f92858b27f2,0xec63c7b0c082dc6a,0x7c756295e3aad5a6,0x84d4190f50401d40,0xf1f52a1bd812b267,0xeed9887bb60a000b,0xb9ad142de1bd37e7,0xc1c00430e69cf28,0x210954242d5190f],
[0xb2028ac880003c27,0x84e9a534f634501e,0x69666fa81adc244b,0xa4ce5a8b9692f2c,0x350020da8023f070,0x4f8ead5933f760c3,0x437b020005dcd694,0x2278285a134468cd,0xe9a5070274c4de60,0x5282e109fba428a,0xc8800142278d09a2,0x3466944e989b4979,0x62058c99c908d2a0,0xe81c690d20840049,0x21d885aa462a64d,0x7008a3ad1d06bc9],
[0xcb347f6d51e4b147,0x72bd1b0a000627d2,0x15852672d45c93b7,0x869f1d5c7b0c082d,0xc68a578e50dd403d,0x74e84d41807503c7,0xd4a83b6421bd812b,0x267eec186bbb622e,0xcd873af618eb585b,0xab61428d838002ee,0x6b49e00861c1c1a4,0x3ce01291c8b24522,0xb558ee0360020e4e,0x8a4355890555c4e0,0x8e4f802a3f6a050d,0xd42496460ed90f53],
[0x9d58ac1462884b28,0xf35a613b636686c,0x421583e07e428812,0xcf258cb6021a064,0x85818418d1e0c192,0xa3864c0100000adb,0x58f88b62e1f18886,0x991687e41a0e8fa7,0xe5c03496281d8360,0x2900d2035a0669c,0xf2989bcc6f8599c3,0x9746a6335bf96869,0x62f9bd95f68e2cdb,0xc95b68a2b5a18a7b,0x70912e1a5497e94e,0xdda4896e91edba40],
[0xa52b8c96ee225797,0x493a5c24a13c00c5,0xa5362842ac71409,0x7c336a81ce6a477c,0x1c00148c0241b9ca,0x48aac121aaf482ab,0xa2b0518a613e2884,0xb89a1091fb704f8e,0xac52bc707ae9d09a,0x8300ea078fa95564,0xcfdd6b0b0dec09dd,0xb1177cc4dde31276,0xcc41da30f146c1c1,0xdb21492c8fa9b200,0x5dcd68080e0d24,0xa0bcf0020e4ef837],
[0xa8300ea078fa9556,0x4cfdd6b0b0dec092,0x4b23786c51df3137,0x78c49db310768c3c,0x51b07766c381db21,0xea6c80a2b220005d,0xcd693c010c38383d,0x2b6de0fc5b54756,0x93cb015ad10e15,0x4c2011f034b10710,0x10000036bec8047,0xb2212723110c8e44,0xa1a80131a22cc608,0xa06d441558ef5543,0xb2e1cba38a2f2e20,0xbb34e18ed30615c3],
[0xc844232190c06a00,0x4c888e3202341b51,0x655e3d7570f3b142,0x14e3cbeb561a8d50,0x683822e0e00b6246,0x1372d2f4c24b530,0x12b5be49f6f125a4,0x5213658a6cc61ae2,0x7801d5039cd68f60,0xa148e0e000cb617c,0xdce5243558d29c9,0x2415571782cc5b0a,0xf1642a44d0824f80,0x294179e8fdb83487,0x9c4ede1a7c756295,0xe39437500f5d3a13],
[0x97735a4f18787093,0x27de99686fc83ed,0xda46b0c4de5b0be5,0x64cfdd9b0e0006b5,0x3e89f0dad2de9003,0x1428dc4fa65b6455,0xae89836ec7d5cab5,0x20e0f423d86061ee,0xf052bc700ea078fa,0x95146c1dd5b0a790,0xc5d5933f0005de18,0xc12a6a6b49e0087a,0x256dbc1f8b6a8eac,0x1279602b5a238a8,0xf81a588388008000,0x1b5f6302058d086],
[0x86f604eed88bb361,0xcebd863ad616ead8,0x50a360e000bbd353,0x5af50ddd4a1fc0e0,0xa460120dce5245,0x56090d57a4155d13,0x42114000a4fdc934,0xb7a4d0c53caf46b6,0xc8ab3763e44ede10,0x6c0041ad1823f6e0,0xe50c1b4817374132,0xcb44849f1d5c7a0c,0x250dd403d74e0ed9,0xa49647d4d901456,0x44ead852b267e1bd,0x813c862eec186800],
[0x87662a6620c01721,0x10868152160508,0x381282c64189bcc6,0x98ef89dbc00d4008,0x369f26a6335a58be,0x6f657da38b368a2b,0x5bb95668629e5fa5,0x396e91edba409668,0xfe58a3bb668de57a,0x3614000c4fbd34f8,0xeae4c89d8f418438,0xaea65a6e18718801,0xf4452bc727af1a2,0x3bb2286ea01eba78,0x26dba1833521ea0b,0x8fa95760c355933f],
[0x86b7aa82dc6a7c75,0x6ab568a13507c7d4,0xa83b642ac99fbb66,0x20ed18786f605eed,0x828002ee6ac380a1,0x61cde1bd37e70c02,0x183cb08f58b65b,0xc498e0508cb91832,0x1440b196c04340c9,0xb031060c951c326,0xc505bcb44896e4b3,0x37d40dc7d4aab267,0xeed187bb061a000b,0xb9ab14202001d840,0xd6f55225b92cd2d4,0x5cb7d40ad25a2c81],
[0x9773561c050b0e6f,0xc49bd37e70c0200,0x183c7ae0041c9df0,0x6e7562b0518a212c,0xa03cd276dcda713f,0x27ae4ec521b6984e,0xdc1170b10856df25,0x7005b2438869763,0x1ade24c6366865c8,0xc190a2060f81f632,0xd80833c921a06485,0x818418d1e0c192a3,0x864da99406964dda,0x392e6281dac7a20b,0xe83ec1a01900829,0xbe34168ad4436002],
[0x9ab0e0285bb31e70,0xc0f5a4bd85e0831c,0xc9066a64e80293d5,0x5290004a4521290c,0x84141085540e5c4c,0x3944fdc903668891,0xda1353280d2c9bb4,0x725d63d1058741f6,0xd00b456a21b0010,0x6b40adf0b35b8489,0x2d45bc810ecc55cc,0x23f6e0d2099d847a,0xc50dd420b71a9f1d,0x597973fc7d4a9456,0x45d4d902496461bd,0x812b267eec186800],
[0x8bd6f657d898b16f,0x256d888ab6ee5598,0x78a5b869525fa53b,0x769225ba47b6e902,0x59a3fb6a8f258a3b,0xb668de57a364f8ea,0xc37b02564cfdddb1,0x1766c39d7b0c75ac,0x2dd5b0a0005dc032,0x128246ac380a17b2,0xd2da994068648ec7,0xa20afe7cc360020d,0x6815be166b709125,0xa8b79021d98ab984,0xf8eacbcb9f0dec09,0x5933f760c3400177],
[0xdb56fb331324c24b,0x53012b4ba49d2e12,0x55b84872d12109e0,0x6285eca7c7565e5,0xcf8a573684d41807,0x503c7d4a86f604ac,0x99fbc862eef989bb,0xc624ed9883b461ee,0xc1868a360e000bbc,0x318246ac383da765,0x118df143074d0c91,0xc483875fcf9b456a,0x21b00106b7ab6149,0x9b497b00f1eb8020,0x15b6809310e1c,0xba31f196dfcb4317],
[0xb7d702e0dc4b8b6f,0xde9a40717b800c5,0xa3713e996d9156b,0xa260dbb3c872ad48,0x383da14ae6cd531f,0x35af529a32a826db,0xa18335426a0c87a8,0x200ea078fa95146c,0x1dd5b0a790c5d593,0x3f35ecf8001777b6,0x1a5883888fa7e402,0xd8008049b80d,0x681ac29336f256d9,0x60da006e85910d36,0x4033d8d0c6630305,0xbe1666282dda4b91],
[0xc7f4012010506c00,0x56149986b7189f16,0xe96f7045e5cf8717,0xb8ac4b2b7c2cc6a9,0x8f9777b65ed8186f,0x605d4d901af67cac,0x99f8003596e58ab8,0x1706e25c5b786f4d,0x21ee80527a0dca08,0x3e27e0f49d83b890,0x6fe251c506c0041c,0xb6a286ea1a307168,0x81a9ab89569e2201,0xeaeb8fc80e3e1fc9,0x1e8a643a1d2f0db0,0xa2b22076c8400315],
[0x809370de4adb2c1b,0x4e28bc803742c886,0x9b882ecc8067b822,0xe0c68633802d8c60,0x60b7c2ccc505bdb5,0x6fb331325c64b730,0x92d5c44af3012b5b,0xe49f2e9275bc4972,0xe1255b84872d1214,0x3066a84d4190f504,0x1d40f1f5326a98f,0xab267eebd863c862,0xeef989bbc624ed98,0x83b461eec1869af6,0x7c000d609f7bc018,0xb886c2ea1d4b9874],
[0xa0c68f4a0d551c32,0x6c8067b1416f3012,0xc4b4489714bb5b92,0xcce2510b7d40b234,0x46c810e8ef1893b0,0x61aac99f80035684,0x850a0a0061acb9be,0xc5d4449730f45,0xc43648b43f20d074,0x7f4005dded97b606,0x1bd37e70c5e0b7,0x6d7be832400790e,0xe7cbc391690f75b,0xd95fb6e8fa590b16,0x2463e8d0e4418e0c,0x84b7b00800105b8d],
[0xb2a826dba1833542,0x6a0c87a8200ea078,0xfa99354c7dda30f7,0x60c355933f2eef6c,0xbdb030dec09ddb11,0x766c39d7b0c75ac2,0xdd5b0a146c1fddb0,0x535ecf8001ac7c40,0x21078ef4223a5068,0xe8a506aa9019d640,0x33d8c0c19809625c,0x24cb8a5dade96c71,0x2885c0a1191a2324,0x287e778c49da30f5,0x64cfc001ab424285,0x50030d65c5f08ee],
[0xd2033b470c9b1818,0x2c505bcb84992d12,0x25bd2d96e4b33814,0x22df502c85101204,0x3a97400c5c5f0973,0x7c01a80106d7be5b,0xdc117973e1c5cf32,0xc36a008000056da8,0x2dc6b872e8c7c65b,0x7f2d0c5c5eb7b2be,0xc4c58b11156ddcab,0x931170d2a4bf4a,0x76ed244b748f6dd2,0x4b347f2c51ddb34,0x6ec3db40a000627d,0xef2af5a4295cdd34],
[0x9797d2eccbc8792d,0xe1ca40a0c7105d9c,0x16c6f8599a40b9b,0x8895ede24bb7090e,0x5a24213c00cb886c,0x1429023fa04b6c57,0xdbd3b12eef6d5933,0xf358f89de312768c,0x3dd830d146c1c52b,0xe575ec30000717d0,0xec8a1be600111df3,0xba807af90001437c,0xcf1cd63e2000295f,0x2ba7358f880003d7,0xc8b53ddb05358f88,0x2af7c63a106347],
[0x9db8a61309d00527,0xee49ad8d76962f98,0x912b98e97a5ba462,0x82bed3d00ab945f6,0xdd1684fa4b5c722b,0x6fc83ac12024eaae,0xa490969041ea3f86,0xd47edc124b23076c,0x841ebe4286f98a2b,0x22358f89e1b14766,0xc3ba9b202f2fa539,0xbea4fec115933ff0,0xec040009f692d3c3,0x6a764f0deda313c2,0xe6fadd00717d0001,0x39bea73e1c5f4000],
[0xbe4358f89e1b144e,0x6fa93fb04564cffc,0x3b012f2fa4bbbdb2,0xf6c0dd7b0c00027d,0xa4b4d69e5b8b806d,0x4ec9e1bdbee01291,0xc82a412029148f24,0x323b53ce45633da9,0x259180047cd1989b,0x5a072fb40293b098,0x504214523b7130e5,0x1437cc5159100069,0x2d3c9e13e06efb00,0x4a4720a90480a452,0x3c90c86d4f39158c,0xf6d533a40e000837],
[0xb21824d19f901020,0xcdea0a989416e340,0x71e64c021880057,0xe2018ba8972e6258,0xbcbe92eef6cbdb03,0x5b8b84927e010,0x49f3ec8987280034,0x969e4f01bbef0824,0xf9f644c3940d8008,0x397dad6c6bb12257,0x31d2f27a015728be,0xa7d25ae3915d8240,0x49d55ec9212f1fc3,0x717400c5cdf593d7,0x26d1c59cb347d6d8,0xafa3f6e00ed9083d],
[0xb4d27c0e6b155228,0x152b8f31262ac8e0,0x934748efcc7720c6,0x8f4a0d551c326008,0x57e2c4492d81,0x3f482dc6b792b602,0x4c45b5474c3c7f32,0x723f2c056a46012d,0x11b9a412024e802d,0x4f3904f5c9a13506,0x1d40f1f52c9148f,0x24323aac99fbad61,0x66b1f12496460f5f,0x21437cc515910001,0x3ed35a7a3e0da4f8,0x1cd622815293db15],
[0x9446284c58992ce3,0xea592291e4864744,0xf003286f98a2b223,0x58f8924b2314af94,0x51b07000281a6b4f,0x47c1b6c2d82b2364,0xc9f039ac5548a054,0xa4f6fd0042111e88,0x347220f1cf4bcd95,0x1b31f47ccd004000,0xdafb18229550ec,0xc510924f002a0b71,0xa4ec1d809311128e,0x4b0f1fcc5c883272,0x3f53c8221350601d,0x409437cc51591000],
[0xb446e64e80293d72,0x6d1c9727c7709edf,0xa54b376d0ddd9410,0xb554ce95633db17c,0xf627525027801ab2,0x67eeb5859ac7c40f,0x5f21437cc5159107,0x17d111df38a57ca2,0x8d83800140df5a6b,0x4f47c1b6c2d826b4,0x5cec8d936944f81c,0xbf575400cd680932,0x109c13417024419a,0x993a00a4f5d4a400,0x1291df9b467e504d,0xb710f504c88a4b20],
[0x800b721b4b7bf913,0x52591796e7185e5f,0x49777b6001beb817,0x261adfc00a4f2afd,0x3babe2e8018b9bb8,0x4ea4a0b886c2debd,0xac1a018fe8013eb4,0xc8a21262503c4e6f,0xa93fb04f0ec0438b,0xe82f2fa4bbbdb2f6,0xc0fa9b2007af90d6,0x3e200027dbe93d6f,0x49e836bf70924f1f,0x7c503aa001a4b4d6,0x9e0ddfb15b6f07ea,0xdaa3ab0049e580ad],
[0x90d03c4241210b04,0xe41c1341c339090d,0x4c2635a00190b192,0x1cc8c01bfc00a4fd,0x7c1415f49f49313b,0x6e6d1456cb147560,0xfddb42b650df314,0x5645d4d901797d20,0xf5f21ac7c4eb585a,0xb267e0004fb4f0db,0x1f0b893c6f2fec03,0x1750ce5cc331710c,0xa5e5f49777b65ed8,0x18002dd1f5fd15b6,0xf07e6dab798f8191,0x5933f358f88bcbe9],
[0x988644471878fe48,0xc0252191b48a4560,0x9b6eabc7aeab1de2,0x1ea0803a818b615a,0x2984ca966ed88925,0x6304e590144e3ea5,0x89d005686eed3d00,0xa27ebe0a0afa4ee5,0x93c9384eaae1e1b,0x14358f895933f492,0xc8ca1be628ac8a23,0xbe74e6fa93fb04ea,0x6c80bcbe90e2fa3c,0x3b0100027da7b574,0x7c0e436971b13644,0x9e240b009f1fe804],
[0xb523bf1582894000,0xa4edb993f724d149,0x3b4b7a49f1fed813,0xf4de5fda4120353c,0xe413d726d1c59cb3,0x47d6d8afd9044762,0x10ab7a4012344648,0x50fd1f83623f6e0a,0xc99fbbb6226b1f11,0x437cc5159103d7c8,0xebd8600013ed25a6,0xb8169ee25ab8390d,0xb1f0b8bfe4bd3186,0xbdca2fad68f6b8e4,0x595888fd96298c99,0xf880400000dfe009],
[0x9684824313d00ab7,0x691aa91d34faf4a5,0xb0be492c8d5933f4,0xe6fa93fb04766c38,0xd63e200027d1f039,0xda9092244e4e89d,0x93c34b8002fa5ba4,0x6694fd6dd168b248,0x9dbf20eb0882a478,0x929041ea4087413c,0xcd63e2766c3959,0x33f14af9451b0700,0x281beb4d69ee2d1,0xf0390dad689f591b,0x45cdff97470c882,0xe1a52b1c5025f0cd],
[0x808804c8ca510f50,0x4c5c9b5937e8c4c9,0x6314262c609cb202,0x89c7d4b000140d35,0xa7a3e0721b6b113e,0x28152ac8d89b0561,0x6a95864f700c0421,0x11e483c73a0d1c94,0xacd7d1f33546cc78,0x400000e00a0b71a,0x84d418075020038f,0x32162ac498b32201,0x10087720c68f4a0d,0x551c32600190b154,0x2482801c0126cc58,0x87d8741e91804b7f],
[0x9ac7c4925919797d,0x25dded97b606295f,0x28a360e000503496,0xfad35a7b8b0721b4,0xb71706b44f8a054a,0xb236260295b6f07e,0xadaa3ab0049e580a,0xd688dcc9d0054f80,0x289ebf7564cfdd6b,0xb358f881ebe4286,0xf98a2b224e6fa93f,0xb0400027dbeb4f0d,0xa4f8a02744ec9e1b,0xd27a808010868252,0x160748481720e05a,0x129ac83a6820c998],
[0x9777b65ed818a57c,0xa28d83800140d25b,0xeb4d702d3dc58390,0xda5b8b835a27c502,0xa559180cea801999,0x126420d81a82e04,0x8833532740149eba,0x94800252391062c4,0xd6c34036264b38fa,0x964f5012a99d2697,0x2c220a9021d4ba,0x62e6ffec1a016f,0x6fb93c9384ee5093,0xa94189eca52291e4,0x86476b19ed47edc0,0x4f003286f98a2b22],
[0x9ac7c40f5f200013,0xed25beb4f6aee541,0xc86dac52baa527b6,0xf4c6d8cb158244ee,0x4800006d7c02bf1,0x6444719391f48cd4,0xc83c07426a0c03a8,0x1286f9800562637c,0x798cb1527757d880,0x8810000019a100a,0x6260f81f82804000,0x31b00cc400410780,0xefb9bd2014f24aac,0x13ff2e4018ba8809,0x8856c4c054ee509,0x1fb7013c00cbcbe9],
[0xb224e6fa93fb04f0,0xec04bcbe92eef6cb,0xdb0388ef9de1b145,0x64cfc37b020e2fa0,0x1db2107af91e4317,0x78cc59df313778c4,0x9db310768c3dd830,0xd146c1c52be50002,0x8205009482eb9238,0xfe00661587188011,0x2188925b027e9bc,0x95bb6a8ea580adab,0xc7ada23738b615b8,0xfa9648a4792191d4,0x7edc124b23286f99,0x57be3564cfdd6b0b],
[0xb437769148f1410b,0x44fc2cd633db17cf,0x635b1af31d2f5ca2,0xfae3915c927e05c5,0xff47d7f45bdfc86c,0x41adfc0380020d,0xdfb23f6e0e50c1b9,0x2300e28bcb561a8e,0x20bb3541a0e08b83,0x4e18ee00b634c184,0xdf0b334817374132,0xdce4c77192dcc24b,0x57112bcc04ad6f92,0x7cba49d6f125cb84,0x956e121cb4484278,0x19ac7c450df3145],
[0xa3c75ac2c5040a00,0x16d60723b75ac2c5,0x40a0012c606a377,0x56c285040a0016ce,0x6236756c285040a,0x12be0591aab879,0xd233a98b214c9e00,0x527702609b6e21ea,0x98a1316304e5909,0x45e3ea598d13e6f6,0xfb93d00ab1486ec4,0x215b088293babe4e,0xaaf64388590a2024,0x8752e8018b988d9,0x1888d3e9474f250e,0xc8c06a966ee578a6],
[0xdb581c001bcc1a15,0xa6b1f14b181a001a,0x2c192acac99fdb38,0x18001bbc1814e6b1,0xf14af816001a1c17,0x4c0f0d8a0a081400,0x2e5c164bef0d8a0a,0x81400263c154a8e,0xed888a0814002e1c,0x144a6eed888a0814,0x25fc13490ecd87,0xa0814002ddc1248,0xeecd870a08140025,0xbc11480ebd860a08,0x14002dbc1047eebd,0x860a081400259c0f],
[0x9437cc000a013e27,0x84ea128020e2fa03,0x7b020001a8364240,0x20f5f203b642000,0x1b0388465f55933f,0xb970580038f84435,0xcd63e298f0540035,0xb8425d15933fb870,0x5000387840334d63,0xe297f04c0035383e,0x5a15933fb7704800,0x37f83c2f8d63e296,0xf0440034b83a57d5,0x933fb6f0400037b8,0x382ccd63e296703c,0x34783656d5933f],
[0xab267e002dcb7c86,0x489a1c170009f6b,0xfc2f1b86b1f10009,0x9ad82170d4358f88,0x4c36ad0b4681ac,0x7c400260b5485831,0xcd63e20012eda742,0xb1846b1f1000972d,0x32150b9358f88004,0xb56910a40527f608,0x9cdf50004f89d93c,0x2744f50a004a4964,0x60012223e4849012,0x342700c5ed819777,0xb65e5f48002dc5c0,0xba17284c014a2b22],
[0xb7b83800035d838f,0xf0f4fcb798340003,0x6c7d8787cdbbc180,0x1b6bfc3b3d8d6e,0x1080007317e1d1df,0x6a707c000398af0e,0x4e3b478360001cc4,0xb870705a2c190000,0xe624c37380d160c8,0x8920dea6c36306,0xac99f800ba2e521a,0x979564cfc005c771,0x50d0bb2b267e002e,0x2b888665c15933f0,0x16fdc14322d8ac9,0x9f800b7ae0218966],
[0x90741a4ed2344857,0x1c5f47876020013,0xa97188eabba9b200,0x904a0c465520f5,0xf27536400009ea41,0x88a9985040a790c5,0xc005d09991112e0a,0x814ef9898009857,0x1a21a58141029de3,0x12001302e24424a0,0x282053b6620002df,0x4ba8829305040a76,0x8c3c005bc9711012,0x20a0814ec1868009,0x696e21fa2a71f088,0x6b92765e1f1ff],
[0x9ac7c40011f34962,0x89022834407af91a,0x2c19697075a9c1f6,0x8f06c00036692c52,0x27b4207af91a2c19,0x68f06c0034948ec5,0x2272fb2f2fa7a9b2,0x5cd3e14189ab,0xe8bcbe9ea6c80001,0x714f8506262f92f2,0xfa7a9b200005bd3e,0x141896be0bcbe9ea,0x6c80001714f84fe2,0x52f62f2fa7a9b200,0x5bc9ea7c892bc0,0xa1be60009078f037],
[0xb458325e5f480047,0xc9f0b7c5973250df,0x3000e3c829891072,0x7690506458726d1e,0xd83d7c8001a693d,0x8aee49a5c1d07af9,0x34927f159c734,0x78360f5f2000692c,0x4c9ec557185dded9,0x797d2001beb812dc,0x1ae2a37307af91a2,0xc19000d3c9dc536a,0x650df3000e3c4ed2,0x31068a4d401ebe40,0x5009e23f8a2d34,0x5040a6a707c1ebe4],
[0xc2b0510600b41702,0x40013d8094f81ac8,0x3c607bedee0e3878,0x40dfe0f1797d2000,0x3696e8bef2ca1be6,0x68b065a1c1769707,0x5a3c1b000d249e13,0xa627179e01ac7c42,0x82050000d69f49dc,0x5d77c6b1f10a0814,0x35a7d699171de,0x83d7c8d160c800e3,0xccb1b093b20d16dd,0x1b458320f5f20006,0xae4ee2d3a2141029,0xbbc186f3068d63e2],
[0xa960009ec04c658a,0x25062593d8928fa2,0xc8004f85be324552,0x7917800313274d26,0x3180421a05485814,0x4388310882f18,0xa1293d88a5062324,0x8a04fe2b23f6e0d,0x2214cb487f6e6183,0x7d40cc54990004f6,0x1ac9d5848c2dc1a4,0x42947d1665a43f2d,0xcfc2dcc302e21b24,0x9c3e6fa81a3fc3db,0x2c532c2931b044b1,0x931b362a66189190],
[0xa05903198b886c8f,0xf0f6c112c0009ecb,0x706b62719e131750,0xea5cc3a0002dc5c2,0x40c668c85ba13175,0xea5cc3a48040adf,0x2185b887f2d614b4,0x98c65c43647f87b6,0x89631232105e311,0x902f064cc314263,0x6123093b8b641e30,0x36085d332225d186,0xae551886a8489f61,0x786d877674a957e2,0x42cb4dc30e31104d,0xb743066a43d4171f],
[0xc32b7b0c5c1a1870,0x28464388590a2009,0xfc560001ada49758,0xd308c1b9e30730e2,0x2c8538940f09e425,0x277169ab42d6a90b,0x26144398110ae3c3,0x4b8b0cdc5a257128,0x84a0c4d91e24a468,0x8d0009f03593e2e7,0x1a2131731245d442,0xc8e44b2190c38a86,0x8e0a195c68876fa2,0xcc385b2ee15b578,0xb4d3e2993a8c6d22,0x14cb487f6e61837d],
[0xa066f91a8354240d,0xb17cb7c64416e340,0x4c6521ea0803a81e,0x3ea580027b4f91ae,0x2420c8b041a29240,0x8a091e2703689e4e,0xa30b1526561503c8,0xe65c2131758d25,0xce3413f8ac8fdb83,0x488532d21fdb9860,0xc4e3396f8c9c7d4b,0x4f68293e06b6f,0x91aa1d45e0b40e21,0x194084a0ddfb13b8,0xa64f62bb4e856d32,0x154ba8832e2205bf],
[0x8000db1b00000571,0xdfe311200c808,0xd318228c88a4b1a2,0x7c91a13d9244d629,0xca4323091489a41,0x224e2a1a38286553,0x61b55c3c9550eb5c,0x68876fa208368473,0xe16cbb8560e61bb,0x578b4d3e29c4806c,0xd521613a84a8fe28,0xcc08844f62bdc586,0x6d32153894432e22,0x13f8945062648d1,0x196f6189708ccc50,0x98b818a920102d84],
[0x96f8c89f63786a8d,0xa0009d4718552e22,0x34d8af6f61893c8,0x4ae0508941899214,0x3f17084c5ce34175,0x8d24fe2b16f8c89f,0x63786a8da0009d34,0x98e108c1cc3906e7,0x2a2b05189a108a04,0x2527f159a446e27b,0x15da645c0d51b400,0x13a4fb1be1837d40,0xd6e21fd852672d61,0x486a8da0013eb488,0xdd09036c6c0001aa,0x368642dd17e3ec3c],
[0xc770016fa3e4684f,0xb1d43546d27f1d80,0x1738f71ad3ec750,0x9ee3d4644fb1d4,0x16f8f30b5abc74,0x130e3c42b69f1c,0xc004bb8ee0e22447,0x20004fe3b45d0d51,0xb49d4710009f63ac,0x5a2751c4003578e9,0x14c9d471000d3e39,0x8362751c4004488e,0x511d3a4282e11993,0xc9304ee4be40205b,0x8819be430b710fe,0x5ac296931c13dc6b],
[0x311d3a4862e,0x121c0048884c5be3,0xc9738f65d6420002,0xe121e1427d8ea9de,0x42a7b8f49e641800,0x4e9218a459290400,0x13bc8510b21a4080,0x2eb2109ed8a9000,0x13cc8344c1aa36b,0x8a8fe002c9482430,0x1aa36b828fc00243,0x4814321aa36b828f,0xc002c548086971a3,0xe8007151fe195be8,0xf8001c147e88730e,0x3c000b8d1f620cbb]]

def B0cP : List Nat := List.map fw (B0cP_0)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem B0unsat : ¬ FormulaSat B0F :=
  checkW_sound B0F (unpack 11 B0cK) 11 B0cP (by decide +kernel)

theorem L0 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 4 g0 t → 5 ≤ t :=
  size_of_unsat2 4 4 g0 B0rows (by decide) B0unsat

def g1 (x : Fin 5 → Bool) : Bool := (4278124200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def g2 (x : Fin 5 → Bool) : Bool := (4294635240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem L1 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 g1 t → 6 ≤ t := by
  intro t ht
  by_contra hlt
  have h0 : PEqualNP.MetaComplexity.HasCircuitSize 5 g1 5 := mono ht (by omega)
  have h1 := PermInputs.relabel_size (![0, 4, 1, 2, 3] : Fin 5 → Fin 5) g1 5 h0
  have e1 : (fun x => g1 (x ∘ (![0, 4, 1, 2, 3] : Fin 5 → Fin 5))) = g2 := funext (by decide +kernel)
  rw [e1] at h1
  have h2 := gate_elim 4 g2 false 4 ⟨fun i => (1 : ℕ).testBit i.val, by decide⟩ ⟨fun i => (3 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide⟩ h1
  have e2 : (fun x => g2 (Fin.snoc x false)) = g0 := funext (by decide +kernel)
  rw [e2] at h2
  have := L0 4 h2
  omega

def g3 (x : Fin 6 → Bool) : Bool := (12297266423929538688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def g4 (x : Fin 6 → Bool) : Bool := (18374403527226163200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem L2 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 g3 t → 7 ≤ t := by
  intro t ht
  by_contra hlt
  have h0 : PEqualNP.MetaComplexity.HasCircuitSize 6 g3 6 := mono ht (by omega)
  have h1 := PermInputs.relabel_size (![5, 0, 1, 2, 3, 4] : Fin 6 → Fin 6) g3 6 h0
  have e1 : (fun x => g3 (x ∘ (![5, 0, 1, 2, 3, 4] : Fin 6 → Fin 6))) = g4 := funext (by decide +kernel)
  rw [e1] at h1
  have h2 := gate_elim 5 g4 true 5 ⟨fun i => (3 : ℕ).testBit i.val, by decide⟩ ⟨fun i => (3 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide⟩ h1
  have e2 : (fun x => g4 (Fin.snoc x true)) = g1 := funext (by decide +kernel)
  rw [e2] at h2
  have := L1 5 h2
  omega

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297266423929538688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t :=
  L2

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 11]⟩], 12⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297266423929538688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_77908__k7

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_77908__k7 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297266423929538688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297266423929538688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_77908__k7.upper, PEqualNP.Outside.V_meta_77908__k7.lower⟩
