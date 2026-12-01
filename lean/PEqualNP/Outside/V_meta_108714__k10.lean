import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_108714__k10

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

-- The restriction arguments use the repository's Shannon, Support, Elim, Parity and PermInputs helpers.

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

section InputSupports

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

end InputSupports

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

namespace Rename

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

end Rename

theorem elim_cons (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
    elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl

theorem elim_append (n : ℕ) (pre post : List Gate) (acc : List Stat × List Gate) :
    elim n (pre ++ post) acc = elim n post (elim n pre acc) := by
  simp [elim, List.foldl_append]

theorem elim_fst_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).1.length = acc.1.length + gs.length := by
  induction gs with
  | nil => intro acc; rfl
  | cons g gs ih =>
    intro acc
    rw [elim_cons, ih]
    simp only [elimStep, List.length_append, List.length_cons, List.length_nil]
    omega

theorem initStats_last (n : ℕ) (b : Bool) :
    (initStats n b).getD n (Stat.const false) = Stat.const b :=
  getD_snoc_len _ _ _ _ (by simp)


theorem simplify_const (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (b : Bool)
    (hand : op = GateOp.and → b = false) (hor : op = GateOp.or → b = true)
    (hc : Stat.const b ∈ ins) : ∃ c, (simplify op m ins).2 = Stat.const c := by
  rcases hop with rfl | rfl | rfl
  · have := hand rfl
    subst this
    rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
      simp_all [simplify, simpAnd]
  · have := hor rfl
    subst this
    rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨d, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]


theorem elimStep_none (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (hg : NOk g) (k : ℕ)
    (hk : k ∈ g.inputs) (c : Bool) (hc : acc.1.getD k (Stat.const false) = Stat.const c) :
    (elimStep n acc g).2.length = acc.2.length := by
  have hnone : (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1 = none := by
    apply simplify_count
    · exact hg.1.1
    · simpa using hg.1.2
    · intro h; simpa using hg.2 h
    · exact ⟨c, List.mem_map.2 ⟨k, hk, hc⟩⟩
  show (acc.2 ++ (simplify g.op (n + acc.2.length)
    (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList).length = _
  rw [hnone]; simp


def fixBit (g : Gate) : Bool :=
  match g.op with
  | GateOp.or => true
  | _ => false

theorem elimStep_const (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (hg : NOk g) (k : ℕ)
    (hk : k ∈ g.inputs) (hc : acc.1.getD k (Stat.const false) = Stat.const (fixBit g)) :
    ∃ c, (elimStep n acc g).1.getD acc.1.length (Stat.const false) = Stat.const c := by
  have e : (elimStep n acc g).1.getD acc.1.length (Stat.const false)
      = (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Stat.const false))).2 := getD_snoc_eq _ _ _
  rw [e]
  apply simplify_const _ _ _ hg.1.1 (by simpa using hg.1.2) (fun h => by simpa using hg.2 h)
    (fixBit g)
  · intro h; simp [fixBit, h]
  · intro h; simp [fixBit, h]
  · exact List.mem_map.2 ⟨k, hk, hc⟩



theorem suppsFrom_append {n : ℕ} (pre post : List Gate) (L : List (Finset (Fin n))) :
    suppsFrom (pre ++ post) L = suppsFrom post (suppsFrom pre L) := by
  simp [suppsFrom, List.foldl_append]

theorem length_suppsFrom {n : ℕ} (gs : List Gate) : ∀ L : List (Finset (Fin n)),
    (suppsFrom gs L).length = L.length + gs.length := by
  induction gs with
  | nil => intro L; rfl
  | cons g gs ih =>
    intro L
    have h : suppsFrom (g :: gs) L = suppsFrom gs (L ++ [gateSupp L g]) := rfl
    rw [h, ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega


theorem supp_noreadD (n : ℕ) (D : ℕ → Prop) (gs : List Gate) :
    ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, ∀ a ∈ g.inputs, ¬ D a) → (∀ j : ℕ, ¬ D j → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, ¬ D j → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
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
      exact h a (hno g List.mem_cons_self a ha) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj




theorem two_saved (n : ℕ) (gs : List Gate) (hnok : ∀ g ∈ gs, NOk g) (o : ℕ)
    (hdep : Fin.last n ∈ (suppsFrom gs (inputSupps (n + 1))).getD o ∅)
    (hout : ∀ b c, (elim n gs (initStats n b, [])).1.getD o (Stat.const false) ≠ Stat.const c) :
    ∃ b, (elim n gs (initStats n b, [])).2.length + 2 ≤ gs.length := by
  have hon : o ≠ n := by
    intro e
    apply hout false false
    rw [e, elim_getD n n _ gs _ (by simp [initStats])]
    exact initStats_last n false
  by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
  swap
  · exfalso
    push Not at hread
    exact supp_noread n gs (inputSupps (n + 1)) hread (inputSupps_noread n) o hon hdep
  obtain ⟨g, hg, hng⟩ := hread
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hg
  have hgn : NOk g := hnok g hg
  have hpren : ∀ g' ∈ pre, NOk g' := fun g' h => hnok g' (List.mem_append_left _ h)
  have hpostn : ∀ g' ∈ post, NOk g' :=
    fun g' h => hnok g' (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  have hsplit : ∀ b, elim n (pre ++ g :: post) (initStats n b, [])
      = elim n post (elimStep n (elim n pre (initStats n b, [])) g) :=
    fun b => by rw [elim_append, elim_cons]
  have hAn : ∀ b, (elim n pre (initStats n b, [])).1.getD n (Stat.const false) = Stat.const b := by
    intro b
    rw [elim_getD n n _ pre _ (by simp [initStats])]
    exact initStats_last n b
  have hAl : ∀ b, (elim n pre (initStats n b, [])).1.length = n + 1 + pre.length := by
    intro b
    rw [elim_fst_len]
    simp [initStats]
  have hA2 : ∀ b, (elim n pre (initStats n b, [])).2.length ≤ 0 + pre.length :=
    fun b => elim_len n pre (initStats n b, [])
  have hB2 := fun b => elimStep_none n (elim n pre (initStats n b, [])) g hgn n hng b (hAn b)
  have hBl : ∀ b, (elimStep n (elim n pre (initStats n b, [])) g).1.length
      = n + 1 + pre.length + 1 := by
    intro b
    simp [elimStep, hAl b]
  have hBn : ∀ b, (elimStep n (elim n pre (initStats n b, [])) g).1.getD n (Stat.const false)
      = Stat.const b := by
    intro b
    show ((elim n pre (initStats n b, [])).1 ++ [_]).getD n _ = _
    rw [getD_snoc_ne _ _ _ _ (by rw [hAl b]; omega)]
    exact hAn b
  have hF := fun b => elim_len n post (elimStep n (elim n pre (initStats n b, [])) g)
  have hlen : (pre ++ g :: post).length = pre.length + post.length + 1 := by
    simp only [List.length_append, List.length_cons]; omega
  by_cases h1 : ∃ g' ∈ pre, n ∈ g'.inputs
  · refine ⟨false, ?_⟩
    have a1 : (elim n pre (initStats n false, [])).2.length + 1 ≤ 0 + pre.length :=
      elim_len_lt n n pre (initStats n false, []) hpren (by simp [initStats])
        ⟨false, initStats_last n false⟩ h1
    have := hF false
    have := hB2 false
    rw [hsplit, hlen]
    omega
  by_cases h2 : ∃ g' ∈ post, n ∈ g'.inputs
  · refine ⟨false, ?_⟩
    have a1 := elim_len_lt n n post (elimStep n (elim n pre (initStats n false, [])) g) hpostn
      (by rw [hBl]; omega) ⟨false, hBn false⟩ h2
    have := hA2 false
    have := hB2 false
    rw [hsplit, hlen]
    omega
  obtain ⟨c, hc⟩ := elimStep_const n (elim n pre (initStats n (fixBit g), [])) g hgn n hng
    (hAn (fixBit g))
  rw [hAl (fixBit g)] at hc
  refine ⟨fixBit g, ?_⟩
  by_cases h3 : ∃ g' ∈ post, (n + 1 + pre.length) ∈ g'.inputs
  · have a1 := elim_len_lt n (n + 1 + pre.length) post
      (elimStep n (elim n pre (initStats n (fixBit g), [])) g) hpostn
      (by rw [hBl]; omega) ⟨c, hc⟩ h3
    have := hA2 (fixBit g)
    have := hB2 (fixBit g)
    rw [hsplit, hlen]
    omega
  · exfalso
    have hom : o ≠ n + 1 + pre.length := by
      intro e
      apply hout (fixBit g) c
      rw [hsplit, e, elim_getD n _ _ post _ (by rw [hBl]; omega)]
      exact hc
    push Not at h1 h2 h3
    have hs : suppsFrom (pre ++ g :: post) (inputSupps (n + 1))
        = suppsFrom post (suppsFrom pre (inputSupps (n + 1))
          ++ [gateSupp (suppsFrom pre (inputSupps (n + 1))) g]) := by
      rw [suppsFrom_append]; rfl
    rw [hs] at hdep
    have hL := supp_noread n pre (inputSupps (n + 1)) h1 (inputSupps_noread n)
    have hLl : (suppsFrom pre (inputSupps (n + 1))).length = n + 1 + pre.length := by
      rw [length_suppsFrom]
      simp [inputSupps]
    refine supp_noreadD n (fun j => j = n ∨ j = n + 1 + pre.length) post _ ?_ ?_ o
      (by simp [hon, hom]) hdep
    · intro g' hg' a ha hD
      rcases hD with rfl | rfl
      · exact h2 g' hg' ha
      · exact h3 g' hg' ha
    · intro j hj
      have hj' : j ≠ n ∧ j ≠ n + 1 + pre.length := by
        constructor
        · exact fun e => hj (Or.inl e)
        · exact fun e => hj (Or.inr e)
      rw [getD_snoc_ne _ _ _ _ (by rw [hLl]; exact hj'.2)]
      exact hL j hj'.1


theorem gate_elim_two (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∀ b : Bool, ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ (b : Bool) (s' : ℕ), s' + 2 ≤ s ∧
      HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s' := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set gs := C.gates.map normGate with hgs
  have hl : gs.length = C.gates.length := by simp [hgs]
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  have hinv : ∀ (b : Bool) (y : Fin n → Bool),
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool)))
        (elim n gs (initStats n b, [])) := by
    intro b y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ (b : Bool) (y : Fin n → Bool),
      ((elim n gs (initStats n b, [])).1.getD C.output (Stat.const false)).val
        (wiresFrom (elim n gs (initStats n b, [])).2 (List.ofFn y)) = f (Fin.snoc y b) := by
    intro b y
    rw [((hinv b y).2 C.output).2, hevg]
  have hout : ∀ b c,
      (elim n gs (initStats n b, [])).1.getD C.output (Stat.const false) ≠ Stat.const c := by
    intro b c hst
    obtain ⟨y, y', hne⟩ := hnc b
    apply hne
    rw [← hval b y, ← hval b y', hst]; rfl
  have hsupp : Fin.last n ∈ (suppsFrom gs (inputSupps (n + 1))).getD C.output ∅ := by
    by_contra hns
    obtain ⟨x, hx⟩ := hdep
    apply hx
    have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hevg, ← hevg]
    exact hag
  obtain ⟨b, hb⟩ := two_saved n gs hnok C.output hsupp hout
  cases hst : (elim n gs (initStats n b, [])).1.getD C.output (Stat.const false) with
  | const c => exact absurd hst (hout b c)
  | wire j =>
    refine ⟨b, (elim n gs (initStats n b, [])).2.length, by omega,
      ⟨(elim n gs (initStats n b, [])).2, j⟩, elim_ok n gs _ (by simp), le_refl _, ?_⟩
    intro y
    have := hval b y
    rw [hst] at this
    exact this

def wordInput {n : ℕ} (mask : ℕ) (i : Fin n) : Bool := mask.testBit i.val

theorem widen {n k t : ℕ} {f : (Fin n → Bool) → Bool}
    (h : HasCircuitSize n f k) (hle : k ≤ t) : HasCircuitSize n f t := by
  obtain ⟨C, fan, size, computes⟩ := h
  exact ⟨C, fan, size.trans hle, computes⟩

def fp4 (x : Fin 4 → Bool) : Bool := (63680 : ℕ).testBit (tableIndex x)

def rowsp4 : List ℕ := [0, 3, 5, 6, 9, 10, 11, 12, 15]

theorem rowBoundp4 : ∀ r ∈ rowsp4, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp4] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap4 : List (List ℕ) := enc2 4 4 (rowFun 4 fp4) rowsp4

def packedp4 : List ℕ := [
  0x16b23fd03d2a44470398007ff14340714140313f40013d3fe7fe3427fd1f03420cf7fc2b046c0005b23aa1ad0a56ab00b2b14482b53de2a74432a94442ab4452ad4462af4477fb1ae4547fa0a52b26a11572107f915620d15520b1540002127f8,
  0x15686cc2a154a15e8088070372e624519424319324119223f19100036134230f24803c03a5686c16b214346f0003428060098053838044c711c0a56ab0005ca5b23c33aa35a0a209e1ad6bb80380203b13d03a13b45a4462a400034223e80103d,
  0x146a2b26a17fa5c43bc2ac2aa2a82a61b00a56db21c3540fb2b046c0005c44c10a51ad6da9e613f0499e580e80d80c0009e48018129e613f0499e514340b80e80d80c80780824980b80a2b50372e624519424319324119223f1917fe3619e403c,
  0x16e200b2b53de2b34492af4472b14480007ba2ac2aa2a82a60a41af6dd81c00f10b00e10900d10700c41224c00281b2987f8a7a32d12630e0cd00947271f3e81aa0071ad6da8177fc8168151af0fd8148137fb1a34674c036a1a54681a74691a9,
  0x124140824340924540a24740b1426cf9ea6e324980b80a2b57fe35b8298098283216e482740a24740b1428036e224118b5622dd9e92431858249e88238228217fe82081e23e81d6e317a80755d2c381f2454064580587fe81e24224023e81d141,
  0x11af0f30004ba2b31b01a81a61a41a20a53836fa81c00f10b00e10900d10700c41224c00281b29830e0cd32d1268177fc8168159eb7873e07f882ca7a00947271f3e80005bf4ba0a51ab6f940824000924340924540a24740b81f7fe82882b009,
  0x104f4532c013b45a03c7117ff7fe59c56936034f34831427e23e71280307413f07313d07213b0714652e78309ec0392e982b7fe59c56936027e82871119624682719424319324119223f19182e24882d21034f0f12b046c1ac0071ab6f95be213,
  0x12432a92422a724109f38810d3f752a14852814383c9f0a7b2100088363893129ed8348337ffa7a2791b62734134980c14930b848d09d8320007ba78675271e5d058b56983127620e20c20a07006b00817171304414280304313f05044c2ad13d,
  0x113f40013d3fe55016023e71284d84c84b84a42727b00281b2748498488478468451aa0075852f91ad1271a90f81a70e18441a50d51a30d44c63834cc38c8439f29f11af6dd8040a56db5c521d3611e783e83d2751e159d33839524a2ad2442ab,
  0x10c582e85149872d8520c31730c21710c116f0c00009f385385207b17307a17107916f07817746447a2f500037627a85107171f8502a284f44703980014340714140313f40013d3fe54b1599ec3426b17fe03c84e49e800247164143407141403,
  0x11ae85f0a21ac74510d1a60071a90ed1a51171a3116a7c85b3c13b71b01ae1ac1aa09f74400a27d1a82771ac2731aa2791c885a85985885700038a85634927e27a06d73f85533706d2f259d1e457e19d00039537632c30f07006e27b73e72a177,
  0x127742327942427b4257fa37634217974742617800683d86d86c86b27b19d07130786a2771ac9f99f89f786486347b2f157f2f28628588618597fa9f637630f06d7460f81a80071a70e11a50d51a30d49f283f9f574485b3c13bc3b73b43b01b0,
  0x103443129c82e20a10e00975029c0083ee43003410600481910d3f410b3f11093ef87032d30f20b74f00f86f10f01010b00e10900d10700c00086e6dd2a74432a94442ab4452ad4460007ba0a41af74a07e47a2f507042683d833273421275422,
  0x13328655971d87fa38f85417487d27575441b27887c41a2754192734188337fa87b07087a0068791750969fb8768758740008733839f387212f2107f912e20d12d5162519fa24c00975020b74fa7a86e82e30f71e75181c03710b036109035107,
  0x114088f07313d07213b07100080188e00103d2db84f45c06344703981280014355513d4fe88d88c88b88a48408a88988888788688588413f51a9ec38831588314153788248c09c4800810003bc3b43b035934388188087f16f75541687e9fb492,
  0x103975888e143557a0089f88789e88538a31f3883165921c85901bf89d27341589c89b89a88d89985c85e88c9f0a7d88b8141415399ec88a9fd8822774178977fa89687b2741ad89587d17375988f04989480f80d9fc892891144890039758074,
  0x113f51b4808b08af75927575416f75587a27d19f27b19d57f2f2a0689c8ad89a8ac8ab8998aa85e8a98a89f0a05a04a039ec7bb8a68a52f488286b0008a43768968808a330f75b03f14480380203b13d03a13b0390001428a2a02a7e8238308a1,
  0x18b58712960052977f843075da088b400729a0000088b303710c8b203610903510703400010e43075d15d24682715c24315b24115a54a2a280881f82f84e84f7fe44634330e03c75c005a0780e8088a184f88e8a2143556888886884883141538,
  0x117507b17307a17107916f07847a75b17976227b73e8bb17b8a52f48baa0a8b83763438b78a332c76342127200a27542227742327942427d4268337fa27a07017976275a44675ca098a18b58b37ff8b686e7fe36134330e76007614275782e144,
  0x176640624400924340524140481f7fe2468288c275b47b2f1a0617976227b3e51773e471e75132c7638c15b334130e76089c8ad8ac8ab8998aa8a98a8a0e342816a0d8a78159eda0ca0b3420cf0008b88b78be4af7643364990c48bd8bc06d2f1,
  0x185207b17307a17107916f078a0da807fd9ed81f9ec8caa7fa0b4af7640008b82b38808be47b7691fd8c937c2fb8c88c70003b0a0f87f34976821e3883168c65901c34c00fc0003bca0f87f3557672088c53803048c45881b10003b4a0f87f34d,
  0x100924116f2458d12c59ea2b900035434f24824682803a55676ba02a7e82383081234d76634976835576789b89a85c85ea0ea132f18c28ce5686c13601e659c33ba123364990c482b8058ba83d32d751a1127341c8cb27741e30e07c71f3e4176,
  0x182b7fb8057873e09e8a148828703bc38d35b8d534288127b2461ad9f387f009348770005a0780e8088d28d434f34814489003c03a13e76f0059e98238d434f8018d38d2005a0780e9ea2d49ec13f4025611857fe82934889003c24376c170242,
  0x124140181f7fe24624423e8027728e302b10702a42928a8e28e18e087e86d8648df27b9f38de10e8dd06d00938877100686d86aa16a158c68c54c00fc8c435476b34c2b25571718082440098db8da8d92434022414018d88d783813e76f8148c2,
  0x176b88988788538877110d01410b01341825c9f93151a64818ea8e98e88e78e677027d1e759d1e427a4528c28ce5686c18198b400729a82b80586b9e88bba148828baa0a47a3be3bc3b43b038d36135b8d58e52ae8e485187f32c773402242009,
  0x188b89d88a27741789787e83a9fe87aa1827b3e5a7f88271e75186b0008a432d8812742728808de89009f87d03930f77408c86287e8dc8f08c58ef8c48ee34c2b38ed5541694c21072420093562cd2413ff8eca1780c8088d213f772245171556,
  0x100031b3148f48f31c08f28072431695903172458d12c588981f8877fd5552b388288500048c3bc35934c8e527b2401ad87f03903638977641787e86517741e7fa1781748de0708f1758a0089f88789e88588d38a31f38831688c5921c85901bf,
  0x13203148f424777b00820d13220f13890020b14051d2595212628ff0008fe3142128fd0088fc8fb8fa20b13b8f98f88f700032732531b2128f62589fa28b42b03010881c01410b0138198b40003273141068f48f587126700525841f01b418011,
  0x121177c8fca088f987032590a3148dd00800377e3f020c00881a20b3ef87021020e00890d27b42602690c90b42527252a14852814300090a10e8dd00321177ca1c90886f8fba1b8f884a32618e906a1a8f9a1931916c213903902901563554325,
  0x18578ee8ed4c21073562cd45f06b45a90f90e0475552b380d88d88c88b82b8088197ff8e188a9f8a148b48828e048d09e8970005843be3bc3b438d8208e527e27c2761ad8d387f03c0360088af77f25741801151c13220c00820b3ee10600490d,
  0x19f84818ea8e98e88e78e676f8d289b89a8ac91385c85e8a985da0da81a0382ba1e9f7a14a1d8e58808d309f87d03c8f417478000484b90b9129119fa77e10d4b510b49f24777b9108633897763151a65622e12413ff3231ca8e227a00a2791c8,
  0x189e885919388315a221747808b600725230f7749f88088d29f927d1a84818ea8e98e88e78e676f82b8a189c89b91389985c85d816a21a208378b5814a1e23f916915a1f8a434232d2b388013e09f87d14078100aa111768af77f8f19f927d1a8,
  0x18de87d38878342027a00a8f11768af53991b85aa2427d1c386c2731bc8ef857864863a238ed8c64c21074c00fc3562cd3542c49ea2b891385d83aa2081482fa7f88245a05f4580584530517fa8b789587d03c14178200589480f9fca0089f887,
  0x11b758a30e9269258ab8a08a889f83a8a789e8148193191af9197fb9249239229184870967fa5883253202b392192087d03900817578600491f84b91e90b91d9129110003228fe10e005785a258cb8bc86d86c9f786486300091c276272178172,
  0x186a27d1b1862858a298c434c2b25602d8a288d88d713e7811417828a18b532c77389b89c8ac89a91389985c8a9a279f09ffa822af441814a1e9f723f916915a1f8a48e58e489587d78700490d92a10701b8faa269298f742892892781b78531a,
  0x1a02810a7e93345e9328502c593193082b9ec92f92e7fe38882027d24723e17706b03c3217891c25903138898878850003bca0f92d38978800aa118cb1768527868b692c92b8f29232467722458d12c58898878853887832771ac2731aa8da8d9,
  0x193b41893a8b29391403260bb8748ad8aa83b90091e90b814a2a7fb3217897873e09ec9e782b7539389013b038835b8d593793617792d03c93524778c1fd37c2f98c98c78c80004813b0a0f92d34978b3f220c00881a20f3f387021020a008934,
  0x10a193d48d3144853025901c38dc3542c58c555c1785881b18c481924477234c2b271f3e48828d70003be3b438834f93724693617792d03c03988f78ea02a7e8238d48d514489093ca02141051a7e4522b845e9328502aa34978b550165480086,
  0x1874943a2e875941a2d78789c8ad89a8ac8ab9138998aa85e8a9a2c9f09ffa82a189fda2b23f916915a1f8a43953428b793f07009f79078a84d90091e819a2a87020a10810693532078f77d90c90000927791e91f93e20f138a2a91d521262321,
  0x18b249fa1780c93193092e32078f20d13220b13151d25994b8f58f394a4812f9a2f8c74b48e676f13f78e80893c14194978c38978882b8a18b59488b300994707d8f631a097946a7a83d8cd71f3e43260bb2751d82731d73240b29452791b6944,
  0x13587960061770a186d86a9f9a168610009f632185106d7950701440059e90001428d394e23e38f32e94d5971dd0005b23c33aaa0f0a209e06b35a79345e94c00034224680603d7926cf80814580a2b582b7fe9e423e03603c791a1c20f3f610c,
  0x113e0a195535b7992c803c6f24590597fe35432023e14379875f8b34652ed0096c003c6e435a7933587963601e659c3377fd7ff8bd95488206d79585b3c13aa3959f69e48e58c38510a20a195306e32179723395295195094f0003c1a0f0a106b,
  0x186aa3130f746861a168efa1230a8ab5be35f9264bb0f058b1b992b55f2cc34f2b824676545a05f4530511407948239598a08ee889a1588d8448888c1843958842a308419f1954a81a1081a8148b47fba2b92482b88286e7fa56132093723e880,
  0x17fa32093723e88095d95535979d8d12c345805580089445b2cc55e17f00095c8018d303724579ca1c90886f8fc906a1b8fb8f990584a8f8a19a0892492b71f9015613278fe31400824779ba1c20d95b95a77e906a1a8f9a1994a93d8bc8b691a,
  0x196195327d79e96095f95e2a855016124082779c14194979b3260bb49233294a93d8bc8b691a86aa3130f746861a168efa1232e8ad94d5971dd35b7992431858248218229598ee8a0a928c19588439579f2a33a32a219fea8382b9e8a0ca0b86e,
  0x1178070963a1c20d95b95a77e906a1a8f9a190099477463240b23230aa93d94a8bc86a86d9f99628ef862864861a12325a3b95094f35979d03d6b214379881a8b49243217978eea928c1958a3aa39a38a37a7da83a1ea2b7fd753a1f8b83428b7,
  0x102884b21114881991191296787090a00896696095f95e2a855016124082779c24376c8249e88c282b8217fe95c34896581d96400a833a118cb27341c00091c2760701777a0a258cb8bc8f186c2731bc86a86d9f99f78638628648617fa9f627c,
  0x184a8f910b49f9048eb96613b04e3231ca9104522b8a3c913a2296b96a5bf2129fb3261db3837528749438ad94d8798e27ffa08969954a2e88296894e85b3b73aa38d38a3882b327b2461ad9f38900a295d06b0378f413e7a39393f184d90b10d,
  0x138330948709696a8d98da24477213e7a327a4522af4411777a0945879942876a3b94f8bd9649639598a08ee889a1588d844888843958842a308419f1a0da81a837fba2b82b8c28b4882a3d93693f95d9558f42467a4a1c90886f8fba1b8fc8f8,
  0x18f752c92781b96f1ca31a1725562b991396b9105bf2128e2a3c383309922a2248709696a1777a0879945a2ea418aca23a40951958a85898a81a0394f8d98da8197fba2b3592d38829238d87faa3e96196d8f413f7a51715562b991396b5bf212,
  0x18f920e77d90c8fa92a9068198f792990587032531b1060080037a81885612d58e292296a879a2ea418ac813a40951a85a059eea8694f7fa45da3e8548dea423587a706614096006413b06300080113e45c7a601b10600490d90692a8faa1a929,
  0x1a33a32a21a82a44a43a08a7fa0b9237faa3e85414295d96d8f41407aa9393f110a81c02884b2111489129679fa7a88f33151655512a892655f2cc8ec44c04113c90e04e4522b831a1725562b98199238923483252478018d30378f434f7a914c,
  0x104f4532ba55617320f13891f93e52126291da4531a1b73261db3191af27a00a8f12791b69714849708520969418758ab5be35f4bb0f034f7a992b8223587a79fb2751d82731d78749438ad94d96994e45c7a613f7a5a418a0a368dca34843a3a,
  0x19738b375393890197592123e88095d9740377ad41f27887c41e8cb27341c8338cd00091c07097354d9221748af53917153816f5371407aaa41813a40a858399eea86a1da3e97295d96d8f41767ab77d90c90091ea2a8f255d2c345805513a960,
  0x1a2b7fd973a1d8e597793f95d9747b01c889d27341385a96c8339767fa38a87b27607006b1717af03d4462a494c03c7910377ada468889f283f8399eea1892c7fb7fd8828b39237fa34288188095d9742477ae7ab82b8a13602e782d8b59e8818,
  0x197587b24788017010ea4200916e7b31e432d75196800059d30f27b7b26bb96983c94e83613f51a4930b716e9797af87a27b3e571e3ca0067a4879945a2ea3b94f9648c29591439787922477aea418ee8a0a92958843a3aa39a38a37a7da83a1e,
  0x10a209e06b03716f7b428042702792655f2cc8ec8eb9e593392f32027742502210a81c02d10902b10702a42928a92b82482282189a4c437a5c997c32482b8bd8059637fd8a0a48a408ca843a47a3f97b9ffa808e081487ea1ea2b87a97375397a,
  0x12b38e48be1787b67b38199232467a189a4c437a5c997c3248e087e87aa41959a00a1588d844888a49a308419f1898a7ba86973882a3d97d88016e0a19550091707b553714079413f51a82335a6bb83c8368824930b70005b23c33aa2b3977972,
  0x17fa3948318e4a4227c7b876227b4257fa07097e6bb96983c94e83614153813f51b4930b81707b527b7b259c33716f7b48bd82b9599638058bba920087b09579f2a33a3227d79e80483ba8009f7907fd814a438ca7fba0b4af76447b769a0a8b8,
  0x180603d7ba23395295195094f9648ce32d72d499338a2d33a03d9802e55682e659c1e727c7b87fd89ca008888ca4cc38ca4983f97b8168989efa10a865d124997ea1d3948318e4a427b91e327887c1e22751e12731e059d338a87833a2b97e973,
  0x127d1e7a4c1e559d338a8781917742096827a7b95686cc8308121439787ba8a0a4688889c4cc38c7fd8138ca843a4784183f95497b9f53885d12493957b6a4ba0da7ba449eca0ca0b97e0009758e48be7bb98175f00946f4652ed94c000361342,
  0x19750a40719834631748af46217146116f46027919b27719a27519927319857e19d1774708bba0a27b8510710097bc27791093091796a8da42502213e96049f13b49e10a81c02d10902b10702a42928a8e2879942876a3b94f16f7b49648c28ce,
  0x17bf46417672a49933e986a88a1371f0003c93aa83117a0a40a207198432248f0a516e8af09e17109d48c31917508d48430717707c47a2f58eea158c1958a309549f53885d124939533e49872d92c8b30097bc968179425a4b83a9fea44a0c000,
  0x171e3df03a3cd3762f47523e006e3d37867c062b3a76213a261f39c61d39661b3950001ae85f7c10c749933e89c986899a887bf9849830707bb1ac745a4ba0da82a44834987a0c0001ae85f7867c00d03427478c195497b8159eb7fa8b71790a1,
  0x19952e880884f88e8a21439949934739ec8823611283420cf1ac0071a91241a71231a51221a31217fc8170a47c18168148349929820009913aa7c27458347bb99098f98e98d98ca4fa4e39062339130e2526253920063c73422a36273931ad3ea,
  0x17c21ab3e81773e4865a51992a4b3bf99b99a999a509983ec1ae7c21ab3e871e3df7523e0a8999639062339162539262739330e2523422a33762f40063c703a3cd06e3d371e3df7523e07863e17ba3c662b3a76213a261f39c61d39661b395000,
  0x128931b0983270bc3250b3a4c0c548730c49333049132749933910f90299d39438e38c38217817706d7c799c0a517508d17309e17109d48e31b48430048c312a8797e38a1083880fd39512a3800e70714744c23734c036a8174b83580a474a1ae,
  0x1990a55a5499ba53a8a9a102310c8e39a025d42527891f93e41d266314085a4c75130e07c31808e3200a04802f747a2ee48430048c312a2d7c797e81999806f99f99e39438e38c38938238137d3770701777c826e41f01e86fa1b42a292906428,
  0x1a871777c83836fa38d11438f11f38a1083880fd3800e737c0dc3760d14bb36297e0714741a946a1a74691a54681a34674c537d4c73862b26a14c23734c036a4b83584b434f7fc39512a2a74432a94442ab4452ad4468170a474a865a518347bb,
  0x1a0914580a9aaa5782095c32403c13e7cd794823141949187a09822753a5782032413e81d7cc0591427a613f0574582c845d2db1459a9a5782932003d7cb472a4c126817a563c89a6a509a50a516e85208d17309e17109d48e31b48430048c312,
  0x117606c0085be7cf77224517f2471879255602d8a288d813e7cd23f9937cb9319469ae9ad83d86ca3ca2296a9fb2751d82731d797e07132c87487927b1d2945943a2e82fa5827f9ac9ab99e87338a38832432017606b7ce0058949e59fc9ea7cc,
  0x130e23e0717d075a44675ca0934274703d4719849830708557ce38e9bc3834c711a3277789bb90c92a10b93913ba3b9ba3257a89298fa8f38f79b996ba60846813a5f8ee8c1a47a5e9589549f535ba8d9b59b49b39b2a8ca55a54a599afa8b30e,
  0x171f99d0089c17f93f69c090890910c77e9069059bf4c437aa60846a5f842a5e9f53769a5a5681aa65a649ef3b1a8b4cd0089be8502e90372e73610c749933e986a88a1374734375c8b503d4718b39848b69839a5a63a8ea62a4ba6186e9bd446,
  0x1a6794648408f4800869c49c384e94394494194214580aa669b19ab99e87338a38385632331931597295506b7d52b28d7a288d882fa589c234c8027d402c10a77e905a60a5f9c1a5ea56a6583a3b1a8b3253200080a17d37f93f69c090890981a,
  0x193b20e77d9bb8ee90c8ed93490b9cb9009113227a28ffa458aba698ad8a89f48aa9ca9c10a17d3a8d9c99039b39b2a8c98f9c89c798ba8a95220a9720709c63207d605f45b2cca682ce55e18124676514076f13f7d49c58459ad9715852f996c,
  0x1321a6a8dd03c00506d7d92c555c9cf77213e0059ce82b89403d2c880f24517f9fc9257ffa5889281e24223e0397d8058933a682c555c9cf76503b9aaa5781e8289ce006868a3117708f86a8618ef862a127d5a298449cd8c93182629cc520138,
  0x124376c9ce9319ad8459ae83d85a86c2731bc859a2f9cc93b9bb90c93e91d3190e488c94588b8e188a8e089787e91b1770a1a248b68ef85786386492ca2384832c1258ed8c685c899a6e82b9cb9d1a6da8fa6ca659f7a6b9f0a7ba6186e8df323,
  0x117f92580893c9ce9ad931a3ca679469c492e9c39431769d99d89d79407d98eea708ad8eda6f5ca9d68c036f82b9d10717be9cba8d9d580aa66a8ca559c8a599d4a509d3a6a8dd03c0053237da2cc8eca1793355e18192f8242467a1821a687d8,
  0x16cf80893c9ce9c5931971930a6794648408f92e9c39431769d99d89d7940795a299cd31826141c016a2f9cc314777a709b98ad8c6a2c8aaa6e82b9d1a90a74a73818a72a51a713bda53a8a9d39d09559351077db05da179fc13f772247789245,
  0x148408f9ada6796c58a9d89d79403158ee8dca708ad8ed8c5a6f5ca9d68c035482b9cb9d19cd92e9c49c3a91a8ea51a71a81a618df32332131923e9551777dd27c4260263237da90c10f90299d9d3a6a10c10603c00510a7dc0864812f98c7348,
  0x1a061777dda299cd31826141c0188ee8ed9cb32227d52a14821078a10a7dc1077dba45a70a698ada6f9f48aaa6e9d13207d682b9c10717bea90a7681a0079b2a8ca559c899ba53999a50952a6a9c620a7de78da687589469ce9c5971943931930,
  0x116e13e13c13a06d03d1427e11c18638ae27a7de8728139bf8ab8ad97e8c685e8a88aa0717d09ca8a29d282b9d19da84ea91a58a2ba6ba0da20a619bd9d330e9db03c7e03f110a8e33ef1073ee9c110f90299d0089da00686a91ba248628ef864,
  0x100493494b2111488f59678f3a5f89f88689e8849198839768329de8799629503592db45c7a6a789488b68f692c9bfa6932c125a7c899a0ea132f257e19f3422a48a2a8d9d59a99dd9039b3a779ab9b0a55a549c79afa4e9dc8b987327d854174,
  0x18329de8799629503592db45c068a459b985da0ea132f257e19f3422a444703d92c8b3a7800946f1427e113f05713d0564582c8a2493186386427c45397e8aea90a76a08a65a2ba6b3bf9c79afa8b8733883273252b01ac17613a06a03d0707e2,
  0x12ed03c7e08139bfa698ad8c6a7c8aa9df9ca8ac9d29c19be9d1a90a769e7a72a51a4ba0da20837a619bd4cd46530e9db3217e47be1794719839a5a6317b9aba799a6a5003d0717e314896721078a84d94b8f58f3a5f89f88689e884919883976,
  0x1a69a78a7c9a7a63a08a65a623c2a549c798ba8a32085406d00809f7e516424649e84d94b8f58f35501608478868848838329de8799629503592db14305323e45a45c06345304e27c45313a7e286d2b196e12791a864a068ab8a897e0717e3361,
  0x110b03c2467e708c87e91a8f086291b8648efa158eea309589f57e59a5a63865a6b3bf99b99a999a503201789db06d7e60819e086a862a298619cd318262a2f5201389cc93b20e77d9bb90c90b9349009118ffa318ef8ee8ed9cb3227a2a459bf,
  0x180e84da1b84aa608498439f53759ba3257d69ea2d456179b8ac97e9be0717d082d4cc12692c8a28b3a7884ea9181f9eca6ca65a6b9ffa898d53483278fe3141429c62477e82ce55e17fa282447728d813e0058c213d49f82ba8e9c235623e13a,
  0x13257d38409589f537f9de83c17509616f09338f7529418759458ab8799425be7cf9c1876a2d7e682d8b39daa9181f82c9e7a72a51992982a213b5a8a9e132030e1789db0707e92bd55717245305131b26814000552313e824a0721078a45c2d8,
  0x10709c63207ec75a4467d01439949937e3a589bd30e9e27e713b49e2477e882b7fd8a13437603601e659c3379865d071320f3f384d83e8458fba1b9ad9ae27c7af3190e484796c5852f98f884a27b1d2841a60849a5e9768328484c63838448ee,
  0x1a56a6ba05a619bd9e130e23e14200803c7ed1872467a18228308129c593185834973f9ad863a408579ae813a858ee9588e18048ae09f37506b3249ba4910b23257de8cd9c31767e997e9daa91a8e83306fa5a9e39a299b99aa8a9e130e23e142,
  0x17f121e8c63883159d192e9a7a63996839a8917787f3217f07d3846842a56839a893250080a17ef1f29543762f29f5375a123249ba4910b2a91a51a64a8957f38d1770703247ee7de8cd9da9bf85ea6e9d11767e43207ec97e4cc1269e28b39a5,
  0x12e9a8e9bd9e130e1770083607f47e997e3217e48ac9be9e2a639969bd4cd46530e0081767f22298ed9199cb9c43227a23217f09488ae8f606b337a699869f4a887ef3247ee57e19f59d1e69c3a9181aa65a51a4ba218a7a618df360343974177,
  0x13424ae0ce8048bb09f3878ba4cd12532d7f59a5a560a39a49a69889dc8b97f76f21427ed7fd8a13437603607f48ac1767f29be82d4cc1268b692c8b59a7a639e8a58996a6186e82e7f503d4462a494c7fd3437f103c0019e20372e7039
]

def certLeftp4 : ℕ := 0xa84a63a759eca58a5ca5aa50a50a50a4da4aa2ba3fa349ed9eea04a109f7a019fe9f49ee9e79a49da9b182c9877ff82c86583b8ab8a89d29a78199829d08488509ae9a89988989a199699596684783f9b89b68a59b098c99899d9a19a39a298b98999699798a9888c098181685384281395788d8f68147ff96d96384484096e88193095184295684083b8898dc84483f95491b9568c994294085d8bf9118c58db85d8fc8cd91a81391783a8a78b97fb7fa90984c9058fd7ff80f8628dc8d68cf8558cc8158c38c08988658828b984e8198b187283983881482482188983a83883380c87787186886686585686085c85484183f83b83983783582f7fb82a8257ff81881180f8093c07eb38d0063880062134130087df58a59406a09e1453ab3213660fa1782467d70e40d91050032133bf3b60081b10aa7ac3597d23f510f7d15695ca01210f0ee1aa2b21af75310f00771f17b0a33b11d41cc17b78775375371f7c23ab7ca3c83c23bf7c941978700000016f3bd3b53ab7c50007c47c323f03d3d91aa0a33c23c03bd3b63b53b13ab62845424909e7be7bd34532d4643397b723e38d34200017103d1ad0a62b30087ac1423021723231ad03731d35f0062dc3e527d7a223e7a179f3290a113d13b44d09e35420b10c79137036735503c34307032537a1d41117946bb6b201208624700030f1dd1d075232e32530a06d17801608f78d77810820b71f27d1ad00578a2c30361c331417a0a106b75118701e26752c0021812ce2763e375324709f01802326127c0a609c31e0a809f03b7534130f027c2731c113c13b77d0040203203f73f403002c28200010f71f00014327431877a14c15013e28328c26877977800677717a7750a831e22936e05d00558537d5b94b43482b31aa1091d23290b038d16e10a2082d351b51a0650492a334f35b13e76e55d5b237619542041f41d0d034a0db1a83653530e61ad7651f20a13d607000200625375e0003951ad25375f3c775e10b04017017300223e23321237f37635b3a617b06f47a07075a2ed10736e22900a12711c1113873b808c2b309f05d2cd35634c14013f7570e63532083030fc0db36534a21e1fd2fa3ea27c17806d00606d27727a7530b00b80b732430932d38d75200371e00474d09f1bf07d08c0820811a21a13d73153163032fa09f0a437535a37e3c31c62fb30431f37c06b17672a17517803929d71a00402f02628b10511a0d90fa1a81fd36f36635434c34b1b900a23e3bf3b33ad3a039a32d3dc3dd3d808227a0013d032d7103df6f203735403c24506b06a0652dc2d42d33593d232103710d0053cc3cb3ca38f3c43943c621e6cf0410580552a92b22c414503b3480010091446c000314113f1420053d17526b13463e178620f69e
def certRightp4 : ℕ := 0xa36a6d9a5a639eca5da5b989a523ab5d08bd9eb957a35a10a209ef9fe7fb8269ff85e9ef81a9b09c19b29a19a79a182f9989828138c69ca9a582c99627a9b903683e9aa8189829878658159048498430a59b79b199f99b82c9a89a79a498e98c98a8bf98898b98998500898297f8438898428899488158350a18bd8dc9568817fa96c8ac95784183f95481388d8889568408f095784487606a8a88658ff8dc80885e90600a86d8ee91883b8399147ff8820089078fc9048148eb8648137fd8d006c8cd8372b309e83b7fb8bf41382b81a8118ae8988a78370058258a08988397fb8938780048698678333880a085d17a84284081683a8388147ff81403882681f81900581035434507146516e5d01703df7c317620b75230a32537f7c93a638d0a14c023e17a1414b84b44c209e7c93bf3b303c34d48e27c00010d20d3245c800023e4184c531a7ca7c24547c93df3cb3ca7c57c43a63583573d83d73d03d13df1aa3c40a53453c43b81af0123d67c47c50063b33ad3a071f7c37876286f271a7bb1ae3d93453bf3b83ad3a63a039a3942b239438817827b0a375e2ed06d17927a2334af3ea0066f227c48e78607017717858908c7a22470705934ba17435b71f52b00524635906d4901780050410400a13563f53f40365c75c55bd0705b309e38d5c85954c545f5ca14210931576500425335a27717659659458a0021aa10731903731401278a3ea2b323e00810b4592dc35559155c48c09f30f32410d41e28228332355f00771f27a27c1ad10b10d41d78617116f38a48e48c6b12a33ea34e42742532105d00510910810732221120b10910b4280023cc3cb3e321152932000520f20d21152c52e52200341900810732127717548f38b5c745a13c2fa2fb1fd34a0db3421ad00432459449100017010c38103717116f45d45003b3590001400371783431f224727b2792753435b94b45845c55bd4b827d14137700306f0a406a17630e00874d7862b300946471f32c00413b08200606c38e38c3825ca5c85be3b63e13d778609f44703d3574c35c627836035a3584cc3c048434317813d45b00035414200546434d4b95bc3803553494c14b55c45b837c7532b31ad09f17207000a27c17517317116f49048649238f06b00000010c41317527917717317116f27527317b48d5914854810031aa4c44ba4c600027558558959338000217849800617a00103723f10a10710942a32332631532134937d4c34c14b95b94b534e27c5cb3c23bf3bd3b53b138f0a31b127f4802b303603b00056875314300135923e00913d13b13f45e56045c35b24935403c00400021310f0074cd3c83ab62838903913d14113b44d4514593d23d134c03824623e03d0a000503c14413a14500023f4ae7bb000008534

def expandp4 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 2040 then sym :: acc else
      let shift := 12 * (sym - 2040)
      let a := (certLeftp4 >>> shift) &&& 4095
      let b := (certRightp4 >>> shift) &&& 4095
      expandp4 steps a (expandp4 steps b acc)

def unpackp4 : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | steps + 1, w, acc =>
    if w = 1 then acc
    else expandp4 4 (w &&& 4095) (unpackp4 steps (w >>> 12) acc)

def certTokensp4 : List ℕ :=
  List.foldr (unpackp4 64) [] packedp4

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsatp4 : ¬ FormulaSat formulap4 :=
  check_sound formulap4 ((List.range formulap4.length).map Nat.succ) certTokensp4 (by decide +kernel)

theorem lowerp4 : ∀ s, HasCircuitSize 4 fp4 s → 5 ≤ s :=
  size_of_unsat2 4 4 fp4 rowsp4 rowBoundp4 unsatp4

def fp3 (x : Fin 5 → Bool) : Bool := (4288724992 : ℕ).testBit (tableIndex x)

def permp3 : Fin 5 → Fin 5 := ![0, 4, 1, 2, 3]

def permutedp3 (x : Fin 5 → Bool) : Bool := fp3 (x ∘ permp3)

theorem depp3 : ∃ x : Fin 5 → Bool,
    permutedp3 (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ permutedp3 x :=
  ⟨wordInput 6, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp3_true : (fun y : Fin 4 → Bool => permutedp3 (Fin.snoc y true)) = fp4 := by
  funext y
  revert y
  decide +kernel

theorem lowerp3 (s : ℕ) (h : HasCircuitSize 5 fp3 s) : 6 ≤ s := by
  by_contra hsmall
  have enlarged : HasCircuitSize 5 fp3 5 :=
    widen h (by omega)
  have rotated : HasCircuitSize 5 permutedp3 5 :=
    Rename.relabel_size permp3 fp3 5 enlarged
  have nonconstant : ∃ y y' : Fin 4 → Bool,
      permutedp3 (Fin.snoc y true) ≠ permutedp3 (Fin.snoc y' true) :=
    ⟨wordInput 6, wordInput 0, by decide +kernel⟩
  have reduced := gate_elim 4 permutedp3 true 4
    depp3 nonconstant rotated
  rw [eqp3_true] at reduced
  have := lowerp4 4 reduced
  omega

def fp6 (x : Fin 4 → Bool) : Bool := (64128 : ℕ).testBit (tableIndex x)

def rowsp6 : List ℕ := [0, 3, 5, 6, 7, 9, 10, 12, 15]

theorem rowBoundp6 : ∀ r ∈ rowsp6, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp6] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap6 : List (List ℕ) := enc2 4 3 (rowFun 4 fp6) rowsp6

def packedp6 : List ℕ := [
  0x1bcb9841c00053ea59460382031056a5e3202b46f15e02083f87e1c7880b68e500738ab5ce4ad938eb62f0de03984161f808406ad500af63febd4005de3f87e8fc1f60d84e61d8f1330018cb8f032a3bcc98ee00066a04434,
  0x1001779d23736a80e09cc4b07841af58392020e07e8361fe0dc00104bd4613311887d7116f40000100192dc461946680319919265c6419518e64c630007d7114068d2006344060cf016334050cb012002f4001bce0dcf4de6,
  0x1bf23089b5f81804cc5f93117c4bc5e8004f37defb1cd8110d3311ce681132fadf4af6a90039d1000022f98341a000c6783319a0c865831000349a044c0f6a34ea034be487dc322c076c51558c4be21b21ddf0bdf7baf6dec,
  0x132f988cc007336001fab2d0109922a2c7330018cbac632ab16fa800af46480460157c328018d158833d608cd57f800000d20117fc52398cc88e9c8089000b456406c0d57f851b98cc890dc9091bf798d580005a2b103606a,
  0x13dad68f20fd60a0eb04c5606e7a8e29248443fe131068684a40029bc109cd3726d4ca9873283839b15c020ff07c3f41eb5b3be40c2ab623f000211a9b5259941ac5600a4dc46606c0b813018005a4b2162265bef80834c55,
  0x138ac681d5f23c0d681e8fc8b03fe2ce660015eb041cc32f81c658348b47b5af8450757c8f035a07c003040380683fe2cad6076790e5007392b54e2ad36b6100e3c40bc7786f15e0524733038fc1fd160020ff08a40c2035e,
  0x14c063d4b94bc451651c803385885c808c4e42e31061fc3d8754d15c5485df0e61bc358662e24a8cc99737c554c9151ff8e666e09d9400ecdd9b73668fc1d99f3360cbe6fd06933b058cb009800af465c9c60701032e2db05,
  0x1c037fef9e007fa385fb0d7c4981c6900832f180d066234299c4ab9348788302e06c07810003f77eacbd692ca590b12fbe0201001834c5fc4619c7f85a206155b62136cc805b11f8069168e6c5752650a2aa3071820d379be,
  0x1c4c00136a69334658c90038c588c338ff0b440c2ab6c426d9900b623f000152a9f5379941ac6136b9d0e16214e42e31061fc3b8730de19cdf17d9d82d66a08d9701919800c65c5b19eb0dfa0d2cdd9b744673ce5a1f0560c,
  0x16d283618a0e06d82630a9a2b9171252a42ef1993283b412a84b7e1e8c69770d616d0d7c333e66c4ee68581010b63fc2d0004de8049b9041a4340338056cf194031991ce65472800334658c93fe8c6374cc00632a381fc1a8,
  0x18c588714620cdcaa8c061fc3d8770c46c4dd8730de1ac337db3668fc1d8373abfe8c782afae0cc037fef9e0032f183126071a402033c663d2a5ca5c59472e4046264330cb0098ca00633594b5e08833d9f1cd2443f2f5863,
  0x1426db433e16c299c3056270008049b9041a43406606906a00c7ec680c640b1183d6d2835ad9e01ff167148005418233283a0700d2338616d28371483b448dc8378febd61707e859bced9e32aa12df18d2eb9a1609b8dee74,
  0x16aa0deff8093158a9469394b61ea2da4489e8a5c3a28c299cef8df0ced82afae27bd0001009371a43406606906a00c7fc692caa7d014604af0bc8d39914c9b4d81cc67ccd4120ce00632c1633a3849c85c39e4d319cbbaa5,
  0x1c5c19e331978c17e73ce78c2ba26f8e10cd183b06e75c0382afae0cc017aaf9dffc4981c040d28d4428e400738eb3ce2ace39a44ce59128547e54d15c8b8939ca89d4d3188cb8e1c4d88716e2cc56d9c2d4293e2d80265e6,
  0x14ca4e09b5de8d680a1791ac3d1812bb9914c9b63162872893a2e95c5367e1b1855399160816238d03fe348348ce33414337376a4ca166237aa84b7c634bea5ca5c59477155193fe8c78bf105e6c0b81946939c0781227a29,
  0x100181c9cc6d4f12f13b28c3b52fd3c838554af915dac56e1a9585de8d6990cdcbb4ee968c48065484dd5d57a55034a355f3982a365ca8996ea025aa7b9669e8006070104e236005c3b87f0ce1ccdf1573766dcd9a3c00279,
  0x10d81ab190b425c0170ee1cc320016bacdbee4db010678de3009a0052662fc988be25e2f49bb1374a9d70be635601ad1580057d7dc0486d8dd7ac388ff0de3f4375e26e712dd2a750d90ef0bdedbdd7bef6663c638c15e5ea,
  0x18db7a260a8d972a265ba8096a9ee59a7a00040082472182e9136a793a79bd14340898e183d5f4cf64c71a6338dd85f3d689be2968c5610cd17a312009bbd1c402e05c0d80f0262e0cf1bf096635600016bad259ab12fbe02,
  0x1074aad123720e696e23278c6ec481d2db3990ff0be70ccc01f1b2b80018d53766f4537c63698089c4e70c678d0f83af02aa51a9e49c4734f12f13b28c3b52fd3cabe4572ed3b8385541a95825a3156b15bdde8e202236139,
  0x1c823dce60073963da0e1d9c527256903b448aaa398353a896e23692d17a3ce3ad138ab433b60bcfcdc83835ed158fe1ddedbdd7bef606dc7d12f0be70c179f9b90706bda2b1c43bc317b6f75efbd8e92259388e6a30edb55,
  0x14bb188b7aa041d90dc8a398b052f14a9688379f0f621c5186b0de19d057fefadf4d2583b40e7ad13a1f05e7ebcad7b4543185419e3c02819800c6781566e6f06581365a66300dffbe9a4340e7ad13a1f3f6422019f137264,
  0x18ba5731629b3f38af2265ec820dcf962fc5590f01c5b489813170678f10c09042b225a08c9e5dcb996f1b65acb39632be3ecad8df2ae54ca794b28e50c9f93b26e4cc9792b24dfac63a4ce5c791c3898cb462c8990717b9b,
  0x18f65714d9f98b893a1591372a27534c62c8990717e03c8781310e2dc598ac1a5f23e58aa2da4439801ce5c79392b4b415ffbeb7d34960ec71a2339e12d0a71d689c55a19d81ce9332c1a63d0e132d18b13628c42e512762d,
  0x119e06866819c86cbcd0b914739d2314582978a14b441c3299c4ab93485168aa2983e58a6f3e1ec43869cc6648f5a0868e5fcbb9732de36cb59672c657c7d95b1be55ca994f29651ca193f2764dc9992f25649bf58c749996,
  0x1be47cb1545b8f8ff470bf61ae65a3d9cc00e72e3c9c95a5a0b4960ed17a3ce3ad138ab433b039d271f84ab93484998d16743629b330664488ff470bf61ae65a3de92c71a2339e72d0f9fb21100cf916e3e01319400d96998,
  0x8a6c5a9b4d8e2ec8819d298053458b13390dc570a4f8834
]

def certLeftp6 : ℕ := 0xd23a434568cd0ba0f4067fcd99f33966bce19ab34647c8b8ff0bdf9c818f31de39c658570c617c2778705e25bf784707e0dbf97fafb616c2984b085f0bc582b03dfcbf57a6f2398326004cd8d300e4d8999310da9e1001395b8b5969ad0598b2d64ac52761ae5f1076ced81af00011811a3bc718ece915584a200414004750135ee3a1330db1c01cdad1600092b9654025500089d5746c4019381fa000530051685944e2644a494d24a75542a754c292518a0d3f2b4566bfd5baa755aad81aa9220021c5723a4bc4c229aa58a51403306951177e2793527113954aa889a0dd3caa35e6bc978af420711c02c4440276c2db55008ab957dac
def certRightp6 : ℕ := 0xc618334768dd0da133de6dc719f73be6cce39af34e48c8d79b1c5febe78f6f263ac4f85aff5f6c29836f1004c2784b085f00cd7e70c617c2b84f08e0fc1b82c835fd97c009af0a68a60d2292a9550aea3845089f13a38aff8eaa854ea98524a31442834fcad159aab09416c268024cad780280951a9d6d690788f1ca3a13989aa9c82c4f8a04d95baad4de1a1cc46153ea641b268af6ff0000000080113613625ea789ab9e731181ca06d5b8b5969ad0598b256293b0d6802ef8070736b400a962084bc9ab917364c868d7b3264cd29002596a8c98805274e90cd8d34f00055fcbe3f67e4fb9fd008d540032306a0edb384620441ce7800

def expandp6 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 1504 then sym :: acc else
      let shift := 11 * (sym - 1504)
      let a := (certLeftp6 >>> shift) &&& 2047
      let b := (certRightp6 >>> shift) &&& 2047
      expandp6 steps a (expandp6 steps b acc)

def unpackp6 : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | steps + 1, w, acc =>
    if w = 1 then acc
    else expandp6 5 (w &&& 2047) (unpackp6 steps (w >>> 11) acc)

def certTokensp6 : List ℕ :=
  List.foldr (unpackp6 64) [] packedp6

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsatp6 : ¬ FormulaSat formulap6 :=
  check_sound formulap6 ((List.range formulap6.length).map Nat.succ) certTokensp6 (by decide +kernel)

theorem lowerp6 : ∀ s, HasCircuitSize 4 fp6 s → 4 ≤ s :=
  size_of_unsat2 4 3 fp6 rowsp6 rowBoundp6 unsatp6

def fp7 (x : Fin 4 → Bool) : Bool := (64192 : ℕ).testBit (tableIndex x)

def rowsp7 : List ℕ := [0, 3, 5, 6, 9, 10, 12, 15]

theorem rowBoundp7 : ∀ r ∈ rowsp7, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp7] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap7 : List (List ℕ) := enc2 4 3 (rowFun 4 fp7) rowsp7

def packedp7 : List ℕ := [
  0x10011b2272dd57c8089d06a748fb88c5e55181bcffaac2700149b86d70c7c101a6c0d80089a8abd5578434a2d0ce8a4fe9533f6548fc9513ee5400046c89cb755f25a2741a9d23ec1af780cb8d632a354c98d400066a043eb,
  0x1bd04107f0fc38efdd471c400e71d479c952072d48de9bd073082bf655b79501a6c3feab0005de3f87e8fc1f60d84e5f906f2700149bac670c7c2f3de53fe458365e645a969f61fd2a67eca91f92a27dca80674504d455eaa,
  0x1be4002ef3a46e6d501c1398040dc835f1068404198fd0623fc195f0bde568015ee2bcfadfe5ec0017b52dbfd16a6680319916865c5999516464c588007d6ff0068d2006344060cf016334050cb012002f628bbd77a880a88,
  0x126d80855eaa0009e700e00335021f5802bdc66da0403bff7fabda5b00e67800008bfa0bc6800319e0b86682d1960b0000d268100c8bc4e7dca34d0834bf8b2efdde54069b0ffaac06e78d558afd041b1f95f8d037d6fa5f3,
  0x1590b1132e012644c30796dc1d837060007eacb4042648169faf01974fa6553e5ffc166480460a4ea328018d14f633d3c0cd4ed82400608c0e23f02e833fce403e8005a2b230260611d817419f57181cc002d1589813018ad,
  0x11f83fa078ee388af07e0041fe1008183b6bc6e9ad1b107586606c281e60dcd74221ca0014ce184dc9b533a654c241b0983839b038d66171fc0134261400108d4ca9220d84c1ac0d3fd84b0892f0e44d44ce10736864002d2,
  0x1d0d886febfd18ecb009b2801d82ccbe20c3e32e092d1388af342b5a0703f2078ff821a1b05a96c3465f098cb069044dd35f081a170b800c300e01a0ff820a34e5007392a30e2a8a38efdc1d9b16b60eef5de9bd57a30d613,
  0x1596b1100e36c6b8101aa9382903f0a8ff09d851b31c5069044e6c0e4de62d499218aa7d1c60774c05971a6338b27f40197ec2499844632c238c747e2ec5b8b302e2bc5583d3240b7fe331fa0bd66e08b4768dd19ab355e87,
  0x10697b54941800a4dc48e8f4da5fb16605c1d8ab1b86943498472c6228b08cd72a03a20dafe1b16b60ef4768dd19ab1b4057bf1a06f5e91d217f4e640fbd0ff194a92c418d41a5ed1f905c02684c298c716e833ed15090800,
  0x18377b8c163c000ff19a5ed4db06800637c798ef19611d1ee34fa62cc0b8ab018693ec0019a3295a2b2d62601265812f6c558338e914e39bf78e1559e85186a342b720c4d681c0fc82fa37416abd257befede87f8ca710635,
  0x1c0f826f7e40c278231fe3a4538e6fde385567a1461a8d0adc831e171fd06346e82d57a4af7dfdbd0ff194e1827184ef683483a16db61d7c7d86dad038000a954903a0718f506b9912384747e2c000b4565a6cc024c898067,
  0x15485363322473e28d3998fc1d8bb1bc604258edcc891c2390c9a899c684bc395e77368662c9ffc219083463a8369b60d2932431560cb3b050cd40f32801e330018cb82433d3d3fd18f80f4c697c83ab74a6abd25a4f10dfd,
  0x1c86d541963bbcf84321641c4fa52fb692d2786f06607c8ad9c27617000a493220126e348348081ff080140cc00632c13b3a31f83b10e091a60486881119e0431b8004e69800464481e734838ff09d0d0ec36638a0d20ee3d,
  0x10aeda4e8b5b35a00150292c6d8d41bc22c34fd88200420213c7f84e20e1334203b39ad98e2dad4c78500029f5329b0e70358420031e60dd3233b2380f19603b2264673c8923394d54a75db685cc64e6109461276a7ce2e3e,
  0x144918d0d642d397e74de90bdee7c51de85248049b904c6a1a5394252eafdc61a66110e4904c5b264a6610998c949e717460424e6448e8b4da5f6fb60ed358370edffc19a6705a64402658c91370d20d4040cf8460e07e5f1,
  0x101e32c076444e5095509458c68687fc20c7699606611c87a389a89925e1caf3e2973686708642d2fa5b4569dd03a4748693c7f826f7e074f192d49138c2782034c2620f0d0ec1cc81f8fb1e83784590d5214d542516f3c66,
  0x1c6393f15e2dd39a2f4de90d277ff10e07c12d86138005249b50099626e413270670103fa15050bd63f426b6739a0014fa92c6d8d41dc2901e330018cb01c000690d019d93426106009a12f86356c309e11834c9908867647,
  0x1725942f3426c07a634be27d2ba7b40e91d0d8ff04dfdc8184f042928579286319919aff0c13ff3158cf1e64919d0a3222611ca73207a6f136e6d0c46228aa80e8b680af7af1ec2335c0dafe42906a6f15214d8cc8832362e,
  0x185c15ef58fd07f7aad6a6320a1107f8476d2744808416be6d800360540a654b26539c0de169b2075930e8b680ab949b384ec2e0015029f5260e07fc2c35b95329e526e418db384ec2e3fa15611c5caa8ab68fca38ae36229,
  0x14dc629ff0cd331928633fc3058c716e348b27f7092642dd8cf1e69919d0a322646c77847172aa2ada3dc69f4ca38af27c6c452e4b285e63ed15090a928578ff01e98d2fa73566abd35a4349dffc43826fee070018830f8d2,
  0x14b64dd38d7a4be34a175fd9829125ca4096e8ee5aa369668d6f861f2710c002e8fc598ab07e8ed1b7e2f086b3df7eb56e940009e53293826d2fe17df10ca3f4313733d00eb2642d6c309c1ac141ff0b1509458c6861cd09b,
  0x1d544dd653a54617eafc5f6bc21acf780057c4e00486d8657c4328ff0c63f4315ea6e7009d2a300d8fcafd5f2be77d2facbecafa7d39def00184c9cc3134e0e130a8d4676b1374bc4637792d4bf85f2ed1925a2be990b8806,
  0x12004121b0ac4f2681d222868100f419ecbfce1837645c237e2f0e58d1c4d72d4320d67bd2d160bf5ab74a5ecc800265fc354321a31d204734265c9887000b4965e04cb2211c9650bcc7d5c6072000b2d62604cb02ac9a005,
  0x1bf41b1f95f6be57cefa5f5749008005de6e6d51550382730e114dfbc558e71c0005baaf95528dc088061ba339788c5461a79768c81c2614b4582d626ebbc96a5fc350110c09cc31bd9305224b94812dd1dcb546d2cd1a800,
  0x121e730039cb21b0ecf163e392a2721a8d86e0dcf1e82d0271d441c550fa6b0f6aebde403502794021b32ea300d90df006232730e1461a86aa0d5559e86e419d2dbfd4f19716483ac34fdb41689d37a1b10d7b4de0032da30,
  0x18c24ef03a9f38a33e1ddfec7d8331de45ca699606611cbba3b2c659d1a0dcdb5fdc699c711c593ff8416e670d6d0a1461380d30f048a6d2fae610960e8c24ef06e0c53e7174ce27d37a89b3eaf4c88049b86906a02067c3b,
  0x119604d9b98965a5b80267287a9820fe07c9a00139a6e4da990cd0d21a17b46743ec94318cc8b932e2e1fe17e7e058c0026d4c2668c900387a5d1978184cc2206564703ce4904b342fb8ca2d9327308494c9bdc1d8df26e0a,
  0x18800031e60dd3233a1f26f136e6d0c46228aa80e9265100e44fec58254a58db654ca591b17651c9f8af41c3cbff886180ff8523c705607bfd9141de7ecfb9f33de7acf396b3c677cb99db3ae74ce7ad9461383970ff23823,
  0x1c0f7fb2283bcfd9f73e67bcf59e72d678cef9733b675ce99cf5b26439a4e033c420018f306e990009b5325ed19f104fec58254a58db654ca58bb15e2ac1f8481de7ecfb9f33de7acf396b3c677cb99db3ae70d6ca309c265,
  0x1c217f83463a88591532c4039801ce5c3f392a2729e11cbba3b2c659d1b7f738e23bf590756e9ed0271d441c550fa6b0f6aecff96f2028c886485491ae8aa7d2110e5ca9949c60774c107f268cf8838bb06651c8d93f15e0a,
  0x134d950e4a894b61bb29e1170e7af2ee8ecb19671568dc737f41a9a1c719c546443c47a335669dd0271d441c550fa6b0f6aebdf9ff2de40888535529d88cc8921a90773e28d39c1fc9a33e1d834c986db05634c7781e2c9ff,
  0x17e58a6f95f3be97d5d2402271112fd5f6d25abaf7900d41118039cd1ba72c6e41c
]

def certLeftp7 : ℕ := 0x1ad759eb1d5faa3536a4d41a874ae8ad11a0336e6bcd395b34666cc998b3065ecab7e2fc628c457a724629bf589f12df9c3b87b1161ec5f81b00628c4d892fbe23bd58770de15bcd7e6fb5e286c4d9551312664bc9aba44f08016e2d65a600e1aad35a0b2964ac52761ae5f1076e4d9daf1004c41143204120a0021d0098721b61a433bbe0e6d68013d07160d86643e34a140370006540f81519a28d38c1f3507b52a13883c0060e17d0ee19cf69182ca4107f12a000244990871084ed02a0441c0091824f49290d1f23956c9b92f1040109913680135a7301aa92072124231bc200200029f5818000b7171af50292e00881301d0686a80c4d49c4054c097e0203b2ac9611a26b4d496955aaa552aa0819047fc014033fb008995335ac2301a4040aa1522a133806
def certRightp7 : ℕ := 0x19bf5a6b2d61aa753ea5d47a8b4b68bd137933766ccd595f2ae67ccb98f30e5fcad892fce41bed88b24e06c018a313624c1588b11deac6180f14dfac4f896fc5f6c4587b0e6160cd7eafbde32007a002c3a80d01e19a3080b0d55b2584a800004a5849e92521a3e4729ad3526208a19027841b5a41db935e86d0e55540420b0d09a92f4b49b9320360760d53620473c401940018080199ab2c0069cabdb2907713d6b00032e0d07e8034c200834c4e00a418802970089b14c13525ea7a2d3928c019836ad35a0b2964ac540177c039382000e6d683a06ea4800a966b440c7eb60208e409b38d0d200802807000346bd8d23264cdcc06c2620149d3a433634d3c0018dab715f93b0d72f8fe9fb3f27dc020006aa0000432320441ce780051a009001332624beef998

def expandp7 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 1504 then sym :: acc else
      let shift := 11 * (sym - 1504)
      let a := (certLeftp7 >>> shift) &&& 2047
      let b := (certRightp7 >>> shift) &&& 2047
      expandp7 steps a (expandp7 steps b acc)

def unpackp7 : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | steps + 1, w, acc =>
    if w = 1 then acc
    else expandp7 6 (w &&& 2047) (unpackp7 steps (w >>> 11) acc)

def certTokensp7 : List ℕ :=
  List.foldr (unpackp7 64) [] packedp7

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsatp7 : ¬ FormulaSat formulap7 :=
  check_sound formulap7 ((List.range formulap7.length).map Nat.succ) certTokensp7 (by decide +kernel)

theorem lowerp7 : ∀ s, HasCircuitSize 4 fp7 s → 4 ≤ s :=
  size_of_unsat2 4 3 fp7 rowsp7 rowBoundp7 unsatp7

def fp5 (x : Fin 5 → Bool) : Bool := (4289382400 : ℕ).testBit (tableIndex x)

def permp5 : Fin 5 → Fin 5 := ![0, 1, 4, 2, 3]

def permutedp5 (x : Fin 5 → Bool) : Bool := fp5 (x ∘ permp5)

theorem depp5 : ∃ x : Fin 5 → Bool,
    permutedp5 (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ permutedp5 x :=
  ⟨wordInput 6, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp5_false : (fun y : Fin 4 → Bool => permutedp5 (Fin.snoc y false)) = fp6 := by
  funext y
  revert y
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp5_true : (fun y : Fin 4 → Bool => permutedp5 (Fin.snoc y true)) = fp7 := by
  funext y
  revert y
  decide +kernel

theorem lowerp5 (s : ℕ) (h : HasCircuitSize 5 fp5 s) : 6 ≤ s := by
  have rotated : HasCircuitSize 5 permutedp5 s :=
    Rename.relabel_size permp5 fp5 s h
  have nonconstant : ∀ b : Bool, ∃ y y' : Fin 4 → Bool,
      permutedp5 (Fin.snoc y b) ≠ permutedp5 (Fin.snoc y' b) := by
    intro b
    cases b
    · exact ⟨wordInput 7, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 6, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 4 permutedp5 s depp5 nonconstant rotated
  cases b
  · rw [eqp5_false] at reduced
    have := lowerp6 k reduced
    omega
  · rw [eqp5_true] at reduced
    have := lowerp7 k reduced
    omega

def fp2 (x : Fin 6 → Bool) : Bool := (18446650103860035584 : ℕ).testBit (tableIndex x)

def permp2 : Fin 6 → Fin 6 := ![0, 5, 1, 2, 3, 4]

def permutedp2 (x : Fin 6 → Bool) : Bool := fp2 (x ∘ permp2)

theorem depp2 : ∃ x : Fin 6 → Bool,
    permutedp2 (Function.update x (Fin.last 5) (!x (Fin.last 5))) ≠ permutedp2 x :=
  ⟨wordInput 11, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp2_false : (fun y : Fin 5 → Bool => permutedp2 (Fin.snoc y false)) = fp3 := by
  funext y
  revert y
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp2_true : (fun y : Fin 5 → Bool => permutedp2 (Fin.snoc y true)) = fp5 := by
  funext y
  revert y
  decide +kernel

theorem lowerp2 (s : ℕ) (h : HasCircuitSize 6 fp2 s) : 8 ≤ s := by
  have rotated : HasCircuitSize 6 permutedp2 s :=
    Rename.relabel_size permp2 fp2 s h
  have nonconstant : ∀ b : Bool, ∃ y y' : Fin 5 → Bool,
      permutedp2 (Fin.snoc y b) ≠ permutedp2 (Fin.snoc y' b) := by
    intro b
    cases b
    · exact ⟨wordInput 14, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 11, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 5 permutedp2 s depp2 nonconstant rotated
  cases b
  · rw [eqp2_false] at reduced
    have := lowerp3 k reduced
    omega
  · rw [eqp2_true] at reduced
    have := lowerp5 k reduced
    omega

def fp10 (x : Fin 4 → Bool) : Bool := (64640 : ℕ).testBit (tableIndex x)

def reorderp10 : Fin 4 → Fin 4 := ![0, 1, 3, 2]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem sameTablep10 : (fun x : Fin 4 → Bool => fp10 (x ∘ reorderp10)) = fp4 := by
  funext x
  revert x
  decide +kernel

theorem lowerp10 (s : ℕ) (h : HasCircuitSize 4 fp10 s) : 5 ≤ s := by
  have renamed := Rename.relabel_size reorderp10 fp10 s h
  rw [sameTablep10] at renamed
  exact lowerp4 s renamed

def fp9 (x : Fin 5 → Bool) : Bool := (4294623232 : ℕ).testBit (tableIndex x)

def permp9 : Fin 5 → Fin 5 := ![4, 0, 1, 2, 3]

def permutedp9 (x : Fin 5 → Bool) : Bool := fp9 (x ∘ permp9)

theorem depp9 : ∃ x : Fin 5 → Bool,
    permutedp9 (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ permutedp9 x :=
  ⟨wordInput 8, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp9_false : (fun y : Fin 4 → Bool => permutedp9 (Fin.snoc y false)) = fp10 := by
  funext y
  revert y
  decide +kernel

theorem lowerp9 (s : ℕ) (h : HasCircuitSize 5 fp9 s) : 6 ≤ s := by
  by_contra hsmall
  have enlarged : HasCircuitSize 5 fp9 5 :=
    widen h (by omega)
  have rotated : HasCircuitSize 5 permutedp9 5 :=
    Rename.relabel_size permp9 fp9 5 enlarged
  have nonconstant : ∃ y y' : Fin 4 → Bool,
      permutedp9 (Fin.snoc y false) ≠ permutedp9 (Fin.snoc y' false) :=
    ⟨wordInput 7, wordInput 0, by decide +kernel⟩
  have reduced := gate_elim 4 permutedp9 false 4
    depp9 nonconstant rotated
  rw [eqp9_false] at reduced
  have := lowerp10 4 reduced
  omega

def fp12 (x : Fin 4 → Bool) : Bool := (64128 : ℕ).testBit (tableIndex x)

def reorderp12 : Fin 4 → Fin 4 := ![1, 0, 3, 2]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem sameTablep12 : (fun x : Fin 4 → Bool => fp12 (x ∘ reorderp12)) = fp4 := by
  funext x
  revert x
  decide +kernel

theorem lowerp12 (s : ℕ) (h : HasCircuitSize 4 fp12 s) : 5 ≤ s := by
  have renamed := Rename.relabel_size reorderp12 fp12 s h
  rw [sameTablep12] at renamed
  exact lowerp4 s renamed

def fp11 (x : Fin 5 → Bool) : Bool := (4294625280 : ℕ).testBit (tableIndex x)

def permp11 : Fin 5 → Fin 5 := ![0, 1, 4, 2, 3]

def permutedp11 (x : Fin 5 → Bool) : Bool := fp11 (x ∘ permp11)

theorem depp11 : ∃ x : Fin 5 → Bool,
    permutedp11 (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ permutedp11 x :=
  ⟨wordInput 6, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp11_false : (fun y : Fin 4 → Bool => permutedp11 (Fin.snoc y false)) = fp12 := by
  funext y
  revert y
  decide +kernel

theorem lowerp11 (s : ℕ) (h : HasCircuitSize 5 fp11 s) : 6 ≤ s := by
  by_contra hsmall
  have enlarged : HasCircuitSize 5 fp11 5 :=
    widen h (by omega)
  have rotated : HasCircuitSize 5 permutedp11 5 :=
    Rename.relabel_size permp11 fp11 5 enlarged
  have nonconstant : ∃ y y' : Fin 4 → Bool,
      permutedp11 (Fin.snoc y false) ≠ permutedp11 (Fin.snoc y' false) :=
    ⟨wordInput 7, wordInput 0, by decide +kernel⟩
  have reduced := gate_elim 4 permutedp11 false 4
    depp11 nonconstant rotated
  rw [eqp11_false] at reduced
  have := lowerp12 4 reduced
  omega

def fp8 (x : Fin 6 → Bool) : Bool := (18446743854406172672 : ℕ).testBit (tableIndex x)

def permp8 : Fin 6 → Fin 6 := ![5, 0, 1, 2, 3, 4]

def permutedp8 (x : Fin 6 → Bool) : Bool := fp8 (x ∘ permp8)

theorem depp8 : ∃ x : Fin 6 → Bool,
    permutedp8 (Function.update x (Fin.last 5) (!x (Fin.last 5))) ≠ permutedp8 x :=
  ⟨wordInput 11, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp8_false : (fun y : Fin 5 → Bool => permutedp8 (Fin.snoc y false)) = fp9 := by
  funext y
  revert y
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp8_true : (fun y : Fin 5 → Bool => permutedp8 (Fin.snoc y true)) = fp11 := by
  funext y
  revert y
  decide +kernel

theorem lowerp8 (s : ℕ) (h : HasCircuitSize 6 fp8 s) : 8 ≤ s := by
  have rotated : HasCircuitSize 6 permutedp8 s :=
    Rename.relabel_size permp8 fp8 s h
  have nonconstant : ∀ b : Bool, ∃ y y' : Fin 5 → Bool,
      permutedp8 (Fin.snoc y b) ≠ permutedp8 (Fin.snoc y' b) := by
    intro b
    cases b
    · exact ⟨wordInput 14, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 11, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 5 permutedp8 s depp8 nonconstant rotated
  cases b
  · rw [eqp8_false] at reduced
    have := lowerp9 k reduced
    omega
  · rw [eqp8_true] at reduced
    have := lowerp11 k reduced
    omega

def fp1 (x : Fin 7 → Bool) : Bool := (340282366915656519592196410835673808896 : ℕ).testBit (tableIndex x)

def permp1 : Fin 7 → Fin 7 := ![6, 0, 1, 2, 3, 4, 5]

def permutedp1 (x : Fin 7 → Bool) : Bool := fp1 (x ∘ permp1)

theorem depp1 : ∃ x : Fin 7 → Bool,
    permutedp1 (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ permutedp1 x :=
  ⟨wordInput 34, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp1_false : (fun y : Fin 6 → Bool => permutedp1 (Fin.snoc y false)) = fp2 := by
  funext y
  revert y
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp1_true : (fun y : Fin 6 → Bool => permutedp1 (Fin.snoc y true)) = fp8 := by
  funext y
  revert y
  decide +kernel

theorem lowerp1 (s : ℕ) (h : HasCircuitSize 7 fp1 s) : 10 ≤ s := by
  have rotated : HasCircuitSize 7 permutedp1 s :=
    Rename.relabel_size permp1 fp1 s h
  have nonconstant : ∀ b : Bool, ∃ y y' : Fin 6 → Bool,
      permutedp1 (Fin.snoc y b) ≠ permutedp1 (Fin.snoc y' b) := by
    intro b
    cases b
    · exact ⟨wordInput 23, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 23, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 6 permutedp1 s depp1 nonconstant rotated
  cases b
  · rw [eqp1_false] at reduced
    have := lowerp2 k reduced
    omega
  · rw [eqp1_true] at reduced
    have := lowerp8 k reduced
    omega

def witness : Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [11, 4]⟩, ⟨.and, [3, 12]⟩, ⟨.or, [13, 6]⟩, ⟨.and, [5, 14]⟩, ⟨.or, [10, 15]⟩], 16⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fp1 10 := by
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [FanInTwo, witness]
  · decide +kernel
  · decide +kernel

end PEqualNP.Outside.V_meta_108714__k10

theorem PEqualNP.Outside.V_meta_108714__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366915656519592196410835673808896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366915656519592196410835673808896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_108714__k10.upper, PEqualNP.Outside.V_meta_108714__k10.lowerp1⟩
