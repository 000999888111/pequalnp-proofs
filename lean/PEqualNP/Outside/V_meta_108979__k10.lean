import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_108979__k10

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

def fp4 (x : Fin 4 → Bool) : Bool := (64640 : ℕ).testBit (tableIndex x)

def rowsp4 : List ℕ := [0, 3, 5, 6, 7, 9, 10, 12, 15]

theorem rowBoundp4 : ∀ r ∈ rowsp4, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp4] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap4 : List (List ℕ) := enc2 4 3 (rowFun 4 fp4) rowsp4

def packedp4 : List ℕ := [
  0x10a83fc298fd0a4d8cfdc1c3b37981a9d4bcb970005ac540a694683a6a910c1e10600840c1c9010703fc1b8fd06c000825e201a348018d101833c058cd01432c04800bc202101ab5402bd8ffaf5001778fe1fa3f07d8365e0,
  0x15437aef8df06477bc36dde88e01ce6adb396b68e4ad938eb62f7104882d5221a9b140a845928c0f6e5528b9b4c60ed8a38645997af5cbebd4adce7de95780003693988818ef41055b79747b1c91ea71c7a1c51e6da506901,
  0x14f2af915a5a3120195257a56d6b15b86a56130546cb95132dd404b54f72cd3d000bea018cc8c932e320ca8c7326319f5188be8025898033069683cdf300ea9ebdababe44d46013317e4c45f12f17ae1916139888e953aadc,
  0x11fa19db6213000a9550a9b20c4101ac4e0f4e1d14669c238435660bc1582733665c0d99331e62cbe96c34c4b15b80330a3a720226f6ac9bffaaeff0b5bfb98518b8c0ff7ed62dfad577d93c28c3b52f13b4bb4ee0e1554bf,
  0x13118830fe69d63b2330c4b7d713f32adc5437ef2f06dce9abf0ec3b2700170e671ce19bf57661896968c49375740195257a5526680319919265c6419518e64c635fed5b9af3565f7d713c2ade8202189b11f86d08287f868,
  0x1cf69cd37a69c50b1ccc00632ab14c9ac432e349fa9991a18880a8cb0263340cb2d330cbcd0df3c4f9eb3cb23bde9993262306232b1102e1a20a86682868274d9d9ca66e7040400000ea9d3c0c11a78855d3a44da00cc1805,
  0x1c68171b3a04bd03f4220ff098d7cf4b613e59f75929e530a588210006f1502335f3d20db192006c41501ce31d64a6d4b03420314c7319600c6556119358233b1782d7fc6eb170d10406646ee2d66069dfc1a83378b310e2b,
  0x1342d681f0d16aa33d9f9cd20c99228e3b72690a2d1545307c9b004c1fc0107e8446be7a6fa634d6d8e767c273d57931be82d69ab71b2c5cffacc81100c6aa5a2b8576c68001d2dbcbab68e4ad938eb62f71cfbd3ac94da69,
  0x167c335948d16a83f0021cd21a3fc264293e6d84f96498b690b24647c8ce451cc58296a5a2bdf4c69adb1cecfcfb91710e44d11a1f2063fc7da1affe02d6640b1a9008b08c1c60834c063e2a1425247819400e1958bc0cb2f,
  0x1297b3ed6e30c89a2343e40c7f8fb435ffc05acce6e3552f168f936009b9262da42c9191f23391473160a5a968a60d6275f4c69adb1caa42eea80b76cfcfb8c322688d0f9031fe3ed0d7ff016b3c6a4062c99865804c65622,
  0x120d09cf52978b59756b1c95aa71d6a1c55a640a2c1018b37d3145e606b13b0faa02dd882fee34c758e552177d17a2b38e70cdfabaf2e5cd13ad356e36cd7acc3383a8b65514c1f38b690a1410dc9191f233914737d35b458,
  0x152e52d49942ca1a0f5de0b8b6913486bad72b4726e8dcc7aac800378ba1aaf41010a83fc298fd0a58d1b6a1b6c68031d6395485def96b8d6e0ea2de16d5d7931be8cd01ab436e62cbf9312145a2a8a60f9c2821ae4b25e4a,
  0x11feb3c1a001cb17881bc5dd379431de9ac71b434be96d2ba52f2693d7baf168e4dd1b98f3a6af208400e3c5f5b472b29ad938eb62f71cfbd3ac8e66525b79756d5ee209150e490a8527cce38fb8467841de513aea7cb3649,
  0x1cfbac8821001f871630b541a18899f0cd6538bb16a72cb5964bbaa5426db433e52d37a8f516d1c6faf75e2d1d3bb2ce61c606a3f6300031a2d5067b3e19aca4e68fec5d8b53965acb25dd52a136da19c7e004206b52110fb,
  0x17f06a31d39449d174ae29b3f30ac891caca642952a138527c468b5519ecfce3acf38ab39b68686c01332c5e2ca5a6f24e50c77a6b1c6d08b69132aec5d758def9ebdd798196663dd1b98f3a6af3980d47fc625a77a07face,
  0x1da466067c645ac72b29ad538b186f40fd8c071e2f8ff8c40d000e58bc59481bc5dca1a0f5de0bd21aeb2e6b9c0d99331eab2007323180632e35cca8cc32632dfb9a07e26399701965003c66003c5d8b53965acb25dccc8dd,
  0x13378b310ed2cb2681fb0d765c064cb00632a331f898e65003f2bea7d35b4ef9d7bda4660c90cd8cd8bc078cb01cca4c73f019795f53e9ada634f10ed21a0338c9c655846500319358265c693f532ecb00ae9bd47b4ef9d7b,
  0x1c731712739513b9654b94bd55b4348695d2978f5ce65c0d7b164ea9d519ab2f8348dd1048283a4b78a5aac6d00c65c69195198fd4cbbf131ccb009b2801c32b17c6632719467c641a2080cc8dd66069dfc1a8cafa9f4d6d3,
  0x394d691c75a2715681008c6734899cb2250a8fc8348dc0ef28c6dc731712739513b967556d0c1399b5d6b9ccb81af62c9d53aa33565f8e117480c5306d8cb28c6d
]

def certLeftp4 : ℕ := 0xda3b2f666cad91b1b61ec1d5fafb58eaed4ba7733692d41a7b4a674cd1a6340e6cd23a3b3ce78ceda1341e80ce59ef3be75ce59b72f667cbf8e302602c7790f2165bc8d7cb0860acab9531e5fac4795b08e0bc1382327e4cc6f83f06e08c9d79702e24c718731362ac838f31061fbc189b125fec057ab19e2bc538970ee1bc3385efee12bd57bf0d618c2d80309dfbc057e2f060ec1981efb605c07806fe5f8bef7b2f3de35a2e7a339db00020d21a3a393179aa93945200965c5c4cc994aa0958a22306980900e4cc98ad65a4b3165ac912a274ae2ff56ca201bc56b5a0eed6d7b19a0b0e10d300e96c00452550a90c51898a233ebd8b815ec8e281722d45a0559591389952e24a4921acb10a528c4f09d87e4ac9551da32462a4962abf0da4ee5f25b0db1293206953a1b435cbe001126240005520155a2a3000b5d4ba8c4f377ed680439600557aae55b1061fc3b
def certRightp4 : ℕ := 0xbe5b3b66e69d93b1f626c2d81aff5aeb0d4da934f6a1d23a7f3369cd3399f41680d25a3f44e83cefa16f9681cfd9f33c676ce79bb36668cc194302e03c4791315641c778e2f060cc1782726e05caf91b0860acab95303e4ebc784707609c9f9331e626be57831be43c858f71463ac7189f12e1dbf580483e30c5589b1261cc358630b602bf187b0de19c2f8570a5f60db84af960fc1b822ff2c9c09808335f9bd57b4e65e48922e13483b004985c9b9100e414eda8d89e1a14906712b1454cb924cc9955b2a43151422544953aa5d462884ce9a14d200b5ab2c3390555c00556ab600632d9d2a9548626280031a75ec0480700a00d542724dd1212d9f93f67dc979fd26b19a3145c728ad0fe9353f67e4fb92f8c2e662cc5571ab4541a7e4f311d5a39a5064cdcf0025ac9fa23ab38904c6ef8043364d89dcbe87e715692cc57ea8d5790200e0d8e7907072d5591939

def expandp4 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 1504 then sym :: acc else
      let shift := 11 * (sym - 1504)
      let a := (certLeftp4 >>> shift) &&& 2047
      let b := (certRightp4 >>> shift) &&& 2047
      expandp4 steps a (expandp4 steps b acc)

def unpackp4 : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | steps + 1, w, acc =>
    if w = 1 then acc
    else expandp4 6 (w &&& 2047) (unpackp4 steps (w >>> 11) acc)

def certTokensp4 : List ℕ :=
  List.foldr (unpackp4 64) [] packedp4

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsatp4 : ¬ FormulaSat formulap4 :=
  check_sound formulap4 ((List.range formulap4.length).map Nat.succ) certTokensp4 (by decide +kernel)

theorem lowerp4 : ∀ s, HasCircuitSize 4 fp4 s → 4 ≤ s :=
  size_of_unsat2 4 3 fp4 rowsp4 rowBoundp4 unsatp4

def fp5 (x : Fin 4 → Bool) : Bool := (65248 : ℕ).testBit (tableIndex x)

def rowsp5 : List ℕ := [0, 3, 4, 5, 6, 8, 9, 10, 12, 15]

theorem rowBoundp5 : ∀ r ∈ rowsp5, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp5] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap5 : List (List ℕ) := enc2 4 3 (rowFun 4 fp5) rowsp5

def packedp5 : List ℕ := [
  0x1bcf994005ac53ca614b28d0750724691339d790881c921e71c871c521b78e0ec8b01a34af100c19e02c6680a196024005e1600808042016827fda0000bbc7f0fd1f83ec1b2f010b330018cb90a32a424c990800066a0447f,
  0x1b58c08352fb982b365cac996eb125aac0966afc005ee1084d0029331064c44112f1037b6f65ebbd40009c1360db77a4780739ac98e2b2238ec8ce4b24396c96f48ff0b040c341010a43f42836145cd9d2035f44b7a01aa08,
  0x1b5b2504a93200a4c44592f1157f2fde6abd7a8c9c1362681a64996fbf19a5374542bb7c962ea20d97dafaa91be8e5858b9113f7cef96a14007f836135922aee5dabc97aaf52d1b3518834032ef070bd65fabe57c99ebd301,
  0x18b65de2a15c3ed8099f1fd67f7dafeac5d447f83613992c014998b925e2949889dc03802ffe699277fb35debd424d89a06c271254029331724bc5293113b807005ffcd324c9ac91402c2036c8f272c1eff66bbd7a84ff136,
  0x152c4101bc9a9296b246c1d9160edafa99158a7c5f297146a304393891ee4d46b9953ee45425ed0d925cffb0626ec14e6b04bfd9ad5fe05ccd812faa91be8e5858b9113e4d24a93992d7cef96a13fc4d83649700580c34a6e,
  0x10783f41db5440f9c64d10564c732f211039243ce390e38a4360e48d5322b14f8be52e28d46087076d7dc9a8d732a7dc8a84bdb9c337e6ecd6aff02e660da4e64da2e6c01607f6090d0d9d201010a43f42835f44ba914f298,
  0x1c27791909c964071d8f9c563d79f5283a2072841e9000083f41d9056a840c1f0ff07984b5228c3980ee4fa02c2200cd68096bc9e46ba5a10a4da47ba55744e64dded8111ff086735b8bb15fe05be19cb0660907c4041e8ff,
  0x11980231100319e05468825cf2cace13333bb87c69e754d49893061e618648030ce0079e33b9971f632c0ee767f8791971d133785f3aa6d4ce9970ab2238801ce4b24396c96f3ea538d85191de91fec6880b1cd484087e03a,
  0x16cc8f738ca82072841dc9f20f8a311e6c53ea714ca96528a49462653992a512b5e0aa4131384bc4d895aea1cc49a914b294524994810379508b338a388584ce1492c07388f3629c5320e8e5ca7618338018cb61234f3a8d0,
  0x1c809b4f20cf61cff47de81cef9e30c619c7ce4140e3dc7987b1de3ac738e31b9351638d94a96cc6aa34ad6b089e995c3e30c5e9f62c974c5d83332e7dd4fa9963e2ccf79eb39138c521987f004c2984c7e85720219db022b,
  0x16c016321643cd29962715a518839aa83cc197f55fe82ccc8041d8ff956d48800041fad408283f2060f87f83cc240eb05a26392474e293784c49e1291f06a8fa1793b3992a72145a514e4c54a673a2cbc0ee418c0a71cc8bb,
  0x158f8b33de7ace516613b5f40240b23a6495cc74e400738ac6ef3ea53947181d10195a0ff0928d2b58ee27a65d0b7d1c88a026d25cff9724ca154826270a43f42835f4543fe55c582eba1341df257fa0b3329740240b22233,
  0x12003f81a9cc95e6e1f80e1328018ccb6b32eda19400ec4590066b74c7b87b1e6a9c778def0135163933446a8d0b80e2d97d39001d4ca2b38ac6068b9f19ee25b08571f989e56e14c95924e5925c9073493687ce19f753e86,
  0x1cf59cb2893706a3f658318389790929c96d1a072061ccef9db1ee1ec79aa71de34bf97ef42e038b65f7226505328af148d173e33dc4b610af7807e0043f6ce4fbb373faceb0a687ce19f753e86cd57b327e8bbc3a289b902,
  0x106a01034cb147d0bc9de418c0a71cc8bb4da791fe8fbd039e33be76c7b87b1e6a9c778d2fe5fbd0b80e2d97d5328ace64afc9194314939c04ce4fbb373face9b085720614f2535e0a04042235a085a1f4666ed0cb1f1667b,
  0x1d144087f64726f2cd931cc9477a47ecb0bcda0f451372043fb23900964c98e64a320989c33b6647b9063029c7322ed369e47fa3ef40e78cef9db1ee3cc7791b22629d583f6586abbeda133eeaacd57b345de1d144dc810fe,
  0x16667773c9991ef87dfd9de33785f3aa6a4c00165c4b3c8992081853c95941af222000a7d4be5126f95858e34c8b7d1c889fc197cef96a1cab297548049638d1c7e54ca78bd4c46131ea7d1eb670ce4025960ccf99ab27e8b,
  0x197601082847c4b8931ade88aa9b32b38c11f8fb22641d6396321e91d21a1337e6ecd77e7519022003f833a619740a86800319609c6781f19a0799a9eb65e76469e754da99d32e5761d8fcca8e1c4433af10250126f5f89ba,
  0x1d2ba45b20616be14f2ae87bcf9bf39ea6bf3a8c33903978e7c6800319ee247e00439a4d48286385a8e32ee368bea433cb9616787d354b84c32eb08de8d3195b4be3ec8990758e96d2ba4748684cdfa9f536a32003f833902,
  0x14c32f8fd403208cec1899400d88b2019bc2f9d53999832c3406700800a3325eb2139401ce69198468531ac554d8e3047a609718e1cba908bc61d4e237bd00ed229c964071d8f9c563cd9834611d31a5f1f03544590758e96,
  0x172ea422f18753929ce54ad39a4671cb8f4ea41423c234289c866c562d8a510e35c0964025de13c4d897126358aa9b1cf2a9c237a34c656d2ee3047e3ec83913216b12072f32c69bd35a6743de5cfb9cd6b2e8d4d9ab51867,
  0x1cf39771b45f52187dcb0b34d52e308e98bd195b4be3ec85907226b12072f130cbecb1a6f4d699d0f9bf53ea6d4797a569c7639a94e503a2032fc0319561664d850cc97a6647b8cf02a65c73bfb3bc345d0b2b384fcce1e38,
  0x18b05d7576acd61a709ae63cc598711eb22000e8e64c294784f22104c121848084bc4d8972eb5d4398931b2952d98d74a6acd57a72fb684d077cf3564fd1778c1bcc1bc4e8067b8a1fd2ec80cbf39a4d48286385a8e0e5ca7,
  0x120ac9b2ee26c48732615e806b30f1b635c5dab355e9c3f398b32628c47ac81d10098814c814b1c94990936486bc888e64c2ca187b54eaed59ac34e655d0f6b759100c8f30e5726596392081853c95941af222ce33070f6a9,
  0x41f1029598481d4c551a56b4a6acd5713d32e9cd0f6b703ea0d3fa0b334c795c99658e50ce28708184cc4c71d8e35e0a4d7025b5b0884026261ed53160baa952d9abb566b0d384d731e62cc388f5903a98b82430e25
]

def certLeftp5 : ℕ := 0x1a8b56ea8d3ba534968ed1b9f344e7ece79af3a66cccd99b3365fc579831665ec877e32ae57cb78070062ecb5926ffdf6ca592f18e0fbdd9371d634c197f722de6c097c711633bf97ef085f3c557c31061cc35863035e3c0983705de6c157fb04606be57e6fadf1be37bef29073f21b41cacf58f3011b8a917662cbba989732d65a38d0d060d00a235fc994e31672b8144b892306a990014ac50c5f4c780300c280001b410c23c4c0b392a61cb1a915249dd370680ced2979ac557e1ae5503920210c21213b5b2980780e3732940d8191da3ace41c91a75ee524a3944838002f45e4c8c0049c06ec0481dadaf60025f49850c7ed4ba854f8b71692764dab1d61a7d0d724834a7c5aeb325f5df001241342be5febb8020015f4be57c1cb39834645486
def certRightp5 : ℕ := 0x1abf57680d3d8df49e8fc679cf1c67fc5b9f30566d97d9a333e60c5981f2fe45c03802ffe15cb996321e29bc1966fc655bc193319610bd593b1ce4bbed7cf2360cc158ab1fe34c658c7055fec577c710e1dc378670b604c1f8381a5e7bcb81083e07bfb7e8335f70d77c2f349c96924a4e4985ae19db2a664d87ecfbc600120d49aa764da7f532c260d6001009fb3ee3fcfe9c7074e1c3403b8b4a614f0ca32c990010094b698531a6b26ca7549b978bf15e2aa6400480069ac7586af94b2f90083fc7eb5b5f064c668cb652014688cd332655963f45e8bcc0190538ed500219b00f2424506d0036b4022f96032615f57b0cf219cc392720b416538f71ab1d62c585867e40106759eb217f2ee92177dc32bf2772f88203639e41c1c80700000d91939

def expandp5 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 1504 then sym :: acc else
      let shift := 11 * (sym - 1504)
      let a := (certLeftp5 >>> shift) &&& 2047
      let b := (certRightp5 >>> shift) &&& 2047
      expandp5 steps a (expandp5 steps b acc)

def unpackp5 : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | steps + 1, w, acc =>
    if w = 1 then acc
    else expandp5 4 (w &&& 2047) (unpackp5 steps (w >>> 11) acc)

def certTokensp5 : List ℕ :=
  List.foldr (unpackp5 64) [] packedp5

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsatp5 : ¬ FormulaSat formulap5 :=
  check_sound formulap5 ((List.range formulap5.length).map Nat.succ) certTokensp5 (by decide +kernel)

theorem lowerp5 : ∀ s, HasCircuitSize 4 fp5 s → 4 ≤ s :=
  size_of_unsat2 4 3 fp5 rowsp5 rowBoundp5 unsatp5

def fp3 (x : Fin 5 → Bool) : Bool := (4293715968 : ℕ).testBit (tableIndex x)

def permp3 : Fin 5 → Fin 5 := ![0, 1, 4, 2, 3]

def permutedp3 (x : Fin 5 → Bool) : Bool := fp3 (x ∘ permp3)

theorem depp3 : ∃ x : Fin 5 → Bool,
    permutedp3 (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ permutedp3 x :=
  ⟨wordInput 5, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp3_false : (fun y : Fin 4 → Bool => permutedp3 (Fin.snoc y false)) = fp4 := by
  funext y
  revert y
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp3_true : (fun y : Fin 4 → Bool => permutedp3 (Fin.snoc y true)) = fp5 := by
  funext y
  revert y
  decide +kernel

theorem lowerp3 (s : ℕ) (h : HasCircuitSize 5 fp3 s) : 6 ≤ s := by
  have rotated : HasCircuitSize 5 permutedp3 s :=
    Rename.relabel_size permp3 fp3 s h
  have nonconstant : ∀ b : Bool, ∃ y y' : Fin 4 → Bool,
      permutedp3 (Fin.snoc y b) ≠ permutedp3 (Fin.snoc y' b) := by
    intro b
    cases b
    · exact ⟨wordInput 7, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 5, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 4 permutedp3 s depp3 nonconstant rotated
  cases b
  · rw [eqp3_false] at reduced
    have := lowerp4 k reduced
    omega
  · rw [eqp3_true] at reduced
    have := lowerp5 k reduced
    omega

def fp7 (x : Fin 4 → Bool) : Bool := (65512 : ℕ).testBit (tableIndex x)

def rowsp7 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 8, 15]

theorem rowBoundp7 : ∀ r ∈ rowsp7, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp7] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap7 : List (List ℕ) := enc2 4 4 (rowFun 4 fp7) rowsp7

def packedp7 : List ℕ := [
  0x134d34634223e8168153fd44703913a81440081314340714140313d3fe81234f8118100cf80f80e2b046c0005b23aa1ad0a56ab00b80d80c2af4472a74432a94442ab4452ad44680b1ae45480a0a580915721080815620d15520b154000212807,
  0x182e03d2ad82d2431777533ce82c82b82a82900082582824824681e81d0396b08272c40372b844e05782600082582413f6af00582382282182081f00034281e81d03d6ae81ca7c8158192cb55517d0392b354e168818813817143408141404812,
  0x1a8224d30e03d81f34319f27c8471e52791e32771e22751e12731e084684532c195844a81a8083fa7f51712f00083c59c57e56927e23e2111436b3005beaa7d83613f6af03d6ae0396b083583483381124883283103a1426b140683024400982f,
  0x100582313f855a7c8158192e70392e884a81700056936034281d6ba43c8548531af4478521aca850a42af6b942584f84e84d2b11f027d19fa845b257e278a831ac3436b707414081407313d07213b07100081d84a84900e10900d10700c412251,
  0x180c2b344980d8522aea8c0a41af6cd004867866c3e807bed85f32d12685e8541ad6ab1af0d1bec859a8780980a5d05b23c93aa1b00a20a56c919624685719424319324119223f19100032d2485686bf05944e2c8844a81beb81234a3161436be,
  0x12a920088a2a71f41a30d48894cc38c888887a92a918820a56c909f35b88188087f87ebef879a8e2138778768758748735b85b2a8d1ac6d103787243129c87187010b45700032da8d10e86e86d01110901741525841726100086c10e86b86a00b,
  0x103c6d455189b6b183583483381131424824083103a1426d626ca8226800051c41800800689a00582e82d14105189982b82a89889789600034982881d82489589426c89389284600326886e891890a931aa88d6cd2ad2442af6b988c2ab21788b,
  0x1c3e32d07689f845844841a818a1a7f81253551e36134a81e0068a084829686132d07689fa95a7f1426d681689aa9481781043003689e00945781253551e51c36134f83483381120e00610b6d789d05c89c13d06414104a4512d24532db44a2b6,
  0x18a7c3fa97a8ebf0bed85284c8735be5bc5b8a8d5b26db6ce31316c31116554f2b38a400082824710e86b0050396da25341300f8a38728a28718708970080000372e686156919500729a00053536134224786f10e10a82400232c6d9004867866,
  0x1a8c1b00a56dd0fb34b21c2b046c0005ba4b70a51ad6dc005beaa7da9e6da89284686e32c6d910b6d70032688b6843a9d89513f6afa9c8a08168108b28b18b0a9b8ad8ac8ab1ac6d14cc38c8aa8898a9bf1a990a56c909f35b88151f14388087f,
  0x18c48c33538c281d8c10228c08938928bf8be84687986ebedbf28908bc71f8bb4cdaa0a8d1ab6de00820d12d20f12e21112f20b12c51624da8a807a9f85f30e0cd32d12685e8541ad6dcbeca8787f3ab8b80fd8788b780b4b636a80980a5ba3b2,
  0x117782e82f82d82982b82c82aaa2aa18a08168108c88ab8ad8af8b08b18ae8ac1ac88d6cd2af20e89a853bf01a78c78c610e1a310b0094578c589e8527525b953552051e51c4cd4bf4bbaa04aea8c20e1aa0a400610b6e081406cbea4562dc452,
  0x1a850a41ac6e26da89284686e32c6d98bf8cc8438cb8ca8c93602e88be83081684aa9724317782e82f82d810bf0bed82982b82c82a8ad8af8b08b18ae8ac00083c4bbaa04aea8d14210a8ce1ad6e18cd2738bf31717a8cc8438cb8ca8c9830243,
  0x11ac6e210b6e01ab6de5b86db4cc38c1a910eaa61a30d48aa8d48a9bf15b38d38d28d136d8818be51f143880bf4bf3a97878a96a9f2ad2392ab2222a72202a922c85284c8735c25be5bca8d0a46e300b2b34492af44780d8cf80c853852a8c1aa,
  0x13d327d1c38d681238237f34f34b2b01ac07006e5866e600924740bbeb1426e436112803d4733420cfa94aa80004cc4af0a51ad6e500582313f855a7c29da9e2e884a0003603431448241426e46e1aa28c184a8a08168108acaa78b0a9b8ad8ab,
  0x134a6be4530673452ae44804531727531b2873102588e241b0208e18e08df41c27e892845a958de842beb8bfa8452252051e38237f3792b01ac1438dd8dc0063196e800a8db84d84ea842b027a27884b1ac27c6e700a8da8d98d88d784d84e787,
  0x13808ed211a851430a53606eb00a8da8db8d98d88d784e84da842b01ac27c6ea8ec07c1758eb8ea8e98e88e78e631faaa8e45881cc80a38037734d30e07027d6e9328aa92f858a1d55811a727c6e727b1c02791bf2751bd2731bc5866e634e2da,
  0x134d6e930f03e4472a534219e57e6b359d1e68e427c6ea8f438711f3780dc80d8f38cf5686bf1ab12632c07552615251f1434642ec8461ad6e58458584bf3864b034f80e844aa5a8f843a8e84daaa842a808f28be23f8f18f08ef8ee87483c382,
  0x184600729a8fd32c21110a0086ed004866c3e32d07689f3606eb846845844807a81bed23f8f18f08ef8ee87483c3823808ed211a850a51436ec8fc0c2aad1770bc8f9bf53138f634b2c944e05a31e28f31627341a8f56e88928bf3180604502d1,
  0x180a4b44b19028ed27d86fbf681d10e10a0a503d0096f02c944e05790182d4492ae34a1c25863133441a75802f800037f37927daaf13c03d06b6ef0aa48531d1768ff8eb8ea8e98e88e78e631f0003803773198fe07006e5896ee004c3e807aae,
  0x14b4ab437727d211bf610a0a50086f28ec0c5173ab3ab2908907000ab437c32d8fe9068ec098173ab3ab248130cbf56ef1419059042d134d1cc5896ee31828041d0288f4858ab18e487f41901e9033780dc8f38788728cf80baaa8718701ab472,
  0x119e57e2ef480098911bf8bf090c00083c37c37732c31527d8fe14210d03c06b6f52e6a9e2bc56919555017300036134832c3158242476f491300d10700c412251a8224d912911910c408e4ab590a90912632c6edaaaa8084651712f80a71e4cc,
  0x1ab248130cbf56f503d6f0ab141901e87287132d6d08708e4ab590a9094720086f2879aaa813aae80a83c4cc4b44b1ab48ed27da8dbf61420a510a6f600923f4032414042434058ca1408144b613b4b413d4b52476f43491ba58530b3606e4342,
  0x1a8e879aae85284c8735c25bea8d5bc6f98cd25100324c912911910c408e4ab590a90912691400945741300e43003610a6f651712fa97aaaa9f80a83c4cc4b44b1ab48eda8dbf61420a527d6f8296a8a00729a0005354310089148ec098173ab3,
  0x15be30f2b31ac09e0a46fe8499189179166f732d12684685f1aa88d44891527d6f81436ec37e21d3761f13812293832345ba6dd5b26c939524a2ad2391ad6e5bec38723f4b53624b034f80e8098580a46e32a922c2ab2222a7220abcabba8f807,
  0x113020b12c000abe00f87210f01010b00e10900d10700c00091d40b843beb84281203c91c4b513c89d4b413f4b68fd24614414010d14270240424091b4058ca84281224623e03c91a91910eaa61a30d41ab0ce8a9bf1a99abdbf3a8e1af449852,
  0x1a8787f87aac1ac092492303310e84903110903010702f00010c9223e07863d77533cd17a00681717707c17907ebf800034230e47b71004892182f82b82c82d82a920828aaf0397098cd25100324cabeabf00800691e12d20c80812e21112f213,
  0x148030e8e58e4ac580a37d34817617293193027d7202838f2862879005273a9f92f92e92d8c58fd31b31600892c0048df92bac492aac36da10f87692992882831b31924710c03900810a71d814855a7c815827709000ac223e81d03a0369266e5,
  0x11c927d1cb95094f48594e94d72294cadbada948ad9ad8943c00940bffbfead5c42ad1ad0925acface9360009341761700a19300394b872322838132094093facd93dc41bf98d7ac64850ab9259360a59353e60004b8934933039179722096932,
  0x172900a84d27d4268d98d780aa83070179727008c032113f710c71d92c95731717a8a38cc8298a2860ade8cb8b08af8ad9568ae5562d88acabfaa04ae4524502479558ce34f725233954addaccc43383329ace95395200048695193334e724847,
  0x1ad9ad8962c008adc08a91ae6bf3c41ac6ae5c07c0693495d1410a193003917672b0a9ae2ad0943acf93f9409364b972534e729c05bfec04c430a593595c45245027d2782479559338ce17772a0b231b1884867245572d795b93417793303934e,
  0x12479559678ce27d72e228940acd93cc4238131c92593faef936aee967aed72aaec96517672badb949ad9944962c008adbff8a8aebc09c42ae8c07c0693495d14196403906d72c54c84f27d72434f7254b872394f96317494d72794cadbada948,
  0x172c9628adc05acdbf3c41c0ac07ace96f9551419640391707305391728ec0b21790b4af096c96b954add93cc42ae531b188ace5572d795200096a96914196703934e72f23338332595495395234f725c05addaa3c04c43923aed75395c452450,
  0x172e27c5381790ac8ac8aaaf638131baf33034850a697917073097847b7108a38a2977897962c079268b0942a9baf5a92ae0bfec04c43a96976c063769759749735391729725371790ab1770a9ad0acf936971970af44b972534e72f27d72eaf3,
  0x1b06b05ae7c0daebb02ae9c02c0cae5a96ace95b97dc0b30f736228940acdaffad3afec01381320ace93fafd000484951933afcafb70891297bafaaf907eabaaf800057e37634227627217a170af74610708e630397900037a27406e06a171733,
  0x1b118398ccb10ade956aef8375542cb83898600034d985c0b03c03700834f738008860b0fb0e10c71121114820d14698442228bb0d30f24cabf31f31998321298237d720b0cb0b83bb0aa7ea7d34e724afcb099328e4b0817707d978948b07973,
  0x1c0fb13c0db18bf3affad3afec11bedb11a7e956ace4508c3985c0b03c03700834d739008c032113f710c6ce89298392c992c10176720b0897898eb16b07b15c0f98298ab13c0d98193eb12bef3492b8affad3c0e98998882680b3536df901bed,
  0x1b1cc12c1184a807925a94995aaeace71f928985c0b03700800573b3f7879860c038fd008995008c032113f710c6ce89298399298eb1a989988b1945706a99489c4532d58cc5542cb92c556188c1099391196e48672434f7388e4b08978b16b07,
  0x18d69498f65811a797357f19eb06b219418ae8598adc08a9197e8a8b03b18abbc09b20ad3c0caaab1fa96923956968abf985b1e06a73c0228938c0c1091197148473534d7398b33606ba5686bf32c2988e4b08978b16b07c0f8adc13a99b1dbf3,
  0x1aef96fb1e27d741233954addb1cc12c01383325ace953952aee96734e74021298237d720b0cb0b83b83834e72403db26b25afc48799794e8ec0bb98eb1a9889893532dd55b18eb24ac373b922b2330f736b08b229968e4af717173394b5831b0,
  0x1b2999a999998b1598298ab03981b18b273492b8c15c1498982680bad13536df901b11beaacea7d83527c1ad97c06b03734d74221298237d30a981ac5349b0bb2503d2dbb108ac838aed34e74006a73c9738b0859b28b03aebb27b1cc12c01a96,
  0x187a989c15c14b1980b9a0925987ace83883527c1ad97c03706b74506c13e81c06b13b06a1450700009009a000a99f99db2b8fc0b9b29ad199880a27c27827499e17007006b38774300ab2a966af90bd2791b62771b51750960713351730b999b,
  0x1c169a417406a00617074a74694994b8d6b2f9479968dec1627c17417006a07074900a966965af9727b08b2299684daaab2d37827ca8317417006a070746727ac71787432791c82751c69719a1970af4afd34d74207133599b998b1a882b1db2c,
  0x19469449479ab84f99694f9789aa27741a9a99a8b3574a9a5c00b34ad6b33b1dabbc09b32b31c0cb30aaeb1fade956ace06b74598691d9a693497c03734f74c8e630397897697947b07980a37a37606a9a5708afa912af946590faf88e5070749,
  0x1995c00957bff31a1d2b3693ec1984fc18c0e9b69ab27741ab3fac699694faaeb1f06b324978976956ace963b3e91d9b537696a9b403717574d35f9815b92123492b9b3d9b35851b7b3cb3b9b2c179ae92ab38b3799592c9579ad9ac3171c1b36,
  0x114296403700617074f00a99fb2b8fc5391407444562dc8c88d45c323e387743b18c18c0eac6ae5ace9a62782721ad99e93114296406b03727474e35f9815b92123492b9b3d9b35851b7b3cb3b9b2c179ae92ab38b3792c3171c19ad9acad9944,
  0x134f7458d409f37f5c323e38732d06a74b942886b1887cb41c1ac01ace48b0b84860af0009a41ad9740371717508ec41d17341627474e1790b496d2791d1b4296c9b706a74a96bc00954bffaddaa3ad5b32b31c0cae5952c0637634e27c1ad174,
  0x196703727d754708840912afa97baf907e910ab8af800037634217a06b07175232c96c07074f06a74a17574d96b95495234f74c17175027d741973941b458b7884b44888b03addbf3b41c1ac01840ace71f928b1e9b8744b434562dc1790b48c8,
  0x194d0b4b4a9bb71eafb74faf02791d1b4296c9b796b95495234f74517175027d754071752973b49b48b03addae9c1ab47ac1ad1ac09b80a595eb1eb4691b402241401901b258acaed03d2dbb1024518683898634e7402499ba9b995c24623e955,
  0x1944ad984f99694f97827741ab3fb099a8b35756973859ad7b06b44b4eb4db1dc3faffafeb32ac9ac6c1bb468d59b892391d9b5b1e27c75700abf9178006b4cb4b749b4a9bb71eafb74aad19a580a38337e9a39a406a1747569bc417275416172,
  0x1b4fbefaffafeb32c11c1bb468d59b8923952abfb1e34e758b0b8b2b0aa7e8898375b92128acb3d8aa5851b7af6b3c381320b3b5891c99b231927913b4899b19bd9b0b399ae92ab38b3799592c957bed31a1d29ac3171c19adb3671f3e59b69ab,
  0x1b3cb3b9b29aeb384850a931927913b4899b19bd9b0b3992ab3792c995aaeb5199099198f99397bb5091196e94a94c48632997f945b169968e4af79495811a78d657f19e9538f627c7579739a596b8adb458ae941b069548a8b44883b4eb4db1d,
  0x12431ad90013a09e06a03c27d76100581381813d3ff81290013a03c24176091b402241401901839a9483781234634224624423e90013a03c03734d75b0009beb51992b50abf48b47a42200417775a212b3d982ac5b0cb0b03db26b25afc481097,
  0x1b5017672094a94cae297f98e945b16996af7b4258a1d557f19e8d68f698c9829819a53496d498b9438adb45a9b941b0698a940b48a92b53ae7b03b18c3fb1cb52b4080cac1aaa921c1c989afd92313f40255117093f988968abf35234f34c246,
  0x18deb56a96aceabf97509e14276400abf9178b55b4cb4b762ad19a5b4a9bbc169a406a71f76341b17494d42417741f27800aada8d694c94bad8b5494699684daaac1627c27a17006a07076200086a98310b49f10d702841b5199198f9929bf97b,
  0x19a8b3574a10b49f10d70221387787692976327d76113c81440298c982b0c6d4551170242009241760af4b19afd9a034d75b03d2dbb102451868389869739a5b469b834e7588adb45a9b9418b7b48a92b53888b03acdabbc09939acaad480cac1,
  0x18153fd44703913a9c640313f40013d3fe23e7649c48ad8a8b0387aac1b11ace9249c503d91e84581f84003c7058a18123429c43ee20a0088e09c321114820d1468df9c2b0dac4b379573141b73181c99ac9adb369c19509abb2f9c0996978980,
  0x137876998c9cc8d694c94b93eb02947b1694693cafeacbb47b59ac6c1e71f9cbc1d37e27c93417893110c8dc06a03900537a76a6ce9ac9adb2f9968de9c080a9c827c1708dd8dc06a00537876940314081440013d3fe13b3fd81381214203c9c7,
  0x154f2b38af4b3353b5f37a76a16f51a17151b1790a394c8d6b5e8b798cb5d9ccaeba90ad5afeacbb47b59ac6c1ec1fb5a00034b27c93413f10c8dc03900506a76b1b627800a9c19a99a893227b1af17708f3126ce3111658a48ae4b134a5b41fd,
  0x19de9ddaf02791d199997096c99a9a19b706a76b943b62b619ccaddb602b19da9d99d89d79d69d59d49d39d29d19d09cfc1d34b93413f10c8dc03900527c76c1b627800a9c19aa9a81748ec08627b1a6949ad89419ce3106ce9cd31316c3446da,
  0x18b7b5db5a34a6af10b8946d58f2b66c229e28929be922b23bed9e18a38b69568438b55502bd9438b2b62b619e0b63c2193cafeacbb47ac1aaab568a582624318c24118bc20abf55b54a23e9df8ce13f76d94d42517742027a9bc1b52751c6b42,
  0x19dd1750969de998b689990003873839e98fe10c9e800492b8df9e741e28741c27e4186d58f2b66c229e295792230f251abeabf31f31b3193152128dd0069e60048df92b41c27e41e2879bf9939119de9ddaf099997096caf3316b678e427c76c,
  0x19309eb42693dbf984d8d780a0709ea1b62789bc4179c184d48109580a37d27c27a84b93017377217f8cb45105d92183b4522d8557186b6aaaf13e03924577084902c10902b10701b41f28a41926f008b69983992bed9939bf31409797b91196d,
  0x12085b735393e87c93cb4093b937938c0137a3049c5aef4b20e65821b1c2334777751a90182d82a0389f09ef9ee9ed55513d4fea961415378123613538c234417816f27c7761d19b64870ae16e0069719ddae25891c88e59ea17741f80a9ec172,
  0x119f4ae0d0c2334377c21eb5daebc4837e3169c5aefb5ab67c2334b77a13e87951c6d592f92e92d89e10a71d8cc8cb8c9009778ade5562d8bed96171f9288c28289f110c03914177902c10a86d01b10902b41f28a41926f00031b3158dd009778,
  0x13782fbc205801a89cdc2334577f1723157799779268959c7aa28c184a9c434777734377c34b77a27c7768ae4b134ab6fb6e8b25b41fd9f7b6db6c93ebf4b02c48a963782fac2047c0819241789f316f77d9f234193e87ac483762f29c5aef57e,
  0x18c8b6e9f6b72c26ac19a0860c25b519229c791c956b758a3abf31531093414013ab7403c54a7827798b697789592634777734577f34b77a9c7aa28c1b6fb6e8b2b73b72b71c2487884a80b9c4c1c9c534377c9689249f39f81fd9ce93e87bc48,
  0x141425c31b77800870830e15d54a78282d31116582a8a48978c18c8b6e9f6b72c26ac1841b1fa9691c956b75000344315934140b7403c7831808cb31927e9bd1088498946d5b66c221070119e241525889245105d9be9219e113f76d9f98978c1,
  0x19ebb6fb6e9438b296b9f7b6d9dc9f49db9e093ebf4c19c41b78b77ad1860c25c1f9a693417216e93031778800a84db3f80a27c27a27827617578707691489f0099fd7058125354313619fc0369fbb7686700010e9fa01310a91301292b41e289,
  0x18938c0892a808fd31b31686c10c00200878929342203200873a10c7838b68958ae4b134a5b41fd8af9e13782fb4b33539f95801a1b5f9a027200a37a303b432754149791708ff78727b1c18d61770a1b548b7b5db5a34a2c555217aaa2aa19fc,
  0x119d97817707d9ab97fb7c3414ae0d03422a1aa2aa19fc8abaa79438ac96b9f7b7b9f59db9f493ebf4a8fc45b7880bad1860c25b799f816f77dc1f41a2779ffabf31693499e1729f300978c4149fe9ea8e517741d80a17417216e07027578b022,
  0x19f49ccb80c24aeac45b78b77ad1b7fa80b11b7e922753c1d934172b7417478f00a84db7d99d80a27c27827407017778e51b13e81c50f27600a94994483b9414522d89cea009cd31b778344783ab189e10a913021107020b4327578b9eb9fe27b,
  0x12619cd31316c3446da54f2b38af4b3353b5f37a30397913f76d8f287910b0229e5b648c09e28929be9e19f99a0b431708ec78e54b15d91e00978c27578b31778816f77d8979c78b39f89ebaa19969fc9e88abaa79438acb82b81a01b7b9f59db,
  0x199794e78f8b39f89eb84a9969fc9e88abaa79438acb82b81a01b7b9f59db9f49ccb80c2493bc02b85b84b83ac6aaaaaeb1fa96c1f922924172b7424779050f92183b4522d8a0027600a31b28727b1a69498e29448e09411090179ce3106ce417,
  0x1adcb750009dfa0205089813e77055117124491b18c24118bb6e9f9b882dc9a0b878b3b6f8b2b73b72b71c24ac184ab56a96b750002469df142791b6900977831a1d29be9e19f99a03141b73181c914154c27a9bc41ab3f9c19a88978c1b86487,
  0x16d5880c223141b79e2b882dc8b39a084a27a7729c19f89fc996b6f06b30989298cb739cc2754162734154810959bec2887daea172790922b78c45b89a8080b8de956c1ca02753c1d31f1ad140070008793786b78aae8a11427918ab9f787f878,
  0x12933422a1b799ff0087939e19f9897a9c9fc8ab0372dc8c8943b82b81a019f6b61b63aa5c2993bc02b85b84b83af2b7fc25c1fa0214106dabf9df4567943534b20e6b5f37a3045821af3462b354e16c3126ce9ac9449419ce9cd34478310b894,
  0x1af378831627741b023a0300873a10c79017353917153816f53714074491c03d2e48c89433942495d03889f69dbb80b2cc459fab77c1ec1fa024567940009df27c79577227541627341527b19d9abb7c3419f89961727909e810d0324ae0d0423,
  0x179700696d9719dd9de1770c4b68999498336af377c3422a1b882b844d05114074491c03d2e48c84567949438b2394249b625d03889f6b619cc9e0b80c24a03c459fab77c1eb7eb79c20a0227c7959ffabf9df0097960069711770c4970498336,
  0x10af48131148b33548732cb1539424996b93e938b7a9cca01b4093b5d03889dcc2a87dc11ac007079709eb57a0c7809969e89439db27c795995956a0200979698cb82a019dcb63c242ab9d89d79d6a0ba0aa099d4a08a07a06a05a049cfc1d9df,
  0x1a1a85ea198541a310bc2c4bea16a15a14b8c3435b21f2881a118d0c29a0da8ec2b32d17a99ea0e0a407137779e44993e2af44780d2a74432a94442ab4452ad44680c8520a4a0d0c5914b78aaeafa97b9118fa49933e17909a8b28f91730b0171,
  0x171e7a01730b01710af87aa8ec2b17a99ea1f4867a19090cdc2db90b8f87a0a479e3762f5a8e914a1d80bb7891ea10bedb8a17a99ea0ea1f71e7a03e0a1e7863d7b0e17a00698417707cbf800030e178a1d76e004a1ca1b29cb8ea809838918bc,
  0x1a1f1747a42f5859a1d97e30f6fe0a08d1376b96a111afa227a238332c4867a18f948b335abdb95c2b8fea1f3877a370884030e0cd85e85f854c2db90b94ac1b8fa0c80a3870710a57a2007c2db90b8f0a479e3762f547b07816e006b93b92a20,
  0x17a43877a387aa8ec2b178a1f17a7a676e004a1ca1b29c9fa983bedb978bc89185e8908541a310bc2c4cca23a16a15a14b8c3435b21f2881a11aa5c29a0d853ac1a0c80a3863770a47a57a097b1768fc0b999b48a33496d4867a13877a30008fe,
  0x12aea241a20a40a17aa10b9f509ea1234b4b00d40003b73ac0a40a2a27391622390a26ba3a20ba2ba1a25ba0b9f629394b9eb9d3aa3457863e10a23d97ba3dd1b0007beca0cc49a244af7a7afb70885e30e0cd854becb8f80e0a47a53762f5b35,
  0x1a27a310a53460a3a30a2fa2ea2da2ca2ba2aa293906233914af7a7a26ba3a21a20ba2ba12b13eba25ba0b9f1af3ecb9eb9d7863d7a0cc4907117b7ab00b2ad4372a92002a71f42ab21780ca2888a88b853886ba4ae7a0c8523b23ae3ac2b22b0,
  0x192d92f9fb21114820d1468df92bb0dac492a002789aae8fd31931686ca3831b7ad76e004a1ca1b29c9fa983bedb978918bc85e890854c2cb73b72b71c241b1a379d3a369cf3e6a0ca351a217907109f7aca34ba6ba5b8c7aa2af3e92b33ed853,
  0x1929a3d7a780e0003b73aa1ae0080a57b64740a479d7bba363ec0000711af7b503f144005822821820823000142a3cba8ba7b23aae30f24c92b91d8fd31a21020e10a00341f7b1008a3b92f92d92e86051c6d5b0e419a3a316315008006a39008,
  0x192592d92e92fa1ea9f922bac8c589ea41a4096700810b7b970884030e15d95624685715cc3154a2a2b8829dba997ab7ca3f8d17ac9c7a3c8428a591c7533e603d4711787a6a270a57b6abd87bb95a11b8b17b7ab1af7b5000008a3e0cd91e007,
  0x175a998b1a4bf11ab24b3710b7b9bf2bf1b70a98aeaa1d878b77ae591ebafbae92271f8bbc32a4200697199bb2997099894398b94098a4b91044bf11a31927ab241770979de86299900527398c8bd9828874b50eeb2cabb89a878b669eaaf2879,
  0x1a46a4527c8471c984d9c7b86b11adb94981791cb098125865825809ec34231a3183152789f303c1757bc75b24518683b986838bb0b8781381791c8128c2ac203c2467bb7ada1a8bc8a98aab96af638332438131b48799794e8fc0b999bb29177,
  0x14b910431927a52114620ca4bbb402b41f7b1a3bbb3b378d694c94badaa39b54946ad89a59ab96b8bd8b788fad788e859954ae7885886a9197eaa4bf3b599eaaf2c1bc33a42bac4bb10fb8a31e31ac323157bd779926b882d4a002467bbbb1a47,
  0x1b4fbefbb8af2977915bb7c33bac96144d051b8a35327ca8323e1ab172931a43a4e1417c119f27c6ea2b11f0925a0c8125b257e178a4d779926b882d4a002467bba48a49a47a46a459509b627c7624850a9a4cb2b8ff7bcbb6bb53436b79ebaf4,
  0x19c49a534b21c8b73472069423451fb94180f859c13bf3b59c34915b11bbabaca42b8ac3227c7c2008c17bb992a9c2b37a39a1a8918a98895bf2315b921034f2d33492b8a9e54c1748ec4209c0ad7a428b7a11a0dbf20a5346888887a92b538a8,
  0x1c323157c72738c589300031686c8dd0057c40228938c08929bea198d4922b23bf230f0cec058d0bf3ac1bbba8085eabfa441781709335c27c32dcbb09a01417c1adb94935223c5c223f38633048a0ba9c7932962177420b08a3c9c0b54946ad8,
  0x181c3ff240009899a9da4f89534872017775a98e988b199a0a1dbb091abb69ea91ea3c925a94bed9c4817922a3e9688fd38737dac227d1729319f30080042467c8008c1792a31a7bdb24bb9bbca390057c4bf2bf187eaea878adcc3392271f8bb,
  0x155189b7c8386a537c30057c488e88f8bd962bb5a47a4d94ca4594aa469469abb5ead89a5996a4288337ca52a510ee3157c727c7c2c0fb13ba4b28b03c19b95a11b77c1bbafbaca3510ca500081ab7c900820d47920f47b21147f20ba4ac3513a,
  0x121147f20ba4ac35994bb081813d3ff91a240009247172a9d895a559c1bb6bb5a47a4da45a4627c7629469ab9479449669eabf09a59967873d3a1eaae06b309976bbf4810970005b237e37d37aa54177a383147ca30e481097ac51767203496d4,
  0x1bc206d2fb00041e415383378177008bc18192d30392a9a49a469b6944aa9324a4c31b282ac347820ca5847f20f47b8e220ba4ac3545306344804099481813d3ff93d91a966bc0b2ab309c7c1cc33bbf9b5378a57a56a4e2417cb47920c80847b,
  0x1aae92a8fd21020e86b008003bc484828286a99399198f486329bc3aa932595334f2d3a9e2a9a46bc18e28e1106c35448040aecbc0b2a84daf1bbaa80bbf4530639b537e9a3a57a56a4e13b7cd8cd25800328298f99347d2f996c90b8debbb840,
  0x131b315246a6086b00841e7d1174248009a9d00024681ebc7146b0da5fa5e8e08dfac49bfae293f34d7bba499b6a4cbc4a39211a5da5ca5b8cd7c4a45a4793d965b2abc6ae8c33c10bc294798d946b22bc59a3344a59a5710ca4e06d7cf008c17,
  0x117751b262a5e52228724285777099189947f3028985821b18973466d4896a55a48a4999a9a19b7af32faa4647c086bc13102588e110691302b93d91abc7965b2abc6b302417cb8929c7925a94962bed7533cda3cbbf817003282bc537d9a3342,
  0x110ca4e06d7d349120ea5814824285777052027eb3a921899898897896bb1a5593dbc791abcbbcabc98929c7b56a96003279a1ea9f9bfbbf97099a9a19b79bdbc8832a6013a109a4e06b7d227451e142990483314b6734a2c59b220d1379ae552,
  0x1899a7da4fb6a349aaf0377d57d18e210684949f9218998988978961097d2bc7a5599399a96caf37d313b7cd2417cb93d965b2abc6b30b11b87baf962817bbfa3cbc537d9a3a59a60a382467d47cfa4693dbcbbcabc9bbbbc2944bc59a3a59a57,
  0x189c13d06413b05c4532db4512d203c8197d5b6a34924224083114003a0381427d9008a3b51c6d592d92e92fa9f89e8fd315008bcc1658a4310258a46bc1a82282aecbc0b2a84dbbb840bc28e28e19b537831b2471770390081077d6063994839,
  0x12dbbb19939bf9b79a1b68af32f293d81357e7c0965bc6b2a9ea84da1e3422a47873d397ba3ca3e9760005b29ec9c8a54a60a3803d7dc2c044c053a5599aaf32f257e7c09ea92597634276503c7058125b237d37631527d278a830701437db005,
  0x103706b7df2a2b8829d00054a4468243437de15d84323f159842a1eb0e98424515cc3100030e54b7dd0a13167ad48331498f47d2f9b6734a2c899147f3025821b13462b65801a83442ad44f05844b04a44904314089d05c89c13d0644512d2453,
  0x184db11a1ea80817a3ebcc956b2f9479b537e9a3a5997d177a5603903600806d7e12d4a499b6a4ca00bc4a3bbb3b3798f991bc3aa97dfaecc36b30b11bafbaebcc956bc89a39f1a60a380377e0051a4f1407d5a55a499b799aa489a1bc827d81d,
  0x123fa657dc447a647dbbcc54b7dd3147ca91e96bbd2c37a62bcfb14bce88b859b13ba4b28bcdabdc3f93da8e966a11c3680bb30bb7bafbae1ab7c997ba0ca3510ca500081777e22d8a00a499b6a4cbc4a3bbb3961ac36da926a47a45a46aecc36,
  0x1c1ba3c968b8aa24176a56a5007027d7e5779897bd3926b6aac29f1831a5603a0367e40a69fe96d9de97096e96c999bc88fe176a662b3a4758330254e16c47e08f312261a822799bf9bd41601710886d7d6993b68af37e1b887e02467d43437de,
  0x1787a679b93cd81734329da3ca0c9a6a24142a500377e60511407d5a4f0367e431489b7bb895a46a47a45b2f947bb1b86b099c7348720932962b08a4db229ab9969a5a6696bbd2c37a62bcfb14bce88bb34a92b4ebd4b03aa4c19b94bb8a11af2,
  0x18a29568979779c79c4962b14bce88b80fb34a92b4ebd4b03a118a7c3fa0da8ec34915787a69a683ce14507045606d960bd59a6176a500700361417e77d534e23134c226141051a4f348210c37a62bcf88a88b885887a27b03aa4c19b94ac1915,
  0x1b05c08b04bcd96b881bd68a7c3fa26a8ea20a11af2b8a71f27ca24178176a507867e971834b21c3472063451fbbb680f915b13c0dbf3ac1a3cc1ca0c9a6900a500367527e854c932b08b229c09969a5a6696bbd2c374b9a6ba6a9097c9b238a3,
  0x109e0080a47eb7aa2b13eb2b31f22af1ee97ebcd7bba6ea30a6da6ca2ba2aa29390ba1b9f623391b9da26ba37867e9a20ba21793e6a25ba07527e81417e70377e627d7e5c49a2417610ca500701427eab55b4cb4b762b4a9a5a66c4788b8b7bd7,
  0x1623391ba2b9fa26ba0b9da20a25b9e7863e17ba3c6c49a6f7b68a787aa350a50086297ec37aa63b963837e3bd2bdcbdb90ba2806d2f2aa657e7c0859ae1b33a27881aa4c19b94bb8bdaaaa342765bbb8a11427ea1777e21ab7c9a3ea0ca3510c,
  0x1b2cc3aa77a76bdfbdebdd7e9b92a0dbe1be03b4a73a75a29a71a0f71f27c1a21780a47efbdfbdebdd7eaa270a53464af7a70717ab1af3ec867431038b921433e210e3c8a25b9e17a3d41b1a74a6ea30a2fa73a72a2aa29a71a0fa70390ba3ba1,
  0x1a78a793770701767f3006bf817b9d0a7817817647b7f2b55c40b939ea9bba2017ba05a04a78ab437c37707071f7f1b55c403811098f438711fab57b53760d18cfc2d4b53624b93744bf386a870a47ef27d3e71793e6b93b92a20a258e5be4c3b,
  0x14b44b34b14af2b31af7f629292231f0bc10d01e41826e31509890748130c00038637c17700906d7f56f732d6f1807957b501767f3aa92ee9faaae71f7f19ea8e5be4abfab437c37707047a7f40c21720068fbab2bf52ee47b7f29ea17ba05a04,
  0x13160a031208e31008548231247e30047c2f7af37f50088cd25100324c9125c323e1767f247a7f410f8769297f1af638110937e0fd5d12498f438711fb9638311490337a0e73780dc9ea0717b53760d1be4be0be5abe91d8124cc4be4ba4b84b7,
  0x19ea47a07da7671fa7b4709ff84da70c3bc3d87ac3c17700906b7f84720087ec1aa88d7f6c2d8094b53624b93744bb37d4bf3868584b636a4b23584b034fb90a70c3bb70c3fbe2812a7a6f9c0310c84902210901710701141b27841726641525d,
  0x1a03a0d9faa7a841a7697b9ffbe4c3b8a6b27c3c1770097f970210c77891a24715e8a2b887df314097bb6bb5993999a4d57f2f096cc47aa68591ab0ceae197e8a896b882bd609f3885d124939533693d4990c4c36966a11a03a0d9faa7aa96841,
  0x18bcb6d84171fa3dbdfbdebdd7ebbe8a76853be0c26c3aa7700810c7fbb69983b978bc891854c2c4bea16a15bdd7ebb89a8097b0097f9be8a76853be0c26c3aa77be7909125c2c9f74b8a14b8c3435b21f23762f147a07d99607147006b7f8a11,
  0x143129cb93842b7ca3f8d17fda212473e3447a643e2a20a11be88a5a76be9be7a70be0be5a7771f7fe1011a4007a179f488c9e0be8a76853be03b4a73a75a29a71a0f1aa1a209f7fd3c810f03871e73a43003710c7fba77be9b69983b97a9f891,
  0x141826e8973156f403729d3606e4246452a3c91ca038d703d47134f0b534d0ac34909aba99fa1787f2a9684148732c0087b748131197a485323787a7883c3839e93762ae1aa17610c0717ff85715cc3154a7de23fa65471ba91787f2b4b7ea867,
  0x11254ae0ceabcbe500032c30f0a41ab8027ff2af1ee0707eac4796baa6859bd6ae197ea11882be81438009ffbe7a76be971f7fe09f7fdbe1be0c3d87ac3c10c1aa8019fd70581200914380000492b8df41e28941c28031b188ad09e75572d7acf,
  0x109f7fd10c8011ab802a11a03a0da3c9faa7aa961438009ff841be7a76be971f7feaaabe1be0c3fc3c8046e43616f42464528d703d47134909aba9178006bf848131197a8e5a708fd37d37632c3152ae1aa17681d03a07180338709ea123424cd,
  0x13460a47a94af0c91a2804abd87bbe50008060511407d9a4fbb1836b860392a1c31b09348720b799c793227c762246452962b0827b19da4db229ab9a5996a669ea071803c4788b8b7bd7b052af1f996bc08b04ab131025cbd688241901e415014
]

def certLeftp7 : ℕ := 0xc46c44c38c2ec27c01c01bfcbfabf7befbeea90be6abcbe2bd9bcfbd0bc0bbdaaaa80badbaab9cb9ab98b91b8db8ab70b27aa5ac9aa4a96b60b6bb64abbb5bb5bb58b57a96a96afeaeab40b39b2eacbac9b04b1baf2b17b05ac9b03ac1b00af1ae9a92ae4ae3ae0accadfacaadcad7ad6aa3ad3ac1acbac9ac7ab9ab6a85aabaa4a8fa93a9aa96a8fa8aa80a88a7fa7e7fca7a7faa77a6fa70a31a0c8538818c6a32a13982a6180b940a6288a6fe91da27a3c98c940a63a289418827d799d99f84d9e97d0966a5a7ce94597b7cc965a3e48949e862a1ea1e9c39ea8a59629c49139c2860a48718841a3e00885e15b15a07e9b19afa33a148843922a33933cd2f43e03d362161f61d61b000a1a23387885329a9bb85b80e474860a17a12a10a0f8608199c795080c8079ea96b9f787f86095699f9f29dc93c15e9fa80b8649c50709f69f487f8a78c88ac9f59e006d8c29e69701c38809e59e393e98c9db87d2089473658d59230fc99692595e84291094888493898407d87e88788290d0703e585997e80c7559428865381ce93893a9a99a730e26813d9b092b28386a19d1748888829399378de9469a39a28a617699c0b797e87a83a83728b9579458af93a92597c93e93793b98a2dc8d098f98d98b94288687e81383b9593c727a3499012d298094a97f8b785997e88187b80c06d93a93b10673500647094d97a7342288879408e68e592596d96895172d96687e87b93c92588893e92596095e3208858a89581878a792594b94994694494188493c93a93880c8e51812ce9238a693b9399378788d98da84d1b92798cd81180b8d591f7078a787f87d90f90d90e90c9060719028fb8f926e1ac9008418fa8f88e38de8e38d58b188a8d08a687c8b38c18b98408278b484a8ae88388287e8078a584381388e88588387c87a87886f86886386185c85a80e83f85084c84b84884284083d83983781a0717f73860001a27f03ab7bb3b03ad1ad7ee7ed0a33b33af4b51a803b7531457e303d14310e1030ed1420083ee20f51c00237e31521117710c1b93765c25b84b509e2b80087c00b220b1061d41cb1b11a81c31ab0a17ba2b310c0a07b71aa7b213e0007b00086287871ae1a51a74b83d93b63b43b33b03af3ad3ab6280077a92523df1aa4be0a53e83c70083df79f10d00910f11a1010ec4ba4b84b409e0a14543d400017079d7982af2b12b51797bb17b06f78729c79237f18725300603c7860047852e178038737e37536c06d5b324703d46403714338177577437d76f01d76e15115014f29018e35a0700950a637636d2af2ab2a92a72ad2b56287bb27f17b78775334a0db35b75309e0a537a76814176676513d26830e7620a928b0262773e41457537513253293830a11720083ef3f000414d1af1a62f241941809607b27c74b27c37837e31c74441e17441c41d0b830a30932d48500273a0050b20bb08f0a108633230321223e38311c1dd0662d424725273735f0f00a82f134323e09e3e42f508b2f57012f41ad0a173116f0a831b2470b10ae3242332471703e706b42041f0700b12a406603c0a500014200027d3f43f63f52533e314237a1d41111ad32041b17417909e1ab0811a13153163042fa2fb2282081fd3711cb00b00a44243f43e43d4404411077531ad06d00616e06d3f13f23f371f02a28271f0003467183e01ad71771100534a0007087067052437011a91091074316ea6f710907c00607b07a0790782ee0021ae1ab3393306f113d4500f338000514017517871e1730c10c00ba48b06c1c210a12a47414d24124324500037717717317116f47a06a06d3d742606b02a0110040263d610c0704234214244224251be3ea3834af0a009f3bf0070390051802cf40605f11c1a51a902245000034d6df27327a1480fa1040004b64b01af21e1721711702ed0f01110fc0e60db0d010612737137a3423b73b03d02aa15e2a13e26d82ed01d13b0652466d50502bd0012b96d44186ce0000ee1250e40d91af0ed0f70e035f36736635535434c34b00334513e3c43aa3a439e3993940083c610f0070007865d000445545620a6d010731010a6ce2aa2a60370360350342960002983cc4723e80cc0cb0ca0c91f238f24540713d0073dd7ba1a61a200a4533d87522726b410b00327b3f746f40b0093d23cb3ca40840940a71e06305f05d2d32ca00134f34a3462401440050570480402c42b22a92c534403905034903a03c03b03a0392a423e14213d13b4460374012a36ad03c13f3d17523426ac1f03464483de3e17866a120f69e
def certRightp7 : ℕ := 0xc30b1cc39c2fbfdbfdc02bfdbfbab8a98865a98be2be3b27943bd8bd1b2abbeb77bb2a44bab62bb9bb9985da18b8bb71aa493eb7a8d0b58b70000b65aa48d5b5caaa9ca925af1b40abbb41b3a000b1cb1bb13acbac9991b14afeb04b01969af2aeaae7961753ae1a8f95aacbac98b7888acdad4ad2accacaac8abaab7ab0aacaa5aa38bd887842a90a8b860a89a8683b008a0d17791d87a8de853a6fa70a31a34a33a14940a62a1198c9829425bea0c97e962943954982a6188aa2710b96599c9669b555199f9b531b98da3e58199f97b91310b9c29258a5a3b8789259c7a3ca4a9c3a1ea49036a1e840a43a3e2432413420089b08c6a3288562534262703a37675206e3a53a039f39a395a195bf87a87a32ca2185c85a1af9fa88ca1380b1ad99503891a9b693c8789fa98b98c93e8de8a59663779f693754a8079ea8658d510c9f79f59e08d08ab8b19f69f495100000096c5868be8799e49cc96b9dc8a65b69485bb9569c54b68788419c992500694788393b95730f8a788488890f97a27b8ad8a893806b85997e14127393c9399aa9a837d31551d9b19af52286230f9a785997e93893a84d9449a20008d096699d16f88787d2d283931f99594894293784097588193c93898b35393e99094898c8b78888d092598795a71f5209816af03d96394c9458b094188488287d93b97c93c9374b934c3ca00917690d0715bd8ad94306a80b8de96e9230004b893d93e87c87a84d8878a88e58c995f48488788395931a93e80b8d694a94794594288687b93b93993784d3195558d593e93c93a93880c8d88db80b58541c00292787892541351788188187e91090e90f90d90b9033940c28fa3141b01448608fb4998f78e506c8a58c888b87f8a787e89784a8ba8600368b58b38af8858a88a687981384484288f88688487d87b85320e86986486285d85b85885685100027600484384183e83a83881b3e40a53947ee0007533a43dd3b03a47ed7876283d93b73aa1030ed3e03d03e006b7687b24bb4b94b517720c20b13e13d26838134200824614234837823e21235f0a444c03c3434870083ee34e34c34734534b2b310c06b0001ab3430713e844721101d10b10c3dd3e10000070ed0ec7bb3453b73b03aa3a439e3993941a81a330e71e1ae38779d1ab00607175347b00073a31a31e1a51a737e37536c35a0032b27877981721af1ad4404414423c67743e13d73d632d2465c255730e17046f14310a43055a27d4cc4be4ba4b810c1f23150012ed6b46df38327917938106b10b00520f20d20b52631e4b41ad1731715be5bc44244143f43e43d4403de3c63e13d83d73e05b54b05b83e33ea76637e23f00509e14320f51c58427a31800341d00a1773d23d124758a58a0001ad55120e20b20d10821131331157f27527348147b00017137637a78658845727717827327517158448048a0b106c10d13a31a31e31331731148a47f37c3865c24bf58f14155627d0070035b84b548547b5b324714271f47a47e07124606f23e14203600617548400017516f48638227c1ad7530a127b2790a148703d4534473ea7171703e700020b20f20d00971f1ad5be58b4bb27d5882790a800617327516f27348358758347d58138037b3795bc5892b227c2b12ab2a92a72ad2af34d7172470a117417007020b20d20f10b10741e3ca3e334a1407870000a542313c00070630f4131430091410070360350342b032c00430e17617517317116f47a06a47400749948b06d05f05d37d38613e14200617a00000617116f17533933058702239507152340740840940a37f00607b07a0790782ee00217b17900241f41410610906f10e10a27727327927527b2777534be3433420033ba1ae03c0003185542454513520f710141a2d32ca34f03741b0035213173183e84b94b239437f31424524303d34834e34b34734534334c3604b84ba4af3b63b403b54d30f54b71f14346541900513f17231513f44c03803755001d10a00431432c3133110071a91a71a54b45bb4b75b74b35b54b10a00a351d3c83b33b03af3ad3ab2106283cc3cb3ca7ba71e10c10710920c00900431210c0052ac2a810d10b10910743100200521300971f1a91a71a51a33774cd00923f03b1aa1b10001a81a427a17827f78627446400400000a10d00903c24624910f00724124324575213b14113d45245003600034d34924623e14013f13d13b44f44b44955334600144d34a03c14113f13d13b44624014400503a03900113f03b2412a400514500034423f3434ae2b12b57bb0002b2008534

def expandp7 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 2055 then sym :: acc else
      let shift := 12 * (sym - 2055)
      let a := (certLeftp7 >>> shift) &&& 4095
      let b := (certRightp7 >>> shift) &&& 4095
      expandp7 steps a (expandp7 steps b acc)

def unpackp7 : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | steps + 1, w, acc =>
    if w = 1 then acc
    else expandp7 5 (w &&& 4095) (unpackp7 steps (w >>> 12) acc)

def certTokensp7 : List ℕ :=
  List.foldr (unpackp7 64) [] packedp7

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsatp7 : ¬ FormulaSat formulap7 :=
  check_sound formulap7 ((List.range formulap7.length).map Nat.succ) certTokensp7 (by decide +kernel)

theorem lowerp7 : ∀ s, HasCircuitSize 4 fp7 s → 5 ≤ s :=
  size_of_unsat2 4 4 fp7 rowsp7 rowBoundp7 unsatp7

def fp6 (x : Fin 5 → Bool) : Bool := (4294961152 : ℕ).testBit (tableIndex x)

def permp6 : Fin 5 → Fin 5 := ![0, 1, 2, 4, 3]

def permutedp6 (x : Fin 5 → Bool) : Bool := fp6 (x ∘ permp6)

theorem depp6 : ∃ x : Fin 5 → Bool,
    permutedp6 (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ permutedp6 x :=
  ⟨wordInput 3, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp6_true : (fun y : Fin 4 → Bool => permutedp6 (Fin.snoc y true)) = fp7 := by
  funext y
  revert y
  decide +kernel

theorem lowerp6 (s : ℕ) (h : HasCircuitSize 5 fp6 s) : 6 ≤ s := by
  by_contra hsmall
  have enlarged : HasCircuitSize 5 fp6 5 :=
    widen h (by omega)
  have rotated : HasCircuitSize 5 permutedp6 5 :=
    Rename.relabel_size permp6 fp6 5 enlarged
  have nonconstant : ∃ y y' : Fin 4 → Bool,
      permutedp6 (Fin.snoc y true) ≠ permutedp6 (Fin.snoc y' true) :=
    ⟨wordInput 3, wordInput 0, by decide +kernel⟩
  have reduced := gate_elim 4 permutedp6 true 4
    depp6 nonconstant rotated
  rw [eqp6_true] at reduced
  have := lowerp7 4 reduced
  omega

def fp2 (x : Fin 6 → Bool) : Bool := (18446742952668561408 : ℕ).testBit (tableIndex x)

def permp2 : Fin 6 → Fin 6 := ![5, 0, 1, 2, 3, 4]

def permutedp2 (x : Fin 6 → Bool) : Bool := fp2 (x ∘ permp2)

theorem depp2 : ∃ x : Fin 6 → Bool,
    permutedp2 (Function.update x (Fin.last 5) (!x (Fin.last 5))) ≠ permutedp2 x :=
  ⟨wordInput 16, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp2_false : (fun y : Fin 5 → Bool => permutedp2 (Fin.snoc y false)) = fp3 := by
  funext y
  revert y
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp2_true : (fun y : Fin 5 → Bool => permutedp2 (Fin.snoc y true)) = fp6 := by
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
    · exact ⟨wordInput 11, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 11, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 5 permutedp2 s depp2 nonconstant rotated
  cases b
  · rw [eqp2_false] at reduced
    have := lowerp3 k reduced
    omega
  · rw [eqp2_true] at reduced
    have := lowerp6 k reduced
    omega

def fp10 (x : Fin 4 → Bool) : Bool := (65216 : ℕ).testBit (tableIndex x)

def rowsp10 : List ℕ := [0, 3, 5, 6, 8, 9, 10, 12, 15]

theorem rowBoundp10 : ∀ r ∈ rowsp10, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp10] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap10 : List (List ℕ) := enc2 4 4 (rowFun 4 fp10) rowsp10

def packedp10 : List ℕ := [
  0x185fc3d4b985a859aec38faebc3c846ae81ab12584e5be32c2ae2acae72a61ac09e4cd6a984d04184cae644d2a98494522bd00055634f8488470396a400b846ae58438422af448841840ae483f0a583e15783d20f15620d15520b15400021283c,
  0x18722cb0392b314340a14140655d17e554169871af886eaf734c342246af62406ad46d2b11f086c86baf53aa1ad0a56ac0d185f86ac4083e1ab46c4ae86586438c4cd6a92ad2442a7241863aebc3fc3eaef5d086032c2ae1ac6aa00b2b344a841,
  0x187903caf913f45d13d45c87303c8762c514340bafb878af886eaf787734224624224003623e6af84d03aaf987303c8762aa5501610372cb14340914140513f40255d17d2406ad23f16e86f86e875af7afa2465576ae87403baf913d45c87303c,
  0x13fe44703988c14340814140413f40113d3ff23e6af24317024116f0372b95576ae24719532d1e588b27d1ba88a889888afe8858844ba35f883882afd87f86f2791e32731e00a56ac2771b52751b487e5c486059c58a56987dafc27e87a1ad6b0,
  0x11e12731e0b023602e7b012df46407345e06cb0024340324140287e59c56935a27e23e03c13f6b53fe89044703913a87940413f40113d3ff86f14340887e34288f42688b17845488e2b11f027d19faff5b257e2782762742721ac3436b12a403c,
  0x103900035434389689535f0a08576ac4bb0f000086089434e87a1ad6bb89340c24140924340a24540b14287907413d07213b0714652e713f6b5b012e9c4187e59c56936035a27e23e03c6b718d5632de24489319532d1e527a8921e32771e2275,
  0x115989e89c8913426b214340887e03c89d2a2b0400054a4468963436c315f24800924515c24315b24115a23f15900024654b6c203f14487903c13f03b13d03aaf900014289c40c24689b40924340a24540b87089a87e03c8992cdb0445805c447,
  0x1ae9846ae8c3eaef5d08601ac31a6dc1ee8a92ae46cb066ac1af0d1c4086a86b83e83f5d05b23c98a70a20a56db0378a643129c8a510b4581098a432d8a38a28a135f8a089fc3d882afd87f856854b05c421af44a84e5be31a2b31ac09e0a46cf,
  0x183f3768b600b2b344a8411ae8b50fa8b48b38a132c6aa2af20f0038b26dc8ad85eb09aed5c38b18b08af859aec6db863856b08c43846ae8c3eaef5d08608ae8a38a20061ac6dd00b2af4488418ad8acae48ab5b98aa6cf0a08576db863aebb07,
  0x145810a8c901e41e26e1078c88a431ab0b8c66e703110a8c502b42b28d4272841070258c452e1528c38c28c18c08bf8be8bd8bc326b0a2110086e603d8bb87300034230e23e8ba6e54130718b907816e8b84191734161714148b717942217741d,
  0x1b13b128d3b11b1089c8408998ceb038d18d00005c24bf0a51ad6fc00821112f20f12e20d12d20b12c51624db0f29832d1268a94cd38f86b855851b0e8ce83c8cdb0d009473b0c5bc4b90a51ab6fa0688bb45b2db87300035734232323e8ba6f6,
  0x18e2b0c4cd4c34c14beb176fe00821112f20f12e20d12d20b12c51624db0f29883cb0d8a900947332d1268e089f1af0fd1ad6fcc404cd38f86b855b108df8404be36a83e83f5c23ba2acae72a61b00a56fd005b168dc8db8da898895897b15b14,
  0x1c468e503d6f683d870c4588f86eb1b361b1aafab0b32370387905813d04184c13b0474572c444d2a98490003528488478eb00b8462b344a2af44884184e2acae72a60a48ea0048e910b02c8e88e7426282b198e58bf83d8a1c4432210f8e48e3,
  0x18ff5ca5c65c4b0b0a47054078f88788f7b218f42471878f38f2b1fb1ec47af888f86e89c87eb1aafa3221427048fe8fd03010702f8e742a28b8bfb198a18fc8fb32618e32c1958fa55b2c38f94560588f88f7b218f48f3b205622dd8f2b1fb1e,
  0x170702410e8fe02210902110702000010c90b24d8c390a909b2a70400528632370388f90788a906905887885888886b296fec3d8838844c6383904b28903b2790236d8568be901c7db24b238eaae886fb0d2ad2232a72202a922c2ab23884e752,
  0x1b3085f34e2bfb2f45305230f24db2e909840b2d1ad474911005286aff5c652b5225164ba4af3771b0b2c1430a500632270900a90e90d17845427d1ba88e2771b52751b4aff34f2b027a1ac58a70845427d1bab2b17990c88d34f31a2b01ac27b,
  0x135231b2b01ac17a92017870b04c31808e4512b791f34c1b017991e91d19a2751992791b6273198b34b3358830157e2ef484300c4991cc4a06d30d83f38238137727a14307003d58b70a00617707cb3417909ab33c49b3130d58a70827b707841,
  0x114370d00a27d42790e90d17870b3532c945605a31e927b360522771b52751b44522bf34f70858b70a909c4a03c92588d8ae3883873823813772b01ac14307000627a70c006b35177098b3392248730c06c92131358f1c227c45487e388387382,
  0x137727b1b01acc4c31b70fc7e9289018bf83d0096e7c448bc30fb0b31a70e1d427c4545921d317942627a70c3800e7841b3085f3572db1ab11045a0683227098d68d4b3886b8d3b058511ad474ae8911b375c652b8ae516388387377b2c0a5006,
  0x1006b35b3392248730c92d177421b2db307873ed0004ba38827b92c06a1af7114492b045485f27d19fb2f57f19c30fb3e70fb12c3f3422a41ad474c4d44637727bb0bc4c03d710006b34b33c49b3130d58a1b8177421b3085fb2d1ab0ef83f4ba,
  0x1b3f89889e8978d1b140004ba4af44631b0a503a1ad7141735572bcb3f89889e897b141ac70f31a70e30e71203d710b12c3f891c4d44692eb0bc4c27b71315db3f89e86c92f1af71106b2ef57f19cb2f0004ba4af44692e27b1b0c4c89630e712,
  0x131b7188799329312bf13d45c13f45d03c8762bc24315b24115a55617354a15e00034e31b31930f84703a03624771709891fb3348730cb3592200038838231b93006d716006b34177098b33c49b3130d00038237731b93092058b7151735572bc,
  0x16c224771789734219e34c1b03481a757e2ef5883015842f834f70893431808e91f91b17307a17107991a484300917b3171658b71591527c4548413800e737c0dc9141ae8a87141ab0ef8d4b384b434f86bb05c42c4e89cb3792e27ab2c9330a5,
  0x10b91729390af4933309231750b192248f32700038e938b4006d71a6e63270bc3230b33210aa48f32749333092292d93647b07c07146593500038e38a92e30e27a21106e0081777192bf45305114084d04144d2ae84c13b0474512b703c6c354b,
  0x15c6b0b5c471d6c386c8d192f1af47507000254b15d93693d47b93c71a1777192af1edb2f0096e730fb3e71827b71386bb23c4f891b415b21f283e44793bb3d38e938387377b0bb2c1420a517871c08017a00691b17307a17107991a00093793a,
  0x1376945b2c944b3e0ef8a9b060fb3530a348b31a1af475b4790eb4694093f17871c14370d38b23438f23f3761f15b26db4be36a38922938621dc405c26fdb1283e0a47052ab2382a922c8568beb45901b08af2b44b43b0d2ad2232a7220c505ca,
  0x100306b722c5132d4c711a4930b8957956955954953952b4a9508e794f8e44c36fe00094e94d2b3b17930b4994b94a003b4894907c00030e17894815d947b3f89f89e1ad0d089c34207e89994603d472b4789188e90eb467533e794093f83f4ae,
  0x1c5589c956b1bb56c54394961b55b4017216e14294a174725721b548a18e68e583dc448e38e20009624c14be94db53930b4994a1ab7240c016e8b80c3173c53b51000394386b4006d723c5295fb4eb48b4d95a00094eb4c3832b3b17b4094b0a1,
  0x100f9684122531078c88a430eb0b8c6727004967b4a4312968e7b0f29883cc448bf8bc32c3212110087260058f78f5b598ef14153913f51cb22b0290588a885888afe907b297244c63838845cb23e96696538f32d9644980c14930b848d0a6b03,
  0x1b5eb5d977b4097694a3547296b0b2b9669139758c3b5c8e632172631f1c132d1e588bb029654980c39748df8ab8b6c5697386a84f97288e8cb971970b20b4596f27741b27541a96e487096b5b96d96c36184896b1adb5a9690370081757288c9,
  0x183d92faf8b66c5597189c8838c0b1bb56b6596c984b5eb5d983b64b6306b00832072a2b898198097388c97297f97e14153848709316e72585697d960af2b628efb6184f95eb223772ee84095d09f36cb03c5793a89c97b97ab1bb56c54394979,
  0x1966b6a96448f0b048d0a714153a17272598c95b98bb698ef94498986ab22b68c55971c5789c88303b2beb5bb56b6596c32d2b3b5d97794cb6396934e72b6bb97334f2b938330a988b2b878987986b678f0354729b2e8ef8c2b2288f8bd93ec57,
  0x10058f513f06513b0638f198ec4790688ac57b296fe14153a904884b0298d966965b6a9644980c248f0b048d0a717272595b8b7b03c5589c95ab5bb56c543943612b327a27220eb5517894c99096938372c98f063b2198e8f190688a90488498d,
  0x1b7134e99799672cb2091c8ef06d723b22b70885b6fb6ec5988886a88ec4ec7f90744793b88d962b4cb6b96c961b5599597699499327a72e6b058b30b9669659649734980c248d0a748609587e5b25693bdb6b96c3822b327e1ad87a06b17372d,
  0x172b27a72e32c72632072a175728c4799d885b5f90788791c92f06d723b70b6fc5cc7f856900b78c5bb23ae8b77b76b6689cb3796299cb751769909930081aa72fc5a99ab7327c4ff45905db7206598e90690498db6a48f0ae16e72517372d84b,
  0x17310f19811ac6dd5bf9967228a0913b198e31aa72fb31723944b6fc5cc7f8568bfb45c80b44b7bc5d5d1249b3796299cb75990993008176730c5a99ab7327c4ff45905db7206598e90690498db6a48f0ae16e99ec5349933859c1e584bb7134e,
  0x1731c55903880b28c5fb08b2483d39524aae88ccb83c5027db7517799000806b7328fec60431b808c23217269a549933859c1e79071ac6dd97339524a9a4b7f9a3b7e9a19038abb7db6c8bfc5f855aeac5e84fc44c5027db0b17714294a008382,
  0x17348fec60431296b199a5b87b519ad06c9217329429acb869a917673039524a9a8948b70b6fc5c90309f388c7f8e58bf855aeac5e009727ae8b85b419a4007252c50b7599030e7331e79659079a792f32c7261ab0fab8431e927b360974869a6,
  0x19af4062414058f91408744b713d4b613b4b5247195b20b8c430037b8b01d41f26fb8a008734c4788fafe88588890792f31a70e1ab0ce30e733c55903b89b88b08b24b23ae8c41b4189cc50b750a1142735c7eb189289018bf8bc31b30f211008,
  0x19448df86a9a4b7f85eb90b09aed8abb8fc62b27902388856b45901c61aeac5e1b19b89b79b69b59b49b39b29b1b3d9b08c70a47378c903710bc604312978b3b1871f3e38bb92887390a888b291250005355164cd4ae23e945b2c8ba00832c736,
  0x1b15b14899b13b128d1b78af2b030a4737b92b42b91738c5295fb4eb4817709795b9bb95a48b314b3131658e9ba4542b11f03829b96cf9133522c88c39a84570598e63426e59488e3947b061273612ed46407632c7369038bf90991189a142735,
  0x194eb4c38331a2b3b1793094b0a100306b73c037b8bc6000010e9c0b3e0ef8a9b06738c404bb9bf8657371af739c3fc659bd71d5cb23e98d96638f11f38b1143891094c7386b13900b7883e84f0a46ff843ae5842c4d9b08c71af739c81895b93,
  0x19488c3b708e686a9c4b9ab578e3b6f971c67b6d98a87f5be6cf9a14af0cd30f70e09f35a8568e58bfb26c66c5e0096e79c0ae8b77b98b03b41b838a0c659c21ab31a73e40324289b40287087e246af603c9c1c5295fb4eb48177097b4d95a000,
  0x12829d4b9e4965931d43572d455f18587110b4a09d39d29c1ae62471728759989d1b9d3491a834e1b934d1b19d089994258a30e03d6e588f9a99cf3436b191f9ce9cd9cc16f0819cb9ca9bb9c99c89c79c6b9c57f2f206c92173c4cc1269a8b9b,
  0x19dd86f9ca9d88999dc87e58e38f9db31fb5eb6413e06d9d916e7422c355a17a8fa87089d8f945605887e9da2422409d91417410ad17ac52000178b499d89d733e9d69a79d500039538632d31f06e06a17773f23394f38b3294c310f48f0b2323,
  0x183f47a06d9e926141c01810a8c50124192583150d94b534aba237c2fa4800813190e44b93535bc20838030348408a0009912b31ab10e9e89e700516f7439399e69e5332ba15971dd5931d4ba045f9e29e1879741b678f58f08f19e09d0942b9f,
  0x18719f59d345905d9d29ea141058ba64572c49f2ba57429e03539ba91d9f19f09ef9ee7439bbba4b77af8ba389989d9ad9e99c5b5b47a9919ed9ec9eb1ab93713e9e809f03c00506d74649f10a8c548a8c18bc2461429e89ea2f357f1983766de,
  0x19bbba416f7439ad9e99c592d9f647b94973f8dfbac95ea03baba00baaba99fd41e26c8b49fc8b39c09fbc4ab00b188bfb4589daffba8ba731b96b1ab1789f706a03c0087480b117499e09e17109d16f09c48f32c48a31900038b386b409f617e,
  0x18df95095ea03a01a00baa9fdb848b48b3b77b768cb9fbc5fb5b48cb4cba731b2b32722111ab176bad17874a3879ff4cd1250a1342b8c4ae0ce9c030e727a063aab1710e9f7009749009ba6b679f29f5ba5a0505e13e7469e09d0942b9f9dd9d8,
  0x1bad27274c1968fa2451942431932411925696b759d1e635b0be3610c7493335baf7533e749933e03d472b4788e940b4693f83f39538f32d27217974b00514306114105f13fc6813b055a08a0703c7489e09d0942b9fba49dd9c592d9f606b31b,
  0x174c8df950a03a01baa9fd8b48b3b2d8cb9fb526a0aa0988dba8ba738331b96b1ab16ebad17674d0029d606b30996e487096174a0b74a9f617974b8dfbaca03babbaa9fd8b49fc9c08b3b2db189fb526a0aa0988dba8ba738331b96b1ab17616e,
  0x19e803c55a7518762c40372b845605845305100035234f896a0c009ba69859f29f59d38989d2899bafb030372ca14105fbb0af79da13e03c45874f061142874c6814105fbb0a07a080008ec3218ba74e00293606d74493a9f63766de179422272,
  0x1c659c21ab75300584ab219988f1b012c555a751a0c143a0f74e9e034e1b99d098b97c97494291c9a99d6071323b85b039ac9aa9d548c0aa9ab935a0eaff395389a0d32d32131f9e817775205d9d245874f9ea9c186f89d899ba6b1b3559da140,
  0x11a30ea1a71021a5101a15a1400096d1b09c21aa09f75674306c9d732306b30948c0a548709316e74d1777528df98a95ea03a13a00baaba99fd41e26c8b4b849fc004a12a117490a53624ba0ef0038b273e856c5fc86a1083d9c084f9a4c5d9bd,
  0x19cc9ad9c89c7000bb1b40a1d005b168dc8db8da898895897b15b14b13b12b78af2b0e89c8ceb038998d08d10005d13c91ad0a5759a1ca1ba1aa19a18865902756a161ab753856c82c659c2758007c3d882afda179911b09c21aaa160ed1a8007,
  0x1bb73869ebb91bb69d91777641cc59131d88a88496600048d3bdbb594a388763c7e9288bf90183d934c44946bb48bc376278272b0b93017707176100a9dc88e97496f96e83f38631fbb327427296917575d740b4d00048d937a1f0069bb9cdbb2,
  0x187a06b9d9389766062144005b21000142a27a2630abbcbbb2b8453a24879741b21b67b1f9e097c38876348c0aab8400492627090b8bfa23bba942bb99a9bb87618858808bd85483d9c084f86a9d6c4ac45970899971a0e9aa9ab9ac9d5b5b96d,
  0x134f2b8bc4453a24a2f741b67b1f88a4c0a2ea2d766bc3bc2177764b9d8879c48869c386ac4eb8f881bc1899b5bb65bb73863529ebb91bb603c767c6aa2a75d97dbbf84abbec698b6a1fb9fb0386a89907132395f97caff5b23b7a299daa28937,
  0x127b1b798c177097b4da34bca952bc90009ed38334e31ab5e06b76a4b5986321281424028b8b01d41f26f31a6e78c1b8a8bc55db0b14213b009769c7e9288bf90190983d8bbc4487390a8bc34223eb0b144a36c83b4dbac95abc698abc5989ba0,
  0x19429cf9aa9ab9ac9a9a3b92d9a894830f24d06b76a90131ba3aa39769bacbc698a93e8b6bc598983d86aba034f2b8c4ab0d9718f0bc498083f71e94d894388bb1355b53a38b6303700413b76b00ab461780068b78ce7533ce03b2bea35a37954,
  0x18eb31f767899a3688f8dfb609c48869c3888bceb8fbcdbcca10b26854c438e588a9bd84f83db0388409f36dbcb8ccb6106f2f48d0966b86a0e9ac83f71e3bd388376321b53a380a106c17776d0aa922a3b000388bb132193006d76c1b958a30e,
  0x153a98cb4dbc9bb88b994976d06d76c98a8fb9898fa34f7508f9140a3e76b899b67a368f08f188f88abd08848b7b98b03bcf966b5bb65a29a1e3528aab91bb603700438876e99630a989a2534f750942a3d9a991c8f113b76ba3c8ef48b0a08e6,
  0x1bb606c037004176771c5132ea335971db9e495745f06b9559d29539879c1b4a2471728e791393eb5483da3fc45899875b1b5573c398423eb91a40a2794a9d9004321770028b8b01d41f26f31a6e74252811078c88a43218a38a2a3f939539173,
  0x1a368ab93e8b688f8d385483d9c0afebd0b43b76b66b18b28bcf970000bd296dbb73893522b3c6cbb600406c772c6aa2abd3a441c932177097dbbf84a9d1bbec69b9fa1fb6289991ca369a88b688fbd0b85b03bcf93a000bd23b7a433522b3c6c,
  0x1af54863b7a46a2087a06d34e77623338b32994f5931d4a3200048e3bfbb50a106d356774c51332a335971dd0004923c3bb50a106d35a77304ea45bbec699cfb2e8f1a239e0bba94297cbb99a991ca3c48b0a0b869ac176771b9d31f7678998df,
  0x17769cf31ba3aa12a1172730f07d47b2f19429a99cb9ce9caa3ca3b9c69c9b9c06c77238876e8e631f767c46a3694488f8b6b45c6dc5988886a9c4885b6f83d882c629a0b6db77b03b41b8387f000bd2bd5bb7a42b55a410a487a77730e98abd4,
  0x157f2f2bd8341bd7000a46bd6a50208a4f380304a4e5881b10003b42b3bd6a4d1fda4c37c2fba4b5841a80003b02b3bd6a4a02f95342a28b8e93260bb8e74927733200a99e4a4910b4a045f06b99a9d29999c1a2624717287584a9d1452a48a47,
  0x1322784009a5a247187c6ebc40008ed322248af603913b78304ea459988f1000a57a56037780750889a3da158f7862b5984f8ef8408908ebb03a5189c97ba50bdab1bbd9a55a54b53a539e727d77e21e386316a0358e1c3a52a172b3bd6a5119f,
  0x10048e8b4a4262828e7b548e6a3f8e58fc8fb83d8fac449f3b678bc55a323bddb0b55d785187a5845b06513e84d06b45e2e156318e957955953b4a8e7b54a3f8fb8fab679f5005286a268be13b78383dbafc451439258eebdc244b0b14003c039,
  0x1a6089832176f0372b8bafba3b8a980b1bbdeb0b03c00913b787a5f02d42227742728a008b361728c28fc3211818faa5ac6e5562bdbc4453a24a5e2cf55d785322784bdfba57808bd93ea0c83d89d899249a5da5ca5b9b18eebdeb0b03c352786,
  0x193f83f38935527217978a75c95f95a91c9f60009dba0d17a176a6117878900a9a98b688e91f7873d49cc27d1c39ca1790a3a3c9bb9ce9cb9cdbb206f2f49c7b9c9c99c69c8000bb137635330f17a06d78828a42602d3227838a68759515562bd,
  0x126554a15e41d019c6f2aaa6431425c4190142469af406241405140a3e78730e25341300f8898a6a15951862a604582cf84f32176f898be3b98ba389d899b8a0372cb24517fb5bbe238b9ecbe1353b53a6203c00955c78b0acbe0b4788e940b46,
  0x106ca6807078d4b6b724b713b9312bdba52b9141407988878986b6755c78b8a6951a6032176faf8ba389989d3527869ae8a5b5bbe29dba0dbdeb53a6203c00978c31b91cbe8071be778906d78817978a8b6bd8341bd73422a1c708aa55416c318,
  0x10a56a22b324939533e9a732cb808c23210aabe007078d9bd176789be920b14020f13d20d13c840b2d8cdc44c5f83f71e38f9dba0d35321117800806c78e0008e69fbb8731a09748b31495a58e1c391c942b85b86a0e9ac9a983f8aea0d353177,
  0x19579559d4953951b2b8e98e7913b1931f1c100058e8ae9ed383321b6494b06da6827b79127d004b361b758a30ea1fa49b5c9879868c08bc55d529522a6d2aea6ca6ba6a32079041ea69a0e9ac88e9a983f27c27807017778f6ff843ae5842ae4,
  0x1a0388eb68a2683d27d77ec44a52b5b9f9beaa6da55a54353984b91a6fa2709f03900806d798415a699e995693a9cdbb29ceb7717778f9c89c983f27c27a278178174a6e3807972823221d259232948f0b017200695b48630ea354923325971db,
  0x190914287906d13fc6813b05545b2db45f2e4a0703c78686f83d213a5b9b18eebdeb0ba7178a90e83f389355a7091d9f19f09ef9ee4ff9d284c8498874b93535bc20838079727b7919e932079047b94978f9ca1790a3a3c9bb9c5beb9f58bfc5f,
  0x1a4bbf13482a945004744c04013a79800978c17778f9caa3c9c5beb898a038b7891037780a76a70bf0c71beea73bde979c6cbed03c79f53a17293953916f53887e27cb64a722ed46407691187e36132dbec270b0f2863230688be90b8bf31e059,
  0x178fa529aba7683f3ba353a281779e77a2c7290932d79bb2a7a0a729bba769ad06c7898dfbe9a03b2db41a70bf08c0c71beea73bde979c6c09f1767a1005b16bb04532c0a0803c79f86fc71beea73bde979c6c1409e71427a075abf2a4fa4ca4e,
  0x1a1309e777b45b77b0383d9a4c44b5ba7abd5bb72aeb5d9779f71aa7a545cb7245dbb0a08a79242240144a5603d7a447107000200878e06b31b06d7a2be81767a18df83da03b7aa70bf0b5b9f9beaa6da55a54a78c6c09f3207a33199adbf4070,
  0x19f19f09ef9ee4ff9d284c13b047849038a7e7a4b6755c1818874b93535bc20838079703778093d27b791a3c9e9a7247b9497a29bb9cabf8a7606c78ebec32c7268bfa3f3207a3bf4bf0a70950906a04905907bf788998abf6a02a7ca7bbf5a15,
  0x1745a3788c592329bfb48f0ae16e74dba941e26c8bf9e9a7293a9dcbfa8b49bb9ca8b3bf8beca709fb8df9509078e2bf731a0ee98aa03a01a76a7bbf5a15a138559ff84f9fe88eb688cb970b45a52b5b94dbf99f896b1ad1ab9f7a6a3537a691d,
  0x15224313b73952b31ab1779f7a610037a8776a7f07133e9cf9a7a3b9ca9449c5b9a85db799c48df882c629a08ab87f8d709f35a8a0913b9bb198e385b4bf0fb3537a6be98b7b41b83526a0aa09bd2bd5bb72111b09771abbad06d7a74f3a69246,
  0x1b5ba7abd52b3b911ab06c00809f7aa0fb9d0974bf4a7f91c9ff07133e9fe9a79fd9d59fc31e9279267a89129ab83f5358ae431992395a281ab9f706ca681777a90f19811ac6cf8a097187f863bbd9cf91391c85107133e84f9a7970b9b000535,
  0x1c5988894786abceb99c620a09027aa06d7a70097491aa7a5b450a575983d99d1ac758c87be9a10ae8b85b039a4c449bd84ebfc99b20c7ab789387a82a816fe1777a9856851b45a7084f83dbe9950bf7a1098abe3c5d0a5759bf6a7bbf5a80a13,
  0x14af0cd00087b31530e87a1ab7aea8592624c000516412a68bfe2578c300725b00525800051d419008a84c6aa2abd3a441c932110597d97abbf84aa0c998c69a1fb9f95f97c38876e8e6bb88b99497a9b01a83a0f6e588fb70bfd8e385b9c4c6d,
  0x19dea88a8727d1d4a37b62952bca95e95095d94f97aa32999bffa26875ae688e86f8999d1998affb4c3523483263152b327223ea38a869699d934f7b02a8a648fa9d344c041b720658f3af8899b1e98e87e348315af6a279d9bff0d988187f9a1,
  0x1c84a8aa16000bd9ae71b09c287a1aa7b6921309071323a1f48c7b3c0198ac00a13a0696d2b3b40a61a8999ec5349933e07092131bb35000395389b40a6148c7b373d13e00524718e13d06b5622dd8f29054c63835cb23e38f32e5971db88b96f,
  0x13772ee90b973b4386fba3b8393ac75a8c97244793bb3d486a8b178a6b06c06b7b90119534197aca903157aea8f9478e38834bfaec7b71aa7b6c3e856c3c90bae88c1c7484e71e8602b3a8b09e1ac7b81ee2ae46c8a986baf53aa1ab0a57b7007,
  0x187a0717ba7b0327290c083201c988b96fa88a8795295094fa32bffa84955418011c0797db9fa8f95f97c31f766b4e97abbf87584a9d1bbe8ef89088f8eb8df8888868878858ab8838818824bfaec3624ba0f19811ac7b88569a88b6b61863c80,
  0x17bb005bfba7297dc09b038d886c8d18d0b296fa5bd2075901c538130827246148408aa949bb48b31a38621d5c26fd2ab1eb2a91ea2ad2232a7220c40b388d54ae8658643438d25b21f284f3762f59668b79a497093a38932383f48dbd9945937,
  0x189603734f7bd004968c779098c18bba9710d02390a873000526a9635234223e144006a958643420a5474bd71ac7b8b613426e5bfe41300cc0790989ab2a7b9bbd3772eebb87baa89aeb8d2c85b7bb768c1b8393ac06c0aa1fc4da8b93706c48d,
  0x1c0f87e528526a9c48c422b4cb6ba46945b4087aa610060a17bfc83bacbc6bc5ba0bc4a45a7298c98bc0e8f134f7bdc46c0d888b03b6c88688788588a000a9b5164c14be96342294d3b7a46930b49b5a06b0061ad7be04ea458f1bbe0008ec142,
  0x1141a8cc0a007a9ea9db3da8b17606c1787c100c953a98a90009473c78c0a8a9b0c4af20d0a51ab7c07ab20d3f320b3f210a8c90231090121070114197ac3157aea8f9478e3b067be884966964bc38c185bc5cb35a9788393a97020f13397bb89,
  0x1af53aa34387a1ad7c3c81b93c09b0386c8d08d9c1092f8d6c12c408d3b1186b84fa8a97003d4720a1343a17991a46c1117987a0715b37c2c81b93c098d9c108d186cb297c0c404c3aa0a9f9bf8658647bf48d7bba89c8790bae8c4ea8ea91527,
  0x13aa20d1ab0a57c909a48731188998ac13a13b11ae809e7c484e71e2b3a8b1790711aa7c5007c84a8aa161ad7c334207e946bd87c2856854c76b9271eaa198317907109e7c4c81b93c098d9c108d18d6c128d3b11a8a84f0a1342b03970bd78d0,
  0x18e2a7ca14a7b09e7ca0a57c91aa7c589c143a0f472856943b8d8d28519c0942b43891b18c759a494190e2778e78c490cb3da8baa371fb7fb589a3b7eb57bceb8fb8ec5686aae8bcf97097b87f000446a461ab1799f707103a09e7ca7c086b000,
  0x100010eaa6aa57aea84418011c07a8f8e39478804afaa49027ccb1090b8c1970c74b0ca7a87d3b020d9f71ab7cd02fc149538b3a90a93a239c032611a8e48e2b18c75a7ca14a7b8bca7a3bd20d1ab09f7cc02fc149538b3a90a93a2332611a8e4,
  0x1bb594ac17c5a591aabaaa7bdc699cf31b26f41e01ca7f91caa99129719abc168a583f3bd8943522b39bc17714210eaa6b5a06c8960370097d1086a84a8fb879c79ad000c1538637c17706d7d07c1a1d8b7aa3c4dbb1a8b1767cf012108aa7011,
  0x186b87e3bf96d8a7983aad30abbcbbb7bdc17a7fbb88b907cbfe41300cc070097d106d7d09ab1767cfb9dc1952714188f8dfb60bf2886bd08abb89b7dc0fbcc1ac757b25c43c18ae8b76ba3b83c74c0ac4daac98309e0a17d3c5a99a97a0003bd,
  0x19c0c01b18c00c75c1b8bc5933c996d9edaa193009fa617d746527b1d23230b348f32c00059338b1770717d67d387faad8563beab2ab1ab0aaf9b8aaeb3daac983c1a2d645a0668f8895b168dbb048d78d986c89c8998d18d48d892fc40b03b13,
  0x1095172006918487311b35be0000a6d272b400717daa3e0638f198e8efa0cb22bdaa50a5106c7d75921d588a889b03a14a1589c87eab4bf9bea357aa11ad930ab306e27d7d8aa702f8e9c14424c1ca23a93bba3200a93260bbbb995fa34bb87d6,
  0x19c38faa4ca5a8f3a4bbdb3482a99f3bc444c04000055ac153b08ed2b327bbdda62ab813b7dd41a274a4454d2469af4062414058f9038ab7ab62d245805f96f17479eb77b0083f86dbb32729370700361417dc051a3d84a8f1998000a57142ab5,
  0x120d1aaa6b3157e105013e0058dd000847a274527e005b144874c6813b055000a56ab934aa4bba23482aa37c2fba645841a6a84a8f8fc8fa8f49859f5459a3e7ddbdf898b0089d87ec153b0b1a2b327b1adbed03603c7de7ac3151a6a8f9c68fc,
  0x1abd74fabc0087ac3157e1a5945f06b9cb9c6c6f2a944c0419d29f5c1886f8c1a26a37c74b1b5933baabb35598427e27c272aacc1da279e703c03913e7e202fc1432618ea92b9eaba27ec088fb93d27b1a600925daa5c78a918bc58456355d2ae,
  0x193d9f227b7de885c1fc1e38631596f96e17493951c9cd9c8c70bf145004916f51b13e7e29f5038a7e2c04527e0459a2f7dc9e9c18b77b03b1893aa37ab5c06a91a8cb5b5933ba991bde98427caaca41937ab3a6e13a7e300aba49c5387a82a81,
  0x1c1f9cc9cbc1e9c79c638675ac6f2a9bb244c0409cd9c8c70bf1038a7e2d245805c45004713a7e31417dca379e9c18b77ba393aab5c74c71bde98427caaca41937ab3a6e5937e42aa886a644b534ac20ba28b337c2fba93a8f5841a28fb8fca69,
  0x1ab5905bac90695e88a9e988999da7ca02bf6a00a1406c7b4c13c8693a850b43b2d8c1b83c1aaa3b37abf99ba6f0701767e77de03d2c8ab987ec15abba542b327b1adbed0363527e641ba88c211c783f38993716e06dabea447de96f885174006,
  0x1395a6d930006c227d8a7f9ab1767e7bac906a02bf6aa2c86c4f9a4c1aaa3b37abf99ba6f0707e8286c083201c99dd9d8a8f9bb31f1c1bf8387a82a81abd7e63231d327a8921d12751cf1417dcabea87ba15937e4c18c0652a14ba91a8c27d7d8,
  0x17cd0a57c91aa7ea20c7ab856b8db25ae9b92bfc1ae20a7ebc7290932d79bb2a7e8c22a1090798a95ea80a7ba13a00aa2c1aaa352213c855b11be9850b7b2139b39b2a9ea9db3daac9837eac729a5009be799ec53b3549933ebe0000535523431,
  0x19ab93583fc1596da2937c2b3a539949930371777ed7c920c73a5d124939512a1ae7eb20f3f720b3f5b8b02c8e88e9426289a6032311032110583eb13b78a8a8ce84f0a134209f3878cd8c19704ae0ce4cd1258e0a063aa32c30f0a20091ab7ec,
  0x1b6ec599c3bd01ac757bceb99bcdbcf87fc4eaad9a483fa9ba9caa8c7931f1b0c2407000609e7ee30a98abd4c23c1791c9d69d5abc0083ef1068c93f51093f020a7eb20f133b7f8ab8542ab4402a943f2a743e84f9a1a7f8c19129708d0ac0bcf,
  0x186f97bbda87ebe2a5730fa28ab3ab827d7f10018ebab5143a0f6f688fa51a50bdaa7fb039abaffbd9357a573232b3a62a6e1777f0c83bacbc6bc5ba0bc4a45a7298cb4dbc9c0e8f1c2388a4c0a2ea2d76691ca1d1777edc46944c0d8dfc269c4,
  0x131f30f984c1dac4ab87f4009a5ac6e45f9e29e1a5e74f9c19f4bdf038ab7ab62c8885c1fc1e386316b00ab958e1c187ec27abba5431fa28bed03627b7f353816e7e52767dc9e993aa70aff38935527c176a6e036ac13ac84f3ba77d840352702,
  0x145b2dbac9b03ab50397f4b5bc27c2935bc2831fac8ac7a4009fa6e1427f5740a4916f4f35911c6a699ce9c9c2a9ca9bba4eb9cbf18df450047a03a45a524582cfac655d18055a17a93d27b7f3ac127d7f19e993a88ea70ab5b5bc27c2935bc28,
  0x100609e7f97f0071be77f790598a88999d95e9068409a4c2babca7ca13c13a00a7db5bc15c7935532332030fc1106d00909f7f87f50717da9e993a8b7a70b5bc27c29c7a31fac8ac7a6f9e71767f747091187e009c2b05c13a7e08dca084532c0,
  0x19a4abcaadaffacba96aca959b6b8a7c2400900609e7fc7f888aaa2a1409e7f98c0abcb5b526a9caa8c7932332030f1b0c2400906d7fa0a19ada3b9448df85b9c485eb579c386abceb99bcdbcf87f8b79a4aad83fa9ba9caa8c7931f1b0c2406d,
  0x1c1ba7088ac01aa2c00a1409e7fc06d7fa1ab7ec32128130e253b8c3222890083ef41300c9d4424025953418acda5f3f510b3f21093f052714051c1319c0b2d8c1b8351712caffab4c799450a2acc9494719460707ee94485bc5c880b28bcf87f,
  0x1c0da50a4aa51a4d86fa7f3237f09ab83fa9ba96bd9bdca78a62a6e0061777ff0048e88e9426287424c1ca23bbabb93200a900328395f3220b2c019529c0c0091cc1b00052a5283c996d38b2b393010eaa609f92000606c7fe33691c4990c4c16,
  0x1a5610709fab803600534c80405c13a7e04532c0a08000a57144a56ace04713a84d4002409af1698499c19f324716c9f25552b3038ab7ab62c8c41ab9af734c321319a56036352801704a4aa50a51a4d87ebd9bdc3222b3a539e727d800908704,
  0x1954a87ba15931d2323287ad0acf9bbacc9889ad8ea878c2d243177241176a0355a2c64beabd801c2c950889a010a5374a15856c61af22ab4402a743e2a943fae898784024716caf8ab94c010797b9d45552b387ebef355321319315984a41b40,
  0x19c69c7c6f2aaa6493d9cd27b1af9c89c9c7034c804898c2cac127d800ab5bec9fc9e99539c093a8e9b77af8ba3ac0a70c2042427e318262b5b528521ac2c29361bde3223212b3ac7a4010c09fa6e0058056a48864b534aba237c2fa480082956,
  0x199510cc2e32180a17e8719d39d29c1ace34e2bb9869f54527e0459a3e78386f8cda978c0000bdcb0abdda5603924480827ec08000528424a68321807457aa98a500020c8a2aa6009806c6a8b8bd300a9ce13b783bdf885c1fc1e9cb9cc38675a,
  0x11d2b5ca03987a52986ac655c17fafb244808898c2cac127d800c2fb0f27c950a018d3b0ec418cbab5a70b5b52a5213bac29c7a984c1daa6c2e42580b8051ab10f3232879d4b9eaba8078b3b18906ac0a93b5b52a5285214c3ac2c29a55a57984,
  0x12754f327b4f62794f524674588c86fbfbb1b9ed38327e27c272178a569e8ab816f80d005bfba94a49b5c98798655c17f9bb9adbf4a76a5284aac64522bd86fafb98887ea7538934f979ac7a6ca6bad1ab824580c7409bba879adba1a498df593,
  0x11408104928719d39d29c19eaaf889dad2b1b24420fa5610910603c00524680f0821708b8bd300a9cb9c79c69c3a4c27b1af9cd4b4a652aa9c99c8c2aa64a4e9e98aab7793a55416c83f9913193152b3bb31ad93716eac4ab824780e4f427600a,
  0x11777ff90b8918cbac0c31ad5c32ab5b5bc30beec7a98420fa41c2e14281180eabe16f80d27d77a8aa55416c24680fc2031826200492628332280824580c898c2caa99e988ec41b1893aab5ac0c31ad3a70b5bc3038f9dbc7a98420fc1d106c2e,
  0x11428111ab10432180a1777ff06c7fe00980620d137907ac0c22a70be998a95ea1090b8b7c5d88988a906c34bf5a80a7bad2c33ad552213dc32b5b4c33c9bf9bea35b98420f20aa62419812750a5103d2e427c7f245e06d14081010702542580b,
  0x1bf5a13856c61b0585199dae8be38c18d097b71f3e4a173b031f3152b327ebb3272a62ab8247815097b69a1391cc1ba0696d31a2b3930ac4a61814779348702a4d898890a50a51854b0eb03ab589c97b87ebe2a5730fad7a539e7813c7232d79b,
  0x190b84fb77b76b66b18ad252213dc4d2b320f20a09f1ad8167f60083f414280d10a7ce107011419812ad2c358ea2ab4402a943f2a743ea94c211c6a72a69bfa9bbba4bf8c2da03a52ac655a17aa70a0490595088a0a537495e98aa02a7ca7da01,
  0x1815abe16f80dc369e9ace93aac11777f027d81306c81431b26f41e01d31425c107011c22ab51ab12530e253322289abcc2bb8c41300e0083f442702c10a7ce419812a04a02950a01a10a8099da70905906bf798a889a7ba7ca7dbf5c34c86be9,
  0x1968c778a98c186bb0c5235168941aba680a581902a9534262878e98b3424807ad8a238e2a9332210f8e41aa7561ad816a7bad2c33acfa7dacca14c879c0ae810f9b2a9ea9db3d1ae09f8171c19c5bf4a52ac6afb24473d13e84d4a09879ea247,
  0x107c9abc37c7b8b606f2f4c33ad5c328e33190e4947b5bad9c54bb13762b320f178bfa1ab81c1053202804250261088fe02c8e8426289323110008819ad2c35b8dc5684f9708c18ce856a971aa7d4b1387e5235169598949450060a581b8c900f,
  0x13436b11ad10735a1dd5963329c69c957f2f23561d45923299e0b9f9d0a049dd9c595892d4c711a4930bb06b32495795e95042b03095d94faa94c1104be848f0b24c310f10701632127ac2f41d2609718c3ad8a7f851a8f9a884f90b00526247b,
  0x181e22895d38932097a99a35570435a7733567744930bbbe848f0b295742b030108aa701632127ac2f41d260b0f26231908fad8a8fb879c8c1990b86fc7b88fc33ad5c329ad87eba8ada352afaad720f1adbfa06d81d1a834870434d1b1899c0d,
  0x19a452213dad49ab935aff4be963b65a29a1e20f94587a177820004c77ad8934bb494607092181ec46c0dad506d81d90bbd0b03c7bbcfad487eba8894ada3528482b320f1ad177b5a06e27d81f30aa25c0ec23c1797100096da46a20b6303706b,
  0x1c2d9c49a3c6db7ec59bd09a1b6dc67bcfc88bcbc4e97b89c87e2b327c99599038982400597f97e86f87e27c933a2716f82300f8a610f010968c38000adc004c77ad8bb493494607078f27d81f885afeb2981c944bd8adbaa485781bc7b912c55,
  0x1b0ec4e97b87e2b327c1ada861428251d2323287bca95094fa32bff9d4c20b9eaba807aa58b3ad8a8fa933201c988b96f1749ee82384abbe8759d190bc69a1fad2c33c358c1a9700727631f766b9fb62bc3a89bc29448ef89d8ea8eb8b6890c26,
  0x1b7f9a3b7e8889a18abb7d883c88c3797badc87ea28a8627c826c8395094fa329e3a04958a339e4bc4a45a72b4d95ac0e8f1c238ef89088a4c0a2ea2d82489cbc3a89bc29448ea8ebc26c2d9c49a3c6db7ec59bd09a1880c3ac39c0fbccc61c85,
  0x19448eac2d885b589c49a3b579c3b7e86a9a1bceb8f881bc1bccb8d8d2c85b0ec4e97b8d0adda861ad8286e589abfead4c35c888cbc370097f691171f3e3adcaffbb13421ae17614382712eacf5167adacc8cb90a71f3e389a9110097f6142825,
  0x1adda8682b1808fa8f98f3b1e8f0a3d8f18f78f2a5a5622ddb01829899b0089d87eb1ab0a03c82a0581408084572c4bdf000b1ab0abdd142039829c5132ea335971dd35b2e445e06d1407dfa07ac98eb03781e143827afe27c826888bc3a89bc2,
  0x111a9deb62950957b4e94f42b0304c11044c310f108aa701632127ac2f41d260bc3a1db0f26293ab70ad2ad8c33ad38e33190e400925394786a85bc358cdb188e01aa757b7f9a385eb7eb571ad828bcf8dfbf20a534fb6dc67c88bcbb2d97badc,
  0x19140a46ff900b7885184484584384284fbcbb2d7873ed0001761af82e71a92d93693a00038e38a92e17a17692017882d0591427df14106da0745f2e403c82a35a1dd9d09e03561d459632e97494296fa0496ea88a8795827b1c99df952bca4c7,
  0x118b240009c6e45f9e29e1a5e74f9c1bdf87089d87ebdc31f246a5603c03935283013d52381bad4acfa8aaccc8709f817850b0e8cd8cb83f1ae0a071e82f423a6990e94090d93f27d42717882d38f11f4c738638b1143760d13891098d686b8d5,
  0x1abd83089d898aceab9ac10717da9e927d81393a06c7b4ab5a7090590695e88a98a889a7ca7da00a14a13c139ffaad31e27627b3e62473e41433e388ec3bb0385630e252c861ab3e90063c8ae871e82f8409121af82e0a182b8ceadd176752831,
  0x1aebb78c85b0e8ce8cd935176832add1ae833a1ca1ba1aa19a188659027561ad3eb7528318568d2af21ab3e9ae871e82f84097b1af82e0a182badd1768321c69dda699d8abe16f82313b9312bd9889ca9bb878b9c243177241176bf455a2c64be,
  0x142628910d01e41e26e008000a773210aa3230b39a59c092248f327b51b1893500039493831a17791683529683c002a392538cca779a5b5192d93630f07d9c0b18935adc00039437717792047a834820acf8dfbf2accb6dc679000a082f09f817,
  0x19ab9a98d5914b384b434fc848d2b24b109121768320a46ffae58428438407873ed1ae833adcadd83873a20f12e20d12d20b12c8408cd83f8ff1af5178377ce10d01e10b01841e26e41925d41d26600031a3193158c68360048e910b02cba9a60,
  0x139500083b6ff8448458428430a56a2ae48402b383883f83983631808e3140854843004802f7b3183531b718c2b00324c0087ad93451783747a8345d124939512a38b1141794274cd38f8d6b18a7f3891093800e737c0dc3760d18558d38cd935,
  0x1007c84a8aa1609f7568509708563bcae3ae2ae1ae0adfade39062339130e2526253921ab3e90063c83422a36273931ad3eb71e3e003a3ce3762f41af3ed7523e106e3d478683962b3a76213a261f39c61d39661b
]

def certLeftp10 : ℕ := 0xc82c80c80c76c73c6bc42c63c43c58c4bc48b26b18c28afcc06c0cc0bc05c04c02bf3befbe6be4bdbb9abd1bc7bc0bbdbaeb8eb05b97b96b94b6cb78b81b45b7cb18b79b24b74b57b6cb5fb24b57b4cb52b4fb4bb42b2db03b3db3cb39b2db32b25b22b1db18b18ae9ae8b03af3ae8af0aedae98709a099fa9986f89dacca15ad6ad4ad0991283a6a8adace7f6a4fa43ac5ac285b87d0a27db7e959125836521ea6b8b37b47d5a9590b7d2471aa8290aa28d49838d797198988fa9885012d899a93a90a8da91a8c86786b95ea007af7ad8859be97f0a187c9c595ea7da00a03a779c32b2a719919db9e779b8df9ed9c00a9176a4ea67a658b787ba543239f2a5723ea54a58a4d87b5b30d09e79929892789faa4188888388099f85688e32595a95495294fa32a309a8a1d971a2ba26a0c972a2534f0c43369d7a2296aa2047127608aa1e05c870056008950a019fe01b9599f89f38729ca8c11fd3299e39de8c58eb9ad2969c38828708c78de8da89889c84e9bc9a29a088190029c8fe9ae8828830a19aa91227d9a41099678c38ad8ac99f83c8b78cc86a8d28b786f99b95d9998749988b68df85e8ab97199132498a86f8f48cc96d94c96a95f1f18878882729781c98ee96a8f185e85c9639458bf8c70c13399600a695d95b95938f8e916e72194290d93e85088e8ff8c19376c231b8ee92c92b9298b335888d8b292391a91830b9169140cd8c391290f1b79088b58818588d385485283d8908f52e68f02d48998cc8ee8ec8e68cb8e18dd8d886c8d586b86284f8cf8408cb8ca8c732085d8548628a88538978911e787689188d88688087b17834203986f86d23e5b286886685120c20b86185d85b85785585385184f2a884a8444553bb3b63b53b13ab6282b38224af3804b83f427d14714212e1383f709f14c7eb8034237fd51d3c30012b31ad2c53200704223ba7f201320d7e535227735b4247df03923f03d7db3c909f3bc3b63ab1b10007d420a4c135500441910710a7ce0a07cb75620d4c14bb2b200051652600d00c7ad3c84227bc74027a1501463f12773f63f31321ae0037b47400ae0a10047ac1435c34be38878f03d37537e3873c33552b329777d3ba38f36179e79a79914206d38317814200800a0065b94b434816535b09f06c28010d45803b21300718b2e12d834f14035b3551420fc77d77c3530e677a34a0db77932014134e2b376527b38920e1aa17676f13b76531975a0020091781d07680b832d11c11106a0631415c538913f16e1753861ad13a7651b913a29c3950a21ad75c37c75a1a91a71a51a34ae3ba75735a36c35b10d00924903d41d38375048c5230002d22c83c945923e36537f37636d0033660fa2972683c33b43950a27472cf17a1782c527559048d16f38b3862b374574410606d1734922dc2d345b13a1cb1c71c63201c138931f0377400713150a102a4000052b91c30971ac08c0821a21bf3043032fa2fb3162081fd1ac73d73b4ae20e73a1ad09f27c5be62817b06f14521310f00700020e24345731541f42041e4212f50c53820c54552011f534635534c1734422b31ae1cb2ca2b85bf3831760a10703b73b00a113b2d32331b930a2126bb17145318017e2ae1aa0a26bb04e51b4ff1cb31c3ee1062b31b01ad14231c3142123093433da41c09f3b739421109e06b00e03422833831b4b44cd20e0a731b2283710960933093bd38328b00602f0b000432402723337a4be3bf17410c06b1777200ce2f51ae71f42700a42342442613e45306d00071b1713881762ee3e507c14213b4521780073770020a510910741224d0040030000a80a531e06b06e00627c27700207b0780950942ee06d0f34752683d76c01a61a24224250007066e547014212711111c37a38c09f12f3c05d010b10917a18000940700506a05e05d17d1852dc2ca2cb00171e3573527026ff02602a2792741431040fa1251ab3e921e05004f0662bb2d61121070f137d3743623b93b24743eb0053e13e03cd3cb00010d10920a00910927b00027d3cc27f3f814d14871e6c103d47b1753d86de1ab27400031a4b95b94b55222181f43672b30cd1ad1b000445600020c10e6d30ee0076c36ca6c12414086c000129d03a6bd3aa2472793d12a46b23d975200500a1060f00d00e60db0fc37134235434b3660037523ba3b43aa09e14100934c03917113f2a40370093d33d22a33550cf3461f20cc0cb0ca0c90a40a135b3a67865b20070e10d50d40f84b54bf0a00a53453c53ac3a039a3943de3c77ba13d04905104e2b23481423df4454444474464493e27866a200869f
def certRightp10 : ℕ := 0xc7caeb855b07869006c66c64c48b6db3b855aebad2a63c25b18a9ab24c06a8ec03926aff9c4be58f3887a42bc884d981057b99b25b37005b95b8eb8db828bdae9b7aaeeb07228886b28b60854b584ae0c2b5023e84eae8b2d000910b3a88e917b268ef8efb1c8ccb05ae9870af4af2af1aeeaea8b78ab882a9a840898acfa13ad0ad3ad2ac2323ac48df89d1439c4991a54ac388594d98334f071a493144bf5c2a4127e17609e899aa535407151d42aa158d51b08d888198aa95a998515178958b3953a8ea92a8d868866a10a8035730f8df88d97e17787d9ad88aa01a148df2969c434ca52a75a74a561439ad87b83c48d471a4f37da668403b4a6348d9f38ed24835ba59a4a9f986a4aea20959a2541c88d8c786a9718ab88188384059298ba35a34958a33a3191c93a99fa2c99999897398a98932c49806a991a212b300927c16f38613b89d13d9f7a04a029ff1079fa9f99f40389dc8915b848e9e49df1068ef9c532c85e9a09129be8dc8dd8db89784f8a39a388299f85532d10c8a588088131f9ab88e3208cb0360352968ea9a29a083d84f91285c8d388e9128a397597a13c84a94485b88788088399238b95a8b798589194d93098297c5b388588627e8a359183f0a28f285b85d94e8c78c396117149900617195e95c3c395895194c4c19439418e583d84f88d8cc17a24670e86190f8fe92a2514b884e92692491b91948706a9151ab9138b791058b03c1ac8824bf9008d28538518eb8f65688f155e8eb86f0008ed8c38c18a38de8d98d78d68d48d285100284f8cc71f20e3228ac8558541aa86289886f27d03687000088788187c55a84813b8700002440008698678622ab2a900085e85c8588568548528502aa84b8451ae3b23ac3a63a039a3940004133433864be10b2b352952751752010d14052b20e03d7ce20b52641903c30f2ae35234f09f51d41914110b71e2770fc31e3b002645706d0016ca03771e1423b93b23a63943c70a520d1cb10610842200410c4183421791ac2b337d3743cb45551d75210910741271f51603d16e00352f52910900910d10b51c20d0a409f17416f17625131470221e3655d027c0014c24c64cc3c900034f00527d71e3aa3831413521791aa0703891aa17606d2740081fd34a0db5503831ad06e4247067653d33d13cd24156255e3551423613571ad4be3533435bd4b834d5b94b434948c2b87503aa13a00a3aa2ae1ad1aa0097651400711762680001ad27703d1714924c74c345f45b7653712284ff51b7403aa2b314045958b04e0093aa17827d48738006d0070cc0cb0ca0c90000a14ba4c05be0003f83946c027338614174014313e4594560002ca38e5c35ca5c65c409e0a14be32c00371e3ba3b00a407155c24724555b1c71c632074038f38931f13b27310c09f0b80b035b35706a06335427727559027b38b35203c48d00206d48a42724113c55635348727717317127527958948548158558f38137d1ae13f43036271e5d020a1751c32123de3c73d83d73d23cd3cc3cb5d000910948b27727927527b07149830932d2b22ab2a90a55bd5b90062af39420a5913554526bb2121ad0a209e3ba3b414200545a5c727d58a3825be55727a2472432b31ae14234e45313f13d27d5907874c132020a1ae17438958f5bf3835b37bb27948a3bd3aa2b30a107010b1075c559d3894b871e2b317348c3885c417516f4863bf5ca32717042b17310648e10b38a5c64cd3c317610e0a171b47b30f47a1b017907027c27527727b52324671b6c147b00638a17806b71f30e17805104e17a1ac38806c17800e00d00c0032740006c017516f48d00207017642700a06a17516f17317147a00238307131b06f03c1a81a427327942642330e0096c036035635a4c24cc0035173c271e00402731f32024624514013b13f13d24124345e45855c03675235b3550391af10910742400552632031f32c20a71f38713f13d14145345b35735534f4c34c14bb3be3bc03d7530007877532130073e900445620c10e00442500200510f00710d52a5280001421442f500617b27300731e00426836735434c5272ad2a75c334c30e0073aa10c10745720e20a0094bb1aa54a23f44700923f14303803703c13b3b700900a03b03d23f27f78613a27a35434e34334d3493534c04af4b94b54bf0a00003bd3b73b00a200524435200124500544600124224914503b7523424ae3771a91a71a51a334600309f3b67ba5be1ae1a71a51a31a935434b3660030a33c83bb3b53b13ab1b162800000513f14113b45134c1442b52a92a72ad2ab2b17bb0002b2210534

def expandp10 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 2108 then sym :: acc else
      let shift := 12 * (sym - 2108)
      let a := (certLeftp10 >>> shift) &&& 4095
      let b := (certRightp10 >>> shift) &&& 4095
      expandp10 steps a (expandp10 steps b acc)

def unpackp10 : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | steps + 1, w, acc =>
    if w = 1 then acc
    else expandp10 5 (w &&& 4095) (unpackp10 steps (w >>> 12) acc)

def certTokensp10 : List ℕ :=
  List.foldr (unpackp10 64) [] packedp10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsatp10 : ¬ FormulaSat formulap10 :=
  check_sound formulap10 ((List.range formulap10.length).map Nat.succ) certTokensp10 (by decide +kernel)

theorem lowerp10 : ∀ s, HasCircuitSize 4 fp10 s → 5 ≤ s :=
  size_of_unsat2 4 4 fp10 rowsp10 rowBoundp10 unsatp10

def fp9 (x : Fin 5 → Bool) : Bool := (4294897664 : ℕ).testBit (tableIndex x)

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
    ⟨wordInput 6, wordInput 0, by decide +kernel⟩
  have reduced := gate_elim 4 permutedp9 false 4
    depp9 nonconstant rotated
  rw [eqp9_false] at reduced
  have := lowerp10 4 reduced
  omega

def fp11 (x : Fin 5 → Bool) : Bool := (4294900736 : ℕ).testBit (tableIndex x)

def permp11 : Fin 5 → Fin 5 := ![0, 4, 1, 2, 3]

def permutedp11 (x : Fin 5 → Bool) : Bool := fp11 (x ∘ permp11)

theorem depp11 : ∃ x : Fin 5 → Bool,
    permutedp11 (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ permutedp11 x :=
  ⟨wordInput 4, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp11_false : (fun y : Fin 4 → Bool => permutedp11 (Fin.snoc y false)) = fp10 := by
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
    ⟨wordInput 6, wordInput 0, by decide +kernel⟩
  have reduced := gate_elim 4 permutedp11 false 4
    depp11 nonconstant rotated
  rw [eqp11_false] at reduced
  have := lowerp10 4 reduced
  omega

def fp8 (x : Fin 6 → Bool) : Bool := (18446744052230520832 : ℕ).testBit (tableIndex x)

def permp8 : Fin 6 → Fin 6 := ![0, 5, 1, 2, 3, 4]

def permutedp8 (x : Fin 6 → Bool) : Bool := fp8 (x ∘ permp8)

theorem depp8 : ∃ x : Fin 6 → Bool,
    permutedp8 (Function.update x (Fin.last 5) (!x (Fin.last 5))) ≠ permutedp8 x :=
  ⟨wordInput 10, by decide +kernel⟩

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
    · exact ⟨wordInput 12, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 10, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 5 permutedp8 s depp8 nonconstant rotated
  cases b
  · rw [eqp8_false] at reduced
    have := lowerp9 k reduced
    omega
  · rw [eqp8_true] at reduced
    have := lowerp11 k reduced
    omega

def fp1 (x : Fin 7 → Bool) : Bool := (340282366920937253596769620076336775168 : ℕ).testBit (tableIndex x)

def permp1 : Fin 7 → Fin 7 := ![6, 0, 1, 2, 3, 4, 5]

def permutedp1 (x : Fin 7 → Bool) : Bool := fp1 (x ∘ permp1)

theorem depp1 : ∃ x : Fin 7 → Bool,
    permutedp1 (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ permutedp1 x :=
  ⟨wordInput 24, by decide +kernel⟩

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
    · exact ⟨wordInput 22, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 22, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 6 permutedp1 s depp1 nonconstant rotated
  cases b
  · rw [eqp1_false] at reduced
    have := lowerp2 k reduced
    omega
  · rw [eqp1_true] at reduced
    have := lowerp8 k reduced
    omega

def witness : Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [8, 6]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [4, 10]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [6, 12]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [3, 14]⟩, ⟨.and, [9, 15]⟩], 16⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fp1 10 := by
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [FanInTwo, witness]
  · decide +kernel
  · decide +kernel

end PEqualNP.Outside.V_meta_108979__k10

theorem PEqualNP.Outside.V_meta_108979__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920937253596769620076336775168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920937253596769620076336775168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_108979__k10.upper, PEqualNP.Outside.V_meta_108979__k10.lowerp1⟩
