import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_108271__k10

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

def fp4 (x : Fin 4 → Bool) : Bool := (60032 : ℕ).testBit (tableIndex x)

def rowsp4 : List ℕ := [0, 3, 5, 6, 7, 9, 10, 12, 14, 15]

theorem rowBoundp4 : ∀ r ∈ rowsp4, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp4] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap4 : List (List ℕ) := enc2 4 3 (rowFun 4 fp4) rowsp4

def packedp4 : List ℕ := [
  0x146f8d9038fd91392ef3a9e534a341d35491815db1a2ec6c81daa83b000a6946de51fb224068d2bc80306780b19a0286580900178d9fde23fecfaf0800bbc7f0fd1f83ec1b09cc84217780cb90a32a424c990800066a0447d,
  0x1648715901c76437b0e5b23bd640c1f10107a3fc1e3549183f644a9b158a7c5aa8c10e0edaeb9551ae654b3864d18e2f7cbebdcc0325dad60a0003693991b7b5921c564071d90dec396c8ef59010b23fc2c36345c40c30b67,
  0x197eaf95f267af4bfed63000d4be660ad2972b3a5bac596ab0259abf0017e5015f80066b60447d4f235c04b5c4b4216fbdf6bea4d8029351aa4cc6a1311a64bc693864d04e646ba55757d2f793b5fb7cd91df20db77a485ed,
  0x1540a59491c80740de4b13285c8d41a00106e8761311dc02a5af29c992a2bf000660041a536b8c1177c562dfdbf993098c941937fc330020d29b5c608abfcb16fedfcc984be492bb976af25eabd4b46cd4620d00cbb41c2f3,
  0x1c7f18d4dc594ef1553738d4dae1d3263ebe38f6f7e4dbc78143483a7312618e6041fac5af4de72084007f03a38b25d921cc00f7af019c523640c340ff08672c9d1010963f424e3ac0509d0eb69480d6d09c31482d7d0e5e7,
  0x170e345cee12744aba359a155293db88731f801081b1f3957b49a1c72627164bc2e46a414311010c03fc2fb664680d00083792c9b4599c992b84630293c2183f0764bbc4024da60dc807f4c61fb2ce7e4ae9f72b982d2d886,
  0x14dae1d325f50d000b1f63dbdf81b0be3b6477c9369370cd1aa4dde405433407e1666e799949b9c2a001372644c0348650059347d59f831c826e59400e0009dd3000800c32e4c8000067d4029b967e0c59400ec26335b90cf,
  0x12083f01ab5b93c109ada13c6c93db8873000aa5495e51fb275885e0bee64d86800af4658ca008c3c018ccb10326c346861d04833411e4266876b0d64193432e4ce12744ab8049b4c3386305a5b10d7df2039b534e453b38d,
  0x138ec68e4b1b20187c21b5b93c734a49c528a72c964384a04143bc2a4583f4399030b58e9b824f6c48aef3aa9536a61492760740d64fa24850491b005139001f01c234243f80210709040c229010880014c29239c730e51c4,
  0x1c2f8eef1e050cc0ea51803c3c33c120cd0479099a1dac359064d6400015e93726d4c8980040ca9457b5925ecbd780ce593a2061a07f86620212c7e84938a46f1d602862905b4a406be87213a1dbcea814b2920740de50007,
  0x102632a5100936896c432a83431aa4d8340020de502992eb16d4060b71a9b5c3a64c40e624c610c1f83af11fd319864fd967c307e4ae9f72b97a231a9b736a6a2ca777229da2aa6ec877d834002c7f826f82cb59b8f6f7e3c,
  0x1c1b8671f93600a4e6421fd3187ecb393312a7e4ae9f72b918d4dc594eee453b4554dce6d4d0680044c64a12f9258271ee3c276bf435e4c26819a5228a8ba5f54dc9f72a2a5349d27f23caf0642c35904e127793264d83b2c,
  0x1195874120cd04787b2160caf6bbc049d9660745fc1d266876b0d0004ee9b53499ac44172f59010b23fc2c1030c23f42f363466d9d1e6015369a48362109840b0f84a20a1a4808671fa195af2206d09101d4a3c1f83af4de2,
  0x16d29031b4ab000a814fa9b20c4107e5e52012b02d102c3e17db122b6cc8d300a9b20c410800fc06b2ac25b5f4398d91a3670c18054b5e52032a2f203919e0e066837196d25a0a060009e4cb19432434804ca71e5780c9b07,
  0x14eb160b6296950d9c3010095983a31a997342f1371e77fc3f30f5f801329ef06215345f708e4bc4578b21e40c9184b23e20c5d8b71fe46bff93afa63e5a189f13625bfb89311e3932c6509b9041f819cc94ad0d040b0f866,
  0x10723430e83819a0dc65b496828180027932434b1a1d9010c1d9801d195791868cf6143358460c0015e934e3327472af6919862907016364687258d9c76347158ce108aa9b1c608f4c06e59400f19800f0b0cb0278570c391,
  0x120819c7e4b161c340018cd61232c0999495a41431e1632e39f0abf5387861c8a758b05b14b4a81fa1cdb80756ce18310df85345f708e34c4578b19e37c9184b23e20c5d8b721e40c8d7ff2763fc938e30464dc0a19c80cb0,
  0x161983e2ca75720261321c37e839ccb4ad32a3e86882a19a0a1ff9e766e79b0cb9b533188c82a09598d710835956a68bee11bd2406585f8c697aaf4622bc58cf21e40c9184b23e2ec418b71fe46bff93afa63ec718f726e05,
  0x1550686f45f7c817ff1062d076981b907a6e21cdaf0495546aaf1648c8f8bb06c6c56791b275f5c159271c63dc9b814338fd964c7f021ca00f80c7f84339a480e291bc04d6d09c2743a7264ae108aa9b1c608f4c12646561d,
  0x1c8e4cc5862e8d8acf2362ac9419a521319284be49649c718f09dafd97d8e49a4b300787b0b1971cf855fa9c332a3846680fc30fc4dd32937232e4cb914eb82e2c16c71a9b2fc296439150b1e22c698d54949dc258cc1aa4f,
  0x10041a54d06750ae685d3951504d259e09be01b6fe64c96ac901da6039801ef52aa354dc83f9c564071d90dec396c8f06de22092c7195f5c143f65913600a4e642631
]

def certLeftp4 : ℕ := 0x19131de39c6f8a6ff631c5f8af00628bef86f0a5f6beb82703de1bf37a6fd5f0bd179800caf95c358cd9823025e854ab2554a3d43285598b2562a0397d29a528b21ff270678f61ea76c5e0985f8054e1005006334c31632d86417faf111ece56eac85872409b80422a8514fa8e552b983686b97c002488005e4bc181aea5d80016bad157d77ce6b22008be17baf6b580d41c0d19100217f006
def certRightp4 : ℕ := 0x19171e5fbbd5802fa632c618b315629c1b8700160cc157fb04606be77aaf75f1bd20d81b0093269e0fb9fb3f27f5343a48d51822e3945aeb45644905fc00c1da6c0083440199732aff137a650d633d968001949d94f29352ea86d68d34c27fd69ac958a1b40010238f08c00398744b6961c905f9246ef80433601ebdadc97d221682cc57ebb0039c920873c838390000041d00364680101998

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
    else expandp4 3 (w &&& 2047) (unpackp4 steps (w >>> 11) acc)

def certTokensp4 : List ℕ :=
  List.foldr (unpackp4 64) [] packedp4

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsatp4 : ¬ FormulaSat formulap4 :=
  check_sound formulap4 ((List.range formulap4.length).map Nat.succ) certTokensp4 (by decide +kernel)

theorem lowerp4 : ∀ s, HasCircuitSize 4 fp4 s → 4 ≤ s :=
  size_of_unsat2 4 3 fp4 rowsp4 rowBoundp4 unsatp4

def fp5 (x : Fin 4 → Bool) : Bool := (61120 : ℕ).testBit (tableIndex x)

def rowsp5 : List ℕ := [0, 3, 5, 6, 9, 10, 12, 15]

theorem rowBoundp5 : ∀ r ∈ rowsp5, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp5] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap5 : List (List ℕ) := enc2 4 3 (rowFun 4 fp5) rowsp5

def packedp5 : List ℕ := [
  0x10620012d5f108d7c2f7dee6aa0c4002995180e01b5ed0ce412f6065ce00013c906bd003068003bce33d5cb222c03355c0004b593804bf35587f80420155b792f19fc3f47e0fb06cbc435ef09971ac6546a9931a8000cd5e0,
  0x13c77b802993bd0025f9df14e62930660b26c017056092661f49887325e1c89a8a2c1181f0360571a7d5cfa22bc581036a30c079cb38e54bf394f29651ca11b201bf6c9c019d2bf706a4100210706e40c1a1010663fc190fd,
  0x100e71d479c952072d489cd5257e70983ac2456b2c19c4b41b53c8ad012b28004097d4e91c386d00c4ddfc00420aa3c80a881fea18e3007c20714775f0bdb0a0dee0f8b4824e690f396434e490cc1d0ecf12672eb7bf06837,
  0x126ce91ff5ec0cb9c1b99e3cb46870a6125181bc1dacb5562bf0b9377f18583661545a4d4559331544c45492f150e95fbe03cb37f32a653ca102601bf67d59380346c7fa0dc835ec068404198ff0643f418800209851471c4,
  0x10e6e7d1160571a7d4002d6c3c4e89c13625c1a600884c3b96cfab8c0e400165ac4c3986d559fc7e47ed551f95527dd545e30d986857e19400b1c363f23faaacfdaaa3f2aa4fbaa8c2e4d4559331544c45492f1517eef1c6d,
  0x12110d4ed9cc5ed968e2e220015e95229f4e641067e211ff010100d000633d5cb3530b79c66ab80009b72700980623c990052622389a887c418772dc01c3786836a30748ffb3961fce3952f1c6d26d0085113400a4cc3e931,
  0x1c217b714df051a6870a5ef000a7d4ce5cc420da03e2a09f842f6e29be0a34d0e5f80a3fe0265e3fb974b732c02b8500057a590a914fa994e789712067c4201467c0607e3f2f605e202105b69da6be6d8002a452d9701bc05,
  0x180784801975c67008693f71877a2f0a661118331926c12383efc661cc1875d2228c5d8822d2050018b56ead6c5987955a0132d8ac9b8678121788162a0badb4ed0fd070d6cd683680e0015229f532a4b126211fd0231504f,
  0x1bdf8e2fcdf7c61849339757ee30ce3a8638aa171b800c5ab4d4ca924026649b8d019c1a41d0031ff02b0c1c5c7188b1b8fe811988fa38c0ee980b2b2801f8d467c0654a53a33a211960619717973c29139193c683453f009,
  0x1c7919d11c553ed81f034593ff99204936804aab1d3fd804349fb8c3ce4b4927e1fce2fac5a5e0c117eafce53bc39cf0d66332d8ac3640b134e690da6f30d18ca2337044a84e7e3919abb2188fe39001ce68f23963c6141bd,
  0x174a8c30b06c81778700e67bf799b30e2fce98f9449c800e71d44100009840e68f23963c4e28eebdb7c2141bdcbf0147fc0ac1f169048cf053839339756766472c1931a29f9398a4012fcdcfa22c257baf8aa529d8f705e09,
  0x126e01b202127322453697ecb05bd32880c0a002303fc7eab456413701001834c0f5718d6f3800329794680ce013036f6065ce0dccf1e5a343853056125181bd002c7076b2f0b93558a4cd621315864bd6167726efe1f58b4,
  0x1bf394f0a5df4cf5ed38e13812ff9fe3f55bab4d68e4157d89711e1c0100181b4123d17a01d407c198671960f7488a32162e8b48172d9fecba5bc004097eab7568e41c4b9730e03806c01608bf874a8c30b000812fa96eabe,
  0x154a53b2f1ff8ce88c006464039701b869826a28e2007396a37228fd5c07347c9c91ee71c7b10109f0b8e30ccc8804d9696d19e9eb21e3e326314ca8cbc537bef7632c129944046081f81b02e6441ae6448a6d2fd96208e30,
  0x1202104e48e96be6da139b7cbc7f72e96f66860b19e34bd000cbf60cc329b048ba445190b1065b8260da093ff199902fede0bf59ab39e437fa31dfa0bdc9177d338cf4f400316add5acb4d68e41c8e65c9be230d40220a405,
  0x1c76810349ecc1ce18372672f8968b032e034c8c058ce81a0220a2d249f8230d602c8195f3b667c87922fd673c7d9d31193782aa34e5007c8a734729c71c2714700fd07108cd735b35b988fa38c0ee980b2b2801d8e46681e,
  0x1c3786b0206d82f80f3b93782b9cb38e49ca994f0a6741fc4120c1a1cbe78d4606fc1480163e16c7e0ed65ddf4dd85ed6a6126ab1499ac4262b0c97ac2000dcdaa2dd57c7f0fd1f83ec4e89b0380db05c32e45ce000312649,
  0x15864bd6103a7f79dc9bc100d906b00dfcca994204bea00d929143a51589e5fa3733d04da01619c8596e0ce08c3586f2ce6dcd99af3303a7f79408286c8346a304df1c0d82c9b401c0e0016b61ec8e4e89c12e0761a60cc01,
  0x121a724861c750d8321d9e2bde0ee0c9c550ae9116e0ac71988fb604bf37df1be03c26dcd6ead6c3d91c9d13826e4b87fe1c8d907600e04c3778836c17c079cb38e52ca39531fde36e6d501c64b00a4e56593558a4cd62131,
  0x1cdd7932a64abbe9bb29de0b5a9b739e437fa31dfa0bdc906553c9934f0002bd26032e33e0f80b6445806740d01103e3093b53e716f7e38cc47db05e07000ff1fab666b6b470f647c564dc690d0c4201834c1e21e730039cb,
  0x154e7e5521fb54a7f5531f754790325e6ec95923005fbc7d96737e6cccf79333661cc19d21027a0125f19701a4cc2230ee5b83d8cd5563a83b9330d9ff54f788fcaa43f6a94feaa63eea8f20602c458df25e57c3f9c47f418,
  0x11a29ef2064bcdd929f58b1cb387f33e66cc39833199384203c6664401cca4b2e3401303467c1f0065f93087771a7d22a1215246b72d1c5c649b048e2ec4196e0f6335558ea0ee1bbc588b1b8fe83190dfe8c77e82f7261ff,
  0x18466b9ad9adbf184d4b2924c24101d0378467fb32204c1c99cbe65d2e4cb80cb2d0298d6f3dfebf577d33800596af8c91371a43406761c01308906e5b3d8e6448b860dc9b4c2a5a2c00213ab3403ac8c04e3919e9e066a76,
  0x1cbc7f71ee4d8aa7d13216ec66e303ba602cd8d001974c338cb07a6611190b1745a40b87724e53c26fc59732d5bb8b30f62520802003067848a34e5007c8a72474901082734729c71c2714700ff0723f41c5f984e6ddaf9b6,
  0x10eee34fae64848cbc0c32c026ca00763919a9df261f75467e5521fb54a7f5531ff54e02611640c979bb25601cdf9b068a7c19e9e5f80b77d62caf0602bf97e8ca42032708739e53bc96b536de3af5094276291fd01f2fc23,
  0x14b457e5ea3300c96d461a797e8d2bd26d0709855f1efb589b835267bbd09a60a449729025ba3b96a8da59a350010a1fa37383994ed6a74c999df0a27833c7fd391374e2415378064b75ea12de4bc7098000032c8014b3261,
  0x28ca5d231
]

def certLeftp5 : ℕ := 0xceb95b34665cc195f2ae4fbff852ffdfdbf77e2fa63fbc17e315e3bc5b8db18e2fc5189f13623c2b86300e11c017fafe5fabef7d6f9df2bd37944000883906e0b0b3402b20020cb4fa8a5644108050309092a0cf1b0019ad073154018003d04ed3025f4bc83abd2cb324404e28378b29909b9041fc1381c20d492b110206a800ffcab03500a7c034bfcb58fec02849264220000ac0dc55c8c2b63d87b4ff0024527bd2c2554868f91ca344d6969332654c854ca91512a16b1fb1bc0026a1fa9030c818c313f456e6506926cbbcfc8033eb
def certRightp5 : ℕ := 0xbed87f34de3c6380b2b5ebc3f927005febf97e6fadf3bf97eb16868bc6a4efbe30068a5dc81060cc0db01002c037fefedfbbf17dafa000bd5799c820026c415b93eb57cb58810031a31b16586d8da65949a97004558650376b448466004076a78cd8d300f182d62d1328011b300125420100906208d9c1d3985a0b21c906c25e4e555001270e180135500041400103530e4c012784b6aad46a0070f13dc88680ce1ad6e2d7594b2562abf2772f8e79070727f4fd9f93ef779aab600680ec7e8042023fc7eb72196658c92030004e4cc408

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

def fp3 (x : Fin 5 → Bool) : Bool := (4243382272 : ℕ).testBit (tableIndex x)

def permp3 : Fin 5 → Fin 5 := ![4, 0, 1, 2, 3]

def permutedp3 (x : Fin 5 → Bool) : Bool := fp3 (x ∘ permp3)

theorem depp3 : ∃ x : Fin 5 → Bool,
    permutedp3 (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ permutedp3 x :=
  ⟨wordInput 6, by decide +kernel⟩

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
    · exact ⟨wordInput 6, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 4 permutedp3 s depp3 nonconstant rotated
  cases b
  · rw [eqp3_false] at reduced
    have := lowerp4 k reduced
    omega
  · rw [eqp3_true] at reduced
    have := lowerp5 k reduced
    omega

def fp7 (x : Fin 4 → Bool) : Bool := (64128 : ℕ).testBit (tableIndex x)

def rowsp7 : List ℕ := [0, 3, 5, 6, 7, 9, 10, 12, 15]

theorem rowBoundp7 : ∀ r ∈ rowsp7, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp7] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap7 : List (List ℕ) := enc2 4 4 (rowFun 4 fp7) rowsp7

def packedp7 : List ℕ := [
  0x17d203a13c7d103b14103c13b45a4462a40003427d07c87cf0057ce13d0417cd7cc7cb7ca4542c6000558a227c80396a300b7c72ad4462ab4452af4472b14482a74432a94447c61ae4547c50a52b26a11567c421115720d15520b1540002127c3,
  0x17e77e655c2cb0007e531c24823e0376be2510047e424ca245167db7e300f7e210f01010b00e10900d10700c000a247e07df7de7dda234c24bd7db1ab6b943c7da7d91af4470007ba1ac1a81a61a41a20a42af6b70017d87d77d67d50007d47d3,
  0x12b37f97cf7e77f00007f27f87f77ea7e90366c77f67f57ef04a13d0487f444c2ad7ee03c7f36a30007f27f17e90367f07d17ef04a13d04813b45a44c2ad7ee03c7ed2c20396a35591797ec7c932031c7eb7ea7e92476c517e2427e817d247179,
  0x100036127e27a59c6cc00a27d1e72791e32771e22751e12731e059d338803802a274980c14800827c539437c36127a0701716cb8007ff0c21710c116f0c0499338a2633a59c1e5a251794251774207c539432d07027b6ca0097fb7fa5512aa555,
  0x140314340714540c80c13d3fe80b34280a08017a00617907e17707c17507b809a2800034230e8068050c51790c71757ff0c216f0c0499338a2633a1716cb59c6cc27b6ca801a257c539437c36132d0706cd1e727c8041e32771e22751e12731e0,
  0x18330392d683245a0668313517d383000482fa2e82cb83315165829828a2c7fb7fa7e68268258247d782382281280e821b8281d81ca2a819b81815a2281413e13c8131406d545a81281181044c2ad0003487ea80f80e0394462a403c3fd13a80d,
  0x18198151ad10e8428412a444703d84082782083fa3083c80b34230e1436d883b01ca2e41f26ab8331b173829828a2c83a7e682582483983883783683513e6d583082180e81da2fa2a7533cd819b8103b2d98153568347c923e13c8131426d7001,
  0x18657d786485d7d53556aea233be3bd3512471ad8630a2a3b3486dab868628298278617e786083a7e685f82485e7d785da397d513c6d71436d880a85ab858568554bc368854a37851850a36364a35b847e3a328468457c681d844a31a2a843b81,
  0x148609587e87706e87d00687ca3f879a3e87086700087838aa3da3c06e1726de08287616f081000a3c8748737fe3270712fe87248108400087106e06a87086f0b886e86d86c86b00038f86a86986886728686282a8607e08598298547e6866824,
  0x1863a3b3516e21a889088880327b88f323a27802a42a4148c0aa7c548138937c3493211776e1b8688e88d88cb872fb88a889888887a42a41882179088a4087d8810712fe7c57dc87838aa3d3573497db4806e00834802fe07088031b06d30c87f,
  0x127b4257c50708ac4268ab8884880a327342127542227742327942427b4251786de1776e14806e087d8aa8a98a88a78a68a58a48a38a255c2cf7f97d8a4a89f89e89da49a488988978968953486dab89a45a32b8885d7d685c7c57dc8912471ad,
  0x189e8a08068bc8bb8a98aa89d8568ba8648b931d17a8b88b78b6a4d3552ca35b2dc5592c386682409f3638b48b33516e2568196893b8aa33a32b888b24640727d68b1a4b8af32d30e8ae863a3b2476e542627c8ad421275422277423279424801,
  0x17d87e0a5488d8c6b876e6a2345b45845344da3d27d7f78c017707006ea3b38a6e70098618c583a8608247d78c4a538c38c2a528c100045b45344d38a87727d7f78c07d306d6e63178bf8bea51888a50a4fa4e8878823946cd3602e78ac87d8bd,
  0x18056ea6e78888878bd8aa89d8ba89e8b78b68b58bc866865a59a33b8cb8b881a4b8ca45b45845344d38a8917f78c01770a4a3b4c06e90017d80392d689f85989a8c9a5637900045b4583be3bd1ad0a40a27d35c76e832688a8c78a2a557f982a,
  0x1a3c8630a206e7d33556eb0007e07df88d88e86b88ca262fb88a5848d0a5d33e89d8a189889c8978a28967f98957d8a5ca5b6e938b8ce6e8894a4684a848a5aa272476e585d7d685c7d54980c5b8b47b07ca4b8af32d30e2b32488c08cd8cc8cb,
  0x138b8ce6e81776ea7d68dcb89a457e38dba65a64a328468458d77c6a2581d84185f844a31b8db8184385d85c8d58af32da628d28d113d6ec6de87da6189da608a18a6898a5f89c8a38977f98967d88957d685ca5c0003c9a5e3b63b038a3858ae,
  0x189d8568ba89e8b8a66a6aa4d8bc8667e3865845b8eb8481da3280e81ba69a25a2b8198e58e4843b818418158e38e2176a688424c06ee88b6dc8df00038a8de06e8dd0098c586186083a824839a67a668668658643556eb17942527a4522476e5,
  0x18e68908038bd8f08ba8ef8b584b849802821847873a6cb8f8e4b8171f3e50008ca3898de8e327b2468e287587480f8130a16ef0018ee7d7a6b8228128ed13f51a1415378ec8eb8ea8e98e838f6db8e78e6803a3e8ac8bd8dd3516d78068a9b85,
  0x1844819b81881841a6e8ca38a8f6a62875a688422466f100687ca3f8798678a089ba566ef802893873a328dda6d8e58e48818410008ca8718e327b2468e2875a688423896f001882b8f58f482f1070118f382c48408a82a8eb7e08e98f28f18e7,
  0x1188a55a2d900a2335635535024714480fa3b31d6f286f0948ff8fe8fd58a1b85881af8fc8fba778fa8f582f10701182ca2d8f28f18e68908038bda768baa75a7484f36d8f83896f027a452a3e8dda73892a34849821a72a71a70a6fa6da2a8d7,
  0x11b55881ac27600a90a31d6f28e8909a7d8e68908033516d78bd8598aa858a7c8ba8548b7853a7b8b5b9084980284684787381da44b8f81fa7a906b81a6e8ca8de3558e324723e905904a688d10a16f380d06690390245b2d5a79901a782d755e,
  0x1bd70a16f86dc88138b32c87290da51a82a818de8698680716f62fe48108790c7c58f61796f500687ca3f879867a60a5fa566f3a3e8dd2466f1a5b6eea73a80a658dba64a32a6d8d7844841881a6e8ca38a8f6bd71786f486f0948ff8fe8fd58a,
  0x1a5b6ee0716f6a73893b8a846a72a71a70a6f1796f5a44b8fa85a2b8d7819843b92815348bd737c6fb7f606a90245e2dc9019103557c890f90e6f48068a98568b88517e38dc84e8498458dba65a64a6f1796f57c681ba848d7819843b928158f6,
  0x155038237d34d2b324824223e90586809f06a0390706fc00a90a27d1ba31d2718c29198aa7df8a88628a68278a38388359188c57cd7fba8a7ca5512aaa898308598c991791627741a38a6dca88a7d9148c19138bf8678eda6085aa87a86a566f8,
  0x1a6da2fa7a80b37d3558e38e28758e192306a03c1406fe0a89149224812ff87e37d8698680716fd2fc5851a54810843151658278c5a8a8598c9917921a8e915920a8d87290d91f8ff91e91d8f091c171094a8ca8b91b8c28478bfb8891a7fb7c5,
  0x1841815bd73487005378eb27d1d51750b11710afa52925a958a5a941406fea936fd867a6085a89ba86b95b94a7a80b38537d3558e38e21768e192303c1786ff6fcb9334c2b28a38388368359187cd5512aa7caa890716fd8ed89ea8f893a59847,
  0x1700a73a92b97821a72a71a70a6fa44b8f8d7b96819b92a972ae8e292680fa7e1727026f61790a3a818de35117a86807170133e90c4980c71786ff8a136012789f89c4cc38789aa5634c5b81fd37c6fba7389489284a8dba65a64a32a968d7843,
  0x1a8991035534c14480f7d3a9e7f60477ce7cb8574b9353a9da9c5881af8fb8fa8f582f10701182ca2d8f1a9b27741aa898308598c991791638a6dca8891427d1a8a7d9138c18bf86717992770189d8a0a9a89e85a89889ba99a86897896895348,
  0x1416b98a2a8abb818e58e481984184387f48809e4860959288152b38e280fa7e17370523438a3288a788a8a527c539a94a9e857a9a85a4b9353912aa0a56355b8ea9fa32a9d7c638030381fa7a92880b2b390517380f8cc06d7047f60477ce7cb,
  0x18a98ba8b8a7484f363a35b99a27b8b8b3a4b8ca89192b0a47db35070683b01ca2e41f26ab8331b1b88f4a9b8e8aa38f33516d78598aa8588f0aa28548b78538efaa1a3636d8f890992a8e680384ea59a9882106d704848a6f8ac929273415275,
  0x18c591ca8a92faaa92e90ea9aa99a8084b821846888a6f887a42a41b98a2aa2f8e4aa9b8183003b2d90008af35192c92b1428e009f0708d13567086d7a67aa2a66aa1b90aa8a96a973518e280f8130a1707b8688e88d925aa7aa6aa58888878bd,
  0x135670827ca5d33e8a189ca5670735070647b07c4980c5a57a5817670217370513d6ec7e384684581da2a819a73a718da8d7b9289484e8db7c7b8caaba9732da62a7e14270900983883713e7f6489931247188a2ea55b8393088d8fdb873048f0,
  0x105c7c6812aad84414340714540c14140380c13d3fe3426d380b1ad0a4aae3874cd127a56342894b99aad933844932aac80b32d30e1ad0a403d14370b00924740b83fa30142709820a9732da6210e84203c70ab8688e88d88cb87328a9588a8a5,
  0x1891a3c09f9387fe2f1a5147a07d071470a5000038537631c30f06e00917771212dab020f12e21112f21313020b12c00093780d05faaf13d0564592d27f489f85aaa00003bd3b98e21449359340038650a13428648928493552d2a3203c3fd458,
  0x101700038237634d30fabb00910971500a915a8d92090d27b1af91f8ff171094a8c91e91d91b1737048c28bf8f09388e59348dcaae8dbb9d93cb9cab7a91b9b8acb88ab491aa6e38234d3191ad176ab3070714006b9aab1a6086da5f86b000a5e,
  0x189bac4934ab85b3341ba1a3303729db9e23f40083783683545905e44703bb88918844a2fac3aadac23431ad80f13a09f1407168000a81790a3942a8292248994171417771289eba0ac0abfabeabdb9fb9ea6daab31d27831826584342002141d,
  0x11a6a7d91427d1baa8c8c19138c2aa694b92770117771287dac88953482aa94aac741901331d27842002210a94902510971510d02842528194810f94794615d8a490624694515cb938baac634c2b254a2a255c2cf8a38dcabaac58387f9abf944,
  0x18a09348dcaae8dbababa3b9cba1a33ba2aaba2fac3aad93794c80f13a09f34371841b27800aa7d91427b1af91fa8c8c191391e8c2aa694b92770187d8f089eba0ac0abfabeabdacaa80a9fba2a40aab91aa6e87734d319abb17671700a91527b,
  0x132d07147047a07d4930bb176717b9334e2bc32729355617331a26e42a03241f01e8ba5b3341ac889534c2b33482aa55416c94a318265ac741d0194190147e2ba595094830e15d829a6354a2a25582c69067f982703729dba483244703c140716,
  0x1b9e887a4fa4eb98a85a2b80a84307147030e253a2434292bab300971b4422b000bb9d93c2b3208b9cab7a91b9ba96a9c84392f91a00027d1ad09f06d34d71a004ba510d0289504252818d688d95492d86b8e700086a17700906b7197fe2f106b,
  0x120b3f181b8d581d95800095700526195641c0160003273187db9550082113f720b3f420d3f520f3f681b7e271f3c7ba500032231d10e7db42071c2a154a15e7f9827833ba4832a9e34d71aaa6719ba68edabaac58d7acba87ac493493bb9f888,
  0x1ba988c498336ab1a2632888a27ca5d9590a18288295552b35582c68a97f98a78278338a5ba4832a94a9e934aae8a1a60a7393fa9aac085a8d78dbba8ba70a5358894b95b9bb8bb98a63a85a2baa94b90e500092bab300834c71f3f37c420d3f2,
  0x195f00526a95d41e01c00032131a7db9622b455516b9308fda26304588961a5d9590a18295582c67f9b8ba27827833844a31ba445104a83280b38538035134d23e17703c14172096028595fad410895c02342071cad3ad21ab10f95588e32c0c4,
  0x10707243f781d20b3f420d3f520f3f681b8d50089670082113f720b3f420d3f520f3f67e2962955ad79308fe8fd58a1ba92f888884887885801ba907133e966909ad6a84ab1498336ad571f9658f739596496338034f34d92b10a84206b722000,
  0x1a4fa44ad9a84aa991a4200228fa00034d92b09f00810b72628dad82733270bc49333581a31d0a192da8152f42b42138f38517700807172500b8db2b3208b9d93ca9c89babdaca92fa80a9f888b9e8bf887a4ea4fa44aab91aa6e34d92b09f06a,
  0x134c71f10d96971ba4aba6ada93eac5acb8d7ba8ac4934acfa47baaba27c3b9680ab8d84334371892d94c80f13a09f17772726193082a8fd7e092f88d88886b88706a72407172552e15242a0318f08a0ba0ac093c8d7a5facfab7a91b9b968a4e,
  0x11d5925a528bf9388ac8a90717288a7ac68a58dca948dbababa3b9cb95b9ea6daabac394c86809f03c14172c0a890d1790a3942a82922a8186a35117a17607172883bbd8adb96a07072406b722b938a37f983590e13e80d7208f091c10b72691a,
  0x18c28ff91f2771ac8aa91d91e8a88f08a691c8a3aaa83883783545905e92e90e13e80d72c173704934aa694b92772817772780a343718ba68ed93fadfba3a8789aabdabca46bacba2a40aaba2fac3a24abb13a72d00616f5371750b11710af27d,
  0x172e34a5b81fd89537c2fb3482aa5841a694a31425751c132ab020f138521260ad826141c01696fae110696eae070296296796d30f15e8a48278c5a8a31b1b854b2a155c2cf859b8d1ab0e38c971f3e58f4917921a8ea8d92091587217486f51b,
  0x127cabb17673195c014ba541825c95000872f8d68d556331d7eb14213b21073003042a28b91932618e970246489971931a6310772e9589678d55637eb21014213b00872f1387c420d13252126051d257919970a2aae141c01696f8d57eb81d107,
  0x10087025259737301ab0e35622e18d68f18f471f3e5a9b916a88914a7dae52771ac9138c191d91e89d8bf8989388f08958ac91c3482a9071728aaaac6ae492e90e8dc9728dbadaadfba3badab8a80a9fae3ab5810b88ae2a6b822b9613a72da6e,
  0x190a31d0a187a17672800058d86a35117a07173383bbd8adb10b72696796a0094707c3070420b8d921a4e92da4f1767318a192e8dc9728dbadaadfba389cbadab8a47a91b9ea44810b96ae282284313a72d000abb27c73295c014ba541825c950,
  0x131508600971992dba9930975176713ab18fd80317992773389d06d3048988f088989591c3482a992faaa92e03d2d28ee81045805ca6b44c97472d58c1c327c7328a0ba68edabaac58d7acb912a5fae6abcb97ac9b94ab4ac394c93513c734464,
  0x1ab1a2632888958a1ba88aa63888a42a4f92d887882a958a58a28a37f98ee8dcada93eab9ad0abd897896b9584a8dbac9a3287d8958acb88a5c84481e23f3fe85d8b285ca6e878a3d3558cd8cc07073500095f97042597797696e726955967a63,
  0x173587da6189d8a68988a38957f9a5c8ee9728b28b145297a7348a1a60ba0a9aac0acb8d7ba8ba7894ba1ae3ab5a6daab03b9798f79351ad97895797095696f10696e95bad232c0c496210d9697194983361ab10f88ead7315086ba988c8fe975,
  0x12c78b48b185b98334d03c9820aa92298189e7da2b24541af7372af6b7b9dbaeae9a5fae6b9fae8a9681c92d0001ac97c97b00b7c72b14482b34490007ba2ae2ac2aa2a82a60a41af73796e036109bd87c3ad6ae7adb92d00947096a176701070,
  0x198f98e82ab8231871d3550ac98daf6957ae181ca2aaf5981af4bd992287aaf1989af089eaef8e5aeeaedac4ab8b89bac7d9baf8e498895696f98721093598610773b0744652e898581f7533cdaaf03b2eb4552c400036035080f9842af82403b,
  0x199498621073c2867dd52a14b8c9ab091720f13d38a32b52326b48f0b49933572d44bb35c55f1855be21399238231024718148709955d2cc34f2b845805cae445304e812811810245bb144c2a6af88249849823486f5af789d9918988f099091c,
  0x10148e498895e41e01c97198793598600510973e04e8128118104522b844c2a681f8247533cd03b2eb98400036035034f34914203c13c73d14752827e82a7c495f20d3f020b3ef95d10894973bb8d981afdafcaefaeea99b9fafb998997bb210c,
  0x173f49724499b18524717ab085592c38248b485f23f3fe8b113c73d3486f521073c82e41d017b0734e099b064863108a98aa89da3198daf68a78a889881caf5b0599a990b04bd987aaf1b03bb3b01b00a99abdaffb95a457d9bafafe8fc98f10d,
  0x118190024699b18523f183245bb1b08af8824984982af79918f091c98e31871d10683b73e3550acb07b06a9582ab0b7e052a99c97373cb8298daf681ca63af5b0aaf4bd992287aaf1b03bb3b01b00a99abdaffb95b09baf787bb210c09f98610a,
  0x1984af6982af134e099af7486310991b07a76b068a891c8a999a98e8a78fc8fbb0b82ab0e95fad999da778fa10a73fb8298db0daf57deb0cbd987a989af0aefac6aeeaeda48ab8a47b8ab09baf787bb210c09f98674080d05faaf4592cca7955c,
  0x10002b278674328142402800872310c741981afdafcaefaeea99b9f7d9a5a9888e499e97c2b3742004ba59500087408d67deafdafcaefaeea99b9fafb998997bb297c10c741005aafa7990082723f183245bb1141051243185af84522b8b08824,
  0x1912aa00a3345bb43ab9a03906233b66253b73222886273b83562d90063c71ab3e838a32a03a3cd71e3df06e3d31af3ec7523e062b3ac6213a761f39c61d39661b3950001ac09f99f7372ad4462ab4452af4472a74432a94440a56a11ae4547c6,
  0x19a1b0d7deb0cb11af0a60aefb01b00a87ac4ab88ac894b95a459a47d9b10b8899f10f015988ad497199e92310974805f1407d19a205c7f44592d20007e514480f03d7470287e2b0f42528195195000032131d10e9a10077d9980aef97d7bb3d9,
  0x1a26304000a5e3853803192b386909f07006e5897497d10507cd4532bb7caa8983003d7478c3a538c4b14a549a6890593326aa39a5ad5803888802b138c7a4288388788448008688287d8a989d8a78988aab059908a8afe98f99a82aa2bb1295f,
  0x19a974d16c82782582083823f40083783680b34c31924403c03713f74c0057ce13b0477cb0007c97c890f9a8005aaf7f403c703b14a549a69a5ad59a7803888802a27a42a4f4800867c55889648de31527a7c890f07003a17774a08f1767138fd,
  0x11ac589749b17a2b91c89881c98e99098bb11b1689eaef8e5aeead0ac4ab88ac3c29b79b69b59b49b39b29999b19b09af9ae9ad9ac9ab978319315ab314074e0097fa2471657fb825826ae482344c9747d174c7e77e68249a8bb5a223193159aa,
  0x10387ed2a69a79b881e2b11fb80b5b858855544c1ac17803c3497501fb2b04533486d491f81f34c2b680b5b858845023e1ac17880f03d74f00590380c7f423e6d403c74d8c39a79a6888916a88914a7dae59138c191d8bf93817774a27b1af277,
  0x121b3512c1a782aa34975055416c94a82794d03d74f44d04345104ab1b83223f40314074e589749ac899098f8f082a91c95798e95696f31871d10683b748967a31bb8b0aaf4b11aebbb7a99acf8ac893b979a4ae8bb699f98899e99413c7512b3,
  0x19179a681ca8e91698b8728df0004533be3b63853273219bb8c01ab99406d03700817575314bab0ae120f13d52326b21114d52b28682a9579569ba962ad69670072888d532732232110a00831a75209f91417708fae5aa791391daa6aa527c9b9,
  0x16ae96785f23f3fe81ebb898c981b04b118a0bb393cb19ad0ba7bdaae8bb68ac8b285c7d599f0003481ac13d99407003c75520891c38030398e48408f0003b49bc17709f06d31975400924717386183a8c48c2a6199a31a7527dd7e78c97e6820,
  0x1b1d072b1c8b1967bb898c981b04b11a4abb393cb19ba8ba78acb89bac9a4ae834c2b6bb685b99f13c75198899e99403d75621338230c8a8b1399ab12931955319754176800753b9a49233248c320aa632e9be9bd27c9b922635b2dc8247d7355,
  0x199a95fb129a18a1a60b1e8e5a49ac4acfa47b8aaa881a10f0159a3b8898bad49717c53491ab17809f1097576de8a989d1770981730958a789891bb059908aaafe98f8a882a99a95fb12ad49719319559bf4b9353a9da9caa6aa55889619b9247,
  0x182a95796f95610683b75734875513c75103d756967bb8b1eaf4b11aebbb7a99acf8acbb43b19b39b29999b19b09c09ad9ac9ab97893510a7581a88888908878038ab06d3274800864880a18c7a4fa4288287da95b05afeac89908aa98f8a882a,
  0x19a1b1eb11b16b1fbb7ad0ac4acfbda888ae8887a2b99da778fa886a41885b18a2707173881ca6310a75899f98892d00093517775a0018ee83945f9c297a7038309103567e59c11447e903c759086176713975a262fb5848d09b91fbac899098f,
  0x117775a9a1a63981b04b11aebbb7a99acfbdaae8bb699f98899e9c3005aaf13d0481410517f47ee4522bf03c7598c49a7a53b14a549a6aa38f35933269a5ad5a263278f08aa8a991c8a88a748408f98eb1399a8c7b0b8fb8fca55b0e82aad995f,
  0x175e6ddae591391d00038037c86990406d75d3948473aa3467c69c68447e3b0d98b9c5ac25c13b91ab0a575c35398e8fba9d38030348408a16e9c409591ba6199a8fc8fa1750b11710af9258bf9388ac9a4a9582ab0b95fb0e99da77ad910a758,
  0x19c5ac25b83b01ab0a57600cd7e39cf9c50a48c8343849a325b21f2a693762f598b8e447b07aac29bc09e07117375f9c49ce9cd9cc9417fe75d8708a9b178b8b200a09cb75c5c021e3bf9ca9b59b49c99c89989c09ad9ac9c79bc87509e06a385,
  0x11749c49ce9cd9cc315a9376184eaa4b9481a8e438575e98b93798787509e06a1ab762006a289d38baa749cb7605b91fc37d2ff87386d48831917375f3b19d29d19c89989c09d09c73849bc87509e0717613948473aa3467c69c68447e3b0d98b,
  0x13510fc0004cc4bc4bb4b94b51420a51ad76500924740b83fa3083c14273d98282036112834e0f034c0e53480da3510fc84303d4731ac9dd109bba9d84c1374bb99cf894a91b84ae8b219871aa0a53897630cd7e39cf9c50a48c8379917a8e872,
  0x175d8708a9b178ba8b8b20a749cb76684ea98aa4b94b269871789de176767006bbb4993394893158bf39512a3850fe0714749df1ab7621ad765bba9d8bb99cf894bacb27b94b269878759de0a576673d36112834e0f03480da98234c0e503d473,
  0x17c452326920d3f020b3ef41e01c919970971931ad6ae795810772e8d531a7eb0089e01c358d31685a4bc36884d847b215c121d0009bb1ad0a106d38476947094800794607c92d9d3ac2376278276274272869177071768006809a289d30707fe,
  0x14bc0fc9a6916a5031d271b2c4272849197df846b2b93096796d30f07d31508691d47b2f1913384769ad788e91b80a9258588aa857b17b2a8ba8a9859b298528efb28a4d8b8854866bdb93aa327c37c6b8db26aa9a249bb1778d206d1ad76b13d,
  0x180a34319fad788857f2f291b887a937681a910e8a98aa1a70e1b171a50d51a30d48ba8548b88b78528efb28a4d866a35b84a319897d9848b2ea63b88a5788592d884b261767679e19871789de0a476c96e036b2d32d70a85e85b1ab0f913c6d7,
  0x19c5ac24af0a50061ab76f6bd0079460cd9c571f9e79dd0febba9d79cf84d849ae8b219379871ac0a538576d0098612471797e783a7e682485f83985ea3913c6d7a539a6916a508e59e6b30bbc9e39e29bf7da1ad76b8c38c1a528c48c29a791e,
  0x10a148d31e49333048931538f11f389763008770adb4993398bf39512a0714749df1ab76f38576d4c73861ad765bbabb99d89cf0a476ca6392d176767a47bacb27a5a7fc8e49879de17877103610a83bbd87c3ad6ae78d532c0087706bd30e0cd,
  0x18f08528ef84b84790c7bb9979c78ae1790a17749eb10e1a70e11a50d51a30d4854aa18669890a577284ea98b27a32b219871aa09e0711ac7734749dfbba9cf0003aa1b01ac1aa0710a577202f10695c02342a292420277bbd3210aa3270bc31d,
  0x144703c827b1b94d23f4039859034552c413f778bb535034330e1429a903977929d44703b8248b44540579833437d313f7784729480079460cd98b9cfac23aa1ab9ec7659d8bb90a4003894bac848a5ab260a17749871791421ad775090991857,
  0x198234e099af7b0713f7783426ce486310991b063517018e5b30b0e17707c8099e09d396db348ba9e3b33b328a9b298b5851b28a7b8b8854b82866b0d9ec71f9e77731ad775a35b8498da3290ca6d8e417877109f9ed7e19de2b377a2a254b15d,
  0x103a3cd06e3d31af3ec1ab3e81ad3ea71e3df7523e062b3ac6213a761f39c61d39661b39500009e9ee10e1a80071a70e11a50d51a30d4854aa10003be3b43b01b01ae1ac1aa0a177b185242945bb124716bae413a80d0514522b8b08af8a78779,
  0x148630948430047a2ee38a1133820f23800e73760d14c237c9dfbbab359cfac23be3b63b43b03aa1b01ac1aa86906b0a577d007bba9cf0a48c877b7d97bb3d90a33453bf9ef9b49d29a03906233b66253b76273b83222883562d938a32a0063c7,
  0x19a881283080e831a2224823e7c813e10e03a00913c77f77b8669890a577d8acbdb0717737d9848bbe9ee9f109e06b9f001610696e01d10d02d41d26641f26fb2c42728a31808e31a0973220b294810f94794607c92d17680007b809a2848e324,
  0x138238027c10e07006b00917378504144d2a894aac74190147e2bbd9519f2950829a2c8617e683a82485f83985ea3913c77fbb53569c17f881413e10e009351780004b3610d0199e895141c2659f2950828829a2c7fa7fb7e6825826824823822,
  0x178902010695c014bbd95041825c8f19f2a9b909a7d00058d27e27c27610e00958478809417080541e8fe58a1b58ff8fd5881ac7fd7c538238017887406b9f30197e2bbd9519f295041c2658f28f49218f38019099292754162734159287c558d,
  0x105745905e83713e780350789b85b2a854bc0a46b84b3a8ac2b29b09af9ae9d09f69f59798f7b3907000910e78a00a8858878841766dd9755847889f31737858e8909b38b378aab179e58b7b2084da34aa8bbf8b37c590510e0a107006b009350,
  0x100a92091417378b27d1a72791a42771a3a409757c58f627a87506b9f84162748ad4158017c527c27a27827617378b00a915a8d92090d27b1c91770a99f216f51aab227d1cb9668e78c689e8298bc8278647e73552ca7e6824838839972835454,
  0x1265ac7a7d9f81773e441d01a4190152473e327b3e571e3cb10e78a8aa858a7c89db2a8b78538efbc184db84b3a8ac9a3a447879fa8f7b39070b3c17099283a85f45297a74d9727cc7e79f97e60366c7bb59c17f831931524681435178d419274,
  0x12782765847910af88c17080541f5921d17fd7c538a17887416e06b2797902dc824a6b80e9a881213d4fe13f51a1415378ed8ecaa28eaaa1b40893a98b3fbc2ab4ac34930b700027cb399fb78717341727600a8e890986db3eb3d8b335178d318,
  0x17c97d09aa13e03c0372467941612400097fa8268258228230007c97f77d003713b79300ab4217678c5847912797908a98b89f3a7685589da758508b6b41a98b3f9f7b10a449ee9fb09f9fc27a8e28749f427c7921a227400a90700027e27c27a,
  0x19979ff9fe9798f7b399fd06614074b45b2d67f97d27cf7e77f08313557f27f87ea7e903679821d9e53853138b38be0003b99bb1ad0a106b3507962288bc38931c8649be0003bd9bb1ad0a106b35479517099285f83a45297a7f6793a2f80b34e,
  0x1823a638129067d22467947cc7e703d2d29029f97e6901036798b85b2a854bc0bdba5aab4ac37ecb3935579a23e38f32e8bb9bdb447037d27cc03d2d29f9901036798354795350796859857b2ab43b3b3c2a03a029b69b59b49d2a01a009b19b0,
  0x17cc8649fbab4a637e69f935579ab459067ec8e280f0a103724779c7919f827b1c99151748050a9a408e99667c559148d8f627c17817216e07006b32079b25882a95f42597797694972e3151658288268a482582210bae06d710d96978055c2cb,
  0x17919159f890d27b1db1770bb9a586c8a08bbb442dd56318e32771d9ba96231b17383a83531974c13e7f605c4592cc55c18110bae06d796732079bb3c071323ab29668e78c685989e858aa289d8548bc853aa18b6a92a59a98b3fb3abbf7e7972,
  0x190624679d32079b966b3c071323858b3f9398e78c689e8bc86435579a7cc9f99fb7cf9fdb4885985789db2a93a843a66a6abc4b8ea34bc3b10a449ee7e79c37e67ec1aa8d203779e40124000983813e79482080b34e7c97d09aa03c03724679d,
  0x17c97c80397a074b14106613d06445b2d67f97cf7e77f003779e80aa2b859857b2a843b43bc484ea98b4ca32bc59f18d2b4a41b2787919f81770bb17479227b1dbb4986231b17386083a9a586c8a08bbb442dc85d45f9c297a79cad3ad2a048d6,
  0x192987f1727a1b4db3eb3da91bc281f9eeb458b39c39832478e29aa0a103713c7a27f67f551ba7987690017742031ca057928ac86d8abb3eb3d84d9f7bbe9fb81f9eeb458b39c398324723e94090f0a10371727a106614074b13d06445b2d6831,
  0x148809e9289f19aa8cc1737a4420a0627a792ab28e789e8bc8643556ae13c7a28248ac86d0397a08ab86b8598e5aa28549e5aa184eb979f7bbe9fba2b9eeb458b39c39838e29aa0a103c2477a32c3900ae281290290189fb4e8f28f827a78b92a,
  0x1a088cc1407a54899319553261db8129029a58a08bbb447039017d2ad3ad2a0496710f947a073e5b3c8f489f93a2477a327a78b929909b508248e59fd0397a08f3b4e9e580aa2b859a7cb2a8f88b3b4fa7bb3b92ab47a92b97b4ca32bc5b4a87f,
  0x15391715389fb9fd8ac17b9d09fab511749f40701417a600513d06b13b06a45e2dca787a08ed13f51b8598ec8eab404930b817080542027a7921737a48ac8ab86d86b9fb8e59fd9e580aa2b857b2a8b3843b43bc4a92a9fbc3bbe9eeb4a09f9fc,
  0x1b5c86db50b37b5bbdcb58b57a37bc8bc7bc3b2eb55b54bc699e1ad7a9765bb99f09d80a47a7894bacb3abc599ea090487ee13c6d403c7a51417a6aa2b4884386d8ab86bb3d8b3b4a856852bc484da98b4ca32bc59f18d27a7420a0627a792173,
  0x113d7aab41a98b5da2bbcab54bc69103519c181403c7ac2c683255917982794db1b1407f60477ce7cb9e6bdcb58b57a37bc8bdba2fbcab54bc67ec9c18149a90397ab2bb7f985e8ee8b2a399109c103a13d7aa78b9291727928e83510fc80a856,
  0x12798e5919b5b7df9e4b0eaa3b2f7ddb34b32b61981854b29a7bb3bb4e8668f89ec92ab95b84a2b9f7bcab18b60b5f87f48809e486095a24814b5e40213e80d4059922471797e724118b13b06a7e65622dd45e2dca787ab9e6bdcb58b57a37bc8,
  0x1b63b38b37919b5b7df9e4bbc7dd993a76b62b61a66a75a6abc8b8ebacb5da2b9f7bcabbfb60b5e1aaa0c9ed7e134c23e80f1407ae051985aaf4522bf7f403c7ac13d7aab148c49a634d96178b9298f39289a538ea0ba0a11ab49b5c9eab50424,
  0x1b38b37919b5b7df9e4bbc7dd993a76b62b61a66a75a6abc8a92bacb5da2b9f7bcabbfb60b5ea09b52a0d80f34c7af86f0b886e86c38ea0ba0a11ab499ea424279981b4e8f838931c9be3556be8249a880e9a63498d07918908739f38ac90ab4d,
  0x195598c8ec8eab404930b8b2c4272848469e0b58aa184baa8a96b64ae798b48d0a6000a5e32231a9bc0a106b0080031717b086f0b886e86c38ea0ba0a11ab499ea4242793206c5827b1b94d80e1407ae9a63498d07918908739f38ac90ab4db63,
  0x1b2c9a63498d07914930b716e86f7b04272849f39198f0b5c7df9678efa2b8d6801890873b5e8ac8abb6386d86b8e68e5b5bbdc7dd9bfb338aa9e3853b43b288b7851b56bdabc3b2eb55a6d98bbc699e23e7b13718f892a4c110432127999d8f5,
  0x1b1cae203c3fd9b88ac8abb37b30bbc8129e39f714540c14140380c13d3fe9443426d3993b58b66aa18b5851b56b0d98b84ebacaa4b10b651ad7a923e7b11aaa0c9ed7e1a0e6c532127924649f99d8f513c7af9559a798c8ec8f38eab4048408a,
  0x18b5a1a932b75bcfbceafbbe007106a0a17b647190c84082783cb72b71b70a1bb6fa1a07c9d317675eb3dbd0993b58b66aa187986606d2f2a1957e19f9c69b89327e3bcfbce848bcd06fa17a16b6bbdd37c3763492b01ac1ab09e06a1787b4aa5,
  0x1b58b66aa11aa773a367b7a1fbd3bac8400a39c8be00a40717b833e4980c390d942a828a197b87a8e589c93ba1ab77bbe84481ca1bb6f1ac07109f7b77b409f3639e43482adb0e44d0449e09e29bf9931aa77b989b7685189d9448ba853b43b28,
  0x1a1a933aaca04b7da47b6d848bcdbe1b7c6dd173095975b638fe88986d86b58a1ba3482ad9e6b3d34e2bf44d044bd04530529bfb338aa8b7993853b43b289b8b769449c68b5a1a932b75bcfbce847b7ba6dbe106b0a17b97b6a5187ab3dbd0993,
  0x19bd9beb1c35b2e48bf3552d245405a45e06f9b80717b8a1f4580617de89e98c8a02b12470a53749818e5b7c911899a8789cae6a1a933aacb75b7eb95840b6cbb6be109f4c37bb32e9bd35b2e445e06f9b898c8a02b1247a8789ca567b9b769c6,
  0x127c9b92477dd2117bc7de98c98193b89989b89c4c37bba937b81ada21374b7c911a99a1a933aacb75b7eba1840b6cbb6be109f7bd6b9b0ea18840827bd6b70b7fb6f4c24bd1ab2117bc3278a98c78a732210fa0686db9aaa749233248c3208be,
  0x17d90a39c8be009e0a47bf19f9b857f2f29448ba8b5a937b8b7ca367bdb769c6a1a932a04b7db6d848bcd7fcbe17be30cb138aaa0686db9a8a8aa749233248c32099a8be9bd9be31a752b1c35b2e43552d295845405a45e06f4580618e589e8a0,
  0x17c01ab7bea04b7dbb4840afbbe07c28050c51757ff0c21710c116f0c049933939512aa937739dfbba06b77d1ad4739d88654c13749cf1ab7bea1aa04b7e84ea59bceae8b7ba6db80b72b71b70a1bb6f0a57c077b866a1f9891ab7bebd3a98840,
  0x100797d980aef911a99a1f98909e7bf0a5
]

def certLeftp7 : ℕ := 0xbdfbddbd4bd1bcbbc9b84baabb0babb91a30b0db78b6eb74b6bb2ba4cb6db18b69b67b0db59b56a34b52b4bb47b46b18b3bb3ba40a6db31b2fa82b24b22a63b19a25b15a91b02afaaf9af2aecaeaa48a98adca34ad1ad0acfaceacdaccacba5aa4cac1a91ab5ab9ab8ab5ab2a5aa27a98a2ba91a25a90a29a7ea34a2aa46a63a44a57a4ca46a25a43a3aa38a33a2da2ba2983ca1b894a187ba9a383fa0ea2084da197e39b0a1683e84481c00084e840827a149f6a11a109438549ee8d60a089d9e39ee9c37ad8209099e58469939e28549ec9a398ba099e18e28e68543718ab9f79c379f75281f86684884335b85288484c32d77486b9e578e8518479f48e68e59e99d58aa9e29bf9e89e496d81c96b02b9e08568b78507d99c39db9d99d69d48e48b697f7de4642c994f81c8e57c689d98080b1dd0987219899a395296881a98b6b99817d92d40b432b11098b8a189e93c89c8942857da9809999951682b00900c700698b94296a72898097e97d91297b97f93c91284796793b08c3fd93a0553ee95a93e96c0022980c58ed71e9600988d68e695d95b70a95491293b8db95194d93c91c7c789825c8e589f89a84394393f93d85a89b93b89392393e8d791189393a84781f9238e98e700890370e0d00768447f98438473178808be84830b85585091184b70320830492189f89a84a8158448a76d692484e84d8a68993274191b584b2d790e8df89b91182084481887b00089280f8d19078578528e42c37f301d8f08ef8f98dc8da8d884881d8f77fd7c606a8b67c68e08588538d97c781a8d38a889e8993bd88f6ae4c07c684c8858838c82861cb1d53283120a08848868b584c8b08a089b89989389284a8017fe8858837fd87a8738778757db7e085b85785284f84d84b84984781e83d81f82d7e07e781e81a8168077fc7fe7fc7e17dc7c90a51ab70b2462b223f3e27b534646f23f2412432457877530071425177b223e09f5ca4c77a814271f00627a7703bf3bc06a62814503b79900078f7532c178c77a24903b0a17877451aa77e3b577c4137761a90270262801aa0fa3686b90ce0d96bc76a00706a1af0cc0cb0ca0c938f36b36135834f2f53ab0a378734617116f4890a53b80a36280000cd47217375b45234c17b0e41cb1dd1ab27d0042b14533bc3b83b53b10711b12b27bb27f17b06f7871ad14003c74b1b11c232e74274313b7456287441420275252430ef6287bb7871ad14209f0ef0093070d92580e447111a3e80c34497362b300800573a3507391041161021010f807173813c7530004181082f913a2102c901225801110b25303429633e0091437231c775338938272127c00527902b02610d21152448871e28b02f71d0a90220210202784054044061ad1791651076bd00730e2451f000009e07014223622222136b3644410a771371005709f70f2ed6d800408f1b17033e423e17731b41708c07117632707109f32300a4181b130430335330c0e600000523431741b6dd2fa37e36335b13c6fa0066e40a41c01bf1a21a13e317817405505e2ca17a08a30b30226a2610180a02280003480041af3021c01a62083552dc11c38300623e0a61c231b31321d3ed2b31ad14210e09f37c6ed00b44243f43d43e2183cb71e23e1aa0a400827c27b5c713d03c00847a3770a10b331c1861ba1a830d2fb23e0021c22f53713831f211c37935e34c3432c40fb06b05652b3851ad2736e431a21323435c3770f11121802bb2d624923e1062281fd38837f36c36d34a00334b0db3c43bf3b22b32f90710b30a032606a1d51a800a42041e41d41c41f6de32a06b0a73896df09d09c31a00238f37c0061761726dd0b137c6dc1710b709f32d3123851781726db00336c1060a41881702d53ff2b606404f0480fb1120f10e60d00db37835d35434234b09f3b93ab3a63a039a3943dc3c614d12f3e03ea0086d940b40840940a4071092ba2bb40240104905034e2c10583566d601201801625826100017916c0092a82b10010470403f73d23d13d00083df3cc3ca3c814214114052414200800504204313c6d41414007526d307a0790786ce1772790022fa3d817517306d3d73d616116900134224613b13f2c903934c1446c61412b603735131414403a2411782c23510036bd0040002712860f91105240060073dd2ca2a905d04134803a6ae13f23e6ad0490400582b22a93481423de3e178600869e
def certRightp7 : ℕ := 0xbd6bdebd5bd2bccb5a84ea92af3adea62b7aa85b79b75a1eb73b5ab6ea98b6cb6ab68a32b2bb3ba35b53b18b3ba33b3aa6aa37b18b109eab0eaf3b25b23b1aaeab18a2f893aeb99616aa82a5aaebad0a4cadda9132689ca48ac695394fab9ac9a80a73abc93aabaa5fab686eaa47c6a91844a92a5a8aaa83a7f84ea2589381ba32a58a46a47a44488000859a3482b8208187fc81aa187e306b82783ca1b937894a1fa04a1da1c83f83d820a0ea18849847a15a13a12a07a0f8537c681c1779bf9e298ba0917384990a9e69e496d9bf9e386681a7c69ee9c38f78ab8434c09098499ee35132780a9f09f79fd8b985488584e38f1798e68e50098509f78e286d86b9ea9d699389d8f09e99e59e084796c1099688558538b68498e49dc9da9d79d57c68ef89e98193335194e9a197d9a38f08a081e35a48631a7da84795384681c9814c27de84b55e35648e4c27de98997e8e597d91132298b9891b197824155434c36117898c98a7da3518a197f93c89c7fd98097e97d7d981a89a17323f84a45420b95b89f03596b96032d93f21000231b81b8c695e10b95a0bb89b9118dc95294e85a91193a89d31489e93d89981e5178db93e8d793c89991194093f93d93b91c84b7c784414293986c20c93623f4ae4647fc91a92d84a48806c31384958b85785289a84d1405bc3808f28ed91284b8437c68a935606c8938928a891238a27527784e55f7f991591289984481a84187c87a89386890b9088f08ef81e45503641e8aa8b75b38e58db8d97c78477537c681d45f85281a8e18598548da8d88d68d48aa8a089b3c38cf34889f84789288488609e32235435759306b48988388585184d0008a189c89a89484e84c7c688b88688480187b80286a17a7d37df85c8588530a084e84c84a84882083e82082e82a82781f81b81780880106a7fd41300035170b0001ad3c60093e171f1790a50093d640740840940a3d23df3e27b21420007a823e3831aa1aa3ca1761c032c3bf3b939477a3e03d127d75b16f3e045458506a3e03d21422773210001ac3b978775b0a500710b1094243e831d5c04bd30f3154132101ae1420071a91a71a51a34cd4bd4ba4b84b447a39a3943d74ae09e09d09c0033b939a3dc3ed4af00900609f06b34e3e13195915972b32b310645327c3bf3b23ab3a039a7423c67433e13d83d73d674414213c03934d3505960712b205700939478700042514d0094ba3dd3c63e13ed2b310a31b2424844b43144b803d32671f1751af1ad00007114003900013d3201a31a71a51a909f17704f3d073602601248104014303d41800541800400910743149972352510d2773e438f3851091b100000342642500471e14331a10b00342b10732010b1091074212432412450007135500040083cb3ca0092b171017331a1ad2a72ab2a90a55c02af17306b51713f14203d36134210831958834c71f2b31ad3892774846e41aa48f00213c48d27a27327d5894855bd4874b800213e5c658c2791744814c64bc00014003717407010e27b27927527371f1ad17613b13f45855816f48748531a31841c3435c53ea37c10a31958931c3153815bd03735a4c616e5cb17127d48c58c38478734823e17213c4893851752b22b12ab2a72a92ad10f0002ae1ad14203c1a800a2341ad0a403a5244c300348e59024534f34958b58524006c58d0715c45ca3774c75c75bf5b95b30394bd45f4547865242b300a17907138338b5bf5c74ba4c232034e35639438e35438837d5d05ca4c05c45b909e0a14b43c83c23bc38558542032331c48f31259258427c27b27727527327917606f00248d00017317116f48907039538217017817448048e38a17500616f17549248838917a17606b0a009f4c113d32324355f24103d45a45245135035734f34d3433494c34bb4b94af4b50033bf3b83b73b53b13ab0a362852a5177877530a45c003c24124324523f00455703924324145045235103745500014110910b10741941d00431c31924655155503645044c10d24914503b21075321300771f20f20d20b00023e10e13a13f14114203d00513f00023f17317116f47b00600a06a06d27f0060c300217b06f24124303834824800505545500135134855804245000100031823e14200924555835500030f10c6bc00300531c32352b0081aa1b103703945944c35503c13d00524403d13f13b14145144d34c1442b57bb00020e534

def expandp7 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 1987 then sym :: acc else
      let shift := 12 * (sym - 1987)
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

def fp6 (x : Fin 5 → Bool) : Bool := (4293844992 : ℕ).testBit (tableIndex x)

def permp6 : Fin 5 → Fin 5 := ![4, 0, 1, 2, 3]

def permutedp6 (x : Fin 5 → Bool) : Bool := fp6 (x ∘ permp6)

theorem depp6 : ∃ x : Fin 5 → Bool,
    permutedp6 (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ permutedp6 x :=
  ⟨wordInput 6, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp6_false : (fun y : Fin 4 → Bool => permutedp6 (Fin.snoc y false)) = fp7 := by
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
      permutedp6 (Fin.snoc y false) ≠ permutedp6 (Fin.snoc y' false) :=
    ⟨wordInput 7, wordInput 0, by decide +kernel⟩
  have reduced := gate_elim 4 permutedp6 false 4
    depp6 nonconstant rotated
  rw [eqp6_false] at reduced
  have := lowerp7 4 reduced
  omega

def fp2 (x : Fin 6 → Bool) : Bool := (18445333370159235072 : ℕ).testBit (tableIndex x)

def permp2 : Fin 6 → Fin 6 := ![5, 0, 1, 2, 3, 4]

def permutedp2 (x : Fin 6 → Bool) : Bool := fp2 (x ∘ permp2)

theorem depp2 : ∃ x : Fin 6 → Bool,
    permutedp2 (Function.update x (Fin.last 5) (!x (Fin.last 5))) ≠ permutedp2 x :=
  ⟨wordInput 17, by decide +kernel⟩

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
    · exact ⟨wordInput 13, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 13, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 5 permutedp2 s depp2 nonconstant rotated
  cases b
  · rw [eqp2_false] at reduced
    have := lowerp3 k reduced
    omega
  · rw [eqp2_true] at reduced
    have := lowerp6 k reduced
    omega

def fp10 (x : Fin 4 → Bool) : Bool := (64128 : ℕ).testBit (tableIndex x)

def rowsp10 : List ℕ := [0, 3, 5, 6, 7, 9, 10, 12, 15]

theorem rowBoundp10 : ∀ r ∈ rowsp10, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp10] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap10 : List (List ℕ) := enc2 4 3 (rowFun 4 fp10) rowsp10

def packedp10 : List ℕ := [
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

def certLeftp10 : ℕ := 0xd23a434568cd0ba0f4067fcd99f33966bce19ab34647c8b8ff0bdf9c818f31de39c658570c617c2778705e25bf784707e0dbf97fafb616c2984b085f0bc582b03dfcbf57a6f2398326004cd8d300e4d8999310da9e1001395b8b5969ad0598b2d64ac52761ae5f1076ced81af00011811a3bc718ece915584a200414004750135ee3a1330db1c01cdad1600092b9654025500089d5746c4019381fa000530051685944e2644a494d24a75542a754c292518a0d3f2b4566bfd5baa755aad81aa9220021c5723a4bc4c229aa58a51403306951177e2793527113954aa889a0dd3caa35e6bc978af420711c02c4440276c2db55008ab957dac
def certRightp10 : ℕ := 0xc618334768dd0da133de6dc719f73be6cce39af34e48c8d79b1c5febe78f6f263ac4f85aff5f6c29836f1004c2784b085f00cd7e70c617c2b84f08e0fc1b82c835fd97c009af0a68a60d2292a9550aea3845089f13a38aff8eaa854ea98524a31442834fcad159aab09416c268024cad780280951a9d6d690788f1ca3a13989aa9c82c4f8a04d95baad4de1a1cc46153ea641b268af6ff0000000080113613625ea789ab9e731181ca06d5b8b5969ad0598b256293b0d6802ef8070736b400a962084bc9ab917364c868d7b3264cd29002596a8c98805274e90cd8d34f00055fcbe3f67e4fb9fd008d540032306a0edb384620441ce7800

def expandp10 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 1504 then sym :: acc else
      let shift := 11 * (sym - 1504)
      let a := (certLeftp10 >>> shift) &&& 2047
      let b := (certRightp10 >>> shift) &&& 2047
      expandp10 steps a (expandp10 steps b acc)

def unpackp10 : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | steps + 1, w, acc =>
    if w = 1 then acc
    else expandp10 5 (w &&& 2047) (unpackp10 steps (w >>> 11) acc)

def certTokensp10 : List ℕ :=
  List.foldr (unpackp10 64) [] packedp10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsatp10 : ¬ FormulaSat formulap10 :=
  check_sound formulap10 ((List.range formulap10.length).map Nat.succ) certTokensp10 (by decide +kernel)

theorem lowerp10 : ∀ s, HasCircuitSize 4 fp10 s → 4 ≤ s :=
  size_of_unsat2 4 3 fp10 rowsp10 rowBoundp10 unsatp10

def fp11 (x : Fin 4 → Bool) : Bool := (65216 : ℕ).testBit (tableIndex x)

def rowsp11 : List ℕ := [0, 3, 5, 6, 8, 9, 10, 12, 15]

theorem rowBoundp11 : ∀ r ∈ rowsp11, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp11] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap11 : List (List ℕ) := enc2 4 3 (rowFun 4 fp11) rowsp11

def packedp11 : List ℕ := [
  0x1bcb790005ac53ca614683a83910c7c9cebc63d8e48f538e3d0e28f30007320ec4101a348018d101833c058cd01432c04800bc4ad901008402bdcffaf6001778fe1fa3f07d8365e11e3780cb8f032a3bcc98ee00066a04435,
  0x15572fd3cabe4575e95bdac5701a958cc15132e542cb75012d53dcb34f4002f88782697c03b9310ec4bc3adefbdd7b6f65eb26c1b6ef44500e71d6c9c95b472d6d9c55b07356e104bd41347f84cc9cd84f9367409934eade6,
  0x1272af568605ce87f89b5ad8957c0449310fe4bc3f602c03946f6e50bd64d89a069892582ff066bf48ca2a13cbfab16fe66c0d97eefd24cbf37e2fbacfbed7d7362003fc1b09ac474ed2ed3bcbd4f0968c4a8c3b401952838,
  0x1c1d7e9265f9bf17dc9a44b27313167df6beb9b0ff1360d913706a410d28ca2d94d8a84ecfb60c5e87f57adfbc16b16fe66c3fc1b09cc4c00b9570466e892b4302e7426c4d0361388960172ae08cdd1249ac47402af836c45,
  0x162ae4d243994b57bef35e5bc99672b5ee97d93c369398a37a8268ff098d84f964e6ce81337a9e5304101bc508956b22183b62aa644ba9f152a303d93888ae4d243994b57bc3644d83b104ffabc26eaece6abacad7ba5f64f,
  0x1077154e7804c3260c04b144f23092d07926d115d2a75273146f7c0886b8632dadc5457bb2d616c2b850021030724041c0ff06e3f41b3543a984c1bc5020ab70e65e31ec7247a9c71e871479c1c886a644ba9f152a303d83b,
  0x16686c19719ec3797136a67c34b68e45e35b67156c5e6ce0730e31058b2b48800041feb4082ad9cde4087e03a38f1616b9ca00e7256b1c75aa7156a5e6ce07301d1038ae0e4815ea0703fc1b9056143f41b3543b79bd461cc,
  0x120f87b0ee5753ea59491cc19a0e88245e0b43faf505bcde410810fc6cf175618ce00633560e1bcb83406500832b1700319519865c691931a06646ebf1320fd4ccbfb3578632e26a4c89830e00319e090668231a206c65818,
  0x18b28ef01623c0313d14b874501a306a418b654f11614bcb97b0c61bcb6b594f5fdcbb946f7620ca178af5e1f5b271a2c9048bc0ee2ae7053ea594928c19a7322f8041fe0f8808466b6781af9e9c9a805b3c5d1faca881c57,
  0x11fc7322faa42ef19934b9f1709cce133b05a330018cf588658031958b83440d8cb0306646c1931aacb8cf3f633ea78b2c604aee645326d8b58a5c92450040030e0093158a12d87ac4f89b12935138a5ca5e2451a4e5cba4c,
  0x14521a306a538c25954fa096cd1848084d1fe131b09f7c297f562e2cc579b14ca012098a80264ecde410800fe6cd185841000083fd839030804141d0fd06cd68f23543b60e8008373e60d50a1c924c71c7dc2821b0d494423,
  0x101262b1425b0f589f1362fc278941b9e926a2714b94b73095dcba4c8b28ef0160170e8a3176610ce94f0a5e6cbd96f302c9c5b8b315e5fc2d855af9c838c7109c03a8c118c1b0fc8ba40c2035a3c8d50ede2451a4e711c4f,
  0x15a2d9c2db5e08d88b0a5e6cbd86331e62cbab2716dfccd87189c03a2031980319959065563618cb8658c90081a3194128d000632c110cf0343340cb35370cbcd361bcb89b5338098c8430e65e32170a0f82678b40080061c,
  0x1356fe86ede032b170e500739a3fe119e1c491551838c106980c7b2801e330018d18ca65c691931a033c0a8cb026fd4ccb2d3318c30d0098c989f14e2fc4a4d449b914739b91dc58296a58f4e4d402a78b2c608c6725699c5,
  0x132eb106700319a03c6580e32a330c98cb65263df8990c50e35184542858c1491e0c358db14e2f06a80712e2a53c5949a893cc2d681f665c698532f618cc798b2edffca19907f8d001019e3411285a7f318c5f496e584f26a,
  0x12cb19cbbaa5426a7d0080200187313627c5184f128373c04d44e62472e93301623c021a306c686da1a1ad03ec559870a65ec3796d6b29ecc194710650cc83fc040d08d2d00e691485a7f318c5f496e584f26a356fe86ede0,
  0x126912c9bc6bc2997710650bd78de3262fc539b9143860f4968c5614cacaff15e5fc2d854049378d6b22f019758e6556319358a34234e18c1d9907f8088d40b06500319e090668236747099a1b04e42e317b984aee7934c61,
  0x197d93f1cc5d2061547e83d6ca7edad9e0000d9d4e2922080de381db6aa0e81d2dc399164e3ad9ce0a312d1058df1988000438f1607fc6ac9d8ab1be61bcb9673246e4997e3175f9bef85167df6beb9b31c5fa4997e6fc5f7,
  0x15a4a62fee5dca24ef3683a1fb1ca2e90309c3f425b603df84c1bc706cd1bb151058de96c3d28d27389318e3acc3784fe9593f6518998893ee4ec9887f25e1fa2fa4d8b28ef01623c0313d14b874519c6f2659c43946f75ed,
  0x147271c929c923e72c85c582970d10c43041f8a1c6a308a8509491e08507d14b1e938ab39b68676d2183269ef6c212daf0446b40f71861a5485dd5016ec5f8a71be61ceb19932c624b99971e634c778e738de6cbd96d6b29e,
  0x1c6f9873ac60c9992f25653c9392323e46c3b91722643c85907205f6ce84123a0834c03f9c6a3084478a2a142c459d732e3cc698ef1ce71cb395aff93bcdad68e68375271ccfe42c2298c62fa4b72c2793545bc4e73003b91,
  0x1cd790702e748ecb106700332c01868820332375999aa7f66af130cd01e32c0719519864c65b97496ca4c7bf1321178aea611fea70fdc233c2a4e39e4d3de7322bb640aad842735b08040a2e8fd8e4d9a3762ac6186b17e29,
  0x15b80ecfb9cc8b2d80281c75b24123a629c3f9d732e3cc698ef1ce71
]

def certLeftp11 : ℕ := 0x33966dcd399f33657caf94f27e4fc217870563ec118531ae32c2f7f711621be784b05e0fc1d7cf07611c1f82f04e07bf57d2ffdf1be57a2f3b988b4e489a9f90da0e4cd8d300f5ed682cf2c2540a6a4100401638c6d8d8005292406cc410ae80014c00962abf0d71884a08311827a25942464c0146ab48c00e6d6c5b55316801aaa550c8c00452002aded6d7b001138339fb510290518907241996513b0d68e918a834fc94d4906b8901a52009c126b2835cbebbe002231334589e55aaa42704042e05906aac157aae3971021e006
def certRightp11 : ℕ := 0x339e04cd59a31c5adcb1953295f4b5b8eb1fe09c7b7eeff633c3783b0fdfdbe979310d7bc2f2fb09107c217f705398c0d80f005ecbe77a41b2534a490638c6d8911495baaa552aa2272923f67f4fbc5a0cc4d8349350120d9cc3920004e14e8044d81a141a7e4f20ed332614ca9ac9b2938aa8016786b530abd570051a600c0019b00f11a2006d0696b557ab789d5ec0143c5944cc9892f4a49014928856ae45c6ac958b1816827e3f200833b96726a35442b454911aef80570cafc9dcbe000010818fd00273c8383900ec8c9c998

def expandp11 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 1504 then sym :: acc else
      let shift := 11 * (sym - 1504)
      let a := (certLeftp11 >>> shift) &&& 2047
      let b := (certRightp11 >>> shift) &&& 2047
      expandp11 steps a (expandp11 steps b acc)

def unpackp11 : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | steps + 1, w, acc =>
    if w = 1 then acc
    else expandp11 4 (w &&& 2047) (unpackp11 steps (w >>> 11) acc)

def certTokensp11 : List ℕ :=
  List.foldr (unpackp11 64) [] packedp11

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsatp11 : ¬ FormulaSat formulap11 :=
  check_sound formulap11 ((List.range formulap11.length).map Nat.succ) certTokensp11 (by decide +kernel)

theorem lowerp11 : ∀ s, HasCircuitSize 4 fp11 s → 4 ≤ s :=
  size_of_unsat2 4 3 fp11 rowsp11 rowBoundp11 unsatp11

def fp9 (x : Fin 5 → Bool) : Bool := (4293713920 : ℕ).testBit (tableIndex x)

def permp9 : Fin 5 → Fin 5 := ![4, 0, 1, 2, 3]

def permutedp9 (x : Fin 5 → Bool) : Bool := fp9 (x ∘ permp9)

theorem depp9 : ∃ x : Fin 5 → Bool,
    permutedp9 (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ permutedp9 x :=
  ⟨wordInput 6, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp9_false : (fun y : Fin 4 → Bool => permutedp9 (Fin.snoc y false)) = fp10 := by
  funext y
  revert y
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp9_true : (fun y : Fin 4 → Bool => permutedp9 (Fin.snoc y true)) = fp11 := by
  funext y
  revert y
  decide +kernel

theorem lowerp9 (s : ℕ) (h : HasCircuitSize 5 fp9 s) : 6 ≤ s := by
  have rotated : HasCircuitSize 5 permutedp9 s :=
    Rename.relabel_size permp9 fp9 s h
  have nonconstant : ∀ b : Bool, ∃ y y' : Fin 4 → Bool,
      permutedp9 (Fin.snoc y b) ≠ permutedp9 (Fin.snoc y' b) := by
    intro b
    cases b
    · exact ⟨wordInput 7, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 6, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 4 permutedp9 s depp9 nonconstant rotated
  cases b
  · rw [eqp9_false] at reduced
    have := lowerp10 k reduced
    omega
  · rw [eqp9_true] at reduced
    have := lowerp11 k reduced
    omega

def fp8 (x : Fin 6 → Bool) : Bool := (18446740745042788352 : ℕ).testBit (tableIndex x)

def permp8 : Fin 6 → Fin 6 := ![5, 0, 1, 2, 3, 4]

def permutedp8 (x : Fin 6 → Bool) : Bool := fp8 (x ∘ permp8)

theorem depp8 : ∃ x : Fin 6 → Bool,
    permutedp8 (Function.update x (Fin.last 5) (!x (Fin.last 5))) ≠ permutedp8 x :=
  ⟨wordInput 17, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp8_false : (fun y : Fin 5 → Bool => permutedp8 (Fin.snoc y false)) = fp9 := by
  funext y
  revert y
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp8_true : (fun y : Fin 5 → Bool => permutedp8 (Fin.snoc y true)) = fp6 := by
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
    · exact ⟨wordInput 13, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 13, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 5 permutedp8 s depp8 nonconstant rotated
  cases b
  · rw [eqp8_false] at reduced
    have := lowerp9 k reduced
    omega
  · rw [eqp8_true] at reduced
    have := lowerp6 k reduced
    omega

def fp1 (x : Fin 7 → Bool) : Bool := (340282365574041565671437268660571340800 : ℕ).testBit (tableIndex x)

def permp1 : Fin 7 → Fin 7 := ![6, 0, 1, 2, 3, 4, 5]

def permutedp1 (x : Fin 7 → Bool) : Bool := fp1 (x ∘ permp1)

theorem depp1 : ∃ x : Fin 7 → Bool,
    permutedp1 (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ permutedp1 x :=
  ⟨wordInput 48, by decide +kernel⟩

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
    · exact ⟨wordInput 26, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 26, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 6 permutedp1 s depp1 nonconstant rotated
  cases b
  · rw [eqp1_false] at reduced
    have := lowerp2 k reduced
    omega
  · rw [eqp1_true] at reduced
    have := lowerp8 k reduced
    omega

def witness : Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [12, 2]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [14, 3]⟩, ⟨.and, [8, 15]⟩], 16⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fp1 10 := by
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [FanInTwo, witness]
  · decide +kernel
  · decide +kernel

end PEqualNP.Outside.V_meta_108271__k10

theorem PEqualNP.Outside.V_meta_108271__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365574041565671437268660571340800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365574041565671437268660571340800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_108271__k10.upper, PEqualNP.Outside.V_meta_108271__k10.lowerp1⟩
