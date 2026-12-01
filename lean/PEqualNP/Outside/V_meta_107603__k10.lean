import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_107603__k10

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

def fp4 (x : Fin 4 → Bool) : Bool := (60648 : ℕ).testBit (tableIndex x)

def rowsp4 : List ℕ := [0, 2, 3, 5, 6, 9, 10, 12, 15]

theorem rowBoundp4 : ∀ r ∈ rowsp4, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp4] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap4 : List (List ℕ) := enc2 4 4 (rowFun 4 fp4) rowsp4

def packedp4 : List ℕ := [
  0x113b45ba012b955516f0392aa1457c82a31414051434097c754e1617c634d34634223e7c51f03420cf2b046d7c40005b23aa1ad0a56ad0057c37c2a004522c67bf44c2b40005565509ff7bd0396a41572107bc15620d15520b15400021253469f,
  0x13fe7da7d9a044047d7a031434087c63427d44261784547d37d22b11f027d19f0007d15b257ea021ac3436b203c1407ce45c4462a413f45d13b45b03c7cd2ce14340b55c17f2447cc7cb7c82a37c635434224624224003623e6b003a7ca4462a4,
  0x100f7e410f01010b00e10900d10700c0007e343d7e27e11af4487e01ac1a81a61a41a20a47df2e77de03b2eb0392e800056946503c7dd0741407dc07313d07213b0710007bd7db2272b04541794267d37d227d1cc0007d15c4590a021ac3556b5,
  0x107c0072527f77f67f57f400030e17847b6ca40c2467f340924340a24540b7e97c623e03c7f240c7f11420057f07efa0813f06c14105f13b05c7ed7eca0745f2df4592cd7eaab97c635a35434623e03603c6c42510047e724ca055160080067e5,
  0x131931521280b00680a17742117942680917417217080880719624680619324119223f19124519400032d2488050058047c0a0a80280180000034f34d3497bd7ff0c71787fe0c01770c5a091710c100036132d17a7fb3e17fa7863d87f917a7f8,
  0x16da21281c38130e4b90f081b0004843b5a0b81934c6d98183f281720a0087f981681521115220f15181481300727f42527c81281181000032632031221280f24c30e25280e71e3cc10e00480d41825e10d01e80c10702a41c267426282a05323,
  0x149f5931d48458443572d484314140655f1858428042471722451717c58025542b934c6d9a158403210aa83f83e83d83c83b83a839838a14835834833832831a1382ea12a11829a10a0fa0ea0d7f2a0c82048509700081f23e81e10e81981d318,
  0x1a1a83a839838a14835833832831a1382e82ca19a18a0da0e825a177f284e821822853852a1681d06d6dd20785037d30584f5851b00004803b1a0b8193486dc8183f21073ef84e84d10c10884c6db0b284b84a84984884784610d4b510948a10b,
  0x181c38130a4b90f081b0003b52b3a2134c6de86847c13d40024086716babba1f3486dc48108e84786310b3f451d13820e84c6db10d01e86220d13c80c86141c2673186daa153210aa84083faba2771d985da1ca1b85885759733183e85683d83c,
  0x1a1686a00834d6e300680a17741e1714158098721728082756e23f310a8713f184e84d10c10600887000820d13c21113920f13886151c25f00031931521220a86f21d86e38331386d58b1c234f6cf34c6de00086c34986b7bd0a186a27d6df212,
  0x18846d57d32756e21790a25542b988388231416b88188087f87ea257f184887b87a7c584687983783583684586e83027d6df82e82f3572d387886d82ba24a238768757d934f6cf826844a0dabba0ea2280484ea1f82182280200034987420a873,
  0x12782748721708081726e936886d8778938268928918258448907d782288f88e7c688d88c88b13e0a186a16f6e81522107bc15100021220c20a88a3f488988821114881681581481352927d42527c811810a2631817232118155d2cc88688547e,
  0x189d1726e916f6e82751b41790992791b689c89b58830a89a89981c4b90f034d6e327d6dfabba1f83c83983aa14832833a1382ca11a29a18898824a28a27a0e7f284e82206d6dd75389687420a1ada1681d3496ea89541d894860a1780780927c,
  0x11b08ad2771ac17508d8ac8ab8aa8a983585082eabca187d7a22a0d84f82182271f8a834887420a873a1686a00816e6eb1dc32628f88a814811a2631416b8a77f154f2a88a68a513c8680638a48a38a23181b78a17d359732f8a027741889f89e,
  0x18b981420f14c52227581152a2870047e72704278b88b78b64b510948a10b49f24716c5512b13221d231a1c0a2fa2e84686e84586d3572d3893a2d8b58448048028b48b38863141ae8b27d38b1885a2c2734144858ae8846e92756e217909027d,
  0x11073ef71f8a88bd8bc00a27542327b4261784ff13c7dc065a0a8a4800a338a24ba3688a18918a08902734138ba88e16e6eb27d1b08ad2771ac8ab8a985084f3496ea83cabfabeabd854a18898a22a317f282206d6dda30852a1681d20a6ec008,
  0x1a0e88f8bf8be1435567c68c317816f2736f02d383c7da7d48a3abf8348a2abe82d0a08c23640a56adabda108767d9a358a18915b31f18448258a08903772ee143556a3488f8bf8be8ba88e47b0787c688d88c16f06b6ee3f210a8b63f51093f0,
  0x12736f003d45b8758927d98444648c85568c7a24827a35a368be8bf88f06b6eea068bc82248c0a575389688d88c16f8bd23e6f22cd8378c609e8c538f4cc1283602e80005c54654593c93bc1ad0a20a00396f14f22468c44ed2434e92414e6844,
  0x14261786f37d282200086b16f8bd27c6f435184f8d43492b70a54748d30a13428d28d1a378b57d9a354ae0d08448258bea068d0a031434088cfa0c23e6f28538ce16f8bd1786f38c23638cd86d8cc8938780367cd6f18cb8ca8c90a16ec071461,
  0x1853a213606fa12d20c7bc12e21112f21313020b12c0008da24a394339a382ee3761f15d12472b046d5b26ad3611288d800049947a3c93aa86b8d70a56f81fd8d637a2fb8d55821a80003aea0b09f06d3476f689542227542327742427942527b,
  0x16fc83c7f27d4a3c834a3b82dac03ab8e18e08df8dea393462b3a2103c6fd39f3b13568268dc82537d3018225851b084f853a213486fc03d7e54462a400947003c8db4088da7c63420061436fb38c8c78265d12498253953378224cd12759d1e6,
  0x113f06ca3d45f2df7ed00034330e24824023e14488b13c03935a7000534512c003c8db4087c634d3198e48e36fb8e21426b84652ed03c6fd3606fa83482d3ab8e18e08df8dea39346a0b06b0a16fe21d38331386e58b1c286d34f6cf34c6de348,
  0x130f07d47b2f08f55b3341ae780b8f3a48880a478f0a46a458ef8a98eeac2a42a41abca40ac1a3ea067ee820a0c57e19f4ae0d07e38e734381f23e81e13c8e614070215f2488c415c24315b24115a23f15900024654b7012a27d954b15d8447f1,
  0x12a224540724340644703c140702ae7a4ea4d8f0a46a458ef8eeac28e9a4ca29a4ba3fa3ea06820a0c7ee8da8e781f23e81e13c8e63437037dc03b8fd4462a254b7018fc31225951a13220c6e58128408fb83a8fa8f98f835a7000048f78f6253,
  0x123e03c90623f38e32f8fa8f98f835a2e056218f4920bc32628f88a81451b9058f78f625330f15eae780b8f3a48880a478f0a46a458ef8a98eeac2a42a41abca0fa06ac1a0c8a771f3e47e38e754a81f81e8e6247704ae88fe8a730e15d7f154a,
  0x1ac7a35a56ac6a5590d90c06345a2d884484355f18590624286770454b2a1343703ae78f289a8f0a33899a548ee90ba53a52a4ca29a4ba3eac67ee8e72b390a81e13c8e623e7076a45571789090009ff7bd0399084079077e92434067c6246240,
  0x14cd1278d49120a54748d38d18d28c77d9a35844a5c7d68d07d58c0a068218cf91188b0a09107d803c8fd4462a2a5b8cf23e7077c2908a07ae78f286087e89b17508d8ac87ba478bb8798b4a5a8ef8f08ec90fac88eea586fe0a534f4b30da8c7,
  0x11068b64b510b49f10948a8447c724086716424316254e70780b8f331a0a0a4888087ba47a2ea5aa5fa5e82ba29a4ba5da28a0e820a0c91000091490a81e88b0a08e613c70b4740a48c23878c78c1a0f8c04cd1278219120004651ad0a0913387,
  0x1a32a2a56218c826842ac1a3e71f919a3991490a24085291813d8e603924670e6e58bc81400925c81181281000032631221210e9171642467cc16624516324316223f16091624054f70c0088b981452227551b9058f78f625c20f47c915417011,
  0x18fe30e15d54a70424670e54f70c8a613c70b8f37ea8807ffa46a54a44a52abc913a60825a06a3fa0c8209108da91681f9209180a08e614070f87191f91e91d91c91b91a00091784080b8fb8f3a4883a880a478fa848a5a8f88f98eda5e35a2e0,
  0x19178408fb83a8fa8f88f935a2df45e06d14070fac18f18f282083f8f386087e7ea17508d8ac85888087b7ffa4747f2f9a2e8bb899a548a9835913a5f8eca61a428d60a134ba32ac7a60a56a068d55821a8a0c90c00081f92092106b09f710ae8,
  0x146570a00947092453469f23f408ac18218e29110a01437127d803c13f03b13d03a8fd44629d0367cd2e83611283420cf4cd9239228c27109130a134b8c7a108c1a608d5825a0690c787a3981f92090d14271187191f91e91d91c91b91a00080b,
  0x109f7152bd45104f7ca7c044c2b4a0a4522c6a622b0ac94ba9289279268c538f4cc1287dd5681945551715571789092447119134648c87120a134b8d590c8c7ac78c1a0fac6a5590d7138b603710b03610903510703443129600292529832d076,
  0x185759733183e83d856a1a83a83883583383182e0a08c27158cd82ca19a10a358cc7d4825a17878a0e82244793089686b92107006d03c03771703f1447d803c13f03b13d03a8fd00014292f6cfac98eca523b6a6392c8e092b92a929896873037,
  0x13808269348259338228f88f9a5509f06d35b7196c47d4abf834abe82da3aa10a0f8c082191103c0360a17184007ca93213b48a24716babba1f3486dc48108e315266418017931903a5041691a6dd81782083f85e8608072771d985da1ba1c858,
  0x18253426fb8c08238218e291193740823e6c614271a821a5593571b1cc3546c49108568385c56f1875a0406d13f06c45f2df7c244b9366f635b719a587180a538f4cc1283602e8a62717a387138c7a648c1a6085fa36ac6a5593514271a3c13c2,
  0x117572041d27200a89427942027b4217d227541e80927c0709408e36c282000947130e6ca17693e466ae92f5a6537627c17a93f8e36c282000947130e6ca17693e07eae92f507071b7da92f80a937822a6537634286b9387120a1342a404ae0d0,
  0x16ee175720a6e71794093f9388f583594b94a82e8cd94ca2ba23aea8cc7daace878a34acda6530f88c0a10371727216cfac94ba3688b34b43568918b28dc94b94a8cd877a2aaea8cc825878a3492f8908b137d300a6894348509694200094186a,
  0x183a94b83c7da94aabf8348cd832833a1394ca12a11a57aeaace8c0a0eacda6530f23e941178722ae88fea3f3221d288671f3e67d388387da2fa2e84686e84586d3572d3893a2d8448048028b48b38b28b1885a2c2754152734144858ae8847fe,
  0x127200a27542327742427942527b4267d280927c951ae89508a77f154f2a88a68a57ca8fe13b063abba3f8a455e2d4a1f71f3e68a38ef7d38a24b43562791da8a18dc59732f8a037d300a6e33027741827541789f89e48f94f94e72193f9388f5,
  0x1a2c955954ad1ad091316f6f48bc8c1a60a5d94017341817541b825a6dab97f9951822acf5961d900047a88d27723e9530060707256ec8bc8177f900925300725230f72293f9519388f594b7da94a8348cd94c82daeaa568c0acda05852952422,
  0x103c95e3f610c6e120c7bc14c1070208b952a28341e27052227184191732718f95031a17995d5562c68a7a2d7f18447f0a087eda0790883983695c95b93495a9339597ea8c97ff06b301ad28a98ef4c29589289579569268c56f84980c15851ac,
  0x196317480817272b26741d01c1088183f48898bc86220d13ca5d86196210c10600800396129653469f00292529795fa5d7f900729a00000896003710c81803610903510703484d95f2e83611287ea8d13420cf8d87c48c7827a0fa70a06acd911,
  0x172e8639668bc870a2781796180971e96d96316e10c96c00310672f96b1ae8adad3a2727541789f96880937d31496307017372e13a21296713920f13800020c20a9661b727a9651b627341458830ea38309275415964954a717d2a6d809381318,
  0x124680618595da2d844a08a079088367ea95b7ff95a8a3ad9a79ad8a2bad7a2c946ad6ad5a74a5cad4959acf95500097185206d1717311c07d387c8ad970ad3a2796e94394280996f31a96307017573041927296b1ae8adad396e94217472b173,
  0x1ada940825a2746497892a977976a7b32231aa7f80827473396b1d28ad98996a89f48f94f94e9887318488a9a7ea7da7c3b098798698598498398298198097f97e97d97c97b97a97997892a977976a7b32297197385217697206d7322c6557179,
  0x120d3f62113f88bca5d96200898c98b417171415274733175730879a8390f8e8a78877854a82ad6945ada940a85adbacf84b98a849915000a7f80800310773400a87c27b1d28ad87a8818aba6e732175730a2ea83a5f8e8a78a2b854a82ad6945,
  0x173499316f6f2992a5aa8ba5ea8aa89a2a7dda88a87aebadc8058c0a0e817a86a6895200099098f9530037391482107bc3f452927d8888bc813815a5d81098c42527c96232031431220c98e73841e17698b41717141580a80987280898d3f7889,
  0x18385c56f18758447c2a07a9295a37aa91309a2c96495595498d16f6f410a87101741926117372e9407eaa909928bb8998b48a98efa8b8eca61a597fba78a8fac7a8eaeca74ace7db870805ad4817a86a689629639941060a098e31473a72f107,
  0x1a597fba78a41ac7a8eaeca74ace8057db9668bcad4870817acfa86962a7f10698e17473c48a8448fc7c2a07a9295a37aa913098998eaa23a2c826a85a31822a689649559623132b38ce10909f07003917173b73831399649f3211ca7d3a1c856,
  0x17dda88a87aeb966ace7db8bc8708058c0a0e817952a86a68962a7f98e10673d0098fc7ee7eba92a3d95a7ed37a2fb8395821a695c7d39348ad999ad389f89e48194e98873b99899793180d41826331473a98d9407eaa9016f6f2a94ac9a8ba93,
  0x1a88a87aeba5cad49998caacf4920ba99a00032185206d17573e1a68559988359978d69318d580d3466c4418263a3c3141ae95c8c67d39348cb87c8ad9998ca970ad396e4920ba99a94394217473ca90879a94ac9a8b90fa93a59a8aa89a3aac7,
  0x183995c93499989e99b85883b8358d68d53462a9a99ad9a93a98a97ac78a695eaeca96a84ad4acf8a500024623e88c17697206d13d73f7ce4007c79327f02471817ef14105f13b05c7ed7ec4596f1a3c7ea95c8c67ff9348cbac9a95ad8a41ade,
  0x1a7f80806d7421ca7d3a1c00032127e27c97359074100685d85883e83b83a8358fa8d68f88d535a2e034670656218d24480640324140213e7ce73fa99ac9a95ad8a9aad7aeca96a84ad40a1976a7b23e88c17697214013a06d246740009a3d7ed,
  0x1a9ea8b8eaa7da89829a9ca9da87ad57fb7dd913a85a6d805a70a0e817acf9607e57f9a658c395300674374024718114105f7ec13b05c8374596f18c68cb38831f590741a99ac9a95ad8ae0a9c98d946adfadaa71a22a70a06acf17573e000321,
  0x1adea82a8dae2ae1a70a068caa6848c0a50008ce0a006d99e006a7117b99d3d699c8ac07131189c89b8808aa89a00038b96d27e27c27a06b7440068ac89c89b8aa89aa6e74232027c42402510673d0047e773927772516f6f247b6ca9409938a9,
  0x15961d917573e27674299ea387443432a254b70127b3e62473e471e3cb32027f0067439407eaa908488a9a9eac9a8ba44ac8a78ad1ad7a9da87ad57fb7dda74ace8057dbad492facf9609a085299f6f18758448be8bf88fa998cbad9a93a98a89,
  0x1844a08a07a9295a959a2c955a3d9547ed94083907132c8827ea95c84a7ff9348488a3ad990ba44ad8a32ac7a82adfadaadc99ead493395299fa685961d95931d0000a9f06d2777470097c5a3d8367ed95b83995a95c95993495593317098b418,
  0x18367ea95b7ff95a8a3ad9a79a52817a7810b0271090267f9a2bad742428000727f946adfada321742951a5c07130899ead437c30395995299fa6827774748008b955000a9f06d17174802b93190210f9a13e49009039019508ff95d8a78767f1,
  0x127617a8729a200907174a28a42602d3221d27d38ad7e410701641926631472e89f98996a89d96899b94098d951a1780938b37d9631749a210e10a10806d0090707490111068b602d8ff9008a795024680618595d876844a2c7c27ee9087bf7eb,
  0x198d89ba2587f88388299c89a87a87b881880898951a278099a396d27c06c07074c7491090268177f900727f10b02742428032174207174a17174899e2777478488a9a7ea7da7ca9cad6ae3ae1adb95299f753a7ba9f06d74b47117698b463000,
  0x1ad7ad6aeba227dba34a6895200085227c74e31a4860a131a8948b78b601980d80c41826541c26e81731508f319098aa2aa117309548130848531107074c06d74b848aa089994ba5f8eaa7da7ca29a9cad6ae3ae1adbacf99f000a9f74d00a807,
  0x110c8180271090171070168868558358d68d542428041926610f9a13e63466c483783932173e3141ae7d327741b96e96a9428c695c8cb934a258ca99997006c74c07132c4920ba48e0b199a94317474d99f7ff848aa0899ad9a5f8ecac8a78abd,
  0x123e74f4479a79749a609a17874a00872932d6cc9a549933e48130816f46148531117546407071b8f08835921d58a3a2558a1c3a6f8a9a9e94b94a9918ee90ba93a5e8d495e913946adf8c7abca81a0fadb82195227c74e93791123e74f0148ff,
  0x11769a946417146216f4612791e32751e12731e01734638835921d559d1e60003603579a807127d7510d082d0a08c53734c110609f35184f3552d23492b78758b5a0445e82aa378d3a358d18d28258d0a038c0a067533d024916d8665501678cf,
  0x13b73aa32d1b08d70a57554549518c09a67c62b09ae75180a27c4548c01794729a67c63603572b003d07175372932d1260094737e2ae54cd92392290e3435b21f009f35b8c7829ae45bd2101af4499a67e034c3432b17521e527a46596000974a,
  0x12b00a48d74af75642785e9b18072751cf2771b51770c5a09aa159332858930d9b0481303a3831c38b1143810f338810839512a37d0e81ae0071ab1264c337d4b93624b535982ba2aa0fa17ae57873d4a254c03738d87c41ad9af59058b3c93bc,
  0x138130aaaa5885842b00a400806b7589bb4497df1ae455aa7aac2a920b2b32079b20a5359aaba44ac8abc944a0faaa37c09f75729c95f8fea3f9b630e0cdaa91afaa8aa72a920b9b2aa6a5ea58342a4c829a377df944ae6ae59a68da7e058457f,
  0x18c7a3aac7ae4a36960aaa59759058b58858458357f2b096c7596e08418bc80fac19c69c59c49c39c29b54b43568b37e28dc8b21afaa87df2ab2389c19c09bf2ad2232a7220aad82f82e830831833832a3a829a579bc944ae609f75782537d301,
  0x14af7562a920baa7aac0a5359aab9b2a44a61a42abc9447e18269a67e058457f30f2b08d709f75a6e5814812811a268bcac19c69c49c39c2aa9aacaab95b95c4ba92892792690e38295a9349c71af0d293337a2fb3762f2a387584af7560a5755,
  0x1a6d8c0a067533d024916d8665501678cf0009c80071ab0ce9c19bfaad82d82f8308320a08c275a0a575c82ca64ae430e2539a67e37e058457f2b08d70091ae75d4737e2ae57c41ad9af3aa1b01ae0090a575c00b2b344a2af4481ae0071ab0ce,
  0x11ae75d0087595911cb5921d585f07175358a1c381b5851b05821a857e19f8f9aae75235a2e33552d23562da34e2c834d2c045f06a8753492b78b53462ad44b040a2d45004e84491214145e8d38d18d27db4479a74088d0a0382ca11a10944a0f,
  0x181381681510b03141725d42528142b2938173120853200a93260bbaa27f77f67f57f449232d48c31b47e2f747a2eea6e32838b11438e11e38810837a0dc3760d14c337d4c63854c03734b234f4ae922aa82af4482ad4472ab4462a94452a7444,
  0x17d2a6d27919b27719a2751992731980009cb38f38a3899ca37c37b37707000957f76027791584780c41c26e10d01931b0a131909880d41826548731548530c81731508f820abaaa1a09a174813039b00009cb38a9ca37ca0207000906d75f004,
  0x132d07057e76275f2791d12751cf2771b52731b359332858930da382ef57f76006f9cc9cb38f38a3899ca37c37b37707000976103188881642b29381542528181341725d3260bb3200a931208549232d48c31b47e2f7817820abaae92eea6e75f,
  0x13854c03734b234f4ae922aa82a74442a94452ab4462ad4472af4482b14498c7abdad0a69ace7873eda659cf0c5abaa09aa14813039b0a170009cb38237c32da0207006d7639ce723178988a662f31770c5a099b0a382ef17b9cd9cc9cb9ca377,
  0x1aafa653c93aa2ac2aa2a82a61b09d03e571e8e36c230e07cabaae92eea6e76327919b27719a27519927319857e76296000976137d0e83810f33830fe38b11439512a38e11e38810837a0dc3760d14b53594b93620714754bb36b4c337d8d84c6,
  0x18aa17709789b8a989a8508994b50e381c8634b90ee96696187010702041e2708418bc80f98cac19c29c59c631a0f9aa99c19bfaad4ba36882f8308321afab05be3c23bf3bc3b79d13ae2b31b017a90d0080a176a0cd7e5823aa9ae500975c7c4,
  0x13ae3aa1b00a209e00976c7682ad43c2a74391aa9d79d69d59d49d392290e76a2ab2172a92167bb3da09f3641afab05be3c93c23bf3bc3b79d13ae3aa2b31b09a80a206b00876b28332210f8a28a18a08ba16e00689c52b14c8898b95222718ac,
  0x177104844d2b713c7d804313f0429db13b45bab17be7bd9dc0449db924ab234631214376f15d2468c415c24315b24115a7e97fa7f9007252ab130e9d99ce7238090709d80079c19bfaad1ab0ce82f83083282d0a08c575c30e253aafa053c23bc,
  0x103c2407746a4a622b09dc55717955116b0003579ff32632231a3193147bd03a2477731877f195d9087ea2434030372af9dcab924140245b06544d049ab23579ff32214213f77286716ba207ee86454f2a87de9dcab90392a9ab27be31414244b,
  0x18a98504b50e386300292528f966a0688a8bc98c7faac19b500058b3bf9d137a32691427e2741ab9a897286900820c77647ca044057d77fa96224620f14213e13c1072417752d8a622d355f185876842844ab9906ab235734924624414213e13c,
  0x19b59d89cf8091ab0a196c06b7777c92b00397069092447742417752477737c244b77113f7729dc14376f9e09df9de9dd27c96b1ae8838818488464c310f88984b98a86284991586110672a9c48b38b28b18854858ae8847f808e8ac8aaa258ab,
  0x19b5849915ab13bf3b781f1ab91881903c03700310777826852113c9c48b38b28b19649548828808488464c310f1770a084b98a4278b88b76e120c77698d87f87e87a87b8795be76ba159c69c58359c2a3b82e82fa41a11ac7ae498cac1ab3a17,
  0x18389c59c28f5832833831a1394cabdad07e98bc8267faa5dab5ace98c9d89b5ab4aaa1ab96c0a177918555e2d42428671798a613c7dc0658a49de98984884648f0b2245178a0a5562c28009dd97087986e4870a04c310f84b4bb0f998aa0e7fa,
  0x196a8a97c534c1b958830e85048108e89981c4850974b50e38634b90ee96196687010777883c7da9df35b1dea1d4479a76fb3436b23556b52771d9a1586085b8592791da1750ba85d85885757f2f285683d59733183ea1aa3877783582e9c683a,
  0x1880000ab79a817606b77d0bc8fb86089b87f88299c89a87b880a6e33100038eab73279a88d759777c00687e1750ba85dab64863174939e2a9131358b1c2aae20534f2c23492b07c65b955655038e3839e13139a88d703777b16b7f1a208649e0,
  0x14921414067d77fa13b48a96234624620f1421090052437800431407ce45c9db13f45da0177b557178909907ab9ab29e63839e19e524624017a92113a8d703824277f18d9077f07ed8fc7ee7ebab135a9e524803977e09495487f89a87b88299c,
  0x17840581407dc0658007c244b2a88a400054f35734f3467bd13a03778345ba012c1892ab134f03a03813b78249113c7d84057c724077f13b48a2437807d79987fa9979629e63839e134620f17a9211098d70380052467810429db03c40313e7ce,
  0x17e2aacaab8c64ba92892792690e37088327341388e59777c9d09b28cb9898ca8ba48c0a516e9a90ba85d85827b1a685783ea1a9c0aa7ae0a378c99e89e7ae6ab999806b77d9c7ace7fa9979d89cfaaa71e9e6ab79e132720f142109070005176,
  0x1a2f58830a8ab27c74ca6e2fa47e086176784ab99988977fa9979c880971e9e6ab79e132720f10907000514278506413c7dc45d14145e45b2dba0178386555016c7ef55d18013b78254e99678103977e35b1de9dd9709de9df27c9651da9c59c3,
  0x183a8fa80d4c611b41826332628f96688a87098c8e8a2684832210f8798999c49c38ed90b90f8eaa52a32ac78bc8267faac1ab3a6d9e99d89b5ab48091ab09f96c10678640384213e7747c28fc7ee9087bf7eba999dc9df9de9dd34c1b99e0885,
  0x19b49c0ae0a379e78999e8ae62b29ec92b3d4aaf7c65bd9a337a32331b3193139a88d703d1437870ba17400699c85dab684a4939e2a913255931d49ae3572db2b121045a06892434d6ff14278588986252026c37b9eb9ea0d999841d01c997931,
  0x131931330e07003d78892527c86f4240259c59c31067867e29b9aab9ba8c6a528eca583435b21f23762f28cb8ca99a17400699c57e19f88284a5931d43572db3426fbab647fa9130a81baae2109d09b32ad20d20b8f647045a068ac18e234d6ff,
  0x17c27eca07ab135434c9e52480397897709e096a9e9a5838293499989e96899ba1bab69df83da1aa3833759d1e6aae2479124648c87879d09b49c0a418278389e79929e8ae69c7a56a312ad2232a72209d89cf0007d15d15c45bd9a337a32331b,
  0x19e3a1a8c7a9aa2aae492f9c7a567e97e89d87f2ab49a6a657d15c438b9e132131393506d78b2a854e1657f18a68a513c868063abb8a4a1fa0e7f2ab23573499e503c03778a04e8449068438427ee7f203d2ad4512bb1459293ce03b2be7ef8fc,
  0x12426b07c534c7893432a29d97e500929c95fa3f9b6aa99b9aab9ba8eea528eca583827ec8fc7c2a07a6278a9343556b59de9e09df85e99998996a27741889e89d96899ba1ba1c9d09b483d8569c085827b1a68579e77d28382ad2232a72209e8,
  0x14c010520f14c52227532027c52a28788787984942402591532210f86f9c490f10678690b8bc8248979d831a0f98489c38999918ed9e9a528ea8eca587799d98c7a11ac7ab97e5a357fa817ab5a569b5ab48da8090a496c1ab78c17f244774843,
  0x178e0eb1a40079baaab8eb8ec8e91afab03b79d11b01aa9ee40313e7748427c28fc9087bf7eb7c59df8853432a2a9947e0869de9dd34c1b99e017677da2f58830a8ab27c74ca6e78b92f7f203d78837b9eb9ea0d931225951a1329ed5c536e8b9,
  0x181743129c9b671f9ef78d8ee09e76c00878fa41a24ad0ab8a0f0000707867907682ad43c2ab43b2a943a2a74391aa9d79d69d59d49d392278e8c7aa3a0f9cfaaa96c78f0079bd1a91039bf9c1abe9bc9ee1ab78ca3aac7ab8a0f9cfaaa96c0a4,
  0x130e2526253921ab3e980e3422a362739371e3e003a3ce3762f47523e106e3d49bd1a91039bf786455a3baaf61b3a862b3a062139b61f39a61d3950003c23bc3ae2b42b22b02ae0a179234b4b20d59bc8cd4af0ca0a33450003ae3aa09e9f0728,
  0x19f5a639f49f38e139062339162539230e2523422a36273932af3ea80e2b13ec03a3ce3762f42b33ee1ab3e971e3e07523e106e3d4aaf61b3a862b3a062139b61f39a61d3950009f27911a40079ee7e17bb3da0a33453b6a639f18e1390623391,
  0x109e7960079bd1a91039bfa3b9bc8cd9f04af7943c39f69fb9f39f99fa97f8e092b9f7ab009e1aa7950cc1a80079ac9aa9f09ee3b6a639f49f39f99f88e092b9f7ab01aa4af794007aa51a39d392290e7929449f09ee7e17bb3da0a33453c39f6,
  0x15bc9fe9267968c7abc7e18260707902b29ec9fd99d9f79fc9da7980018d28d192f34207e7f203d4721787f807cae92f58f594c9bc9d99d07e57e88232ad43c2ab43b2a943a2a743900976c7fa71f9ef795a41a64ae40707909c7a569f2ab4a65,
  0x16b84656b97f280503d472a0e1789a90b11730953616cc7fa17708faa149933e48f32c4853119b69b59c34813089928488991aa78d9e9991aa6
]

def certLeftp4 : ℕ := 0xad5adaacbacaac4ac3a35aa4a35a81a81a85a29a9ba2aa8ca84a34a80a7aa78a77a76a35a06a72a6fa2ba10a68a6da68a6ba69a66a54a59a57a0ca51a4fa49a43a3fa29a14a13a24a2aa00a1da068c19e48589c79c88257c69da9af9a69c99bd9b99b78097e294b9b38ed9ac9aa7e18609a48a999489994895e9458777ff94a82c8258ec9928eb95b8d97ff82a95e94994699194a8c79489479608257db94b9468c19138528ed94a82b97494b8ec8d495e9489449517e99699518c08b494d89794994794582693793c93a93982892d7c98eb7db90f8e88177db7d68a98e990e82880a81a8ef8ea8e99039018ff8f289a82b8267ff8e48f18aa8bb8998ec8ea8e882c8268237e97f083783082a8968d98278978267d78bb82b7d785387a8798928af87785482982589786f87c8778287d286986580185f80785b85985585482680a85180f83682f82c82a8278257d782382181a7c37fc7c27bf7e87e67d87d57cf7c97c07be4b417b23f3af0a31b16281af3bd3b63af3ab7933ab7911aa78d0087bb5b74b27571fc23438e31338108647f37a1b01a81d41c27702ad00076e76d1a91a71a51a34ae1ad3b176876427c06f0003943802b175e45511b1050ee0e30d90d51f51001191180032b10f50eb0e20e11253e922d22b2020063390007540cc0cb0ca0c917517814375008b08a38316e71f27c7467457870ae0060a833025801224606c17433e24938827c23e0057367351732703291710a52ab2a92af2ad2a72b50a362803d1797bb27f17b4647870a175314300027416e27c31737d41a37d00827b30530008c21172d27909427671e72a7297287272d838034a1fd2fa4ba5b84b408200600872472318748117206d34300b44344244143f44043e3df09f08d0a171f71e17917317116f47a00071d71c34703c23f3310090047537163b43b06287871457534b84b409e0056c64ae0a41421ad10d10b10742741600878714270d3120202b370a2ed1ad7093640a106b70837524416a70600970500402b01401301128a25c6c203916532f3801de11d20b0091f22ed0b209708e1270e538737636335a35b35135254e06b18d6ff0063e36287bb14578775320723f6f906b38f06e34a0db0030012a229d6b31591ad3460cf22931e0021433c536e0a524523e09f3dd3e151b5380086ed0fb0ae14341f10610d0470f035f21230951c53947e1ad08c3013002070001654000412d311137a2333244160b90b00960943092120023d700027341f2c105521d3124ff09c27c1781406e50080040001a62f91701d00b032532409f09c1bf1bc31231321d29d3ad06305c23e1421741096e16e03680fb3b51ad03706b13b24716a1692b025f13e26800642700a0b91c81c50a80a50821a231f2fb39f2b31ad0703560e53c910e20b28232902a23300437a1110054030090000bc08633031e6c42fa23f11d2291070db1fd0d038238137036f34b34c3423c13ba3b43a63993943c73e23cd3cb3ee3eb3e527d17700835f1b91ad06d10b3cc02802513201228f2592586d83c801801c6d73d87860706d52436d404f0582b82af2c16cf16f0c30c26cc3e03c817707b07a0790782416c600918c17f1612e02ce2aa0013d33d10030006c20046c10073de7ba6bc0016b913f6b82a40391413d24013ff6b300a3d975227627213d03924914500503703b4027526ae34605504104a0492a934614220f
def certRightp4 : ℕ := 0xadda6aacc175ac57ea7e1aa5aa3a6aa9ba80a8fa8da24a8da85a84a81a6fa52a2a947a75a7396a8a3a41a2a952a2292fa6ca6aa678bba43a29a06004a50a4aa44824a3a839832a32a2ba20a1e7e97e138b9e38239cf9c79c823f9d29cf27c9be9ba9b89a69b544a9b48ee9ad9ab8278209a58798c399294685494782c7ea8e98d491394b8a98ec8369959938c77dd94894794b7fb8d495e94998c95180a8a995e94482696394b8e88d49758ef90b94a8289499459138c08c99407db8bb06a80a82794894694482193d93b51782a92e0388ea8268ed8ea8248258d08998e809e8548258538b48ec8eb9049029008f38808c78548f47db8f289a8488b48ed8eb8e98c78278178258e583983282c8dd06c8548258c18c08a382c8978218818488768b082b8298778237d288787d82a82982581a86686486085e85c85a83b82a8287d210e84183783082d82b8288267e98248222b38037fd7ee7eb7d741313a7d67d003c7c134f35b3e27643b43de3943de7933c13b439f39978739f1a53e909f20c4551fd34a37c5b75c65b934638317733037d34834735634e03d44a75e54b1790070cc0cb0ca0c97643b50a51af4273d83d778638275423f2b23273213183143131a52a91a31a91a70a000b1a31a51a91a732c71f2ab2a72ad17849975027c1a91a71a51a300617a7161ad17116f38b1703cc00000816f3d816f17248c38e3124161652fa1ad0713945d071e27600827510d00631b59200639f72744043f44244143e3df3dd3c770a7233e23d93d86b83d27243eb71c27617431a58a38327538107000a58406b48100851d00a48527c00031932c4300a555e4c74b35b637a37535a35247e1701ad0a11793220b008c0025b32b22b12af2ad2a92ab2a72b54874811ad17707100607b07a0790786f927d1432a90705ca38e2401087164473ad3a639f3e23e13d236335a35100003c38f34617824402b01401301128a25c3e517700500041f31203d36100023f5be0031783464c227d55124524414125910910d10b10742741600813b2474935cb5964c60006ed37703d3223183143603484cc5c64ba4b85bc4b45b800009f2451433cb71f3943c73e23d23ee5b96c65170024cd0705b74b209e03c03903734254b27c0a54af5c438806c6b83c84c100300927c0030a378713f14110e20b34e48f21102a02000444c34c4b85bd38113f14109427917358448037c3c931324144a45a3564c25c738b27349248f17517148438006a06f3eb00a27734f4535bf38313d4872b31ad14252e20e10a00431358308227717359248e17516f27927348658a3823433b645b4582b31ad17800420d0035be4bb3b72b306b0a100500924524355031521152017617927c17327927317516f1712755915833b000023e0a15b84b571f00000832348e42738a1065c64c313a13f24200232731349348d03647f38f35b38935534737b3435cb4c75c54c14b35b74af3c33be3bd3b43af3ab6287bb21300778775371f2b31ad03c5bc58927d0a100410f10d10720d10952f51b41700500610b10900317b00016e27b00956813d14145044c45203700617517349875371f00617517317116f00914324624324524156355d54f03824903b0006c130f10c4131aa1b10002af03636000546403d44700514513f13d23f27a27f7862782740050010093d313c0013d213f0002414ae13b13d14113f44b349144008

def expandp4 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 1980 then sym :: acc else
      let shift := 12 * (sym - 1980)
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

def fp5 (x : Fin 4 → Bool) : Bool := (64744 : ℕ).testBit (tableIndex x)

def rowsp5 : List ℕ := [0, 2, 3, 4, 5, 6, 9, 10, 12, 15]

theorem rowBoundp5 : ∀ r ∈ rowsp5, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp5] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap5 : List (List ℕ) := enc2 4 4 (rowFun 4 fp5) rowsp5

def packedp5 : List ℕ := [
  0x144703e13a86c46e86814347213f46b13d46986634286b03f86a4462ed13b4c503c86930b55519b0392f3ae714347314146f13f46c54e18686634d3468658640e43432258632b04d70005b23aa1ad0a571717cae617b20d17a20b179000212861,
  0x172d291aeb28caea51687787f00f87e10f01010b00e10900d10700c000aea87c87b87a8790008784c04b58771ab72833987603b33d87500056946503c87408014087307f13d07e13b07d00086e872c514462ed13b4c500086586e86d2ed03c468,
  0x117a17006e17673747d07188f08416e88e48788517948c17548317348017147e88d37688c0dc178c5288988800036117a1768875c016e8865c21755c3aec1715c186627c88388221a27a88121827721727521627321527d21c00036132d27e59c,
  0x139317073788717773889159c72d39528a88c8b0af7af64cc3f0af58a9af48a68a5af38a2af2af1af088d89889c0a489b89239389a8914980da89900059d39437689806e177738006897aefaee07089239389188700059d394376361890342272,
  0x173e2488d18d08cf8ce0003b22b38cd8cc8cb4768ca8c98c88c74470428c68c586634230e2408c4005af98c1af88be8bd8bc86d8b38bb34f34d34a34934686514403a14273b0058ba8b91410648b88b78b68b500034f8b486e8b33478b28b106b,
  0x1093b088f7aff8f68f5b07b068f3b058f0b04c558eeaf28ed8ecaf1c54b018e98e8b008e65223763618e52748e41718e38e206d73f8e137a8e08df4c08de73b8c48648ddaffafe8cb8d88a4c53afb86b868afa8d38d200057e34630e89c8cc27d,
  0x19160397401069159149139128d13162aa5861e191127600a91027b1ff90f90e3202c641e2be90d90c90b0032ba90a90931a1a58e08c99089072451a49069055563189049039029019008ff8c08fe8bdc568728fc8fb1435c127d73e8fa8f9179,
  0x192b92ab0d3bfb0cafdc58926925af292492389f9228ebc5786630e89c92106b74323c37d35392091f4b50fa00091e8cd91d348742005b0a91a0369197408fc8fb1790938688ea91886635b35434d34617191727c7410058c2af88bd8bb34686e,
  0x11c657e3458ac4af39cb1173f8fa8f98f78b08f4937b058ee8a58d6b0b8edaf29369358ecc5a06b743934b009338ebb0f8e65223958e58e48e38e217174425d38336e9329314bb93073b34874227c74186d8c486486b92f8dcc5992e92d4c192c,
  0x114494806a03a09f74a00293406d37a88790a8b08e04cc9479463d38df9070003c93bcb1317a1760a40a206e06a944006b1294194093f88593693e06f37c88d93d27d93c06a0707470058c1af98c08be8bf8bd8bb93b86e93a1ca93927b1c8277,
  0x195406b0a174e2523813659535891ee9520003b52b38cd91d34c74d006897aefaee07074788cb1caf6b1b5b3c5f74aaf38a2af2b1a88db1393c14494803a06a74b23294dc5e9498cbb188bc8878fdb17c5d944afec5cc558a1c5b87288db1393c,
  0x117996095f39106a74b8a4b20af2b1aae7b1fb1393c0a414275095e0b195d17309848636d95c95b95a9599580003b791e95793c06b09f74f25d38336e9329314bb93073a34c74d348742876c608aeb0e8aab1dafdc58afb8688d4918866354955,
  0x1afdb25af19699348e9b004983910005225209688e59548e396700806b75474f8d7b25b1a96617748b88d2b317009f07006b27b75308246533f8b0b24965b23af296496389f8c934273cb228c78c68c59628668981ad0a49618de74e8abb2174f,
  0x1934c5a97a4980dac6100097632d89c86e09f06a0399758e137a8e08df9079742b38cd8cc97300497290f97141c2b541e2be4182a3b2731a0b53180ac97096f9392731f12751e927b75396e96d58a36e48636d96c96b95c96a95b8f795a959b26,
  0x198406d98313d75946a98286a2431958c1b2b9818be866b2a97b13a97f34a7580058b98ba45030f44c2fd55519e55119097e97d97c87b3211ad00055c52952051c8b414497b13a03987724775723294dc5e9499738cb9398a4b2927b48b9368a0,
  0x1b2fb14c5399f8a099e87289fb2eb2b8d4b2d99a9998e703b99887899727c99693c98409f99535475a50024299446a1089939922beb2731a1f599199098f4870b498e98d98c966885b2210b50ab2c10d46298998898738337d986b2a211176985,
  0x1b16b31961b37afeb3687f8a5c6410d46251714f98999f8a099eb2eae7af1af0999b2d71f9aa9a99a8878c6309f75b9a446d24146c13e9a375994193f37f9a29a19a075827a4bd2477572451ab23f1a8af955d3208bf8bcc6295b8dcb31b30959,
  0x189c86e91d03717575eb39aee00037627217a88398507175d006b1294194093f00093d17a8839b375c00087c87b9913211ff9b296e98fb389af4819ae9ad0c1b1290b94090a8e04c08de75ab1827d7508871717449758bc06b754b098729ac8b0,
  0x125d90038336d9bf13f5851415a29be16e9bd75e06a9bc75d87606d75c93a88cb1e90ab3eb3daf6950b3cb3bb3a8a4afdc58c5bae7b1f9bb9ba93c9b99b873a8ddaff4ba3cc92d9b75bf25d9259b638336d9239b54870b44850ab98e0009b43b1,
  0x1b273141909098c98ff54f2f19ceb478bab46b459c9b44b43b42b418769c593a06d35e89ab1eb3eb3daf6b3cb3bb3a9c4b409c147b0868f0b04c589b88a0966b3fc5498ab0098800052251c9bb8e49c08e30a100827b7609303134ba3cc9015bf,
  0x1925b4c38136537d3538769c593a06d35e86db3eb3db4bb4ab1d9c48f0b49c5817948f5891eb5851d98a027800ac5a8e7b389afb4088d2b39d223e9d19b907003a1737611f558a36e95bb489303145571a531b2be41f0259cf90e97190d4182a3,
  0x148e27948f17875f173761b528745681c29d427b76027d9d374486d8729ac88c86b96189baf687fb3a10d46251714f9898a78a299eaf299db51b50b4f99a09f75bb2d9997539a99a8878c631767620059cd8b98ba9ca8b68b78f88dcb4e92db4d,
  0x10bf940b53b5474e93927b48b89a97a899b28176762876c6088c90a8aeb0e8ad8af9508aab1d8a98abb2175b96187f51714f99f99e999c66c65b2ec5ac5499ab2db00987c635297641dd5853568db9b79b60003b19559d506db5300a27548d277,
  0x19e19e02ab3170a496f9df87693f9dec608afb579ddb0eb3cb56b1db0cb29b559db9da98ab2bb5099a8e79d97879a896837d95520f9549d89950a17652523813699535891ee95234d718982247190b469c99d798f4850ac9d697e97d97c87b321,
  0x106a76723294dc5e949c56c68c678cb973b5d7658a5b04c55872af2868b507539a99a896837d95520f1ad9848e206d7662d43260d09e5b5c9cf9e41094f49e3900b5bb5a8c035b32f44b2f1b5954e186982b58247190b468b79c99d798f9d6315,
  0x19ac8a099d89b89f868b2d9618e999ab009189e951c37d32db6010e9e89679833547699e734bc5e00047f3ae9559e606b3477680f08f39498ee8cb8edb188ea887b5f9758bc8b3c680a53b4c67b5ec55c5b8d20009763549a78cd86e09f03c03a,
  0x12fd8c824346d44d04e86634924624023e97f13f76a35d9514820a48d09f28cf8ce9d934a7469f134776821116347e0925202b59f0b629ef9ee9ed9ecb273220c78bc3180ac97048e37f8b396c96f9eb8dd8f7aff96995c9eab07b0606a767c9b,
  0x10929f09ef9ee9ed9ec3220c78bc48e37f8b39ebb1690c9eaafe87c8f0afd8ef9708a096f89f969ae79d78e999ab0095c96a9e996837db60b6396798306b76c9a44702454719f3b2b13f76a86634924624014213c13a97f23e76b18f244009550,
  0x19f506b74eb698afb688abb678a48efb55b3fb1f395b60b660a176e74997506b76c3547698bc8b38ddaffc69c649acaf289b89faf0ae79618d4b6551c37d32db608e39f498309f76d86c46e13f46b23e76b13b4f48c0b648ff8bd8fe34776847e,
  0x13ad9b637d76f9acb6a8d587faf298a89f99a51714e8d48d29879a720f1ad10e8e227d77076d03d9f99f894794676e06d7669ac872b6a8a587faf29da9dbb5189f99a8e78d451714e9f70009f695520f1ad10e8e237d76f08896f8931714cc8b2,
  0x1af7951b0e8ad8abb6cb1d8a98f0b49c589698a09c5c5ab2bafa0717718669fc8e59fb9480a106c87717677448d27400a27748e27948f89e27b49088d27c27217977375f897895b6b8938ac8ad8a88a98a2afbb1f9bb8e49b90717717639fab21,
  0x148b89a9b297a899b2817677488c8ad8a9b55af1b1f9fc8e59fbb668770a17751e49b29f28fa90c96b87c8f73141909538c99528ff34d30a54f2f19fd9ceb478bab46b459c98f8b4eb4db4c58735d9b59b19c49b0b409c19b8876179773c6088c,
  0x12471989ed9f29ec8c190c8be98187c3222078bc9918fd5923848b398f8b09ebb168ae95ab159eaafe915b36b71c539c4b70913b6f98aae737e35e8d49888e7b409c1b6e9bb9ffb6309f995b6d48b9b289e07195f0da97ac6100097632d27c9fe,
  0x11b7908a04906b74b73b728a3afb8c88d490445f076903866a022b327b2441ad8cc97f87713b77919d55430f9fd86a8b88ba45231844c2fd0388692f9ae71414715571a455118f86634f8b4917a0119d24475855430f23f4699fd13ca004f49ee,
  0x199138837998f48c0bd98e98d3131d29dfa09b7794c4b2a082f298c23f46944aa07a00779a01b76c6ab31b30b2fc5cc55b70966b1ab51afab6d9888e7b6e9bb9ffa0691610e9e809f00806d77a3b78ce9139148d1912b759f2aeb2cca05246994,
  0x187346b13d46986886614213a23f78075814146f2409a41958c8981866b2a14213a97f34a77c74f8d7b2596617748b89fb789698668e59ff96707006b77b7588aea0b9153202c5913a0a8d19cfb7590e55d3209f290d8af90c4c13d287c5c4269,
  0x130e9bb9ffa068e39f407000809f78235f951b758d09f28ce90c34a30487c8bc99103d3360372f898f92fb3198ea03b3698d927afc17158616f5858a0966b1a98aafa9888e7b6d45e078b7944d04e000a02a0c9868e4b6309f99513f78146e140,
  0x1b788e98e7b6ea0f9bb8e4b638e227b78408e17075c47fa0e77590ab7c950b7baf3b7ab1ab1f9fc8e59fb883948877a0d8e13798e048c0bd90798d9051715a316f5a245806b14077ab6d13f781b5477bb76b17c5dc69c64b70b6faf0ae7b00b6e,
  0x19008d18c05861e18bd27600a8bc8fab098f98b08f8b168f78db8f69378f5afeb7d8f38f2a0d8fb8fc8a5c9b179773af29358ee8728ecaf19348ed868afa933b01866a029688e59d22478e494806d877171785782b528b0b24a0d9668a58a1afb,
  0x12abb2ca108c1a129818be0009fc35b8b424714213a10e9e8a1134a7871069149159129139f237e75c90c90a0032cc8e0a05907906905903902000a023bc3b23572b3a0b95793c8cc03987713b7862ab90ca100032cc981a058ae906915903913,
  0x1b818a5b72c6bb80b70b1aa0d171785868afa8e927b7848e7b6ea0f9bba0ba068e39f499517878948627800a27548427348389e88d9d2276070175788993034972a1341c2b0b7f31819ea0455430fb7e9fd86a9e244c2fd55119097d97c868005,
  0x17849fe9acb6aa1587f27d77051714e9da9db9f79d9b8216d529764b5eb80c5bb2e8d499a8e7b2d000c63a1648c27277388d27ca150059bf13f5851415a216e9bd7889412771e193fa1437f9a29a19a078713b786934b76887b17b74c5db73afe,
  0x18ba92db45925b44381365b435891ebb4287686d27800ab4193a86b9c4b389af9c39c18ae8ac8af8f69b88aa8a88ab956b2174fb83c53c659c57bba1fa1ea1da1ca1ba1a9a8a199d29ba93cb6607078d74f96906aa18789b528b0b24a0d9d427b,
  0x11074c010b01341629c00031b31220a10ea2801141629c0084599cfa27b8910945a10d45fa26312a2514d20c86214e21114f21315020b14c000a24732b88b87b86b5d77107078d8a50a3b85b849a8a199d29ba170b6617678e05b8b686a8dc9cd,
  0x13bf9b43b23b13ae2b327e9d227427295491606d09f797c6c29842b0359ef000327312877a2c45d10aa2945ba27a2610c106008a2b008b8c20f15d211168b8b51f2abb8a90c0072ad0032b900031b31631221220a008a2a01410ca2902641f2c1,
  0x1427031911910b90a2aa109818ae9159138d15861e127600a8fab8fa25c6d31a1a5909a05b7fa128c9908a0490655631890445f0769039019008ff8c08fe8bda01c568f98728f68b0b74b168f78dbc548f3937b73afeb7d753a2e5b74843c93c3,
  0x12a3b2751d159ae645e419018910b93a2bb92b9000031520a108877a3800b2af4b22b14b32ad4b12ab4b02a94af2a74ae2b54491ae4bf89f88da37a360eea35a34b918f38dab06b05afdb02c6ea300007ba5b73132b31ac0a479b8802cb0052aa,
  0x1c6fb91922b0f4b47a4aeaa3a9210a17a500a27b1da96e96d96aa3e9c59351aa7a2a3d89a1a91231a7101b9995aaf5b98920b213ac8a4c58b97af28ecb96b10b95b0f000a3a9214b47a40ea1a40071a31209568ab9743ae1b0b941a81a60a17a2,
  0x1a0a106a4452086a8b82471a58b5556314ba2b4811931b794a43ba1a4292e876926c6092434723034322534b2463552679c58fb1435c18fc2b04beae7a25a3d89aba0c71c70b9930f0e387aa3fb9db6c9569dcb3a1aa7a2b0cb9cb0ba30b9bb9a,
  0x13b22b327ba0b8cc0393177a702f9cf9ec9da9f7b82168b8cb8ab8baeb2b9ba9b8fa25a488eec6d8eda4287aa47ba8a3fb18a46ba79aca35a348f79aba03ba6ba5b5d7a5b914b47a48a5b72afda30ba4ba3c6f933b01a459211ac7a6c6c2c59e5,
  0x198827a7979089069039019008ff8c08fe8bda01038baea4aa495c18fb8ec8f68f38eebad8ed935b18ba7b879e48f8b168f78dbb86bac8f5afeb7dbabc9b8fcbaab96b10b22ae7933922b01753a2e9fb17109f7a83b79138ce8d1914b75912000,
  0x192d88292692517708992492330e7439c5a3d89a86b8afb3db99b4bb3b5b7a4dc5f7a88fc868baf1ac7a6b0cb03c65b9ac6f9228ebb0fa459217a98802cb0052aa427031911910b90a2a3177a7b8f31a1a5556318a25a059098c9904c6d326210,
  0x14d22b52332ad22c2ab22b2a7229bb548247f47a1ac0a506c5b77ab23d37c355b5434037622607135137a2315b923a5b62302b04d73460ef3490fbbb45b27173b0a55bb3a52c72a2e48147f47a0a51ad7aa86c05db0a8b691a87692f8dcbb092e,
  0x1480097933b0fbc0a63ca5c73bb8bbf863b8e8a4bbea5ca3f8a0a4689f1af0f18d49ddbb54b32b31b01ac1a81a61a41a20a55b67acca5b8ec73bb8a5cbb71af0e6377a5b9bc35137a231a5aa59bb4863bb6b0bba3c6f1a74d41a94d51b14d91a3,
  0x1c52888499394a74a73c9dbcdb23b9bbccb4fa637879a89bba70bcbca5bb8c73a5ca59bb4bb6b7abcabc9bc8bb54af0a5a6fca5b8ec73a5cbb8bb71af14a39439406c7ab5b67ac1ad7aac77a59bb4c767a94830a0bc4a68bc3bc2a52bc1a6409e,
  0x19b2c6189e97a88d27c070a77004bd14252c5aeb2b98794c13d25c48e175cc79316794ba9b8f9fea25c6da4787aa42a75bb79aca35a34b919abbcf8dab06b05babb04c55a30a48a31c78b78bcb9df00047e9bba705b77b100a97a27b48bc61176,
  0x18ff8d08fea01a76b763167948b3872a38882a2c9fea289ac360287a75a42ba2a4734c25034823a87a9abbcf9598dab26b14bd2b03b25c54bcca25c718d4a3f0003462b32b1a7809f3127b675cb1cb1baf3628a22b849a82b38839b30a17b548b,
  0x1b91a34a359ab9ea959b36ba58dab5d7b5a770713509dd5b77b18a5b61b35b97c788d4bcb9df0009bba7047e7b89192eb0372e644703e86734271d13a78054b17e866917a792eb44703e34271d13a78054b17e23e00924719824319598134b246,
  0x18dab051770918a5bd2c55a30a48a31c78b78bcb8ee8ed47e7b8a63a45a702b37b906f45a32a13a86c47055f1b113f76a242009b643127b68c08ff8bd8fe8bca79a0103d9f92878b3347230ba234c25035627134823a8728822b04beb2bbd3bb7,
  0x1b918dab060009b43b11b0b9409f7bb09e480a7b1de37c35817a43f27e44006e43e78679e2b37b9a45a707ba78896d93498f4980d8481a7a95e08d27b1e4941a1493fc79316794a38b8fa25c6da4787aa42bb79ac95ab91a34a359aba03b368d9,
  0x143271e44a75244b61b41162b4046213ff61f3fe61d3f9a7ea7d3a1a7c4af0de0a17a21a2007a317bb4440a33a09743ae3aab941a61a409e1a87bd7a21a91231a7101af5a318a77bb4440a53cf9743b73b23aeb940a209e4bb7bc1151a2007a34,
  0x17c01238ab0a0a833a14af0e19743aa0a209e1a97bf9463d30a53a14c01234af0e11a87bd1a71171a51164bb7bc09f7bba317bb4440a33a03bda82bd5bd4bb33f462541b62741c35432238837c6233f503a43806e43e1af45730e2921ab453006,
  0x1a6388d2b1a7806c09f7c33b40a44b48d81ae7bb09e7c18d7b35b9bb96a7da45a397c2c7b16f08447a3409c5a77bd7a74a72c77863bd6c5b06d7baa15a63a7d0a47c0a45a3909e7c11011a67a21a97bf8aa8a7af3b0bb97c7aa7d000a3909e0a4,
  0x1a2b89fb9086bb22ae7a2a2117c598bb93a25ba08e9a3faea3c33b53b1890a8632031631230e2b11ab0a131b7c62c6aeb2ba52816d98900032031b8772117c515a212a1715920f15800020c20aa85c52888b888b2bd8a759acb86b5eb25c7ca15,
  0x1b0a9c98b756232f91a00035b3493261440377c70099cc9082471ba9c955e32656232f876bb08c486434c25034823a9534b910e3192b0356271bdb4c312f3232cc35a27c9209e3bdabd997d327796b6297c9ee0052ab9db9f79d98f09f1a858a0,
  0x1326a3f55f1b10003c33bf3203122b12461ab97b13a0a103c0370082437ca4768c98ca8c89628c68c58c744704286634230ea87005af98c1af88be8bd8bc86d8bb93b86514403a0361427c80098c78c898b71f44d142005b46b582471ba2411b7,
  0x126734b246347230a8786b343225c54ba098bc7030f0e3a3f950b3cb3b9dcb3aaea3c33bf3bc9b43b23b13ae3aa2b11ab0a17cb8802cb0052c5a88a0a9cfa2ca4292e5cb27cba89c85c727135b32e10b50a10d520b7e13c87346d86898bb8e357,
  0x145806b00034927ca0613c13a07097f1417cd3a14af7af0a49467cb09f7c32b04be98b71fa8b7c2927c7dc58c78a7d06d7baa45a8a04686a44b2f113f46c54e1862409a47ca2471a52451a48b85563141410648b5ba2b4811931b7c686da89355,
  0x196d98f98e98d941a1493f936b52bd89aca758b095195ab378d0958b5eafc16f5858a0b9ac808ce98b34a304c7fb79a4523e1ab09f97f13f7ce5a4a8cb1294090a9368e0a84b5d3d30a53f3bdeb204cc148af236033aa15c7cc7e9078e7905bdc,
  0x14462e68768753420e4a8d863a7103d4de0a49283ad9b637da7b1d827678898e8728a5bbe98d8820a17b5af2c82c81941bdc93f0009d217616e07006d37e7d045575243ca8a14486c7cd00034927ca0613e13a07097f13c7cf1033171e427a788,
  0x1584a90a7a8864822767d127b1d2a5c9f5a09936b52bd8a75b8795a9ddb8695894cb5eb0298c8a0b9ac8094a98b3462f2c7f9cebe209f03913d7d200a96e9af89e584a909ae9bd788a15aec8e71aca8fa8e37d9d227417616e07006d2767d1c9e,
  0x192b92a929a834d6927b83c58a91af2b9ab3fc84c7f09f7d3be21421767d41243211ff27a7d1b38a8cb1290b94090a8e090790590213a7cf936b52bd813f7ce13d7d2c85a75b87b16b31b868dab2fb14c64baac7c872c84c7fbe214209f7d31d8,
  0x1b23be5baabcab2ca8aa3fbc0a923478990707b41767d48ad30f0e35b3c5f7d30a54d68a2be5ba3bca8e7a8abe21427d53899e45972109e332713bb5b35b32eb7eb47b58b45b44b43b42b41be49c39c19c527a78ec599b807177106d7b54c192c,
  0x10711777d9c9e4462e6876875a8d3420e4bcdb23afb872c8103d4de00030e954a9692839ca950a54de8a2964af29638c989fbe6c86787a94a93a2e5b330e1ad1437d79283eb9654cd14596332d751be687f0094db0707b41767301427d50a54d6,
  0x177187209f7da8821777d98a5beebaab96c81a8aa45a9a3998879ac8b0b378a5bedc87a2e8e407109f7daa4403c10b03b10903a1070394312df97cbea0dab88be98f2a961437d7a95b23a98af2376347b9689988486187fc71a8a0094dba97bc0,
  0x1395392b9659d21988432d1c28e74cd14756972300046527ba0b91d03c3607de0e43432e6036a4c4de875a8da71bf0b55bcabefa2e4654461ada9c7cc1ad45527d45275243c144c9e000142a9bc9e4462e6876875a8d3420e4bcd03d4de0a4946,
  0x19ceb47b46b589ca9c98b7b44b43b42b419c39c19b8be48cac59a9caf5b1d9c5bf38f0b49c5806d7b5bf28a0c88be0b2bbafa9aa92bdca45a9f013910a2f41629c41e2c031b7931090171070164192a600031531220aa9e7df3f08a55d12898a0,
  0x12477e205d9f38b945030f55519eaa29cd45a32a55f1b397eaa100052042635734d24786e0390037e18802b1005299521161bf5bf40097df32c1c15683383607de3181ec96b8f795395234d30a314190a259098c98ff54f2f1b8e98827a78e9fd,
  0x134924623e97fbf83b78ce91334a30437e75cb7990a13e7cf8e0b0a90745e3333543205631ba55c1ad3272d93202c5aeb7e1c569368b092fb08affa84937b73afeb81a968728a5b72c6bbf7c9fc8487fbf6bdca12bb552e52042a42642527c877,
  0x1c7caa3c5787f10d460b2cbf6a92bdc99abfabf5bc010e00820d7e53a54b2a082f2bf98c38ee94d5821d28c28bf8af4c13d25c48e137a5901ffb76b17c5dc69c64b7ab96872c813122993202c500051b42527b95413e8cc0057e476a24146c866,
  0x18e7a9aa92a8a00032d27c00810e7e61ec8f94850ab1748860c548e38459320716f0ccb5c59721097eaa1aa4bfc7e4bf827a4bd2477e2521161be3c628f78dc9e48db9eb936b30bfbbac8d89eaa848f2a96872babb61b35bf2af29e5a88a0abf1,
  0x19cd45a32a038bae3268b0bff936937bfea848a5b61afc8f2af2a9ca9b177aa7aa6a51bfdaa5a49474c81bf6bdc55f1b10009d213e2437e847024299446f8c8866b2a1417e7004b8910945a10745910d45f99a20a7c420d7e5a16c8abf2c88bdd,
  0x1a9caf2bf3a7789f143473c84aa8a9fc02b59a4513e2417ea005b0a45e333b592409a47e81417e7bf8a01c85c6892fc67a038a5bd2b358f2af2a9c89fc01b2bbaf27b450a9ba9fa8a24744e14344da45aa87cd9f39bf16e7d0c008ce914552195,
  0x1b32c05bff93692fb30b2fbfea84c03c8ababc7dbf7c9fb22ae7861c71aa8bf6bdc45f076902a45240c04016106a440374192a61090304272d310b03642b2dc000327323315a9e7ec7cd9f3b0a45e333038bae32f8b08db92f9378d8c03bab8d5,
  0x1aea9867f18802dfbea7e6c06c6daa8a45aab03c87e10b03b10703910903a00010eaaaa4403c10b03b1090351070344312dfa1397cbea7e60097ec99127a7d1b38a0598f9c1a8cb12940b7f8c990890690a8e0903907a04905a0123faa9bae32e,
  0x1aab27b7f1bdca451077f2a2901c10701b41a2ae3171e410d52010b50aa14c008ce86a34a77cc042417ea1417e7bf824718354b2ea8ac4af39cb1134457e1c9a01c85c68936c67a848f2c8ab5eb03bbe8828a1c08b9ac80ae7bc9aacc8baabbdc,
  0x18f25691c1a9c9d4bf3bd2afcbf2c9faadc57aaabc9a8aa92c8baab27b7f1a63b7ea4513d7f37cd9f39bf13f58516e7d0c008ce9149123162ae41b01bc56c68936c04c67a842411be8f25691c1a9c9d4bf38a5c53bf2c9faadc57aaabc9a92c8b,
  0x1c68a84c6724117f8f2c09a9c9d4bf3882a15a778a5c53a91af2c7cc84a63a8aa92c8baacaab27b7f113d7f3aeaaae03610aa4401e10901c42b2dc41a2aeb7fa041077f2a109818ae91591337e7d098c03886932e93692f03d4c6a84a032411be,
  0x196593e57e1cb9630a57f53b6a81ab5ab4c10c0fbfdc8d34332c247176c0e1ad7f64da008000964a990032df32d1c2c0dc0656933b46533ac6da8da12a718a5628c0cc8ca0b0390a57f558516e7d037f9a29a19a0304b7913e86c7cdc04c56936,
  0x1c15c14c13ab6176c0e2477fa3939c5891887c1217ba1dc8d3941760703617f91459371aa7bb09e7f7a30b5eb351b1a66ca0ab61ac0a47f80e38a81aa7c08a73abab3b85c8e30f1ac0a409e7f70a996c17074f06aa183448f78ad8f45b339c8f2,
  0x1c192477fa89fb228d2c1bab61760390707fd0071af14a1ad148c77a6fc1aabaab8a67c16c8e3953610a57fc1c02449a41bf2411be23f1bd249a93c0a246c194da964c0d465ab97f9a73a72c77a6fc767f81ad7f6a5d3422eac18c09c17a67c16,
  0x17f5a8d1ac007c771af4dfa6fc767fe0707fdb23b9bbcab2b8d2c1bab60391767ff006897aefb6baee88caf65b3c5f7da1ac7f83abab3c90c8fab61760710390a47fe009c861424bd1ab1454cc148a911ac7f80a57fc27b2193947f9c1236033b,
  0x1981a898bd8fe8ca86b54b2eaaf79ddb0ea91c1dbf38abb56b1d3bda82abdbd4bb3a52bc1c91c1f9540390a18024752440098c6be7249a93c0a246143801009c86c0d46533aa8d2477f5a718a58a0bcab2bc1eabb039c1d009c86c0d46533a247,
  0x14981adc0e24680379510d460bf490f1ab0f9a2a97031a0b596f9df9deabf4863729fac2232c1c156833836033a95b95aa25ba0b93932920a1090930f183a12abe9314b50fa91f24677c34f3133492f824547145306444d04f9f38c28c1af88be,
  0x1177a9e06b80539cb11344b54391be98f296596357e1cb3422eac09246803c1dc17ab3c92c8d49847b30fc0e1ad8040688bf13a77ca01b169738cba799368fd06b391b87b15afe9ab4b4ac1946802872c1d143801bc4c25c24ac0a23c0fc23c8c,
  0x1a594b93c64bb3cf4b63bca564aea6a7f81ad8044990d90714db47a0891767ffb92c18aadaacaaa3bdc25c24bc3a67c16c23c26c1fa9e03980602d87e10b01d41b2afa61a5f90ea603160a33200be31209147e34948235b48c37600038937f37b,
  0x1355485367176c52889888499394ca139438238037c178a9e06d8084da964c27753c0a009ac200490f97110d02397241e2c0a5e41c2b731b0b631509b3190ad487370481355485367b5480538812838311e38111337e10737d0fd37a0f1c9da57,
  0x180838812838311e38111337e10737d0fd37a0f1a57a594b93c64bb3cf4b63bca5693ea73a74bd7c9dc767f8aadaacaaabc4c25c24bc3bc2c29c28c26c1fa9e1ac80901810aa440231079922c0a5e97241c2b731b0b631509b3190ad487370481,
  0x109f3eb06b392c314cd14759d21b8a53afc2cc92c30c14c1f3951ad00936080c002a3dc2f8ea06fc8d37a27406a17180b3f04cd147361338a89c59af5b1dc2ebf38a6bc4c2dc2cb85c15c2bc0a56823e9545d080a805176c7bb6b16f08447ac2a,
  0x1c310714dba97b723b0ab4c10c0fc23c91c1f3951ad00917780e338036a4c9f980c394ac580a23f17e5691c1c09aad0398061ac809aaa872a27c31a12a37787c91c1f00924780da183430714db47a0891769d380b9f5b699ddb689dcb67c2ebf3,
  0x18ab9dc8a43afac7a52bb2c8d2741ad1719b98100059e2aa2b0a8b79ca91abff92fbfea03b723b0ac6c0cc8c95403709f80f0059e2aa2b0a8b79ca91abff92fbfec03a95b11343b543914990d9aad03691980603d9f980c47a089a9caaabf3a27,
  0x1b3bb3ac2ebf3ac28a65d1289395811bc4c2dc2cc90c28c8c0091ad8127fdb92c188bc32d7679448fd06b3888b09e4c32937bacb5d810935934933922b5f17780ec8ac318a5b0c8a1ba3c80ae7c1eac8abb00939581189274ea3d8af9dd8eac2f,
  0x1c28c26c1facb0d898d88a888889ca1883aca9287bb0a1813a308d7b351b1ac9a23ca030fa390a48147c009f7bba300a53a18a83b6a81ab5ab4bc2ca0a390a18134db8b289106b74e176737c12874c1924780d1718109f5b6988c8caaf7b68b4b,
  0x1bea0da499394b54340899861ca2acbc33c93394377070177818084accaef47ac2a394aca93e17ba1dc8d394377170070176817c7bb6b16f08447ac2a394aca93ea73a74bd7a72c77c768141ab45317744f71e43610e8091ad812aacc17bc2c29,
  0x1c708abb3bb938a7a3f09f3e3c38acfc2daceb85c8e1ab0a40055ca81c0049da9db9f120d17552e2d5211163107034b935202b1a13acba2632731920a10800381ac2a3948b1170817aca177818a7393ea74bd7c9dbcdb23b9bb3fc95acd8802df,
  0x19f7b82168b8aba9a4787aba88dabfeb8c90e8f2b8b90da258f1a485b69e7a0e8923889e4c6d5ca81cc2f9228eaa3fc393bead2ad1a55acec92c8d2741ac1ab17100581d46287e99ea6120f15d10b01db8c90e4252c551f2ab41b2aab8b90da25,
  0x1ad4a428d9c03a258f1a485b69e7a0e89281fbfc81dc2f922bc8acdb01acb9273b4ad3acec92c8d2741ac1711ab820035a1310881aa25a42ad4a4092e92d956b213e3925926a3f9239249273b4ad3c3aca04924841aba7c06b81f02f9cf9ec9da,
  0x1460bfa20c862822a43211168b8aaeb81aa38a478daba88f5a42a03c6dad487aa3fb06c38ad6ad2a81ab5ac6a22c8e20a1ab10809f8232d09f7a889cfa279daa2632310a10800520f8227bba30b5d813acd8d7b35a31c7ac95ad503510881aa13,
  0x18b59ca356209c3e35a212be4a87592384990bad355201c3dad78d348f0c74870b5c3c90ba14a098e8176747936c33c91c3b38b38838337e37a37632632231a30e17006a07082682093589a8b1ad5787a4ec0a3761ac1718240349cf42a2d910d,
  0x1abdac3bb3c0fb84c9320a1ab1700a110782980124747614282734208a03d4dc17888e088894aef88c893ca138b37630e170071828182246ad818124318024117f54a2eb23faa98692e6a9b8c8befc0a34330e03c142827005b0a141064aa291a,
  0x193eca159158793d93c07082a0c548e37f1729bd0b41770d016f0cc48636d49238806a8261799608289e49eb9e3bdbbd94c312faa4aa1bfc2c595bb4811931b794a0a41f02587fb2e90ac3fb7ca408ada3f950af5b7bb679e5a88c38ad6ad9a82,
  0x19c007182c819a7c1ad7d7a95b1188f0861729bd4ce8a65d1289395399aca1794dc89407082a8df3543232791c78cf34a30844f05745906c57e1cb964be6c27c17ab3c90c8f93d32031630e27293c14382b0bd98d94248d37894148335d06a747,
  0x19d734c1ee98f8f99d64850ac176747be4a87355201c3dad78d390ba14a098e893606fc30c2bc0a388c4037e37d37a37631a31831430e17007006a831462ae646120d46099dacba2620aada82734208a03d4dc178c7b89389488cca137630e176,
  0x18289ebbdb4c312f4b910e97e31b7c5aa1bfc2aa95a920a3e4b572852816d99fae645e427031911a85910a2b10782917182490ac3f951b99b9db6cb98b2182387fadab93bc8ad5c39c7dc58c7aaecc1ea24a7e10820a8320b548637293134f73a,
  0x144c051964c27753c0a3493151438379ae88e09a95d95c95a920b213acbda3b0ac0c90c8f1ab17817016e0a406b314835a4445fb8910745920a832a27a3fad5acba7eadb36d9be16e88e09a95d17309895c06a83195b9328f79534bb119179960,
  0x1392464a498379d796a47e09217674fc799f29d9b821635202b595b8f7ad49ac95a959bfb9ab958b5d3a69dd4b20ee5b779b9f0b27a85a2bada9edb2e20b45a426030b629efa3fadbad5c39b5ec558a1ba3b1abddc41c3617817006b315838300,
  0x117183a83516f0cc4923889e49e3bd9aa48a797c09f3ac0052a1bda31583898a42b035418017a3fadbad5c399278d5c7ac9517806b17083935d8cf34a77ca0123f78013b4f4b648fec429f921bad758334b4820a48b3c3e58a36e34c1ee96b59c,
  0x1b1bb98b213acaa4bfc2a1bda87fbc8c38acfac4bd4c2cc1cca342a4191ab1781700a406d31483b2325b779b8ed9f093690cba787c8f787aa85b7da2b8f2ada9ed98aa9520b45a4260309efa3fa98adbc43376824b01acbb35beeba3b3fc95070,
  0x14850ab17495e0ccb5cb5a35b32e45f83cb588b7c45ab2c14c3bc40c449c006d03734983d07786a91b145ab1c0a14291645f83c7c835520186ba878d30377c790b8e835a2129d7bad98fc3c9d61767b59e49e3bd995a920c3dad7a14a09b1cb99,
  0x11438402e6447042be614283e753ab0c3b38bc4037d30ec449b303783f0648b5c4691a35a212bad4930ccaa29ca35620959238448f0c3c3e9909beacc95dabf91f34983dc45c26c3b38bc4037dc449b303714283e1ee34d73a8f9c3e9904870b4,
  0x1a4c4c644aa07a004f4b648ff868c41c1b34631314291610903654e84277c245471c468c12471988be98123f780c4233691bbefc0a35b34a31714203645f8413729be931acc34f31b95d964452066abf91f349837c27ca138337d31b315c449b3,
  0x1b5483942b035a85a2b9ed42603041e026b624180179ef17183a93eada87f20b45a99dbc8ad5adbc39c9bc7abe0867c1ea24a7e07084405486a44e30813b4c503c9192f323f18554e84214107913f078868c41c1b93b31314210903645e843add,
  0x197ca99c18c47535431ade048c4613f04744a2f603c91933135b84145e84314384003783fc3d941a1493fc799f29d9b821635202b5ad795bad4a099598d9177092b775b779b8f795a9ebb269eab5d3a64b20ee9f031a2bc9e45ca81cb2731483b,
  0x11770da9eb9eac49c48bc843003a889b88be98f2acdad5adb0708440a184aacbb710a3a23c0fb84ab2c14c13ae082c14382b177091b1c47e350171824c70b1b87f98a88ca3fb99ad50708448abb56b67acbaf3b0bba3bcac1ea24a7e0a184a2df,
  0x17d714284cae03aba53a22c8e17630e84d33f8b003c767937b058ee8edb1894406b7439338eab5fc22c98b93b928e9872a96ae0bde3afc3ac0fbfdc30c2bc0a30ea0684c1c22467fb569723872a8734308b47b34803d4dc376828361732178815,
  0x143500672c30e84d09f84ec4c3bdac4c4bc10c0fbfdc30c14c13ae4749354767ba78eb32c2e3b5fbe98fd0a5ae3ae2ae144d71e43500672c8b08f730e84d9378f4ae0c4ab490a3c90c28c21c9617609f84e849c0632d751b930a571771f44d5b3,
  0x1b5a35b32fb59982b469c9313092b779fa9dc9ac8a789bada09f80fa96ca6a91c4c9273afacec1cbc1a94a93ab0c1324623e20a9170373498507373959d38109f5b6988cc128aeb688748af8aab67c198cab4b8a8c2e24744ea9b464a4944d71e,
  0x11438019dd8ac9dc8a8ca6a91c4cb02b55b96b2203bc960a1246853273bdb38b3844c3131593209ae08f0628ca048e0a106d3568523e792638f38db5bb5aae0927628ca04920a106d35a851c6c2999e5bf5aa3bf41ab13b3260d0b5c9e49e3b5b,
  0x1853c3cae40000a106d037326855471244009c46908aa255e3269ca35685248f0c72411b791aaa156232f35a851c3caa4bfc299a88bf59e5aa3bf41ab0f94b50fa970abf91f34985086badaa253130929deb539fa8769ac8ca89b039802a9ba96,
  0x13490fb4b572852816d1aa78bae6770a8520d856a253268553130928768cab53b778aca9b8ab0398029fa9dc8a8c22a96ca6a91c4cbb6b0bba3bca03bc961709b9857c6c2d99e5aa3adaa25bfa98ac4dc4732731220d85632f5631ba35a851246,
  0x1c4dc4752e42a32785c7d75b27171427d887f98ac4dc4c3aba53c0cc93c4fa4445fb8910945a107459a27c4dc4720b85975498999fae677099cada99b06a756b769acc328728b0b6a937c49ca2c4ec4abedca331931596751c85835791f9d6a3e,
  0x13260d0c32937b2649285db5d85e9ac872b6ac4fada20b859c49ca2c4ec4a3b4ab5ac0c1cca3860810170857961c4fc49ca297aae4c4c787c930a185e27e924bac06a756b76c50c329ac872b6ac4fca6c4cbabbedca349209f85d9e02d9a2d98a,
  0x185c9e5bfaaa320cae58583180ac97096c95c06a756b768b08f795a
]

def certLeftp5 : ℕ := 0xca4c9cc99c96c94c8fc8ec7cc83c77c74c55c48c4dc06c21c13c36c34c13bb2c20becc0ac0ac0ac0ac07bf3bf1b96bebbe7b09bd3be1b1abafbe0bdfbddafdaf0aefb96bd0bccbc6bc5bbcbbabb9bb1b8eb9eb95af2b8eb8db03b16b14affb06afcaf2b35b33b32b28b1eb0db19b15b04af0b10b0eb0bae7b09b02ae7afcaedae893785bae0ae4acba548a586199dadf83ca20adcacda4c8d2381a411f71e60d038fa23acbad08d2a7e87fa97a4f80faacab24cca9cac3ab3a9da18a21a4f801ab0a81a7fa4f89ba1bab087daae800a52a26a6b7fb2e3ab8a22ab2ab0a5821ca4ea23a51039722a65ab1aaf183a77aa8aaa95a7ed8f2a8a8848d08f88f5a1d9e08d917586a7e3882a9a152a16a9ba91a158a5a9d8a1a52a21a4e32d9ab8c68c77c98a186b8bca7803e884a3f8a4868a633de0f813a9fe0e6a31a80a5598b8d7a61a76a03a6f86389f7b0884a27a3fa6da6ca6aa69a54a66a65a45a578a2a62971a5fa5da3e0e2a468d5a58a56a53a50a4e86d8e7a4b38d3e3927a15a3812f3648da8f48a1a3725ba2c29399da408ab8a38a0a378ad8a9a3189fa3ba39a27432a3290fa2898a0051522992be45c3999ac9aba22a208a4a178f28a11ba0778d89dd9dc8a00558d49dd8fd1e48f88f58f08f087289f9fc77794f0859611d38ad8a906c9e918a9e80218d78cd7508d794638d13c2121b78ba8ae9dc8a089276388786889f8859c89c79c68ab8aa8d69d09cd9cb8b78db9b79b69b59c289d9518f694f9568a88969b09378d88d59a68e28dd8db8da95898a99b98a8689808ef97787c9588a08f28a28c89288d586686b8a895194f88594a9348b08dc9378a58cd94293889d8b18ac9288a48a291b8b38dd8f48d88f18d78a38ef8ea8e78db8d98d68d589f8d48c28bf8ae8ac8aa8a78a38a089e89d89589388a88488087d87186f86786251c84f46444714384b00084903817283382f3bd2451d43be82110e3af3b63b03c23bd0a38190068168150a372b6286285d03b33af80709e0a335711b3b34131ad3c83613ab51730f3b03ab0a314575327c0007f42e52937f07ef0387e91792b24642d47950712cb7c47e00097537dd7dc7db2e122744f7d839e2497537d64ac4811710001480061aa7cc7c802f7c93427c474f0a53b63b43b33b01ac7be0035851747b71ab7b41041454df14a0073f306d7af0e10e00de4ae0a43bd3b01b162878717b7ad02d02a29d2ca2a572c0ed06a0df3d70003b43aa3af3ab6282b27bb06f7877535b303d03746414379b11900727c10d02713a1040ee4530f934c43f0951ac1aa79f79e1ab11510b0f70f64484b40280002d479679579410979343671e7927916287bb17b78727f17b06f14503b7872b306d21178b78a35f2d444e00819830e06c7832b31ad02a34d34613c1421b33333e251f77813b1ad77605b51c1ad76e3604cc17132d1ce0a40052ab00829801200402f2d02733da52a10a37a09f03427e3e704f00200508e34c2323a745e46115d0a41dc09a0a14bd17127a1444bb00404606f18f18e3252f93de27337f0025a40c50a10981425690b117507127c1780a175f3b123c3523b506d00a4824814801721792893ec7537870002b31ad10e24313d5bb4b634a16300843715715643316c0002ae1aa00824110741e1da37235709900656944a43516845051c27b17010e00800930523e0392b129f00014048848748948a3957563bc75502101809a7501d91d836436535374339509f49039d4760e547375107149816f09935225d23c3c83ad1783a627d1423c31102483d43b94af34d3a51d40f07460a409e0a12b37490bd0ba0a137935e49137e17034674600a3763eb00247f3990d63cc1f734f13c3e73c34b74b34af0a009f42a27e2523883640cd0a43b11dc2b306b07707632e03932203c13e3b730524819801d00402501229800037a26918a1b112732a31f46806f0680610051862f333f5865a31eb3691312520f03d93bf3a50033a74233fd23234c47e0a908e2923444555292b317610c0083883d220135411b1100fa3c73be3ac41640f4034581cb45235f3b71e61061ad06d73d2ed00943d47247447573c06b06805504631f3042f200135404e05b0612f830a31334973a0020851471271062270e53d33b839e39d0033ec42f41d4093f844743144c4434411ad73934708830e08a0870864cb34706b39534a47b1777867360d80d70d60d573217344244b17673027900372c00400029f2c60f812551c00600133a72313f72204104003f14271e14171d00503743c43b75223e7183a120f709
def certRightp5 : ℕ := 0xade004c9ac97c3517bc0fc89ae9bcec75b61c06b8eadebc1c20c37b93c26c1cc21c1cbebc11bb1c0ba9aa9caf2bf1becbe8be3bddae8b9abddb1aa8a872b83b96006af2951af2bc74cdbbdbbb320bb2b9f879b3fa3199d000b04b17afeb32b30b49b0bb04b34b0997993a94e94cb16b14afb89faf7afc8848bcb038c8afd006ae98b00a5ae4a97ae0ac3acbade87f00914017b178ad503886738387934e34b493aafaceacd009884aaeaaa98a06f037ac2a4f0718a7ac4a54a1ba5ba22a1d246a4ea82a80a509acab2a9dabc8d20a5a23aae4cd5680073c8a66a65ab1ab759ca65ab3a52070142a22ab2ab054a8a0a9f8618dc13ba03a9a8729518db8d8a210028f452f9ce13f8d5a9f51aaa0872882a7786303b8a2628a51a20a999ac8c5962342a91a89a7900013b89da638a5884a8a5c64b54c7a843768a2a81a7f867927a628d0937a72a71a150a589f98b98aa6ea5aa6b3c8a55a67a51a24a598d590ea61a60a5e12430ea3f8a4517a57a54a51a4f93a867a4c5965ca8a58a0a4332206b8f58d9a318a034ea3800998ba419508d7a31a159dd9dca30a37a3c1ae99d71fa33a2fa2ca27a2d20d51b52210b4998b0937a23a218f020e8d88d532645f8f495194f8ef44e8859de8bc58692fa039278a58a09669e91738aa17189b5838f69569488e724798441d8f08e51708a509e4924c75975639e29518aa8a206c37c93498a86789e8db9b79b68ac94f8a45be86a9cc9ca8f89c89c79c69c389f8af8ae8ab8aa8a90069b19ab9588d69a79a58b095a9378d999d99c98b8c82468a397890c8f48d59378a58840a08d78d486d95690a95089f94b9368b38dd8db8d89459435b289e8ea8f69299278ef91c8fd8f88da8d98f28a48d68d58eb8d48dc8da8d78a38a08678c38c08af8ad8ab8a88a48a189f88589689488b8850044130058708682107c41767dd7227dc1ac81632c2f217610810d42300934742a1aa31840f42341681642a3fd0a516e0094984484133fd40328941d4091433ac4034804bb4167f40003a133a42f7f432c40f4033f844b43c4527f427c32d30e0084307b771f7b478a44132710613f32320c0a110e43b0a54470710055b271f0a50a144b43d1ab2af3577cc7ad3611724531ac03642714334651d06b00341d41640f4090007870a435709923f27c1774b632c0713951ae4cd1ac1ab1a91a71a33f33a142f41d3f844844c43f17110d1074174254180083123401a54c07914b54b24033fd3f843179e44c44144b3a700133f73a72231331a1aa00000410b32631731371f31506d78717b27c1ac41f2b20071a31a51a91a71b11af10d45500310920d41e00400910f00020b51744743144c44244c44344244143c43b75200200851c17958742a71f03931739534c0a151c2474245830f00461763225624c652a24500527b17745151f27c06c33f14752b51c27510a14031620e31241610810742638a5c600010c2321ad42b38e5ca14129f00017147f37b5b710b10d51e10e3484811ad24675027c1ad3cc10644a13b24524345a5504c25c738b06a14148f48248117013d4870060022b31ad1421724b45b937d3b717027a2772752730980063945d043345545832d2ae1aa0090052483b710652121021320d20b71f20f3222b31ad06d00900402531458a58448117416f75300752371f00027c17214203c24055324403c31931500214227527327727978617700035510910b31417627927748458858417151c0a41790a103c4ae24114349139900617548038237c5be5b817a4b32b31ad5bc4b937f5c55bb39e37a5b75824b23461423eb00339535517516f17348d48317938817634a03927c2274cc06c2750714985be58b11b35a4c64b83d33b83a639d0033c25cb5bd38f3814931715b85853b10a113d13b45e00103b1421404b734a5ba55241a10a1071094170045913893132434c055e35423f45b45845313a24154f03d13f1412795883563803474c25bc4b309e0a13be3af5b637a27348547e00757f75300030e1ad10e0a42695c559012734e34c3484ba4b84b43b63b43b078734375337e5bb5864b627d09f34b03d24624923f24324514314113b13f13d45944f44b03800013f13d13b44c45045234d03707047b36035534b3773434c14b75b34af0a009f3c83bd3b33ab0a36287bb27f06f2b35d007147b32d17917517316f47a00206d35434700600027317517317116f49800617b78717814300a00030f10c72b00300531432152900803603936000546414113f13d14403d00523f13c00114503b0003422414ae008534

def expandp5 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 2145 then sym :: acc else
      let shift := 12 * (sym - 2145)
      let a := (certLeftp5 >>> shift) &&& 4095
      let b := (certRightp5 >>> shift) &&& 4095
      expandp5 steps a (expandp5 steps b acc)

def unpackp5 : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | steps + 1, w, acc =>
    if w = 1 then acc
    else expandp5 5 (w &&& 4095) (unpackp5 steps (w >>> 12) acc)

def certTokensp5 : List ℕ :=
  List.foldr (unpackp5 64) [] packedp5

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsatp5 : ¬ FormulaSat formulap5 :=
  check_sound formulap5 ((List.range formulap5.length).map Nat.succ) certTokensp5 (by decide +kernel)

theorem lowerp5 : ∀ s, HasCircuitSize 4 fp5 s → 5 ≤ s :=
  size_of_unsat2 4 4 fp5 rowsp5 rowBoundp5 unsatp5

def fp3 (x : Fin 5 → Bool) : Bool := (4277205664 : ℕ).testBit (tableIndex x)

def permp3 : Fin 5 → Fin 5 := ![0, 4, 1, 2, 3]

def permutedp3 (x : Fin 5 → Bool) : Bool := fp3 (x ∘ permp3)

theorem depp3 : ∃ x : Fin 5 → Bool,
    permutedp3 (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ permutedp3 x :=
  ⟨wordInput 12, by decide +kernel⟩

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

theorem lowerp3 (s : ℕ) (h : HasCircuitSize 5 fp3 s) : 7 ≤ s := by
  have rotated : HasCircuitSize 5 permutedp3 s :=
    Rename.relabel_size permp3 fp3 s h
  have nonconstant : ∀ b : Bool, ∃ y y' : Fin 4 → Bool,
      permutedp3 (Fin.snoc y b) ≠ permutedp3 (Fin.snoc y' b) := by
    intro b
    cases b
    · exact ⟨wordInput 3, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 3, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 4 permutedp3 s depp3 nonconstant rotated
  cases b
  · rw [eqp3_false] at reduced
    have := lowerp4 k reduced
    omega
  · rw [eqp3_true] at reduced
    have := lowerp5 k reduced
    omega

def fp2 (x : Fin 6 → Bool) : Bool := (18370458448581099520 : ℕ).testBit (tableIndex x)

def permp2 : Fin 6 → Fin 6 := ![0, 1, 2, 3, 4, 5]

def permutedp2 (x : Fin 6 → Bool) : Bool := fp2 (x ∘ permp2)

theorem depp2 : ∃ x : Fin 6 → Bool,
    permutedp2 (Function.update x (Fin.last 5) (!x (Fin.last 5))) ≠ permutedp2 x :=
  ⟨wordInput 5, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp2_true : (fun y : Fin 5 → Bool => permutedp2 (Fin.snoc y true)) = fp3 := by
  funext y
  revert y
  decide +kernel

theorem lowerp2 (s : ℕ) (h : HasCircuitSize 6 fp2 s) : 8 ≤ s := by
  by_contra hsmall
  have enlarged : HasCircuitSize 6 fp2 7 :=
    widen h (by omega)
  have rotated : HasCircuitSize 6 permutedp2 7 :=
    Rename.relabel_size permp2 fp2 7 enlarged
  have nonconstant : ∃ y y' : Fin 5 → Bool,
      permutedp2 (Fin.snoc y true) ≠ permutedp2 (Fin.snoc y' true) :=
    ⟨wordInput 5, wordInput 0, by decide +kernel⟩
  have reduced := gate_elim 5 permutedp2 true 6
    depp2 nonconstant rotated
  rw [eqp2_true] at reduced
  have := lowerp3 6 reduced
  omega

def fp8 (x : Fin 4 → Bool) : Bool := (64640 : ℕ).testBit (tableIndex x)

def rowsp8 : List ℕ := [0, 3, 5, 6, 7, 9, 10, 12, 15]

theorem rowBoundp8 : ∀ r ∈ rowsp8, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp8] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap8 : List (List ℕ) := enc2 4 3 (rowFun 4 fp8) rowsp8

def packedp8 : List ℕ := [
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

def certLeftp8 : ℕ := 0xda3b2f666cad91b1b61ec1d5fafb58eaed4ba7733692d41a7b4a674cd1a6340e6cd23a3b3ce78ceda1341e80ce59ef3be75ce59b72f667cbf8e302602c7790f2165bc8d7cb0860acab9531e5fac4795b08e0bc1382327e4cc6f83f06e08c9d79702e24c718731362ac838f31061fbc189b125fec057ab19e2bc538970ee1bc3385efee12bd57bf0d618c2d80309dfbc057e2f060ec1981efb605c07806fe5f8bef7b2f3de35a2e7a339db00020d21a3a393179aa93945200965c5c4cc994aa0958a22306980900e4cc98ad65a4b3165ac912a274ae2ff56ca201bc56b5a0eed6d7b19a0b0e10d300e96c00452550a90c51898a233ebd8b815ec8e281722d45a0559591389952e24a4921acb10a528c4f09d87e4ac9551da32462a4962abf0da4ee5f25b0db1293206953a1b435cbe001126240005520155a2a3000b5d4ba8c4f377ed680439600557aae55b1061fc3b
def certRightp8 : ℕ := 0xbe5b3b66e69d93b1f626c2d81aff5aeb0d4da934f6a1d23a7f3369cd3399f41680d25a3f44e83cefa16f9681cfd9f33c676ce79bb36668cc194302e03c4791315641c778e2f060cc1782726e05caf91b0860acab95303e4ebc784707609c9f9331e626be57831be43c858f71463ac7189f12e1dbf580483e30c5589b1261cc358630b602bf187b0de19c2f8570a5f60db84af960fc1b822ff2c9c09808335f9bd57b4e65e48922e13483b004985c9b9100e414eda8d89e1a14906712b1454cb924cc9955b2a43151422544953aa5d462884ce9a14d200b5ab2c3390555c00556ab600632d9d2a9548626280031a75ec0480700a00d542724dd1212d9f93f67dc979fd26b19a3145c728ad0fe9353f67e4fb92f8c2e662cc5571ab4541a7e4f311d5a39a5064cdcf0025ac9fa23ab38904c6ef8043364d89dcbe87e715692cc57ea8d5790200e0d8e7907072d5591939

def expandp8 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 1504 then sym :: acc else
      let shift := 11 * (sym - 1504)
      let a := (certLeftp8 >>> shift) &&& 2047
      let b := (certRightp8 >>> shift) &&& 2047
      expandp8 steps a (expandp8 steps b acc)

def unpackp8 : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | steps + 1, w, acc =>
    if w = 1 then acc
    else expandp8 6 (w &&& 2047) (unpackp8 steps (w >>> 11) acc)

def certTokensp8 : List ℕ :=
  List.foldr (unpackp8 64) [] packedp8

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsatp8 : ¬ FormulaSat formulap8 :=
  check_sound formulap8 ((List.range formulap8.length).map Nat.succ) certTokensp8 (by decide +kernel)

theorem lowerp8 : ∀ s, HasCircuitSize 4 fp8 s → 4 ≤ s :=
  size_of_unsat2 4 3 fp8 rowsp8 rowBoundp8 unsatp8

def fp9 (x : Fin 4 → Bool) : Bool := (64672 : ℕ).testBit (tableIndex x)

def rowsp9 : List ℕ := [0, 3, 5, 6, 9, 10, 12, 15]

theorem rowBoundp9 : ∀ r ∈ rowsp9, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp9] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap9 : List (List ℕ) := enc2 4 3 (rowFun 4 fp9) rowsp9

def packedp9 : List ℕ := [
  0x106a686f5e30bd0a814b28d074d51fd03720d79c1a1010663fc190fd062000825e60020dcdb035342d781fb550620014b28d0740e07ebf701a34af280c19e02c6680a196024005e401178ef15e1001778fe1fa3f07d8365e0,
  0x1bd8a48e2a8e38ea3ce4a90396a44823f86a8fe95089d52e2081dacb5181bdcda1e72280dc31f0c657bb18a6ebd76b5398000da4e5fddec524715471c751e725481cb522412f38571fe155b49d1202105af9b61fafdc1b001,
  0x14833051fcb94772d51b4b346a002fb8063322d0cb8b332a2c8c98b17d457802000012b28019594b41b6fb0074bd5ed38df525e1ec9889726a288998a170c7c09cbfb72280dcda1e73e89efa632bdd7cef9323be21b6ef3fe,
  0x18aa7db03e35c0d806fedee0db8d319a5bc0626301066bfc81dc9086be1806fe06bbf78cf0007c7217feff1f57181cef7dfdbf81aefde33bf28ce5e23151869e5da320709865fa3457c7bd2d15fbf15e936dac4dc1a933cb7,
  0x1c1f80d2d15f26e9c6fc57a4c06680319916865c5999516464c58933c1d83706637c8efae0300e652594020000125cd960130009953000600432e0286e70e7b2fade026a240fd92e3fa4e0fc91b3ee46897872c1316d04608,
  0x15918830fe34c678783383700a33604023199794150cf02a32c09b3731cceccbb2d2e6020000052bc00cace1d4e428f0e5f5c95925cf21fc9186f07d7b4b780df5c06c6ab5b0d60cc178ff1f63dbf101df913800b8f324e48,
  0x13037db0d800af4330040054d902503392112998bbc5a266a60dfb60090402f3a8d3957b07290507a0ecd8b2e03271c709c51c03fc1c8fd07108cd735b35aa4c90c553e8e303bdf5c4392b24a602cb9072432801f80320601,
  0x1816a23118fd09a415478ff50c71af60fa38a3d41d9cc206140e58f86ce722179c9c4518507b981257d710e4ac9390724600c818196460bc698cf0f06706e9b60500632e9e8caa7919d794100cb03a6646419318acd4c03fd,
  0x1c678781b86981b7940b0cd02833c120cb04ecb0b5b3630cce8c7e1cc3a9c851df5c959100100000b02dcf21fc4986f21a5b80f5ed2de48c6ab5b0d60cc6f90b1ee1e06e01833c0c8149b2048cd8117a2bd1c80ce0dc04005,
  0x1bf978c9de473900ded640e090402f385020aa48e60073963e07e83838e384e28e08466b9b09bf076731b39c885e7247f8396b66b5499215324cf11621bc07f49c1fb25c7e48d9f72359070445b411154fb606c037f6fe4be,
  0x152e994e403b822020fbaa83f2aa4fdaaa3faaaef0de227001721e02c2183f01a5a2be4dd38df8af49b71ae32bf978c9de47c4a020fbaa83f2aa4fdaaa3faaaef0de22700149ba71af49780340cc87809c85ffbfd0371ae32,
  0x11fe100808561fa150e28fc3963a8e38e86bc6cdb41ce86073e131b4c500ee08e1cbeaa5894aa028990c1bc0ec4392320e45c6b8c89de04c667209c06782415c810041fe154828441fa0fdb49d6202105af9bb20f89f132a1,
  0x138f05a048cd01eca4b2800af49b13000800b054120ce00786ebda5d1a2058668141960899616b66c6180026f4ca66801c143980e9493670a2730039c551c71d479cb5237aed6e2653c9b0e4105826a488200439801c81842,
  0x14360ecd439b13579937c1400400082c13bed86c02c15c458900395f51a462bda714c21dd3689206f03b046094b700b03c4f3db90722df4be181afedeec638f5009c826e1a532c17516408020ff50c41f13e262084007e03a,
  0x10cf0481bc0ec4390722e35c0d7befedee0db817239c82710611239f14719ca6a7331ea94ebb3b04edb42e0ca00633d7b0febcea34e500738f058808561a20586681439a400e28fc1fa151b41ce6585ae181cf54051314462,
  0x15507e5549fb5547f555de1bc57f2f1ddfbf58a543e231faa10e25ec1d672c751c71d040c210ff081098da35e3678a01d9a8bcc41609a96253161006227221fd32c17c109b4495f526a2409787251a46304e0789e7b434002,
  0x1c86a48d6e02c200d80083539ea80a26120cd7fa0d36008ed681ce2d8623fb25839c598af0760dc198830fe3fc7d8f41d0ff8364cd4c1be8b68231403735aa4c90c553ed0a07864bc8b806fecbec66d85ad83a0d3068041f7,
  0x1075074e9836002da42a03539e3f0021015123fe0de2d206a32188fec558a483e2ec598981d2a183803d9496519800c65c0500800001c14c4896e038cf5ec345865f600e9793087771a7d0e6901c375ed38e1c8a84870edf5,
  0x15ea008001cd1e40160ae1d4da249338894c21df0ddf5af696c9a890c4801caf92f0e5825c9a0773486d2dc02c0e1a00106742f18ca20fc0083fe0d901512a860e62d206a32140f0c977ab12e00c8181965e2fc3f8ff1f63d,
  0x494e1152e6ef07b5e0821a4f6e2389c4607eabc1feaf5461a8075076f31c71c27147062d206a32118e2c977ab12defbdd7f035dfbc6707c110ca006cd8c30d1616335700cf
]

def certLeftp9 : ℕ := 0xc8d8f31d638c678a712e14c277b6f55f0c157b6f8e17c2b84f01610c0b7eefce04bf57bef6de958a0e5485ad2670620c801b5a002081600084f15b2c50da7204d07f4beb499194027c258931240fc85cfe1fb0044c5692c80da1ad082113ea9249dcbe804859224010cc1a51cbfe97c0020025b7fe98002a544d69680024e47c8d2ef9cd4cc995325ac206fe068bf64d8ab5563f2
def certRightp9 : ℕ := 0xc557831de39c6d886f4e15c2d812f5df9c0b7ef0ce18c2d85309611c1782b00605bdb7c25f5ea48899482a648207209c8344cb042d6809200a7d0023e4736b1372641a6951ff9fb3ee4bcfe9f926b18a2c3900cd0060024e47c9adccc6171ab45ff26b0d2e69659333f60096286d4d4ffc98806bbe66c9b2d62772f9fb2d2590afd2d00739e41c1c800008d5401b23406804ff939

def expandp9 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 1504 then sym :: acc else
      let shift := 11 * (sym - 1504)
      let a := (certLeftp9 >>> shift) &&& 2047
      let b := (certRightp9 >>> shift) &&& 2047
      expandp9 steps a (expandp9 steps b acc)

def unpackp9 : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | steps + 1, w, acc =>
    if w = 1 then acc
    else expandp9 3 (w &&& 2047) (unpackp9 steps (w >>> 11) acc)

def certTokensp9 : List ℕ :=
  List.foldr (unpackp9 64) [] packedp9

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsatp9 : ¬ FormulaSat formulap9 :=
  check_sound formulap9 ((List.range formulap9.length).map Nat.succ) certTokensp9 (by decide +kernel)

theorem lowerp9 : ∀ s, HasCircuitSize 4 fp9 s → 4 ≤ s :=
  size_of_unsat2 4 3 fp9 rowsp9 rowBoundp9 unsatp9

def fp7 (x : Fin 5 → Bool) : Bool := (4293961728 : ℕ).testBit (tableIndex x)

def permp7 : Fin 5 → Fin 5 := ![0, 4, 1, 2, 3]

def permutedp7 (x : Fin 5 → Bool) : Bool := fp7 (x ∘ permp7)

theorem depp7 : ∃ x : Fin 5 → Bool,
    permutedp7 (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ permutedp7 x :=
  ⟨wordInput 5, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp7_false : (fun y : Fin 4 → Bool => permutedp7 (Fin.snoc y false)) = fp8 := by
  funext y
  revert y
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp7_true : (fun y : Fin 4 → Bool => permutedp7 (Fin.snoc y true)) = fp9 := by
  funext y
  revert y
  decide +kernel

theorem lowerp7 (s : ℕ) (h : HasCircuitSize 5 fp7 s) : 6 ≤ s := by
  have rotated : HasCircuitSize 5 permutedp7 s :=
    Rename.relabel_size permp7 fp7 s h
  have nonconstant : ∀ b : Bool, ∃ y y' : Fin 4 → Bool,
      permutedp7 (Fin.snoc y b) ≠ permutedp7 (Fin.snoc y' b) := by
    intro b
    cases b
    · exact ⟨wordInput 7, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 5, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 4 permutedp7 s depp7 nonconstant rotated
  cases b
  · rw [eqp7_false] at reduced
    have := lowerp8 k reduced
    omega
  · rw [eqp7_true] at reduced
    have := lowerp9 k reduced
    omega

def fp11 (x : Fin 4 → Bool) : Bool := (65248 : ℕ).testBit (tableIndex x)

def reorderp11 : Fin 4 → Fin 4 := ![0, 3, 1, 2]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem sameTablep11 : (fun x : Fin 4 → Bool => fp11 (x ∘ reorderp11)) = fp5 := by
  funext x
  revert x
  decide +kernel

theorem lowerp11 (s : ℕ) (h : HasCircuitSize 4 fp11 s) : 5 ≤ s := by
  have renamed := Rename.relabel_size reorderp11 fp11 s h
  rw [sameTablep11] at renamed
  exact lowerp5 s renamed

def fp10 (x : Fin 5 → Bool) : Bool := (4294748160 : ℕ).testBit (tableIndex x)

def permp10 : Fin 5 → Fin 5 := ![4, 0, 1, 2, 3]

def permutedp10 (x : Fin 5 → Bool) : Bool := fp10 (x ∘ permp10)

theorem depp10 : ∃ x : Fin 5 → Bool,
    permutedp10 (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ permutedp10 x :=
  ⟨wordInput 5, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp10_true : (fun y : Fin 4 → Bool => permutedp10 (Fin.snoc y true)) = fp11 := by
  funext y
  revert y
  decide +kernel

theorem lowerp10 (s : ℕ) (h : HasCircuitSize 5 fp10 s) : 6 ≤ s := by
  by_contra hsmall
  have enlarged : HasCircuitSize 5 fp10 5 :=
    widen h (by omega)
  have rotated : HasCircuitSize 5 permutedp10 5 :=
    Rename.relabel_size permp10 fp10 5 enlarged
  have nonconstant : ∃ y y' : Fin 4 → Bool,
      permutedp10 (Fin.snoc y true) ≠ permutedp10 (Fin.snoc y' true) :=
    ⟨wordInput 5, wordInput 0, by decide +kernel⟩
  have reduced := gate_elim 4 permutedp10 true 4
    depp10 nonconstant rotated
  rw [eqp10_true] at reduced
  have := lowerp11 4 reduced
  omega

def fp6 (x : Fin 6 → Bool) : Bool := (18446743664827826176 : ℕ).testBit (tableIndex x)

def permp6 : Fin 6 → Fin 6 := ![5, 0, 1, 2, 3, 4]

def permutedp6 (x : Fin 6 → Bool) : Bool := fp6 (x ∘ permp6)

theorem depp6 : ∃ x : Fin 6 → Bool,
    permutedp6 (Function.update x (Fin.last 5) (!x (Fin.last 5))) ≠ permutedp6 x :=
  ⟨wordInput 18, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp6_false : (fun y : Fin 5 → Bool => permutedp6 (Fin.snoc y false)) = fp7 := by
  funext y
  revert y
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp6_true : (fun y : Fin 5 → Bool => permutedp6 (Fin.snoc y true)) = fp10 := by
  funext y
  revert y
  decide +kernel

theorem lowerp6 (s : ℕ) (h : HasCircuitSize 6 fp6 s) : 8 ≤ s := by
  have rotated : HasCircuitSize 6 permutedp6 s :=
    Rename.relabel_size permp6 fp6 s h
  have nonconstant : ∀ b : Bool, ∃ y y' : Fin 5 → Bool,
      permutedp6 (Fin.snoc y b) ≠ permutedp6 (Fin.snoc y' b) := by
    intro b
    cases b
    · exact ⟨wordInput 11, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 11, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 5 permutedp6 s depp6 nonconstant rotated
  cases b
  · rw [eqp6_false] at reduced
    have := lowerp7 k reduced
    omega
  · rw [eqp6_true] at reduced
    have := lowerp10 k reduced
    omega

def fp1 (x : Fin 7 → Bool) : Bool := (340277167889665317638648464012986023936 : ℕ).testBit (tableIndex x)

def permp1 : Fin 7 → Fin 7 := ![6, 0, 1, 2, 3, 4, 5]

def permutedp1 (x : Fin 7 → Bool) : Bool := fp1 (x ∘ permp1)

theorem depp1 : ∃ x : Fin 7 → Bool,
    permutedp1 (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ permutedp1 x :=
  ⟨wordInput 40, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp1_false : (fun y : Fin 6 → Bool => permutedp1 (Fin.snoc y false)) = fp2 := by
  funext y
  revert y
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp1_true : (fun y : Fin 6 → Bool => permutedp1 (Fin.snoc y true)) = fp6 := by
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
    have := lowerp6 k reduced
    omega

def witness : Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [10, 13]⟩, ⟨.and, [6, 14]⟩, ⟨.or, [9, 15]⟩], 16⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fp1 10 := by
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [FanInTwo, witness]
  · decide +kernel
  · decide +kernel

end PEqualNP.Outside.V_meta_107603__k10

theorem PEqualNP.Outside.V_meta_107603__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277167889665317638648464012986023936 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277167889665317638648464012986023936 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_107603__k10.upper, PEqualNP.Outside.V_meta_107603__k10.lowerp1⟩
