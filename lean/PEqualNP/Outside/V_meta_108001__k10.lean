import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_108001__k10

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

def fp4 (x : Fin 4 → Bool) : Bool := (65152 : ℕ).testBit (tableIndex x)

def rowsp4 : List ℕ := [0, 3, 5, 6, 7, 8, 9, 10, 12, 15]

theorem rowBoundp4 : ∀ r ∈ rowsp4, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp4] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap4 : List (List ℕ) := enc2 4 4 (rowFun 4 fp4) rowsp4

def packedp4 : List ℕ := [
  0x18741ac0071af0e68732b270b1ab0e2ae58713f01a91441a71431a51421a314109f3ec86d5d05b287030e1b00a24cc70c00b86f2ad4b02a74ad2af4b12b14b22a94ae2ab4af86e1ae4be86d0a52b270b17c21086c17b20d17a20b17900021286b,
  0x188924823e037728291ae828cae751688688500f88410f01010b00e10900d10700c00088300188288188087f00035534887e87d2ed03c46744703eae646887b14146d87a8798783578778760e43432258758740005b23aa1ad0a57152253420e4,
  0x145430faea30b87b14347555919e03b89c89b88eaeb88d24772a47589889789624318e89589413b0451410648935552fc4512fb5512f344d2f2457316aea72887dae989087888f88e31c88d3557291a924088c19e88b2431aa88a55c31d000355,
  0x159d39427b07073219355619831a2a98a78a621115952029f31819055418c8a520d45a8a430f18354b17e2464f313a8a346d87a13d46887987b8a28a1aec20b45989e41801288389d31410923f72e00589513d04613b04514105d4512fb44d2f2,
  0x12774842754832734824980d88b586d3943863618b417573508a1788b34cec0e8ae00037634227a17a0717348b3088c0e8ae07073259c21a8aa8a886d39437632d89930e27b7338ad0d81730d78ac16f0d54993938abaed8a806d39517748a86d,
  0x138638034232d899af15d073821c27c00a27921827721727521627321500036127e27a59c73700a27d21c27921859d393af03558b68a927748127548027347f4980d78b786d3943803618b417373639359c21c8ab27c00a06d3708b68a9279485,
  0x148d0bb4860a048008e000c0f27a8c38c28c117173a0dc1788ad0d816f0d51770da1730d78ac00036132d17a8c08b30da1790dc8ac16f0d5499393af039559c73717373617573507173427b7338bf4cc70caf4af3af28b6aed87339528a86d5b2,
  0x1b03b02c12c11c0f8e38e28e18c117873b72923f46703d2ed44703eae657a8e027800a13f5851435c01415a227d1ef58d3664880a98df8de2771e12751ce2731cd8dd8dc8db8da8ab8d98d88d78d6affafe8d1afdafc8ccafbc10af88b68a9af7,
  0x100a2774842754832734828b6b058b48eb48c27400a27748d27948e27348b8b627d49086d8b48ea00188103d2ed03730b8e944703e55919e8e88e013d56813f5841435bf1415a127d1ef58d3668ab8d94880a848008d16e8e773a8d5b048cfafc,
  0x18ea8b67878e4c0f27a8c38c127c74048127600a27548027347f8b6b0527a27807017373fc168f7b1003c729876c578abb0bb0406d367b0aafc1415a38f0b094880aab08c1317273bb021774898eb8eab06c11c0f27c27a8c38c127973e485278,
  0x113b46723e72987d87b8fc89087888f88e31c03c355744268902389377901591200900b120a106b8fe8fd31603730a45606445505d00088f87e8fcc161430498fb8f7b100008773141448fa00a27548727348627748817673b17373f27973e8eb,
  0x17495bf89787b13f58413d56887827c17814013a16f74889232588190e8e990d34887e90c8e708e90b90a909908907906000386905b1390473407000227b1ec06d36806b74358c1ef90038437635435134231c2b39030a106e27d74500587987a,
  0x1210593207925924923b18b1791e3201feb1691b91ab1517748a8a827a7409199029018fc3557448fa9188d8917b14b049168d2915afdafcc17c13b02c1271f913b00384889af527c8c39120a100307074a32545b07191191090f90d34c87e13f,
  0x127d7453557448fab0bb04b0aafc31929f3152968ccc1352115951d1548ba9358a0b1b87bc189319308c68c792f92e38437635130e8c48c39120a100374b00192d88145f07787f13c92c5c217492b74813f74990cb199298f39288f2927926597,
  0x127b48a8b6b0507093e00192d88193d8e913a92c5c087db209298de9288dd93c8da8ab8d9affb1fb1e8c84930cd48d0bb48008e8ba93bc1ac19b1c9398e116e14093893717674d8b308817b08cc0e00030e1789368b3088c0e1794cf8ae07074a,
  0x1b2887827c1768e194973c9480714cfb05947c1cc578f0b0994617574fb15918b268d5916b258cfc58b23b1bb22945931936b2137631f94494316e9429411787501f694093f8b586d38631f27c07006b17574f48727400a273486279489277488,
  0x1945c1b9368ba947b1b8e6931b2137631f94494d94127c75600995295195024747589790c8768f4b048f38ceb29b0313d5688ba8f294993e94786e8f191d94f94594eae9b1d48f0c348c0ba4880a847b084b1c94d0a194c94b58416e8e7585947,
  0x1b2dafeb2cb29b24c10b1bc1d931b2138437635131faf19417592739265c63de5932094c3131956b120a106b95500188291095390f00035534c87e9543d59018dd35531c8da9118ee91017275395390f13e75017574f94bb15b2bb1493eb2aafd,
  0x188874b966b048d84bc3c3afc8d296538525309f3bf964b34b03885b33b32b31b30c1f86e93587baec95ac188c793093192e376c1e5c075a00995295195024747589795487d90c8768fe955af036858c1ef07173427b1f658f1f727c7568fc8d8,
  0x197897796d97697596c13e9749738a306b972971459324970b37b3600096d96c96b03d09f75c33f4640828bf96ab3539d4ae0e53422ed44704200087032d9690a496814375b0058fb14304213f06313d06213b0618f58f645631a03c75931e967,
  0x19858988918c603b2ec984b399818785b298052051c97f9053523429758b903c8861417605b793f8ab97e90497d97c97b93e9478aab3887838690524714107027c75f0058fb13d06213b0618f545631a8d48d88ce4bf97a97975c14375b8cb8ba,
  0x146813c98f46787b87987814098e98d8a346d87a13d46813b46787b23e72a14347500089b88eaeb03c98c98b369176746b3c36598917949027c75f9889875d073831529631929f8c0360339c2031f1a655b315b3a3165681c2464080456064aed,
  0x198099aaf194294188627c76a4ec2449994ea8949949118811069984f310b5089958918a18909308e900099123e21110e99799600989124747595095195287888d99519524200988b89455730388a99491188189189099387f87899299188d990,
  0x18e45b29a132d8b99a099f0a176d48f95a17874c9318ae27a73400037634230e27827627427217a07176cc1c9558fe00099e34899db3f93887e06b76bc1cc57b0994694f94b99bb1593e945936947b2baffb2ab1fc21b3eb1b995b22b3d98d878,
  0x149090990b17108e16f08d90690790806c9a676c2791f458f1f72751ce2731cd5851d32771d85891dc06b76b27c76a1439a59a47608d89189a3917b14b048858d29169a2915afdafcc1f52115951d154c23c229358baaec87bc12873b40c18787,
  0x13bab129b735377025e9b63863719b59b435274214000599590c87687d8f4b37c249acc23b43af23431cbc1957f34487837699d9b209f03c06d76f23237c34d9b19b09af000b429ad9ac00599699098c9ab9aa4890acc209a99a89a7176006179,
  0x199bb45b368abc25b43b2f06d76f8ba9359bd86ec1daecc18b3d8c79bc92e99a8b99a09bb99f1777733179ba8e655a1a68828a124650988089d35535231f14210b03c13d77200587d90c03b89c9b914499c98e9b825e9b638636f9b59b400048b,
  0x11a63261ba8988969cb2431b18939ca55e32a9bab498a189f92d93093d90e9cc35b35735223e91299f13b77488c1a68969cb2431b18939ca55e32a9ba92d93d90eae67729c9b489c69a89c5b479b09af9b81439a59a49c47709c3c269bfb19b37,
  0x138237c3532ae8e214213d9d031e7760049ceb179cd91eb3b31f1a63201ac3261ba8989cb8962431aa9ca89355c3219ba88245f07788013c98f77498d8fcc1d8a189f9309cc35b9b935196b91299f3527751b39244270319c99cf9ce9cdb3b31f,
  0x191a99b000927385b139d30061739d20cd16f0cc94f91a49238899baf037158e1f6aed8a886d92797f31f17607027b77792b08d94f1730a11710a09084883699d1b3c36558d1ec8a827a4bc2471a5c20aed95b94a9358a1aecc1889d55b52497f,
  0x10709da0068eb16f5681730a11710a027d76e9d1b4d8ea27b77731e7768d7b4c9188d59d79d69d59b69b1b4bb1eafb8c855a318b4a8ba9bac120373139afaf79b545706299389d9a13533492b39598e21429bb99f13d7790cc9d4b1694f492388,
  0x18e29a09bb99f17378076614277123f9a45a116e8e777d8d4b0fb50b4fb4eb088c837c34c8ba9dbb1b87b8c6b1c9399dc13e9ad03c17277e76689798d87bb278901415a28789b934827c17898e17177d08e17092b08d000b138e19db73c94886d,
  0x1b03885962c2a86fb30c1fc1a935b55aecc187539e29e15b252432dc1e13e7818923139104570619e0ae67798d6c293559d93527759b806b37692ab0f919966c289d596eb2fc17b539358ba8f01415a38a0c27b52930c18af78eeb519a18c4943,
  0x135378375327d1f890b90958f371907906b4d8aab3887892797f38035317813f0701767823c99b5b5d3527759e61435c28b517477e17378027d76fb4d177773c2d966b5b92a9d8b0f91996eb5a9be9d6b4fc2c76d3849e375a873973964b58c2b,
  0x123e1ad17797487e88606b7851a689889600031f24824224023e55a7840009869c09a79bf48b36f99baf03719b49bd176782b5fb5e9e99669189d88df91996e9b69d696fc2c3ca914c2eb30b068e645405c8c69b50009e89a12b393913f9e7886,
  0x1785b24c2f9f19bdb06b4903d31ab6095345706390f7878e49e89a13528b99ee9d08b37879de3569ec5881ddb5e8df96f9003b499d9ed06d87e09f7869793d00a174390135531cb3a31755a784c269bf99b0009804583bd38535299d248242240,
  0x1b4c06d7869d6c2c7889f59f49f33852b39038c213f974b6427d7897438abb65904917b14918915afd9160009f49f399d9038c213fb640a178800988b98c88a9ab9aa4890acc209a99119a89a7907910908906b63aff918b62b1f916b61786b3c,
  0x1c30935b30aec8e6b1b9534570639fa931c1871f913b009a19f99ed10e95717878c746918b68916b670009f89aeb1306d9f77578df8d68de8d0b613d18dd8da8cc8c98eeb3017275386e94fb1d99b87898099a30eb669ee93788606b78a7788ab,
  0x1873964963b6fc2ab6eaf2b288c792e32dc1e5b278d99801c10bb6d41f2aa41d2a1b4631c1ecb6c9aa31b1e493f9fdb6bb6a8d790b9d79fc907b4b917b4a9ec9ba9eb8829ea8df96fb69b3c78a27d78903d31a177787353783945936885c1fb1e,
  0x11c52731c427b1c827d1ca57e345b3c340936c2d8d3b744af39cb739fb3762260a139e5b278d88595d935c18b72b6fc2ab6eaf28b6aedaec94a71f913a0232dc1e52478e9793be0a139da014ae0e5b71342734a00948b7078c3849e375a13e781,
  0x18df96fb24b41b2386ea08891b1da07b609f19fab1cb759bb06d03c88613f792a0945f20b45e884a08a070072ad9fe10b01d10901c41d2a141f2aa00031a318a0620e005791000a050052a2a04a0300032131888620f7901c727800a2771c6275,
  0x188603c79445e10ca0d45b10945910745871f9e110e008a0c00410d45e10745820a008b1720d16b91e5282c3b7679131b1e4b6b20f7908d73201ac9d7898b4b896b4a89355c3219ba8829538d84bf3c9b5db6c9e693f8b5b6a90b9fc907b5fb5e,
  0x18d84bf3c9b5d9e68b597e91c48c37b1730c516f0c348e3848d4b79b50a0e9d5b69b78b24c32c31b4e87b8c637c34d87859259058597593ab758c29e788606d7957718fc8f4b37c248edb77af287b8908c613f79287835234893ab751429bb06d,
  0x12075841d2a21924a20a1f922a1e5911feb7f8bec59b7ec33b30b7b87bc12aecb7aa0ca16af771f44fae793a27b20ea159e7a142107979793bea13a019af3513123482f645405ca12a1097796d97634297596c974a110478f5a1003c7941435c2,
  0x1797a29210a2814110e9e7a1427c799a0d03b10903a1070394312df86b95c8a032d78e930a27a26b80a14a24a23364a229fda0197e98597c97d97b140c1c995954a118768dfb0b8d38d48f48deb0a8cd8ce8f3b613d1b0d926389377af0795593,
  0x19ac96fb69b3c79b00055c5514543c39f4a2f9aeb81974b6417679c7789d8a2d9199d6a2cc2c79a00055c551a2ba2a99d9038c297487e06b79b2f39ba8d403731d8ce8fe00055c5513bdb4206b87e0a179a00697c97d97b93e8aa8eb9daaf727b,
  0x148d0bea3117679c27c79955018aa20a1e55d1acb7fc5ab1ec34a178988bbb84984982983981b49c35b82af745505da29210a28a25937a14a302f39ac9ba9d903730a06b37696691996e9d500055148c45496db42b6409f79d89231d0392f38df,
  0x127b797b8b76e9b88f4b209b3b8ab3579f925a20923a1ea30b7f964b44c1bc5ac2a962b6eb899dab1bc37c36b86b8596ba25937a1406d7a034c8d5a318cf17678b0003ba9f3a32a2e06d0a179f31d8fe9118ab0392f38d98d48d58ce8cfb6179d,
  0x127b79794b27d76b8d48cea20965a1ea35a30b7fb8cb08b43c5ac2a96286fb308aba17c35c3706d7a0c36b86b8596ba25937a141767a27789d8a2d9199d6a2c9d59f596d2b3b1306ba3598f07613d06945e333458321aea32f55d1ac5631ba8e0,
  0x187032d9449740711777a47718d49558fe8ceb613e392893caf07a04930d09bd1767a2925923a30921b8cb088c8c38c2a962b6eb8986eb8db55c36b86b851429a0a36a140707a31268de35531d8dd9118da0392f38ee55d1ac55018a9468e08eb,
  0x127db93a39a141767aa0478f5a1097796d97634897596c0a49687a93998c0b74b739fb8bec310a17a586d9758b90a4a3874c17909cb928aeb91873b90a37b8faf286daf10710a17a587139e09f3ecb8e5d128937634739539947b0884980da000,
  0x10be1767aab98919a1f9d5b7f964b9ec32b9db9cb9bb56b9ab30b7bb06c37b87b95a0cb94b93a39a1427d7ab76698d1427a3a30b9903d7a99acb4d9dab98b4ca2da1f9d69d5a2c921964c39afab7eb7d962b97b32b6eb89b96aedc37c36b95b94,
  0x18bbb89b968a0b55b9fa0cb40b94a28b2e9797ad76698d1427a313f7929d9a41b8b7aba309dab98a1f921b8cb77c38b9bb56b9a628a40a3fa3ea3da3ca3ba3a29294ac36b95b94b93a39a1403c7ac76698d1427a3a30b9903d7a99acb3c37648d,
  0x1b80a147af0068ebb1627b1fe94b93e91a91b27d7439198ab902a43901a20b65ba2a1eb2db7fb2cc5ac1ba179dab848e60717a5c1a14104f930a16a0caf790fa12883a29210a28ba1a1413f7ae05ca10ba07aca21966a1f96e921b9eb43b7eb7d,
  0x1b34c3b93fc35995c1998d9fd87832631593a94d9389371757b132fb3a2f35631ba55018a00035b34832631587e2477b07a399598da3013f7aea118d38cdb617adb98a1f921c38a17b9fb72c3ab9bb56b9ab30b968a0b5520ba45913a44887a33,
  0x189d326ba5ba49420a493727c7b3771c57b099461757b194b8ab8d4a438cec58b23c3599587b8c698d878326a329439429370a17b200192d91093d9e08e89902477b092a9299289275972109664bc3c35c1a23364ba38ab8d49a28d0a438ce914,
  0x19b106d76e9fba139af9b0000a2ba2aa32b81ba73497b487c07713b04c45e32e4512fab3a2fc5541918e08d6c293558b717277e8eb27b1d2ba6b479af9b8b208f49d9b8a9b3a41b357b2964b44b77afa962b56b57b6eb23c3599594ab2298d8c7,
  0x1af2aed8e6ba99da8c64c713c878a322471ad1419e735a7b87719558fe8aba43b617b63497b427c7b3b8cc59b33b32b31b30995c3598db558c789d326ba5ba413e0a49371407b77718df8f496f9b300099e348b3f98e09f7b60929c5ba88d58ab,
  0x17b035a7b8bad9829839811407b7bac973964b58c3ab33b32b31b30c3cae9bab89d32d326ba530eba40a413e7b93649fda2d97e97d97c93ea221710cd27d212a01492388596389985ba28ab8d88d49d8a438d28ce5ca3e7b613e29148cbb53baa,
  0x1a468ccc34965b3009f7ba93ec3514104fb49a388c6b6090fa1287832dba5944b759ee88627c7bb7929e99d9966a4196ec3db23c358c645405cb1ca069ed07088609f7ba34d5841d29d98d593fa419b197e9fb97d97b97c93ea1327d7b49af348,
  0x13e392893c4930d01767bc000a2ba489f33262b3b8113f974b6406b7bd0fb9ea8d08fe965a359f59f4a2f9aeb8113fba706b87e1767bca23364a229fda0197e35130bb16bae91aa479192471919025552fa90191194b9f1b65910ba2b2d8abb2c,
  0x179fb3c7bdba23497b427c7bba1213e7b9bac964960961b579623272d9a4a31429892341c016a1e921885a1aa1ba1c51714d52f175a1721116352478e32c2e1ae87afb1ec34b6eaf2aed86b94a8e6aec8c7930a0c000c1ea497578d68fe8d0b61,
  0x1af07bf8d8b2dafeb2cb29b24c329da8ba0717a5b06c19b8652352130e99da15a4b99f0a17c00049fe10901c41d2a041f2a9b762a231b0a49a99d1907bb0baf17678b8cbc3b89fb1b71fa4c8e45235212b317810ea4b0a100806d7bf9797860a1,
  0x1b8e37676fb998ccb8faf28e6b2147a99da4d03c06d7c20c73232d0b1891fbb29c1a053200be48e37f91ab79a0eba89d5c17bb189fb1b71fa4c8e452a5282b317810ea4b09f00806b7c1a23365a22989a0198514000599587695487d90c8fe955,
  0x15354312b31aaa2e07100609f7c603c10ca0d03b10903a10703900010ea4f99803a1070394312dfb762e132d7394993990708b87c2936b5bb5a8be86bb84c1a00729293006b7c1c1152a52830e99da15a4ba3999f1787c31ca343a4e39c57e345,
  0x1a54000a2f9768b9a2e0a209e0711767c808c17a006c0e0008c2a54a0b2e00032dfa5332d7391760068ac8bf1750bd1730aa16f0a84993991ac00748d37ea52a009871a712d1a312b1a5121919a511a910da2db73b4f9d5bb3b78b778bc8baa50,
  0x1a55874bb4900a483b63b42b321220a1ad1770710060a57ca791a595272bd00031e31a31821220e0057c900690a909b1648535a48b37548c37d38023cbb73892695bc23bbb65c5266a58a57bb5a56a55874bb40a487139eb24b8e8ba376347978,
  0x19308c6a29a5e17810e0711ad7cba0916b2111635282c3524a5da0b7c920f7903200be48c37d38926931b0a44873639a948535a31c98b36b5c52669a748b37538224738023c385253bb75be2465bc23b5c1250bb6bb9a58a5ca57bb5a53bb8a5a,
  0x1088a531767c78ae8735b37cc1ad7cb09f7c6c3f86bb1baec8c6430a659e18c49580711787cd007c3e1af4deae587139e0003aa1b01ac1aa0a209e0715b37cc727a6030e7a5a490a0a5f7caa0ca531767c809f7c68ccb34c2286bb30aecb1ba4f,
  0x10071a712d1a312b1a51211a910dc24b357cfa520a57cec59c3fa502b31aa071a670f61a60071a50ea1a30e91a9118b2c8d20003ba9f31b01ae1ac1aa0a17cf4dea66c3e8750003aa1b01ac1aa0710a57cea0914d20f14e21114f516727a0c30e,
  0x12a94ae2ab4af86e1ae4be86d2aea687348d38738cda370a0a5f7d209f7d19481787cdbbda67c318c6a269580712b37d337548a0b8bb7bb6a57a558cb8ba9780a33a08740003aa8b91790710a57d20afa00966a2dbb30003b98b917907109f7d1,
  0x11ce2731cd8b68db9db17373f8aa9da86d38290527c2789dc07006b27a7d77c0a6bbc0a6aa498a48fa30f08931579f47b343b3c365b04873989afca379bd9da8cbc418babbec408c79bcae7385350ba4ba11777d600b86f2ad4b02a74ad2b14b2,
  0x10009b988e14499c03a03c7da7551415a116e7d88fa3151d28db8ab8d5b04a468cfafc8cbc109dbc1a87b9da8c6b1c27b1ad9dc8c11727d95a214074d93b8aa9499dab21b668e10a193716e7d81e18dc4860a093b90a4853545881d827600a275,
  0x1aecb118fb8f78c7a4f930b100008772aeb8003d7dcc168f7b1003c7da8f0c571415a348fa6ea6d7d927a7d794f27d1ee2791eb99ba6cbc31777d6a2d8d78d6b68b04a228d18d0b67afc9da8edc44c418bac43c42a5cbc1ba14bc7db75713e771,
  0x120b151930a04a0351d15300032189910e20f7df7da356a78a77a76a75a74a73a72a718b8355b09b5199e38088e2b3b3f0a1b64a7047589895095195289123f47187803ca6fa0b2e00032df32d75d885a608bec3aa49b300094d986e86b897b55,
  0x110d01410b4c1a7a41829c0087be20f7df3201ac31919155c31dbc531518a24699918e89488b5552fa99488a9119109e08e98e887d98d954a6fae98fc890b8688f88ebc4a363557e0a0d0131074bf1094c041829c008000a6b89fa050052a2a79,
  0x11c19dab78c1ba69b30c4332d2e5a6fb5530e293a4f03b2ec753a44887a7f342ba4a7e10aa3688c7e218a31429c41901410cbc6a7ba7abc589889424318e9945552fa8e988b88a891911a7d9108909e0a7c88e23e10e10a03c00913b7e1bc6a7b,
  0x1a6f98d87b8a171f9e199234c991a7e10a03c00913e7e42ca42402d3201fe93f97e91c91b91a91994b93e90227d7439013557e0a708d88d48ab9178d28cea43915b613eb4cd14736133831429c41901410cbc6a7ba7abc588ab3a2ea54a183569,
  0x1a04bc09fa90fa1200099234c3422ae20f8c3a7ea3613f7e77e210b022a7a000a7f34231d2ae2478c3a7ea360097e630bbae911a479109efbc790f13e7e42477e210b4c18910087be03d7dc8c703b89c99234c877959a80a2520e7e57e18e8990,
  0x12b320f1ad9a08c199f7e83775911fe8ab93fa46b6ab8b7c0a1d885a6a8a50097e6a709179199159020052ab96531b198bc509f3d08989dac5888ba69b303492ef55730388a901c43911a6b89fb659f19ef9f094aae9910a6f93003b2ec8c7a60,
  0x17e9198557303b3a304246763993a8190c8f48f38f29265932073232d0b1891f31a2abbb29c1a053201fe93f17474d94b91bbc3b8b7c098da708fc8d8ba3b268d29a28d0b25b08c308858baa6ba6a89f87bc129309daa6fa60c45bc0c11389351,
  0x12c097e94b93e91c27d74391a8aba4342302731429c41901310a9984c01074bf0087e820b15113f7e7a79a6b51d15320e7e59199029013557e0a708fc9664bc7dbbca7dc8d8918ba3b26afe9169a2b90afc9dab08afbc41bc9c3cb22b40bc1ba1,
  0x13863719b69b49b5352742140771b99bca7dc343a4e39cb8e3763439ac47a0898f4b37c249bd9fbc23c32bccbc9c460a17e9b8630f2aeb8006d1777ee0d9498391ba89f596d39532c2b3a2e9b77ed07c14487c07713b076000142942a8374f31e,
  0x17f187c05413b04c4533044512fbba34bb3b79df5be248a8738235e3803554860a1b513b63b48b9a869429ad0391737f05a317277e909906bce9b535274227d7c203d324b37b368ccb34a548bab83895b1d45806bbcd000a859f69bb06da8425e,
  0x19d9966a4196ec3db02b1bb52c11b6610e9bb00913e7f201410cbc641829c10b022a7ba7a31c1ec3151d29aa93f9fd17477eba61737f08d59ba9b192d9afa839b8a8492ab0f9d9a2dc28a41a2cb44b77c3ba6fb22b1bb52c11b669a09bb00903c,
  0x17e9a4f8c730e293b94b800097f40229c9a7b10d019109017a7a41c2a531c1ecb6c9aa93f9fdb6a90b9079fcb5fb5ebcf05c13e7f28df9d9966a2d96fa41bb3b1eb538ba8e6b1bb52af7a299f610e9bb00927c7f30059729711434d9ba07f1a84,
  0x1a898bec3a86b8bbb8487bb1b430a65913b0052a528523521944a15a4b0a49ad00827d7f62dfb762e00072e3000535431008a894d989713f05c972971ba07c227c7f3a84a541777eeb3c7ed9879669e596e9da9fbc39a69b30c4332d2e5b550a1,
  0x1a839b8bcaa8805bb4a9938fb87fb19966b450a53d896ec17b43a8b8baa08af8895a078c74c01278c645104d0005285233b63552b327b24824424023e1ad9ad03988613d7f805c13e00597197200014499ca8a05ca10ba07c3c2db5b966b5a96e,
  0x188506b7c1211159a60a6aa6bc45bc0a498f4a890097f4b20c28b357e99dac47c44c41b3086ba68b06aecbd1b22a4fb40a26b807f90049cf9ce9cdb762ab326a8c9991aa31b1e455c321a6aa6ba491ab0edb6bbd0b4b8803151d2ba6b479ca9af,
  0x148f382b3c340a5400038a384377a2e9f21767faa8c9991b192542b035a90bd22a0b762a255e32ab6c90e9fc381a8fa8ea8d2fb9e0ae67f88969cb8939ca8d84bf3c9b5d9e693f8b517477e1737f09ba92da8398da6f97313f7baa84b8b7f69d9,
  0x12a64232c100031f31b31910e0097fc0238849cf42a2db10b03110702f4262d24202b73270d13230c831d0ad0087f532d0da49338b48f38248936749939486b8a0430a659e139438e38a38417710e06d7fb0aa17292b0a81750c61710c4489367,
  0x124738023c3762265d12875cb27c5c7271bb65c12505be2465bc23b5b27159daa69aec93087435713236114835b13da57a5cbb9a584cd3f34c73eabd4a55a5abb80a47f9c478cbbc2b8fbc9c3c8c7a269581ad7fd028bd301c41f2af10b018bd2,
  0x19658cbc2f1afa924baa50a321ac09e0a480014dbd514e21114f21315020b14c000a91a0914d20f14e21114fa0c5167270097fc31809a31a0a331e0b530e08848435248635b48a36d47a340af07fb39528a38f27f1767fa38b274bb7385253382,
  0x100032131420a886a980eeb50a94c59b4ea5209e8008bcc48bd737c34c9bca31bd606d3158091211a4a9510d1a712d1a312bb369b3b357cf00099ea489f31b01ae1ac974a944b11ae4be2ae7d486e86da937fda8ba509581ad8050ee1aa7cf8ce,
  0x1a9920baae2e5aadaacaab96a4c0aaaaa9aa8aa7aa6aa5aa4aa3aa2aa1aa0a9fa9ea9da9ca9b314a9a06d09f80c4608a6884a799c7b17a989c6bb2a0c9c1c49a0521116d89d321314008a99298a1e9c1921a05b7da1ca19bd5153bd9a07211154,
  0x110dab3ab2ab1a0916bbe3a0cba68a4be2be1be0bdf30f0e38d2bdeb90bdd8cd8cbbc2c10bd8bd1b228a1c4aaafae731427da9a0a106d52980f763a8199687ba6f98d878992991211a7e99713e80e25e9b69e64be11a9c3c26bdb935aaf20d16b,
  0x1a59c4ba6aa6b5271678a789d1780a106d86c8111585212a08a6a7951d2978a58a241c016a1e000899212ab6886ab530bbae911a479109f1b6090f13e80e98c8fc8fa3431cb9ab9aabe558f37134f1e6b6bab49fc57f344be44890ac4bd10ec20,
  0x1004b7da1ca17ab520f811a0c8a421116d30f0e3ab052980f8cd8d0b6180c315809a94c23c32be7b309d99bd9daa93b06bd7c4a883bd606a0708128882a98a289e418012a90ab531b0a49a99a89d19079088d7b688d1b6717678b8cbc3bc4ca0c,
  0x1b309bda93c4606a8128a189fab79bca3100098051c42141dab99573158182f603c742ba900088f34803a14181705fba07dd00089b31d23e143816a427daa8a0009b935188e14414003a1428157a4a89885a538bebebc4d86bbe9c4abe8a96ab7,
  0x1be4b613be963c48bd7abe4bd10eabda9606b31c81947123e816142815141817ab4be5abc940bec9ec9b6abb48409b4be11a9c3be3a4a9c28db9c13562093542009ab8d59c059238091ba6c9b1aabb79a2daba96ea0e9d5a2ca94c5909e800be7,
  0x110f30f0e3ab031c8198cd8d08d21aa7cf9658ccc13beda52af3c4dc4b06a8129bcab7883bd609e81d16c8a6a99a79a07a98000899212ab688632181c1635242b19358a5a0c986bd9aabbe2abe20f16720d1660004be4bd1ab88652781a0ac99b,
  0x12e559238091ba6caadb79aaca2d96aa0e9d596fa2cc47c2ebeac46be9c4a4bc10f00031d27da9a9b73148207759549cc35b9b9352a7f14291203a00803c81f47123e81600089b31dbee2689028da4c112448d0be32181ca5952781aa0c8a44bc,
  0x1ae9a4f314820c4b890aab71fa9b4bd34827da9a1429b7527821bef4502ffba081f35a212596389ab4abc48409b9d89d6b5fabba4a41c018be59c9940b489c39189c69c29b69c1abf9c095cbdb935a79a98aafbeea0ca993562093542009ab009,
  0x1be534f1e68dc4860a43192a3356209940bd0ac2ac189e108a0d018bd28185923809c34202b552115951d154354200a0fa0ec2695c525ab186c16720d166bcea0cabf9ab0092e591ba6caad919a2d96a9d5a2ca51b78c448ba1ad0efbd8aba94a,
  0x1bf1a6ac4589d17810c9b786c827008aafa0c5282c7bd920d45a42502b89d3219350051098260319c99cf9ce4262cb9cd000bf031591200382546020ea0945f8a089dab6ac488c19088b5542f988ab3a3049f1b609fa13e77134c7dabcfac3817,
  0x1be8ab900882903492142a2d9a1a52f175bd5827109826ae8825ac4a59527821be38dbb47beeabaa319ab314820a6c06a81220baae2e5bf4bf3aacaadaaba2dc2896abb309e81da94b58c59a52af3bf29bda93bcbbe9c4aab7bd68287c1a9394a,
  0x17d01ab4dc008829c3ebd4875a55bb8a5a0a4828c47c4ebbc8babd8b38bf19bc0001771ac82a8b87fb06b34038f13f39514a38b1343851133760e6a660717d01ab0e2c3e4cd3f34c73eabd4a5a875c47963bbcbeab0647b088bf5bf1bdc0a4828,
  0x1b2d8d2b2c9569f49f3351b12a8606b03a0a182c0e38cdb613eb4cd14532d2e530e293ae74318701ab974ac57fc31a0a331809a31e0b548635b48435248a36daf07fb38f13f39514a38611d3821073800fc4c73ea4cd3f338b134385113a66071,
  0x182db3582c9664bc10f31c819a6fa118d3ac79da9bda89885ab7ac5bf7c25c321aa805bf6beac3cb2286ba4fc4b1ac82a9bcbe817706b82e0929c5ba8af034db479fb9b0a133480efaba9f596db421aba2eba731582d7dabcfac38178fe9558d8,
  0x1937bfa7c2b698cbc2fc4ca54bf927d939a3606d830004b7da17ab5ac421116d20f81152980fab03150eeb2cb617c2a119bda8947b0889da9d9ab786b8d3ac7885bf8ac61aa805a4fc4ab9ec32bf6beab06b558c71ac82a06b82ebe8ac8820315,
  0x1c497539e2acbacaab81ad1ab0a18331ec27a7d72791eb94fa6c99ba2dbb08ab8d5a22bafa468cf8cbc50bf2c4fbd7abe31d10fbfb27c1ab8c14bc832a23365a22989a0135182c965a358abc17c3406d8308bbbf2a93c3cb22a6f8c7bfb1ad0a4,
  0x195a0a1833abe931bfb3761ad1ab3148341fe91b93f97e91c91a388aceacd12432181c94ba70a598fc52781a9668ab4bc832904bfabfd7a5a6f8fabfc9188d8ab08d6b263150ee8d58d3ac5916b0ab258cf8cdbf7b08c13a8bb30c4fa4f94ab22,
  0x11ab27b8358e70a090b90a9d1907bb09d79ecac2abbac1a4a41e01d41c0189099c9906b489189c69b69c1abf9c09d995cbdba419359daa79aaf988a98a998c0987aacaad8bfaaba0c9e596f96a96eac59fbac6b58c44b8fa8bb30a4fa93b1bc49,
  0x1b30c4fc42bffbfe32eb3a7f0a839548d6c29355b513b63b435b3552b3b3f9ad87e17383634d5841d2b47aba31483437734557f1c89d9b5caadb5b885b5aa41ac59fbac6b58c3aa54a8bb308a8c4fa4f94abda8c70a183371f44f177acaab81ad,
  0x19099c9906b489189c69b69c1abf9c095cbdb935a79aafa99a98bf8aaca51aabb36b9ec4ebebc51c00c4babebff1789ad31483977e9498eb17383627d8309e9a8abeea849d9a41c2daadb7492ab37aabb739beb36b35833ac6a8b27b835c39b41,
  0x177c9099d1906908bd0ac2ac189e108a0d018bd22a1ab0c29746bce95cabf9c1ac59c0a51aab8d596e9b18bec4ec52c4cbe9bdaabaabe314839bdbbff1789ad21183a3554840969d41730a11710a09d1bb09d79ecac2abbac1a4a41e01d41c018,
  0x1bd7abebff09f17883f86c45d20d45c10a99882610783dae8825ac421183a314839bf8bf4bf3aaca51c28c02b44b77bebaf2c00c4bc011789ad83e17552e2d9bd517152a2d0923922000bf0212ab600510783d0189c99fe000912108acf0a1172,
  0x1a05c4520ea09841a0cc49c0389dbf032110c00821084283dae82cb922a0c921c49c03a1b89dbf032121010ca0984145d20ea0945ca0cbd989d935c030d71720068ac1750bd16f0ba49939948d37e0708b883e9879199e59d5a418beb1ebb1c4f,
  0x100035335034f34d14287ead084313f063456313b3a30d454ac3844b22a6f87835435335031d03c3498452efb3a31f45806bba900035434987e14184406213c98f061456313b3a30da8ab22a6f87835335034931d98e1408432d0b1891fbb29c1,
  0x1349845b463550c13520b748a374bcea2748d37eabf95b210842aabbf39b39199d5b71a00a2da2cbca4dbb7083fac5bf4aaca51b8ac02c25c50c53c46be9bdac0109f10c84706313e98f05313d04d4563134523014502f8b3a30d87ba7d14105d,
  0x1b8fc48ac7bf5c54bfead1abebe8ab61ab00884982221146110c847bf8a51c02963bebaf2c00bf1c01ad131faea2f845806b451befad034e0a5486362bd0ac2ac141e01d34c09cb92b5f9c99c7abba4aacf9c89c63150eeb50b4e37c350481093,
  0x1c5295bc4fc07ac7bd1b22a0c885c54bfec06abea91abdc05778b15945a54bfb92797f90537617a06e17884c7c543182b0a54dcaf4b30bcbbf1c01ad315d8a65232a98a58a220d45a89e41801231b104a90ab59a28a0c03ac4ab08d0bedc048ca,
  0x130e07184e8922f90392fd555190badb39451befad0b713520b734e0a534c09ca6fa0048a374486362b9203d4dbb7084cb4c5ca3e79024c713a4c11249253212c2b3b42b03542502b23f72ebe4bdfbe0be1c08be2bddb90bde8d2bedc04b1ec4e,
  0x13482f6ba9bfb90527d17aad406b03d14185019e55830fbadb39981aea30aac0a6fc1d87845488903c84f2fdaea2f9555190badb39981451befad0b713520b734c09c34e0a5a0048a374bca4db1787c78ae486362b92c1dbf997f382905376318,
  0x1be1c08bddb90bde8d2c04c2bc22acfb30b2fc4fac7c0794abfcc54c06c05c0aa91abd1738522ffab4abc8b745105017277c9c59b03482f644d049142ac385003c84f8aab55bf9905c0927dad406b45485104f4502ffab4abc8b717277c9c59b0,
  0x19f1b609fa90fb28890bf9382380351348aeb27d1788e194c13f85430bbae911910a4789189024772a878451351348aeb24224088d34c8530c548e37fa0f5c63de4c312f924b1892091eaac8de8dd8da8eebc3bfd84e8a5a2d0052a1a22bdfbe0,
  0x18dd93c8da4930cd48d0bbbc3bfd84e8a5a2d0052a1a22bdfbe0be1c08bddb90bde8d2c04c55c22acfb30b2fc4fac7c0794abfcc54c06c05c0aa91abd17185588c19024518f5542f9b3a30434f1e68dc4860a093b90a4853545881dd34c853891,
  0x19d494f9ab99b27c832a6cbc3bfd84e8a59180052a131d10fbe2ab0916bedacfbe4c08bb0bdf8d28d1b62bddc04ac7b2f885c0789fa0c8edb34c22c48c40bf1abebfec06c05173852171855177acaab8ad50349219209cd91ebf4aac9298de928,
  0x1a54c0ba7c88e94c1788590e6a66c3eae5871857c3fad5a509f909e1ac858808a52ad28cdc59c3fad5a502b31ac0a185702f9214262cb10b509bf3a819968f324772a8f2ab498d8f1abc13f85414305e14105d48f0c3484096bcf851be38db9db,
  0x1ad994c34c85b7348738d3a378cdb617d10a53b3963b8f4b90fab30a67a93b1b9489ffad586d34c06b17985a74d94b949a708fc8d88d29179158eb96527b44fad8bfa0a53b3ad70717c84b90faad61ac858a35c17c34bebc51b55931a7d94e890,
  0x1c5694c34885d7d1b707a1b353af9eb0a53aac3dc2fc4c4b50ef8c7bfb34d34806b1ad85c1eba6c2787d7a2d8d7b68a228d1b67a013518598ebbfa27b44f965ad70a53aaad64b50ef0717c81ac85894ea35a5417985ac3db41c52c4ca7d890c0b,
  0x13422ec6273f71ad45471e44903a4373763461af45675244a06e43d78677bad562b41062140b61f40061d3fa61b3f900007017985f7a1c3d09e858c5195a93194ea54ac8a9706b17885e85894ea35a54bfd7d01ad85c34c85bb1ebb1c4ca7d890,
  0x100006b3498617f7ad0141844bb5a57bb9a58a5c03d4ddbb4a55bb8a5aae0a139afad8a35ad7914b24c50ad68bbc51c421ac85ec5634906b178860007c3eae58088bc9780a33a03beadfaa7aa6adeaddadcadb3f46233f530e2926253f6006431,
  0x1ad686ec421abae14c04bf4bc4bb4b94b50a51ad864c168f68fb8f78d3ad88cdad7965ad60a54dd1ac85ea358f5179862c3dbebc51b55a7d89003c85d349861c5606b8634db07085f00003d1798621d48db27c4cf37d35107085f480094178860,
  0x18677c8a67070865c32c318c6c0ba2917809e8667fa38b134385113376858a661ad864bb4bd4a55bb84b43aac3ea5a875ae09f7c23c50c3f9d9c1a8c617985f06b863c0ba2909e070865846454ac3844bb5a5c03d4dda57bb93480efa58ad8ad7,
  0x106e43dad562b41062140b61f40061d3fa61b3f900078786877e9498eb17383627d8309e9a8aa849d9b5c32c2e327b44fad8006431ad7b22ad69668dfb7492a8c71ac808a52b739bea51b588ca8a9b36c598bcc318c609e86606b863c561782b3,
  0x17348738d3a37c0da5f7d209f7d1a6794807085fbbd1788670a3ae4aa4aa3a3dae38681abae186a007c3eae58088bc9780a33a0c583b8ae2adb3f46233f530e2926253f60064313422ec6273f71ad45471e44903a4373763461af45675244a
]

def certLeftp4 : ℕ := 0xc33c34c1bc14c0cb34bdabeab30b1bafaaedb41bcbb28bdabdcbdabd8b44b22bc8bc2aedbabbbfb55b30bbab77b38b3eb03b77b7db22b87aedafab7cb03b1bafab30b53b5cb59b34b56b54b4fb01b46b24b36b24b03b07b3bb2fb2eb22b27afaaedb1db1ab08b11b0eb0cb03aedb00af9af5aee0a0ac9ac8ac889981a849ad384dad28408beabda4fabd837acca0cac9831878ac58be8bb88513a12f9daa08323ac081e8009188bba938a1ab88bc8a01f8a221d411a8d79178738d1a379bca2789fa0886e8a1a9686c3e199841d8919d7a889b604f8bb94aa82a68a049f002119e958a468ca8c3a03a6986e8bd8bca63a61105a5625d25c1273d8a2c2c78ba91791519d984a388c78bb0487a19f234d3158c38d62f60a1a42a168cca1ba1995e86f786a2196186e8c7a269583599179158bd2278a0914a3496fa1794aa24a028c38a086e930a2ea25a1da1ca1aa1886b9da9198ed963a0ba0a8bf96a8be0af1789628bb9fe1db35f7539f78d58cf9f675787e8d68d09799ef9ec9ea25e8c09879e587191495e96087b9de8c99da9dd3a596f2329d39191063048e69c79b19c09b38ed8c88ff8c98c799c8ba8c698a9868fd98294a96696e87196396195f86f8ba95b9578d48ce9179158ed94a87d8d48ce8cb93e8e68788df8ce8cc8c693a8aa9328f492191f91c9048d58c28ff8f88f58df8de8dd8da8d68d08ee8cc8c98a98ec8d38bd87b86e8e48d48d28cf8cd8ca8c88ba86e8c68898c48bd8bb86e8b98b88b18af8a989f89989287b88888787c8726287873ab0000033bc3b53b13ab62817734844c43580585617484a3a184884683c5c44c107117751700082f0e24d582b8221411042aa7f781a4521ab3540f90ee17700081320a8101dd5265252100f916c00914512410e4bc3c83bc3bb3b86282b27bb78743075321310f00771f00017780b80a1ac0a41a98088071b17fe0045bd4b834c2464ab7f77f545423d1422b37ef7ea03d00514034c10e4373510202b81523544c24c05c75c538b38906a7de7dd48d17236546045d7d37d47d000771f0e10e00df0de14e0a51aa0021113bc3c61680fa11b3b33ce7c74da4b33c67ba7c54af09f78710a2a17be3b900978b71f41379f03c7a120c5347bb17b06f21300709f7a639e03c7a127d20e2b309279e3b41782523bf3bd3b02b31ad1632ae0a47983853c32df2970390112c345f45a45c16b15200828c10e0033a604779675d2733da10b7930051ad20d4354312102c316c15800011036c77b0160ab3560030552b33b478b1763c33ba3b006e46c46b46a0a413f3ae0fb7573125270703703ec09e5c071f00004c3ae38000017477c77b00227e3b73e33d100677817135e0080350342d45271b733300401201129834b3530b62bd0002b10ac3e274e44e07000135577106b3c911c1f83d913e3a51d40f02b306d76e1ee36909b0920b607123f1411063b838510e0083bd27d14036437624310903c7677662f105434e24676313b03c76276148806b1ee3992892bd74247046f46e46d5243850065a35a15a20a009f4433c93aa30e0a275d05b05a3123d03be3b914413e3eb1ad03d00411000300b40f4ac4a84aa4a94a714f46116843d1ad10e0083bf75875706a4724734740ab34014003c75544a75348f75174d3472b31ad13e03c36f73d74e07638800627c1780a103c74c0081621611603464322b152432e14316f13c3e727e3893802d42cb03402f00402c02b2c20bc0bb37737626825e23d3cb3b042975310c0012fb04e06f3577470980960b434c35537037c74617a3d51263bd1ad74303974204874103f03e0472ed2f61313de27337f5c10c50bc42227c73d73c04500517143a7870001ad1761724bc1263d526835d34b37634c11c2480fb2320f00e53ca3b93af3a73a639d41b41540a4043fe4544573842ae1aa17607073914742e3f84474464301ad06d0984420b40701770870860850843471750d600244144048f15d00800029314129844943643401c71e00035131c3140090051a404e18631703743c2f535134803c24719d30b31c00300000672700472631c2f206904603a71813d43b46a4717523427163a14d62270a40a13aa44844b78620f708
def certRightp4 : ℕ := 0xa1cb088edc151abb1e8a1bebb03beabc2bd8b34beabd8be6bd98a0b308bebcb52bb24bbeb55afaaedbbcbbb914b1bb41b77b58a1cb88a0cb83b34b7db53b30afbafab249da5c4b08b579df9be87b9c2b449b38edb41b0892f95d959891005b2486e87b934914005b0fb0db07b01753afaaf6aef8cdadaad5abe8894bd210ad110996510b96eabe94aac81ad17988517727dac8a0cac6a8b94a3263228ba8a132704f1433159178bd8baa4f517a528a1353a2d34931f918ab08d59168cf89f95ba088a0a9394aa9720c4c310c9fe94a8d703d918451a6986e1438ba1719f199831c9598ab963a268a78bda689638bda64a6234ea5b3865c23554c196e4249638d78d15598989da8e68c844d1769745853192ae9a303da25455a248bea1ca1a96295f13fa3895e86ba16883a284848d68d08c95b28a99641779be8ba8a0930753a338ba9daa0c8ff8c39218bda1ba19a1793ea0f8be8cc0022129879e59643519ff8bd86f01831958b1749fb91791593a3559f29179150a09f09179eb5c29888bf96a9e48be95f96194a5bc9638a94844b59b35b89d99d84ba34e8919c88d59c19be9149639ae8ca93096c8c893106c8a50369838a98df96f09e8cb96296095e8bb95c9588d68d09189168cd8aa90c9179158cc8ba87b8c692a8cf9148e687886e93392a92292091d8ab8d617a2b38f98f68f48f38f28f18d88d28ef8ed8cb86e0008d48c88ba8e68e58d58d38d08ce8cb8c98bd87b8c78c58998be8bc8ba30e06a8b28b08aa8a089a03889100441313a4ae44644140f8560a442240f4043fe3f885600014371e10e1ab1780090a509f45541c2683d577b45282f82f1774af0a500910d7f74ba31a1404be71f0005894b84b41ac7fe07121010734d46116816331920f79332c32031c3d03be42e41b41540f43080744b44a7c54494364354344521ab52851d0001770071aa2b24b351710823d3ae0fb1ba2af45432c3125bc14475214145f7dd13c1aa35114075300010742120d1311263de3d527326837f3761731430c50bc58c10d10b0712b21ac1ae7c51a91a71a51a35170032ae2b13514ba4bd21134c3524b84be47b0091af0a50004300e51ad43210c31820e3ba24406d79345406d31206b43000870844b4414404360a40715b30a409f74e2ae3154801413b917a3845c03c33b900020e52500010e2112525c032c31443041832110d10910b52951c20c30f1ad0080a144d03d13e38a5c600420b00021000810f71f2120035295204544bd48907010748958909e4523763ba0a11ad0003bd3b407024324123f13f1ad5bd4b834c03d7520a43865d03d12524544324504b923d09817648017906c38e5bf5ca5c416e06b0bc48707010910742a00024156210a10910741948174248a31e00400331c4c627c71f09f03835734809f5c34be58e4c21ad5b95844b43b009f34935058c31931531f00276676234f4bb52413e03c3bf2b314248838500900410c13b14355145235134813d00513e23f2470ac00258d07139400535124524324123f52738617417316f1713ca0037bb0003b032d0a403d13d13b4554c04bc3bd1ad1424cc30e0a22bd3500a02b23b82b12a92ad2ab2a751710d5267872ae1aa0a400035613f4592412432451753771ad06b16f78713f27b17917207130e27c1400a158f27a17745f38f1702b31ad13e07047b21020f20d20b06f71f31d00003700500635a4c65cb38f38b32732342b42710610b10942417317159048c3883873815c35bd3c243210e03603945045b00013b17316f17548148548b38006d1ad5c44c100027d35400114114103d13d13b13f44644c3564c25c738b14348f48d3be78617517944c13a00603b45445727a1aa1742463544c05c558b58538906d35338334d37d3493434bf5bf4b95b94b54af3bc3bb3b73b53b175378771e2b31ad1780a14983603c83ab1b10a36282b300248427f48a27a00617517317116f47a00617106a17b06f17952220e00200900500575321300741e0002f575231e31824614224513f24155b00124903b35234c23e00924555835100072600830f10c41303703945944c03c13d00514513f14300034823f4ae2b03773a10033c92b57bb000008534

def expandp4 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 2155 then sym :: acc else
      let shift := 12 * (sym - 2155)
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

def fp3 (x : Fin 5 → Bool) : Bool := (4210606080 : ℕ).testBit (tableIndex x)

def permp3 : Fin 5 → Fin 5 := ![4, 0, 1, 2, 3]

def permutedp3 (x : Fin 5 → Bool) : Bool := fp3 (x ∘ permp3)

theorem depp3 : ∃ x : Fin 5 → Bool,
    permutedp3 (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ permutedp3 x :=
  ⟨wordInput 9, by decide +kernel⟩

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
    ⟨wordInput 7, wordInput 0, by decide +kernel⟩
  have reduced := gate_elim 4 permutedp3 true 4
    depp3 nonconstant rotated
  rw [eqp3_true] at reduced
  have := lowerp4 4 reduced
  omega

def fp6 (x : Fin 4 → Bool) : Bool := (64672 : ℕ).testBit (tableIndex x)

def rowsp6 : List ℕ := [0, 3, 5, 6, 9, 10, 12, 15]

theorem rowBoundp6 : ∀ r ∈ rowsp6, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp6] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap6 : List (List ℕ) := enc2 4 3 (rowFun 4 fp6) rowsp6

def packedp6 : List ℕ := [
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

def certLeftp6 : ℕ := 0xc8d8f31d638c678a712e14c277b6f55f0c157b6f8e17c2b84f01610c0b7eefce04bf57bef6de958a0e5485ad2670620c801b5a002081600084f15b2c50da7204d07f4beb499194027c258931240fc85cfe1fb0044c5692c80da1ad082113ea9249dcbe804859224010cc1a51cbfe97c0020025b7fe98002a544d69680024e47c8d2ef9cd4cc995325ac206fe068bf64d8ab5563f2
def certRightp6 : ℕ := 0xc557831de39c6d886f4e15c2d812f5df9c0b7ef0ce18c2d85309611c1782b00605bdb7c25f5ea48899482a648207209c8344cb042d6809200a7d0023e4736b1372641a6951ff9fb3ee4bcfe9f926b18a2c3900cd0060024e47c9adccc6171ab45ff26b0d2e69659333f60096286d4d4ffc98806bbe66c9b2d62772f9fb2d2590afd2d00739e41c1c800008d5401b23406804ff939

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
    else expandp6 3 (w &&& 2047) (unpackp6 steps (w >>> 11) acc)

def certTokensp6 : List ℕ :=
  List.foldr (unpackp6 64) [] packedp6

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsatp6 : ¬ FormulaSat formulap6 :=
  check_sound formulap6 ((List.range formulap6.length).map Nat.succ) certTokensp6 (by decide +kernel)

theorem lowerp6 : ∀ s, HasCircuitSize 4 fp6 s → 4 ≤ s :=
  size_of_unsat2 4 3 fp6 rowsp6 rowBoundp6 unsatp6

def fp7 (x : Fin 4 → Bool) : Bool := (65184 : ℕ).testBit (tableIndex x)

def rowsp7 : List ℕ := [0, 3, 5, 6, 8, 9, 10, 12, 15]

theorem rowBoundp7 : ∀ r ∈ rowsp7, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp7] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap7 : List (List ℕ) := enc2 4 3 (rowFun 4 fp7) rowsp7

def packedp7 : List ℕ := [
  0x1cc37915029e52ca341d3548880041b9e906a751af0446aa0d80029651a0e81c0fd882034690031a20306780b19a0286580900178c045e2402bdcffaf6001778fe1fa3f07d8365e11e3780cb8f032a3bcc98ee00066a04435,
  0x111ca7c54aa1164a303db9147ee652d39b4c60ed8ab864597b7315ea97d7a55c5e7cc36b55e8000da4e622807396b6ce3ad938ab60e6adc2080107f8616d28348185c6ce810e490384e7a8808466be7a41b5e83a83f620de7,
  0x1bee73c025f63070221aa791840258a25a0f37d403aa8be84daf98c02662fc988be25e2f5c322c273115d2a75be57aaf8df06477bc36dde89001ce5adb392b68e3ad938ab60e6adc2097b81c9010703fc1bb548883f620a97,
  0x1cc696c34c4c148e6129066bfc90dc9092bd980436dfbd1380044390cc88c5c607f5917f6fe5fbd137e13c28c3b52f13b4bb5160e155cbf4f2af915a6a35a01952d7a56f6b15c06a5632dd434c15092e5404b54f72cd3d000,
  0x12040107f85a6cc805af1e62021887e8606d0828002a153ea5f0ce1800b7849b89ec1f84307669c179ab04455c2f85b0ae14c2784afe665cc69ac34c54450e183d611bc384307e0ecd382f05609c119a333e66c097a836e65,
  0x16da19c7e004202b487f85a6cc81a1791786a494e300739a450e591285a7f0818556ca7ef1845f496a90bbc664cae584f62fc318bb16e2cc238aef0e92d2387ef3e610d315333e1ecdb817365f1c399aef261b2080eb0d047,
  0x1c8465720e40c7eccc0f63e65003c0026a4ca980030cd8b2016f0937183a4b1ec62d271313c9d34b4628042c8bc06556319758e64d62b40068340018cd65433d9fdf5c719df1be36c6b9db3ae74ce75e8820fd1947322c218,
  0x1bd7a35321380cf1796d9ca00e71d6c9cd5b979ef21c8c8b91002de126e3074963d8c5a4e262793a6968c5008591780cbac732ab18c9ac5c857d71c677c6f8db1ae76ceb9d339d7ac860d06800319e0cc668321960c4000d2,
  0x18bc994cb26d3603fda026f37200b249ab7f4375fa8d3bc065d6219558664d613350499019981f1fb1619b82919c00f15e61c87922fae38c8f99f36e665917f73ee8f4d47309c1041999186545f00b8a49b88bc4b88f1068e,
  0x13c0da43035a07a00150a920740e07ec6209a402f70551fe131b09f26ca7ec0029c5318647e0378c00108084d206155b09f26ca7ef17e18c5b1812be2cc5d1611e4624c0e4445b9914ce6c57e11c6183f25e0bc119ab0367e,
  0x11fe1a1b420a868852f3b6c4260d0008378c03f63162e5485de312608cc9a5cd8af73e2e1379b94e670b20e3fc6192f2764dc898af30e11c91a0323e08cd59a333e1ebdb99b0268d674cd994e7f2700eb260698c77a105037,
  0x132c018ca8ea332375ff1be80471dfd9ab0097d8dca721709b857e11c53895cf26473594b32463326afd9d82cc80ccc0ee1ac89922fae4766e09d9400ecef9472864fd03a3f3f938c8c32e322d72040108086239401ce3925,
  0x127193033c678c18c325e08c1599b486191f80dc34c661c2658033fc36a66469a6c14d7d5fa19a0097d8e133b05a330018cf02a32c09a72170e79323984a590f1c5f44c917b0f5ec97d98d9a32c3286489c137c9819e328e6,
  0x1583900c9ac066a08d9981ec7c3322f8cb8c880004139ca8bb4fcaee3f6bbcfeaf0c3591330e48be87fd78debc09a0c35e89cff9189bc6900e72c821c720473c83800cff09e34465c238a712e23c41a3af5e8d668cb0ca192,
  0x10d20de35805d018270367e8ce65560e40666078c9ac066a08f1f0cc8be32e321395ec7f97fe1a26f1a722684ccf81562e7dd1f86f231cc8d40f47e4666b67801b5e83cf09e3462c8b08f1c888b4cb1672764dcd19fa33995,
  0x101262b34e0bc8f8233539348696e26668ccf87af6acfc2784b3ee85ce61a41d03500c3f63702966c6e401649342cb80d0004de99b260cf8da7099d82dc838fd9400f0009cd3064c19b1b01e8fc8ccd6cf064ec0f81348619,
  0x14dd1c00d0ce00632c0732f342ca4c78004cc980690d019801637df63738fd9b8276500386500319b1b1390b873c9a63397754a84c67c6d4dc2bdcd2608c65b950c626da19f2726712b93715de5c2378721e48c7183b07e10,
  0x1cd391f0460a4b71332ae07ccf999645fdcfba17399cd20991834c723739059b82700b1bc65003c8633e36e38c8e00137a664c1930664714c118cb72a14170c490b9b15f84740609c0c4e57be8ec0b8130edf1d2073434835,
  0x1580cd411e3e01274d3c0c1c2378721692c718f748d7bcad8571be36c6b9db32e630ce01866c73479164a52973cee4445c2720a9962c8cc8e299c4ae4dc23a013747001262b04b934878181a00106f1af15e61bc392307610,
  0x1c7b90b1662dc5d8ac9b65dca99732de5acb39632be938e58e3221cc8d598742667be59b700ac8d03a3f0de468ea509491e18aa8c2110ff71820f08e29c4a4e57be23c41a3af5e04c3b7c7481cd0ce0dd30c748ce65560993,
  0x1c558a344661c49a1f36e6ccd77921842e2084088003a0cf1de1e13800ba4b48e1f26eaec34c54af4aa1351ad00d1d73be5ed0da0747e453911d8f9e4b8b690a1410d7242553347101274d30c744f030717e184dc2bc66c73,
  0x1068007258378d78aef0e0ec219a70460ac0e01cd6e55cfd1dc80ad3206b5af29055b441f2faad39e41e1891f85e4621410a84c40ce447659f84f095fcbf7a2722c780b43f8020fd0c0d990336841e0daf420bc5b8bb15de1,
  0x1c5992100008be87fd78e113ef9732de5acb39632be938f3a3b31683277a3c7e03b2711e81d104bdc0e4808381fe0dc7e8366a876d46939c5696e2644f45379b4200735b956f54becc64e01d8698f21307f0041fb1b9b09f1,
  0x1400022f3648be87fd78e11d25a473068ecc5a0f469040cf1f42235f3dc3f23d660000a5c1dc7c5e47d8041f95e67ed7a1fd5ea7fd7b2015efa0eefdf9cc01847f5ee0b8da5093674124142490108d8bb16a648bcd7cf75e6,
  0x2c187e47a0751d4e2ad8392b6b240075515ed5c9048fd98000480bdcb5080ad11feb3c7eacebcda10039ad3891e32a83b8f39fa3ee60c3b872efdf92091f8020ff59e405689035a83f5671c48f00ee3e62c
]

def certLeftp7 : ℕ := 0xd19a2f45682cc79ef31e64ce19bb31e26c438d2f4e47bc594f01e0bc3792b01dfabdb80b1de39c2b8cf195e9bdf8a713e25c45882f661dbef82b06606bf1807015febf37aef2c7bb5ab489c92f3f67f4fc9358c44ce2a1f7402e416b2d2590508418062a819c02ab754a0181d45c8b7168001ae31e05136b9a8c1161c82a95b8b49682c80da1ad9195d0025b8b294a6005a05596128e5144525c4b694d1c237004a7a242b43891588245571a4cc98acf596b140294f1385649e13b0fc9112624d4648c546a7e2772f944c4b0cc1a56286d0d72f80044a89200d552bb26aa895aaa400040d4c2925069e6ef835560abd575ac880ada1e006
def certRightp7 : ℕ := 0xcf39cb125f0cf98033d678ce39befd627c458d701648c3b7df19e0f3981a2fe632bf04ef1e63a2678d301dfac638ab14626c47886f6debbe182706e07c0181701dffbd37b2f313955f12802968156584a3945114a9535c3c00096e2529e530a4d30808532008005adaf60e8e21051a2d000100900acb5d225c4b694d1c0d3894a894c292506ad624a9d06ca814f2964007dc979fb3fa7e49ac627351822c3900ccb583686b3909ac830354648c625c4a51aa249b1fb26a7f4fc9f725f16dcbc5f8aae3567ac5890ad56593346e00941a7e890ad224931bbe000cdd7b00ab709dcbe880011692d0590afd5200139e41c1c80064680c9c998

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
    else expandp7 4 (w &&& 2047) (unpackp7 steps (w >>> 11) acc)

def certTokensp7 : List ℕ :=
  List.foldr (unpackp7 64) [] packedp7

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsatp7 : ¬ FormulaSat formulap7 :=
  check_sound formulap7 ((List.range formulap7.length).map Nat.succ) certTokensp7 (by decide +kernel)

theorem lowerp7 : ∀ s, HasCircuitSize 4 fp7 s → 4 ≤ s :=
  size_of_unsat2 4 3 fp7 rowsp7 rowBoundp7 unsatp7

def fp5 (x : Fin 5 → Bool) : Bool := (4294495232 : ℕ).testBit (tableIndex x)

def permp5 : Fin 5 → Fin 5 := ![4, 0, 1, 2, 3]

def permutedp5 (x : Fin 5 → Bool) : Bool := fp5 (x ∘ permp5)

theorem depp5 : ∃ x : Fin 5 → Bool,
    permutedp5 (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ permutedp5 x :=
  ⟨wordInput 9, by decide +kernel⟩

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
    · exact ⟨wordInput 5, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 5, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 4 permutedp5 s depp5 nonconstant rotated
  cases b
  · rw [eqp5_false] at reduced
    have := lowerp6 k reduced
    omega
  · rw [eqp5_true] at reduced
    have := lowerp7 k reduced
    omega

def fp2 (x : Fin 6 → Bool) : Bool := (18441958590827724800 : ℕ).testBit (tableIndex x)

def permp2 : Fin 6 → Fin 6 := ![0, 5, 1, 2, 3, 4]

def permutedp2 (x : Fin 6 → Bool) : Bool := fp2 (x ∘ permp2)

theorem depp2 : ∃ x : Fin 6 → Bool,
    permutedp2 (Function.update x (Fin.last 5) (!x (Fin.last 5))) ≠ permutedp2 x :=
  ⟨wordInput 10, by decide +kernel⟩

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
    · exact ⟨wordInput 10, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 5 permutedp2 s depp2 nonconstant rotated
  cases b
  · rw [eqp2_false] at reduced
    have := lowerp3 k reduced
    omega
  · rw [eqp2_true] at reduced
    have := lowerp5 k reduced
    omega

def fp10 (x : Fin 4 → Bool) : Bool := (64640 : ℕ).testBit (tableIndex x)

def rowsp10 : List ℕ := [0, 3, 5, 6, 7, 9, 10, 12, 15]

theorem rowBoundp10 : ∀ r ∈ rowsp10, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp10] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap10 : List (List ℕ) := enc2 4 3 (rowFun 4 fp10) rowsp10

def packedp10 : List ℕ := [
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

def certLeftp10 : ℕ := 0xda3b2f666cad91b1b61ec1d5fafb58eaed4ba7733692d41a7b4a674cd1a6340e6cd23a3b3ce78ceda1341e80ce59ef3be75ce59b72f667cbf8e302602c7790f2165bc8d7cb0860acab9531e5fac4795b08e0bc1382327e4cc6f83f06e08c9d79702e24c718731362ac838f31061fbc189b125fec057ab19e2bc538970ee1bc3385efee12bd57bf0d618c2d80309dfbc057e2f060ec1981efb605c07806fe5f8bef7b2f3de35a2e7a339db00020d21a3a393179aa93945200965c5c4cc994aa0958a22306980900e4cc98ad65a4b3165ac912a274ae2ff56ca201bc56b5a0eed6d7b19a0b0e10d300e96c00452550a90c51898a233ebd8b815ec8e281722d45a0559591389952e24a4921acb10a528c4f09d87e4ac9551da32462a4962abf0da4ee5f25b0db1293206953a1b435cbe001126240005520155a2a3000b5d4ba8c4f377ed680439600557aae55b1061fc3b
def certRightp10 : ℕ := 0xbe5b3b66e69d93b1f626c2d81aff5aeb0d4da934f6a1d23a7f3369cd3399f41680d25a3f44e83cefa16f9681cfd9f33c676ce79bb36668cc194302e03c4791315641c778e2f060cc1782726e05caf91b0860acab95303e4ebc784707609c9f9331e626be57831be43c858f71463ac7189f12e1dbf580483e30c5589b1261cc358630b602bf187b0de19c2f8570a5f60db84af960fc1b822ff2c9c09808335f9bd57b4e65e48922e13483b004985c9b9100e414eda8d89e1a14906712b1454cb924cc9955b2a43151422544953aa5d462884ce9a14d200b5ab2c3390555c00556ab600632d9d2a9548626280031a75ec0480700a00d542724dd1212d9f93f67dc979fd26b19a3145c728ad0fe9353f67e4fb92f8c2e662cc5571ab4541a7e4f311d5a39a5064cdcf0025ac9fa23ab38904c6ef8043364d89dcbe87e715692cc57ea8d5790200e0d8e7907072d5591939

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
    else expandp10 6 (w &&& 2047) (unpackp10 steps (w >>> 11) acc)

def certTokensp10 : List ℕ :=
  List.foldr (unpackp10 64) [] packedp10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsatp10 : ¬ FormulaSat formulap10 :=
  check_sound formulap10 ((List.range formulap10.length).map Nat.succ) certTokensp10 (by decide +kernel)

theorem lowerp10 : ∀ s, HasCircuitSize 4 fp10 s → 4 ≤ s :=
  size_of_unsat2 4 3 fp10 rowsp10 rowBoundp10 unsatp10

def fp9 (x : Fin 5 → Bool) : Bool := (4293969920 : ℕ).testBit (tableIndex x)

def permp9 : Fin 5 → Fin 5 := ![4, 0, 1, 2, 3]

def permutedp9 (x : Fin 5 → Bool) : Bool := fp9 (x ∘ permp9)

theorem depp9 : ∃ x : Fin 5 → Bool,
    permutedp9 (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ permutedp9 x :=
  ⟨wordInput 5, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp9_false : (fun y : Fin 4 → Bool => permutedp9 (Fin.snoc y false)) = fp10 := by
  funext y
  revert y
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp9_true : (fun y : Fin 4 → Bool => permutedp9 (Fin.snoc y true)) = fp6 := by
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
    · exact ⟨wordInput 5, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 4 permutedp9 s depp9 nonconstant rotated
  cases b
  · rw [eqp9_false] at reduced
    have := lowerp10 k reduced
    omega
  · rw [eqp9_true] at reduced
    have := lowerp6 k reduced
    omega

def fp12 (x : Fin 4 → Bool) : Bool := (65152 : ℕ).testBit (tableIndex x)

def rowsp12 : List ℕ := [0, 3, 5, 6, 7, 8, 9, 10, 12, 15]

theorem rowBoundp12 : ∀ r ∈ rowsp12, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp12] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap12 : List (List ℕ) := enc2 4 3 (rowFun 4 fp12) rowsp12

def packedp12 : List ℕ := [
  0x1bc6002d629e534a341d41c91844ce7007396440e490f38e438e290d0007320ec8a01a348018d101833c058cd01432c04800bc4bfd01008402d00ffb3f001778fe1fa3f07d8365e1217780cb90a32a424c990800066a0447e,
  0x1b58c04352fa982b4a5cace96eb165aac0966afc005ec1084d0029331064c44112f1037aef55e9bd00009c1360db77a4732339001ce293739ac94e3b22bce72c9d1010b23fc2c0fd0ae40c3442f482d8d173674819d904675,
  0x126d6b6498952640149888b25e229c8a76bf79eef4cbecee4e09b1340d3248c55f80cd7d1374542bb7df5606cbeb7d148df372c2c6f96ab4007f836135920aee5dabc97aaf52d1b3518834032ee070bd25fabe57c99ebd300,
  0x14dd18cc94542b87da429fb67a7f59f5f5bf9ab0ff06c2732540292f1804cc5c9311717fafe866be924b3e5e90d7a809b1340d84e24a00525e300998b92622e2ff5fd0cd7d2491359208058386d91c4e58367cbd21af501fe,
  0x10aed8d171030d0d9d206a153ca688203793324ed648c83b2281db5e5362b14f8be51821c9c48e72aa35cca9fbd61b24b1ff60a4dd821cd6079f55fe01cef802fa291be6e5858df22692509cc95d567f89b06c92d7fd50869,
  0x174aae89cc9abd70223f612d08b7175abfd0784307e0e0098375135440e0d304c9920ba04e591039243ce390e38a4360e48c5362b14f8be51821c1db5e72aa35cca9fbd79d6f1e80cfaaff00e770da4e64d6060b23fc2c0fd,
  0x1c2e32c18b303a2cd0f1b3a3eba8d39a6d4d385591104c0cc6c7fb19d424087e03ac28c80e5007392c7ce3b1e38ac76f2dadcfc7301d103940d4ef3e0dd44d51076a15187301dc9e404013099ad4b421404b5d4f235c9b48e,
  0x1d0d84307938c34065979ca19800c6581365a705fb0ec7e839c67b0dd46999320d001000ccbca6c32c2c66b09196c23518d001064e528031a20946781519a03c6580e666775969c26526e751a6a4c89830c0031a208067829,
  0x1950038650036526e066b0a19ec31f80e1328018c9ca532f298cc8f21a2081fc1d266074713b9451589b0c00936899c50a6513189712623c444d458e217269fdc8a76bf7880345ff50d83b0961fd09a1d65acd5938770e61b,
  0x1bcb6b73f29ec629b4810379564ce16a38cec8b21592cd4aa714d83ac5f2149c494d484d45468ac54e5344a6e8a8584ff49626f2a1301b87e0387445fccfbab194a6e00665654df44da19d50628736313075fcd589b930937,
  0x1cfca9550a9bc62a313726d4d49a1322604b4a7a5694039001f0a1c527c3f436637c6cda12342ac6b826559039400ee4f5e5d4aa9550a9e5378c54626d4d07325613a39401f0a03b4407349e63438a46c7e84985e90719e32,
  0x1c629a0e51020743f258804c784142de3b6c48af50a9f5369a0810fe1f80d6585e647a0dd09b670ccd6821ea553ea481d63a07f79f5160dd4296b1c80420a0ff06ea26a88381d6094830b89e0354590ac969cc95841f1c630,
  0x13d89ccfae394b66b71364200a70b54612d4f7f343e7bbd5a9af163f674cd99ab3265aca7468084c92cef324606e84db486c6b410b52aa15240e87ecb2d0379f1a1c523640425e33c659da5863ac2873f1ee38c619f94fa9b,
  0x127040c1d4b4c128dc1aa2b6c8185b185a2052c54f4ad5486847ecb28ccabb26c6254b8bf2664bc9592724647d2391321df373e335cd8c472a2a49b4964d8795309b73fe5edfe0fc7e238d349d27f23caf01959529aced26f,
  0x15301a532c6131f138ad29f48aa310703a968d541f64e6cc1a307607d2aaff0dea04ca4e081cb59284dc4c135150e453ab94d12a4a2c16c8bc61d4b21d5388df3b22bc85098906946c8185b185a39928354693d241af50265,
  0x1cbba622ca7573d96f2d659cb1a253b657c29838e7e3dc718c32b655d539430ee9f674cd994a9b4cba34810fc0740209bcb9c0c12c82847c64d6d09ea1c62984810fe1f80de5c05c2098182c8ff0b03f42bea14d240b27dff,
  0x165804d9400ec85a519b82c66809c36e61c6195b2aea9ca18774fe3e27002065cbbbe8a46f9b961637c89a494c1daad3293826d2eb40de738a4f8e4939c798df1b42e47d8ee15635c132e31d649cc18a1301b9d3392b2f64d,
  0x1ccd99731e4fc9b97713e8a729a253b642caf83b3ade3d019f3496a6c7e807320364cb2f2f324606e84db486c6b41087e4b9c939831426037397f31e15c9f97b26e98d34e632c6894ed95c9b4ba2072d5324b36760c599822,
  0x153699335669cd00d80426997c4f8e200739ac96f38fd0d87249c9c72718f07f866c6cda12342e47d8ef26e5dd159d74067cd1d99ce51020740d433cbdd0379ce293e1fa1b0e493938e4e31e0ff0cd8df1b36848d0b91f63b,
  0x1d0f9eef56a6c7fa373266b06d300148ce00785d9a1e31a2c46f01951f4ff0f219bcd9a171f66b0069b65fb0a1998658619400c664790d1040fe0e93303a389b0c623c49886fd868bff2f71be66ccb98f27ea8c25a6f49eac,
  0x15938770e601ceea6d00e6406e1a660b9e1a19b5b98cf7103f2589cd25b9763029cccce645da6d97e4142db6245799717e26c998631ce4bc4792b24e24c9189723e21d237ef22620c877cdca8a94d32f932cbcc85aa34de95,
  0x1d1d99ce56641f819c1d0374c330d888d0cda03ef01951c2ca4dcbf137466f36685c7c33b358054c130992904c0c12c7f843c1185317e341fa108e2914c998cb19b5b42708d0a639c9792b24e48c4b91f48e44c419d703e93,
  0x12378cf0a64a8b29d72ba64384cb00a8ce98498661e99cbd9734e5fdcdd79703ea7befa4b4766739465b34e680ce0e81b8081f93118e100008720039c52298e88284739a465ada1384685324e5dcc1852fc628ceb81f4adf9,
  0x106d3032160ec25a6f47df7d0fa9b1fe8d2059ac9bcc62d91653aa9643995d321c2658054674c2c48e35364542c6a4909b5e092d6821699cbd9734e5fdcdda9f3ee7b97d9df3566919419c1d0370103f66280739a4831a1c5,
  0x13fa60cfd9673ee57323e91d5581f49e7b97d9dc348379902c710e43be77cb076abcdec3067003c2ecd0f43fd1f4650030d104a6647bb333bafecef62372ea422f1875392a8e54c41fb31731e4fd3397b2e69c73196344cc1,
  0x13ee57310e4706f321c9a7fc8ce453b645bf7913106aad2184749acb59ab270ee1cd0784307e7161c3430cb0b19ac2465b08d46020c9cca98c32e5de22d299bf07680ce04e08100832532430b6546e40a60e4bc8588b4a5e1,
  0x1200ff47de994dc3132e65ec4f88af0ea4d357fafc5fdc559bb39e71d5434f39655d53a780419799929868b1032d3248185a6c48af32e4cc73898c9cca0126d30c6254ca261338a1c9190b0d623c4988b275e13fa60cfd967,
  0x119e054e64a0ce8cb4e103b48a0d515a6596ad98343630b432e5d90299264e6565f32f3330ae5ccbd89f2ee42c4593af0ea4cc5a2afee2acdd9cf38eaad21a9efe67dd580226682c19400f0bb363e2cd0f40d162033d86bff,
  0x1c320cc658271a20bc6682d6767f59a9eb66e7d0044cd4dc3132e65ec457875269abfd7e2fee2ace79c75569dd53a7a67963524853304222338a1304c2
]

def certLeftp12 : ℕ := 0x69fd3da234b690d1fa3b3f68bd0ba0b3f677cef9df0b662c238af0ae27ca7946fbe4ec3d7eb22e07c837b31f630c597e2fa60ec057bb01e00bdd82b04600c0b80f015f7bf37bef8defbdb79af200100401e6599698ea14668d30106589b8ca4028b000902466aa41ca6c000334c78bb8c5181cc39413001ebdad65a4b41662c996ed24cc20e30e5b0b195a5249dd372650045f573afd8ba6488386747b2be5703925891c1a11d43a871495ad954648c597a542a183308f1520004308f16725148a645e4b5962abf0d729c67ca40515ee51ca1006bcd78b2300126c1f03d0780ec1b807600406d6d7b000b465f4970cea814bae14dab2161a985b61ae4886950a2a16606b97d77c0048f4d0af97f2ed0080d57caf85ef22642806
def certRightp12 : ℕ := 0x2c5cf39bf4be0ec239034662e1a78333fdefcf59e069e27c3f98b2fe5cca994b0061ac0180b235e3c017a100839c5b8af14df5c3d7bf0b611c0382d92e0720f812fbdfcbf57d967df0bdc0daf28360ccbc83480026ae5001af3194804c91020010a81a137076e7a4dc550089c94f26c552a854c297720c0178c975ceb856dad16c48015003b53aa5d49a8d8bf1662ac4f0d0a696b06b0006597c9016cc3fdaaaf83970c1161c984ed7d4b2f73967dcfd9fd8c517142b8c4d00092da614d64d9cbb871a6b3d642c357d1700180519abc8019c700066c03c8f9121b4819011fe3f4009ccb5a0117c30092eb315f57b004e69cc2d271ab2562c605a0b0cfc8020cee556b2d15fabb647ddf70cafc9dcbe208004e7907072c8c9c998

def expandp12 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 1504 then sym :: acc else
      let shift := 11 * (sym - 1504)
      let a := (certLeftp12 >>> shift) &&& 2047
      let b := (certRightp12 >>> shift) &&& 2047
      expandp12 steps a (expandp12 steps b acc)

def unpackp12 : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | steps + 1, w, acc =>
    if w = 1 then acc
    else expandp12 4 (w &&& 2047) (unpackp12 steps (w >>> 11) acc)

def certTokensp12 : List ℕ :=
  List.foldr (unpackp12 64) [] packedp12

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsatp12 : ¬ FormulaSat formulap12 :=
  check_sound formulap12 ((List.range formulap12.length).map Nat.succ) certTokensp12 (by decide +kernel)

theorem lowerp12 : ∀ s, HasCircuitSize 4 fp12 s → 4 ≤ s :=
  size_of_unsat2 4 3 fp12 rowsp12 rowBoundp12 unsatp12

def fp11 (x : Fin 5 → Bool) : Bool := (4294756352 : ℕ).testBit (tableIndex x)

def permp11 : Fin 5 → Fin 5 := ![4, 0, 1, 2, 3]

def permutedp11 (x : Fin 5 → Bool) : Bool := fp11 (x ∘ permp11)

theorem depp11 : ∃ x : Fin 5 → Bool,
    permutedp11 (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ permutedp11 x :=
  ⟨wordInput 5, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp11_false : (fun y : Fin 4 → Bool => permutedp11 (Fin.snoc y false)) = fp12 := by
  funext y
  revert y
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp11_true : (fun y : Fin 4 → Bool => permutedp11 (Fin.snoc y true)) = fp7 := by
  funext y
  revert y
  decide +kernel

theorem lowerp11 (s : ℕ) (h : HasCircuitSize 5 fp11 s) : 6 ≤ s := by
  have rotated : HasCircuitSize 5 permutedp11 s :=
    Rename.relabel_size permp11 fp11 s h
  have nonconstant : ∀ b : Bool, ∃ y y' : Fin 4 → Bool,
      permutedp11 (Fin.snoc y b) ≠ permutedp11 (Fin.snoc y' b) := by
    intro b
    cases b
    · exact ⟨wordInput 7, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 5, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 4 permutedp11 s depp11 nonconstant rotated
  cases b
  · rw [eqp11_false] at reduced
    have := lowerp12 k reduced
    omega
  · rw [eqp11_true] at reduced
    have := lowerp7 k reduced
    omega

def fp8 (x : Fin 6 → Bool) : Bool := (18446743665431805952 : ℕ).testBit (tableIndex x)

def permp8 : Fin 6 → Fin 6 := ![5, 0, 1, 2, 3, 4]

def permutedp8 (x : Fin 6 → Bool) : Bool := fp8 (x ∘ permp8)

theorem depp8 : ∃ x : Fin 6 → Bool,
    permutedp8 (Function.update x (Fin.last 5) (!x (Fin.last 5))) ≠ permutedp8 x :=
  ⟨wordInput 18, by decide +kernel⟩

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
    · exact ⟨wordInput 11, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 11, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 5 permutedp8 s depp8 nonconstant rotated
  cases b
  · rw [eqp8_false] at reduced
    have := lowerp9 k reduced
    omega
  · rw [eqp8_true] at reduced
    have := lowerp11 k reduced
    omega

def fp1 (x : Fin 7 → Bool) : Bool := (340282346559300451752757687031884152832 : ℕ).testBit (tableIndex x)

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

def witness : Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [9, 5]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [6, 11]⟩, ⟨.or, [12, 2]⟩, ⟨.and, [10, 13]⟩, ⟨.or, [14, 4]⟩, ⟨.and, [8, 15]⟩], 16⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fp1 10 := by
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [FanInTwo, witness]
  · decide +kernel
  · decide +kernel

end PEqualNP.Outside.V_meta_108001__k10

theorem PEqualNP.Outside.V_meta_108001__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282346559300451752757687031884152832 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282346559300451752757687031884152832 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_108001__k10.upper, PEqualNP.Outside.V_meta_108001__k10.lowerp1⟩
