import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_107903__k10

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

def fp4 (x : Fin 4 → Bool) : Bool := (60544 : ℕ).testBit (tableIndex x)

def rowsp4 : List ℕ := [0, 3, 5, 6, 7, 9, 10, 12, 13, 15]

theorem rowBoundp4 : ∀ r ∈ rowsp4, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp4] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap4 : List (List ℕ) := enc2 4 3 (rowFun 4 fp4) rowsp4

def packedp4 : List ℕ := [
  0x1b58a814d28d074d524784120d78c1f0ff0783f41d90107a0008235591a15db1a2ebc40d503b550760014d28d0740e07ec8c01a348018d101833c058cd01432c04800bc202101afe402cfcffb3e001778fe1fa3f07d8365e0,
  0x1bda41246b5491ea6c562a117ca304383b6bae5546b9b53ee193468abd52faf4b0039f7a1828000da4e648068bce4042c905648730039cb220724879c721c71486b694803fc2c36345c3f64641c4197881aa07bcd796f2000,
  0x10d4be660ad2972b3a5bac596ab0259abf0017e6fc0de32e374ca8dc32636df51b2bee025ae00335a96842df600ebc2bdb03bea4d46a9331a84c46992f1a4e1934139920e955d5f4bd57cef9323be21b6ef49300fb78e4b22,
  0x14c9b836fe92c1da4701690c14b2704e8fd1da312d86992e2e70268d4ece404adecc061b6fedfcd1980865601d1a9b5c608bbfeb16ff5fdbf9a32fd2bd5188365e2bb976af01c2f397eaf95f2674b46cc032edaf4bfed6300,
  0x1d41b8b13c842700171369dd39a6f70e8d92e968d993760601976d7a5e466afc0de32e374ca8dc32636c99e1cc3786b0ce98d2fa31f5c9bbc61687f87420219c7e8656c48adb724f6d08f4002a7542a6c8310406b26843387,
  0x100632c098d105e33c1732f396cb4e133b3de34f156e34e49993262b070338018cb06c344150cd050d05033373d6020000075e09e06b0d3c54c0dd22b20066b4029b2c537d751e9dd39a6f70e8d92efae4dea2be8b630d6a1,
  0x1dc6a6d34e37bc61bc7f8431fa125b6a496b684dafa1c20f8db19ee3548a59491042000de502176b61101d635438d7825839c698cf71a965240d080c9fbf03cb1963132a411fc1d2c61010fb5f6af7b8d3aa6f4d38bc0c8cc,
  0x1034fdce632f397909c9a7e8b45d54c2256c0144ca8e13263806680f196039f89ba6526e53088f71a9b22a16352484dad043bef8bf74f04df78fafb6fad158e562ea6dc819c1b8ff946c8b1c5ed0768cdb105cdbc73ef4633,
  0x15272958864319e054cc00632a384c98e032e39dfa9c365a709f89bac88e453ac582d8a590e35e0937dd3088fc5ee35366e98a858f82292427bedad042c7d7db7d68a593827536e4198328338371fb29076196bf0c43218cf,
  0x1c33a63721000ce0ea530031a20bc6782e6767bf23b9f545198ccaa4492db037de71fb2906680f196039949b94c223dc6a6c1ff28ef15f706b26b17e37dd3150b1e46c8aa98d0f04df779758efac17a2962ea6dc84003383a,
  0x101cca4dc8d105e33c17261232cecf79cc00e7258f64773ea8a33199548925b606f396c7ef38fd08471c8a9c5228d6d098ff94708d0a5e206b26949ca5bef8bf1bee9c8d915531a1e09beef3107c9d8d326e2adfb86f24e48,
  0x106a8f774e45e08da43390094f1b159efbd63adf5a6a2be97ff05e8ad6c1b7036e4c9e1f6f38fd0f43fc2c3634678ddb9a6007529b20aaa35591b8246c56788370de5d6bad3515f45b186b50e8ed1819c804a701e330018cb,
  0x1d1fa837165761d90c66b093297e0793f83a5c0b4b706dffbb168f0532c648670ca4d32a53f45a2eae4850a6693b911c8a75c8ee7d5129844b160b6296439198ccaa44937881da60bef8bdb907c6d81b9b00526bc12d551aa,
  0x13987281d0351ff2b0039cd25a72c9642a45991a2e28a72a2a534ca932f98764ec8d8fb191e83493e7258d9c76347158cb690ce0ed0735507bb154b96c52658d4695ade9b836fef3de513d32e52d85ad754eecd82b332c6c0,
  0x106b2b42d90473c9a654e4332fc1c9c9c8cf6c60e2b176c4160668326787d7203a055d1a4d0aa749edbc3a002cf59e73c677ced9d73a673ce59c73866fcdd9b73666bcd59a734667ccd99732663bd1937156fdc3792765705,
  0x1d5fbe707e0ec1b94b616b5d6982f01ed1df19ff3f39dc86335b967d66db1f6323d6d21947e00420a16c8185a1ff2b0e692d6c48ace592c8548b32345c514e5454e57d8bb137bf06bcb8fb736ecd82b332c650dfc9a06503a,
  0x189e9975d107c6d8cf7ee86c91b736068fd41b88820fe06a71e586dbe0e4e71c6debdbb6b816d9db1be76be92dadb576a6c2bc9ad754eecd83adb68df3df17873f90595e4771c6debda4125042743b95d5299952e5b149963,
  0x1db3b637ced7d25b5b6aed4d840e71a633dfba1b657053940e8e64b2db7c1c9bedad8bb137bf060738d319efdd0db2b828fe07471658e85dbbb27646c7d8c8f5b48651f978d8e83b41cd5646e57d8aa34ad6f4dc1b7f79ef2,
  0x117641657e7e4df2cf2bec5d89bdf835e5d637db7d60bd837af5b6d1be7be2f0e7f9692a744e32c639f744630d0fb6b81696e0d7935aea9dd982b5b6d1be7be2f0e7f4df2cf6df072738e0e2cb138f2c07fcacdb441657f02,
  0x11ce658033f538264d83b2c02632801995208334194043eccf0fae403323c9d02ae7f074a349a1c82a9d27b94514345cf0cf710dbc3a45d2fa3f80229b45840d8fc2b25872a591cd2763f432c3047cda11ee458c4a7341b9b,
  0x32348283f6a88381d4b451a56b57ef9c1f83b06c4f4cbaeb5aeb4c16b2704e8fbfb7f3464b6
]

def certLeftp4 : ℕ := 0xe07c037f6fcdebbc777eeddcdb8b756e7dc3b97696d0d2db3765ec3d79a475f694d7baef5d690d41acb586aed59aa753e9ed49a7b4ce95d27a2f30e51d099fafae16cab83b06e52c2984b40df9cc197b2e65acf998b2fe5dcb796715e42c7f79b05609c8f91308654ca793f285fec7780f1e627c5b8731f640bc189711e21c038f31d602bff81af4e2cc4d7eb0c617bd37c712622c418130ee06bf97830ae13c2383f0660bc0f817005fbbdd7ae568273c6b5d34197002b0e49afc0752b814c3138e01539a674ca8009b13926a7f4fd9f93ee4bdcfb998cee4e2cb918aae343406739eb44c98cf196ff99b26e73518d50acb95400151a7f4ec00965ac99500e46980900e4cd6bad218a5f4c7898006284548cd690bfd78aed3686cd668079456b41bdadaf63ec7c9e493c01d2d80093b5ec5db23938670c598916e5e8542aa530a19429315b0b496606d0d62c4ca9672ba570452915489dd3726d5c4b5d62abf0da4ee5f297591259548695cc1b435cbe0012564a199000bc802aea5fabb000321640c8d922dc5a2afaefdad008be17baf620600645c84
def certRightp4 : ℕ := 0xd9fc075cdf5ded95b786eebedbaf266e8d57b9b69e80d87b3b666c4d7baef5fe95d27af348ea8d71acf20eafd5baab546a5c5da7f4d696d297c342662d0ba0f1fde0c2395329e0cc2b84f415f2cc397f2ee5bcb39233065ecb996b2b647c8993ef6650c5790b2ae0fc1d94b28e09c798e71f63ac9792af2629c7f89b12622c418f71de27bf57fb02e2dbc180b0ce06bf98a312e23c4387f0f618c2f7d70b614c2584306dfac11818335e9bdf7b1340cb66d25654cad068b143686b0000dc67a3e00e0024e8c5142261a40059082c4ca9672ba570452a3522a913fa774ec9b936802950b707d8f905209cf21e3176a70c7ad1202009cfb937221a16bacd0cebdd7faed369271732e24e6a69502651a099d342744016b469d7b01201d659c820abdc00af65fe65cc9bfe006bb4d9c9c00abc5374944b67e4fd9f725e7f49ac688c5171ca49692ab996e2d15fa4d4fe9fb3f27dc97b998cf1662ab8d5aeb45642c357d24d7eb9a5924cdd00025b0b0e49afc9284c6ef80600866c9b2dc2772fa459c738a72ce6ad2598afd762f820473c838390080d991939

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
    else expandp4 5 (w &&& 2047) (unpackp4 steps (w >>> 11) acc)

def certTokensp4 : List ℕ :=
  List.foldr (unpackp4 64) [] packedp4

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsatp4 : ¬ FormulaSat formulap4 :=
  check_sound formulap4 ((List.range formulap4.length).map Nat.succ) certTokensp4 (by decide +kernel)

theorem lowerp4 : ∀ s, HasCircuitSize 4 fp4 s → 4 ≤ s :=
  size_of_unsat2 4 3 fp4 rowsp4 rowBoundp4 unsatp4

def fp5 (x : Fin 4 → Bool) : Bool := (60640 : ℕ).testBit (tableIndex x)

def rowsp5 : List ℕ := [0, 3, 5, 6, 9, 10, 12, 15]

theorem rowBoundp5 : ∀ r ∈ rowsp5, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp5] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap5 : List (List ℕ) := enc2 4 3 (rowFun 4 fp5) rowsp5

def packedp5 : List ℕ := [
  0x1bc2a30e61c6206fe55e83abc86b41a9b36be101ad039000a5d491c607178d479c600e715471cb522725485e2bc273082bf601080d3620155a7fd56000bbc7f0fd1f83ec1b09cbf21ae660031971ac6546a9931a8000cd5e0,
  0x180c0dc835ed068404198ff0643f418decbd69e0675ea4ec32d3a8d18037a6f3008bd09f8cc00632e9f4caa7c3269eef3de60103460080d1a400c6880c19e02c6680a19602400323800a34e5007392a30e2a8abc5795aa834,
  0x1596b249d13826c4d099067814242f7e2f3f6e443f0005a0b243606a26b02450b9f4458bd0b39b1300016b2d30d81a899c081564d0029331544c45492f1500009d13826ce9203bf23eeaa0fcaa93f6aa8feaab00177836139,
  0x13244df00069bfe00c65c0f3357f80299c00e67800409682022fe82f1a17f0170cd05a32c160001a57ec029310e64bc395fac5f0289ac09267022fce32bed8c6f9e30273018005de26c1b20588425c0149887c724812f8000,
  0x14ef7a6f30d0194020cac120084042e9030a03f426b6d3b4d9ce4000c678007f607c0c0e48085d2061407e84d6b66b5b69da6ce7230283539f0c4806048c486efc5f173626b01a6f30d6b530b3704400165e334d89830099a,
  0x1bd40519616b000b2f19a6c4ca9830099a3244df000d21a033834dff00705475c2636982703de3c11161003910fe00164e33c027189be000d37fd324143230086919800c65d3d33a05379ef45e64e4650045fc8269e4675ea,
  0x10107360c41519f04d32414bfc71c7080582d08c725e5c349cc52619c3185f0b615c28e7d115efc277eb0963abef8e71c646bd18d71a5ebbcd8049be0b0d2020ca417c14348cb8d180664c002724d8668ca19200b05a078ca,
  0x11fa151b41cec1381c002a454380b00102bfe3fa0d1667e02df0f61dc3800132a60010018cac1900187402966c38fc05b99482e9920a1c71c308c725e5c358630be16c2b85309dfac258eafbe31c7d8f71e60cbd78ef05869,
  0x1c3385b0ae14c277bf0963ac657db1c646c6b8d0e6c18bd77a31de0b0d202132c1c1fc720039cb1e30c0e7c2837a0d2f21ad6b40e4e2a851fd06af2de2c1f7ac1c9a7206fe6f0aa4542a794ca92518730821c683601080856,
  0x13680d2f21ae844384002975257fce3c1d51640a0d0ff50c71a0da9826516904b9311099cba32f03032af50146585ac67c13c091890db9b1349bcc3bff19865b050be7e85b2ff00582c6560ce17bf49cc5239f4457970d618,
  0x1c46e690dc2636918ca22a1835827039037f378ce3c1dc11161003910fe9960e618c27866f79cd83185b0961ac297970ae3ac658c71f63dc798d1aae22c438830f86983ea24e400738aa1ef15e1398728e303a20307874426,
  0x1bd0dc83163b1a019c1a0081fb08866196c142f9ff1877e85b00026f4ca668ca19200708421102c0c100808561fa151af1b36d0738002a1532a5f000358406199b822bfc014c033403a32afe2f519ab807e004203078e58ea,
  0x1bf8bd466ae039a4221a9dbc3519d10b9e1489ca0b1050a232c0eb353000131342132b0670bb8d3e915090a9235b865cca0f8c04f14f1c86cc135ad038c0a0ecf42aa2ad88f12c6c452e690b5f0c497e719631c6f83b1ae34,
  0x120581823901082da4eb361388d7cdd800542a654be001f80ee1300738ea18e2a8539a420e59063924141d9e855478db90631fd7b42f5e286a76c8085dc1edb4ed5e15489cc820fc06f097050d232e3440019a32864a01424,
  0x14d86030f38c0eecd00ee1d4c106465412c3865213a73148e7d10c6629ca90ed1c7510db02ee23c4ae690b5f0bf38cb18e37c6b832f463b1a019c1d0370104061419300989a10c028480013926f4ca668c900800c65213857,
  0x1301879c60776680770e9018517defa26083232a0961cc0a0ee130fd8440d6106045304cb046258c485e2d2058b07f2f85f8c737c71ee3cc198ef0586701065614c1e3963e0e68e585e726119aec3118507e1673024a2a9f4,
  0x184d19d108fd844e78520358409ca13e04c46a6099608c4b1890bb9a42d16902c583f97c0cac290cc00834c1fc7f8e7065e826d02ef9646c6a00310904c3e1b2150506ce72081004bc7860e3c1d8c283f0b398125154fa26c,
  0x126c1b41d036b590b6f68652021907f8631fa189b99e3c0a0d4d0aab15ea3037e2770c7c01dacb0d90189c42bc8791af5e0dbd987ebd42c80e4dc56e270d90ab12642bfa8015b603bc1907205e620987c9c42b84b86b0283b,
  0x1b589ba5ba4c9828fe5ca3b96a8da59a350012eaefc304e78a2f9ddf4cf89c359ef5b98ab14a3197a8cd461a70709865ba4c9828fe5ca3b96a8da59a350012e89b06db5b0b8d0a8c0df825c31f0c1d8a313e43be78dc00354,
  0x15978a322642c8b8aef5dec0da4da195ed0ca404320ff0c63f4313733c60da16e0fb5b0b81dacb5562bf146440d902c9de2dc590c25da324b457c9ba7100c96c82a6f000d5315a339788c5461a797e8d15f1ef07098435267,
  0x1c864da05df2c6f906f4e2bc5d7ac36c35647002f64368698a09bacac8990b22e2bc5d7aef606d86b0c89baca0d901b22e2bbd78baf61398690b068c01c577aef662ebda194808641fe18c7e8626e678c1b42d5562bf0783b,
  0x1c83902bda6f2090d800439350d541ae154b61bb08b873d98bd14c6d2ac8015b1368164e6032ab3d0dc833dfd012b272183a5258c0e63f6c0778320e40af69bc824360001b21b8ac7488a13c9a00cc008349ec70c1b92d160,
  0x301c9b8ad272b2f1386c86f7f404ac9c480e949642398fdb01de0
]

def certLeftp5 : ℕ := 0x18db06e24c217c706de9bf17c707e0dc377e6fae10c0783af3e0cc057defa5f1bdd0ce5f5df862afe5f40746000c3fa5813400100904010000b60bc26e5384913c0ee4848c2234227d8f6a344ca99136a5e1a0664009298203fc009444dca48e6904070002070cf81a7d52aa4f4949111f2394d69a92d1fb42019c819048083352fc024c15e8d40377f099ad63eb
def certRightp5 : ℕ := 0x18df01e27c497cefdde7bf384301e0ebcd846fb5f4be383f06de95497e2fadf20d002135a5aaf69611a13874a001322dc4dd012bd1371a001001bf5402a9536a9f4c2a4d46c678c315627abf20e0e6d68072080181a29606e0101b2a0bbea79009060740093c003680e356bad25a2b29642c52761ae5f390732008020006aa00c699933360001d8011fe73c00408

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
    else expandp5 3 (w &&& 2047) (unpackp5 steps (w >>> 11) acc)

def certTokensp5 : List ℕ :=
  List.foldr (unpackp5 64) [] packedp5

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsatp5 : ¬ FormulaSat formulap5 :=
  check_sound formulap5 ((List.range formulap5.length).map Nat.succ) certTokensp5 (by decide +kernel)

theorem lowerp5 : ∀ s, HasCircuitSize 4 fp5 s → 4 ≤ s :=
  size_of_unsat2 4 3 fp5 rowsp5 rowBoundp5 unsatp5

def fp3 (x : Fin 5 → Bool) : Bool := (4210092032 : ℕ).testBit (tableIndex x)

def permp3 : Fin 5 → Fin 5 := ![0, 4, 1, 2, 3]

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

def fp7 (x : Fin 4 → Bool) : Bool := (64672 : ℕ).testBit (tableIndex x)

def reorderp7 : Fin 4 → Fin 4 := ![0, 3, 2, 1]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem sameTablep7 : (fun x : Fin 4 → Bool => fp7 (x ∘ reorderp7)) = fp5 := by
  funext x
  revert x
  decide +kernel

theorem lowerp7 (s : ℕ) (h : HasCircuitSize 4 fp7 s) : 4 ≤ s := by
  have renamed := Rename.relabel_size reorderp7 fp7 s h
  rw [sameTablep7] at renamed
  exact lowerp5 s renamed

def fp8 (x : Fin 4 → Bool) : Bool := (64736 : ℕ).testBit (tableIndex x)

def rowsp8 : List ℕ := [0, 3, 4, 5, 6, 9, 10, 12, 15]

theorem rowBoundp8 : ∀ r ∈ rowsp8, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp8] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap8 : List (List ℕ) := enc2 4 3 (rowFun 4 fp8) rowsp8

def packedp8 : List ℕ := [
  0x16d2835af9f2838766f18353a83f620de6c8e002d62a0530a594683a6a911025b5f3e578c1a9d46aa0d80029651a0e81c0fd882034695e201833c058cd01432c04800bc202101ab6402bdcffaf6001778fe1fa3f07d8365e0,
  0x15b47156c104be00e4808381fe0ddaa4441fb1054b897532281508b25181edc8a48726945cda63076c55c322cced7b25f5eb57073ef55e9bd0af40006d27311431902bce1848084d20ab70e60073963d8e48f538e3d0e28f3,
  0x196e9fe5aa7b9669e8005f700c664649971906546399318cfa8c45f6012c50019834b41e6fa8075515ed5ddf426a300998bf2622f8978bd70c8b09cc4574a9d56e2a2bd97cef9323be21b6ef44800e7356e1c75b272d6d9c9,
  0x1c0d93726603c0180af6601be72fb24a5b0d313056b9a4b792d1d38e1137bf0006dcef7fc48dfec968c5c607fbdab16fe677bf09e1461da9789da5da77070aae5fa7957c8ad2d18900ca96bd2b7b58ae0352b1982a225ca84,
  0x157601952d7a5546680319919265c6419518e64c6364ccec1b7096797d714027102bce131af1ef2021887e8606d082b07a9952e4188203589e47e1820b069840f542420783d4a03a0707262687a70e8a32860ec1b9e304607,
  0x12d47dcab12f1327f4a81f929c4d449b9e4c91892e45a494e4924c584837fb25c4c7d7143262dc544b594f6760dba1309c3c270014fd96a3ee558978993fa540fc94e26a24e3125c8b4929c92498b0906ff64b898968c4937,
  0x1032cb0d1bf71bafd46c655c3b96133a651a0338029998a6b20cc00632ab18c9ac5beb5ef0de7b32d85c190cc00632c0c0d105e33c173413a6cb4d333b394020000075509e060e55576e9136803306014c46154e42e3281fb,
  0x1374cb8d3b2c33d9570ee584de99d328038ac3a8ca00680471cc9abf6760b06561e8a866629e1732e348678157e666595998beb9570de7b4e699d32a6200b1556099400c64d605f5af786f3d99832c3362a1ac65e0746561e,
  0x152ea5149263209164039cb5ae71d6a9c55a84080265c39a419ad9e084a7ab101c989b78ef3647cfb83d4a2924c64101a03a8b0791ad83f075840f4b5c08c0e6f467c528a481a62000785c6782932e3986581d19a0670fbfe,
  0x100e71d6a9c55a979ad6e7cc520e881c5cbc4d5467b3fcbb96b139041983287ec5b3eed782803a5b8730039c55b07256d1cb5b671d6cde6b5b9f14ba6520b168228fe0083f42210308ed70f683a8b18801ac4fbcb9f707a99,
  0x14c91892e39a4b71692539249316120dfebcb89342adc544b594f676c0180b00df397d7af2962abc4d5867b401fc0107ec5b20211881c5c39a419ae9e984a7a8e4c4dbc77972f65dcb583d4a263208330650340751756b9ca,
  0x16b67941d45d19a03c6580e65263f17b8d461150a12928b20d627e2e8ae8e482c5a554601c708c4c51540262d8ac9984ee154dc2bd390b852c54d4c15c5405bafa62cbc07ecb51f72ac4bc4c9fd2a07e4a71351271b13739e,
  0x13883fe312d120179d67e3220f8c73e1021f871630ad938c01ce2ad8392b68e5adb39ab7333e66bc19ff04663c7198af367d5a398730677c640e8825f00724041c0ff06e3f41b107c639f3180702017c023b73448d70f6e5c,
  0x173c9a63397754a84c68b5619ed013309dc2ae492739048b16cae4592a6a64fca973e10a489427216728039c75a0db434034c20781ad03ed059b93188ccdba1dc7a3ac0ba02f35e4cd1a156b29ec06b2b1e63bc6b98342629,
  0x139401c68b5738eb49370af7349823196e542829b486206915c805e78c4716309038b9a0b1766e4c623317e6dd0ee3d1d605d0179af2e68d0b7bf01acac798ef1ae60d098a47e46303acb8d38cac3c0659619ecdf155390b8,
  0x1c2078066b2a6b40f47e463d059bb17e2cca19cb3c671cc7a001cde8c8785b41e70c818ff30e60d098a63200319e0546680f1960399599865263c0262d8ac9984eb9249d16cae2993f30a4896157209162c95352e7c21390b,
  0x131e98c4662fbe9a1dc7a3ac9b98b2ae73ce191730dfcc259e4650058cc09f0fe6f31eca00762fbe9a1f26e6201395f38645cc37f34226fc888295016e8c4981cd8af4de6e73798f66e09d9400e195789aa8cf67eda430034,
  0x1c2e33c149971cd87dff1bacdf19b2226e15ee69304632dca86269035ac405699c88c9a0b17666ca19cb3c671cc7a0323e68d0b7bf01e00c057b300df3c8d7cafbde1c4f19c691968a4340018cf02a33407bf3332caccc329,
  0x18d19132ee5ac5a9be34df00b9971b3a046b6783105e306a7c14b1538b09161390c7222513299e65a064e6467d04a7cb362ec7b99b28672cf19c731e80c8f96f3f6035918ef3ae74cf387a343361fc0107eb2a33115066003,
  0x1862485cd8af0691a8e6467cdba1f26e62b5b88739e70c818ff30dfcc259e53746bbe01732e367408d6cf0620bc7a094f966c5d8f7335e0cff82331e38cc591f3ead1cc39833b8348d51486800332e398678297fc6eb0f8cd,
  0x319afb6440071a53746b0139ee3696e54282e31260
]

def certLeftp8 : ℕ := 0xd0da073f67acaf99f35662cc99332d658cad94b24e4ec939231a612c3383b04641c7d8e6fa60dc0f81b1c628c618b30660ac0b8ab1ae33c5789311e25c4784f0ee1cc337c70b611bd77c6fd5e0c17827025f8bfb7eafcdedbc8ad168c651a64cc98ad25a2014a12c858e76c9ca29004b1d62abf0db182d6c5f10652c01b00315178e42a93980f81eab754a626bdc573723340380001201d2db238a55ec4a3238a24ec35837542588529462784ec3f2564aa8ed192315269fa242828969003486d0d72f80044a8920015500556aa9000103530a3543a79bbe41c1cdad1feac157aae0023462043c
def certRightp8 : ℕ := 0xcd99ff2fe54c378cb35e69ccb96b2de59caf94f28e4fc957bf1ae33c3b83703e420058f7165e0c1382302624c758e70760bc0d8df1b634c4779314626c4988b10e19c3586069e12bf585308df4c1982b02dff0cd7eef5deebca1ae250cb56f14625c4a53000149a8d50e0ed46c4f0d0a4d4127e4f241557b554c2a540020001219ce60d30003fc7edadaf601d5b90166c00d52c5154a628c4c511a2aa5324494b71215a8010007f49a9fb3f27dc97c6173315e2ab8d5a2b1436ac7266e400127e890ad224931bbe010cd9362772fa200045a4b29642bf548ac157aae00873c8383906c00d91939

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
    else expandp8 5 (w &&& 2047) (unpackp8 steps (w >>> 11) acc)

def certTokensp8 : List ℕ :=
  List.foldr (unpackp8 64) [] packedp8

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsatp8 : ¬ FormulaSat formulap8 :=
  check_sound formulap8 ((List.range formulap8.length).map Nat.succ) certTokensp8 (by decide +kernel)

theorem lowerp8 : ∀ s, HasCircuitSize 4 fp8 s → 4 ≤ s :=
  size_of_unsat2 4 3 fp8 rowsp8 rowBoundp8 unsatp8

def fp6 (x : Fin 5 → Bool) : Bool := (4293979136 : ℕ).testBit (tableIndex x)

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

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp6_true : (fun y : Fin 4 → Bool => permutedp6 (Fin.snoc y true)) = fp8 := by
  funext y
  revert y
  decide +kernel

theorem lowerp6 (s : ℕ) (h : HasCircuitSize 5 fp6 s) : 6 ≤ s := by
  have rotated : HasCircuitSize 5 permutedp6 s :=
    Rename.relabel_size permp6 fp6 s h
  have nonconstant : ∀ b : Bool, ∃ y y' : Fin 4 → Bool,
      permutedp6 (Fin.snoc y b) ≠ permutedp6 (Fin.snoc y' b) := by
    intro b
    cases b
    · exact ⟨wordInput 5, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 5, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 4 permutedp6 s depp6 nonconstant rotated
  cases b
  · rw [eqp6_false] at reduced
    have := lowerp7 k reduced
    omega
  · rw [eqp6_true] at reduced
    have := lowerp8 k reduced
    omega

def fp2 (x : Fin 6 → Bool) : Bool := (18441957903836381184 : ℕ).testBit (tableIndex x)

def permp2 : Fin 6 → Fin 6 := ![5, 0, 1, 2, 3, 4]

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
    · exact ⟨wordInput 10, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 5 permutedp2 s depp2 nonconstant rotated
  cases b
  · rw [eqp2_false] at reduced
    have := lowerp3 k reduced
    omega
  · rw [eqp2_true] at reduced
    have := lowerp6 k reduced
    omega

def fp11 (x : Fin 4 → Bool) : Bool := (65248 : ℕ).testBit (tableIndex x)

def rowsp11 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

theorem rowBoundp11 : ∀ r ∈ rowsp11, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp11] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap11 : List (List ℕ) := enc2 4 4 (rowFun 4 fp11) rowsp11

def packedp11 : List ℕ := [
  0x19a4005b3213d06bb31b3044b4b1b2fb2eb2db2c13eb2bb2a4c3037b2909db28b2734a03c03ab260cab25b24b2336132d24714399c363b222b0751b210005b23aa1ad0a59907521ae739b200a52b2986b1f25820f25921125a20b257000212b1e,
  0x172db46dc4b441af9a6b4305810b05910d05a107057431b42b4149732d206b1ef59b3d71fb3cb3b9a41af1bcb3a2b29861a715e1a915f1a515d1a315cb39b21b38dc2b354be60bb205c23badc11b00a59a51ba3533bb2b07510005c24bf0a51ad,
  0x1430058b4a005458b56b55dc6b54b53b523201c371fb514cd4c34c14bedc51ab9a9b4f03eb4e426466b4d10d6dc002b4c9a7dc3b4b32d323321211b47004b4ab4905ab4810b73c43149b00032db4710e1080099a700b2b56c32b372e2af72c2b1,
  0x1b6adccdcbb6755e4f7dcab64dc9b63b62b61b609adb56b55dc8dc603b4a2b2371e361b5eb5ddc7dc532d9b0062144b5b05f13f05e13d05d13b05c000142b5a009b5924799c2436ee2456ef2416ed23f6ecb2336132d1439adb5845db5742503a,
  0x14464a3b72b241429b12452c82412c623f2c5037524b5fdcd03b4a2b23516361352dc732c13e0060042479b2001b71b2bb5ab2edc7244b7014413e03a0361429b1b5845db5742503a430058b4a005458b6f32029f31f299b6e55b4e6b6db6cb6b,
  0x1dd7b88b87dd60a0dd5b8351720fb38f5bf5ab55b1edd0b7adc6b4675271e5d05c65c4dc50a49b5009b6db6cb6adccdcbb67dcab64b79dcfdce249b78b774a2b75b23b5eb5ddc72469b46ee242b766ef2416ed23f6ecb59b23246b75b74060b73,
  0x1ba473f13ab5b74213d74013f741143754000244ddf144009dde058108ba305910d05a10705700010eba2b6274113e9b22432c7005497dcd32d9b02469b4ba1dddddcb9cb9bb9a1acb999a61ab9a9ddbddadd9b92b914cc648b90b8fb8eb8ddd8,
  0x181e16f81cba4177704b20bac2471412799c670527aba7702277703273701ba6000ba52780701779c4bab755175748000278baa172ba90090719c39a62ab72a2ad72b2a97292a7728b460a4ba8708276ba770727970927b70a273706ba6000ba5,
  0x170b27c9c0b2038134dbc2bc181d17381e16f81cb2317ade714127c9d0007ddbb8eb7eb36b951ad163de6b92b35b8cde5de43aebbebbdbaf0a19cf007f5cde2de1b36bb61ad199bb5b35bb4de0bb1bb034c320baf09f9cc830baebad17181d173,
  0x157438957dbcadd049915748b11848d121bc9b46bc371e32c32232031edc1dc506b1779db752bc81ae739000bc7dc12b29dadea831bc6de9174bab9c40719c32799c617181d17381e16f81cde8000bc324717814103900927c9d9561484100070,
  0x1bd5deddecbb13b5bd0baa16e06b09f9e3752bc81ae739000bc7bcf70b27c9c0178bab9db1750cf1730ce1710cd16f0cc47a52cbcedebb46bc371e37732c32232031edc1dc506c0709dc9a50a49b55c33bcbccbcb5d14092b29dab803955b3387,
  0x11096d410d6d9b4b008bde42251a217df143a521226000319312df020d9e7b4145800343ab56bdd00031e319df0bdc6dcb55b4020f6db20d6da20b6d9b4b008bdbb4900f10f01010700cb4ebda41241342446400032030edefbab121bd9deebd6,
  0x1bedbecbebbea487105dfdbab121bd917111ebd6bdbbdebd4defbe8be7dfc3131774c11c3be5b95ddb1ad16eb92dfbdfade5df99e3be4b83df847d537f5edf5df4df3bcef5dbe006d539b46581345bd0dc1baabdf06e3789ea6d610ab4f6d3b3f,
  0x1b20389381320bf8bf71719ef10216e9e3e01bb13b5383bd0baa09f06b9ec007f5cbb61ad16ebb5de2bb44b15c7bb209ebf65c9b83de1e00b7cdc2df2b46bf50a45b59eb004bf4bf341c43941e442dff434bf251e22220eb1f9e7bdcdfebefbee,
  0x1c03c029f1e03345b2cbfa1409f4005f5fc00345e0213c0379f34a5036bff740449064000345240bfa13d9f20b213ebfe0a345f51013b09be0445b4fe03cbfd4eee03e02bfa55c9f1dea32127531e27731f2792fc590582bf9ba648d11e4850fa,
  0x1c16be1c15be045909db27320244c1403913f9f79d01770dac13c12c11c10b3ac0fc0eb7c310267c0db36246b762663524e7e07b5954c4aac0bf60b6b449066000bc33ba345c08c07ba9c06c051419f674113ec0409be0403cbfd9f313d9f2243,
  0x1e15b6ffaac2cc2bf64c28c2734c4ccf63c24c23c2213ac1ae0ddc8de8c19f6252a51fc1ffa9bc0ba914010a09fe091429f929fb6ec1523f6e345909c13cc1a9f724526624326524126454c4aadc8c17e08b32b27bf5bfb039c19009c18b59c17,
  0x122120b220b203b2c3cb5ec3bbd0bf8c3aba9bfb10a09fe0951f9fe3703789eabcfdeb5b59eb17970be1a000bc7bf5b34e1927d9fd084c39b242469b3b2334d3191439fa2f5c38c37baec362772f2c35c34e18c31e17c30316434c2fe16003467,
  0x19febf251e22220ec3d9ffbdeb40e0820da00b20c1ff67319e0ac46c45c44e09a0122652043adff460424039c43c42c41bdb10fc40c3fc3e320319b1fa0046152823cdf143abe0bdd000320319c3d9ff9f952b24020e008ba421322421122320d,
  0x1c4931e45b5b35be423034e1dc433424a0b4ebda10d041e1c42446442746e30e9e4008a01e16e15b6ffaac2bc2cf64c48c28f6345809bc24c22e1bc47b3fb3613fe0ddc8be1ba4c0cde8c19f623b2c3cb5ec3bbd0bf8c3aba9bfbc06c05319a02,
  0x16f0e22e1ddde1419d9b36c433424a0c52e21ba4e07c2db3fb5fb4ebda10d041e1c7876d255e2a755d29fc4fc2042446442746e30e9e4de43aa323bd027e27c2742722471ad09fc05009a036fc27600ac4ec4de20e1fe1e27b2d1c4b57f530c4a,
  0x1a0543c41c025df144241f02a00031b318df0107a046fc27600ac4ec4de2048bc5bf68c57c5645b423034be447dc55c549eb3444a8448063c471719ef13f09ddcb1770d1c5327b2d14584f2e2457f530bd4b9fbd30a5990c49e23bd15b35be143,
  0x1c05a066fc27600ac4e27b319c4de20e1fe1ee27c5edf1443b56c5de266d5108b4fa04319a02c5c51f9fee16e1531a28afaac2bc2cf64c48c28f6345809bc24c22b80c47bdef69b3613fe0ddc8be1c0cde8c19ba4f62c1ffa9c46c45c44e0910a,
  0x1e29c0ec32c0dc31c4be17c4ac30c5ec62df1443b56c5d210c616d820d6d741ac60a05bde009a03e16e15b6f31a28afaac2cc2bf64c28c27f63c24c23c2213ac1ae0dc191419f6c5fbb3be2b40b36dc8be1e28ba4f623bac1f3aafa9c46c45c06,
  0x19fdb83c17facdf5b7cdf3e30debbe0fabc67c6683c17583d142a07badba4c20b203bac1f3aafa9ba9e2a176a08e2ee2de2c9f4039a06c5fbb3be2b36e2bc0cc20b203bac1f3aa35bb5ec3bbd0bf8c3aba9e2a142a07dea319c4d2772f2c4cc34,
  0x1c0409bc214484ace04b27344e0203da0bf6b32d99cb72b242469b3e33c17df8c71000361006c707042789c4176a081719efbe4c12e329ecc6e5819eae31bd4b9fc6cc6bbd3de2e23c6abb45bcc69bf65c8c0b1ac7382b136e379c549ebba427d,
  0x106d09fa11009c82c16dccc81c80c15c7fc7ec7de36c7403da0bdc8e35e08e0335234f34dc7cbfba103bdc0e386578c0dc7bc7a2b3c79c78c770a1144c1a09ddcb000bfb13ac76066b6ac21f5fb5fb79c750394a8c0034414203c03ac7406513e,
  0x1b59b6cb6db23246c1403c141a13b3b1c5bb5b8fbcc38958259132300048c3bd320e371a81a61a41a20a106d354a12e2e0394e7e2db6be2ca10c70c6dc6bba0ba1b9fc77c89b7abbae3ae39be0c8834c9ccbb8e38bb9c87c86c85c84bb0c7ce37,
  0x106da150071ab1ce1ad1d0b905c7c8f58bbc9323466dff41842703e414c8eb4376e10b78313aa0ec8d141a13f6cdccdcae3bb82b26bdbb3fb36b5fb71c8cb35c8803b4a2be0b5a0003b7355b5ddc7320310e371a81a61a41a2c8bc8a142a14009,
  0x1c862b3c79c98e434a3b244470602469b3142a14354a12defc97e423472e53110da30f0d13432d3ddbc4cc34583542c12e2457f530b8eb3ab92c33b95e41c49b7ef6ddd7c95b36c94c88c9348d12109fa11c863c3c92e3e3aebbec7ce37e3d0a2,
  0x1b66b79dcfdcec70e43b9cb9db9eb9bb9fc89bb5f6fb8ff6eb8bb87bccc9438957d09f9e3e46a15b7eb5fe4516f11d17970bc17debbe0c9348d121c9bc8cc9ab203c93c3c92e3e3aebbe344bd0baf0a40a2070e445b4c995d064859d3594cd207,
  0x152a46720d24952e479bdeb57ca2b1eb4071f6adba200032732331b10e10cca1102e0116e9e3e46a11c6cc6ac86c85c84bb0c7ce37baa07006e09fa1c006c36c131710dfbe4c35c1147f541c1200038637e37a378e48ca03d2c9fc9ec8dc9df6c,
  0x1bd5e4cca6319439be5f6ff6eb3fc94be1b83be0de1f70e4932145d10d037f5d42503a423035ca5b462b3dc11ace481721700a409e06b003109a20421416017108b4f039425460b3fbe1ca4be0ca300032031631210c005a1f443c5d210c61240,
  0x1df3f5dbe0b46bd0dc1e480a409e06be4fa1ee4ebf14c662db90bef5cb3e8bcbbed38f598bcabeb493138e4d487102000c853b72b31ab10e10cc9800316fa21a1ee4ebf14c662db90bef5cb3e8bcbbed38f598bcabeb493138e4d487102ca8bd8,
  0x157ebd4591323be83551c6bb12b3c79c98e5044241f02a106b43a20bf220e008bdc20da00dfebefbeebedbecbebbea487105dfdcaaa21dffa1fbdebdbdef313177bd917111ebd6bd4be8dfcbe74c11c3be5f6ff6eb8bb87c94b83df8bb7f72f71,
  0x1dd8b87de1e4be53b37b5fe45e57ba4b5a753cabbc7355c7c27cc3ac98142a253d2c9fc9ec8dc9df6cb66b79dcfdcec70b9fe43e50ddcb9cb9be4fe56e29e41b85e55b8bdd7de5df9a1ce44f74fadb5fe45e52debba8c67be017970bc88fabe51,
  0x1e51c67be0ba8e5adc116ebdf06ba2783b170cb183d16f83a17383c000bace48cb0bc1139175105492598e01cafc6c5ca62d5be5f74c71e64bb1a4e5934f4d2c26c2413aa0e141a13173128caecadcacc9ec9df6cdccdcae3be58b9bddcb9cb86,
  0x1b6be2ca1003bcb5cb4c3fc3ee5b34dc7c142352a29a19c33b3ae41b8db85dd7de43ae3ac2b3e4806dcb300ac37bc5174bc111e27b32127531e27731fbd9bd659057ebd4be8cb2355a25e4fdf99e3cb0e44b83c17b38de1fadba4be1b36e52de8,
  0x1cbacb94504ce555282cb8c16dccc81c15c7fc7ec7de36c7403da0bcb7c1348bc5bf68a29e5dba0c6dc89f5ce3abb934c9ccbb8e38cb6cb0cb3e44e32a27b59e2bb83c17e5cf72f75df3ba4b36e52debbe0ba8c67e51fab16ea2ae2e0394e7e2d,
  0x17e313f7ffb5fe35e08c67ba4e51175129e4d48c11d16ea2ab83dd4f70f76debf5dfaba2cb3b1d0e39357a0cbb9b7abb7c17b36be1c27bbae3ab35be034c9ccbb8e38000451449c92bb0c7cbaf14209fa2b553c334820f2c32c4ec31e5e34a99e,
  0x1070a2cdc6c0cc8ce60376dc1e3d320a3000f10c00410f01010b00e10900d10700c000cbd4c3b28cbab3113d06bb32b2f44b4b1b30000b5db2db2ccbc4a303ca0cb9cba0e4fb90bcbbcabcecbbb87df9a2bc23448063b5ac47cb0cb717712113d,
  0x1a3521c51d42b20cc3d23752745800031e314212b47cc4434c2fcc3cc251e222cc1316df0cc01c5c89b8fde6bcccbf389585cbe0004ae48d3bd3763542b3baf1a81a61a41a2c8b071a31b1f20d20f20e21120f516411df140cbdecbf009755cbe,
  0x1e69bdecc0ccce683170f53150ec30f0d132212ac11c3548154ae2448e58be32a23c8dc9b071a31ccbba8320a30cacb3ae47c33ddbc2e0a5990c49c9eb85e67e665b95dbf78f77ccacc9e64dd0e33e63e62f59cc6c8cc9dcb2c20e61354c8b1ad,
  0x1f7af79e6fe6eccfcd2e61354bc0e6de6c039106b436d410b73c42546510d6d90089e910fc406ae213215518211c5c51f220cc1cd1c3d228cce52043accdcc1319212b47cd00d417acb10cf1730ce1710cd16f0cc000bc0ccfc3d9a8e6bca2e6a,
  0x1ccfb28e75cd9000cd827ce78cd713f10ee77175a40ba3036109035b3f42245b71f6ca31f319c38e76c37de9e75174c66128277328cadcd6e5e16f7ffcac10d03cb4827da23c9e425465cd1cb2c9dbcecd5c89ba8e74b3afafde6faee71f78f7b,
  0x1cdd246b762825544ca5534c2c5fb9e1ac7382b13c55c43c838857f59032248c120bee31f319becc38e76beac37cd5bcee74b3ab96b94e7ee7de3fb8af80bb7e7cf73bdbbdeb36e6cbc5bc6bc4f79e7b2416e6c18e7ac76dc6c75e7971f6adcd3,
  0x1a40b1e213ce0cdf6ade82bceba8e74faffaee71f78f7bf7ae6cbcfe07e7b16f7ffe5efb0ccfb28ba2000cd827ce78cd713fe7710ea41599caf5ca62d4c71e635b50959733c5632b432747d42b048c43c2fc42c4152f249cd0cdecc0bdc31727d,
  0x1c66128277328cadcd6e5e16f7ffcac27da23c9ecb2c9dbcec89e85f6fe73f6ecbbf78f7bf7af79e7bfb0b28ccf1abb51cd8e78cd713fe7771fa42c3d9a8e6be6aca2b73e84b53dfcce1e831c5b90b8fbcbbccbca38957d48f12848d11f172cb1,
  0x1cd81781420a103c03713fa44c3d9a8e6be6aca2b73e84b53dfcce1e831d0b90bcbc9fc8d27ca41e6ce33213ce3ce2cdfa42e82bceba8e74faffaef80e86df5df4dc2e52e07e7bfb0b28ccf000cd8e7814213fe77176a436cac38bc4bc5c37174,
  0x1cdfb51ceab47c8b0081aba45c8f58bc9ece94c31cebc9ce8ce7bd3b55ca7e6bca6ce6e6ace5ca2b73e84cccdfcce1be7e83a35c8dc9b071a31e33ccbcd1f59320a30c8cc9a176a43ba8b91faffaee89e88df7e4af5af82e7b2436e7fb0b28e87,
  0x1cc6df8c75c8ccd3000592356cedcecc8b005a48241e2623f000212b4752aa47c8f58bc9ece94c31cebc9ce8ce7bd3b55ca7e6bca6ce6c8de6ace5ca2c9bb73c53cc447b0d0b52ce1be7c49b86e8ae88e7cb7edc2c9ae70e6fe33753cebce3ce2,
  0x1dd0e6aca2e63e62e33b73cc6f59c75c8ccd3000ceab47c8b004008a49a34e683150ecc1148154a06ccee58e48e12b32246a52aa4706b587cacc9ec9dc89ba8b92b3ab95ddbc2ecd4dd6dfb5b95dbb871aba45b82f77b57dd032c496bcfe62ba2,
  0x13d2c9ec9fc9dbcec8906d52fde647a0d1071755cd2008a49005a48ba8f6fe73e67e8ae88f77f82e6fe6ee61cedcecc8b592a4ac9c58b06b587cacc9ec9dc891aba45c8dc9b071cef0d0ba830f40dbc9f6fe7351720fce7f6ee65b55b82f77e6b,
  0x113f8004931394850fae8fcb7170006bcfe07e8eb23cf1bc017216ec98037174a4d20d20cc6120e21120f21321020b20c000cf0b1f20d21120f516411004a49cbf009755cbe0709c427d32c592a4ae8ddc2e63e8ce8bc8ce61cedcec0a1177a4b,
  0x1bedbecbebbea487105dfda4d13fa44e91cbce90173128cae27d32ccadcd6cacb9bddcb9abceb9cc9ee67dfacbbb87b82e4bf75dc2f83e8ecd3c20c9dcc5c3a0a1070178a4e62d4c71e6e59c26c47cb9cf2c5fbee5cb3e8bec38f598beabb7be2,
  0x115517115448d5804995b6e3252c39520a3891c8e97b39e96cf6b21f84dc2ccfbc8b462b3baacf406ecf5007ba8b92e95e94e67e8af771ada4eb36e93e8ce6ecc51aacf40a1a5070b27c9c0b20070cf3c04086141082cb94524d2cf2e92befbee,
  0x10a4b84616c9dcf8b83e9af86ccfe98e93bcff85e6e0a1a500001aacf4cfc007f5cbb6de2bb409ecfbcfaa52de1b36b35bb1bb03aabaf1aacf9cf815e1a60071a915f1b11661a515d1a315c000cf71aa4afa521d338a58948e129174caa11d173,
  0x1e30e8ce2bc20cfec07bfbc78036cfd4da03cb2a4b145208744a06b00034f34603a03613da553c838858048c11d16ec661551711544995b639540a17512948f589e3252c3763645c53c53551c638b3d35c73d05d14072b07515b2990e9bcf6b39,
  0x1039d064a3d05d0403d039446a59f89b3e30e260c4fb6e249262fb1f87008d00a0b3459f4cffe03e0203a036038a574ba349184c224b55d9c7ec27c2313abfea55b9d4b35d05b637b37a54113f8005b838637c54a4800e847e0dfe92e9cdf6dd2,
  0x1ca4d12ca3d11ea2cddd1032029fea1dc3d0fc15c4fd0ec76000d0d316310ea0b2c13e13ac1b140a68a2eb9bddcb86dd8b80e53628d0cd0bd0ad09cab3441add080a1a659c4c9a000ba5070177a5e9b32476f0b2303cd0749f3434a4446a59d04,
  0x114213a039b1fa6ba0020cc3d22852043a321a3bdffa69cddd10e2ca68b26dc6d0631727dc4fd005534c4000d0d310ea0b2c13a03ac1b34aa6a228b55ea320d6d5ca5d13ca4d12f69ca3d11b4b319316310b47d14a69228b55ea320d6d5ca5d13,
  0x129fb6fc29c1545b0a4c7613eb5b082cb94504ce55528331943aca2e33b73f59c4fbddc00d0d247211b47b2c13ac1b004a6c4c555327c44f07b140a0e4584f255d29f31743132145edff418ea4c41c42bdbdc3c4f52923a51f221b2734b310247,
  0x1d1627da72bab0f5c36483552deebd500058738b38137e317baa16e06ba71745070c6f562487102000383272d1616fa70128c4ebd8cadbd506aceea6eea5381278276baac46d1616ea6f748174c66747000278276e48ba9071a6e03ab4db4a320,
  0x1389baad1aa74d191c41ad1d11af759cf6e960a4b846445d14090a15c03955bbd18498154ea7170a6fccf177122d17070c6fa7116fa702773282732f02792fc58830059232db83e9af86f825862f77876b8ea538938338137e35734d34bea6baa,
  0x1c34c5ec33004a6cb56c32b55c3120da6b34aa6aba0eaebb8eadeacb83d1bdd4e7ceabd05b360a1a65eaae07d07f8ab40d06b32c20ea9c4fd00c7fb30000344ea0c0703903600806da76155172bc115416f11d17512948f58eea8d1700039538b,
  0x1eb5eb4f8be4aeb3eb2cc7cc8b36d07f83ba2d06f8adf8d00c20ea9c4fc7f000ea0c07039036008eb1006caebd9deecadbd6bd506aceea7400039538b389381baad16176a77bfe7e313f7ffca8cfdcb7177119c13c11eb0eafc3627d2f7c4ac35,
  0x13ac2b3cf117ade7172bfbc78345a7d223e2622120b220213224d21eb80fd319a69bd5317a72bcecd5d200715bb49815832c496004a6ce26a6be18c3134aa6a176a77eb7dddbd4c6cbd3c5fd1fd1eeb6bd2c6a5bcd1dd1cbf6a6506da76b32b30,
  0x1345a7dcb7c13c36c11c35e29ba0c0ec32bb8cb6eb5d05b82eb3b36d06cb0b7ac93d00c31c0d753cab54c3bdbbf3ac35535334bc08ea017aeb906dc1b1ada7ea0eb67b65b64036a56ddd170006eb6be4dd4c12b36c10c0cc0f7876d2c0b00054c,
  0x1b846060a5615d254be1b9d24ebad231ada7e54d26731141a519214e27c5eb56e266d741501310ab4302110702041a435df1431e173544f1bdbe8bdc3eb8c3055c2a0c4fbb1e3ebbeea6c08b471b0d22eb906dc1b247a7fa0eb65b32036a78c74,
  0x1d296e72416e6c18cbaebdebc3533bbc0ed2813b78313d78420d6d710ab4302110702041a435ea2bf0c87bb8ebbebad07dc8b38e860a5615bdbe8bdc3b36d24d27b35d06d00c5ccd1d230005c551ed26c903aaea627c2461b0d22eb9c1b1aca80,
  0x1c36c35e18dcccfdc31c15c7d34a99ec76ebfe79cb0c20b28de4355c082461ade48c78d2c13fa836e72420092416e6245791c1813ec0478313d784e266d710ab4302110702041a435df8be1d2bdc8d2aeb8ebeb23317246b47bfb10c03c005a82,
  0x1d06247a7fd000005c53c3c92e3ebbeea6c08b471b0d22eb9c8a039a872b1240009c2dc2cc2be10c28b59e0ec24b23c1e34f246d2c13ba86282cb823f6e3d10d0fdccd0ec15dc8c76b23d0d246bfb13ed2c13aa857ffca8c13c11eb0eafec0c18,
  0x1dd55c53c5cdcc76b83b67b82f86b64dd0b79c0cb7ad07f87bc33572b1dc4d30ec20a0d2fa8b6cdd23d2eec1bb1bb03aabafcf9753a8a009b6cb6dc09c0a140a8513fa8313ba86c6db9fe92ba0bb9bb2e9cbb8cb6eb5d05e90b59c201aca80eb8,
  0x13543c5bf0c87bb9ec7bb3cb3f74fadcb0ebfd33d32dd0bdbe8bdc3e072b2739d27d24b203573212b12aad30b471ae1abbc0c7803c008140a8dec6ec5b21dc2e8cc17ec4b3df875c73bf1ab0a5a8cf89b3eec3d27d231af72d1ad1d1b21e960a4,
  0x1b6dc09c0ae2ca8d34c399bd1be2b59e45cf5c17fb2d27b203573212b12aad30b471abbc0c06c8a03ca8e048c4342a47dc4252f24920c9a94bf606d25c4bec0f8cc76247268c81b32c7fc7434536e5b5d3416c310a69ca4ca3ec8038a8bea2ca9,
  0x1cf0e605c7b47d3cd3bbfa0081aba90f90d381410a5c39b2545b4fe03ca8e36040734c3993563d0d1fbd1ecdd33d320a5a8ccb0ebab5fd23753a8aeccf8ff8ef7acf5f83ecbd37b205c7d36ceccf4c8a1aca8fdea831c7ede9ecab6ec65d35b6c,
  0x1b64b65036a57d3fc6deaebb9eaded3d42ed2a90ed1f91ed0b205c7b47c3ab2cd3b03a008038a92e2ee2dd40000d0dbfad3fa0e141082b67cf2b64b65e91b9cd3ed2aea2dddbf0c5fbb8ead320d3dcfba8cb83f91ecfb36dc6c0cb5ad37ecbd27,
  0x1a9604842a47dc43c4252f249b3f10d6dab4b32710ad1420da95228b55ea320d6d5ca5d13d12f69d11be13182fd3112dad2bca4c38bf9ba6d2aca3bc5ecacd9cf0e6058038131627c274b47bf7d14175a944edc76e05000b5ebfbd440a213aa0e,
  0x1c11c4cb3ae1ee27c5eb56e26a95ca4ca3ed731a28ac28c24ed6ed5ed4ea1dc33262b4b6fc0bc4fe10344a0c246a86e31c6bde2bb4cb6ecc0a55f1bb7e86df6f73c274b819ae8fb7a34c4ccf79c20e0ec23448063b2031627cb47c07c46e0913b,
  0x10f2c4ec6eedbedaed9eb1cfdc4dd44c4cc6ddddec8c5fb3abb9eb6bd2bb3c0ef93ed8eb40a1607f92f70b7ceb3c0dcf5ecfccacc7dd0ea1dc3cb0e2bc4bfb2c4fc20d00c4ab2031fd36d47de714013ae09247a9731927aba76fbd46c4ec13c4d,
  0x1e2bf83c20d00b20321d36d47ec2e09174a99a8313ea85b75b23bbfd0d2b3cf117aec213ac78d2c246a98228ea3b55ca520da95d13ca4d12ca3d11ea23262b4cddc2ad1045f0b1d0fd0eb26b9e4b75e23112da5ba391c3837e5532756fbd46482,
  0x1b20321d36d47bc0e09140a9a2b4327a95c41cdec2fbdccd0cddc2ad1045f0b1d0fd0eb2631fa97b9e4b75e25ba39137e5534820f2c4ebe4edaed9dc6eb171fd48a9813ba96cfdd44e31ec8eaebb9ec7eadeaced8cb3eb4bb7f72f75eb3e98edc,
  0x1e90249b78b77cb5a8aeccfadd37ecbcf5dd05c63d3fb2d00ea5d36ceccf4c8a786a9b2fdce5dffa94d45c10ed9dc6eb171fd48a9813ba96ec8c38bf9de9ecadfda99cfdd44dddedebb8e23eddeaced8cb3eb4bb7f72f75eb3e98edcfb2c20d00,
  0x132ccf91aba9e01510eb4901410b013109012000106415a9d9cf0a0a8af96eeceebeeaee964cee8ee7d4cee6ee5376532ee406e6b87526c51af6d1fb600047a06d787a9c831c38b6ede9ecab6cd35f60140a9acd5cd4ed8d05038a92ecf1aca8f,
  0x1cd5ed3cc8cc9d42cf8ed2a9eecbecce9afaddcde98edcdded59fb2fb154c268e2bba2787a9ce1c31041cc17b3fccfd37cd2415a9dc4fe875c727cbc010a106bf7009247a9f000b3de34d58e3309f643213ce3ce24994cd20571fb515c73c93bf,
  0x11abaa2a9813ba86c7ed44c6dddde92bb9eb6e9cf92f70e30e07eefd07000bac2461adec206d03c09faa0ba76fbd46c4ec13c4dc1158fd5af68c57c5645b423035108b4903c42546527b2daed6ed5ed4cfdc0b1419d93444a9038bfd524ba1c87,
  0x1ef4ef3ef2d60d5fd5ed57d5def1a9cccfea527cb47176bf7178aa4f90d38c39b25c5fba103caa0bb3c87ed3b83cb3e9ae7cf73ef0e07e8eb75d42c20c0027c2461adbc0bf7009140aa3205d59c87ba2cb6b3f0a575771fb515c73c93bfcf9009,
  0x13574feebeb2345b45727ccf403daa7616cb6c9d0a57580a1a4e0003bf356178d6907003d1adaa69c0787d686cbcfed676ebcb8c48f60c64140aa3b9fbb2ed3d42cf8ed2aa2247a9f10b73c249d66a8a5c63d3b48008a9b0a1d65d64d63d62ef5,
  0x1eb3c37e75ef0edcd35f8dd67cc6ebff60b6bd40b23d36cf4141aa8f89ec3ef6dd55c53c50a16085c23bd386577e32d6bd6a39aeba34c4d03554f5c641adaa6e75cd9d35e2cbfe095b83dd4e1bb3ebcfe8fd27c0cdeb1aaa54e8eb67d6713f096,
  0x1d6feb7dedd1fefcefbb83cd1b38f91cd5bcfed0debcf3b20dc4d30efa0a4aa9a531ad1621ab7574aeef99cc0089e9321a3e20aaa438a5890a16085c23bd386577e32832d6d34349cdc9831c38bc5ef848e129c4fb6eb6c03daa745a0a5ef7f5e,
  0x1bb03212b320ee480a1d1606b1abaacf89ec3ef6aa9b3eeffefed27d231adaaaef7b81df6f98f97cf0e60d36cf40a0aab4a1d00c7eb3dd701aaa54b223571d103d758b21e960a4aa9b82eb3eb2cc7cc8e8fb7ae07d67753cabba5efa1adaaaaa4,
  0x1e55e72dfae89cf5facdf5df4f980a0aabc0cdebcf3f8a000d36cf4752aada6f2792fcd46c4ecaecadcacdeec9ebd5d734c31cebd3ce7ca7b55ca6e6bca2ce5e6ac53b73e3337752ccc4cccf59ccf7876b8cd1ce1b52be7d27e874be4b44aec85,
  0x1aaf9cfb80e53f7acf57bbd5def16d2000bbdbc00a10702b3aae006deebd5e4cbd9d74bd6d6dbd416f7e3d0fbe8d0ecb2c01b32355a93b64c74e91cbce90141aa8b9ab9df00b9cc89ed2aace56cd5b92b91b3ab95b96c33ddbc96dd9c10cd4dd6,
  0x164cee637653206e6b81af6d1786aab0a1ab0ee8ee7d4cee51ab6cdee4ec1752aadd67fb6d21cf4d77d76d0b6d11aeaaf2b3aae000bbd178cf40a1ab06c2c931b09cf0a3f01eeaee964cee637653206e6b8786739ee7ee8fb6000bbd2b20a11ae,
  0x1c8857e2d3d7b1aa176d3bf046434cd205cb6d590a5757ba2d7ab3fec4c863bfcf90040021abab35bed18376530d6feb7dedd1fd1edeced3d42e1dcf8cfc00057f3c9c92bb03aa3432b3bafbaad69d3b06e1aaab26c2c931b0a530a3d55f03f02,
  0x1c87cb6eb5cf8f04ed2ab3b83f05facdd1ef0e93f85ebfc88e9febed7b176d3bd7da93d3fb79c00d0d14203c03ad7c524dcddc94a0e1c246737b71d59b5aba2c70d7ae9fdc3f8736134230f2ae27a1aa17603a71eab5ab2ef7e9af86ef0e93f85,
  0x15b4370b7cef0b35cc63785391b1171c20e1ac0b000c79c78345ab9370378539c0fe1ac0b3444a954c26323e009f8c459d7ea86ebdebcd7c03db61b606c72476c871eab527b2d1c6d57f2d22af726c77d6fc99f06e5dedeba1d1fbb9efce38edd,
  0x100055f55331f31730e27dbc0bfb0a006d0371abac013816ebc113949259d59733ee5945f0b1badd0ee8eb67c88b6400038f38927dde7172bfb13e06d037357abf009b6cf60140a82b59b23317b4714210c03c005d80a95c41b4b327d14d7f5c7,
  0x1cfccbdd21cd70a0bf71aaac133ee5959659dc26493139c47cb9cf2d81bf94850fa170006cae48e58bc8d357abf13f07a44f4c2c36e42c13c35c34c11c33b3abd3caff09c32c0ebd1f08f07eaced1dd4e7ceabef0e07e8ec88d3e4be1b94b618d,
  0x1d2ad77ebed21d83bf7005142ac4096cbacdb13d079cda145d09d824c64564eb44e4c7000b5d14203dac3009dcc247a78c15d44c76c81ebdc7febcb32d7cc74f0bcd1345ab9c77de0ecdeb5f99cf8ef7f5ef98f97b71ccccc6ebff04d7df0ab5a,
  0x1cc6be1c88f0cd77d2af87efa00506dac5ac055e2a7b314574e6dc94e8c30c4ad8003dac3e42c34e184b618df10c97d87c4cf0fb3af0ec0ed84f0dd28b55d7fdfee4ecd1e9cbb9c87eb6f93d3eefeeff1aaac1fb4eabef0f69efdbe1eeff0cc88,
  0x1f0ae87efa1aaac958bc8d3574fee4d45a0a7ca8c36c35e184b618dc62f13f0fdeef0e48455ef0df12b5534d9fad7fbf1bd3bf0ca9cacb53cd1bb4f11bb9d1ebb8f93d3eefeeff1aaab4342b6106003ca5b142ac4b83de1df6eabef0cf3e07f69,
  0x1efeeff1aaac9e54f91b40ef0be1f97f0ccc6d7df0acbdd21cf40a0aca009f8c247a78c76d44c81ebdc7febcb32d7cc74b71345ab9c77b5ad6fc70b9fbd3c5ff9bba1cd1bb2f11f9ac87ecdeb5f04cfcf99cf8ef7e9af5ef98f97f0ccc6ebfd7d,
  0x1c70007cdfd489b4e43b9fb9ab9ce50356a4eb9db9eb9bc891abaaccd5b91b96dd9e56b92b3ab95c33ddbe41cd4dd6e55e72dfae89cf5e5cdd4f70f5aef0e93f85e2bf0a0a0acad21cf4acbac5c2fd6fcd0cacdedbf0c99cd1efcf11d1ff93d3e,
  0x1b83d18f84b37ef0e07ea7cc6ccfb2355d321d1a178acdb5b0c8d38ece4655264514ccc7ed70b5af17758b2234d19ae9b1acd191c4b39cf6f16b21e54f86dd0e8ce2b1af759b2355d3210a00710a5acc39b38155aca7f12d7434dab6cbc03dac3,
  0x1d38465525dc94f15542845682ca35512436115abf0b54e83199ea8d1734d9d4c99f5cbd4bb6bd3c87d1fbb9ec7bb4bd1ebbba80a5accf74f86ef0f19d07f8ac8855c2a027caa5f18cc12471790710a0acea74f06c99efc5d0d89cfbacc0a15c0,
  0x1d70d00b5acccd07f1bf183420d2178a39cbeba8c49cd4c95b87f9cf98e8ce35c4fe87247d1a0a1ad04a1d00c7ecccd70f1b3420d2cbeba8c49cd4c95b870a0acef1af18178acd55c2a0f9cf98e8ce35c4fe87247d1a321acff904514cb1410c8,
  0x1f861afad4b36f19e8ee35c4f000d1a247ad5759bc8b460711afad4650b363aa5c3c0cd3ecc6d8ac17d00d27b3d0002470a51abad29d4c5f178a74c89c99f5cf06e3abd3d1fde2efce38f11e5cdd4df6bcfdd0e07000c681aed1a09fad1b2a4a1,
  0x1ef4ef3f9dd8d64cee6ee8ee7ea7ccfd6727d6cc070acbc5cd4c51f224ee52126ae1776c9ee47526c57866c67ba6abfb6000d8cb5b0c8d38ece4655264514ccc7ed70f1ae9b34d19a342d8b7581acd19ad2b39f164aeef9ad10a1ad0321acfe54,
  0x10d0d00cbecccc49f1bc9503bf20d93d92f1ef01eeaee9d91f1f0710a1adba530a19cf1afad4070acbc5cd4c51f224ee52126aed491ab6cd1776c9d2eec11b1f1ef1def4ef3f9dd8f9cfd4c0a0a53ee51ab6cdee4ec17526c51af6d11b1f1ef1d,
  0x1b3eb3dd31d27d23f261ad758b21f96d79f24f9e2ae1ae03d0a5aded191601ad7584aeef9adc179756f96d79f24f1c30e1ae0a007103d176adda74f9bf9a2b2d99d98f23f22d61d95f1c178d1a09fadc4a1b5ac7eb75f18247ad5f21178a39177,
  0x1f2af1fd9cad5177755b6e008a58fb1b59d8f00007154bae14a1b5ac7ef17adff21d00cccf29413f1f07130eae0f6b32d158ea8c995d0d89cfbade2af360d18e33ea7f5947b0d0c8c176add0a1adbcccbcff9fb37f27d9b30e1ae07103dadff89,
  0x1d3fecec39e04ba1f0bde0c87cb6cd50a5758f26e1dcfff99fa0f9fb81e99f2b0700380361adae3f90d38d3fc39b25f0bba1de04ccd9ecfb75803cb2a4a1b5ab751acd19ab3247261005d9db74ae00a1adbf2154bae1fa01b1f1ef22d61f03f02,
  0x1be5bb6e822ad3a1bbad37e392a73e02a93e1f59bdbbd3c71b72bb3f30c6abb2f2fbb9f08c87753d94f2ed92d57f2dda3da2d61eecf24f1ccf7143bdf03d09fae546b42703e52b240f2cda1b3fbf2da0cc2b4b323321d14d9f0a0142005d38b25,
  0x1143ae739bbeaca7bcece6ca606d530ce557e2d3b73d20cc4da5cc0e82be6b52ce1fa1d33be5c49f6fc95f6edf9ae5dc6c71b72d9cbcff35f34f33e4ae49f2bcf714303d0a4ae69fad81d73e46577b3af32c0ed20d84d28da5b55f31ed7e4edfe,
  0x1d20b73da5e84b40ec4cccbe6c49b52ce1da6d9ccd1f1bb8cc95b86b8ebcff35f34f33e4af5af27d9b321cf70a1ae9007b95b92ddbb8cb86b8e0a0a53f96eeceebda8da7f1ccf7da6d19160f26ef6ae6d8a246743d00b72b7bf37f86f2bcf703d,
  0x1b3af32f0ec0ed84f0dd20d28b55da5f31004ab3ca1bdbb57bf0bd3bf1c6cbd4b53cacca9b54bb3f30c6abd2f2f4c6da9d9ebf6ae9ba20a5615f59d24d27cf3da6d9ccd1bcffa2fb4eabf2bcf703d038321aea53057e2d3ce9ce8e4cce6ca6ce5,
  0x1c711429af4464a1038aebf21d8ff38f1f54aaecab3d03ec5f26ef6a2c321aeafa1d33da61adae3d9ccfff29787f23f22daad4df2af1f036038aeb18d4b75e25ba39137ea7234aac3143ae7c97d8135632cc62e76d73cd6d88bced8706d577f0f,
  0x1f37f8fe4afa3ebedad343aef1574985b3d59bceba2c99d7a06dab9dc3d1fe9fd20c8c2b2da4f39f2ddacf9e345bbd1adc06177aee0c8b6ad38ece4655264514cce9b34d19ab39f16b5fd8fb38be2d8cdabd080a5aedf89b72b3e30e06003ca5b,
  0x145b423036cfd1419d910aa9f27b2daed6ed527dab7d6f177aeec10ed93444a954c26831041c415a9db48bd3f9bbd1f9acd1cb6cd50a5aedc7ed70f991acae81abab30a19cff1addee9fcd2008a58b6efb154aaeccf3d9cb59e2bf3bde8f35b7b,
  0x1f3bfa2fb43add4ef1c345d3cf3c06caf4f6b32d158ea8e33f59c8c009755000395177071af35e3c3134aa2eb9db8bb9ab9bb88b86b5fd8ff9cd8cdabd08dae6ebcb8f60b59d8f00024603c141af06fb27400ad46c4dc4ee2048bc5bf68c57c56,
  0x1d80c62f13bf4f32d85d84bddb55d12f31d11ed731a106e013110dac6c47d537c6abdbb5732613c32212a3180fd32c157492598cadbd54985b3e1acd1ba2bced20cd5f59071af3c8c176a77bc2c10edef09cafc99c0feddf07f08d1ff3dc0bf99,
  0x12a6bda323ae4da1bf2c2f316a33cc3cccfa5cc2d8ac4f20eacb246aa0177a5ecd507153cbe4c6ec12cfdd45ed4c6b27dab9c0bbc2d44edeb9fba0bb3f30f42f3d06caf4f99e2bf3bde8f28f41e00f75fa41adbfbf3cf3f3bd386576c0ef3ee27,
  0x171fd48aa0cc3cc220eacbcd5d6f071a74bd3f9bbd1f9ac7fcb6f3fdaef99d67d8ffb5e9ae22fa4c3abfbf3c27caf600ac372752df2772f2baec36583542c965b75d0c34c35e184b2179c31346a55e1727b2da13cc1adb0daf4fbc30f43ea455f,
  0x1da1c2fbf2fa5ea9c4fb6ec82c80c77cccd7dd6f27caf6cc3cc220eacbcd5071a74f8ce36bc2c74edeb9fbd4ba0f15eddbb2f44f14c7fcb6f3fdaef99ebff3bdebf9fdd4e7cfa423e1adbfbf3c176af7004d12bdad11da1bf2c2fcccfa5ea9d8a,
  0x1cd2b59d8ff47f9fb80fa4ddf1ad17709f039009af9586bc9e46578b3af46eafec0247268310f45f2c323ae4da1c2fd20bf2fa5071585f09cc3c8cccbf07cc2249d66d94f2ef23db2ef5db1f1c54c321ddf20f1ad17709fc1baf8004d12bdad11,
  0x1af7cafc15c81f08e36c74c7ff3fbc2d44edeb9fba0c99eddf42d1fcb6b71cd4daeb5af9954b4a0d1b249db5cb5f48f39f2dda3da2ef5db4d78f1cdb3d08140afa5b3499157e46578b3af46eafd59d2dba2cb8b3fc99d20247261c8cd1f071755,
  0x1cc3bf2cc220ea78c7fbc2bdbdc3c4f345af4edeeddf3dcd1fa7be2f3acc1247ddfd3cf3c03600806cafb13c492598327abbc2fcdecd0bdc3180fde68bd548b576e46578b3af46eafec0247a7820faf8009af9dcccd1d20cd5dc6071af3c8c176,
  0x1d8ac99d1ff3df4c140afa54b4a0cd4b71d1bf99eaaf9fb37f27db8d3cdb7117d35177a5ed6707157b27d31bc11c4c06cafb387f684e7f60c65c5fbb3f3df4cb6bd40753d94d99d98d97f4bdb4f02f4a141db6c1b321afc268310f45f2cda1c2f,
  0x1c98356b02499006f6b00053543100832cb00755d7ae9fcbfcbee8d0a0dd5b3ebccc8c3895852b2d93d97eedd95f9e48de3d071aff409d1f395af309ebf65c0d18376a30070a2c2b2d93d97f2ddacf1cdc1e3ddb9ad5177af3070a2c321afcccc,
  0x1ce9e33c49e2906bb03f59c95b85b8dcf3b79cd1d20c8cfa0f47f28f33e4ae49f27cc11ad177142070d2f0a1b0439b38155aca7f12d7434dab6356b02b9fe50f29fa7e22f3ad7bd3c0a1d2f06bb0361bbcbc9fc8dc9d2b2d93f23db2daaf1cc79,
  0x1d8f00014213e13af4d1d0357ab6f0bbb3f42f29b82e22628f4ad2fdba39b38155eca7f12d74d6dd0f13cb5baf02472a6ce7b55e6bb4d55e4f7ce6ce5ccde693150ecf5f356a4bcc048154a3170f532cb00ccc30f0d1c2ec35e245b95dbe68c11,
  0x1d300a4177b09122db9176a391790d2cbed17070b0706bb03e8dc94dbacd4b71f99db7d1bb5afa73abf1c389342d3c27db08a19c10f51c33177b04b89f50b8dcd5c94f99dbace9cf32b2d99d5cf39f4bf4ff9df4e06ad2f070b07082b6acb9b5f,
  0x111fc4ebd7bd616f7e3bd8bd5bcec53ccfca0177b09d6727db08bd4be8cb2355a93d0ee4cd74d6df4dc10c49f51c33f52b89c95f50b8db64c94b79dbacd4b71d1bb5af99db7fa0fb5df7e4afa3c00db3bfbb0a585ccb070a5edb9d8d000389dc4,
  0x1b67140b0ab3add6c01c94b64dbae91cd4f99db7b5ad1bb7af3bf28f33e99f53d3c357b0c9d0bd827d2ffbd5d73e56d6df4df5f356a4ec10f51c33cf3b89f50b8d071ad5c94f4cdbab7903bf20d99d5cf39f4bf4ff9d381d3c1410a4d2f176b0b,
  0x1ebedb8f54a4ecf3071cefb0e177b0de8dc94eb5357b0cdbadb7dcefa7b37f53d3cb0fa391790d2db817647bb0eaff070b04ccbdb9c94f99dbaf373abf1cf4ed2f177b0d57b070b0448b118db9176b0b31f29955b4e6e4cd74f4cb6bb9bd6df4d,
  0x11abdbbb41ae4b57b53b54bb84ccd9ebf6b11cc3cd5cc2ba2dc3fa1d27d33787f23f22daaf1c20f1ab0700a4b1216c310f45f2cda1bf2b88c2fcccfa5cc3be7d27cc2b87dd1f27cc120f1ab0a1b11b41d9db74060b724464a303ca5bb3ec71d8f,
  0x1cd1d27dbbf3bf28f74f86f533211ab071b16cefb0ec4917711848a57bc95b52b3add6fa7e1bf531ab0710a1b15dbcb12071cefb0e177afee8ddf960dfa1d334c11c3dbbda61adb0ff54343aefbcff28f55f3adad320b14f89ec3ec4b213abf9e,
  0x1bb3bd3f30bd2f2fbb9c87d24cb6d20ba2da5f5920fb12d27dbbcd1f29f47f28fb4f3acc11ab14207003c0a0b17ad5d80c62f13f0ff0ef0db55f31ed7177122d17b53bdbb57bf0bf1bd4ca9b54bb3bb4f444c6da9d9ebf6b15b71ba2b5af59f54,
  0x1dbbb71da6b5a1adb0fcd1f54320b14343aef145b77cb5f48f39f4bdb4d51da8dbed4fee9d91ce4dbd4e8d7cc4a35432335632cd80d81d7359057ecd6c62c97e76e46577f13f0ff32f0eeb0d84f0dd28b55d7fbdbbf1f09ca9c2fb57b54cd0bf0,
  0x1cf3fa8bcffa2f55dd3fa3ebecc1b190a413eb06b64cf2b79b32cbcc74e42d813472e5c973452dcc34bf9583542c4cd45ce9ce8e4cca6ce6ce5e69ccc356a4bd20c33ce1c96b52b3ac10be7da5b8de72dd6e8920fb120a0b17b40ec4cf3071b16,
  0x1107b1ac60b4301741b43841742610d03742345c31e1183160f43120e248a57448255047e53ed1241541dd7ae9f3100d9cbf47c53547a52ce46580ccbdc3c8c3891c83861bc37e19037a17a37816fe97f58cf64be60b4b65e74b25d54b05ccb21,
  0x1109dc0464d59107b1a321b19ba2b3fc8c38119ce97f58f16b21cf32a77282a97292ab72a2ad72bfa8d8ffb5be2f3ab4cb1b535e465ad47d0d949614f31141d32a491d1542f0523931ff37816ff584cb6424b05cccf3fa8fb53c66a4b7cf3ab4c,
  0x1f89cbf47a52ce465b649815832cb00009b1be33f59c8c39520ae97f58b39b21cf3fa82b2d99d5cf39f2ddacf9eb1d55c4840fe06c9dc32346e31f45c31844020f6db20d6da20b6d942604142203741d02810c004b4e
]

def certLeftp11 : ℕ := 0xfb3fa6f5ef94f8df88f81f7ef7cf73f5ef6af65f61f56f37f37dc3f40f3af28f36f29e54e9df1cdf4f15f14eb2dd0debeedee1edfeacdd4e99ecedf7e53debec9e00e2be9fe21e9de99e6fdd4debe70e7fe65ddadd9e40e72dd2dd0de8dd4e49e5fdf4de1dd1e4bdd2e4addbdfbe3fe3ce34e19df8e25e0be14e12e10e0ee0ce0ae06e05df6df2de3dd3dd1dc3a51dbfdbdb81b10db8b67c96b8ad500a4b06af0d25d3cd8dda4bcdc7bd15bb8418bb8b82d04af5c0ddaed2cbcfd8cd97d01b83d71d8dc93b80119d7fbb4d1ed5bd96bdad9bd01d8fc93cbd5bfd9ad78d56d6249dd94d90d56d54d8e9cfd07c0c75603d5f1c99d1fd872ffbb3d88bf4d85bddcccb9fd77cac629d1ebd4b38ab4d52d4dd75b9ed72d71c0cbd2cb6d3bb84bc6cf5d6cd54d52d50d4ed5bb36b7ad57d55d53d51d4fd4d64d64e64fd4ad2e66c667661656651bd3bd1cb0d45c10c0bb71ca1be4c12c0fd43d41bb7c0ccc8d39cb6b833cac37c15a87bd2d03d31d27b3d1406cfcb8b7acbdb31b2fcb6738cf9a7ccacbb2d1bd05b5accaa78c0ec4bc5fbb3cd4b37bcf2685bb53331738bc4343ecd0b40b47d0225ece4bb3208b82b37b3616461eb98cd4cf3c5fb71cb0cb0b5fc95cc6b40b87b87b82ce4b80c53cc0b3bcd5c76cdbcd3cd4b85be2cdcb59cda178037576117b91c49b8ab89c0ccc6cd30a1a3fbdab4dcc4119b8cb8ec95cc7bcfbcdcc5b20bcf800c6bbb7c1dc68508b71badca0b8db38b7dbcfa24a23a22b53126ca7be3b7fb37bc0b95c9cb36a17a162f7c10b86b8cc900a4c16b2bbb6bbbbb4bafb32c17c72ba2c6fba0bcfb34c48c64c63b7abf7c33ba6c4ab1fc5852fbb2be2c50c4cb3ac0d163261b372dcbdfc324c42e854b5b9241c2d184c294bac25c21b20bf5c1cc1bbe0badb6db644f5b5ebfb562be3b41bf0be9be6b8eb88b84b3fb80be2b7eb7cbe1ba8b580069e4bd7bd3bd1bcd27bbc4bad174161b86bbfbbabb8b82bb2b709bdb9fb9db97b95b93b8bb89b8560eb81b7fb7db37b7bb26b5a2c9b6809cb65b2ab5fb5cb3eb50b45b3eb36b334240713afb1820fb13b05afe342afd03c03b3b41ad3be3ab13b45aaf21ae3ab1ad3ab4cc3b13abae8acb06f3c23be4626dbae409e003ae234351717b7877bb3c83ab2b27871b14131aeada000ad9ad803d26109e02200444743e9e60a003b2ffabdabb13bab7ab627d0003b63abab17bb3b319955a71f71d49ca771764c90a43805bc0a2753aa57530a31af3c83be3bc2b26281b117b06f78738749b0037bb0a33bc3bb3b63b43b33af3ad3ab6284124a26ac6b22461ad6fc539a9361e1d11ab082a9116009e14207008107f0c63cc20e9d04b072071e16027c0386c42970394124112439a96cd3b73bb1c4a5317a20ea5e6446174b809e1620711ab36558506c0110050040114184ce08000534d7bb787145753039a5ba5a4a154a41140d413a5800127ca56a540a54af0a0a531ac615a51070a4f4c91ada4c47b07120e1782133210025599a80fda3b00010f00718200771f0082834ed07b0780fc344142587a2c5c34fc413a3ea3ba3923a45e4131227227237257246c5356a3445e23b321a330d0533a2fa2ea280050800099d000375371fa281c5175a263e81265863d200016f1e40065ee197026022433495a1ea1958761b1d006d9c470440906b31b37b5c00036be3bd3b73b238b10632c6c90a10080076cc6433c93bf3ba27d2972634e84a90014ed32031b3ba1ad06da0fa0e6b2a0c4964956c7a0a06b2d51e63a61a45f309e320a091734c909e14043320f10a19945822d2223875c34be35255a31e3795b553325f25d25c6c80063175784e82993654f500517014209f0046d56d771f00700021135b3451764d100a7000f25535543915e218f27d0003862a42896e250d4fb4d74d10b00a208607f0710646cf3b035734f1ad00813f9f86e56c429f4f22401175385773705c76061bb6c616e6ea6e927c17807003913b24155c0a435703d13d03735b14003855e27206d0a132002602a6d81a21975f75ee3a639b56255917461216118d0070d567266b6ac4630709e92289e69e503a11f0fc0fa57d5593c739b60e5ea2b39e10026bb3c73d258612a9c17866ff6fd6fe7529d41711763b23aa30f1e11e01cc6286166981a11c35f25e960d3bd3b51ae0066bc27c17717816e9c12756bd27c9c010b9bc2071d01c518f1791631bb16e1af17e17d38a18a3733671b73b761b6125da5e45e35d15d25c95c85bf60760809f5c268b68467e66566065a6556c26b500114503b2459b330e0007544a323e2a60096e86eb09700529d29c0a24ee4ed4f613f03d4471436b635534a3421419af6b700349b2370082051ce1b900020a10703b45d00971e9a810d73a20a7ba2a80a41090020056b16b06af7571aa1ad3bd64b6a96506ab6bf2aa2a60630974a84e735234414299f03945907a35599e52b6f07521625c378620d983
def certRightp11 : ℕ := 0xee3e57f74f95bcfc52e81f7ff7df5ede1b46f66c1ef57f49f35da0f3adf4debd72b5ff28f25ef2dd3bd4bd2e64e5fefdeeeee2ee0cd5bb7dd4005e9adf6e28b69e9acc6000e9e517e00e07b38e70dd0e80e71b92ddbe73e3fdd3dd1e70e65dd3df4e4ae54e53dd4e4ae4be47b86e40357000e2fbdbc5ac1ec2ee13e11e0fc20e0bc0ac01df7b36bbcdd4dd2b401760a4ad4b83143d8cc01b3ab85d75d3c451246d56d8ebcfd94bcfc0e418bd2310bb2b83cbd345c7bcb60a4d8fb37d5b517c93d32bcdb7bb8348ad9fbd1bb8da4d56c43d8cd9ab7ad8dd8c0a1d4dd52d97d96037cb5ce4d57d55d4d30fb5ab7b03dd074b9cacd1ed88589bd1c62bf3d86c5dd2bc5fc88bd45cabd2caccf5343d79d78d25b9bd32d33cf3d1ebd1d6ed6cbc4b834aed61d53d51d4fd5cbcfcc61b1d56d54d52d50d4e623625627d4bd4962b62161f61d61bc5fbb3b7bbe4c12c0fd1bc2fc6ed45c10cb6356b83b36cc9d3acd5cb32a7bc6b68317bb8000d02b3ed31bc01add2db59cf0c82c80bb32b0bc051fc99bb8cd4b83b37cc9344b3ac0db9fbb2cb6b7fb5a311499376321000d15520c2fbdb247d03243d01bb4361b38be2cf53764c3b95b97b7bc6bb79b5ab36cc6c49c0cc17b8eb89c95413b82ba8cc41aacd1cc6c75cdab93c49b80bcdcc6cdb2420a158f48ac53cd4b8ecbbbcfbcdc7513f009cceccdb7331fb86b8db87cc8c9ac0ccbdcbdb37171b9fb38c1eb4635bb26bcfbceb8cb83b7fb7b27d4c01acca948fbd3b80be2b7e17ab9206ab7a17736034bc96b85b8dc911779b4b79bb5bbcbb2c83c76b7ac73b1e06cc6db36c68001c65451b5f09fb3ac0cc4b210c5947bbd2b81c51c13c11c0e4ae54ab80580b33c3334a275585b6e5d92b14b4c2a348c26065be0c1dc08bf7be1c0cc09b67459bfc144486b81002bf1485b52b8cb8b0a0b40b81be3b7fb7db37b7b004008009bd8bd4bd2bad00abc5ba6bc01abb87000bbbbb9bb7bb324203dba0b9eb98b96b94b8cb8ab86b84b82b80b7eb7cb36b2bb71569b6913db66036b59346b4020e2acb3fb37b3403a9c16601aeacb0a509f3200000390a46b767e3425c267e0a40a20a10006a900068b6286656601aa1769e16a969842410d20f643411071000ad89e16bcad95c2684ada9e1ad9ad8343753ad878762816230f64441a10a41e41c31e1766b234c24620da0e30f03800000868466b27c9e167e4b95882ab2a703706c20e34d5c355939b1766c51796b7a285c2a516a968b6509e16ab6c66bc6bb57832d0a46c26be5c268467e67266b66565a65565030e34200603a6c820a2775810370a54c2a544511414afa2c1ad0a013f13b13d2ab27c1745c72ad2a930e2a603c71e55a03c00730f0094be71f3bd5c24c01aa1ae00027c5d05c65ea5e94af176a535b248d06e41400810810741555445113c3556ab6c66c56b614214303d343000005003a4c54b03c0001713560035c30a21ac1ae4c11af17617945027c51753300232120a6c435606c06b323485319a2f6b16b03156b16af20c31835514113b4853561765923200a503b30e20b00347b20d52800948c2a72a92ad2ab78700000500352900020f30e47a41303906d13e13d24414109e6b56c40a14c100614338e16f48e38a6cf00632616e5bc4b941d10b41b32c00306d38b5c64c300227c2793940a135337b5b30a07bb3bf3ba3b53d201159371f17706d1ac7534cc0003c33bd2b324523f55b54d03803734458e00027d09f35345975344900500371f14300227335a38234e5be5ea78634500603745808231600802234c31e52320f5773bd6061bb4e829953837007124524123f71f17227958f35255a37703d13a17616e14010610910b6b06ac4630083b034f1ad45127a27917348358737f5bb4b655200437d24324523f56255e55603d45f45b45345044c13d7533b235b35527203900544823f75324755c24217547d48b3795b55c34be7bb4b02432412b31ad09f06d00529d29c13f00000100500100014203a58827c07000334510910710b31a3184ba4b85bf5bd3833810fc5c430f3171aa16f3b63b471f0070a420b52121110d10917317517148c4843883805c45bc3202b206a06f5c55c738b48f0a47ba2772732757861790061783ba3ac3431a51a31a74c64c23c21a91ab4ba4b84c00003b71b017417b75200617a1701af00a27f78617900443036035635434b3473433533450071a51a32ab1a72a92a71a92ad4c24c04b55bb4b74b35b75b54b14af4bf5c30030a33be3bc3bb3b33b13af3ad1b103b0366b76b600914340d00200903d24032224623f24545614024324113b55c45845a99f99e4a39af14535735234400544724900000952621032c32231f6cd20c00410b42400000010800410720e0002aa2a600449500021310f0070096cd0073874cd3c83ab6287bb2ac2a813b1414494570003461440390014ed44e00013f46503c0003424ae000008534

def expandp11 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 2846 then sym :: acc else
      let shift := 12 * (sym - 2846)
      let a := (certLeftp11 >>> shift) &&& 4095
      let b := (certRightp11 >>> shift) &&& 4095
      expandp11 steps a (expandp11 steps b acc)

def unpackp11 : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | steps + 1, w, acc =>
    if w = 1 then acc
    else expandp11 5 (w &&& 4095) (unpackp11 steps (w >>> 12) acc)

def certTokensp11 : List ℕ :=
  List.foldr (unpackp11 64) [] packedp11

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsatp11 : ¬ FormulaSat formulap11 :=
  check_sound formulap11 ((List.range formulap11.length).map Nat.succ) certTokensp11 (by decide +kernel)

theorem lowerp11 : ∀ s, HasCircuitSize 4 fp11 s → 5 ≤ s :=
  size_of_unsat2 4 4 fp11 rowsp11 rowBoundp11 unsatp11

def fp10 (x : Fin 5 → Bool) : Bool := (4210616320 : ℕ).testBit (tableIndex x)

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

def fp13 (x : Fin 4 → Bool) : Bool := (65184 : ℕ).testBit (tableIndex x)

def reorderp13 : Fin 4 → Fin 4 := ![1, 0, 3, 2]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem sameTablep13 : (fun x : Fin 4 → Bool => fp13 (x ∘ reorderp13)) = fp8 := by
  funext x
  revert x
  decide +kernel

theorem lowerp13 (s : ℕ) (h : HasCircuitSize 4 fp13 s) : 4 ≤ s := by
  have renamed := Rename.relabel_size reorderp13 fp13 s h
  rw [sameTablep13] at renamed
  exact lowerp8 s renamed

def fp14 (x : Fin 4 → Bool) : Bool := (65248 : ℕ).testBit (tableIndex x)

def rowsp14 : List ℕ := [0, 3, 4, 5, 6, 8, 9, 10, 12, 15]

theorem rowBoundp14 : ∀ r ∈ rowsp14, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp14] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap14 : List (List ℕ) := enc2 4 3 (rowFun 4 fp14) rowsp14

def packedp14 : List ℕ := [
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

def certLeftp14 : ℕ := 0x1a8b56ea8d3ba534968ed1b9f344e7ece79af3a66cccd99b3365fc579831665ec877e32ae57cb78070062ecb5926ffdf6ca592f18e0fbdd9371d634c197f722de6c097c711633bf97ef085f3c557c31061cc35863035e3c0983705de6c157fb04606be57e6fadf1be37bef29073f21b41cacf58f3011b8a917662cbba989732d65a38d0d060d00a235fc994e31672b8144b892306a990014ac50c5f4c780300c280001b410c23c4c0b392a61cb1a915249dd370680ced2979ac557e1ae5503920210c21213b5b2980780e3732940d8191da3ace41c91a75ee524a3944838002f45e4c8c0049c06ec0481dadaf60025f49850c7ed4ba854f8b71692764dab1d61a7d0d724834a7c5aeb325f5df001241342be5febb8020015f4be57c1cb39834645486
def certRightp14 : ℕ := 0x1abf57680d3d8df49e8fc679cf1c67fc5b9f30566d97d9a333e60c5981f2fe45c03802ffe15cb996321e29bc1966fc655bc193319610bd593b1ce4bbed7cf2360cc158ab1fe34c658c7055fec577c710e1dc378670b604c1f8381a5e7bcb81083e07bfb7e8335f70d77c2f349c96924a4e4985ae19db2a664d87ecfbc600120d49aa764da7f532c260d6001009fb3ee3fcfe9c7074e1c3403b8b4a614f0ca32c990010094b698531a6b26ca7549b978bf15e2aa6400480069ac7586af94b2f90083fc7eb5b5f064c668cb652014688cd332655963f45e8bcc0190538ed500219b00f2424506d0036b4022f96032615f57b0cf219cc392720b416538f71ab1d62c585867e40106759eb217f2ee92177dc32bf2772f88203639e41c1c80700000d91939

def expandp14 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 1504 then sym :: acc else
      let shift := 11 * (sym - 1504)
      let a := (certLeftp14 >>> shift) &&& 2047
      let b := (certRightp14 >>> shift) &&& 2047
      expandp14 steps a (expandp14 steps b acc)

def unpackp14 : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | steps + 1, w, acc =>
    if w = 1 then acc
    else expandp14 4 (w &&& 2047) (unpackp14 steps (w >>> 11) acc)

def certTokensp14 : List ℕ :=
  List.foldr (unpackp14 64) [] packedp14

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsatp14 : ¬ FormulaSat formulap14 :=
  check_sound formulap14 ((List.range formulap14.length).map Nat.succ) certTokensp14 (by decide +kernel)

theorem lowerp14 : ∀ s, HasCircuitSize 4 fp14 s → 4 ≤ s :=
  size_of_unsat2 4 3 fp14 rowsp14 rowBoundp14 unsatp14

def fp12 (x : Fin 5 → Bool) : Bool := (4294765568 : ℕ).testBit (tableIndex x)

def permp12 : Fin 5 → Fin 5 := ![4, 0, 1, 2, 3]

def permutedp12 (x : Fin 5 → Bool) : Bool := fp12 (x ∘ permp12)

theorem depp12 : ∃ x : Fin 5 → Bool,
    permutedp12 (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ permutedp12 x :=
  ⟨wordInput 6, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp12_false : (fun y : Fin 4 → Bool => permutedp12 (Fin.snoc y false)) = fp13 := by
  funext y
  revert y
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp12_true : (fun y : Fin 4 → Bool => permutedp12 (Fin.snoc y true)) = fp14 := by
  funext y
  revert y
  decide +kernel

theorem lowerp12 (s : ℕ) (h : HasCircuitSize 5 fp12 s) : 6 ≤ s := by
  have rotated : HasCircuitSize 5 permutedp12 s :=
    Rename.relabel_size permp12 fp12 s h
  have nonconstant : ∀ b : Bool, ∃ y y' : Fin 4 → Bool,
      permutedp12 (Fin.snoc y b) ≠ permutedp12 (Fin.snoc y' b) := by
    intro b
    cases b
    · exact ⟨wordInput 5, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 5, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 4 permutedp12 s depp12 nonconstant rotated
  cases b
  · rw [eqp12_false] at reduced
    have := lowerp13 k reduced
    omega
  · rw [eqp12_true] at reduced
    have := lowerp14 k reduced
    omega

def fp9 (x : Fin 6 → Bool) : Bool := (18441958865909055488 : ℕ).testBit (tableIndex x)

def permp9 : Fin 6 → Fin 6 := ![5, 0, 1, 2, 3, 4]

def permutedp9 (x : Fin 6 → Bool) : Bool := fp9 (x ∘ permp9)

theorem depp9 : ∃ x : Fin 6 → Bool,
    permutedp9 (Function.update x (Fin.last 5) (!x (Fin.last 5))) ≠ permutedp9 x :=
  ⟨wordInput 10, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp9_false : (fun y : Fin 5 → Bool => permutedp9 (Fin.snoc y false)) = fp10 := by
  funext y
  revert y
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp9_true : (fun y : Fin 5 → Bool => permutedp9 (Fin.snoc y true)) = fp12 := by
  funext y
  revert y
  decide +kernel

theorem lowerp9 (s : ℕ) (h : HasCircuitSize 6 fp9 s) : 8 ≤ s := by
  have rotated : HasCircuitSize 6 permutedp9 s :=
    Rename.relabel_size permp9 fp9 s h
  have nonconstant : ∀ b : Bool, ∃ y y' : Fin 5 → Bool,
      permutedp9 (Fin.snoc y b) ≠ permutedp9 (Fin.snoc y' b) := by
    intro b
    cases b
    · exact ⟨wordInput 11, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 10, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 5 permutedp9 s depp9 nonconstant rotated
  cases b
  · rw [eqp9_false] at reduced
    have := lowerp10 k reduced
    omega
  · rw [eqp9_true] at reduced
    have := lowerp12 k reduced
    omega

def fp1 (x : Fin 7 → Bool) : Bool := (340282305836024749415762347831616077824 : ℕ).testBit (tableIndex x)

def permp1 : Fin 7 → Fin 7 := ![6, 0, 1, 2, 3, 4, 5]

def permutedp1 (x : Fin 7 → Bool) : Bool := fp1 (x ∘ permp1)

theorem depp1 : ∃ x : Fin 7 → Bool,
    permutedp1 (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ permutedp1 x :=
  ⟨wordInput 37, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp1_false : (fun y : Fin 6 → Bool => permutedp1 (Fin.snoc y false)) = fp2 := by
  funext y
  revert y
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp1_true : (fun y : Fin 6 → Bool => permutedp1 (Fin.snoc y true)) = fp9 := by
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
    · exact ⟨wordInput 21, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 21, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 6 permutedp1 s depp1 nonconstant rotated
  cases b
  · rw [eqp1_false] at reduced
    have := lowerp2 k reduced
    omega
  · rw [eqp1_true] at reduced
    have := lowerp9 k reduced
    omega

def witness : Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [9, 6]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [11, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [14, 4]⟩, ⟨.and, [10, 15]⟩], 16⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fp1 10 := by
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [FanInTwo, witness]
  · decide +kernel
  · decide +kernel

end PEqualNP.Outside.V_meta_107903__k10

theorem PEqualNP.Outside.V_meta_107903__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282305836024749415762347831616077824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282305836024749415762347831616077824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_107903__k10.upper, PEqualNP.Outside.V_meta_107903__k10.lowerp1⟩
