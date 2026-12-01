import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_108472__k10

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

def fp5 (x : Fin 4 → Bool) : Bool := (64192 : ℕ).testBit (tableIndex x)

def rowsp5 : List ℕ := [0, 3, 5, 6, 9, 10, 12, 15]

theorem rowBoundp5 : ∀ r ∈ rowsp5, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp5] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap5 : List (List ℕ) := enc2 4 3 (rowFun 4 fp5) rowsp5

def packedp5 : List ℕ := [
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

def certLeftp5 : ℕ := 0x1ad759eb1d5faa3536a4d41a874ae8ad11a0336e6bcd395b34666cc998b3065ecab7e2fc628c457a724629bf589f12df9c3b87b1161ec5f81b00628c4d892fbe23bd58770de15bcd7e6fb5e286c4d9551312664bc9aba44f08016e2d65a600e1aad35a0b2964ac52761ae5f1076e4d9daf1004c41143204120a0021d0098721b61a433bbe0e6d68013d07160d86643e34a140370006540f81519a28d38c1f3507b52a13883c0060e17d0ee19cf69182ca4107f12a000244990871084ed02a0441c0091824f49290d1f23956c9b92f1040109913680135a7301aa92072124231bc200200029f5818000b7171af50292e00881301d0686a80c4d49c4054c097e0203b2ac9611a26b4d496955aaa552aa0819047fc014033fb008995335ac2301a4040aa1522a133806
def certRightp5 : ℕ := 0x19bf5a6b2d61aa753ea5d47a8b4b68bd137933766ccd595f2ae67ccb98f30e5fcad892fce41bed88b24e06c018a313624c1588b11deac6180f14dfac4f896fc5f6c4587b0e6160cd7eafbde32007a002c3a80d01e19a3080b0d55b2584a800004a5849e92521a3e4729ad3526208a19027841b5a41db935e86d0e55540420b0d09a92f4b49b9320360760d53620473c401940018080199ab2c0069cabdb2907713d6b00032e0d07e8034c200834c4e00a418802970089b14c13525ea7a2d3928c019836ad35a0b2964ac540177c039382000e6d683a06ea4800a966b440c7eb60208e409b38d0d200802807000346bd8d23264cdcc06c2620149d3a433634d3c0018dab715f93b0d72f8fe9fb3f27dc020006aa0000432320441ce780051a009001332624beef998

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
    else expandp5 6 (w &&& 2047) (unpackp5 steps (w >>> 11) acc)

def certTokensp5 : List ℕ :=
  List.foldr (unpackp5 64) [] packedp5

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsatp5 : ¬ FormulaSat formulap5 :=
  check_sound formulap5 ((List.range formulap5.length).map Nat.succ) certTokensp5 (by decide +kernel)

theorem lowerp5 : ∀ s, HasCircuitSize 4 fp5 s → 4 ≤ s :=
  size_of_unsat2 4 3 fp5 rowsp5 rowBoundp5 unsatp5

def fp3 (x : Fin 5 → Bool) : Bool := (4274839552 : ℕ).testBit (tableIndex x)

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

def fp7 (x : Fin 4 → Bool) : Bool := (61056 : ℕ).testBit (tableIndex x)

def rowsp7 : List ℕ := [0, 3, 5, 6, 7, 9, 10, 12, 15]

theorem rowBoundp7 : ∀ r ∈ rowsp7, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp7] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap7 : List (List ℕ) := enc2 4 3 (rowFun 4 fp7) rowsp7

def packedp7 : List ℕ := [
  0x118402589df026c0149c87b51a4e5000083fe4df24de74e496a1ae66bc599c0046c89cb755f2022741a9d24372737aef55e926e1e724de74e599af10008d91396eabe4b44e8353a486a3c6f09971e0654779931dc000cd5e0,
  0x1bf419d36e660011b2332dd5ac4e8353a4874018cc8c932e320ca8c7326319f5184c9a73d3c8c24b41e6fcdf8c9d7d6fa5e0b5aadb260096277c00046673e1b49bc3900c664649971906546399318cfa8c264d39f78326279,
  0x13b6d541b000542a301c036c0c1cc82004ca39400027920d804060d0c00c0affb223157f80025ac9e0261e2f6400020ffaf5406ad6fd9fc3f47e0fb06c2730ec5d2a52f17aaf4937872e793586cbce8a627437bec80d5adf5,
  0x125e1f89a8b7c3316d2244f4538630bb8d462e7d33e16c2a4e61d86d4eb95ef0df7cad9a32a5f2ca78332957b54999c006098d900dfc64f00ce962003a2080108383c2060e4808381fe0dc7e836000969aac3f0c18230383b,
  0x11fe131b09f1202b4a1410a391884961c52564142b43b43d880e691339644b0fc2a3f387a2e24e72a2746782e4d26a19d9c4c0f8741ba1f1a2b1c1d9db00a71b00809878d561fa731738730d93600b869469392662249887f,
  0x10758980319958e655629935883430000b19a02865809644620cb8dc7f26ad3489e72a94708df5be9896d6ab6cb000cc20096269683cdf0001025f53a470e1b40362315e9bcdcb9a4c0cdc13c632dd88950c3e19aca47e004,
  0x1c1b7ee3693674911f36628c4d7ac1db14556312f4e23c9379d34466875999d2c40caf966fb653ca400304c09806fe1f564f00d1b22303c20d8a41c9010703fc1b8fd06c000826285ae71310ad8392b64e5ada39ab6f06627,
  0x116e4d0029331124bc3f39f4cf85dc6a31000b59642c42744e09b1300d312851e2e0cd79d18b8c0fe00168ac40d81a898c498767f57a1fb5e67e5791f75e37ec3662d188aa8c05ea0d90ecfeaf43f6bccfcaf23eebc6f4e66,
  0x1c643f81bc4ec628041b9f26ce169b004c000a7d4c6301ff134128d0c00c099a9b8bff7f80026dc9e026260ab25c014998a426a271cd25bc5ce5124866bcf12898c49c5a1b53aba488f97f2b62fc2383f2a60dcbd1b49b44b,
  0x11fd8c01b450c6618b10606c1187d469d4c0e0de270ff89b86a2da42724255331a165c0694b94b8b28e5c808c4c866196015c500031a2a4542a7d4da0126f8c833e3000a33e2786a2058cc2336d42c3f42235f3d200152296,
  0x13e6d84f961a8b6909c90954cc68597019c718dd96998c6d841c8a39beb160a5df4c18a5a27624b5aaf41b450c6ab21522a153ea6d39a0126f8c8680ce0cf8c0028fe8a38cc31620c0d8230fa8d3a98a303800542a7d4de32,
  0x144983a010ec7f237700df5bc38730f29e2ca9b0532a02dc9a04edf4ca59add226d8b892a30253c5d1892e3944920031dadd5acb4d68acdc68aad00dfdc7419e29007396b58e2ad32058e5949cd21a724851c721240426c29,
  0x1099833051c559d89d4da985249a01d0ff8a68c22a142524781c60834c063c1b631402ca0070cac7a065979a16ce169ad03ec78e4d2145a2a8a62268fe8a233e27aa52f119d3339e1729c8e36251a2b1c04c4cc4c00cd403b,
  0x1c2a19e292aa3004da25c6c88d008763f91bb97f2b62fcd1951f58c9bc185afae0cca578735e2dcc265b1f06c8aa18b041000098180028cc644087f03806c0d550c543e30a0851c8c42b3ce691339644a151f9c0e0dcf9360,
  0x18c65b950c5439a44ce5912c410a8fce1fc0e0de270ff8a787a2e24e19e0b9ca89d4d26a19d9c4c9a71b1303b3b634563a73172a94bc293284a349c809878d561fb9f4cf19d3461a8b69114b94b8b28ee2aa3289e8a70de18,
  0x1bfc0015f194c743486806a0cc0262c66cc51867135ebbd40ed8a5e926ac3899b0d262c3097b0bccf90311beb1937e724c55bc37832764cca794b30e3e32d159691c8c42b44e2ad02018e5948ccc7e09d9b1b94dc2bdcd260,
  0x126c1b62ee3d0338dd979a065a65f1e636c8785f0a86d458e1c3ca5b309877210098b0014d5867492fe06e39513b956fae60bf5905fb0d77e8349f58c8c6ab355f1973298e8352688b202d9118ac378630a86d62633801dff,
  0x1cc798b33df5c817e833a6dc47852fcdf8001025f52dd57c4e89c0060db1858a645bf60ec9cc6089585498c490db174002d65a2b21621fc3f47e0fb13a26c1a83364400a4d58712f6164c58613361a000fe1fa3f07d89d138,
  0x1c798db21e17c2a19d2545d2b8a6d003620ae9a22c9368c41b630beb19190804b12c2985af05f7cd17db20bf61aefd0691398c19af299968ac0ea2257b57000304e3e20b18e2f657cb39932a667ca7902fd9380d84da3145e,
  0x10cf1a80f8ce0077f9989afbfe00134994bf834004c690463331f82766c6f99a1b57fe39b12803362ff470e60c859071aa6f4da65c044685a640b19ad01feb387eacdc1789c8203a38b19801e3719a0659699765e683269a2,
  0x1cd195329653cc38fa36019c718dd9699765e6831b617c85934d163cc8785433c6a0da94404c6972827b20a688b2fd86bbf41a5982f80005a6b4566e3457c65f1f06a26f1ac57a6f8d0e692da6c14d8bb1aad35a265c9b808,
  0x166e09d91809195801608cd57e345623eb18d852f064ecd77d7309938dd9b30cdebc517aafc626c8b91b22657cb39932a667ca794b206614de4da36e6cc337aef55f8c8b91b225e2ccf9009bc6b32d15b141058c797f2b62f,
  0x110786df80cc00a68b1e64371a8c70c610beb7eb306141a2b1467ac27ec35b1aac457c6571d0698e20299118ac717fc0025abf8340670098e000836c410d28a033a6d70c1e9d28c126d1b5371c04f274d2d18a010af9a0031,
  0x13627163329e2ca9b05361e65804f1303b448aa8c060c8c094f1745c494ff4703f61ac32b1eac0c03873296608d89b9d226d1a2b1467ac20018ed6ead159b8d1622a14026549b8670111c80732931d88b0e8cd58002638261,
  0x18e384b328d158a33d6161626d18b1265fcc9952fa9948d864e3762dcc21b239ad639401c81639088404269cd21a724851c7212d7cf4b613e50a4f98368a03fe26e1a52e52e2da428b28e5c9095720231331a24c866312803,
  0x126eae882ab8bef98f310065495ea3a20356b8370a5f6cbd1d736628c4d866f5640c477af231388c2fac63df9bc0652366498e664e3764cc9d94b29dad56d7eebd474c7a0caffb413a60223961c5405b9d226d8c4970335e7,
  0xa779749d92d18997a9e0032a451876a5fa79af4ad81c2aa57c8aed62b70d4ac2ef475982a365ca8996ea025aa7b9669e8004770038a81ba1fbd7806fc652c8b91b0cdad57b91100008bc599f206284f0744ffabb
]

def certLeftp7 : ℕ := 0x669cc19732d655c9591f0860fc5f83b1ddf1bef7ef02e03c598ab09e24c2984b07df6beb82b02602bf97daf9df1bdd7b2f45e5bc71822445e486b0d6344b19664866895af44dc7e803026232bd2c82024101a83852494a2421f00275081c45b59110002a888200ce38553f0570000c10f4550c0a28474bfc0122b53ca61462885069f95a2af55cab6d620a0030f8388700de1ba1e8cf600c04ca0d2bbcac13aa2c5429e551ab700aaa553aba2fa5f0bd97a0f6c400286c0d23005f8be17a9b803434
def certRightp7 : ℕ := 0x66abe59772de11c9792308e2fc2783efde24c297d402604c058aefbdf2bc584f0860ec1b82f02e03bfb7dc015f2bdf7b5c35e6bc80ec3613872633c68c6d00665001a67b58648020cc196994002ca0084180083a5a0e609cb7306c0d402355000414020d326e328039036c4a68012784b6a6555b877228003406b5aeb49662cb592b149d9cf20e0e6ef3680683f4819011fe3f5b9003196334cb19200177dd2b865b8afe5f5df00066c03d7b3fa7ecfc9f75188009c22c0044d49993125e19ccc408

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

def fp8 (x : Fin 4 → Bool) : Bool := (65216 : ℕ).testBit (tableIndex x)

def rowsp8 : List ℕ := [0, 3, 5, 6, 8, 9, 10, 12, 15]

theorem rowBoundp8 : ∀ r ∈ rowsp8, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp8] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap8 : List (List ℕ) := enc2 4 3 (rowFun 4 fp8) rowsp8

def packedp8 : List ℕ := [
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

def certLeftp8 : ℕ := 0x33966dcd399f33657caf94f27e4fc217870563ec118531ae32c2f7f711621be784b05e0fc1d7cf07611c1f82f04e07bf57d2ffdf1be57a2f3b988b4e489a9f90da0e4cd8d300f5ed682cf2c2540a6a4100401638c6d8d8005292406cc410ae80014c00962abf0d71884a08311827a25942464c0146ab48c00e6d6c5b55316801aaa550c8c00452002aded6d7b001138339fb510290518907241996513b0d68e918a834fc94d4906b8901a52009c126b2835cbebbe002231334589e55aaa42704042e05906aac157aae3971021e006
def certRightp8 : ℕ := 0x339e04cd59a31c5adcb1953295f4b5b8eb1fe09c7b7eeff633c3783b0fdfdbe979310d7bc2f2fb09107c217f705398c0d80f005ecbe77a41b2534a490638c6d8911495baaa552aa2272923f67f4fbc5a0cc4d8349350120d9cc3920004e14e8044d81a141a7e4f20ed332614ca9ac9b2938aa8016786b530abd570051a600c0019b00f11a2006d0696b557ab789d5ec0143c5944cc9892f4a49014928856ae45c6ac958b1816827e3f200833b96726a35442b454911aef80570cafc9dcbe000010818fd00273c8383900ec8c9c998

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
    else expandp8 4 (w &&& 2047) (unpackp8 steps (w >>> 11) acc)

def certTokensp8 : List ℕ :=
  List.foldr (unpackp8 64) [] packedp8

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsatp8 : ¬ FormulaSat formulap8 :=
  check_sound formulap8 ((List.range formulap8.length).map Nat.succ) certTokensp8 (by decide +kernel)

theorem lowerp8 : ∀ s, HasCircuitSize 4 fp8 s → 4 ≤ s :=
  size_of_unsat2 4 3 fp8 rowsp8 rowBoundp8 unsatp8

def fp6 (x : Fin 5 → Bool) : Bool := (4277985280 : ℕ).testBit (tableIndex x)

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
    · exact ⟨wordInput 7, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 6, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 4 permutedp6 s depp6 nonconstant rotated
  cases b
  · rw [eqp6_false] at reduced
    have := lowerp7 k reduced
    omega
  · rw [eqp6_true] at reduced
    have := lowerp8 k reduced
    omega

def fp2 (x : Fin 6 → Bool) : Bool := (18445894086729662464 : ℕ).testBit (tableIndex x)

def permp2 : Fin 6 → Fin 6 := ![5, 0, 1, 2, 3, 4]

def permutedp2 (x : Fin 6 → Bool) : Bool := fp2 (x ∘ permp2)

theorem depp2 : ∃ x : Fin 6 → Bool,
    permutedp2 (Function.update x (Fin.last 5) (!x (Fin.last 5))) ≠ permutedp2 x :=
  ⟨wordInput 20, by decide +kernel⟩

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

def fp11 (x : Fin 4 → Bool) : Bool := (64128 : ℕ).testBit (tableIndex x)

def reorderp11 : Fin 4 → Fin 4 := ![0, 2, 1, 3]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem sameTablep11 : (fun x : Fin 4 → Bool => fp11 (x ∘ reorderp11)) = fp7 := by
  funext x
  revert x
  decide +kernel

theorem lowerp11 (s : ℕ) (h : HasCircuitSize 4 fp11 s) : 4 ≤ s := by
  have renamed := Rename.relabel_size reorderp11 fp11 s h
  rw [sameTablep11] at renamed
  exact lowerp7 s renamed

def fp10 (x : Fin 5 → Bool) : Bool := (4291616768 : ℕ).testBit (tableIndex x)

def permp10 : Fin 5 → Fin 5 := ![4, 0, 1, 2, 3]

def permutedp10 (x : Fin 5 → Bool) : Bool := fp10 (x ∘ permp10)

theorem depp10 : ∃ x : Fin 5 → Bool,
    permutedp10 (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ permutedp10 x :=
  ⟨wordInput 6, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp10_false : (fun y : Fin 4 → Bool => permutedp10 (Fin.snoc y false)) = fp11 := by
  funext y
  revert y
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp10_true : (fun y : Fin 4 → Bool => permutedp10 (Fin.snoc y true)) = fp5 := by
  funext y
  revert y
  decide +kernel

theorem lowerp10 (s : ℕ) (h : HasCircuitSize 5 fp10 s) : 6 ≤ s := by
  have rotated : HasCircuitSize 5 permutedp10 s :=
    Rename.relabel_size permp10 fp10 s h
  have nonconstant : ∀ b : Bool, ∃ y y' : Fin 4 → Bool,
      permutedp10 (Fin.snoc y b) ≠ permutedp10 (Fin.snoc y' b) := by
    intro b
    cases b
    · exact ⟨wordInput 7, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 6, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 4 permutedp10 s depp10 nonconstant rotated
  cases b
  · rw [eqp10_false] at reduced
    have := lowerp11 k reduced
    omega
  · rw [eqp10_true] at reduced
    have := lowerp5 k reduced
    omega

def fp13 (x : Fin 4 → Bool) : Bool := (65152 : ℕ).testBit (tableIndex x)

def rowsp13 : List ℕ := [0, 3, 5, 6, 7, 8, 9, 10, 12, 15]

theorem rowBoundp13 : ∀ r ∈ rowsp13, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp13] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap13 : List (List ℕ) := enc2 4 3 (rowFun 4 fp13) rowsp13

def packedp13 : List ℕ := [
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

def certLeftp13 : ℕ := 0x69fd3da234b690d1fa3b3f68bd0ba0b3f677cef9df0b662c238af0ae27ca7946fbe4ec3d7eb22e07c837b31f630c597e2fa60ec057bb01e00bdd82b04600c0b80f015f7bf37bef8defbdb79af200100401e6599698ea14668d30106589b8ca4028b000902466aa41ca6c000334c78bb8c5181cc39413001ebdad65a4b41662c996ed24cc20e30e5b0b195a5249dd372650045f573afd8ba6488386747b2be5703925891c1a11d43a871495ad954648c597a542a183308f1520004308f16725148a645e4b5962abf0d729c67ca40515ee51ca1006bcd78b2300126c1f03d0780ec1b807600406d6d7b000b465f4970cea814bae14dab2161a985b61ae4886950a2a16606b97d77c0048f4d0af97f2ed0080d57caf85ef22642806
def certRightp13 : ℕ := 0x2c5cf39bf4be0ec239034662e1a78333fdefcf59e069e27c3f98b2fe5cca994b0061ac0180b235e3c017a100839c5b8af14df5c3d7bf0b611c0382d92e0720f812fbdfcbf57d967df0bdc0daf28360ccbc83480026ae5001af3194804c91020010a81a137076e7a4dc550089c94f26c552a854c297720c0178c975ceb856dad16c48015003b53aa5d49a8d8bf1662ac4f0d0a696b06b0006597c9016cc3fdaaaf83970c1161c984ed7d4b2f73967dcfd9fd8c517142b8c4d00092da614d64d9cbb871a6b3d642c357d1700180519abc8019c700066c03c8f9121b4819011fe3f4009ccb5a0117c30092eb315f57b004e69cc2d271ab2562c605a0b0cfc8020cee556b2d15fabb647ddf70cafc9dcbe208004e7907072c8c9c998

def expandp13 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 1504 then sym :: acc else
      let shift := 11 * (sym - 1504)
      let a := (certLeftp13 >>> shift) &&& 2047
      let b := (certRightp13 >>> shift) &&& 2047
      expandp13 steps a (expandp13 steps b acc)

def unpackp13 : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | steps + 1, w, acc =>
    if w = 1 then acc
    else expandp13 4 (w &&& 2047) (unpackp13 steps (w >>> 11) acc)

def certTokensp13 : List ℕ :=
  List.foldr (unpackp13 64) [] packedp13

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsatp13 : ¬ FormulaSat formulap13 :=
  check_sound formulap13 ((List.range formulap13.length).map Nat.succ) certTokensp13 (by decide +kernel)

theorem lowerp13 : ∀ s, HasCircuitSize 4 fp13 s → 4 ≤ s :=
  size_of_unsat2 4 3 fp13 rowsp13 rowBoundp13 unsatp13

def fp12 (x : Fin 5 → Bool) : Bool := (4294762496 : ℕ).testBit (tableIndex x)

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
theorem eqp12_true : (fun y : Fin 4 → Bool => permutedp12 (Fin.snoc y true)) = fp8 := by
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
    · exact ⟨wordInput 7, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 6, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 4 permutedp12 s depp12 nonconstant rotated
  cases b
  · rw [eqp12_false] at reduced
    have := lowerp13 k reduced
    omega
  · rw [eqp12_true] at reduced
    have := lowerp8 k reduced
    omega

def fp9 (x : Fin 6 → Bool) : Bool := (18446738511659794432 : ℕ).testBit (tableIndex x)

def permp9 : Fin 6 → Fin 6 := ![5, 0, 1, 2, 3, 4]

def permutedp9 (x : Fin 6 → Bool) : Bool := fp9 (x ∘ permp9)

theorem depp9 : ∃ x : Fin 6 → Bool,
    permutedp9 (Function.update x (Fin.last 5) (!x (Fin.last 5))) ≠ permutedp9 x :=
  ⟨wordInput 20, by decide +kernel⟩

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
    · exact ⟨wordInput 13, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 13, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 5 permutedp9 s depp9 nonconstant rotated
  cases b
  · rw [eqp9_false] at reduced
    have := lowerp10 k reduced
    omega
  · rw [eqp9_true] at reduced
    have := lowerp12 k reduced
    omega

def fp1 (x : Fin 7 → Bool) : Bool := (340282366524735990971328330980575412224 : ℕ).testBit (tableIndex x)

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
    · exact ⟨wordInput 26, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 26, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 6 permutedp1 s depp1 nonconstant rotated
  cases b
  · rw [eqp1_false] at reduced
    have := lowerp2 k reduced
    omega
  · rw [eqp1_true] at reduced
    have := lowerp9 k reduced
    omega

def witness : Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [9, 5]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [6, 11]⟩, ⟨.or, [12, 2]⟩, ⟨.and, [10, 13]⟩, ⟨.or, [14, 3]⟩, ⟨.and, [8, 15]⟩], 16⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fp1 10 := by
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [FanInTwo, witness]
  · decide +kernel
  · decide +kernel

end PEqualNP.Outside.V_meta_108472__k10

theorem PEqualNP.Outside.V_meta_108472__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366524735990971328330980575412224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366524735990971328330980575412224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_108472__k10.upper, PEqualNP.Outside.V_meta_108472__k10.lowerp1⟩
