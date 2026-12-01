import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_107594__k10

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

def fp4 (x : Fin 4 → Bool) : Bool := (59392 : ℕ).testBit (tableIndex x)

def rowsp4 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

theorem rowBoundp4 : ∀ r ∈ rowsp4, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp4] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap4 : List (List ℕ) := enc2 4 4 (rowFun 4 fp4) rowsp4

def packedp4 : List ℕ := [
  0x14c31410974574e700035234a346344b38039984363b372b074db361af164b351ab1601a315cb34db72b2982db6b3064809f643b2f5d05b23c93aa30e1b00a24cc9837351af74eb2f0a52b298200821125a20f25920d25820b25700021253497f,
  0x1b4fb4eb4db4cb4bb4a34230eb490071ad1db1a31bfb48dbe4c4624dbddbcb41b40b3fb3eb3ddbb0005c83c13ba3b23ae3ac3aa35830fb3c0a209e4ae98a6bf2b400bb3b1ae735dba786db9db8b3906b13c00513b0634494a844b4b113f07a44f,
  0x10005b23aadb9db8b3cdc0009b4fb4c24726024525f24325e24125db5614298d54a49db55465525b5436034330e1440379962ca246b532c82432c72412c623f2c500032d248b520c8140b510c713d0c613b0c5000b38b50060dbf03c6ec246009,
  0x1b2f37634227d1799a5006b63b62b611797041776ff1756fb276b6033627933227533027332f27b334dc8b2f7523593251415949a0dc7dc6dc5dc4dbfb5cdc3b52b50dc2b55b49b4a360dc134299d363b372b074d1acb5874c1a315cb34db7b57,
  0x1550272b6cb5913d6e013f6e21416e5b4a348142b6bb6a20fb6920f20e20d20d20b20c516411b680076abb6700340cdc930f00871e9b500fb6510f01010b00e10900d10700c000b6498d46552b14375000036114400903d9ad0d247a533070707,
  0x1176172b73070b72610b41b40b3f09f63adbb4c01bf4cb1f6dcb3acb71b70005b5913d6e013f6e21416e5b4a14213a03cb6f005b591416e413f6e113d6dfb4a14213a23f9ba29eb6edcab4f23f6deb6db4a354246242240b6b13b9b74b944c071,
  0x1dd7b83dd649815add5dd4b2f36127ab84dd37282ae9882ad7272ab7262a97252a77247876cd2b372adba0a41af9d157658e31bdd2b83dd1dd0b80dcfdceb7bdcdb78b5fdccb2fb7638d38635334227ab7517006c0709c36fcb74b5e179705b2f,
  0x1b9914417314316f1414955a9dde5ccb9db9cb305c0ddd376533b98000b9b3aa2b3ddcb71b9a0d417ab990cf16f0cc1730ce1710cd000b75b98163b363429a5b48dbeb35b44dbcb97b96b40b95ddb5bbb93b70ddab90dd9dd80707071af9d1b8b,
  0x1deb984bb9bb8bb7deabb6bb5bb4bb3bb2b36b48dbede9dbdbafb43baeb42badde8de7de6ba9de5de4de3de2000ba61aeba5ba40a19d7b510b2ba345f50ade11416e75622b3de0244ba29ba13b9b7dc2b4a35addf246ba1b6bba0597490130170,
  0x148c11d000393388bdcbdbdf8bd9df7175117bd8df6bd5bd4df5df406b590df3df2595335df1df0bc7bc6bc51ad1dbbc42b13dbb9ebc3defdeededde7b8bdecdccb93ba8b4a1aeba5b75bbebbdbbc08e13b08d4554dd1416e6bbb55828fba0b6a,
  0x132dbf4bf3bf2bf1bf0befe03dd2b83dd1dc8e02e01e00ba8dffdfedfddfcb4adfbdfa359be7178be6be506b9dd009be4be323f29bbe2be100035a354352248be00399dcbdf5120394fa5652b855e2a300035d35603c03abdebdd5aadf949714a,
  0x16e7c062432abc05e0bdc2bf6c02e0ab4a35f35d359be0ba4bffbfebfdbfc117e09bd5e089ddbdbe07e06bd2df4e05e04bcedf2b91deededde7decdccbf8df1df0b4a3592b3be7b75bf7be51a99de2abba0bf6deb9dc35331b58f576bde35bbf5,
  0x1b8fdecdccb4fe10e0f3592b3be71ad178be6bbec122409e4006c11e0e17513bbdac0ebd8c0dbd3baabcfb3fc0cc0bb89c0ac09bf8e0d55828f0003c23b63b43b22b31adddcc080392439e36e1e0c6df13b6deb591416e4b4aba4c07ba26e4245,
  0x19bb3569db5652b82409e4e14e13b91e18e17decdccba7e0f3592b3be71adb75bf7be506d9e5bfebfdbfc117e09bdbbd5df5df4df3df2c0cc1dc1c4be1bbc0ac1bc1a3524e85622b3de055c29e55a297e169e3e15c17e14c15e13e12de8de7e11,
  0x1b9a0a19d7b93b70b91deededdd81af9d1b8bdd7dd6dccdd3e1ae10000361be7c26c2503c7529e73d3bce38a588c1de1900048f3bec24c2306bc22006c21bdbc0fbd1c0ec20bd9bcdc0dbd7c1cc0bbd2c1fc1ebcec18b6d45408dc1d03751213a,
  0x1dcfb80e29e28e27e26e25ddee05e24e23e227bbc3ec3dc3cc3bc3ac39c382b39e83e9bcfc37c0cc36c0ae0dc35c34c33e15bdec22e21b83dd1dcf275c32c31c30c2fc2ec2dc2cc2bc2ae209e5c16c17b36e1fb9fe1e1a99dee1de1ce1bbbdc27,
  0x1b44dbcb40b70b913bbc50e2fc4dc4ce2ec49c48c479eb000c3f1acb84c46007b48dbeb44dbcb8bb40b70dbb0a362ee2de2cde562864ce2be2a1af6cdc4562bc44c43c42c41c40c3f1acb8409e7879eb9d11ae735b890002b20a47869e900ab72,
  0x1e2a2b36cec457869edc4662bc44c43c42c41c40c3f2b02aec3a1acc55c511a29eec54bfc13bbdabd7bd806c9e8bdbdf5e37e36df1e35e1fbc4bfab9ae34e12e33e32b8ce31dd7c46e30dcc000c3f2b02aec3a1acba5178c517869ed007b48dbe,
  0x164c7ba6a76296a03c763a4cb1f6c461a29eee3ae392b16cc1ad6cb27d6c81796c7c5dc5cc5bc5ac59c58c572aec56c517539ef00b2a73f62b53df2ab3d72ad3cd2a93cbbcebcabc61af6cdb8bbc5dbbbc4e130a362ebc1e38deeded62864ce2b,
  0x100039038c37717a176bdc1789f264d62264c30e412e3ae3ce39e2b71ee3be2a7526c1c457866c27ba6a76296503aa5c34af15c62bc44c43c42c41c400a51a39f152bb5003c9e7145c5e9efc573612aebe7c26c259f0532c4537764f7866c2626,
  0x10a26bae3ae39c5de2a7526c1c457866c2c5cc5bc5ac59c58c57c67b60707dd5dd41789f2b5fdccbf82b274ec66e43e421ad208b34db7c61c60e41e40e3fde41a39f100036127ac260a57ba9f3130170b9914417314316f141e3ee3de0852cb98,
  0x1b83b5fdd5dd4b2f27a03d1799f7b60707dd5dd41789f2e4ae49e48db7c60e411ad754bc0e3fb5cde4b5fdccb5be479f31a39f1dba78656946527ac2603a0a59f69f00a59f3e46e45e44c6771ee3bc572ae27ac267539f564c6296953c262ee2b,
  0x1b5ee52b50787c6ec6de519f532c499e50e4fe4ee4de46e45e3c71e9b5b92e12e33e32b8de4cdd7e4bc69c685bfb40b8cdd74ae163c671ac9ec000c3f343b8409e9fbdc7dc6dc5dc4dbfb5cdc3b52b50dc2b55b4a36032d1423429fa752070707,
  0x106b5b457e2d3e55000395376360343bdc27d9fdc54bfc13bbdabd7bd8bdbbd4bd3e5606b5b4bcfe36e55bcbe5427c9eebc62b1407c751ad207e1fe534ccc73c72c71c709fb3429fab9a1799f703cbdfc6f5276256a3b703619f0c53c520a59f6,
  0x164b4cc983b95ddb9fdbc71ad9ff2b1363b92b90dd9b8ce581b1e2ec779feb93b89b567876b4b5506f53200037636030e1aeba507003d343a00b305bf09f6434ae163e570a57540003c93aa3603430a203d1ad9ff9f7c76b2f03d1799fec28530,
  0x110ac80e5f47ae5eb6920d6d320b6d220f6d4b67e5dc8142a04adc9326c80e5c72ac52b3db8c7876b4b3f06f5324af164dba376c7f49553497fe5b496c78b67e5ae59c69c7a05a10cc7905910905810705700010ec78007b48dbeb44dbcb400a5,
  0x1318314c80a0b42951c21c41801b20c008c8fb6771fc8ee6431421020ec80107a0a02be6302541f44441d43b52222c52022700031a318e6200320fa096d7c8920d6d620b6d5b67c8821010da08468c87e6142545f10d6d8c7de5dc81e60dc9c82,
  0x19fdbc72b13631ad9ff1799fee58b5cb93b92e2de32e11ba9dd8037996039527c7dc7fb8bdd7b52c7cb89dc234299dc7b7876b4b56e6606f532b55000360c90376a0c00820d6d120b6d0e63a0a20fa0910da08e65e5de5fe5cc81dc9326c8231a,
  0x1e69b8cdecc7aba8de200941303d754c97b64b5430e0a51ada129f10a49bcdcb3ac0a2c96c7902cc8510d041c9541f445c94c93004c92a0be68c913211c431b1a3319198315182bb1e674bb5f54b95ecbae1aaa00b40b700a564b4cc983b95ddb,
  0x1e6fe6e9e7b4fb4a361c56c5103cc9d0ca14298d00032d144c9cdf8c20bd9e0900038ec9bddc16ee6d707b83dd5dd4b5fc76b2f070c9a5b6bd4e6c06b52cc99e6bc98498158000394377dc1070177a1398d1430ca465526e6a996361208b37c61,
  0x1b4a34324603c142a209f30a49f07bbe72412e50e4fe4ee4de46e3ce4471ee3b7526b2144dc7dc6dc5dc4000142447a1f6e7b6eb4f2436e62416e5000ba623e03cca1dc7dc6dc5dc44464a1e6a49d54b260ca0145e51c9fc9e34330ee71a1de70,
  0x124a211237c94c93e7352f47c527458000326c8231e212005a23588b78e19b77bc7bf82b13d15c73d206d589b4a48f3572b31ac17807038aa22e70e6fe6ea20247a1db4fc99e5d00030e03cca425fe1625e24125d54a4a1e6a49cb4fe10447a1f,
  0x1de3e764af16071f6c900030ec8ab40caa6d8210a08c7ce59c69ca973427d32d2b13d1b4a5c65921ac178ca808fe0c08e13b08d000b38140ca7004ca6ca5e7542e48a00032b329e62003a24c796d210da08e5ae5920a008c8500946dc95e7420f,
  0x1b72c750a5627dd027b345e80b7ee7fdcee7eb79b92bbfb78b3fe6dbdbb93b89dc8e6cb4adfbdfa328e7dbbeb6b176a3944241f02a31aa09c89c8fcabb67e5ae7cc7bca6e7be7ae7500031821010ac80329a30a24e79e78e77c27b3de12b8cdd7,
  0x14965af42f05259b350cab35f51ae844630beb6cbbbba0141cb92bbc04cafc01bdebf0bf4cb85985a6cb7cb6e085a1b83495145cb5cb4e83cb1e82176a39c07ba8de2e76c88dfbdfae81e7d10ccb0b6b003070a3a2bbcafc9dbf0360359b83cae,
  0x1b83bd4cb1e8ce8be82e8a06b5a1c99495145c88dfbdfae81e7de88003177a3ea3acc0e89c88dfbdfae81e7de8803800303ca3d0b245f50bcbfe87e86e85cbd00035addfb38cbc1581769d54995bb000b9b3aa39532d2b3cbbb71071a3b48acba,
  0x11aab7109ea42a3ccb8bf4bf3bf1befbede8ddd0dce00038e38835627e27a278274272ddcb73b3806b03938da416d320ccc26d220f6d4b6771fc8ee64b69cc10ba140b510b9461519bf05985a613d0b113b0b045e50f03ca3dcbcbf4cb8cb7cb6,
  0x1345e80dd0bb4b91e7edceb36b3fb5fbc5b9fe1ecc4c67bf8e1ce1bcc36236970005c5591b9b3bc3282b3b3cba5176c3806b09fa449e9ba82b372ab56c6203b4f3b48dbe355681c96b44dbc6249ecb91e2cde51ad1b0de4bafc67b40c573b8351,
  0x1389a489c306d577dd2b74b7fe95e94e25ddebd0bfae93bcce12e92e91e904be1bbb2f342cc61adc39cc5353a470071af1d2b34db7c964c261db57b91babdd8e8fdece8ee5d1ada12b5438a30e2ac2a81aa0a5a45323b83b72dcfdcdbfbbfa27b,
  0x1dcee07bc5e98e054c8c71cc9b9ca420a5a452ad3cd2a93cb6236975c73d2c96e12e33e17b8dc1ee8fe22ca7b93c9add6dcce97e96cbec7ccbdc7bca4b54e8130e2781aec26c38cc838aa49a4459057ecc7000b9b3bc3282b3b3cba5c39c3806b,
  0x1b7bb9fbf9c27ccd1ac73427d32c2773282733262b13d05925870a161acccb9338aa49e18b8ae22e99e82e8ee5db5432830e2781aec26c38cc8356a4a0071ad1e71a91e335aa3cccbbf4ccabf138ea41389a48bede8ddcf27b345e80dd0dcde7e,
  0x1071a3bbc0e3fdd7e30dcc179706b2f395b76cd4be832de620a400327ba501a331aa0b3191983151824bb5f54b95ecc91e68321e9eb48dbec96bb1e67e9dbaeb42b91de8de7e11b8fba93afc4ee9ce9bc47cd0c9fc8ee641aeccfb30a4fccee9a,
  0x16ecbe4be323f29bbde142a3cbe2be135732dbf0cb8bf4bf3bf2bf1b83befe03b72ea3e01b82ea2dfddcebdbe07e06e56e05e04e36b91deededea1ea0c52dd6dcce1ade2bcbe54b4a34227a1a9cd8c38cc8176a51a24cd7cd6e27e9fa17bdbcd5,
  0x1df3df2df1df0bc6c75e1fb9fbc4ea9e1cea8caa0a1a4fb49c96ca4ddadeededde7dd8cdcc53e8fea7e30dc8ea6e8ae76e5dca9e66cda10aea50a4a53a24ea4176a51e94e07e05e12e22e30e6cb4a34227a1a9e620a4bbecc800306ca52009247,
  0x1dbcb440003ba3b23ae3ac1adb38039ce0a13cdfc9aeafe43c66376a041aeb58160b34db7c61c96eaee69e12eade4cdd7e90e6ceaceabc810a4a53dc910aea5cdea3ccb8bf4b83ca8e8ce8beaacb6176a1706ca52bdb071a3bdd327ba50df5df4,
  0x106da57e05b39e12eb6ceeeb5eb4b3fb83b89e82e8ce8bcb1b2f1adb38eb3ce8003ce7ce6581bcdce5c1cc1fb41ce4b3fce3b89eb2bf8351a560003ba3b8eb0144bf703906da573b2ce2c0deb1c0b0003b8eb0c08351a56984bb5bb7bb6bb9bad,
  0x152d245c89c8fb83c9dcab27b34ee7cca6ec1e7be75328a4abeddd1e02e80e00dfee7edfcbfbddebbdbfae93ce7ec0ebfc96ebee23de7dd9ebdc52ebce22ebbe99dc8e52ebadc2e65eb9eb8e86eb7e66cbdcefc38ea5356a59a24ea4e94b78e07,
  0x131d319cf1c08cc827ba5ba24cd6cd727ab609e6356a59beedd1e02e80e00dfee7edfce07ec7e93ce7c27ebfebee23ec6dd9ec5ebce22ebbe99dc8e52ebadc2c7deb9eb8eb7e66cefec4ec33c8cf0bcdce5c1cc1fb6db6cc0545c504ec2325470,
  0x1cf6c9d27ba5bce7cf5ec0ebfecdca4524231b90de6de5eccc89dd7ebbc8f42002fe99dc8ecbcabba8dc2e65eb9e7cca6eb8e7be75318a30eb7c7ac81ec3b64cefec4329a5ccb9292ce3eca455ec9ec8b39baaceeeb5eb4decce2e8ac07cf2b4a,
  0x1a3032848342c04d106cff05342f48c009413c8153225421123752723653024fdc932a318e6200320fa5e24fc89531483c8f42c04d106cff02620d22641c43952043a213cfecfdc8ecfccfbcfac8c328210c80319a5ded3ed2ed1ed0e0eecfece,
  0x1ec3cefec427aa61ed3ed2ed1ed0e0eecfececf6c9dce7cf5ec0ebfecdca4524230b90de6de5ecc20c008dd7ebbc8f42002fe99dc8ecbcabba8dc2e65eb9eb8ec3eb7e66109a5f00027a210ec420ea606d120ccc26d0b67c7ce59cefc89109a5f,
  0x1eb5eb4ceedece8ac7dc07c97524231c8831827bcf1c8ac08cc800320fa62ed3ed2ed1ed0e0eecfececf6c9dce7ecd420030e6304d42d48353024f52423120ea60cf5caaed8ed7eb6dd9ec5ebced6ed5dd6ed4ebadc2c7deb9eb8329a5ceb7e66,
  0x123020c008c8f42002f106cffa5f20fa62319a5d329a5cec327aa61ed8c07ed7b90de6de5eccdd7ebbb89b52ebadc2e65eb9eb8eb7e66cefea5070a63cb9292ce3eca455ec9ec8ce2cf2ecd420030e6304d42d483329a2432aa5e53024fb39baa,
  0x1212210524a6728f5594ddca7ca1b59ba0c07b4a35addf350ba1b6bed915a4995bb178a3bc75c74ed8b39ccdeb5eb4ceecde070a63ed7e40e92dd9dd8ebcea7e90ecbe1ae96e5dcc1e66cefc80039a64cb9292ce3eca455ec9ec8ce2cf2ecd524,
  0x1eb6dd9ebde8fedcde3edbe5aeda10dcfad05d04ccfd031ecbc309eb305d14b2173d023aeb71d01a13cdfc9aeafe43c66376a041aeb581601ada12b34db7c61c96eaee69e12eade4cdd7e90e52e1ac99e5d000dc1d00231c8920d23020b22f000,
  0x1ee1bc72b1a70b4aedf59b599ee0cacb6b359a713f135d9df35e3fcb4aedf359246ba1b6b2b1a7003110acff03010702f000ce9d06cff03010702f42144d524a67e5fe5ce5ba23c9131d1aee6831f1b9321e9eedede9dbdbafb43d01edddeee32,
  0x15bb000395dc1d0e4efd0dce4246a72c062412b8ee3c05b59cafc00c01c02b4aedf5c9b7638d35f35d3593543211accac06bb6ba75d0c122d0bdf7000321cbbd0ad093db2b073427d335359a71b79ee2b4aedf5c9b7638dee0cacb6b06ba729df,
  0x1d1256dbc4eb1c36e19bc2b83eeaedddeededbaade5cb1b8bdd7ee9071533c7fcb2ee8cb5c52dd6d11d10ee7e6bee6e65d03ca9e66c9800035b3573511ac10a06bd0f177a7a001b5be4715a03d9fe178a3be23ee5edce90ecbe1ade2eacee4499,
  0x1e5aedaeeeca4d03ca9e66d173573212461acb7310a03cd0f48fa7c77220ea5fc86e5acc1c7bc85eede7ac94eecd1624314213dd0f320a7b6cf20a008cab20f24ac95eebe7452f47cc93e73d15d1449359a48f588df5df3df11a8b581ae4bdd13,
  0x14c61e5bf0d08bf4d1cd1bb83ef427b322c89b7db7bb79bf1c8fb78cf9ed2befcabdf9ed1c95eebe74bd117712ac93e73bcdc914c0e9ed1ad195c6d18a22c9aef3ef2ef1bc2ef0bf9bfaeeaeefe12e33e32de5e31dd7c07c52dd6dcce97dffedb,
  0x1320a7bef8ef7ef6b68eeaeefe12ef5de5c1e003a53e31dd7ca710b7802b2c48d22d21d206eae8aeacedac0a1410b33564f9d03e66eeee0d45f0b145a0a3d17246243d1fd1ed1d13da7d2b2be2c35b6fcb8be3e87bf3be1e85bd3c18bcf037a75,
  0x1003a53cabc1f10b77fe84b6d13abbca7def8ef7ef6d01efbe23efae31dd7e3006fd206ea1416e6bbbba8e96e5aedad03ca9e66d17246d1fd1ed1d243a81e9e1a31bfcc40003211b0d251a61a4d24b581c4cc4ef9d23e08a7a176006c2048fa7c,
  0x1de5e31dd7c07c52e90b49e1ae76f01f00eeeeffefed17ee0b73d29039a84a64e5fefd42846fd28007e64325c82070d1d004a83324bf1bc7ea0b77df9bf82b13c6bd1b4a48d3552b31ac0705c4a8257fce5b78bc7df92b13c6efcd24d27b68d26,
  0x1de5e31dd7e30dcccc0b49f05edbf01f00effefe039a84eeef04b73d2948da85a4010a004c95eedc85c93eecc94004a83c91d195c6d18a22f033241d9177121cd3321a7fcc4cc35c4a82c1bc1ade055c29ee16a81ef8ef7ef6d01f02ddae23e32,
  0x1c52f0ae97dc2e89f01f00f09c7aefed2ed2df04d1ec8010ba86a0610aa2fe5ba2331f1b94bf6065c23bd386577dd2e68c91f08f07f06d2c492d2bd2ad0c121cd3321a7fcc4ef9d23e08a72c9aef3ef2ef1bc2ef0bf9bfad01f02ddadeededde7,
  0x1edcdd6ea6e97dc2e89e65f01f00effefe000320ee0d1ec80a879de17713327b333d1cdfce9f58abc7592a2b2b13e7c1bc0ae6a78e5622b3de0e166e3e0c780bd2df3df1c9abc6d0e1ab1d9bc4ef2ef6f0cf02ddadeededde5ca1e31dd7f0bc07,
  0x1d2f490594e7bc8fcabca6e755953353595005612abf12e5fba0f11d14bf4f10bd7cb7e08a72b83f0fee8176a1c360525b5227ba50df5df4df3df2df1df0cc0bc6039a53caa10ba86c9aef3ef2ef1bc2ef0bf9bfaf0eeefe12e33e32f0debde8f,
  0x1bf7be51a9a8a009c34be4c33be2e15cb8d08f16bf3b79ee2b83b78cb1f15ee8e82f1406d59bb4fe10c9ab9ebf8ef1f1349213db4aedf5c9cd4327323d30d07142be5177a891cfcd31a51cbd1a0003231b0d251a61a24c2a8824552c470c89e7c,
  0x131cd31c92a87c9af1ae98ea9f19f0cf02ddadeededbaade5e31dd7e30dcce97f18e5ad0bd00f0048da85effefef04b73d29320a8b58fb78491131e6d172d0ca89e06bd0e05e04bccb91deee92decdccf17bcbbc8b4a38a327323d30d07174b73,
  0x1a8bef8f1ff1ee77deff0eeefe12e33f1debde8fedce90e6cf18e5aee4effefe48da85f0416ed29170a8cbdd58f06d56e49113148810d172d0ca89bd3c0ebcfc0d4c61e54bccadd32a8abd2bced1b4c2a88ef4f1c20ea5ff1bcc1c85eedc94eec,
  0x1cf3cc7d333889dabd4d0e06b5aaf24bc4ea9e77f23f02ddae23e17de5e31dd7e30e6cf18e5aee4effefe49714a48810bf22f21a0610aa24002f20e6831d1aee79e781aad321e3cf4ccbcf3ccad33f06e0858f49213a49113148810d172a74320,
  0x1f21d2dcdad3410ba9013d176a17bd8df5bd0df3bccc9adf1bc8d0ebc6c751ab1d9bc4e7ff0eeefe12e33ec6de5e31dd7e30f27eacf09ee4d2ed03f26f21f25cda10b06dc80a8f04542846f10aa24002f2031d1aee79e783241d9cd3cc4cf4cc3,
  0x1bccdf1bc8000f2a3ba2b3ddc16ec081a9a91d321e31ab1aeccbcf4ccacf3f06d3349213a48810d172006bd9177122d0bdf6e56e364c2a88d24d35f2931cd31c92a8fc9af1ae53f23f02ddadeedede17de5e31dd7e30f27f18e5aee4e60f28e7a,
  0x1177c08005a93004c95c85c93c94323a88321a7ff2ff2ef2dbeef2ced0489d3dd3cd3b1ae31cd31c92a2f1aad32a91f21c9af1ae53f23f02ddadeededde7f1debde8fedce90787d3ad39d38cfdd37d36cfca90f28e7acdad34f2ba17df5bd0df3,
  0x1e33e32eb6de5e31dd7cb4f0fcb3c52dd6f33f05f18e65c980a5d3fd3ecfca90d03f2bc7ae7ad161acd3403ca94a23d15d14f3231f119bd8df6bd5df5df4df3df2df1df01a8b581aeec8d33ee9d110004213c2f313baf302121b0d251a61a41a2,
  0x1f0fcb3c52dd6e8af18e65ee4c9810ba90effefef2bcdad34246a9535059a5af35f51a49714e4630beec113a9bbf12240a8cca8bd9cddbd7bdbdf5df4df3df2df1df0cc0bc6b83039a53caaf34d28d0e005a93c75e07bc4f1ee05deff0eeefe12,
  0x1cad177e8806d038003142a960c0e0c0b113b0b01410c1463522d0859a5af49714eec1f121430b445e50f03ca94d15f11bd8f10df5df4df3df2df1df0bc6b83caaf34d28d0e005a93c75e07bc4f1ee05deff0eeefe12e33e32eb6de5e31dd7cb4,
  0x1f1debde8fedcdd6ee7edbe5aee4effefef22d40b5d73e13f73d13d73c13b73b03cbdf51bd0859a5af23f29b49714ef39ec1f12b83be42412a3be3cb4cb1f0fc9ab5f5632b455f2a655d29fba8de2d15d14f32f38e76bd8df6cb7f37f36f35247,
  0x100035f35d3591ac03cd0f211a99a24efd42846f00032b329325ce9d4150f45f0b403c6ec142a96d15f11bd8f10df5df4df3df2df1df0bc6caa039a53e5ba93246a95b83cb3cb4f15cb1f2b10ba90c9af1ae07e1eea9e93ea8f3addadeededde7,
  0x1dccebade2e76ee4e6bc98d40f28e7acda177008246a9aa8cb6f2472a0e87be1e85e6aa75bf4f3c322f38bf1d09b7ee01e00bdbb79dfddfcbd1ea0bcdd0ed24f24ddee53e05e1bf0eddae23efae31dd7e30dc8f33f05eacee4f29ca4f3bf26c83,
  0x1323a9b3c8cf0bcdd09d24f3dce5cabc1fc18e84b6d03751213a9bb5652b8240a8ccc1211a99b49b68ca4d41cdccbab7fd08cd9becbf0d2fb81d1cd42dcddfddfcd10b83b78cb1ef8f24ddee53e05e1bf0eddae23efae31dd7cb3f15cb4c52dd6,
  0x1f40d251a4177bf7cc5b6b48da9d57fce5bd1c1abcdd0dd09d24d27f3fc95c93323a9be95f3eb9fe1ebf9e1bbc0ef5de4e90c9ae0f48938ac24247d251a416eeb3cc5005039a9cd0c12bc2048fa22b5ec1bf17d43b4a38a2b32471ac172b73ce8,
  0x1e0bc05e0ac02deba9cd08f16b79ee2e07ec7e93e12f42ee9b83e8bf41dd6de2d11d06cb1f17f40247d251a417716e142eb3cc503c00538aa9e324bf1354a75bd1d08f16bcdb79ee2d24e07e1ee05e1be12ef5de4b83e8bf41dd6cb1f17320121,
  0x1cc1211a99246a9aed7b68cdcd41f16d08d42cbab7ff44b83d10dfee7edcecb1b78d0ef24ddee53e05e1beeaeefe12dedde5e31dd7e8bf41e30e82ebaf43e6bc7be76d40f28e7ac98f22d45a223564f8f13d43f1cc87e61c94f3248da9dd44c06,
  0x1e79e78323a88c07ed7befbedcdcb74f49e02e80dd0f48f47e26f46ea03241d9d0ecd3c75e07e1ed1ac74c15e05bc3e1bd19eeaeefe12e33e32de5ccce31dd7e30dc8ea6e1ade2edbe5aee4efff45f3bf22d46a8832212ad1948e5865c6d18a9e,
  0x1e53e05e1beeab92e12ef5f4ee8fedcdd6dccebade2eacee4d27f26f4df4cd26cdad0f107aa1009b6fbe32472b5be4e87be1be2e85e6aa75cb8bf3bd3bcf4c61e5bf4f16d08f3c322f4bd1bbcdef4d24c89d27c8ff3fcc1eebe74c95e73c93f4a,
  0x1f1ae07f1ee05f53ddae23b8aedcdd6dccebade2e76f01eabe7af4df4ccda10ad0faa2b5d09ee0bc054594efe0ac02deb4f1d0d246a85bdebf4f16d08f3c322bf1efcd24b49f14ca4beecdcb74d09b72f52f51e29f50dfee7edcef4fef8f24dde,
  0x1ddee53e05e1beeaeefe12e33de7de5e31dd7e30e82ebade2e76f01eabe7af4df4cf2210aaa3005cbee0bc05de1e0ac02deb4fad43246a85bded1cbf0d08f3c32bf1c426d47c8baa1b49bf2f14ca4e03cdcb74f49e02e80dd0f48f47e26f46ea0,
  0x11d9e7fc96ddabbfebddd7cdce30c9ce8aeac27b333ee4f09f26d2e000595361176d49037c80aa42c232ba98f55d48d08c9df3ca50328a39bd0bccbc8bf6deba53bd3e37f54e35bbdcaae5baa2ed7cdcb72f52f51e29f50dfee7edcef4fef8f24,
  0x1c03c02c01bdec00d1cbf0d08f3c32bd35004c92aa4ed7bf2f14cdcbeed42dd1d10e02e80dd0b98dfee7edcec9ab78f1ae07f1ee05f53ddae23b8aedcdd6dccebade2eacc84ee4d2df26f4df4c10aaa3f22037aa5500bbdec2d0edd3c9dc751ab,
  0x146af56246a842412a3c33c18cdcf14d42befe03d10ed1b98d45e02e80dd0dfee7edcec9ab78f1ae07e1eea9e93ea8d03f4cc84d2ed2d10aaa3037aa5d01eefe12e33b8eebde8fedcdd6dccebade2eacee4f26c69d4b0a5de1c06d43c05c04d4a,
  0x1e08aa7eee17111ebfbf59ec7f58e24deee92f57e99dccb59c0ce0f35bcc6d4ebe613e09fce848daa833fbf3b83befb72ea3f51b82c9adc8dfeee2b2fb76d4d35b27a176d0acc5aa71d91aad321e3ccbccac37c36b83c0a27b333d4cf09f25e5b,
  0x1ea6c0cc52e8ac0aee6d4cc7af5bd2ed51f2500027a247176d49ec4aaa1b0c1ecf4ca7cf3141819d33cf548810ceb6170006b3fbdac9ae90c97bd8f5acc6d4f17416e144bf7ce806daa91b0cf4c1ecf3ca7d3314181848810b16eb9913bcf5bd8,
  0x1299d0dd43d4c31e458f29d35d1b004c92aaabfbbfaebede8f60ea7e99dccf5fe8aee4e5ee60526237c99c7af5bd2df5e27a17610bbbed1d247aab006e95494d53e20aa9d0bdf748daa8c0545c504ec2f09f59f5df58e1bca0bc0e33f5ced5e90,
  0x1dceb78b6f06d9e5f0b141cb9aabc07e07f5db49e05e1bca4e12ded03dd62d61d60d5fc3ef64d5dd5cf63c6ec6dd59d36f62d56f6127a10bbbed1d176aacdf8bd9d0bbd8df6e08a473524e8bdbbd1bd2bd3bcdbcebcfc1cc1dc0cc1ac1bc0a55a,
  0x1cbdbdec22f13d35f4acbaf44496d63d53e20a57b83e8bf41176aacc07e14ddeb49e13e93ca4e12dedeb6cdcea7c7db89e82f5ff67dc2f66f65c84efff5bd2d00027ad49c90039aad6e3c35cbfc34ba3c33cbdc22b83beeed1e02e80dd0dfee7e,
  0x1c02debaaded7cdcf6cf6bf6ae1de34ddadeededea1f69e90ea6f68e8af66f65e5ee60efff5bd2d000d49c9027aaaf9e6babb78b3f06d59bb83b89e8249213df13cb3f41f5a357327323cc62761adbbe177aae6e3cbfc35f0b2472a7c34e86c33,
  0x1f5e42b42827b24709fd34037ab0df8bd9d0bbd8df6e08a473524e655a29931e458177aaeb825949a0526237bdbdf5e37e36c0cc1dc1c35a50a3564f83544efd4cd43d0dd1bd35f29f4af72f71f70f6ff6ec06d4aee32412b8c05c00f55c01f6d,
  0x1eecf563212a0f74dcaf73f2ff2ef2dbeef2cb62b61b6327d311cf2d113514dbb68f71455090d41c06ca0cd5c03f6fc04f6ec05cdcd0ec00f55c01f6dc02d65c75f6bf6ac74c15e34ddae23e32628c77706e90f5fe8ad06ee4e76107043efff5b,
  0x159633df25e5bab141c027e6aab0ca0f79d64f78decf5fe8af77ee4e76efff5b42a04ad2ef5e27bd49d34247ab2a1ece3247292eb2ecabb8ec8b39baaceaf76f75b3fce2b89cf2e8ac07d11b4a42141d27bcf1c08cc8005ab1004cc1c95eedc93,
  0x1a3cbb2f73ccbf2fccaf2ef06f2de21f2ced0e0eecff80e15b6fca7f0b141cb9ab2c07ed7cd5cdcd0ed65c75f6bf6ac744cad70c71d6ff7ff7ef7dd68d67c77706b89f7cf7bde2ee6c7af5bf7a00027bd4900806dab362ac0cccac0a38e59cd4c,
  0x158859633d59232bd1bd35b68befe03d41b74cd7b7fcd6becf82173d78d77d76c2cc2bc2ae20ab3c83cd527aaafe5ec84d2ded7cdcf6cf6bddef6ae1de1ce1bddadeededea110fd75d5fd22d21d5dd5cf63d74c6cd73d36f62f81f6109fc90d71,
  0x135a50add6d4cb2f45fcc6247c23cc5037327ab682eb74b78cd5c9ab5ee6c27d311c99cf2f7a00035031d30e276274272247172b73141c3827bab5005ee3c0514182ec00c01c02d4acc0cbcbb4ef9cf0590c8246127d33ebdef83f08f07c3738a,
  0x1c00f55c01f6db49cc0ca4e02e80dd0cdcdfee7edcef6cc17f87f5df86e77e93f85e12ef5d06e22c7de99dc8ea6f68e8af66f65d7132cf81f6109ff84d7933fbf3b8349213dcb3176aa7b7ee80dd0e27e26e25ddebd3bfae93bcfe12e33c0cb3f,
  0x170027800ab7ef51e29ea2f47e26e25ddee05e24e23e22b89e82b2fcc6f8827cab8b60324f38bf1efcc1c3544efd09d0dd27424d7acffa5f21124b20f24a52f47c327ab627bab53514db455090f72ce4c06c05c02d11f4af6ef6fd4aee32412b8,
  0x1dccf5fe8aee6d79c7af5bd51d7b09ff8427aabb3c8bcdcf0c1cce5d173bcc24c2306b355abad1256dc0deb1eceee9cf6d11f4acbaf44e94e25ddee05e24e23f57e30d00d06c7bba8c7defff5b7536c8c9800027d24709fcc5d1d177ab99bf177,
  0x12b327b247c2306b039321abd3e9c37bcfc36c0c35aa3cc22355aba00049348f48d3c2f312b31ad144bf706b03927dabc3e9c37bcfc36c0c35aa3cc22355aba492d2bd7dd7cd0cab9f89e28f3ee07ec7e93ca0b91deededf60e22cdb27cab8e99,
  0x1d1d27babf618c1dcccc1b38a588d4359232bf1cc87e61c94321abdb68e03d41b74cd7b7fcd6becf82ea2f47e26e25ddee05e24e23e32e22cd5e99dccf7bee4e76d71efff5bd7927aabbf5e09ff84247abe60fc1ccc7c1acf0d0d590322d173bc,
  0x1ef4e0dc89c35be3eebe74b6fbe1c8fe73e87e85bb4ef9cf0590322d27f3fc95c9332332bbf2b68e21d41b74cd7b7fcd6becf82b81dfee7edcef8cddef8be93ca4e12e33f60ea7cd5c9ae90f5fe1af43f8ae65d71efff5bf7ad1738a24609fcc5,
  0x1f4431d110176006c2048f58848956de19eb127cab827babfecff80ca7b7fe95ca1b7af3ef8cddebd2f8be93bceca4e12dedbaacdcd06e22cdbf69e90ea6f68e8aee4c1dc97d79247abeefff5bd1709ff84357ac047c32733dbf3bd3bcfc0cc0a,
  0x132227ab60324f38bf1efcc1cc1fb6d424d7acff76ab6cbbbc35c34c33247abee86bdecbd357ac0b7eb80b82b79ee2c07e14ddeb49e13e93ebee23f60e22cdbc7db89e82f5ff67dc2f66f65d71efff5bd7900009ff8448dac1000d4100544ecba,
  0x1eb1ee9d11f4acbaf44ecff80f8ecb9abbd79b83cb3cb1176006d0b48dac1c07ed7e02e80e00cdcdfee7edfcf6cddef86e93b92e12f8dd06e2210fd75d5fc3ef64d5dd5cf63d74d59d36f62f81f6109fc9006cac2000d41005460cd7cd6f82321,
  0x1f9027dac832dcddbd2bcec1d0003beeb0c08357ac7004d71ca9c95009464c85b9ac93c94177121f563212a0f74dca179123f730a5614bc0e3ff2fdd7f2ec7de90f2dd51bf8e0300045f45b4594573c2f313ba2b3f8f1adc08037005175ac656d,
  0x1e45e3cf937526b1e4403abba4de0374dd00055945503c350acc3c8bcd388581c1cce53544efd0dd27f3fc95c93f56f74f71f924dd351a56cf6d4abdec17f91cc0c15e34357ac7039a57e12dedde7f57d11b89b59f77bf87536c80002b3cf1eb3,
  0x1489d3dd3cd3bd7facebaadecdc8f17cf6b4a31d2b327cf8fcf1bbef90176acfac6deb4f9bb3d19cccd2cf03b62b63b61f72f71f70f92accbace32f94e90de2e0f5592b327cf8f1adb75bf7f90350ace9f30a49f07bbe72412e50e4fe4ee4de46,
  0x11adddcb38c08039ad32b82409dfcafdebec9ec8ce2cf227a9e5f8ecb9acfd8027dac8c17f91e77e38e23f57d11b89b59f77c9ac07bf8f40212cf110ee88f90ad170027800acb1cb5f41b5fb2f27c070d8000acf7f96ed127b310c21f9558d56f,
  0x1de8de7f57213cfed75d5fd22d82d5cf63d74d59d36f62f81f61c90f97a98f6ef6f246d812b8f6df55cc0f79f6bf6ac15e34ddae23decf05b4a465cf1eb3003038ad4a3cbb2f73ccbf2fccaf2ef06f2de21f2ced0e0eecff800004553c2f31f30,
  0x1efff5bbefe0300027ccc5008175ad782e27a00acf7f96b78dd1e6db63b62b61f9827ff64c3ccd0c9fc9e38ec9b37630e27c247070141ad63d3d2cbcebeec1db743564f9b62b63b61d44f92ad3d80cf5038ad4e5bad1ed706cac2d71f79d64b92,
  0x133d32332b32132227a00af96002f2031d2925594ddf8ead6ed9b6acc0f38cbcbf3bf2bf1b49cdcbd3f83bd2bb4df4bb8dead86d42d85de9d84b45f99d83bafbaeb97d10b40bace32eb6ba9b8cd06b98dd7e65cf7f98dd6c9cf68e8af66f65f97,
  0x1345b7bb9ff9ef9d35d5125652bb329a9832aadb324ad9dcbb9b2b3d4ece9f9a00327badc34eb79392f9cf9b35f51bf39dcb2b327bd4ef9a32aadb333b7db9e5c86244c51db359500ec20003c12b327bd4ef9a324ad9a07210a67e5c52544d327,
  0x1276d8b2e858955b5855492736f34840f94800e7b5fb2f38037cc3a278cc516fadf1271709bfdf748f58848d57f7876b5592329590320071533d10b98000d8addc17417206b279ade33bbf3278d896f82756f72736f649213ab5ff5ac3acc5f9f,
  0x1bd0bb83833a738139cbb737d386deabb6bb5d86d42bb1d85d84bb0f99dbdd83baf5bf5f65bd5edb435b95dbbaeb42badb97d10b40e12e33e32eb6e11b8fba9b8edd8d06b98dd7c7df98dd6f7cf68e8af66f65f9732cf81f6127cc9006bae02fb,
  0x1df5bd0fa2d85d84d83fa1b40de8fa0dd7f98b89dccf7bd00c97c7af5bf97000c9027cae130458b564276d8b6f52736f4486103170d8cadf279adef9f27badc002f2031d2925594ddf8ead6175ad7ed9b6adeb984b49cdcbb2df5bb3bd1bb4bb9,
  0x1ddf352350f8fb38b6b005ae3a0b31b1073190fe3150ece5ba2331f119d15f3248756548555c48154abd5bd8d14176a17b67b5ef67f6516f0d5f5bbd6bd747d538000cd4be838438238037e37c37a37817800806dae20d516ea1747d538e08ae0,
  0x1de6de5ee5e91f0ac52e8af66c97c7af5bc69070ae9347b7bb9ff9ef9dd02eb0d8735cae86245c93dd38d5905953354c51db0003c1eb0d87358ae7a233212a03272b5dca56350ace4f5631f299f7455b4e6f72d44f70f924ddcf6d1100042135a,
  0x137d386dea37b37be5adeb984b49bb15c15ffbafb455bf5f65bd5ed5bb5e45b95dbbae5b75d2e11ba9cdcc9cc7bca9d4227cae1bd1bd2bb7bb3bd3bb6bb9fa2bb5bd0b35d86f99d84fa3d85b42b44fa1badd83b96b970a0d8dad5b91deededde7,
  0x148e58dbd2bb3b35d84bb0b96b40b95e40dedee5decddba77c52d00f27c97d4bf26070ae9000d8ef9c3935abf9b59b35035f51bf3932ba98d28d48bf6358ae7005ae3d66ed9caf35cae8e9fae2d06b67b6abb2c0ebb8bb43833a738139c37f391,
  0x107a44f4c255227d31643741b021415012c04c8610d05010b04fc0142d489c7dd66d51caffa935234a344247b3810603735daed4095d0648b393955b4ba8e57cedfa8fa7e557536c8b92628fa6fa5fa4ce1d87360aeb0d047a5331769d517912c,
  0x15d064827daebe57361524d93fabbd1bd3b5fdccc7db39e8abb7bb9bb5ca5d51cedfa8fa7c97f99b43d85b44badfaaddadeeb41e2cb8d628fa6fa5fa4d4ebe6f9a32aaee06313ab5d0974574e64494a755a29954c26831e45b31041c42303513f,
  0x1ca0ba8de20394a0c7dbb7bb3d86b3dcedfa8fa7c9754a261d51fa3d85b97ddadeededde7dd9dd8e8ffb0faffaed7bd4fd8703caef6fb27600ab74fadbdbb79392f9cf9b35f51be80e7eb9ff9ef9d35daedf39f9fc9afac0715bbcae4985b3c75,
  0x135d5125652bbec255227dcbede1329489325477316437d4342c04d42804341b02032246d42703ecab10d05510b054109053f9f0715bb42f492faccae4985b3c755d064832aaee389d9561109f64327daebe57361524fb1bd3e82cc0c78c53b39,
  0x1fb22b30a406a27caf40d516ea1747d538bd4dccc9af5afb217606a070af3ad0d96d8eb2f27c177af2a1fdbf143750fa934203daf000afadbdbb79392f9cb82f9b35f51ab7d4630beb9e5c898a13ab5107ae80e7eb9ff9e35950044f4c2ba3f9d,
  0x135234a34634432c240e71af7c2852fd96fb4176af51799a527caf4b7730ed90fa4d50fb23763422b30a406aaf6af3b9ab5e3c4d99d98fb3fa6fa5fa4d50fb22b31780a406a176af59d5179746070af3b5e177af23c4d99d98fb3fa6fa5fa4d50,
  0x1bde35cae8360aebbb7b42b44bad06aaf6d92bd2bd3fa2bd0b35da003daf0c53c78b39ba8dffbb3d86b3db3ec7dcedfa8fa7c97d84fa3d85fa1d83b96b97c981a3d9ffb6d9ed9dc50e2fd9cfb3fa6fa5fa4d9b177af8984fb5de2d93ca0b4a361,
  0x1e8ffb0faffaeb2fdb9db827c1760a006b070afae70e6fe6e9d7247aef06aaf6bd0fa2d83bd2d84bd3d85fa1177af8b3503daf0c53b39e1ad86b3db3eceafb9f75c97b96b97c96e2dec6dd8dd7e4bfb8fb7da1e70b4ee6e9d7247af7bb6bb9bb5,
  0x10a471fafc364d105b299a1af755b980a49d5179746070afab5eb39bc0e3fe8ffb0faffaeb2fdb9db81760a006b27cafba02c7dfbbf7a32c35727a00afbaea3f51e95caeb79f47f3ec75e07f1ee05f53dc0e58c7fd10b98dc8b39c9ab92e12e3f,
  0x1b7afb5d93ca0c9d1ab205facd92fbce9559c35a71fafc03d9adf3ef6cdded64e05f53dc0e58c7fd10b3927cafbb98ceacecf75f27de2cebda1c97b92e12e33e323abda3e2efa6fa5fa4d4f06b178afd9f0e45e50e4fe4ee4de46623fa5fa4361,
  0x14032a94022a74015d14072b074db373619f31af7552b2982da4db6d8dafe177751c76070a14ba8da17536c7e4cdd7e4bfb8fb7fbd49b32c205c781aa9d2c7dc7671fafcba8d650a5627c97d64f85f42e4bfb8fb717909fafeabcbefbedf03b7f,
  0x120835a1e63561d03541c5b3703d754de2c97c614c662f4c261d4c0614b57f78e32b8cb3fe4bfb8fb7fc1009fc0fbfb4f142a20b4a34303c246b025095632b4fbeb50b59b55ca0b4a36035b326e71b010d347b5343763645b299a2afda54042ab,
  0x1ba8de2c27fc3da1fbdfc1d51f78e32eb63abfb3fa6fa5fa4d4e070b05bdd5b306d52fda6fb430ed90fa439537632cbdc177b04004c85c9542546542746e32029f3222a655c4ee55e4f7fbe10d04b10b04ab50fc2c7dca0326b01d51246b02361,
  0x1dede17dd7e4bfb8fb7be6b079d51777513c4d99d98fb3fa6fa5fa42b3cbb0a4fc41d13564f9d19cccd2cf03b63b61b62d44ce3cf5455ad3e08afd177b04b355b35be4ae1633424a0c18ca003d9ad54a261d9ad93c75d65d92c52dccc74d64c78,
  0x1c75fc4c52b5ee6cde2c97c74d64ea8da1fbdfc1b92e12dedeb60a3c4afa6fa5fa4da76e823e009b4dfbfb4f000ba6143b082b8caf2409dfdebad3e08afdf8ecb9b05c07fc4f79c17f91c52dccb50d64c15e34ba8de2c27c97da1fbdfc1ddadee,
  0x1dddc53d01c9ac7d37652fb5e0a5627bc4b59fc5fb4da0ca1c07bf8bc2da7edddeededefadd8e8ffb0faffaef40be017714206db6b09fb0a9dfbdedeba57357ac7e085b3da6da0176b0732dda9da8cfdafcf6bcdcb50143b08247b05d65d52e77,
  0x1b8de4cdd7e4bfb8fc8fc727d246ba1c120a5b0cb532c82432c72412c623f2c5000248246568b0bbbc79613b79510ccff03a424464bbb321a7410b040ba0bd61730ce1710cd10703e42646dcb8d14ca8fc6bd7eaadf5e37e36df1e35b3e4af5be,
  0x1b0ad64ea8c53d010a5b0c0a15c02ad35f2ab35e2a935dddd37652ffb4fabc9ac7dde2fc5da0bf8da7eefe12e33e32de5e4cdd7e4bfb8fc855b2b3be0177ba406db0d001b5be4735a59d5b7eafc62568b0bb50b34db7b4fde2c61da4b57fc9dda,
  0x1b97b40d01dc02af3612ad4042ab4032a94022a7401e58c7ffca37752d3955b3e9fb0dda6d92fbc57f2d2b77fc5da0343a20bf8fc9ddae18b8fde5e4cdd7e4bfb8fc855b2b3be0177ba4b0ea3cf11fc6eaadf5e37e36df1e35c181ab205bc4037,
  0x1b47d1a355681fa36249ecfcbd01b40da7edde183b3c4ffcce2efa6fa5fa434332c09e0a4b11c285b806b5abf24ea9dda628fa6fa5fa459c59a4982b3bdc09fb10205d6409eb305bf4ae161b923abfb3fa6fa5fa432c0a4fcb007b47d1ab3efa3,
  0x133e58f31a35f52235b5103534ec4620c1f72f70c06e5513b73b13d73c13f73d342af036152bda603cb0ed9255a297c78b6eb50c7db77dc2fc5da0bf8da7edddeefa0e4cdd7e4bfb8fc8d3024224017714223eb129e9ba82b372ab56c6203b4f3,
  0x1deededde7de5e4cdd7e4bfb8fc8142cd8fd39e90a5982b2fdaac7904aca6ca510d037fc2fd2faa42345c32613cfd1fd031e11849259de3dfcf48a579e0857538e1e83861bcc66fcee48db7da4fcdc604c662f4be60bdb6b1109fb1059b350597,
  0x1fd3f23c981adfd6f7ff7ef7ddabc4ee9ce9be72fd5fd4c25bbe177b18a02fbbc7d32c157c98176a91bdbefce35b3e4af5beddd3769fd4985b8e085b4e55bc7fc41799fe342af02b140736152bbfbc75c53daadccb50bc4e8ad01ea9bc2fc9dda,
  0x1f7ff7ef7ddafdaec4ee9ce9be72fd5fd4c25bbe1aab1903e106c7977fe8442646d10d79513ab516e213d6e0d14240b0abd7cc0cbcf11fc6eaabd3e56df3f54e54bd4bc606b5b3fcbda6d92c75c53c78da0c9adaab77ca1c07bc4c7dba8de2c74,
  0x1b19568b0b1abb1ab4fd64fd3fd7b50ba8de2b92b3fe4bfb8fc8db0cd8b1ba02fbbc7d32cb0f0a575371f6c9fa94cd1abb1aa02c7dfbbf7a32c35727a9debbdcaee9fa91177b18bdbefce35bfbc75c53c9adaadccbc4ba8c74fd3bfaf231adfd6,
  0x1cdfbc7c9afcee4ab3be49e48db7dccda4fcdc60e41e8a0a4b1cda7edde23fd9fd8e9be72fd5fd4ba4b1d18a1a6007b3eb43d1abb0b970a0d8db1bc53daaba8d01da7edde183b3e2fd9cfd8e9be72fd5fd4c25b1c525cc0e479d2c76178b06070,
  0x1b1fb122436e62416e523f6e4cdfc9ae4ae49e48db7da4c60e41daadcc0a4b1cba8fc9e12eade4cdd7e4bfb8fc8db0141b1ebbc79613f79713b795b65ca5efdca6faa428476fd2fd0325134fd1fcfe3ee3de0852d57f2d2343a20ca1c07c7dc98,
  0x179713b795b65ca5efdca6faa428476fd2fd0325134fd1fcfe3ee3de0856c58d3113514e3ca73841b14bc602141b1e03cb1dc7dc98cdfbc7c9afcee4ab3be49e48db7da4fcd4c9db2db1b31b1cdcce8afc9e12f8d3adfdae2efa6fa5fa4db0752,
  0x138c27d24717703c06db22b5d73e13f73d13d73c13b73b2452c82432c72412c623f2c5d93fabfdb246b1fb59db3fa914203db219f30a49eee50e4fe4ee4de44e3ae392b16cc27d6c81796c771ee3bda7eddb8d0a3c4afa6fa5fa4db379613cb51,
  0x14c0614bc7fddc62c7db34db7d51b57b5ee6cfdceefe12e33e32dd8e8ffb0faffaed7bc5503c0a5b2359d59733e49313c35bb0132748042a04bb65ca5efdca6faa428476fd2fd036135a325134fd1fcf59d5b7e3ee3dfdbdb3fa939439239038f,
  0x16a3361524debdb4693357687355681d93fabfdbca0de2db3d8ed7b03cfde12a32346ec87e6142546532012110d04b10b04afc232613c48e58648c57d492598e9fb22cdfeaffcec6638e1e8c6538a1d23881c7c63c61fcdc604c662fc5f4c261d,
  0x127d1aa142178b26324354a3cca8cb8cb7cddcb6fb536035959c5b8e085b3da6df5e37e36df1e35f1fe7fc46d01c530a5b23c9ad96da0d93fabfdbfde246b1f03db21daa06fc3cd74e51db5fd6f7ff7ef7ddabfcce2efa6fa5fa41aa142177b25,
  0x1bee356a41dd1b81e01b7efb5360359facb7cdfdb79caee9fa91bdbbfbddec75bfae93fc4df5e37e36df1e35bc4e7fc46d01c530a5b23177b25d93fabfdbfde246b1f03db21daa27ff64c3cd74e51db5fd6f7ff7ef7ddafdaefcce2efa6fa5fa4,
  0x1fc23222a632029f326b0155e4f755c4ee35a13e35612c354123fbe49259f48e58d48c5843619d2bd3e56c76bcfe36b3dbcbe544af15fbc6c7dbc4d51070a14bc2daaf05fdcedde33e323adfdae2efa6fa5fa4465247cad1a417903c09fb27a22,
  0x1fddc62fdfda4b571a5b29ba8fdcedd3adfdae2efa6fa5fa40a5b2aa6cb3d4af15dbc0b8e3abfb3fa6fa5fa41a5b29007fdfdb69ec09fb27fdeda7edd3adfdae2efa6fa5fa4465247cad17903c1a4b28004c95c8510d04b10b04a42746e425465,
  0x1d16b2cdb43e73573d13553c6c18bcfe36d9abcbe54360407bc62b0734bc427db26ef6179b28c46d93fcbd92fbcb50d51ca0fdec530a5b2a1a5b29daaba8de2db3fc9ddae33e323adcd2e2efa6fa5fa4e71b2b6ec246b0803d750142b26bc7c9a,
  0x1750142b2103cb2b246b2cfa9b2eb1f143b08db3
]

def certLeftp4 : ℕ := 0xb33b24c64da7d51da3d9cc4bb5edacd8fba6b1748814614f5ad1ff642cd2b0fb94c96b4ab3acb6c98b06c97480b03b4db4bb5aaffc7d49bb72cebd8eda2d6cd9a0d1c4a378d92c67d94b64b7e357c78491d91cebceaca3d90b66bb03705c9b8dadd6361f163f1fc037611d80ad5cf8c10b3f6c0455d52005212d7ebaabfbbfac99becc38b9fbfab92008bb3333cfac1ed6dd6bd69c9cba86c6d65bacd06ceccee4f8bb40b3ce40972c2d48bf6bfbc16d64c9ac7cba8d00c97d21d5ad57d54cdcc52c9ed52b3fd4bd50bd3bcfb3f2a751bbcbc27b7eb80d10b78c53d03d46bd1d41d42b79b7bb98d45d2fd00b3fcb42b3cabb7cd26cced03c962c2320393be9356c9ab491223bc2b3cc3cc7d23b74a923be461c7aba8c68a06bfbd01ccfa8e44ebc4c74b8e469c86c75bc2c99bf8d1ccb5a2212ba3eca8cddcb2c27b8ed0177fb7746fd19ccc59bba7d07b74c96d00c7bca9d03045bcdb92b8ecc7d0ec75c74b4124abc4b9ebfbbc1b9211f23c461241d01110cb3d06c99b8ac7bc04b7dbf0d075cdb47b91c52b67d00a66ce0ca4ccdc9ab52cf9cf7b74c11c0dc0944dcdcc9c4dfbb8cf3bfab90c52c80a5a2ada24c27b49b91c53b8acdbba8c7cc7bca9baacecceacb04de312ce120ac5fb8dc7cc7acb7bfac27cdbc9cc80cd9b7eb79b3fc9ac28cd3b43c4bcd1b80b89b9eba8c99b81bebbc1b90c9ab5eb8ac99b74cb2cb3b59c99bbe09bba34f076acb2b77328becbc2bebcac24e482c681fa1efbc3c7d48123f46aca2247b4cb4e142a17ba80d0bdfb921e5b45c7ac7dc8cc8bc8ac85c83a0724bc7ba06c7ec7cc68364207bd1359bc9c74b52c6b6ca6c96c66c5b8bc6ac65c63b343616c46c3529c64c62b57bc0b8c5925a46a8c5d6814f3b91bcfbcdbc6bc2bbfb41b8bb89c4ec4abacb8f64f532b82b7ab7bb7dbfbb91bbfb78beec28bc5bc4c15bf9bc2b4f32dbabbaac19bffc16bc3bc0c13c07b4ac0f2b2bbcc03c00bd7bddb9fb9ebf9bc1bedb7fb80b82ba7b7ab7bb7dbeabe8580bda11dbd6bd2bd0bcebccbcabc8bc1bacbabb89bba184bb0babb90b8fb8db3fba8ba74f82a5354b9e365b75395b91b8eb8cb3fb5fb87b859d2117b72b81b7eb7cb79b773c74efb66b5e05f05e05d05cb5ab5930e99a4a3b46b44b426ba7ba2ac2a6b32b311ad35bb204c54ae1423bb3af1a33c83afb1643010fb091572ad7531b11adaf9af23c63bf3bb3ab0a15243c03ab0a37515c54132c949b000008413aea09f16f2753882775ce06b16362c61a608464241ad035014148c174247106ab759a4965981791450a510dab44c83c83c63c43c33c03bf3bd3b96282bb2076434946283601797bb17b4642b271f7870a575332c30f1ac0004901db6c438e1761ad38d2b5aa69df09f2ad108aa0a9f0a52a7a0ca98a973430073855c14bc42075310f0a500746a00856e1a9004246133045a4058948e1740080004600391aca7f58017b06f14317003c00833547c1cd61838a48d24613d12b5c038444e52c005a772a0177120170a743501aca6e32c000a6d3c5a6ca6b10910f71f10b10d30f6fa6f96fb292a575fd3b231014257f21071f71e72172272010c039a5838832409ea2a56f1ada559f2a5458a52b5261ac14509f34e34570138a0071b17bb75300827ba123d362a3e95c80393c827a06b1c260f20ba400010050a54f9a3c17814e24733f58159c6ff6fd7006fe70109f5125b41aa142004a2fa2ea2ba2a04e052a2162330ea1e6ec71f000a1ca18386a146c06c56cba1003f4604690031cf0086cf00730f00010710a00871e03f00403924123c32040c003a040056ac6a8412a0310ba021797064096445ce4c84c409e03924914503b75364d0089fc9f41f41de75516400764b6396277536ae68f6796616566516221aa17817172a9e90a43b33af3ad1af1b10a36282b27bb7879ec6b462161f61d61b00062227f06f78700027a09f06c59a33f0092a54fa17127717349659a59849459449006a06d0031760a427d09f9e610d1294f04de1d11c64fa4f12430011fc1f163a67166b03c10c10b56e3b25fd1e71b050c4df06d9e20050ab0b80be4ff51151a9df1731711753fe63b6326ce09f50035732459a58857f34713b1291201425a138e38a38624614203c2b229e50c4f12400379db06b06e9da13a12759b5895805770023e93d33c83bd62a61860f6061e31cd1c21b77340071ec1d763161f62069a68e0709d813d6e30391bb1b018f17916e1c61d11e762b6195fe5da5c86956896786606c16b12461a203c0a323f1429d63f33dd5c809e3c19d51759d45bf5c06444097356a56a067d66565a6556506be6bd6c27057047037020a400a33113134214a34a59058f5a25aa5ab0026b739117600616e9bf0a29bc9bb00909b0050379b60080006ad0000049b481a81881927d6b96b81410015255266b21ab5c36ae52956924598f13f98d6b36ea6e96e86eb75298c1b718a1736106075e35d16830036a71615c31ae7292a898814216200736515f15e15d0a40a1786
def certRightp4 : ℕ := 0xb34625b3bdb3c7dd9c3adda3daadadd90b6603d42c32932b4973934cbc4e1abb95da7b642acbf4d96071c7d42b0a5b4cb4ecc0179c78431cf7cecd94b64d6dc1847ad97c9bd93b3fc6ad8eb7227bd9242e008ceececcd1ca2d8fb433795b5b901735cc4c9d884cbd875c5c9a09fcf9c11b9071ece3c16c12247454bbfc07b49c7bb7f09fc16d64bc2c38bb2324d72c0bd6ed6cd6ab5ec5271fcdcb92ba7cebced55fbb345ed4445632ad66cafd65c17d52c7dc52c7cba7c7bd5ed5bd58d55b41c9c71fb9ecdcc68000b9fbf9baa323566bcdbc1d42b7fb81b98b8ed45d40bf1b68b72d10b7ab7cc68cd9b59bbfcb2b4ad26bebd2727cd40d01567279c88beabe8cb1b773213be3b8d19cccd2cbed1763c2320d03b5ec7a326c75bc200016fc7ec75b9ebaa322c87d0ebf9d06c9abf0cb235748e328cb8cb6cb5d01b90bc113bb89325ccbcca38eba8d16beec27c7cca4c7ac6810bbd1c27b41cc3c9abc4bc2bbf52ed0ec75b9fc74c96173211529211c27488cb4ba8d00b8cd00c03b7bd082465cfb48c96b3fc99c7b246c27b49b3fcdbb5e00acf8b72c21c0ec0b31cc52b525594decf4b9ebabb8dce806c56132bcaace0ca4b8dcdcccdc9cc97cdecc1b90cedcebce945558c2b3395c60bbfc99c7bcddc74bc2b3fb77039cbab74b81b41b7806a1c4b44cd2c4a345c9abc4b49b59becb7abf9bbfb3fb89b8bba8b83cb4cb5ba8ba7c8a13bcbe459109cb3b5f356b80c74b7bcad20d530ca932a328c15c9942c20d52bca303c009b4db4b06db7747b038b57327bb0c68b67c8d10810ec86c8421152ec7c10b002c7dc7b5b34cdbd259dbcabc4b77c6c2af1ab27b177b8cc67c66c64c62b5a247143360c65c63c5fb92bbf4914950066c0625354bc2bd1bcebc9bc3bacbabc53c52c4fc4bb91b90627376becb81b79bebb7cbc1bc0b3fbefc29bfbb9ebfabc3bc1ba8592bc0b41244c18bfbbfab91c14ba7bf8c1056213ec04c01bd806cbfbbd3bfabcfbeeb7ebecb81b4fb79bebb7c393be906d00616fbd7bd3bd1bcfbcdbcbbc9bc2bc0bbfb3f036349bb1bacb41baab8eb8bb89b5945b55e356b9f5b217ab94b92b8fb8db8ab89b88b8617948ab74b82b7fb7db7ab5e00055d413b5fb5d13f13d13bb5bb4f32d0a5446b47b45b437bb0002aeb3ab334aeb20a3c75363962724668367db09a106832b249ba021ad4997221ab6500000a127ca106956896551ad03769a68e6500713c830e56932daea413aea00800300600a38a00a3fe0a13435cb5c75c36b89df1771b0a2a1291200000390381315ab5aa6ac6c16b1a0310b63a61f6a56a069a69568e6896836783283604cc5aa52b6a7526a146b96b7a189e96a86b24126cba039fcaa65a135871f7861ad24738e5621ac24610b32403f38b17745a55e36000306da6ba2156e3b25fd6c1a6e6c06a8a6b32206d38400744e2b332442921038a13b12903c0023204241ae4c03886c26b86b71ac16e0393583261a94c33d30000003273235fd3b231c37700807155c00617517248c35e2404209fca030a10001a50a50046ad6ac412a40a2e27527327755827d4bd5c058c1ad3880002a92a72ad2af2ab10e0701773c859045814038427d0a11761ac59303d3600003280a432a32817738e1aa6556a76c11ac00a0a55c64c75ca61f03c5c42b30701a94c100810b03613e14145b03917a32aa1e35b59159727727327927527b10a56459c1ae1781061ab10d3574541091073439f464d1411436c06c424646438a17975371f7531a310942542700032307020b6a84129fc00410c20e00042610810752a52832230f0081af00010f71f00732c0044306a727b3945d064363b63161f5256c16b36b26b162300030f7bb39138d0713761ae4cd4c94c56b203a62b62161f61d61b00027a1aa0061af2b217667d66565a65572a6be6bd6a79e96c209e06e68f6796616566516246c26b96b76ce27c17607038e59624224555f3421423311315aa5ab5a25a159058f00209e1aa1422b31ad3571731753543504c24c035635400903835e35c4ca3b73b506d17116f4893855c14c64bc35a35009f23f14013f13d13b45c46046203700613a1273925ce5cc78714256033f35559759359135c49248e48c17149439138d38827a17607024324556355d24600124100207016f17317149348f48d48b06c38f38b3893875cb5c75c55c34c64c24c04be27c1a81a51a74c84c45c83c43c009f35800513f00135335134b34734535535735b4c74c34bd4b54b13c33bf3b93b178703b7521aa14213d00924024239038c6326203c507100647b4af5b309f5d12b23c83c63bb3b33af3ad3ab1b10a37bb2792772752731aa27c27717327516f27359449059849659a06a06f3931781741702790a41a324124445813a03c2412100042139b410c41317316f17100a27f17b00503c0370391450074ae75303b00000956800546424924324123f2450001431a91a71a54c14bf4b74b33bd0a06281ab0a51b02b12aa2b21443421ac3771a91a71a55c3003000

def expandp4 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 2863 then sym :: acc else
      let shift := 12 * (sym - 2863)
      let a := (certLeftp4 >>> shift) &&& 4095
      let b := (certRightp4 >>> shift) &&& 4095
      expandp4 steps a (expandp4 steps b acc)

def unpackp4 : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | steps + 1, w, acc =>
    if w = 1 then acc
    else expandp4 2 (w &&& 4095) (unpackp4 steps (w >>> 12) acc)

def certTokensp4 : List ℕ :=
  List.foldr (unpackp4 64) [] packedp4

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsatp4 : ¬ FormulaSat formulap4 :=
  check_sound formulap4 ((List.range formulap4.length).map Nat.succ) certTokensp4 (by decide +kernel)

theorem lowerp4 : ∀ s, HasCircuitSize 4 fp4 s → 5 ≤ s :=
  size_of_unsat2 4 4 fp4 rowsp4 rowBoundp4 unsatp4

def fp3 (x : Fin 5 → Bool) : Bool := (4006084608 : ℕ).testBit (tableIndex x)

def permp3 : Fin 5 → Fin 5 := ![0, 1, 4, 2, 3]

def permutedp3 (x : Fin 5 → Bool) : Bool := fp3 (x ∘ permp3)

theorem depp3 : ∃ x : Fin 5 → Bool,
    permutedp3 (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ permutedp3 x :=
  ⟨wordInput 10, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp3_false : (fun y : Fin 4 → Bool => permutedp3 (Fin.snoc y false)) = fp4 := by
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
      permutedp3 (Fin.snoc y false) ≠ permutedp3 (Fin.snoc y' false) :=
    ⟨wordInput 11, wordInput 0, by decide +kernel⟩
  have reduced := gate_elim 4 permutedp3 false 4
    depp3 nonconstant rotated
  rw [eqp3_false] at reduced
  have := lowerp4 4 reduced
  omega

def fp6 (x : Fin 4 → Bool) : Bool := (60608 : ℕ).testBit (tableIndex x)

def rowsp6 : List ℕ := [0, 3, 5, 6, 9, 10, 12, 13, 15]

theorem rowBoundp6 : ∀ r ∈ rowsp6, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp6] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap6 : List (List ℕ) := enc2 4 3 (rowFun 4 fp6) rowsp6

def packedp6 : List ℕ := [
  0x1b58a814c28d1f80e9aa446078418021030724041c0ff06e3f41b5e36ab1110b6633a8db833b5506c0015328d0740e07ec4301a348018d101833c058cd01432c04800bc202101ab5402bd8ffaf5001778fe1fa3f07d8365e0,
  0x1bd179c824446a91187ec4353225d508a954e2ed4607b726921cda5a7429b01db1470c8b3325f0bdf2faf72b739f7b6f62bc0001b49cc4700f7aef55e9bd179c820042021347f84c6c27c88185c6d2813319d4bcd796f2000,
  0x156130544cb950b2dd404b54f72cd3d000bf2018cc8c932e320ca8c7326319f5188bf0025898033069683cdf700ea9ebdababec4d46013317e4c45f12f17ae191613988ee953aadc5437befadf4cca1b6ef44a00f7aef55e9,
  0x1cdd9b75366bcd581f03669bde1b7346664b61a6270a473494b33a3a720226f8e020db7f6fe666c0224300667462e303f5f058b7fafedfcccd7e93c4bc4eca30ed4bb4ee0e1554bf4f2af915a5a3120195257a56d6b15b86a,
  0x17d7143352dc543992f806dcf79eb3ce208764e002e1fd659d333c4e4b46249baba00ca92bd2a9334018cc8c932e320ca8c732631b35664be19cf396667d714169e7159b79480ad01feb38005ac2080eb0987a70e8a33866f,
  0x1c5faad50a992098b400e2c06e7a715b5e08c0e759aa152c0e880c5358e6600319758c655629935897df54e65c460d06800319e0cc668321960c5a09d301000003aa74f03073eaba7489b40198300a622fb67cd659d333c4e,
  0x13de0d3191fb6cd16083e31d66a794c9041fc0e8804590ab9c4295e5d5b78c800fe6cd16091630396480e491f86a83b31a1338eb3db7868d59aad522733880e87fc570ce3f0021030b8404268ff098dbd0db69412d84fbde5,
  0x1bf000cd83370498973f6654de9931a04ece212ef2eadbc64007f3618b87ddb0050074b6f185e7bd17a6f55e6b5baa94ca67c678c906e2c6d818b159008b23fe2be13c5ba1355aa4542a794ca732091680210309c3f425b60,
  0x154c5defb63bcf9acb3a3f71b1a1746e8cd17a2b44e73d119e4339998c20906700319a0b46582267870b1d623cfb8a7402754de99c01c601cc65803687d0c074cc8e766a6aa019bdc477df1b6a9cca9c9360cec6a05596998,
  0x1d21a374668bc0fa3f47673d119e433a738c618f388446da835af9e9cc67bdb0c5c20314c83e31d66a9150a992083f81d2968c45be33a5d549169cf0b04e46f71fc61496e604f26c35700873bfc1bb7e00199fc678fb1ee3c,
  0x1d66a915083a203190693f533265803687d0c0771a6437228e59a9aa8b052d4b462c84e6525c602baa7a2d0ff8aea94b7c674ba66630e13bf18b401c60c66e7858641c818fb1ee3c54c5defb63bcf9ac9cd252ce988f17df7,
  0x1cf391d0536d0c20d3191e06b40f81ceb354aa481d0ff8ce03f4300ec479f714e8019cca23311f3919188a43541c72f229fccc684ce3acf6de1a07f45920319309e2dd59aad50a9e5329b4822a48ca835b6062c898b315839,
  0x1392b48e3ad12011647fc6752650a2aa3071820d524654c063f1fc61496ca23339813c9b22f8cf05384f16b3b3798cefc0038c18fb20e40c7b8f153177beda574a693d249ce31e19ceae6929674d59aa735664d12b1748e88,
  0x100f7a2f4deabd779b56e49c9a01ef3deb2091608084638a3e87f83e397914fe3673f6d7cf49c71f708cf0b5b3c18fd4b94b52650b4aeaf8c293705e99d3179b56e07c0d80b4beaec939207fe30397914fe4233c39131662b,
  0x1d6918526ea67228eb35c4f4539334e62fbef8db54e6ad15a2734defc977d7575e1bc64007f0353931b01e8fc008d6cef9035a8405688ff59f0887de4fc9b92149942d2babf05e99d31796f26adc0f80b4beaec939396c9c8,
  0x1d43a70cde5cc4596f2d628cb39632be56cab952ff67bcf59e533a6f8da01b43e53332360cb8e1196089fb19f7fc6c71d652c6b8fb1a39248b9062d95373495d4cc598c65941d9db542809aac448624631fa8d273a8321e9f,
  0x1533165b34583931b327e48c9b93b1fe3bce19bf3766d8c29375366bd3073ef6ea3d459672c657cc197f2f65dca9a47396661fc0e88046e00c6646c1971c3a1dfb19f7fc6c743022c7594b1ae34d4190efb6b4d4ce451d609,
  0x1c7b16922b9312899e36e4173495e31965543190e4ad238ab4327e4ec90a94b7e3bce19bf3766dd4d9af4c6a4d5b9ab03e8fd1da5efaeaec9240637e453f472803e1339a46a18202c791892bb9b14c9be36e3e7249162d953,
  0x1d43a7356690d1ba3345e07d1fa3b4bdf5d5d78724c710458e86500319a0b59e1c2ca58d71a6407409a750643bedad35339147582750e9ccfb96f2d628cb396331661cad9572a5fecf79eb3cc684df1c08663039642e141f0,
  0x1bfb7f333473030cb8cf0ca0078f86682d7249159e1c28b654f292993e18d61490b19ecfce56462347248c4304058f23125773629b2026f8e0e8134c692eea9d09e4f38ab39b7868c9d937240fe8dc40637ea0d3fad352e99,
  0xc4420a0e9aa1db0751c546939d2babf05e9989e8a74c6adc0f9a6f786d
]

def certLeftp6 : ℕ := 0x6b0d55a9f4de9dd35a5b3f684d05a033f677ceb9b305de4c558a326642bed84b28623c2183b04e47c977e6f061ec3986b02626c0d80b12601be57c6f85eec718df1362fc498bb14e27c4b8831161fc2b7baf9e1dc378670be00c097f30a5e0c2383f06e0ac117eb02e03bff7eef9df1bc4b616bad25a2b29648d301201c9992f5aeb4564ac50060005825e0031ae35002894acc1d4698d073617801118278530b82ba250a99655fe6c1602bf196aa22fc5e8b60dc1c80756ca9e2b2010b75ec03a5b000a90c51898a55ed91c512e42d4b095029a24d32a644a6904358fd89e270b59462784ec3fa4c4be8ed19231532a393f13b97ca0e26a400d21b435cbe001132258005520155a2a3000a7549a884f377c1cdad5b6b696bad85b2abd572ad2080d62143b
def certRightp6 : ℕ := 0x6b1bd9aa34f69ad3792b42de6d07a073fe78ced833065e6bd98a704651c7778306e47c2383f0564cc0b7d31de1fc3b86eff636be37c312e20bf581f03603c7233317de4c4d88315628c4d89069de0c097f310e1ec3986b0c6160db854815f6c258430760bc13807016040cd7b991df206d1314ea99526a39442a954862a28c4d898a654728319800939b9f06871c828680da1ac000370ce01c890364ca9b53727453e9994c2a0400cd8ca99300634c028cf20a005571ccb5a0001d8356d2ad9521898a35ec048071a2aa225a5b3f24c4fd9fd3ee4d6343a08c51695a00438a4d4fe9fb3f27dc98b998cf1662ab8d5aeb4562c4a568b2499b920049fa252b38964beef8043364d89dcbe884b61692ca57ea8d57aad39a72ce29c739273c8383900000591939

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
    else expandp6 4 (w &&& 2047) (unpackp6 steps (w >>> 11) acc)

def certTokensp6 : List ℕ :=
  List.foldr (unpackp6 64) [] packedp6

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsatp6 : ¬ FormulaSat formulap6 :=
  check_sound formulap6 ((List.range formulap6.length).map Nat.succ) certTokensp6 (by decide +kernel)

theorem lowerp6 : ∀ s, HasCircuitSize 4 fp6 s → 4 ≤ s :=
  size_of_unsat2 4 3 fp6 rowsp6 rowBoundp6 unsatp6

def fp7 (x : Fin 4 → Bool) : Bool := (65216 : ℕ).testBit (tableIndex x)

def rowsp7 : List ℕ := [0, 3, 5, 6, 8, 9, 10, 12, 15]

theorem rowBoundp7 : ∀ r ∈ rowsp7, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp7] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap7 : List (List ℕ) := enc2 4 3 (rowFun 4 fp7) rowsp7

def packedp7 : List ℕ := [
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

def certLeftp7 : ℕ := 0x33966dcd399f33657caf94f27e4fc217870563ec118531ae32c2f7f711621be784b05e0fc1d7cf07611c1f82f04e07bf57d2ffdf1be57a2f3b988b4e489a9f90da0e4cd8d300f5ed682cf2c2540a6a4100401638c6d8d8005292406cc410ae80014c00962abf0d71884a08311827a25942464c0146ab48c00e6d6c5b55316801aaa550c8c00452002aded6d7b001138339fb510290518907241996513b0d68e918a834fc94d4906b8901a52009c126b2835cbebbe002231334589e55aaa42704042e05906aac157aae3971021e006
def certRightp7 : ℕ := 0x339e04cd59a31c5adcb1953295f4b5b8eb1fe09c7b7eeff633c3783b0fdfdbe979310d7bc2f2fb09107c217f705398c0d80f005ecbe77a41b2534a490638c6d8911495baaa552aa2272923f67f4fbc5a0cc4d8349350120d9cc3920004e14e8044d81a141a7e4f20ed332614ca9ac9b2938aa8016786b530abd570051a600c0019b00f11a2006d0696b557ab789d5ec0143c5944cc9892f4a49014928856ae45c6ac958b1816827e3f200833b96726a35442b454911aef80570cafc9dcbe000010818fd00273c8383900ec8c9c998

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

def fp5 (x : Fin 5 → Bool) : Bool := (4277727232 : ℕ).testBit (tableIndex x)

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
    · exact ⟨wordInput 6, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 6, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 4 permutedp5 s depp5 nonconstant rotated
  cases b
  · rw [eqp5_false] at reduced
    have := lowerp6 k reduced
    omega
  · rw [eqp5_true] at reduced
    have := lowerp7 k reduced
    omega

def fp2 (x : Fin 6 → Bool) : Bool := (18369897595163115520 : ℕ).testBit (tableIndex x)

def permp2 : Fin 6 → Fin 6 := ![0, 1, 5, 2, 3, 4]

def permutedp2 (x : Fin 6 → Bool) : Bool := fp2 (x ∘ permp2)

theorem depp2 : ∃ x : Fin 6 → Bool,
    permutedp2 (Function.update x (Fin.last 5) (!x (Fin.last 5))) ≠ permutedp2 x :=
  ⟨wordInput 12, by decide +kernel⟩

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
    · exact ⟨wordInput 19, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 12, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 5 permutedp2 s depp2 nonconstant rotated
  cases b
  · rw [eqp2_false] at reduced
    have := lowerp3 k reduced
    omega
  · rw [eqp2_true] at reduced
    have := lowerp5 k reduced
    omega

def fp10 (x : Fin 4 → Bool) : Bool := (63616 : ℕ).testBit (tableIndex x)

def rowsp10 : List ℕ := [0, 3, 5, 6, 7, 9, 10, 11, 12, 15]

theorem rowBoundp10 : ∀ r ∈ rowsp10, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp10] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap10 : List (List ℕ) := enc2 4 3 (rowFun 4 fp10) rowsp10

def packedp10 : List ℕ := [
  0x1cc40e57b03540e002d62a2534a341d354918104830042060f88083d1fe0f07e83b000412f35e50783f41db544180daf2208206c7880b1b20ac8b30c1d21e0014d28dbc27264480d1a400c6880c19e02c6680a196024005e0,
  0x100e735925f3be57c48248a6a9230e4c8954631d4d8ac51821dceaa872aa341db5dbe17bef75edbd998c1caf6b5ac140006dbd4164800042061bdb1a2e1fe1b47e86c6d692482b24bd272c881c721c71486c1c41872644de8,
  0x1bdb2f95dcbb578968d993760601976d7a91f7aa5eabd982b4a5cace96eb165aac0966afc0006d51b242fe8de32e374ca8dc32636df51b20097f0d6a5a10a025ae13600ba2af85edbef996f55f6bea01d7866451a1b6bd48f,
  0x1c081b7035f45baaf89c06ac0a37ccd5fd1bc65c6e9951b864c6d800c097f46f1971ba6546e1931b6fa8d9603012d70019adbea01d7825a10b8089b005d157c2f55edbef9973428d921993002fd274016ffe8a0d6a52f85fe,
  0x1bcd82d51a9e536a594928c4d033c82496bcae207eb8739a4b707e0e8548b306e0cc178293460919e0d64a8391a000c6783819a0dc658366828180400000ebc0029b20066b52d0854f0359d22b2cd49933493600ba2afbdff,
  0x11cf885fa9c1c4187f0f61d53e61e322a58b29de2aa6ec391854966e5417bf36e6ccd798dce8c4bed7d5389ecc04ce41732c02a96cd6e00bc185f0b61519f25c026142061847e85ec27849b3a37c220daf2495bc7842fb601,
  0x1c3f87a2ca778aa9bb37285ce39c332e6172a2a436e2653ca6f37de14d12641fb5441c0e9925e9be57cce4b22be379f346174b44164c324bd3840e4b22be77caf8b5507e4124b6238b8a29ca8a94d2749fc8f2c4465585997,
  0x1bd99cf0a5ffc0584b392c85469b134a01c55824810fc0d40dc042929360b99c1ec19c00c69e295da01f141ad19a0c8658311a20819d1f5660747322734e29a4cd62700984f0a1030c23f42f611c24d9d1b836bc88b21592d,
  0x1cf39e33bdecce77ff016725aab21622a353c9a500e2ac1233b1d8379398e80ce39c718dd979cbc6d8d73b61d4ce2873ab914eae4d3f674cd49df1845a2eb160b662f5308954b21cc0ad802935e0978baf7e2dbda4000262c,
  0x148f83f0760dc19a064e630d019ff3f66cd179f739e7c4d126436e26c159bc6767b53d27c3c9060099e800104204401b6c9e0078fb1c637c7b8d73b63cceae3536674cd49ba2a16352526c818611fa179369356ce8de17a38,
  0x1732a433b64cceb88311a6815392f3a64a8b8a19ca285cd4a4a30187c61a033fe7ece3a2f3ee7320ac92d6e49c9189b12e47cf6a7e50003c7d8e31be3dc6b9d938142c698f32339e55d9172266e55519cd0aa549edb64f432,
  0x11c38f8cb8e7c438e728e50ce6fc4dd63d7ea70f1b25b365813325deaf5191362644c07f0fd1f83ec01650804c1f83b3d60dc18db127e8143ba0b27426240990e1bf41ce658031956139371c1931e98df1a9991eeff4ef646,
  0x194694340a4ac99199574352930c8a1e88934008000059438cdce2a54d12671e61dc8d9170e644cdca863299854727cfdb373face0fbb353f2cd94fca0cf39e343e86d0ba1332df5bc5a0f2966fcf633a51310c4434001995,
  0x11c38fb1ce5132e39f10bf13758f71b3f53878133226c4c8980cd0059480130760fcf583306b6c49fa050ec262419331061fc9792b27e6a4ed93b2a004bf925d9601519d28b3ce78d0f86b45e7dc2178af3689c2f9bc0429b,
  0x1c5b86b42e84ccb9cf3e689c2f8580445c94ec2326e5165a704c95fd1d065473673c16990cb0d019c00dfaca6394fd87632e03393728b2d382fd0738004cc990690d019c00ccbca500781c68b10af6bb728007c506cb11195,
  0x1c74c2468b0ecd2fc070e725884df2b61532b2a0070ca006ca4dc0cd612fc070994bfa3cb10bf594c65e528d1040fe0e93303a29a054b9451433e4b802000016522671438f30ee467269ff22e1cc898c32ae2f0cea1b3c66d,
  0x1beb9a7392d24c8658ca6471941a8018d09543ddfe9dcc4465e528d102264d83a67143919c9a7fc899b954e883eacec18b340458b6f6673bff8099400ece4b4132657cad85465ca93718f322e6e553a20fab3b062ca0070ca,
  0x11889c4f6b9214299a52c012003458799695632e54e69ce4b55692d059595f2b6154c92b2feb10326c34684aabeb80b15ad24c8653238ca0d5854cb4ab178e6d4d26e3cb9b954e883eaff87e33b064cd814622c42fd65364d,
  0x1ca596ce41c426e19ef083700a32e5785acb583f3d60cc1adb127de3cd0a3503de6000a9705104cb326b3aa681539d1ca285cd49d9c8658958656540cf92fa1d69adccdb8b70d670ccb7d73e689c2f85b0acad4ff9b95039d,
  0x1cff7bb16e8b72428731a663977daf332e0335ef24606be8b4962616c124007e06706e01466cb00084159190363e728039c722b8507e8428468530961e8aa9b1c608f4c06e59400ec278474166cbd993af5e62ca978996013,
  0x106e01466cb2621888cbb0f326c36fae0b32802068cb1418a3251c1d2237a4e492438a45211a14c3d1553638c11e980dc9cb63e0ed2b9c763adb03b102bca14614a2665003db0a25ca193311a992eb8bf25c5c50d16d3f605,
  0x1392474e291b84e8774164eca8cb0098cac752c969adcc5b81ef4659c9988325e4ad0f9b2f667dcf994b2de241a033af08050cf2ccbaa9844b16d3f3600a4e4850900960998e58fd6e4cb80ce02000b49652c4cb64df04867,
  0x1396c7c815e57103f5c39c923b84e13a1dc23a0b27654658054674b31a32c4ca8e1bd19671064cc9592f354b4c859fb3666bcc798741e52cb78933d8057e12d652646beb8771e602c39917220005a0b216213700a1a65a4af,
  0x1c419332564bcd52d301e100072b4e6ca3c4717253de620b263285f5d0fa1b38665c617db00e2faf7923035f470ca330b4b763e728039c923b96b09c2743b84731000b58730e31c42083f87e03a06ea5a5b31d38c01ce291b,
  0x1cb82a09a005266308988ca25e325ca285c638cb15ad559a4e89c1360cf2e1870d096665003639c438d9fa9c3c3ae453ac582d8a5a5b1c722a7148a6141fa10a11a14c2587a2aa6c71823d301ba33238ccb8e27e12d6f4659,
  0x18b29de2aa6e3fa60cfb9803fec13364615255e97fdac690804ad44f4cb7b501afebd97ff2a86b5299730065d26c199684bacbc2c49989526222c9788ac8987322e6e9704de5bdf7c0b9ff3f671d0b9ad00348bd778b44e5d,
  0x149cdb52b83a003964002a5c144181c0362093006d13a970e91590669757fb17687bdd2fa5dcbd57b9732e9369798a15e0065db2e95dd7a5ff6b1805de5d9305694b959d2dd62cb55812cd5f8009792fa5d9673f4020fc95d,
  0x1566e915964bc951714365fc5e1a532e0589c56b17687bdd7b70c2006919881caf697d2eef5df697aaf70165c26d2f30065d9849801d3246e41fef4df2be6725915f1bce002d62ab4f241660de50da3f4361030ec4043ab6b,
  0x8083eece8fcb3b3f6cf0feb3d3fecf900b3f406bfaefe6060a4e26106dc4d310039cd22272c881c921e71c871c521b0710603698179882cc15546a93c0d6c9988311c6c
]

def certLeftp10 : ℕ := 0xcd799b00653bdf86af6e18c0193f21e05c857faf1e02c838ff17e2ec5989f19e31c0f8af0d618c4986ef7619bd982301601bf57e2f5df4bcf78ef15ad0044d49c4b93980125726426e1a8011c24e6a6c099b44ea260019a1554a86bd86d19c2cd36a9106eb98040740e603cdc88f0103340a825044708ee8cd188aa5501b310cba966b3f5ae4debda5b934000e69042fa018729982d858c4c2760ceb2161afc5184dc0184309684d0e20e0dc1692322baf4a6c820695e2c8e49c92000c0d06c915f2b5ccc80310820c410815fabfd79000642c8191a685c0b455f2ec601234038015f12287f8355eebcc1c488
def certRightp10 : ℕ := 0xcef99f00b9fc857fb0ce2cc0587c1a62fc5d7bef5de207590318605bdb80f1a632beb802f7619c4a1a2ff61ac3019b03de2bf77e6f6323bd779ef1b000cc0140028c4024081a8983283383426419a000658098b2e40662a48cd19179b0326e9b5c6b99002b581c0ff1fa33594a610d400c678d1196cb59aa724e0e79ce0074b6b7165939000735789b300724500937534660c9aa252ea4d32b91004b256286b000804040ff202d6daf83b20240db5362000a8c830021a7245c3beb0095ec1c86dbbeb440300026a4cc9892f2776b4cdc8838e714e5b865a8b315fcbebbe4e4e603639ed540200120f6b41d323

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
    else expandp10 3 (w &&& 2047) (unpackp10 steps (w >>> 11) acc)

def certTokensp10 : List ℕ :=
  List.foldr (unpackp10 64) [] packedp10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsatp10 : ¬ FormulaSat formulap10 :=
  check_sound formulap10 ((List.range formulap10.length).map Nat.succ) certTokensp10 (by decide +kernel)

theorem lowerp10 : ∀ s, HasCircuitSize 4 fp10 s → 4 ≤ s :=
  size_of_unsat2 4 3 fp10 rowsp10 rowBoundp10 unsatp10

def fp11 (x : Fin 4 → Bool) : Bool := (64640 : ℕ).testBit (tableIndex x)

def reorderp11 : Fin 4 → Fin 4 := ![0, 2, 3, 1]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem sameTablep11 : (fun x : Fin 4 → Bool => fp11 (x ∘ reorderp11)) = fp6 := by
  funext x
  revert x
  decide +kernel

theorem lowerp11 (s : ℕ) (h : HasCircuitSize 4 fp11 s) : 4 ≤ s := by
  have renamed := Rename.relabel_size reorderp11 fp11 s h
  rw [sameTablep11] at renamed
  exact lowerp6 s renamed

def fp9 (x : Fin 5 → Bool) : Bool := (4292919296 : ℕ).testBit (tableIndex x)

def permp9 : Fin 5 → Fin 5 := ![4, 0, 1, 2, 3]

def permutedp9 (x : Fin 5 → Bool) : Bool := fp9 (x ∘ permp9)

theorem depp9 : ∃ x : Fin 5 → Bool,
    permutedp9 (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ permutedp9 x :=
  ⟨wordInput 10, by decide +kernel⟩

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
    · exact ⟨wordInput 7, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 4 permutedp9 s depp9 nonconstant rotated
  cases b
  · rw [eqp9_false] at reduced
    have := lowerp10 k reduced
    omega
  · rw [eqp9_true] at reduced
    have := lowerp11 k reduced
    omega

def fp13 (x : Fin 4 → Bool) : Bool := (63616 : ℕ).testBit (tableIndex x)

def rowsp13 : List ℕ := [0, 3, 5, 6, 7, 9, 10, 11, 12, 15]

theorem rowBoundp13 : ∀ r ∈ rowsp13, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp13] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap13 : List (List ℕ) := enc2 4 4 (rowFun 4 fp13) rowsp13

def packedp13 : List ℕ := [
  0x100c000a778398388378360008354c04bd8341ab72282f32e0392f245f07744c04600035b34883383283103f13b03e83003c82f32f5631b60392f3a7655018513f46914146c14347082c35b82b23f71517b82a21117c20d17a20b179000212829,
  0x184a8492ae27c27a2741aa84807016f72d00a84783f27748327548227348184627c27a07084500ab6517800683f17508717308617108516f08478743d83e00037627c17a17607172a291a7828ca7751683483c00f83b10f01010b00e10900d107,
  0x114106485b86286186000035485f85685e1ad3222c655f31ea7f85b85aa7e31755c1a685800052b529857247a7d833005733042830854853852851b3482c34230e84d55c27600a27955d2464bb84c1435be27347b83f1415a013d56713f583a7b,
  0x187f87e00985287d24146a82c24624423e03c87c00487b10b01d87a87987831919131b1985552fa557303a8413e73387587487387283814347482e87131c19e03d31287084aa8386d03b30786cb36868867b3523e10e86424773700586313d046,
  0x187086ca8784da8687182ea8388388203b322b37b3510e00803c73b00588c88b88a88988855418e88787e87c24773788687086d86ca8784da86871a85a83883882b3603b322867b3510e88123e73a83104688044d2f182e55018682c348142855,
  0x13aa1ad8aa03d14173f00514104113f05c13b05a13d05b83045531203c73b84d8a98a88a7a91a908a24c38a18a089f89e89da8f3bfb3ab3983ca8b884891871a7ba83b3888286788f88e88d83104685b44d2f185a55018555c1a113f46923e73a,
  0x18bb4468338ba1822468b918424318024518124117f23f17e00030e8b88b704013d03f13b03e8308a34afa8f8b68b5312a9273f8ab8b31ad8568aa8b205c13e8b105a13d05b0001448b08af89b3d98ae8ad4ae0e535932d3422ed8ac4470418ab,
  0x1a968c90af8c88c78c683fb658463853518c547f172006a9517948b17748627400a27774684583fa9482c27a27827213f07027c747480172006a9517948c177487a9482c27c17413f0702777461f48c18c08bf58d1eb8be3858bd8bc2eba932e6,
  0x1747845a9482c27c27813f07027a7570008388398d93210b68d88d78d616f0968d58d48d38d24853554903848c08bfa988d08cf17948f84683538d3883858ce35835007083427d75582f3250392fb8cd8a58cc8cba973b000045c4513c13b41ad,
  0x109f3d98728c9a9db3b871a8b8ad86fa9aa983432e68e68e582da998e38778e288d890b378e18e08df88103775a0028de06d3558dd4840988dc3808bd8db4811748da47e17147c8c284684816e2737580068c417948a17748517347e17147c272,
  0x13191db90558c369904903aa436427a72b4890ab8f5a98874a9584b8717539019008ff8feaa38fb8fa8f91788f88e08f727c75b8f637006b36448c0b44890ab8f5a9517948e17748927a75727d7558db35173b8bc8f48a8aa2b3e8f1b668e98e8,
  0x191035030d34c2fba9375a8e88c9aada8d874893aacb3fa838e582d877aaa8e488288d890b374558e18e090e90d75d0068d6aa990a9099088c2aa806d35684a90788227c75b86738f3858f934d1781728e08f717675c00487aaa7aa6aa531c1ec,
  0x18e286745532d8e192488113f75f3993942895d03ecb414980da47b0880003c93aa32d30e2b38aa07191f00487aaa7aa6aa531909b31b0a48d948535448735db4035691d9078c691c91b91a91991817675c8db917aaf915aaea973af9128c5911,
  0x1176a9607176108a83e8a392f92e92d8e992c92b92a38436b8e48bb4884558b38e18aa07183317976039e8e992192c92092b47b08a92a1789290994843598e88c9b4391f8c807075d8ba8b8a86ab7ab6b428e5a83ab482d88d882ab3b368e3877,
  0x190a909934385abb16e06b7670068d58d6aa993690a909aba37a93593438d93335734cab98bd27d76607785c14507c13b07693285593189b3e392293092138f3909204920cf47b0878f517976090f892b437bb4428c88bb4553c18b33858e117a,
  0x12b393b8550a409f03c83434c76a0028de06d35e8dd93a17276816f56727d7660717618e7abdb44abc06f37c82c54a45538f38d38a93937c35734c2b393813d90e1767690bd48f3798f58d78d4aa476793493337cab916e8bd1727680068d690c,
  0x148735db4034d91d9355841d48c6ac391c91827b94775e1767699179468f2915945944912943942910941940452054a7f88b862a9332e8c591693f8f48a9ac291393d874b45ac0895b428afabfb3fa768b871f430931abea8282c52b8fa32d30e,
  0x18748728c6aac91c91b91991a918ac7ac6a838e491120faa394e94d94c8fa34d2b393b85510e94b03900817776c378946945ac500048f3beac494935776b00494810b01d10902b4192988784272c5aa53230bf31509231b0a48d948f37848134b,
  0x144c0454580610003bc3b08e1abb16e09f06d03913b76e006aa98d690990a934385abb95625e38836f9555901f895495345806113a83106995235776b48e0bf3222c542602b951aa7950879858aa531909b8d9485354b403568e894f907ac8896,
  0x194494394294194045a9588b176e16f0964853558c095617776ca9332e8c58db91693f8f48a98e8ac291393d94fb46ab6ac9ab4ac6abc9318909110008fa34d2b393b85510e09f03c90d76f0068d79578d48d38f28f39449559429543482f2953,
  0x137c8d495a90484638f9338ce2788f895977276a34d76f07177083cab7abd88487313f75f893aac8afab4a838e582eabc882b3688d89086732d8e18b092488109f7717618b891f0004553c93c18b338532d30e8e117aa960717707689468f2945,
  0x196127d1ee58935458b35d960908874aab87184ba8388306d35eb3688203b31093a4840980008fa8f935027810e8f71737740ae17876db4077217b95b37c84638f9338ce35027817607017277300a27d48f84184417876895f95e95d27f95c95b,
  0x191696b96a96993113f75fa8735173b8a89468f3acc9178e8acba908f09688efaca9679664b996596489da8f771a86872b6b8af871a8ba768e5a83b4789088da99b3732d8e114092488114277500487aaa7aa6aa53191db90531c1ec96395d962,
  0x138596d96ca9683406d7780b68d38588f38758ef8388e98d992c8d292b8cf00083596e38596d96c8aa06d834350777009852247474851b3482c30e03c1437760008388398d93210b68d28d38c08bf8cf8c6919acd91a1767731737748bc071770,
  0x185895394187597383803730a8d997290a960aba77897114074014377683cb3a884893aac82e8c686fb3fb38918aceac397084652b83545b4543858e18df8338341777793d296f92338a37a0a13d3ac5941a9330a35077700083545b4543be96e,
  0x19679668eca9e92eb46b39874872aacacfaaba8324146d24346e23f46c852abc88297124546f20faa394e9788fa8e117614110e97797677b9755a116f5a01790aea948d682c35027c8f814148977a3c997492338836f0a13d39505901f8954943,
  0x11cd27b1ec90395a58c369aa436448977a27d7558f48f18ad35932698198097f10a97e03542a97d1ba56232f93f97cad077317377410702597a4252bb9798393211a655d3158858bc03931635173b8a89468f3acc9178e8acba908f09688efaca,
  0x19889879869858ca77b177779873872aadad3ad2ad18e586fa9aa9823f46c24146d24346e24546f85282d88da99b3845a06b9848678e114110e90e90d77d5b527a72b8f5a941715a11735a216f5a082c24784814107003927c77c00a277983982,
  0x191f8c807077d8ba4470411407758e588d1437768b8a86ac1898b42a83ab482da99b3886798a88f88e03c78000617b08c17908a17508717308617108516f08498917647b77f0c593617276daba37a946945ac527c77c9419738c503730aaaf350,
  0x198d33f46408285485385284e84f85085182c36132d14378289b3eb8ae4cd1474ae0e536133f34273046408214274103c780a86925ad4b4286fa9a82e71f98c98baa394e97898a88f88e5247810cf8f54933908c59168a991493db4147b77fb43,
  0x137630f2b3247ad58b009f03927c78872d16e0069611710a09039918492ae27c27a1aaab917417295938278703c83b10b03b10903a10703900010e99004114000514504413d03f13b03e13f04093298f14d20c98e14e21114f21315020b14c000,
  0x10a178f0068d79998d48d38f28f39449559429543482f295344c04545806113a8b705588c4533048a69985be99778784527b1c957f344ad772a9561ab1459168e5995914994ac1899ac08959932af4aa892990992891a98ad682e8e486898d82c,
  0x14471ae4bd8918469a48ca3ca92c4c01184bd10d1a8790b4bb4ab499a20007ba32c30f2b39a17919a01451a712d1a51371a31369958cc93ea9778f0003c999fad832c30f99a1ac8aa1a879000799ead91ab0e38ec8ea92e000ad830f99a1ac1a8,
  0x19290cfb4349338b489367aa434038f13f3851133760e64c73ea4bd3c69ac0714dd90fabd0a44b26289ab9aa9a995b9a845547b9a78489a608c17a92908717308617108516f0840008489a500b2af4b02ad4af2ab4ae2a94ad2a74ac2b14b12b5,
  0x1b4c9b99b89b79b60c593617276d93438d9b584806b79811135030da9207945f33135b13da932e6a7603d4dc3420e47539b49a07964c73ea90f892b4c7bb4429ac0a33a098f4bd3c68ab8b399a1429af4db99286e30e0e29aeadb4af0a51ab796,
  0x188c86388b453304862a919988cb9bf9be9bd9bc93a17278814177c85323f17e24117f24318024518127d1cb57f344aa479830e74297354a7430372e63420e49bb92f5b339c916ae28b2914ae1b4d9238908ae9baae0ad4a8dadab44adfade98f,
  0x1ade4880aa93a9b698f0009c584817314206a7a005d1407659c486c9c39c200035b3593511429c100392209f3bf921abd920a8b070002891adf06d3679c000048947a2b30a406a38479e00586388b13d06986295200035634c1448b003979c005,
  0x11739c77a126938a37a945ac594127c5a245a06b14000588b13f05588c8624533048a59738cb9c19c6a769be8cd93f8a98a68a38909bc9ba8f41a712d1a910d1a51371a3136998913ae693ea973b99bf9bdad736c38479eae0a9dac0ae5b4eadf,
  0x197e01741e2ae10b03610d01942b2dc41c2a500032731a31810e0097a845cae745b20b45a86f8498719ca19b24000924319c23f19a24719f00031d2482445587a331e55e1aba7f85b85a55c1a4000857a7d0379c91ee9c827c5a298482c58d178,
  0x1a9f9668eab46a8dac98bcb3f9d2a85abc9c698f38d37f96038936d8908dd48d0b393a9892b39381739d107006b3857ac03810e97e0351070340009d09cf00886f20f45f20d45e84921020a9ce4579cd10d45d10945893c84910a0089cc01b106,
  0x142100831c7ad98e15d20d15c5232abaecaebb500097a83191db35030c5587a3b4f90531c1ec32621071f44e96327d2129d491696b96a9699c9931a927a195d5893544840989c49c296296188558b35d85e8cd8a88a7917a918e88a49d3ae8967,
  0x152015800058c5615258652ae1aa176a7d10e9d003798e7af00588b88c88988a5541915561983182a131a2aba782cc3249d94bb27b1ed31c7ad86e42002041c01684958c56152c5255238652ae1aa176a7d8641077ae2b29790072b60052b39d8,
  0x115220c98e7af9ceb50870b4f03d31286c84958c561b353142ae1aa1761449dc8647b204685c880000a7d9db00588b88c88988a5541915561983182a231a2aaa782cc3249d94bb27b1ed31c7ad42002141e01c1089da7ae86e88252d17152215d,
  0x12af4aa8a98a29c03857ac9c6b4d8a48a78a58cd8a68a38a88909baad999e1a91189d38f08ed8ea8ec8ee8e99de9d207137438d37f38936d06a7a048d0b39afb67b4eaed98f9b68dd4880aa9b99b89b71737b383d2979dd41801110697e45951c,
  0x18f8a7d9d01060a40370092127b64f284c88c88a888887aef84934e24424023ea7d1090372467b500410d03210b0221090211070204292d34212b80087b258d36693c31c19e9e231518a8688539e1aee9db8708862431b19c486c86d9df9c2a87,
  0x1af14bd8b530b55919e2467b59e19c99bbaee9169468a892f8e8aa1aa296b9688f092d966a9e5c59e69e589b3e296a1ac79131d2b842002199395199010f9e443288303b3079c63432e690fac8ab6b51af09698e49db93198f9e3a7747a34e2b3,
  0x17bc7b186314106486186286082e8a48a58a78908ea8ec8ee0003bc9ea93b0390a17bb007ad999e1a91188ea8ec4c19e589b7b800099f96ead830f99a1aa8aa1ac7b912d1a60071a910d1a51371a3136ae693e9e99e899a1ac1aa09f7b87738bc,
  0x1385abb9ef0069578d795f8d38d48be37cabb9ee08d8d416e768ad77619468f2945944943942941940a7f87c8af23f1a19ed14106485b9ec8609739569c193f9168cd8e58a993eaf3af29afaadad3b53b52a76ab39a68bb2b3246ad59eb03c354,
  0x193f8cdae28a9ac28cc913af2b54ac9ab4ac6abc9c689098f98930f2b3ad59eb7bf0e21aa00783c1ad4dc9f5854853b34851852af59f4b4c142797af489b3e3ad03904920cf8f5ab8922aadabd9211b19f29f19ab9aa9f043d920ade8c898d8dc,
  0x19688ef8eaaf6ae0b48b53b52a76ab3ade9b9ad516e9d10373857c15a127d1ee9c898482c58d1781719c77c02f29db8a41415a113f5849f64b53a527d1f89579995b82328c18d337c7bd8f39559543547bc24718354b2ea8c09739569c19ef916,
  0x12a510b0221070204212b893c31c19e8683191918535552fa85288687d24146a9f887782c55934c87f00913f7c22738f138d3808ad8d08e627c5848e29f71417c013b0769f68329c38d693f96090a97c9089309ee38f7689bb9468f38a4af78b2,
  0x19099d491696b9e196a9e09699db93187e13f7c288687086d86c8a98a29089c09ee3857c19bb8f3a91885aa192f8efa9fa04a9e92d0a5a03a02a01a009ff9fe9fd9fc9fb9fa9f9758b47b4dab3ade9b9ad59d103c00916e7c301910c97e02141c,
  0x17b39e3a059b99b89b70097c55a027d1ee960af1af892b8919c8ab39849b993816f0a106b9c77c400588c88b88a88988855418e88724719e31d2b84200201067b610d03710b03642b2dc86f71f44e3262109632774838478f590c27d21227520d,
  0x1ae38e49300004932b327b2471ad0a106b03738e7c62738f138d3808ad8d08e627c5838e213e7659c393f97cad03881417c44930cc16e7c3af99bb8858f3af7a048ef5b9a07a0689b7bf9c682d8a37539b47b99afb54b55b44adfade98f9b6173,
  0x124673888686d8a98a29c03857c18c427d209a0aa09af95573035552fa9bb8f48a8aa2b3e92f8f1b665b3a0689b3d9afaac8b56b498adb478e68e49c69f8877aaa98fade8909898e1848a0813f0080377c71ba32721156232f59738a93f97c90f,
  0x1a0813f0081ad7ca15dae715c00021221020a5227c998e15d20d1755232ab52e2d9aec9cfafb86f9ca71f43000031a2108343277c800487b87a879878a7897d2109d438e7c69632754824920cf2737588478f58c331b198aebb50ad6319191868,
  0x19ec8a7a0b97496338837084748c0b48f58c495d9629611710a027d1e69919049038c056032a9569ef9178e89168cdae291594faf3ae191291192391034c2fb0a17bba937c7ae0afcb56b49b479c69f882daed8a38908e3877aaa0004ae2b3848,
  0x19d04187cc1181a800799ead9afe8ea0a089b7b800099f96e9ea99a1aa8aa1ac7cb1d295aafd9423482f355018a31429751c15241801120c0089cd20f17187a52c2cc41f2a9002a102ab9055227c910da0fa0ea0da0c75bb4f9e28682467389ed,
  0x192f8b296bb6692e92dae0b67b4eb00ac68e4ade89096a9b9247ad59dc0a186435a7d105488a85c88b88988855418e8879c99e1aee9dba85a1282c85734e85f9dc87f2467d046c23e00924146d24346e24546f85282c24603ca12004aff00010e,
  0x18e1848a08a149767d2484278a1321027520d27320ca0aa098f48f18ad3593269813252cc52d171ae715251d2973272d49799dd4187ccaebb50b4f86831518a9e09db87086c8a98f58a2aa927d2129c09099d438576daf99bb916b01accacba90,
  0x1b46ab6b53b529a68e4000a179b7a1677c27d1f88c18f3955899892954891a15953ab39710008e184809f95903c0391417d37c1af192b9c816f7c49841407659c335a7d1af92467d09bb8a8aa2b3e88592fb66a0492db3ab39b5282dab347b9a7,
  0x10130004193b69ea2101ab9767d906995285c8a885b4c33d286096f8a738a768a0b95f9748d43887bdafd9423482f29db1417d38c09569739ef9c1aaf8cd8e58a993faae8ccaf293ea977d213f7ca0097c51737b39b68b2145a19a189b47cb9af,
  0x12107d9a1a10b0130003b69ea3223201ab0a1008a1c006aa98d58d690993690a916ae2914ae1aadaf8ab48e49b984806b09f7da2a941e01c95187b41d2a05227c9520158ae715251d2979799dda1b3150ee31b104b4f9cc8ec8ea8ed9aea1a10b,
  0x18728b887183ca83882b3648c0b116e9750a048735d91d910a93325a1e27c75b8e39f824146ab6709f7da9a3b5787db028d688390a9a6aaaadb5958fa8f9abba1d06b83300813f7dc2c442602b1089da0254252bb87397983993c8729ae0072c8,
  0x1a178f88b007006b10b7df0068d795f000ab91741724807de19d2440099e12431b186daee2471b39dfa7e2f29dbb4d82c3593513248b0a143487dd32a9818539809ed97f9ec10a7cca20979a1c59136f839a1f8f3837b3d8e99afa1684d8ba874,
  0x113f7dc03d3123491d4a1e9728c62759821cd58534b4807dea0a27b1ec8d6a098bc96090aae28f19e74c512f4bd72297a980b09979a25a24a238f3917a1bb08a22aa09678ecb0792e8e99afafcb56b49b478afb58b06b05b04a169a609f7daa77,
  0x1b0ca2d4300072e39939e3a774312b39a1a2c02b1089da0254272c54252bca1f4c33d296f38a768837a0b97495f3887bd8d4afda2ba2aaec916a298e5ac2994a977d94187ccaeb90fac8b56893b52b0bad69cc9ae9b9210b0a10a8dfa277e17dd,
  0x1aad897a9bae3aa89cf84aad6a1a10b0139aea35000419b0d88e09f7e4a38a37a367e1a0b9743887bd8c09efae291393d994afcaf8ab4aa8af5a3571fa3437cb0da3209f0081727e389b3eb8ae4cd1454ae0e3a31ac1afcb591afa309f29f1a2f,
  0x18488b00a17e746021098e45f20d45e83babfaff9cc849418008a3a7dbb0e4c38a19e589b7e489ab3b0a39f1a2fb0ca2da34b0d88ea3901c95187baa631b104a1b9988cb9bf9be9bd9bcad735093a48108f1727e3afda2ba2aaeca298f493e913,
  0x18e5995913ae6994a35a977e79afab7b5aadab44aa8990b06b059a6a169b98488b07e97be9288c88dc9b5848a3d7dfaf98db38ca3ca3b12f980979b10b0fa399bba238f3a1b8e8af7a228ef8ec966af692eafaa8eb55b52b0bb05a16adea059b9,
  0x18f38369554bc9858ca3ca899ac0893b52a2684ba25af5a3a9aea399b9b0a0a48f74c17ea0a09f68db9919579998e89178d394f9158f34b80f94ba1049553182a131a2aa4c0722875b090032cba2597f41e01db0fa398c0a3fa3d32c1458f4a3e,
  0x11ec8bc8d6a0996090aaf99848e58f38f29e78ef8eb97a9808e997992c8394bd722b09a2597fa3aa398374c17ea899b11893ae3b00aa882daf58ac9ae8dc2b3b0a1410a490d7eb0a09f69579999919179154ba10431a2aa8d38c0a3541e01daa5,
  0x1a23b5c92fa22b5b5b3a40a8f7eea9db3bb12ae3b0bb059a5a77b0d1410a41727ef7eba3fa3d32c145ae2995ae1925ad4ae3a94990b069ae9b9b0a1410a409f7ee30f55919ea93326981a1503d32da1e9728c62759821cd58534b4807dea0a27b,
  0x10aa93a9718de8dd1727ef9a58ac1407e98f4a419afb4bb5db55b44aa882d990b06b05a169a6a429b72b37f183d2cba24b04b14a23a22b5ca3eb5b9d392e86e8e99ae9dea058ab3be3bc3b6ad81ab8aaa417eb38ca3ca3b12f980b15b04b149bb,
  0x17932b37f19a662b41062140b61f40061d3fa61b3f9a421421767f282f315039317a208c155c1a68f3a439554c0a38a37a367c8a3f32c14531b1049989bf9bda2999593e93da1592303d32d0a13b0a1e9be5943849bc8c0a3d38479e27c5a2488,
  0x129c9e383b918aceac3b5e0087e693cb58970890affa77a47a4610a8df4187f37cb9af9a37bb4420a33a03c2a02a01a00a459fd9fca443f462341962541a62741b3222c835632238a37c00643003a43606e43c1ab4511ad45371e448752449786,
  0x196f38a37aac50003beac409f06d3577f499735f91591d9129108769f7b1618a8805512f38619738329c18a493f8a94b53a593e93dab2a1e5b823292159438437c34c3763438c08de4910c73252d34280328b2aadac0a8ca4847a0898c6a8b314,
  0x1a1ea09a4a9e93b938dac49d103706b7f93e7ad038996a5972129e9ac40a106ba4a23d94f38035691190734c79c14106b9523577f48c097306b3919c139428993f8cd8a95d03ec93eae6b45ab6b5faa8a7682c49847b30f27d93b97709f7f53d2,
  0x12cc52d171ae715251d297211a0c78132c2df9799cca2330f08947b3439dd3150928d4aa47f98a88a7b3e88592fae8b3ca0492d8b2b68b19a8bb18919b17acdb5eb4fb589708904187f3a77a47a46a320a10707fa2529e738536592b58da4b79f,
  0x13577f489a8968c68928c0919b17acdb5ea7b75397896c9eb06a0390707fd2e18750072e30032df000535431008a4c08883c83e0094d90707fa92f92d894b5f86e84b970890adba47a46a320a17fb7d02471b39c49df9c2a1e5943844910c7325,
  0x18909708dc96ca4d10a8003ae9be3803549119070004853b4ac494934d7ff47485303d4dcb348519ba1427971ab0e2b4c1af4ddaf475e925ad4adab57a4cb02b1883c84ab600094d9adb3951770717fe23d94f38035691190734c79c14106b952,
  0x148409b3182a2520158ae717552e2d99cca48314a5083d97d0d0211a0c781a3f32c0d949839190906a7fd9cfa1a4187f327ca139477fe3942899739c193f5d03ec9168cd8a993e5caa4fa4e9858ca7fb8b2b4bab6b5191aacd91cb61990b58b4f,
  0x19e342002241901327ca139474d900880110a8008b290fafcab6b5191aacd91cb5e990b5893c890970a7796ca4d38d802781a4c9a4b1884ba26abf890a258491ad10b88e80123294437c34b9425841d494085c88b863b161918625552fc34d7ff,
  0x1a529a8a51a19a18978177a4d1ad8044d999230e08883e92f92d8e99de8e78949d2b57b0bb1a38d387adb4911770a40718031108a235179f9c0a1ea4a385364a09aba34c8858f2a048eb0a089b7f54990d947a0894890ac31d2b8a4831429c993,
  0x13251ab9768052529e738536592b58da4b79fa4a8c690827b94780306d3824900c83249d97d09c48a68a49df9c28cd8a88a58ed8ea885a049d38a7b5b8e99de9d238d80203da5ba02a5aa59a009ff9fe9fd9fca589f19f9a57a56a55a549aaa53,
  0x103d80659136fa1e9728f3950a09960955a43ae24c0722a41af20a53a1b67b574af0e2b09a7b83ca2584ab1aadb32527da5ca4694903900810b80707214074045d32d45531200035935185603d8062cbb15b04b14b5cb5bac8a8dac9b1baf5849,
  0x18053240c7936a1ea098c69198f407175e8b8a41a4c83ca31b6ba2cb1da8b91aacd91cb61b02a76829b1cb601ad80498fadb177a4d06b80936f8f3955899b5fb0b950970a43000591a5d9494c180850885c87c23f1a1b161a685b8609ed9eca20,
  0x131a7c82111685292bd8374c180891d9105901f835431787655c1a424400987d9f7880b1618a2411868615512f383223f7153491d458534bafda48a2ba2aaec9cfa1a4187e610b8079739c18ba03d80635a2129d4972960916a298e5ac2994a97,
  0x106d97680d722b09a2510a80b31580aa2993e93d90f3b8a60a2fb0ca5f8ff94c4c0a5da2709f80c2d49cf9799dda1a86e4187e684932731400810a80b34cafda48a2b3b1a5e9ab9aab0ca2d94ca5d09f06d31580a3b75be99735d4ba1044860a4,
  0x1adb177a4d80e73b35720134f1e659337a903a2034d1dd9469179c68c19043491d495a96896797258c369af14bd10e4890ac97a979a26b1eb0f3431cba1c57f344b0e8f38e8a1baf7ae88ef9668ecaf6b3ab39b5fb0bad698f9708dc27da5ca46,
  0x110f9e494c38938137d17700906b810394aa43404980da47b0888d1a4c84bb1883c84ab60adb3943771778f780f3709508f3a439554c080ca9780d8c6ace91891b91aaa480907175e8f4a4c83ca41a2cb20804b6b9a2ae4b1fac7aa8829b1cb60,
  0x138d1343851134c53e14c73ea4bd3c64b83b34b43aa00880f39514a38811d0714dd3760e64cd3f31ae7974c03ce9ac925b54b55ae3aa8b069700a480e932a6202883baff90641d2a64252c141929d31809a3200b531409148435248c36d480349,
  0x181543410e7859ae4317e2b2011092a8e593d9949239af1af11d0a13cab54b55b57b22b218be1420094c181400410d02310b0311090351070344202b74282d242a2db31d0ad3250c83270d148936749138249338baa48103800fc37c0f138f13f,
  0x1adb3551420081ab8191b45613278aca1582c35832503c9c781807945f33114074045530d82e753a67a66a6535a35014203981743410e7859ae4317e2b2011c3540b79a20a53ce48c3744c18148c7aadb4a8c69a3a8bb65b61b22b218be142009,
  0x18b707813d07045f33045d3275621b95601b22447a355930ca92818a7e81735b0d349339092a8369168e5a3e93d9149948ccb4147b08a8ba82d3590ca4913878f4a4103d4da0a53a18c7b68b19a8bb65b614af0e28b884ba8583caf5b2198f9ae,
  0x1b68b19b1da8bb69b61b02b240a581ba6298d93235081e4d885499285386e30e730b3485171fa687f217908a83e92f8a392d92e8e992c92b852890adb8b33502b31768aa0711ad81d7971af4dd8c7ad4b19b23b65ac7b22b219320a581b06f13a,
  0x181e177a65a698b707813d07085b45f33045d32785a5621b95601b255c1a42447a355930ca92818a7e81735b0d3493390836916a3e93daf3b4147b08a8ba3590ca8b849138735581983ca2c82e98f03b310990ad68f49aea41b2081d03d4da8c7,
  0x183ca4cb30894b2fa8bb2eab4b6aa6fa6ea6d901a6ca6bb638ce3182782742721780718202b1979a26b1eb0fb05a1c836b5cb200e534208a00981583e8f38ef92f8a2b5b5b3a40a8f3bfb28b679c08c6b1da8b385752b69b03b27b240a581b350,
  0x18c531529552e17742a036966af6af1b15b32b14b5cb5b0a089b8b610e31d05f4553128f4a41a319a234273083c9f5b68b31ae4ad1b03a98b6aa75a5fb639a13518219a00e2b4c1af4dd1ad4dcaf475e1768da08f16f4c91714ca1754cc480350,
  0x1b14b5cb5b9f589ab3b854892acf84e84f850851b02af59f4a6900031d1ab0a18220ac8d88d795f8d690a8db48134b06a9968205841d406d3442751c52731c43482f627920f57e1cb44d04959721235b33645e07b3262d6b0827c4bc2b122592f,
  0x1950955a434c080c8d88d68d5aa98d249038449238d8c05972128d08bf35b33635932d8cf45e07b45c07427c4bca29916a3e2b125093eaf38e59949f5b54854ad1b03a9884e84f85085184baef9f4a698dc350a5c94b1788232b1979a26a24b32,
  0x1b2fad1ac7b6aa75a5fb631ac8267e891f1794da8e50708249948f4a97822a4131c05ea314543119a235182183ca4c9f5b6bb2fa8bb2eab4b6aa6fa6ea6d901a6ca6bb639a182500ab6927d48f17882383fb0b9f4a698dc350a5c94b8243708f3,
  0x189b3eb8ae4cd1474ae0e50a54dc1ac82634273036178283ca4cb30b31a8bacfb6aa6fa6ea6d901a6ca6bb6382800ab6927d48f17879517780f39514a0714dd3760e61ae9a00e2b4c4cd3f3af482583cb30894
]

def certLeftp13 : ℕ := 0xb67b64b62b56b39b3cb33b2bb29b25ac7b1ab03aabac0b13afea8da8ca76b03a9badaa8eae4a98a8bae9ad6ae3a76adcaada9ba8ba8ea98ac8a9dab4ab8a8bab1ab0aabaa1aa0a9ea9ba8ea8ca8aa88a82a80a7ca79a218549259a39a4a74a72a70a689ad90f84b841844a63892a64a62a619a4a259a384a84b9708c699091aa49a24a1ca1b89389597fa3a837848a2e84a8f8a268f28eb93c9aea218918528f38c29488ec9448999cc8e79ee89292f92d86e9f38cc93d9e78d184a87e9a69d79ce9ca9d58ee9cb93d8948938918e599490f8e49a59b29b09ad9a399c99b99686e8f889889889385397b89191c9188a68f28ed89289983f82e94394a91b93e90f89793c86b8948e48f88f68489268e78968718c28909229208f68f49138e78718d18e290b84b87b8798389028fc8a78a48ee8ec8ea89a8978958918e48d18ca8338c384b82f8b48a58a389b89889689489289086a86785e88482e87686e86986682b85c85985584e82e84284083d83a82d75324124324578724953443075310f00751781f14217817700044f7f28111ad6280076281771ab3c23bf3bd0a32752772792b227f06f1450044c44bc0a47fc3517f82470921ad1423b56281191787f04af2e512f7e85c84c57e67e55285252107da0001ab0a47cb1b17bb75371f7e20ee29813a1780081637a42a12930e30181f81252090707db0f901403b7531787d47cf03c27b7cf01200520b10b2115243c92053801425b30a07257bb3c23c03bd3b83b73b53b13ab1b16282734690050064d844b0a40a36287877be7bd1a431709f3b03c33b93c34c10a071f2931b31852f13263da29813e7b11072465252d416373b3893de2730a110a7ab7aa0047a920d7a47a230a1412ed1aa07132e32579f25224823d35e7593470072b317814279917a1ac0e10e00df0de7974510003a12b27bb17b7870007957947934464b20a41ab3c10f60ea0e93aa1ae0b13b73820713eb3bf2e572635e78578420f78378720f2b33425ca5c84bc09e05d2752731b32cb0311093263e738f2b100000003c0a117125e0011ee06444d2693b927d1773e713c32e3d43b93b05b94b500a1e11e036508d1ce1d617b06f34d06d13c0b476d3c911c31631f0040b63ae75371f0000701ad06b0110712693d23a51270f031f71713c3e23be4341420a138217817837f20138f38514276527e22739d39e3be1107521750aa0a90a842d0a400339e22734775e06a1e648848648548948724827e3b73e33da1060fb30442803c0700cd0cc3643880021dd0181e435635f06b21300771f20f20d20b00038538017200806d00627325e2323de3d33cb3ca3b83af3a73a600323d4213252524560400711ad10e07037f0c538d7591730ac00608e0ab0c534c37036943f2091ee37c1313d93ae0a175436c48f00a75258358444037100236538806e74454a74324974213f4bd3511413aa74113b14074039d1310723c10a211012711c1060fb0f00e53c34c14bb4b94b54af0a009f41c41640f40a4043fe3f844542f44a45310e00873c05404c3032fa19500919d00114f43643100804503773946b73801601c2a12aa04e05500046016d16800805d43543330b30a16216116044c52435134c00804e2fb2f23163487360690050613150392bd35414213e47400943b47347247147073000544944871e17648478672b48e48a48b48c48d4413470037260040002bd2b111a10e52400603a71713d2ed03743a439752342008707
def certRightp13 : ℕ := 0xac1b2d843b46b48b3d844b2cb2ab269a4abf892b03ac8a1f8f0a8eab684ba8bac0a9baada8cae3a8caea86fae4852add925a8eadaa9dac7aadac1a8b928ab5ab2488891a918f0a9fa9c89aa8da89a8986ba81850a7aa258949f585485323fa73a718ffa6a8c783f842840a649a384ba631aa892a249a299089186e89482991c141979a3a837894898a24a21a1fa339f084ba288728e896684a86e97f9a484b8a883fa118ee8f28e79ce9af9088988f28eb84a4ae9149948e58918529e08e48759cf9cc9d68f020e8cc8969a38928f49139af8d19a69b39b151789499d3b406c93c9388e789a8718925cb85391991b8a78a58ee89589a8918d19352b391a91492589886f8e489882d93706a17a9279258988948918e492392191e91691490f89283f87690c8d190687887506c8fd8f38f28ef8ed8eb8e789989686e8828c209e8aa8c48c20384548a68a489c89989789589386986b86988583c85287786f86a35686585d03685684f84b84384100441382e43b47047147247344943b70778543543481f14244b44f7f28117531781777cb40f4483fe1ab1ac74142141c3f848548648748844a4414492983e33d914232c1ee35a7cf48038d17740f3f83200005c839e0093240712733de10a41972216816306b4512b310a1aa4b242f4494480094b43143261ab06d52521000500930f41c35532335810e41931910d43a4392b31aa24613e00a1411090007aa7a97a41634c12775941723a739e41303979742842141640f40a4043fe3f844642f23f13e17000971f3a144644544a07106d24555d1423b40003c15c03cb3ca43430e32423f55156009f00514244c0041b30000032115245964c45c914210c42b10d10620b00810b24535103703d2b313f45e45c0375c15be5bc3823800711ac0001aa1764af3854531a91a71a51a30a571f7834ae42f79344a43f7941af47b2b21b11af1ac0073c31a71a51a33b01b016f4bb2480024cc5c032d00848743044700851743145632d0001103e33da3be4551e11ce5613254290042d44c627e31d0024530700080065c403835045871f5c63bc2b31ad5ca4c735b5c75bf5bd3af3a727a27727558c16f27527344144058507006917506b5c54c035445b10848c5bd16045344d09f27d09f10748938b5c75b94c24b435634835a4c64bc10f1ad4863851ad17a49059200038a00045f5cb3774af5b309f4bd35100617317116f3c810e09e0a15b237617736458a27927527327b27738338e5bf5ca5c84ba4b834e3c20a400817116f48849206a58810b31b58958b00244843543343116216116052438217607000217438c38937d5c84c35c54c14bb4b95b94b50a03813c035938478744745d2b313f0a406b49100017300631c17617117517348148d48806f59558d3803584c44b90035bd48907027c17916f17117b59106c06b00007027900034300954b0053be1107403b903d0051424540a14c545c0000a435035735534f34d3493434bc3d33ca3b83af3a639d0033bf3bd3b83b73b53b13ab0a36287bb7531ad0a45c013d13b45345155624224503651775371f03c13b03c24124313f10710941d41f45045200410d52a52821014121300755845420f20d20b71f00035434e03713f45144d45934c03945a13c13b45900132035614414003c24624924524324123f14313a78775300017827900017527b27327527727927f47a00030f10c72500500332131c52900803c13d00544600114503b00034820e534

def expandp13 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 2089 then sym :: acc else
      let shift := 12 * (sym - 2089)
      let a := (certLeftp13 >>> shift) &&& 4095
      let b := (certRightp13 >>> shift) &&& 4095
      expandp13 steps a (expandp13 steps b acc)

def unpackp13 : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | steps + 1, w, acc =>
    if w = 1 then acc
    else expandp13 5 (w &&& 4095) (unpackp13 steps (w >>> 12) acc)

def certTokensp13 : List ℕ :=
  List.foldr (unpackp13 64) [] packedp13

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsatp13 : ¬ FormulaSat formulap13 :=
  check_sound formulap13 ((List.range formulap13.length).map Nat.succ) certTokensp13 (by decide +kernel)

theorem lowerp13 : ∀ s, HasCircuitSize 4 fp13 s → 5 ≤ s :=
  size_of_unsat2 4 4 fp13 rowsp13 rowBoundp13 unsatp13

def fp12 (x : Fin 5 → Bool) : Bool := (4293574656 : ℕ).testBit (tableIndex x)

def permp12 : Fin 5 → Fin 5 := ![4, 0, 1, 2, 3]

def permutedp12 (x : Fin 5 → Bool) : Bool := fp12 (x ∘ permp12)

theorem depp12 : ∃ x : Fin 5 → Bool,
    permutedp12 (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ permutedp12 x :=
  ⟨wordInput 8, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp12_false : (fun y : Fin 4 → Bool => permutedp12 (Fin.snoc y false)) = fp13 := by
  funext y
  revert y
  decide +kernel

theorem lowerp12 (s : ℕ) (h : HasCircuitSize 5 fp12 s) : 6 ≤ s := by
  by_contra hsmall
  have enlarged : HasCircuitSize 5 fp12 5 :=
    widen h (by omega)
  have rotated : HasCircuitSize 5 permutedp12 5 :=
    Rename.relabel_size permp12 fp12 5 enlarged
  have nonconstant : ∃ y y' : Fin 4 → Bool,
      permutedp12 (Fin.snoc y false) ≠ permutedp12 (Fin.snoc y' false) :=
    ⟨wordInput 7, wordInput 0, by decide +kernel⟩
  have reduced := gate_elim 4 permutedp12 false 4
    depp12 nonconstant rotated
  rw [eqp12_false] at reduced
  have := lowerp13 4 reduced
  omega

def fp8 (x : Fin 6 → Bool) : Bool := (18446740263805124608 : ℕ).testBit (tableIndex x)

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
theorem eqp8_true : (fun y : Fin 5 → Bool => permutedp8 (Fin.snoc y true)) = fp12 := by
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
    · exact ⟨wordInput 14, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 5 permutedp8 s depp8 nonconstant rotated
  cases b
  · rw [eqp8_false] at reduced
    have := lowerp9 k reduced
    omega
  · rw [eqp8_true] at reduced
    have := lowerp12 k reduced
    omega

def fp1 (x : Fin 7 → Bool) : Bool := (340277154262423729911211740931635019776 : ℕ).testBit (tableIndex x)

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
    · exact ⟨wordInput 28, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 28, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 6 permutedp1 s depp1 nonconstant rotated
  cases b
  · rw [eqp1_false] at reduced
    have := lowerp2 k reduced
    omega
  · rw [eqp1_true] at reduced
    have := lowerp8 k reduced
    omega

def witness : Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [9, 2]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [7, 11]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [6, 13]⟩, ⟨.or, [14, 5]⟩, ⟨.and, [12, 15]⟩], 16⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fp1 10 := by
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [FanInTwo, witness]
  · decide +kernel
  · decide +kernel

end PEqualNP.Outside.V_meta_107594__k10

theorem PEqualNP.Outside.V_meta_107594__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277154262423729911211740931635019776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277154262423729911211740931635019776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_107594__k10.upper, PEqualNP.Outside.V_meta_107594__k10.lowerp1⟩
