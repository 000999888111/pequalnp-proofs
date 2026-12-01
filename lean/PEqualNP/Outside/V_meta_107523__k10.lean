import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_107523__k10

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

def fp4 (x : Fin 4 → Bool) : Bool := (43136 : ℕ).testBit (tableIndex x)

def rowsp4 : List ℕ := [0, 3, 5, 7, 9, 11, 13, 14, 15]

theorem rowBoundp4 : ∀ r ∈ rowsp4, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp4] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap4 : List (List ℕ) := enc2 4 4 (rowFun 4 fp4) rowsp4

def packedp4 : List ℕ := [
  0x12a403c3fc13a8743fd87314340613f3ff141402872342871870049af4af3af24542bd86d00055835186c86b0396a200b2b53dd2af4462b14472ad4452ab4442a94432a744286a1ae4538690a52b26a015420a86815520f156211157000212867,
  0x12b356117eaf888087e00087f86c248af723e03a03c6b087b2d40392aa56518455016187834887787e40124287d40087c872af723e03c13f6ae87b2d387aaf687987834887787603b13e87403a4462a413b459af500034224423e86b875039446,
  0x188e00588d13d05d88c14346e13b45988b88a00088988800903d6c588703410903510b03610d03743129c00032d20eafb10e0096c288640a24340888524140714288407188313f0731410744652e7afa2e9d0187256936023e03c6b787b2cb039,
  0x1b0110d3f60096c28a3b00d0389d89c89bafe71f3e70004cdafd4c020eafb1ab6dc40724089a40823f40624740a87c88587203c89900189889789689500035934c877894053142005d0200031d14414089187b2b889045505188f000354351877,
  0x187687e13b6ddb058948998b387252987f35486c23eb038a703c6de8a6027b028a542827942527242cb018a33281878b28b18b08af8ae8ad8ac8abb0487e4580558a900052987f35486c8a8b038778a713b6dd8a6027b028a542827942527242c,
  0x11e02751e12771e22791e327d1e700036132d27e59c6e7297b0929600729a0005354310088ba034b0803510b03610d03700010e8b846e8b78720098b68a6027b028a542827942527242cb018a33281878b28b18ad8ac8ab8aab07b068b588f8b4,
  0x127424717813b0706ec0028ca8c95951c75881ac00038d3808c88c74171748c641417141216f4118c117741b8691780708c58c407817307a171079b0c8c38c2b0b8bf5991cf17541817741c1794215841a28698be8bd27cb0a2756e81e58bc273,
  0x186937634227d1796ef8db423277422b141786ed8cf2756e8000b13b1227ab0a27c6ee8c607a8da8d9b0c1714608d81774638c10706ecb0eb0d3768cb274b0a1786ed0068d78d6b118d38d2b1017541a17741e5901bfb0f8c7d048c5b0eb0d8cb,
  0x16f20068eab151770a98d78e88e74903208e60716f02731bc1796ef8ca8e58e48e38e28e15851a75911c227c6ee8c18e0000b13b128df86c342324b0a27a6f14601708de46216f45f17746317346100027a8dd2742728dc0716f007eb0c070425,
  0x10a01734618d848c3190708f833159a1dc8e58c25891ae1794245991d227a6f18f7532151b1814852d27b3251815612cc45c05c8aa8f587a8c189e8e03212708f48f38f28f18f08efb1703b2a38ee8a9b163928cdb128df86c34220c8ec8eb13b,
  0x117107917b08000091ab24919151211152b239189178aab07b062414038b546206d88fb226f2916915914913912911d085c837190d90c90b90a909b20906b1f37587cb1e8b38f0b174c5106904d0790190035c358b1c8fdd061ad6f3006d05177,
  0x192c8d80708f86fa8ca8e592b8e28e192a87292992892135c3588ff9273282b01ac17a06e1786fbd0a925b27d099220005983913889213288dc06d6fa0d51a49200f81a70e11a30f54b534b91f91e000b2591c1ac1aa91b07b1748c407817307a,
  0x18b3b3995195014294f94e94d2d48aa94c87a8ee8a994b35d94a8ec87713b6fe42507131994948d0a2279423b38277422275421b141786fbd59941940b322b1226b3193d93cd0f93791b1ad6f38f5d0ed4b8df86cd4a35c6fc46192d1770c5d05,
  0x146206d88fd4e3549278fdb3fd061417018c60951770aad054893118d80708f86fad4d8c2d1292b94292a955b3d2b1231915b31b3cd0f93791b872902b3b35c35935435094a32595292eb3a06e1ac7002d494c8aab07b068b588fb226fe87eb05,
  0x1b43b0e95c35031c24791a13b07006b7030851766f54802feb0c0008bd3141780717022de913b4290b8f795b95a09f3758a19049591ac7009588b18ab3586fc34d2b094d8aa95755516b8f5b07b41b4089e8b38f48f18f08efb17b062414038b5,
  0x1b4934d2b08aa55516b87a8eeb4896870194d8f58f4b41b47b1e8f18f08efb17d4e951d4a178705006d1448d967966965964703b0b8698be96392135031c24717813b0701767044f216e8c641627600a27b1b727d1b9962b459608c5b4495f95e,
  0x10a2279423b38277422275421b1417870594d8f5b2ed4b354d4a34870600297206b324971970176704071702b4a91491190e90f9105c035f90d90c909906907908b1f3754bd0f04c996f70096e96d8f731d26895a96c8a19599588b18ab3586fc,
  0x15b21f23762f5b24b549849839779829810b598049532c1a30f5b3db53975b52b51b4c36797fb5097c97bb4f38831986a48d0a2d133bc35432d3202b323e1aa97897703c1797079760f59401ad111b4e97593cb4db4c367b4b31907042594948d,
  0x1d1599097098f869b58349328b5798d98c0db98b4b534b000b25349b570a170b97434309f3885b21f25d12493762f539533e47b07c98a1769897078c1d1393298535432d32098823e1aa978987071709006d058d8173095489311b56b55b4c343,
  0x1946b33b5fb32b31b3cd0f872b583492b391c1ac99cb5e17870f133b18134213135000afb99a2d48aa94c8908ee45805599988eb5d94b996354328144b1b8771ad70d9950db1a30d44b534a5b81fd37c2fbb5c324994b3db5394993cb30b5bb5a,
  0x18eb1ac713006b158d7b278d3b61b100008cd9633288dc8c859171221c3546ff3491fb35c231b395cd5c45b895014294f94e2b1711423b0f27d425275421b148cfb388692760701797100069259618d78d54812f995eb61b6099492a90e2b11fb,
  0x18d7b278d3b61b10b67910b65948b4c366000591b6b9a5b3a8c84c17171d28bc96000032827e27c2789a4b6a70c17670f3487069a3b697115917121797108c7b37948b35d10b68b3db67b66b52b658f59379368f1b0b91bd4f9a0b63b6299e99d,
  0x148408c92db15b278e7922b6f910997915948b30b6a937b6e0a13669a99a88f53547188f1b2ed17b6d1ac713d4f9a0b63b6299e99d8eb27671b4222767108690709a770db529378f50a170b8738f13487068b3d4f9a08fdb6cd06354718006b15,
  0x19109169489399379b10a13660372c29aa9a835471855d1799b027b1ae5911beb711ac7135951c717341617541917741d5881ac27671b3212708f4b70d178f38ef1799afd50d4a07071c0018970372d49ae94c9ad8ee9ac9ab999380303141538,
  0x19b500310971f6b75681963610c79b092c2af22f94193a93d8729343c532d9a527a23e1aa1799b407103c09f71e2f5911909b1f3885d124939533e98a47b07c0003c99a09880a497717771d9685379b39b2af28d69ae8e79ad8e69ab8ca3806eb,
  0x189913f3ff13d3fd87203c9be1968b023f191241d1800032d2489bc2fe48108790e9bb9369ba906869b25b741790a17200fc98b91eb1f71eb381789b871d35470907071c3212708bab738f530f24cb41b729b78f38f14139b6d5023e91cb628fa,
  0x131816b55c2c25542b000035534d34924710e1080090377262d7b792a755116456418831525db7810888702ab779c100035c34924710e8770093297254462ae00b2ad4452ab4442a94432a74422b53dd2b34482b14479c00a49bf402b223fc873,
  0x148c3194843074802fed08b7bb7ab3e0086e68b094232d721241d189c95696b78999be35109a3610c735d0b503d47048931192c9368b8d0194049532c0709af8ce5354bd9019c895cb579c710e09f9c60239c59c410b01842527841d266320179,
  0x19ce91a9789cd9cc03935572a0069268e9925b279238e78e8922b6fb6a8c79cb92837c32827e27c2782728dc8c838072946f982b542b3b3a00907172800588313b06313f0651410664652e84612d6b797268a59ca3297253540a234c090348087,
  0x194c93693bd179389ca8b698c869b82b8124723eb3f10ed1a34972b96430906d31548909648c09f1748c653817153716f5368b49b3894af29ae9ad9ab9d13807294602d8910b6e955997b679489a9954b309d0d19b7f94cb7e9a8b7db7c37c9a5,
  0x1b8a8e2944b899d72b12263592cfb88b878968958725c95604c53b4952b86178b8503913f72c02810c8870254292818b15602cf10b02289642427713e0058b213b05588e9d54592c435572a9d14602d890e9b194603d6c59d4997b848a5b8393c,
  0x1b3b950b3f10eb919e088672e717d513512bd3542c445505188f14087072c56118032528142802596d9dd9dc9db10d01410b013b8e8a593fb8daf396b8739ca8b693bd1b86d5512aa0009cfb7c3489a59dab8c10e0a4b8b9d972d3048e690f8ca,
  0x1b96b4db3cb7db95950b3f8fc0a4b94730717d519e69e594045905645404f8725c14bdb6b9a591c9e99e898399d9e713d72f717d519e69e545905645404f9e49e39e2af513b45903c88272d34972b9bdb93b4eb92d179e18b6b4db3c8b8b0e902,
  0x13482a99ac8a93542c49159f29999ec916b9c936b9bb0bb7f9394bc9f19f08ceb9ab812ae246b3fb9998d03913c73440524487d40387c8b587224623e03c9ed05513a96805800086b94f9ec70f9d798c3592d29ebb98b97b2245913d72fb4eb41,
  0x19fcba1ba091490e9fb27d1e79fa94659d1e49f99d4b9f9f8b8398c9f73482a99f687913c734941b9e9ed9b19f49e103d73097a24772e8b89368b686ab0bb9db16b2bb812ae23eb3fd1a13e735729910b6e90fb369a9b359a89f39d4b8398cb88,
  0x18c5d1dba4b16b2bb812aeb3fd1a23e737006924ba29229fcb6fa0316f519b6ab6e9a99148c79a89fa90fa029f9947ba69f79f32446ae9b1a0103d2c0916b84a00ba5881915b2fba4872933b7c9a59ff24623e8dc13fb91ba31ad736006ba28ea,
  0x1a0d03c72213d3fd55816e23e737941b9e9f491597ab4eb92ba8b9693bb66ba48b6d07b3b2aeb3fd1a3287381789d52446ae9b103d2c89a327c7298e39a9459057389a0ca0ba0aa09a08a07a06a05a0499573624772e13e735915ba7b8dd0eb9d,
  0x139538032c3198c8a1900000926fa18a179188ee13a8743fd56718aaf5a0d55816e00324c8f0a16a15bae03ca148ed30f142a1323f739006924d14922badba1d089fb948b3592ba12d1227ca11a10a0f1279e5baca0ebabbaaba913a8703ffaf5,
  0x100526a9b1881baea158efa1623f73903d73bb395c45bc38d96334831c30f1aca1b13a109ba313e73c05d88aa1da1cb109dfb692069e634c2b6459056bb013c9680438739e28725bc9283481aca1ba1a0709e773b8f830306b336baf4990c4000,
  0x11ba9f892a2471802b120656072cb883502bb9479b1944bb288194293eba5a22895b395c94c53b4348324bb191c1ac1aa9d691aa20ba313f73d2bda1f95fb109dfb6920634c2b3554a1e2650088bb24c96d3542c42467334550519ec8b486f86d,
  0x18d38d2bb98d1915bb88d093abb79df000b58388355349952b8cb5e27d73f006d14d09b6f92b92a9debac9e503c00187ababbaab4873c13f73da24a19d59b5fbb6b31b3cd1e881bb4b7c9c832c32431c31930fa21bb3a1ba23ba31ac73e1b758c,
  0x1bbe0393547440028d09fb5901c159d1e427a6ec2756e89115b33414ae0d03422a154a15e27d73f910a19948b219a8b35a029f39d4b67bbdb883482a9b65936b0b9a78ee9ac8a9869bbcb3ba25bbb31930fb6c8ec98d03913b7400068d6bba8d7,
  0x1a2c8c19b09a7a2b9aa27b1c18e394b91d929928a2a355351bbb31c319a219ff1ada2786ba1a09fbc00395907453539ab9f338030434c2b38e6af89fb8805881af59d1e4a299f813c731bbf8afb054592c49d5b393b4395bbb319a21a28a278fc,
  0x18f28efa16869bbcb3ba252aebc5b8013e7470068d78d6bba8d48d3bc4b10590745bc39a835474403ba31a308edb25929a2fa2ebbb31c319a219ffa2899ca1ba1abbe039176746006bc2923b6f5991cf17141317541827400a8c7bc19f334c2b3,
  0x1009036748009a298af9e49d59eda37a36a35975bcb97c9ae3883159ad8e69ab06b33648c0a138073a4990c417674613b7409b103d6c523f739358a34a3396f73e9e1955b678b89dd320277325281bca30e253954ba4bc9b5b8b6d04d1fb6dbc6,
  0x1a3a0028c9a395881af58d1b79f8a19bc12471809f356072ca019b103d2db9d0bce73e32528146006513e747bca9dd30e2538efa158f2a1610888702ab779c13287380717289c69e193fb53bcdb73d218b6936bcc8c1d20d07b3ba25a3892eb91,
  0x19be8ae247195a0d24118403d2db8ab5682e6a3c8adbd787c9d0b9fb5dbd64cdafd4bd32c0371ad74c2e6b933601e69b094927b1e4962960bd5bd4bd3bd2b21b7bb7ab3e94bb25929a2f32ca219ffbd1a20bd01a374b006d14d09000388921bcf,
  0x18a6013b8ea40a3f5893044819659643364990c410901710d01994941c26599131973a99099217674b8c7b21b354b8a05a0499574c0367482af245bda7289c69e1941b67b68b3d8b8bd9d22b52d04b05b728b6b165d14cdbd8b3bb74b91a3d009,
  0x1b78be03148a7a48008959a47211143958a46529272bdf89ea4420b3edbdea43000a4232532031400810774f2b1af89ac88013a8706ae9bea0daf424718724118403d2db9d1a3cbdd8adbd7bdc58c30ebdb4890979709dd32928a9dc42c02a106,
  0x11a3a4f55199635491c9e9be38770374b47573edb083ee8a0a4d10b3f094b008a4e3f320a8683f420f3f52113f689e94b008a4d018be2b0926896c8a189ea4ca4b20b3f0a4a94bbe1008a4901410c8a601310f015000108106419753282bdf8f1,
  0x1873872246142a1a03713c759040999876a5088ea5abdca5995fbe4a5837da57a5675787534329e3552c223f17554b15d8af55d179a550009964813b095ca54a53a5224291c9e986ba518c803a03724775800586e88e876a50b5d3490db980b3d,
  0x1beab7e4c8a5ea5d8ed4813c6b58a54315be81b0be7be6bd075b1fdbeb9468e69438c294292b1ad9812d3af613c75913b48824775893ebeab4aaf9be9bcc5cc9f08ed4813c6b58a54315be81b0be7be6bd024275a733be52b634d2af45104a8b4,
  0x188c9409a77873d2a6088a0004bd3bc38535931d2b3bef9c786b98d9e7763becbeb9438e69428ca93e9d78e20004c54813b038dbeeb86b85bed45c1406c788b00035131d24414403d75fbecbeb9438e69428ca9d78e23592cb56117e24275ab87,
  0x131d315be8b578ec8fabbe1a3764008a6a211143a47a69529272a46bdfbdea68bf9a48bf892292bbacbaabf7d259e3a3db729e2a44a6771f3e3a66a5aa3f8e717674a923bf58e8d4d8e6d12b67a39942b9eb65b9ca659c9d24d239e5bf0891ba8,
  0x1768964302bffb8a9f30004853b4bfeb8534d7676b0a0da365586a2bcbb7975b894a5abdca40bfda59bd4bfca6f8d1a6ea58bed99ab21b5f916bb6a4ea47b35b3cb2fbb5d010092530072529bea16bfb4b8a05a4fbfa485481933a6b91d32ba54,
  0x1c0b9e49ed9b3a36af2bcbb7975b89434d767bce9767649bebaf97103d763d27bfda74a73a6fbeda6e949c0899a991c0707132c93fa3db53bb8a47c06936c05b51bb78cfb47baec04d26bc68f0a16c02c014940b34bca5dd5032920fc00be6177,
  0x1b7ab3ea241a2995769915b4ebcd93ab4da7abcc97fc11d23a78d28af98e19bfc0fc0e319a53a52a77c0da13a76a2676a0059b3af49d1a75bddbd7afa2b3a2c9b0998b719979c071e99634c32031927aa27be38771ad7699642f98bfc0c9949d4,
  0x18914817628e214104a359763a7b03c76a93fb87bcd93bb7ea7abcca73d2abf1a6fd2800325e8730092530072529bf8efa15a16c0fc0ec13be8d29a7606e13e76b0059b3af4876a75bddbdc8aabd40392aa8d1a2ca55a3a9b0b372af1f990eb7b,
  0x13e3a5a8e717674a923bf5d08490320948b359154817629168e6d1293dc16b7eb9ca39942d24d23a659c9bf09e5ba88918e29a7c15940a2b88c3597630004bd45c3bc38531d2b3bef9c786b98d9e776c0069618d7a7c490320a658e69e5b468ca,
  0x127c178a7d1f99462ae451943a36942c1c9d78aa3596c803d76c897896c1b76bb4ebcdb4da7abccd2abf1a78d28881c1a8e1c0fc0e31d319c1920fd29a7606e27d76d004a4810774fbf892292bbacbaabf7a4d9e3a49a3dc189e2d2b3240a971f,
  0x1a2e86ba1a03777187b2b1897a2c9ac8ee94bc1e8ec87713b7702f95841a6a7f8bcc1d962bba9608d495fbc495dbd38c7d4da63d1297a942b9bb67b68b3d8c57873d2d22b52bb4b953152b327cb57c0da13bbe1ac76f2262b04529d78725c94c5,
  0x1c0fa5431d319c1920fd29a7606e34c7730068d7bba8d4bc48d1c22c21ba0c0b5841a69e49f89eda36bcbb79771998b71bce76f13b770894915a7dbb8b30d1b97fc11c20b4faf99be9c0c1f320c132b327c1aed29bbe772051bdd8b49d1bd7000,
  0x1a47936d288c1d2cc04d269bfbc64139b6c25388921329a5cc241427791f9946b33b4ec06c23bf3c20b4f1ad4409c031592e09f2af77800a962960bd400095c27e8cb9a406b775452b8f9e589114104aa7b03c77227d76da7ab3cb50a61bf0c1a,
  0x1779a73c09c3199ac07d2eb53910955b2193dc30b51948b3cb35d5abd9a47d28b0bd2f9bfa6da71bc6d12c2ea42a5cc241a377a3029d8c2d34c773a7ebfda73d27961c2ca6f95ec2ba6e8d199aa7aa3ac07d2eb67b68c05d0f177768b3cd52c27,
  0x176814377b998c3577abfda73d27c3199aa72c34c33b32b31b5f93dc30d22c32d53a47bd9d28c04d268c1d2c9bfbc6a16c2ea4220fc2427d77c75f8738858b787235131d14377b0b349532c9828c38d0a399dfa659e635175f4590598858b7142,
  0x127400a27741927941a8cf86927ca84070a830e11a69950e61a30df00034d1b0b86a824f58ee13a96853613f51913d4fda7e27a775b45c3a95e8738d2c39b39c3827e27c27217ac1206b77d006a2d961c2cc3795ec2b8d1bffb8a9f334c773c36,
  0x1558173a559b29b0a83c3cbc2a781ac4529235893042b1206381a87a86a85773d27c04bfda73c312af77899a8e6c0706b77da3d915ba7b5f9f5c3bbc9b3c177768d5a936a47d2827d77cd19bae9bfbc6a16d26b6dc2ea42a7799e98d142781418,
  0x1785781c36768c3d32427ca7d27d77cc3199ac07d2eb53c3fc30d22c32d53bd9a47d288f2c3eaff9bfa6d000c2520fc2432978306188a8b7872359325c3d2a88a98aa9990392aa8763490db4b534a5b81fd03d75fbeba0d13f51a141537480082,
  0x18eb06b787006bbabc2bc4c37c480008cda89bcf8c8a88c47304b8ac46c45876be5763a1d594320a41bdb9498e634970c99107133e98a06b3248bab5f916d31b73b3cb2fc43c42b5aaf9b72c418f19704910a9c02c01d4ec4031dc00be6003177,
  0x1933b7cc402b39ff1adb3abbe13f78974a910b36b7a4b4a4f3bc3b038098491aa8a1a37886ada24c4c1ad0e5894a40c4bc4aa88bda32ca1c9c6b43941955b31b3286700926590f93d954c49b5bb30b44d209be8f49478efb164b9d16b749b4be6,
  0x1bb0c4c13f78934c0e5bce976788bc2923b5c7878c5a7a9c6b5f93eb3294186790fb3c938b3093d936c50b44d208f09be947b0ec4fb7cc4ec40b579b4be68eb4b978a73624718056072cc4d93f97b9791ab1049d0c06a8b939c238819be896872,
  0x1b797719b3af69f6bb0c4c894c3c9d098034d77f1a30df4b978aa7a9c6b5fb31c292af22f915867b3cb2fc43c42c50d17b728f023fa148cec4fb7cc4ec40b579b4be600303c78b0ba9fca8c9148ea9fa8e89f990e9f79469b19d40372af9f6c0b,
  0x1be600314278d70f9d798c3592d29ebb98b97b2248824716b5541678f413d72f23e730b4e8a4c41b4db3cb41b96a45a448ef8f1b78b16b6b9d3314b57a1b99eb9413e78c006d329fcba08e627d1cc8ca5951c99149f89fa2471879f95642d89f7,
  0x1a718bad2eb53b5fc05b30b66c55b73d5aa158f0b0bc1ad03d2852413dc54532151000c25c2420f78e70f1ad1279eba0ea2246407313e78c03c78bc367853152569c699ad31955867c53c52c30c42b3cb0bb72c4142dc51c4fb7cc4ec4031db57,
  0x1bd3d59a24915b4ebb8b92b6dd04bb5d34b16d3391ca2713ea239ea1ac790554c59a0ec5887259d32d17816f03d14378f0c592c9828c38d09109fb948a12d519e6a0e35175f459059c588858b714278d3212718f7c5731c269c56286a6d329783,
  0x132d14403da9170f1ad1279eba0ea2246407313e791936b0b1799af8cea90d33b57a239ea17679200514307613b07188388c4652ed88ab9f9d01ac790873938b0ea90d3391ca27a239ea13e7912ed3601e6ba9c4abf714378fc1db45bd58d4c5b,
  0x1a94a93a5dc5fb9537cb3fa9299eb9400813e795086a7248176232870c3592d29ebb98b97ba79409498b4b2eb9693bb7e93c990c5eb59c5db7db95b3f177c5cb948a745479400514307613b07188313f07388c4652ed88ab9f9d00004cd4c54bd,
  0x107313e79594193d9f497a949b70b5a990c5eb59000c5fb9537cb3f17799eb940081427968bb2688a3a96a67a7c8e78e6a39a659e5454794bc3945942a9196c8a29f58a19f48ba94920f78e97ab7393fb68b92990d15b9bb96c18c60c534c8a95,
  0x12b08aa8909ec99994b35434d318c668fb877c652c84590599a3a67c648e78e69fba12a0ec58142796949990b591767928c7d59a918bab7393fb87940b2eb96b6db7293bb7e93cb16a97b7c9c891cc63c62c610028bf9fb994a129eba0ea22464,
  0x179a6aebbf8af9d5c4d896c65876c6a88ea5abdc9a3a59bd4a998d1320274a58a6f91090ea6e94894699a9459439368c0af9c69c689b7bf68a2942b1648d4813bc3b095c359c6727d8dd27427221191ca989c710998d9b51ac79948824716b554,
  0x1c6fc0b13c79888e35579b8d1bffc3c947c6e9f39d894b48d481bd8b3b318a52b6cbe3be6bc034d79c9733149489df9a800048d3bcbfe09f06b35579ba9a32f9fa8d159a1de9f98c99f790f9b1b8a898c46c6d000497c6c359a52d3509fbc013f,
  0x1be303c34879f96431406d315bc39a89df3546de34d79c13f79ac71bce799bedb32b31b5f9499368a2b5ad36b30d1bc68a4d971c0848c0a1990d15d07b3bc73c67272211bc5c729b517779e9642f98bfc0cc6f000481a9ba70b85c711fdc702f9,
  0x1c75a23c743487a3798c6aa37d373165901c19f8c76a9d79f876af9c69c68a4dc3cb165299963bc3b0359348321c67a21c75a23c7413e7a274a389a0ca0ba0aa09a08a07a06a05a4fb2598491aa8a1a37a1969771a50afa2aa881c15000551a2e,
  0x1899b2ec77b7f93fb8db16529afd4bda9f91dc73c67a3892e91a10998d9b506d7a40baa8c9fca0391427d1b1bc29fa5893049239f990f9f79479b1a82898a01c6d13e7a2a639bfb4f0a534f86ac77bea4b50dab16529996a9f3b0359c73c67a21,
  0x178ed288ef8f0d19c1ab6daff9c0c7b99e98d3297a5c7a4592c3c798aaa370392e097589491397c9aeaa23883169adaa15901bf9abaa0b0f3803034960b927741648408cb42bbd92d9b0a83b4627b1a627d1a88e48e8bf5c0cc787a39d0c357a1,
  0x17a6c47786b8ac4613e79fa559b027b1a65851a7c711ac799960962aa5c7e8d5c3a961a1da41a1fb43c3995e95fc4ac7d7a417779e3192632af778320274a74a6fc7c8a2a6e8a199a899a72c53c61c33bb6b31b5f9f5c3bbc9b66c32d5393620f,
  0x134c7a829c00871f8b8894876b9dc689d0997b16afd3c9d0c34c92792fc7f99d8eb1ad7a7c47786b8ac46c45876a1da41c4a07132c9249c6a1cb43b4e867940b5691594193bc68b5bb44d20c4193cb5593a93dd4b94a32531c272b57be68eb06b,
  0x1d4e94a31cb57be6a9c00327d7a9886c81a35a3cc1c8aa897c1b6ffc809a3bdcc6458c30ebdb9104890979709481767a19451a29957a7c68c618bad31bcdb7320d13cc41936938c05b30bcc8c1bc8b725252699a7a15d4b94a31cbefbe6a9c003,
  0x18f0d4ec8332531cbc5c720033487ab006c829fd9fc9149fa9f99f7c4da03c6dc45876bce9a2206bc2923bc1a7da829c6bcdd31867c50bccb2fc43c42c77b72c688f0d4e34832b27c91cc63a8a8eb34d7aac473045bdaa7aa6a857a893fc06c55,
  0x12d8af69149fa9f99f7b7977199893c97d97aba88739b39e39a7a2ba3b9f6bb0879000903a2ac83bb11ada27a20bc013d7ac00a990d151767a11a29959816adc4c89434d7aaa7d27d7a9b5c7a6c68c6194093ec298c5c50c49c52c30936d199a7,
  0x19d0b8398c3487ab32427b2af22f8f731d268c5628652c148c68c618f23297a553014d95a96c21091978ec53c33b67c3fc30d22936d5a8c59bfd28d199a7aff8f09c0c7b99e98d7ad006c849619fca7cba08e627d1baa3958d1b79f8247187564,
  0x1261a68c86a66bf8a963240a9c378d2bb9c48bc1d03bf69f39d894b3b4c38a52d35177c8500834d7af33e98a982b54a8f2b3b3aaa80069fd9269fc9238e616f519a0306b77d91427d1b19faa889f990f9f79479b19f3898a01c6dc4513d7ac997,
  0x1aa9bc00080037b4001aad0396a200035186c86b877c8787b2cb0392b3561180a2c00035934c3243198772477b21fdc702fbc6f000a9ba70a8a3497b10a9c57c54aacaabaaaa96bb9000a2f212afb17700306b7b0008a47aab959a46aaa958c56,
  0x1aafa0d89487ec87881bf6d03c8994b87faae248888ab09b53487b67719b3a75afa2b3878aaebe3877aaf260a683197b29dbc5710b3f2c54a6caacaabaaaa172466b0a0dc873497b1b5c7b0c88b72bf694b3b0a2f87faae329a52248a2817786b,
  0x1b097b4bf8a96bc48d1c22a3f94648179dc6fc8c3487b634d7afbe57938bab73915997ba79d0955998b928c0bc8d2fa4dbb5d1bb16a97a6b91dbef177ab0c621ad7b779fa5531425751c13220c008aaba6aaaaa69c56261c8bc86a17c8a8b0a35,
  0x14197b9c8ca3fa1da96bdc4812f9a1c95e95fbe4881bc7d389be8bfb39391c9034c27d177ab08c89b55857ba7b020d132c8fbdf000a2f31421220a17706b8a74197b949d13a87449e94b246144b9910b7b888449d13d49ec76a1e75410ac8ec8d,
  0x1c6448d9679669659647bba5a5857bad1fd3823fa148ed8cd96392134c27d177ab08c800803c7bf272b00a6a20d132a69c8fbdfbdec8b000320c9221220a8a71077be7b6d39a1cbd494bc3886c27d248888ab09b506b7bb7b8c76a1e75410ac8e,
  0x17c013d04814104aa7b03c7bf94193d9f497a86abc7d38a2bb394c53b08cd963921beeb86a92c8500834c7c10028bfa39994a659eb9e5a22ba500038537c27d0709e713f7c07b813f6ae247c81c8788ea1f58c30e48909731d754c937be9a3d2b,
  0x1c56261a68c86a96bf8a66c5bc37c489d834c7c1389a0ca0ba0aa09a08a07a06a05a049957b7b31bea915955939be9c55c91d2c93a954b0ea90902b3bbef177108c621427c2004a491077bea96d2ba7cbadba19fba65a129e5a0ebabba913a870,
  0x1b2fc6e87395493a8724cdd332b3bb3c969e77c40594582c89a3a67c648e79108e69489fb945a12942a0ea91c588b71427c28ba940c95949b7393cbe99369918cfb96b7299398fc94b16a97b7c9c8b57108c621777c3008a6aa47aaba69a46aaa,
  0x191cbd1c8506b9b51ac7c68877bea49c983191af3211c131c1b7c9195fd0327a77594b59058858495c27e9a410806b00827c7c54529dec599e5a0ebabba9bf714378fa7ec97b11c5bbd59108d1b7b9e306d7a1b349e2942a24916c95a91940b4a,
  0x19f39d834c7b6c71a1fa1da4195fa1c95d94b4854813b4ab1a2f2b3248a2886bc8506b9b527d7c77b6a40d3927c7c5a99bc3945a88bc1944a24a5990ec99946a7ec3a943b45c3994295f95eb43b31b3db4ab2fb52b0595493ac68bb4b7ca9b9ff,
  0x113f51913d4fd27a77514153627d7c79d0997c9c7c6c2dc7e8d5c3a961c2bc9b95e915bb8c91b05bb5d34d03c68bb4b7ca9b9ff91cbd1c859b506b7c9009a0d8aea3c8ab8aa87e881c8987a94b44d35d889c9a888ab09b53487c8208947380302,
  0x110787713b7cb868132a6aaabc8fa69aaabdfc8bc863191afc9827a780a8ca889268c5c918c1d2c923c9e584c3831d27cc9d108a9c0083807ca00895920d132aab958c8faaabdfc98a59c0cc787c8418ab28a67b82474f58a999931c1b73241c9,
  0x1a029b1aadca1ba6ca0ab7a2913c8847cbc76a1e260a6c20e868132c8faabaaaa798a497aa35a4586aaafc8bc68d01c9fa2ba4487290338d35daae31d3142b327bab6c9d13ea8a9b51077cc2b2b79ab517124487d47a9ac94baaec9aab420f142,
  0x1b44899d36c60c91b165843c6901ca28892ae27cd35c9daa9c7431d7cf7ccc98b395843c638d35daae31d2b3ab6c9d13e107a8a9b527b7ce7b89eda36c68873318754b3955431d13e9b510b7cd0069fe8e99fc8e79149109fa9489f99a835e2e0,
  0x1bb127c2749a6c9da20a9c87727a7d0c7a4592c4ca3b792d494ca3732928397553114b91397c20c008aa2388316aaba6aaa15901bfaaaa69aa0b0f8a44960b927741600526192dc8aa839b027b7cea681068a67cdc8c9ae9ad9ab3807ca8e4936,
  0x13152568a199a20d13c20f13d525269c5626a8c189fc9f9dcc9ea9f385a2ebb127c274248ab49a6c9d86ba51a9c8770081077d32c4458c7aca3000ab8be30397d241627600a8e3c64bc39a8a029b1aad96dbbd9b092da83b448c5c9e3bc351321,
  0x124318c5672e0d3a9b1aa0aadca5c3ed3896dc9ea9f385a2ebb127c2748a89a6c9dbe3aa9a9c8770082477d7006d3200017aca6ca587d184247c818ada3cafa7d2a37d37316d3aaa04960b992d961a7c58d1b75901c127a7d03207be31925fc7c,
  0x1d3aaa0ca592527d1a88e48e8bf5c0c936ca9af98999be9d4b16a9f91dca2889ca8c6b91aaa9c743497da87d184247c818ada3c000a2e31c248ab40377d92a7551162afa2e056618c00035e3498772437d828d95a8a48a1a18ca7a4ac937d3918,
  0x1b5c7c9899be57c41777c31097ad8c5aa88bac91a3d9c6941bb6b31bcdc05d54936d5ab739bfd28d04bc8d2f9c0c7ba767dc06d14087006cca386e86d00035e34886b13caba7d724687d18b24518d13f06c5672e0ca3b797d931d7cf8ea2437d8,
  0x125f8a3c7cb00a4ba4ac9374fcaba37d376ec2754139b2a83a7831816b8b1b49b4896804a4502af5542b03281879ec8b08ae13f05ea0d8ad8ab45c2caa3ccaad3aaa0ca5bc227d1b1923a88381a87a86a857b687687e3497dab71997b84c357a1,
  0x1abd3507e2274cab458c7ac79b42a7400052942fab8247be30370057e171427d1d495d91590d4c99812d494c0003c5abe2789a49ceabd0373287e075310901cb8e42126f0087dd000a42be1cac7de752abcc18a4910dabba42be1cac0087dd8bb,
  0x17e623390d39132590492b0003c5bfeabd35c7e5004b779c10087e38a094b559ab8329cadb991080371067e48bb25f0057e1c7cb00318754ca7a4aabfd03a17c9194b559ab8cadb991081060370087e321238530a5c035fa654bd0f00003b9bfe,
  0x1b1813952025f3187be31525699aa47cafcae28a42c02a005273affbde94b3c1c0e2b327b9ceabd8771077e7d3c28a42c02a1067deb498b28a98acc8a9999ecaaf87635c7e5a1788ea3caff3507e20009ef3b98ffac02b39cebe3abd87703727d,
  0x11417eba17145a308ed55937cac031827c27bbbfca68fc06bac31067ec54c174ac253717353887227c27bbbfca606b1417eb1b795f9555c035f31d1734bd0f096e0003b92b327b9ceabd0375587ea7b29d04c43715c922838d31c5951c9c57c54,
  0x17ea17741f8bc27d7e63287e08c5b44af9cb2c5fa6bd3d8dd274ac516e8fcac406bac32477ee008a47a6aaaba46a69aaaa4e8a400926f0052619dca681067ec89ea17a4cb3955937cac027c27bbbfca68fc06bac33187ed00586fcb0a553147de,
  0x1392b1235eb1cab4cb30a1ac313d7f006b13c731c794592c3ca1ba6000ab8be3037ac726fa150087521087e41077e73211c1a9948c09fa8c8d596b8d296a91587990d9e49269049b3c3735d7b5a755881af554a1e7ed3502ba8911417eba17558,
  0x187191297216f0b78c1b9690a8af8b2b1655c497902cb6d3dcb3cb52477f231948d0a0982b543883209849839777f17ee2751d82771d92791dacb48d1c360bb0a534f918bf18b0bf0ac7917ba8b058e097216f0b74b50daa299f6869bfa3c5a6b,
  0x12427f52568a499aa189b7cb7c183147dda49c9194b32a329be11060087f4040a509995501619ed2408867f28ac458aa37f0875871ac7911912b0590990a869bfa902cb6d3d2421ada1bcb513e7f31d92767ee2751d82791dacb48d10717f1875,
  0x13211c13287e0a9948c09fa175587ea27aac91d82791daa8ca038d727d1cb8d4cb4a1c8c78d1bda9b80bb916c8a9185c83712466ae4c510624518dbb23592ca917c1ca22c6dc1b7f316f0b7871912d1990a8a0972869bfa902cb6d3d1ada1bcb5,
  0x12778f3abc9c29c39c19415d038ccbb3612e6b939e18b8d32bc7000cba3c93c5acb9218ffac02b39ce8dccb9cb8ac30097f740414087406bc7956618c9b313f049a75873af887235e34c142037aca8b9012b7741925d9c10087f43147de1077e7,
  0x13f0a4a000cba3c53b98cccbdac02b39ff247ab6a1b94fcb8ac300810b7f928d95a8a48a1a18ca7a4aabfa4891896b91796a8a0d389f687994bab8ac0cadcb903700813d7f87e227c4fd8d1cbca19bca8ef96e96d9dda1513c7314592c3bbd320,
  0x100371f1088a67f913d7f8a4d0097f7bda334d32875d40871d56912913d0ed36cc2d5590a90b1acaccd50cbfcb9cb5cbe00a8e48e58e327b7eaa59bfca9927d7e2aa5c2da7f8d196ecbc96dc8231d2688f7c567e195a96cb00d32873affca720b,
  0x1b4896853627d1d495d91590d90494d8d1cbcc82a74314258b0971fb78071334d32d40caad56913cc2d5590b98b95b8f009f7dcabc936ba8b40d3610dabbd5095091cb6210acc79b57fb7e227c5369578d18b4cbc86ec82a50a74a55a6f8f0a72,
  0x17e227c5368d1cbca19bca9415d038ccbb3612e641d019b93d329578b4cb0a5531425c4197539c58a59e19ca0087fb071334875d408718b8d56912913936cc2cbe8c1b47bc7d5590a90b1acaccd5024791cb62106cb510a7fc88616524116196a,
  0x19b78f01088a67fe8a0d3894b32a328cac0087ff28453014dc5628542c02c8a1a4a89fc9fa4b94b32800810b7fe14d5312848a18a4a4b00927720b3f042502200528542c02ca4a10a7fccab9eca37cbe873aff91e1acaccd50cbfcb9cb513c7fd,
  0x18e58e427d7e296e96da99bfca59c2dc998d116e7d6a3ac8232a2929dd87249642e4213b9cb12b39ff9ce8dc8fc0a1bd0009801753b8e8a59ca0087ff9189179f6cbeb4987913c7fd91390b98b9bbd4e9dabe7cb5106800151b18152b238a4a18,
  0x18039ecd19baec60869cba902acb921ab886cacecb3107cc813c8049647e2a58949c08ccac94cc916f8029578b4cb0a55d19b7f869cba3c5a6bd3d9cea1b94fcc831580353627d7e28d1a58a7f8723b937c3502b3ac5141cb816f8027ea8bc8e3,
  0x107dd2b47b2f1d09b6f91192b91590994990da61ccac9490497acc935d6ad41300c86ad1989fc6013c804869cba902acb921ab886cacecb3107cc816e8057e2c7d303949bafccac94cc916f8029578b49b3a75554a1ed3c801cab9dc42f02f315,
  0x191f90a98bb059bbd4ec00cb513e8074fd27d1d495d91590d8d1a58a7f16e8054c99816ad13c804875106800071334d40871914913910a379aeb219129368c0af990c90b90891e91f90790690a98bcc2869cccb6bccbbe7cb5247806d3c25330f,
  0x1a18ab9a4babfa483287ffb72a4ca3f8e820bad0abb8ed4613b992892134c32a318a52247242a28a92106cb806dac3008809d3c25341300c89e00725294b320c9230e1078087338b4bb286fcb0550161acf871912247806cc5913a379ae90b91e,
  0x1aca913d5693690bd55acd98bd049bbd4ec00cb580b8b900d10b00e10d00f41225300880910780830f07da678e747b2f1949a3f991992ccd74a8c78cfc3e8c58e08e8b164613b938db1234c32a318ace242a28a1bcc806d80a8f6152a47b23caf,
  0x19e313b06aa7b9e24622e303c87b80b9139ae9bb90b91f98baf9d4fb740a4ad203814280c00a991c94cc916f51927d1cbd4180a9118c79165c8371c8ac1cbda3349099182466ae9be4c510624518dbb23592ca917a22896460065a00c1b807cc6,
  0x15551708de55717355616f78fc59bd5bd317780d8c5aa89415d038c32a06ecbba0ec584622e38bab0b8b70096e0b0e5354313c93c1d422b31ad983ad214380e00ac94c59bd58d1972b5a971cca86939539236032b27207017780d874048141043,
  0x134c0e53591070086e68b032d721241d185696b7c68d018b8cd2361128bd65354cc4c84c44c14bc4b94b510e0a51ad81004113c7db86d03880c14380eacd90e90690f90791090891490c913cd198bb1f7dcd52cd0bd9d28b72873ccfc7b0a480f,
  0x19be87236035534d34910e10803800903c813005d024552bb88c45d2cd00035835086b03981209592dd0548930c49131eb5c2eeb2400038c3843778dc8c8176811005d0288c4552bb45d2cdb797268a59ca32972535d1123480da3540fb3510f1,
  0x110b0279ca42026e0398124282803290b38b63611e73511ba31d0983591cc3250aa4953270086e632d0c549933959d33a58d30d48930c59531f49131e8738b887253539439038c38938438137d27d17710e06d81472624687dd188aa5696b7bc8,
  0x135534d34986b03d8160329c59c441d266109030cd342f293000c7331910e00981573186f13f04944d2ae4592c94512b703c8133481a75842fc3541c259031748108534c1b058830548d0a032127831525d48508e319266a68bdebf98a510d01e,
  0x111439512a176811cda47338d1093760d13850f31ae9958104ca3854c937d4c036a4b434f1a9d574c53744bd362cd6cd54b83580a480fd5ab73b05b4fb7227fad6cd4c25ad36b79be87256936003c81773186f13f04944d2ae4592c94512b7000,
  0x100831481f03e1428164472a503c8173616e759d33898a9bc8ba00981534219e31808e3481a73200a032a0bb3541c230e07c57e2ef4843005842f848c31249632d59031334c1b047a2ee588301c7d81439211e37c0dc3800e7b694473880fd391,
  0x1c921ab0a182600d1088a600e10d00f41225330f0ce90ab1f3879f4a614cd1250a5471bf09e1ad386a8b87873df8a0c8971f3c6a44000320cac0098254709ba86903d179822008aaba6aa47aaaa69a46bdf41cad7ab27dda4e89ecdba42325be1,
  0x103d27c82970e51c256c88be031520a00382829c00881f89c89dcdec30c238b89378a00a1826000934b2b9853181ab8fa314827152b238a1a4ba47cafa18ab9abfa483287ff10dad8ac182510780830f0ce90aafecddcdca4491e90b94ba9f3aa,
  0x1adc90ece3ce2ce194693dc30d3bb4c34badb9363148271afada3584b90e3d5ace0cdfb0bbc7179822cdbc2503d31882b2d2a1da1cb60b989949ebb9700038d37c27d0709e714182a2109e589188c88aa7d2b04528738725c95c14c531d1ac178,
  0x19bf937adfae19f4bf3bf2ce6a65ae097acdf8c1b96cdc9e531882b179822000c2545527d1761409ea82e6e632d126009471cd50005354313c91abadf7d61770869259fcba1a39a659e589114182a27c829a91d45a74cb79c4be2b09828d25aa8,
  0x1ce8cdf86a8b87873df8a0c8971f3c6a44315828867be032531d21220aae2c8ecd3c8dce700032a314b0310800582f06814288406313f0654612dba41bdb13d0484950af9b2926961a7ca2da7b923a408e6a88a3991589dbb890f936bb5bb7947,
  0x187706b8337cdc8ca41ce995dc9bc7d831d45abf32a82fa40107011881bc7a88899a4da48c8da448729038cda8932931da521ab8dcb5e9b500531483208a16e7d69239fc000392380bcf06d8311398a1959a4752025f958a46318827adfbf4d2a,
  0x1adc90f89d91589bbb8ad989c947b30d349f5937adfce6ae1bc8b1ec18c68ae0b39d16a521abbcf99da26319834001aad87aca08a9ab799987687e9eda5aa36a35a59aafa7f894a7ea41ce98d5c97c1595dc9b8d2cea9cbc90c1e27d8a8bcf86b,
  0x1d349f5b4c34bcec8273198349becee82e9369bfcedd53ce6bf0d179a7d46cb2c2545527d1761400708367d69fc9258e800039237cbcf06d8358b9030cd3b02ce7425273cddafeaa2975aa197c39283138874ab5c833c0ccec832ceba40bf6a88,
  0x191f0009039019001abcef17a2466ae8af9d5c4d896c65c6a8769a3a5aa99a59aa5c7ec4b8d5c9795da1c8d2ceac7d8359149109fa8a29483200f94ca11b8a14c06dca749b7cb7a6a9c4521262be2cebd25adc90e89d91589bbb8ad989c946b30,
  0x1d39319834c4ac0ca6fadbae29b7a72bf68c5c9badcb43a7ad5889c915ae393bd3b9f5c42cf2cefadfd52c27ce0cf1d17c68d46cb2c25388109ae417683a0c7cf092c9bcce387cc0503d8229ba7533e58693c92b31ab09fae334bcec8263190e4,
  0x182b521262d45a74cb79c490ebe2946a6fadbae2a818c531481fd25c9baa8adc95dd58ce3915ae393bd3bc05c42cf2cefadfd52c27ce0cf1ca9af9d46cdbc2531806b83b836ba5c6588ec6a9a3a99aa5876a5aa59a7fc1db45ceab00a6a521262,
  0x183bcebbf6aa8adc89dcdece3ae393bc23c05936cf2cefcedd53ce6bf0b0bd46cdbc25cf57e113f06cc79b428b08aea0d8aba3ccaa35f1de9a3cb4a9997148c0a1c80d39a5aa59cf4c0899117683a3200f98a2389ae6ae56dc8a1899a6a9b7be5,
  0x1cd4c251764b583e1b1a8834c2b691645104a9398b4937d02143409adf88b24475fce6ae103c834a1f873cdcae0cf495fb39d1695c92131dae9ae89a41abbcf0a28c806b83d016b08030ce7cdd4cbae7a9a8351770868e8c0ccec81fa49be2b5c,
  0x1cf6ae1d5aae0ce687397acf1b0bad3cf5cdccb2c2517683f020425273b08030cd3afece7d3774acdd4cbae7a9a831b5c83dcebbf6a788c58c7adca88a7a90e915d5889c90fae3946d549f5947cf7cf6ae1d5aae0867ce0cdfcf589ec1827fad6,
  0x1a44be0b0310a00800531484104a8b4d02143409c15a7b88b24475f000aae31d14403d84096804ad02a7b88b03c834c3da40a1fa1dcf495fd41831d4532a82fa788c7a483150d94b583ecebc91adca888c5915d5889c90fa7aae3d549f5947cf7,
  0x13148419eda3610b7cda35aafa6f894be5840ae2c3da1fc91a1d95fa40bfca41cf4991adca1cbe4aa889c89dcdeae306d30390fcfbbb8947b9ed54cf7cf699398fbafae0cefce617683fcfac18cf5d5acf987c97acf1b0bc89cf8aeac8ea48c8d,
  0x15b81fd37c83334d8439bf93fb31b9c9409edbc9c232473e297fb50c28a41cf987caeab4f95d9bea60a2b9c095c319a521aac0d8c8ae409f8447869d8bc1a820003b4c38beeb868dcb5e34d843001aad87aca08a9ab7999c80a5aa59c0cadbc08,
  0x12ac2a827d2461aa9ee09eae434c8468173611289bccd5cfc87c9f4aebcd2a3b97aaea980a8b7873d21af0d11a9d570a33458e0cd60005b23aa3762ac2aa2a82a61b01aa0a58450098aea0d8aba3cb048a9999894c803490dbb84c350d44b534a,
  0x18179bc361128cfccd2cd5aeb9f40a4003cfdae187c7873dfa8b9f3bd65b23b43aa34d0a209e1ad847171ab7a3cacacaa913c80cd198b0a0aecada8452ab2012a71ff5bd2073813018e1a64a79a63bf1cf987cd285b31f19bea609c0376a2e2b3,
  0x184fada6a01ae453cf82b284e920d571af0f3cd64bd3620a48481ad8475b31f134c8463772eea412ad20d5c0213b242a922c5cc23495d09f844bf2ce8c109c0385351319a52246bd19ee8c8ae43918496f9a79c2895bd28ccf1ac1aa09e0a4848,
  0x1d49a8f2b391ca27b9103d8520c792c17870807085006b84fc0c943cf0b568c1a60b55869569d49929c1ea521a31769789cd03c8518f87a1b0b9a7869901a9b1a399b06a07085032c9ba1788338d2d489be8c1a60869391c90c1e27d9b403c06b,
  0x11760a49778558179bc03d85287c7533e53610c792c9ba1788539f5aedcfe97baeab4f86a869d4992932d2b327a1a3176b9127c8541c7276775d417a18c5b56a7ab55d04869d4992932d2b38cb1a3176b911788537c407198982217bcd48cea97,
  0x1b50a61b0baeab4fcf81ac85785134d843cda855cf003d8529bc87ca6027c854942941b32b87b5fb9eb30d3493791bcfc31826497baed27b3e41773e3cffaebcfec11d232b284ecfdc1017bcd4a801ac0a48560c792c178708000a6ba25361984,
  0x113b06a4622e39e39e2a3791391ecd1b1f387cbb03c817a6497a873a8b0a5858bd65693c93bcccbaee99f0a2360859128cf0cd2a3bcd50005693c91ad0a585881138d1093850f3cda4733760d14c53744bd3621ae920d57cd60a4856aed1773e3,
  0x10003c6901900246b6c97898709e85d2dea00ca12446ae13e85bacacaa9ed9bed48872ab886c24614203c13c85c16196aacf8a9ac799900035e951c9a2428889ee13c03713e85b07199988313f07314107400086b46485a05613c9680434582c8,
  0x135f85f775a8127d849d418359149fa9f935e7d8880a2990ec21c0b99831826493ccffaebc20cfdbc886a9ed9bea3ba2b000c6cca2d00af71b0aeea989e891abbe13d85e7efab7aca9e3b04879a2913c85c9ae91fa3791e913cd19bed48a3b95b,
  0x189a7d835f85f90ebc89469bea3b9d40004624513c691dca2d00af71b0aeea989e891abbe349860849318264cf4a81998a1c9ed93c8d12473e2cffaeb97d06d835cfd91486a9fa9bea2ba3b9f9000462451c6c391c90d001b0aeea989e891abbe,
  0x1d2dce8c10b9bb0b8698631c7276775d41831bc19f327d8430003b4392c38d00d358dcb5e34d86217e8808ab87eb043498609ac46306ab488706ae9ed9be13d85ed48bd6c6cab1a2f87fd00246d35c0dbbe2448612d4afa2e056618b565184240,
  0x16a234d8629109149489fa9a89f9a0235e2e09b1aadca1ba6ca02448618c5cda855941955b5d9159d091693db3db3cd2109e85d03d2ed36085997b0a58589bc46485ad48cfc27b3e41773e32473e2cffa64a3b1ac8572b284eaedaebaea9f4bf3,
  0x10a3345cfeb503abaef39062339130e2526253922af3e8aedaeb3422a36273932b13ea1ad3e971e3de03a3cc3762f42b33ec1af3eb7523df06e3d278686362b3a66213a161f39c61d39661b39500009f8641c7276775d4183590ec2127d73f348,
  0x1af0aef39062339130e252625392aedaeb3422a36273931ad3e971e3de03a3cc3762f41af3eb7523df06e3d278686362b3a66213a161f39c61d39661b39500086642d2a600b2ad20d942b3d2a922c93e2ab2220a538fb3cd219f52b53dd979a8b,
  0x1920d57cd60a490586491b979a8b0a3345a793b5af1
]

def certLeftp4 : ℕ := 0xd53d4cd47d43d3fd3ed3bd23d2dd1cd0cd16d0cd11d10d0cd06b2acf9ce1cdcce4cd9cd7cb1ccecc5cc3cc0b1ccaebccca4bdcc91b4bc18c6bb3cc5aba2b32c11affc29c28affc17c14c12c10c09c03bf6bf3bf1b66b7eb72bc7b2fb2fb8fb3cb80b47b75af9b3bb59b46b2cb3eb35b33b2fb0bb2cb2ab29b28b26b21b1db1ab19b0baffafcaf9a843e197f97a29a91589e881a80937adf83c77589b9bf8cf81783803d9f4314ae295ea1f97a28e8b8ade11b89c91695597aad3ad911b8a00000710cb0ca0c934638fad40314729bb8b89c08f81769a19b99937d6ac38fa7f5acaa3790e9bb91e90692e7fa8ffa3a1274961068c8abc392ac832f8fc000ac6a508a4ac11441068acaba87c91cab916e7d6aa12dfa2a18d171a4e71eab31ac95f246a7f1a696198d93f990887314a4d37c257011258894a4316c3dea467b3a498c89fe3280bca0d87699ea7e8f8139aa406b2de348881a9e91a9b532198d79d37c99493ca003b49d66dea4c8993159ee7983168fa0087978c59ef99389299e8d2a8f1e607627aa8e936147a4e93d8ce29393332b89871fa1d77d9398c9380a0171f94193b93628932493d8a078299893aa81a1ca2f3029b89769c69419f4a6e93b97f8ce08a8d78d4a3d93fa628678a08eda7693c90e9d4a6234c3198d72b113e9bf98889fa3f93a3cd97d3158eca799798eda549b49466ad251275086a4e93b9f512ea7198f99299f90fa70262302a6c4979db0b273ba4e2fba6497ea63a619f292ea5f7629462fa94093ba5c8fc9cda5b8d18fc261318329a450202b8a41329a3e9369022d300033795da3a91091a03791a96f9559542b32659398818a08f3a3295e94892694787717aa2617a9023219618d495595493f93b9ef99c2ada2104808f89f9232db04e0630718c191617805093a0369fd8e64fd12793d8a03628cf93213e05f04387398e9ea1959369cd9459c925c9408dc8c89d89422b29169d68c899870f9329d39d28c59399cf93194794587b0129c22439bd92e86789e44086a8c28e39a79a69537149a295591695493990291c94f8d28bf9408c89979649368c099198e92e91693998593e93b93897d97993e93897497391596a9698819258d58c195d18f8c187c95694393f93c91d8fa8ed42490f94894694494291593e93a9388cf93593493290092e9268d58e891d6f528d88490e90790589e9028fe8fb8eb8d98f63ee8ed8e94208cd8bd8d48d000a8ce8cc2f58c013b8bb8b989040587387a10c0208a48a189e0fa4c588d20a88287316924406445c05186e2b23b13ab6281ad3e71af3c68422b327a5ce5c54c003c8398303540e482d5cf4ca29c0d90a50ee20b41817b06f0008180a106a10d0092477200003887f62750377ef35e17807003717100932900427e06b0040007db03135400917a55923e16e1063911087b534c2b900813e26809f7ae5884b809c1aa13d38023f3303bc24755106d2b33923141a83c50974c45c04bc1427934cd32d0050b80063d806d3807865bd4b834c27278077f1c778608100676e30e2b67083ac1af1aa09f2b128e26a7521421ad00025614c1383b91382600160a108f1b93bf3a039a3943e61b04bc00020f03d1a82f92fa5b94b416532030e27d09f2a80007567552643f23f175475214b28325825b0113291d41b108607174d2b93e974a30a1b00fc16c16935035c10914500038535108a16c3ec35d3fe1ad17603c39570f09f0422ae09f1b93181cb31c14213a73a28e17200d01c0001091e61a22b11ad2ed17138137d5c55bd5b94c04b84b41a251a2c56c806c2720b90ba33033738011d4512df06b3873c30e63db5cc0003c51407337312ad03d1a617a03d2c82c00050422ad29c0361c321026f01b0041b00391b11061a42c50db3280090641063c51ad09f03c3912890f03951a472700401602c02d28a7ba72472219472170b71a1b01773ef0000081420470060014510000e63530472081c37170fc71a1aa2b32721c32b13c632d1420a407017a09f70e0050f01114bd1ad1a841d41e41f41c41b3b007070c6f90c51792b303c3c13aa17a0a470835d0073b73b13a521e4483c53dc0a40711a33650a13883300bc0b21ac2b917213e1652a813a14148548106c06b3851b60961cf30a30932538500315214727a6c617821235b3b91b034823e13c03c6ff18771e32800a36535334a0f50df0d40072490ed10c10238835a37537636d36c0034530003c93c53bc3b423e1b01aa00633e1d445239138832d08c0810b230332937c1a93543663b01ae6f917620f18f2de22823323f11d0d01f221e2081fd37a38238134234336735534c09f1113c63c13b43aa34c2b320c13e1090a20a606d28d21128225e02102602b03001748871e10900308209f2fa3150021ac1a21bf1cb1b02f43541752761782790a50a83230a709c0af31b3143240023163d775238d38027a31c30406e6eb1736e916f0023253d63d52fb39137600a0036e61096e56cb6e04040052c717a18000917817e2d42c32cb00104023e00610b02b0002741430083ca3c93cb10f1251042436cb2ca2b205e0496c804e04f6c72c40586c605005f2c02d235114410724740913b0720393cf0093596af2413d10372a904135d03a6ad6ac13d3d07526ab13f0410402a93481423e078620d69d
def certRightp4 : ℕ := 0x9f4b3789dd44cc4cc1bb5d30d24b90b2cb16d13b37d11d0dd0b93287ccf3ad3ce50cccd8cb6594cc6b37b20cb17beb2f913a1daff975af991cb7eb6ba8dc44c2fbc7c2ac14c26a67bf399c97ac0aa6da49bf4bf2b65b30b47bc8bb593bb89b2f8fab44b76b0bb64993b28000945b36b34b30b2eb2db2b9300068e7910b0eb1b8da8cf8a089387cabe1439f4aea32c941ad38730009369bf31827c9169379f23600a1899adfadba6f8d4a1da6142f867393add94189dad98b89f289b32b89ea4c9a71a71a51a34ae4cdad510b03d90ba619bfad19908ed91d991176ac4106497ac79149aeacd90c91f9da329ac6a7e4cd8ed8fc0a18f09858fa59bac589f8cc86ea4620b2473148b28aa8c12aea4b91a496aa24638cd56655989e86991a998a1c248aa53158d791a93e99210a318a4ea2f51d887419aafa68319753a475589dbaa9a8d32b17717287e92ea7f06a5218ceaa34639d48c11419a6a9c32b8fa3499469d493b8963c69a634c8a09be31814413e591a3298d03d89e8ce98f8938fc95e91d27d46432500293c52d9b79389350099349009b113ca4127c93c8d1208a8213e93e93d93a0093289558c114399793d8d78d43914850711aca4ea3d93ca6f9f5a649c04848d58d29c6941a63a618c0a80a329388bf94697d8ed34ca7e5558958733158a0a669f5753a7931991a97e9f29c034c8dc90e34830f321480a7294093d517a6c99099391c8c92b3318589a6d8eda4332813aa4d5859f497f97da6297aa5f2b33581fd37c93f93898892e99e23f95d14441d31d0008a4424454a1f5982738673c6460a3b59c95f8d18c799c8c817a35c94093c55531893b87c873a1591c8d2910a2d90f8c824798d55c8ed32c8d595e91693991593a87291c03d31c4514848738e735d45446046486a93f55c45493c8c89fe8e816f3609f58810a586a9ef9ee45c44d8c09329cd5699400a49df9de41893e92e9cd94792a34c93e92e09f9d01ac9cf93198d8739388699329489460384189c31921939b98b88a02af9368e69aa8c591c90259927c93e91593893a9a18fd99f8d48d195599b99806c9388cf9929021b095595498691593c93a97e97a93f93b09e5c495596b44c8c08ea9618cf8d25669368c091c9449409549538dc00027b91090e94794594393f91693b93993642d8ce93393192f8e99249233bc47b53314090f9080a08739038ff8fc8fa8f920e20b8698d62738ce8cc8d58d12780008cd47a8c12470041068b024587c8aa10e1072828a289f3214c989220c03688155424646114114186f4513a039a3941ae1ab00300671e31927e38021e36506b1790030a14b80a523f3800094b472431c7550163d73d63d51aa0a231c7562402b31796f93b924300a0a124537c1ad0a103c00675634810a2b30a110875503942e35e2441ad2b92421700113b014255535103720e2115241080713531b148c71e7314cb5ce3923c67331650703b023f5911aa4cd31c37536c35b1771ad71e3950001711747bb09f38558920835377f27a1754b82777ba48016e3584884500713bd27b20f0a445132a31c31452927d0040035305203c120f52141c32131958d3c73b53b13ab75327d37535a27d72234958506d1fd34a5503293152b313e44d0d420b10d00720f20d10b10920d53000500741871e35c34d3156e900955875306d06b2ae3552472431060f01aa3cf3d038d35d16f55478738524123e1aa06e3aa34910944d2b314235016c35859417813e17700531c41342072213e59d45200721036124521e2081fd36535334a0f50df0d417135434c46227e17317549706b5cf4ca27a35e4624cc3c84b80a335a37671e1421414583480701aa1a406e35435113c13f44c32d0705902b131d4201062470095881ad1a855d4b43b003613d3587522470a207000042c1ad3b01a617910c10710b10d42d0001af23f2455683490703aa70820d00d03c17613b17003824671a34d4b94505bc27d5914c01791ad3282763554523c93aa1aa1090a21aa17651d13a35035c4c900758427727927b2752733b909f1771ac49870830e0a20003b92b31781761111ac3c43c03b85c41af6281b11420a20074c100321e06d4964951113515595253155510400053153032fa00238827917527558c4885983910a053220f52c3511aa3845c03bc2b335432813e10935d56500034827c5c55bd5b94c04b84b41a23941a91a51a75d04bc4c85cc5c84c409e2b202b71e3c63c13b932d20c1ae17249959927c39538d34817316f1774854943800074b94c13b41b00a117800832b56738c39039335f34337738938137d5cc5cf4cb4af5b35c55bd5b90034c971e3c53bc3b035434823e14213c0a417100232a00832931942542842d42e41d24675214203c17117548148d06c27727527959558906f35800627817a00a16f17549117316f17149048d49406a06d27f78639138827c06b06d07027700627300607006b17b06f06d75237c27a00032c00443003c14324314003b32132424624524356455d56003644c24800800410900200552821010f00721332832c32400914303703945d45013f13b13d45403945814113f14145545d35923e00400924500513d00103b24235d24100924900103944c00003c13d03d00514500023f00513d13b44d34c1447bb000008534

def expandp4 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 2151 then sym :: acc else
      let shift := 12 * (sym - 2151)
      let a := (certLeftp4 >>> shift) &&& 4095
      let b := (certRightp4 >>> shift) &&& 4095
      expandp4 steps a (expandp4 steps b acc)

def unpackp4 : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | steps + 1, w, acc =>
    if w = 1 then acc
    else expandp4 5 (w &&& 4095) (unpackp4 steps (w >>> 12) acc)

def certTokensp4 : List ℕ :=
  List.foldr (unpackp4 64) [] packedp4

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsatp4 : ¬ FormulaSat formulap4 :=
  check_sound formulap4 ((List.range formulap4.length).map Nat.succ) certTokensp4 (by decide +kernel)

theorem lowerp4 : ∀ s, HasCircuitSize 4 fp4 s → 5 ≤ s :=
  size_of_unsat2 4 4 fp4 rowsp4 rowBoundp4 unsatp4

def fp5 (x : Fin 4 → Bool) : Bool := (63616 : ℕ).testBit (tableIndex x)

def rowsp5 : List ℕ := [0, 3, 5, 6, 7, 9, 10, 11, 12, 15]

theorem rowBoundp5 : ∀ r ∈ rowsp5, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp5] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap5 : List (List ℕ) := enc2 4 4 (rowFun 4 fp5) rowsp5

def packedp5 : List ℕ := [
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

def certLeftp5 : ℕ := 0xb67b64b62b56b39b3cb33b2bb29b25ac7b1ab03aabac0b13afea8da8ca76b03a9badaa8eae4a98a8bae9ad6ae3a76adcaada9ba8ba8ea98ac8a9dab4ab8a8bab1ab0aabaa1aa0a9ea9ba8ea8ca8aa88a82a80a7ca79a218549259a39a4a74a72a70a689ad90f84b841844a63892a64a62a619a4a259a384a84b9708c699091aa49a24a1ca1b89389597fa3a837848a2e84a8f8a268f28eb93c9aea218918528f38c29488ec9448999cc8e79ee89292f92d86e9f38cc93d9e78d184a87e9a69d79ce9ca9d58ee9cb93d8948938918e599490f8e49a59b29b09ad9a399c99b99686e8f889889889385397b89191c9188a68f28ed89289983f82e94394a91b93e90f89793c86b8948e48f88f68489268e78968718c28909229208f68f49138e78718d18e290b84b87b8798389028fc8a78a48ee8ec8ea89a8978958918e48d18ca8338c384b82f8b48a58a389b89889689489289086a86785e88482e87686e86986682b85c85985584e82e84284083d83a82d75324124324578724953443075310f00751781f14217817700044f7f28111ad6280076281771ab3c23bf3bd0a32752772792b227f06f1450044c44bc0a47fc3517f82470921ad1423b56281191787f04af2e512f7e85c84c57e67e55285252107da0001ab0a47cb1b17bb75371f7e20ee29813a1780081637a42a12930e30181f81252090707db0f901403b7531787d47cf03c27b7cf01200520b10b2115243c92053801425b30a07257bb3c23c03bd3b83b73b53b13ab1b16282734690050064d844b0a40a36287877be7bd1a431709f3b03c33b93c34c10a071f2931b31852f13263da29813e7b11072465252d416373b3893de2730a110a7ab7aa0047a920d7a47a230a1412ed1aa07132e32579f25224823d35e7593470072b317814279917a1ac0e10e00df0de7974510003a12b27bb17b7870007957947934464b20a41ab3c10f60ea0e93aa1ae0b13b73820713eb3bf2e572635e78578420f78378720f2b33425ca5c84bc09e05d2752731b32cb0311093263e738f2b100000003c0a117125e0011ee06444d2693b927d1773e713c32e3d43b93b05b94b500a1e11e036508d1ce1d617b06f34d06d13c0b476d3c911c31631f0040b63ae75371f0000701ad06b0110712693d23a51270f031f71713c3e23be4341420a138217817837f20138f38514276527e22739d39e3be1107521750aa0a90a842d0a400339e22734775e06a1e648848648548948724827e3b73e33da1060fb30442803c0700cd0cc3643880021dd0181e435635f06b21300771f20f20d20b00038538017200806d00627325e2323de3d33cb3ca3b83af3a73a600323d4213252524560400711ad10e07037f0c538d7591730ac00608e0ab0c534c37036943f2091ee37c1313d93ae0a175436c48f00a75258358444037100236538806e74454a74324974213f4bd3511413aa74113b14074039d1310723c10a211012711c1060fb0f00e53c34c14bb4b94b54af0a009f41c41640f40a4043fe3f844542f44a45310e00873c05404c3032fa19500919d00114f43643100804503773946b73801601c2a12aa04e05500046016d16800805d43543330b30a16216116044c52435134c00804e2fb2f23163487360690050613150392bd35414213e47400943b47347247147073000544944871e17648478672b48e48a48b48c48d4413470037260040002bd2b111a10e52400603a71713d2ed03743a439752342008707
def certRightp5 : ℕ := 0xac1b2d843b46b48b3d844b2cb2ab269a4abf892b03ac8a1f8f0a8eab684ba8bac0a9baada8cae3a8caea86fae4852add925a8eadaa9dac7aadac1a8b928ab5ab2488891a918f0a9fa9c89aa8da89a8986ba81850a7aa258949f585485323fa73a718ffa6a8c783f842840a649a384ba631aa892a249a299089186e89482991c141979a3a837894898a24a21a1fa339f084ba288728e896684a86e97f9a484b8a883fa118ee8f28e79ce9af9088988f28eb84a4ae9149948e58918529e08e48759cf9cc9d68f020e8cc8969a38928f49139af8d19a69b39b151789499d3b406c93c9388e789a8718925cb85391991b8a78a58ee89589a8918d19352b391a91492589886f8e489882d93706a17a9279258988948918e492392191e91691490f89283f87690c8d190687887506c8fd8f38f28ef8ed8eb8e789989686e8828c209e8aa8c48c20384548a68a489c89989789589386986b86988583c85287786f86a35686585d03685684f84b84384100441382e43b47047147247344943b70778543543481f14244b44f7f28117531781777cb40f4483fe1ab1ac74142141c3f848548648748844a4414492983e33d914232c1ee35a7cf48038d17740f3f83200005c839e0093240712733de10a41972216816306b4512b310a1aa4b242f4494480094b43143261ab06d52521000500930f41c35532335810e41931910d43a4392b31aa24613e00a1411090007aa7a97a41634c12775941723a739e41303979742842141640f40a4043fe3f844642f23f13e17000971f3a144644544a07106d24555d1423b40003c15c03cb3ca43430e32423f55156009f00514244c0041b30000032115245964c45c914210c42b10d10620b00810b24535103703d2b313f45e45c0375c15be5bc3823800711ac0001aa1764af3854531a91a71a51a30a571f7834ae42f79344a43f7941af47b2b21b11af1ac0073c31a71a51a33b01b016f4bb2480024cc5c032d00848743044700851743145632d0001103e33da3be4551e11ce5613254290042d44c627e31d0024530700080065c403835045871f5c63bc2b31ad5ca4c735b5c75bf5bd3af3a727a27727558c16f27527344144058507006917506b5c54c035445b10848c5bd16045344d09f27d09f10748938b5c75b94c24b435634835a4c64bc10f1ad4863851ad17a49059200038a00045f5cb3774af5b309f4bd35100617317116f3c810e09e0a15b237617736458a27927527327b27738338e5bf5ca5c84ba4b834e3c20a400817116f48849206a58810b31b58958b00244843543343116216116052438217607000217438c38937d5c84c35c54c14bb4b95b94b50a03813c035938478744745d2b313f0a406b49100017300631c17617117517348148d48806f59558d3803584c44b90035bd48907027c17916f17117b59106c06b00007027900034300954b0053be1107403b903d0051424540a14c545c0000a435035735534f34d3493434bc3d33ca3b83af3a639d0033bf3bd3b83b73b53b13ab0a36287bb7531ad0a45c013d13b45345155624224503651775371f03c13b03c24124313f10710941d41f45045200410d52a52821014121300755845420f20d20b71f00035434e03713f45144d45934c03945a13c13b45900132035614414003c24624924524324123f14313a78775300017827900017527b27327527727927f47a00030f10c72500500332131c52900803c13d00544600114503b00034820e534

def expandp5 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 2089 then sym :: acc else
      let shift := 12 * (sym - 2089)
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

def fp3 (x : Fin 5 → Bool) : Bool := (4005609472 : ℕ).testBit (tableIndex x)

def permp3 : Fin 5 → Fin 5 := ![4, 0, 1, 2, 3]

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
    · exact ⟨wordInput 7, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 7, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 4 permutedp3 s depp3 nonconstant rotated
  cases b
  · rw [eqp3_false] at reduced
    have := lowerp4 k reduced
    omega
  · rw [eqp3_true] at reduced
    have := lowerp5 k reduced
    omega

def fp7 (x : Fin 4 → Bool) : Bool := (64640 : ℕ).testBit (tableIndex x)

def rowsp7 : List ℕ := [0, 3, 5, 6, 7, 9, 10, 12, 15]

theorem rowBoundp7 : ∀ r ∈ rowsp7, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp7] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap7 : List (List ℕ) := enc2 4 4 (rowFun 4 fp7) rowsp7

def packedp7 : List ℕ := [
  0x100c00041382c82b82a8298280005295244c04bd8271ab6b98262a882544c04044703913a0050392aa1458242ac14340714140313f40013d3fe5501608233578228211f082081f4ae81e5b23aa1ad0a56ab155aad15621115720b15400021281c,
  0x184484382544703dc1782334230e83e41517283d41383c83883b83a8393d827e00a27941b27541927341827741a83883707083646583517507bc1683100037627c17a17683025100482f24c41382c51682782e00f82d10f01010b00e10900d107,
  0x185f85e85d35485c85b85a85944d6d02cc55c181c1831c8568551695552b185445805c45004700055952952485324824023e03782713b6cf85285103bab24462a400082284784e00684dab100084a8494886cc04113c84804000084784684540b,
  0x131b17331916c8805552b185787f87e86f82a87d86c86b87c87bc1ac19aba71f3e385d44c3518792471428780376d187701dab9874873ab331b17331516531c856855170557872ab86cf87086fab7854ab686b86a869c1a86503b2d0864c19860,
  0x131b2ae8ad1788ac1766d40098ab8aa8a987d87b85487a2476d18690368a86d244d6d0ac88a78a6ac7ac68a18a0ac5ac4ac3899c1cac0abfabe86babdc1babbc1985d88c88b88a6c988988888788600044c8531448856d2004884883882874881,
  0x101cacd8af8ae38237c8b935031d30e2ae8ad8ac0051096d61d48c48c38b38c28c106d2faacc8bf8beacbaca83838b37c8b98b81776d50068b78b68b58b48b317151b16f51a83027d1c258c1c1ac906d30d88f8b18688b08af8ae38237635031d,
  0x151b16f51a83027d1d45921d306d3048c75881af8b01776d532228652a14d3182618c541c0164180111068ca6d682eac989188f85786b10d4b6c1ac1d82a85d8ae3828c98b93502ae8ad8ac8c800831d6d76d48c78b01776d588f8c68c586841e,
  0x1ab58aa8a98d98abad1c1d85d8d08d88ac8d70388d66da6cc17507b8d58310708d46d88c7ac98d388f58d1c08688b08af8d28d131c8d08cf1766d90068ce8b78cb16f08a8cd4883178cc00058cad017a83b06d6d80068cb8b74853028b58b3171,
  0x134b8f68f53512c93482ad00045544c3b93b01ad8f48f31c28f28c38f18c28c18f08bf8efacbaca1766d931d6d710b4ad8ee8edada8ea8e98e8ad9ad88e409f375ad7c1e3512c28e182ead4ad3ad2abf5591788daabeacc24400986586babd88e,
  0x19066de6da90583e86934329dae39038f8ae21c08f28e48f382e8e3898ac1891ad4ad3ad2abf86bae1ab5ae0901adf44703b864c1f88d85d48831c2ae278add8d8adc06d6dd3538fd8fc3803040a13548fb8fa0003b4adb8f406d8f80038f70a1,
  0x1904ac7ac5aeb6df55c181903aeaad6917893ae9ae888aae785d48d45a45144c3219159148d706b8592476e091331d9129114c09102ce90f90e90d90c00055d48d45aae6adb06b90b09f6df33e90a909ae5343ae42f500049947a3c93aa2b30a4,
  0x12ae8d813f8d79206e236e91f8fc38831d0a135491191e8fa3542ce91d55c17f0386da24491c6e014306145905e91bc18af18b58ab8e48f38e3af0ac18e0c218dbabf87089086babdab5c1f8aa8a9c2088daec91927d8d8177adc06b6e18266d1,
  0x1ac992783858cad027d17606a0706e30a031d17a4883175592c39263516d18a589faeb3752466da8e183e8da34329dae38f8af66e1ae29246de8e48f38bf8e3af5c1cac08e0c21af4af3af28bd8bac2286bae0ab5c2044703b88dc1f922aec921,
  0x1ab5c20c1fabb85d92b92a13f8d79326e66ddc234890a2835afaaf98ce8cb1750a892e88d92d8cd8cc92c85d3888c935031c92b92aadc06d6e507e929175463831af86e32791d18d383caf79268388ae8c98b935435034c82217627d6e48d46d8,
  0x1aff8b48c49178b583838f8ae27c17606b6e751b937afe1790a28b78b44889358d46e531d17a83027d6e45592c33516d12466daafd8e18daae383e8a6934ac7adaac68ea8e48a09338f3ac5ad9ac48e58e3aeac1cac0c21afcabfabeac986bae0,
  0x18cb94b94a9498cc8ed8ec9489479468fa94591d90f8f190e06b6e794490d8ee8e494390c9428f38e38fcb02c1cc21afcabf86f890ac986bae0ab5aed87fadf88d0a16e6864c1f00091994092aadc0706e842593f83593eb01afe93b93a8b7b00,
  0x184906c0706eb3128b307146395400038527806e06c1756eac2594c0a384dab1af86e88a78e49518e38fc923b078dfb06b05c24afaad10a16e685d92b92aadc27c6e9004884883882874881ab33191af95094f8f294e48994d94c09116f08ab03,
  0x19569061796ed0a3929af86eb1756ea93a58c1c306d6dc27c6e991d90f90e8a794490d8ee95194390c942ae56e68f31776e28e48e3c27ac18dcaefb05af4c26ae0ad1c2000092192b95588b13f6ec00693eafe9398b48b3ac992783838f38b27d,
  0x113e0376f08a82cd95f95eb0f44d6d0ac88a68a5ac68a089fac4899b0eac0892abeb0dc1babbc1985d35134c1ad95b9326ef6de8bf92217694c6ed84dab18d595ab0b38595995817a9579066ee07e8318a28ea89cad88f7b0c0a3000488b0b2b3,
  0x1969b0f7533cd86e88903d2ad24316923f16703b2ac5512aa887b135552b396885b31c2481448856f21fd37c2fb9675841a88f50003b0adb966b129653e27523d214200524885518524118b23f18ab11c289625622dd961aba00096035131c144,
  0x197823fc2a6f30376f0973b18971b17b12ae56ef9038f88f28f1923b02ac18f08c3893ae9b16af28c2c22c2988ab1531d0a185d96f96e13e8d796d4886f4005b1485f96a44c2ad03c8a86f296885b31c24814413e03a0361426f31798445582c6,
  0x135114497c03d6f86ef8a489e896892b1e88d85d3511ad95b9326f722997b9338f189b8d38f7b1d00048db1c385adb8f407006e3506f60038f797a8f6b073512c9abf03c40b890b1b844abd3426c745405ac1782331d30e9561436f540b979844,
  0x1af28c28fab159682b396e14295b10c0a498200534d6fb1fd96737c2f98f55841a80004813b0adb09f06b3496fa2b455516b84496998198097f45104a90f97ec2995f13f057b1482335134d31897d4546f985207413d07213b0714652ed000361,
  0x113b6fd005b1196186503b2ac86084500096084784603c3486fc009854243185247165ab786996286ab203496fa8be8c5acd98384588388287b8814546f931908f03d6f848530297390d8b38ecb1f06d6dc947af5ac18fbabf8c3c22c298bd8ba,
  0x18c6b27c2bb244816fab236f13486fcb18b17b02b0e8c38928bcacab22c22abc91b91a78798798634c3212b396e14295b10cb210051406fe91331d9129114c09102cd90f90e90d90caea892ae8ae745b06345805c8af48d32191591410b09f984,
  0x1b2b9114c09102cd90f95f45898e98d6fe34d6fb03d6f8973971ae56f73506f61436f591bc18af14886f4b2aaf089187086f8c3abfb298bcacab22c22c1bc1fb15aec92195895b98c9206ff21338230b94858a1bab2890f98b98a452ab86fd989,
  0x18382b38499920a170253917283d53816f5371790a227d1c23516f789b8b591709f7008938b38e4890ac988ab1585d34c95884914195b98c99170100692793eafe27c6e79398b4b2eb2db02b2c890ac98383852b317699006c09f70092531d98f,
  0x127210e99900817370553917283d5381790ac92e27d1cc92c59131f3899989979102cd90f95f8a7951af08fcabf0a1702b32b3195e95d8239588491410a498506d70300a9319969958359948cbb30af994b8ccb2f8edada8e8ad9897ac1b04b00,
  0x1941897ac191709f700893b2c8e486cae8ac988aae785d95884997c8d7985991707005b11961b2084599f84784690b99e00488210b01d884881874ab33191af95094f93f2754168c086f88f86b994c1a99d58930293ac1db3399a52438238027c,
  0x1088b30c2c8f5348706b18b17ae57029a706c707941b36ac1abfabcb32ae785d2b39a69a595b98c8d670906345a2d3ae345004700035734c90b9a49a37051790bdb3593caffb349a099e14170127d1c28ed8a48ec8a33516f78e889e8e789d89b,
  0x184388eb41b4044703c82334330e03c14170d91838797a9afb3f9aeabf03c40b890844abdb1b3426c7978c17b3e9569ad852074b144652ed96a9738a7971951b3d1ad14497c03d09f70a00198bb3c98ab3b9a4ac7b3ab39b38380303b3317294c,
  0x194f27a9b26f18f292d8f18eb8f09679548f517470934870603d70ab189adb17b2ab02c1c89186f892b29ab5b42abc1776ff88ac1d78798798692195895b9b196d1407119526ee83195ab0b38537695995817a0a490670f2a254b15d90f8449b0,
  0x17138a82cd95f45898e98d7118a69b6b498f1c2d70903d70a8a79ad951b2aaf0891892b29ab5b42abc88ac1db151776ff85d96f9b48d79b307071200198bb3c98ab3bb46b45b44b4330d3803048b15881af8c6318261b2741c018c2bab33151a6,
  0x1c2d7091776ff07170f84e934ac68ea933ac45b39b891871313f6ec9ad82e89186bab48e48e3923af0ad58e0aefb4caf4c26ab5b4bb4aade00032d92b95588b524714c256ee070712b2ab07891abfb29b32ab5c1f91671f9b792195895b88b09f,
  0x11079bf82735a71a3f2aad3f38678af9bc0089be49113c84848924291c165ab69bd8c5b4eab720d3f0acd8af5502449bc1428469bb00510971882f28b00527c42b02f4240250003273208279ba3f410c8773f11093ef1073ee71f9b78789b9b4d,
  0x1025b509c284eb53ac6b52ac4aeac2e8c7890abc9c191642702a82335b2b39c01421079c382727b71c54d844843980b4082327c27b23e17817598414171b7163261dbb5027a9b21dd9389c28b398f9449349a1933b4f892b429c19a08382b39c0,
  0x189210d3f51093f0866b42abc864b15b5851712d9c79c08c89bf9c671f00190e904b5600035785384790b13f71eb553258e9af78e10003bfadb9c3b5700190e904b5613e70614171b82127d1d53569c537a5c7b553255931d2323282b5427c424,
  0x1934ac682e933ac410d3f651712e941af0ad59bd89220d71fab586cae8b5eb58864ae79b99c72109c010e9bf9bb13e7208a82cd95f45898e98d70613f71eb5727c6c227b71c35a71a8a7b5db5c84e98f83e934b5bac6933b5aac4c5f10600482e,
  0x183eb53ac682eb52ac452b14c52013851712ec5f9bd89220d71fab5ab6890b5eb58864ae79b99c72109c010e0a196d03772182f28b00571842b0309839bab503261db27a9b21dd938b349a086a99e84587b85487a869b60b5f9c28b384e98f83e,
  0x182e51712eb6471f0377219bec306d39c9b5c98f934b5bac6933b5aac4899c2eab5abcb42864b62916b589c788c9cc96d9cb1d23232838c49ca8ee00526294e8e931916c27d71d8e18448da5552b1b618abb5613e7208548698a7b5db5c84e98f,
  0x153716e9a353917153883c95c86c91613f72482344c2b39cf8499ce98427c72551bb668b4afd8e18daae38a489eb65892b32b3116f51ab568232b394083b9a59c38517246c9889888887886b1300035485b8479cd6c9888889886887b1390fac8,
  0x17283f09d398386710d02320f14cb6b8649b942027052a28342628200032331d2108c80080037279d23139d1926b0c2c1b0f13f06545a2d3b6ab578a6b6927c7258a0b688b38e2af0ac19d08921774208c7b42b4bb6744c9581749ce98527b726,
  0x100526142702c41c01810a72931908faf1b248cc4883171766d88cd8f1927ac9b6c8d300727f864926000ad035032332010e96d27d72a9d57275242719ca00725b00572800032332031d31487810a7299d4028ab942527c8730003203148c8005,
  0x1c29b42ae795d00044c95817485ab6f14172e00a273421b6ec231787258b39d017772cacc27b72691682344c3509581749ce98527c72d00a8c0b6db1683883717772c27d85787000328200727f21071942702c8af32332020a00810b72b82f282,
  0x1b748deb738baaf28bdc31ab58e1b62aec3562ae27a8d813fb7192072fb553298e9af78e13572d448f0b255f18732372a3210aa92c1767038f18d392627c72d8e49d1b0c2c1b6a8a6b53ada8a30a56ab8a0b52ad9b70c5f84489296998198097f,
  0x1b688e3aeaac18dc8dfb748de2b59dc9dbb78c3398692b8cfc3244c7309d43f51093f09d3c306dd8ef31d72920f14cb6b52a283426282b5472810b72b3220b23210aab2448e32992c8cd8ee9348eb8f18e99338e606b71daf7ad7b758c38dc8df,
  0x19e09d231389858d1bf32218731b17389227800a246452ab5ae19beb797879df55f5565502b32ae27cadd9de92a85a9c39bb27a73100a273421b6e93193b1787258c427d71d8b39d017772f27b726afd8e18da8d913e9dd72eb6a8a6b699cb8a0,
  0x19bec30709b01b35938939b3486a9a08658b399e8609d08a5b699cb8ed89f8e8b688e3941b36ac1b7ab74ad2c2685f85e88fc1b44c730abb9b99e39408cfc3217673313db6413c0002129bc9e281d13d20d13c52326b00482f72787c8693509e1,
  0x19be867b799ba00727f00032732031487821073500a8baaf2b2217673327f9e69e598692b8cfc3227c7349c63f520f3f682d9e410702fb7bb5426b3261db95027a731880b3b9629a43569c537a5c7b5532499d27741748f0b099c17294c0bd9e2,
  0x19cab1d82b3516f75289e89d57353210aa3260bbb249e792c4923328cdaf632eb345971dd9a099e85f85e44c73027c7348a39cb9348eb93389d8e68e3b4fb7c8dcb7ab748dbb04c34866abb9e38d8c321427369c63f520f3f682d9e4b7bb54728,
  0x19ee8299ed8c31aa7378c28c18ea8e3ac88dcac60a56ab8a0ac48e5b4fad58bfb7ab749ecb7382eb6db16c22866b4b91a88db7e96e10e93273912daad12e21112f21313020b12c0009eac6073684388d9e38d8b718d67373178ef8e431d2719d1,
  0x16fac36c35c27b0eb04ab6b31823b7f315adb9f303c06b73e00190eb3c8d987f00035734e90b9f221338230b94858a1ba9460004873b6adb09f06b34f73c3f6b643f582d867ab98648730009bc8c80059f111d35a9f0332af632db349ef4930bb,
  0x18dc9739718fc9239ecc24b4b823b7f31527d9140a00700a47402aa9f490f84495f97fb41969b827069f28a59aa9a8b38b12af673ec36c35b02ac2b83b42ab6b31823b7f315adb9f398573f2aa9f490f84495f97fb41969b827069f234f73c349,
  0x18c80a00057437409ad0a574188f823499b7f47a32d8b88f90a007074233939524a8f15d124706b2ee9f63761f19f55b26abb3f2b24548921af448b4281f83849947a1ad0700a574185207413f07313d07213b0714652ed03c73f8e38dd8deb84,
  0x19b99eb8780039f83de2b400b2b14488901ae4548382ae2ac2aa2a82a62b27484542b36de1af0f20a538f9464cc12834e1b93601e68b159c1e527a464383311070742b3f989922abf9f732c298890b868be88f8679f1b858bf00030e27d9bc96e,
  0x13193151ad1449fc8f490b247754c256ee95ab0b39538595995817a8f49fb296b5429800729a0005354310089fa03510887703610d03710703400010e9f9c60706ab6b6735b34884603c74c3f510c8ca3f0aad14cb6b42628252a2838679be864,
  0x1a03b32c617873d39fd9f59fe95a3aa34295927e1b01ac06e0a575c3e08687863d771f3c717a006007252b8717907e17507bc1600034230e9fd0494512b155416c8a489eaeb3758e187d3572d444d2a80368a82aa55f1879f40003bf3b4348322,
  0x127c75f7482a74432a94442ab4452ad4462af4472b3449a031a51171a710d1a310b1a90f8c35c27a05b048381ac1aa9b175d00a273421b6ec2399592927b1e51770c51750c348931559d33a499339b8c8f1a0406b2ee898b8b07147439512a892,
  0x19f78929f184388e9e2b32c3891620ba073e89c72462101ab1769fc10e98285900506d762718c3014285486986ab209b984500925dabc8c5b8dacd8af35134824620f9fc10903c00513e76142427800a835b0083683827aadd17617217016e070,
  0x190190000035034990b13f7642c2559178865244009b3c8a98ab8aa87f13e761b643f01089d402842527c9ba8299b691f90397b8f2b58a0fa0ea0d92727c75fa0c994b3027b1a6af994a94bb2f8eda0b8e48eb948970a0a967a09941af0b0ea08,
  0x1970b8f9678b0941b7c9ec892b32ae08f588d98a4540569ac8af3823492468d89a513d9821767722a290f9b000054a44690b34377015f248a1215c24315b24115a23f15900024654b76f074140a1107313d07213b071000847a102c40388262a6,
  0x1b936de070420af5ad593fa05abf922acbb92a14ae19fa8bf88fb91c389b99f991a517b902109559207757482a74432a94442ab4452ad4462af4471ae454890838a14006a0cb3094a8cda138e48eb2b24541af0f2b2890f98b03d2c99728a78c7,
  0x1b8338521e8208903761f15c121babc9fe91627d1e681f5b26ab9f63510fca1a75398659d57e4cc4c64bc4b93aa2b317a83b0a506e1ad7761fc37d2ff5b81fb8be9f1b953220b248e32b38b2345c72313571123480da81f1ac007c371af474b94,
  0x177659c1e557f19cc379f54c7386a04b989feb97b59894b968c7a14b32b72b3e27c92a0a527b77785203cab244629d865a1ba10143556937afe8b748e32b4883190708d433a39524a06b2ef5d124713f7643480da38b2345c7231357112b948e2,
  0x1777c379f5a18a049fe923b0ab51c39abcb3e27c92a0a577b9a3b99a1d2eeb233154886ccac9a1c83683838437783717607077a448a03a05b1e2b045382327c1aa1a81a61a41a21781ac77942127200ab6ec238c0838837a1c448a032b04531ad,
  0x1895b9c9ecabfb91890ab5b4b864b9b517b908d88d796d09e77d2e7865568196a1b246452a10143556937afe48e32b8b748831907077a38b23438521e5c72315c121b3761f181f5b26ab3571129f63510fc9eca1a1ac77971f3c7007252a1c27b,
  0x1a28a27a26a25b9092a87809e781449a031a50d51a30d41a70e11a910389d89eb9e91875d899ac1a05c3a8381aa0a4b9d51a16e006a0cb0394a383a23a22a2173d90d90cb36892c39b6727c9cf84996603ca206ce8a28a303c73789c89d9ad89b,
  0x1abd9be994af9ba0b62b9f58a58456327c24023e2109cf17217016e10e9660390081aa786a1103bab244677054b78414170d86cb6730e97da2d15d24676f00030e54b7849076c18e507077d89489bb9dabf0a577ba14b329fa787a2ca2ba2aa29,
  0x18fa34c2b355416924291c18e32728b42b02f318260520138b6413251d2573151a624517f41c01641801155d2ce1060048a610d0238849b642027041f26991f94f9ca97b8f200526bb58950a0f27a75f177775ba4c3db8fba2b59c3cb86c3bab5,
  0x1086a193140d8a2f1aa786994af95622e123f3fea0c94a94bba6b2890f2413ffb3098b03d2c99fbb2f90a9728a7ba58eb909b17b8f967b97b0ab0ec3cb86c3bab5ae0ba0b6298a4540569acb9f4b527c2109cf10e96600813d7871af9498ec947,
  0x1b809488e2ac28929e2b9a946ab58a9abd94520ba073e588daed87f00027b24423e21088c96603900813f789c607858209fea1a0a46de070420b3f92293f893ba78bfacbb92a14ae1b91abdab59f9b85517b909de878a301b89f727a75f857177,
  0x19aba3113f78923f17cba98f19ad9fb06b6e797390a972b2eba5971909970b2dc3eb0ac3cb918c7b9aac9ab5b4b888ba824517fa30864b9b88655d2ceb9f35427c27b21088c9b303978a18755e2d89f89ca84400526b8ab95003d2c994bb818ed,
  0x1a201750a892e48da3599899791078aaf66e790fba9a329adba4973944b188ee8a7c3d971943b17942c3ec40c3fba78c7b9aac981cbabc1bbaaa333e5a30b9f27b21088c9b327c78c06545a2d313e005b1187b96187a000960351847a327878f5,
  0x199178e09f8b5174700b2330d383a23a22a211b98b19f7b953221d25921d527c78c177420ba490dc3d90cb8faf5ac2bacba7b9aac9b86babab59b9baaa333e5b7e88c9b327b78d04f9aba379a4ac7b3ab39b38380303b33a368cec2c8f5a319a7,
  0x1a3ba33a26bb09de87809f79122991238831f91e911354723b128f80003bca3a9588478f4966039a39743b950a17393220b28c3bafb0193b93a8b7bae8b49178b58b3ba4b2ec3db2dc3eb0ac3cb91b9ab00b5e867badb79b9b27b78db9f9dea38,
  0x1a30c42c41c3bb5ebad9b9b4a09f791b9f9de87827c79204f9aba379a4ac7b3ab39b38380303b33a36b30c2c8f5a31a209a78369fba1ca3027da3e78e27b78d90fba9a329ad90a973c36c3d971b17c3ec40c3fba7a14b32534a2ba3dbb1a3ca28,
  0x11ad0a579573784eac689dbb3ad59ad9ec893ba7890b91b4b213a28a3ba33a26bb01ad95509e96d0a47940b0a36a1c8b4b3527b1db8eeaff8e9944a408b39a19f89d09ef9ca9cb9ee00573b8c18299ed8ea8a089dad89fd0a5346bb20cd1aa781,
  0x106c9327970068b6b358b49398b39d0177739afd944a409a19f89ef9ca9ee00573b8299ed1aa7949279cb8c19fd8ea8a28a0b704afa4291879127c7920a5795c42ad5bb5bb4c3bb5e867badb79b9bb7e878a41c607858209fe894b04abda1ab3e,
  0x14180111069d40234202708288a1b5f954a0f92727c75f88441f26927b1db93b8b68c48b41770bbb35b018eeaff8e9944a409a19f89ef9ca8b39ee00573b8c182931b0efa439ed8ea8a0ac5b70c44c1ec43b729e2c3820ba079b747a2101ab10e,
  0x114074ca329f2821a0da0ea46a45903a4499d8c38be9898bbb22bb8bae917baf175798b2e8e4b2da0ac27b2cc46c45a2d82338237c31b8b89f306c03c0707992fe0700028f08b2954bb783838537c06c175798132aad13852126051d25741c016,
  0x12e7865a1b3610c78351770c51730c21710c116f0c04996de0707991757988ed8eb948967a09a089f79f1b95a2f8e490ca0aae57979fdaf5ac2c41bbbb32a109faa2dc45b86c479beba09b9a41b7e1428d706c8d679a1738445572bc969bb990f,
  0x1bbdc1671f3e847a797b7ea4810e06c06b93279d006b87173b99a1d797aeb79bbbfbbec3982ebbd179471bbcb7e1748d706c03d00807179c6cc1770a18d58288e4b8f0003b92b31ab84a17407109f79b91c19624519424319324119223f191569,
  0x103c79a923b07abfbbbb42a1088fbc3bbc9eb1428d799179f00a27d1e68bb8c2bb893abc2baf91790aba3a0aae579d923bbfb2ca47c46b6cbc107179c0003602108d706c03d00817479ec60785bc007042634207e27c77899683583cb87abd82e,
  0x12bc8875552b300085c85b3152481448857a32eb03a8262e7a1b00056946503c3607a2196246a1219424319324119223f19100032d2485687a1852a49057b1444c2ad96a96834884703d7a021d9c8a0a8b38fc0716de0a1797953954b0879e9ae,
  0x103ca4c17388087f87d44d2a89f424676287b454a4b8a87a31aaa4a75cb3fb96c469f79faa2dc45b86c47a41ba09b9b9f85c85b315210176a389928590051427a42aa9f48448545582c6b82a1105013d04f24116f13b04724316923f167a37557,
  0x194b8eb8ed967948a08a099ba9f19f782985793a9b6a198f21770a191fa0ba2fbc697bb17bc506c79f8fc1aaa4a75cc48c1cbc4abfc469faa2da4c88f9e2b91c389b9ba0a41b9f48d488add21017217016e10e0a00708d67a640b844c17843823,
  0x1b2cbbbb42b6c954a4ebc10714630002782101758d79917ab8d432706b2f7bc7a4da03c61b944ae81e48f4803bf3b03aa30e1b01ac07006e0a57aa1389bd52126220d3f0a439a98fd3803048fb34c7a41089d402842527c903a0ea0dae21b892d,
  0x194b8ed92d9488eba099679f7a08857314735a198f2829a0ba2fbc69b6b175c0a52bc8370b4906c7ab27941b1aaa4a7aac44b0ebc4abf27541927741a273418c46b4b9e2c4784db309b9bbc48e0b1b58bb7b9fa5096da4f797ac39c98989c8893,
  0x1bcb8e7933b9e7adc42897c2ebbbae1c4582ebbda4f9b9bbcb7e8d796d06d7ae778995996835a0c94ac499f79e2177086b30c2ca089f1b95a2f90c8fcb36bc9bbec39c38a41a4fb799eb8d79920080a07ad05a1427a096aa0d903ae21b803c7a6,
  0x196997e2431859f2962a4559232924118b23f18ab115622dd96135a9f033248f0b286584e4930bbafda409f89cd83eb349ef9eeb5473bbcc59131f9be34319fa0ea0da538c394b57f2f292d9498bab6db228ed8ea8eb9ed8ec9348299e78e88e5,
  0x1c61a044ba361b98a179f5b937afa4f923c1cbc4c269fabcec47a41ba0b7e8780707b1778995996835b87173b9909383c47a2ee48630983838338137d37730e1749997b079e9ae978bcd79f06d7ae9fa81cb4eba0a4f000a5096d0a47af18e844,
  0x13194897b383c83817607106d7b507c47a6de92295a3aa9592b30a49061777b431538531a00007106d4897b3007c611af4744ae81e3aa30e1b01ac0710a57b27789959969291770c5489315499339af67b039512ab8bb8c3820f23800e7a4da03,
  0x1b99a1d6de923b07abfb329161757b79c79a60a40714997b80c34996de923bacb04916a4e9c70a40711757b7c2579cbcd79f06d7b51777b40a57b20707b1923bc4c3a9fabcec47bbc430bb086b10e7b60a390327c77899692917546393a8f2384,
  0x11b0007c3762b3ac6213a761f39c61d39661b3950001ae1ac1aa4af7ba7a23610c7bc01789a30c21710c116f0c04997b85687a1a10ab688db9d83c9161757b700032d3151aaa550a40712b37b900389a97a9c9b1b38531a34207e4886ed1789a3,
  0x17bd1031a80071a70e11a30d48a0b680003bca3a1b01ae1ac1aa1a40a17bc117970ae534b4b40d50003c33b08f41a57bb3906233af6253b032027f6273b13542d00063c762939438832103a3cd71e3df3aa34506e3d3bcf0a23d97863e17ba3dd,
  0x11a710d1a310b1a90f84c2a5dbc87bca051a57bb7bb3d90a33453c2a5ca5ba5aa59a58bd03906253b06273b13542d038832103a3cd1ad3ea06e3d31af3ecbcf7867742b37b962b3ac6213a761f39c61d39661b39500062232d3151aaa550710a4,
  0x11a90f84c2a5dbc87bca057bb3d91a57bb0a33450a53464af7ba1af3ec1ad3eabcf0003c33bfb1ca3a3aa1aa7877bf3906253b06273b13542d038832103a3cd06e3d3bcf7863e17ba3c662b3ac6213a761f39c61d39661b3950006226287be007,
  0x1c2d7c19348ec91294791e8fa3542cd91da148b245805c4500478383bca3a385357349bd1b2103913b7c277883527d1a8b308cb92d8cd8cc8eba13967a1483c8f58383b08d2349bd19821747c103f14485285103bab2a5fa5e0071a710d1a310b,
  0x113f7c6002bd28b2b588383883850701757c509f8b5174700b237c3ba6b28452ab87c2a3186ca148b288d8383bc3b6a3a385960bd19fcb2103913e7c408116e006a1c1759b21a8b2fb37a0cb03a1483c8f594a8383b0382349bd109f9927c3b4d,
  0x11407c413f7c690fba9a32c298e4bd497390da1488da0abd3b1f8383c93c33bfb1c3b6a3a27aa60a558f407009f7c777ea1ca39a131757c53899989979102ce55c17f895244009892a4c8abb61ab6b9a88d8383bc3b438527a2469a68f4b21039,
  0x19d23139d1926b0c7c92431859629f28219a4b578a589f8978928658909cd88fabc825a5e7539863bf3b98538229152469149c37ca3ff9ab24000987b854ab687a86982324624223e97c13aa613517c942627c77883827a0701797c8009b40b41,
  0x17cbb6a8258a5934b698a68a289f933b688a04afa429187c71797c80717bd6233af32027f0063c771e452c299ec88d893b9da14ae1ac9a5e7877bf95a3c33bfb1c3b6a3a3aa32d31527a8ada550a47cc7021750a8a1492c8383881760a19927cb,
  0x16ccb8c3820f2a4d0004bc4bb4b94b517a83b99006e1af7cf8551708548808699ac8a79ab8a19a49c990d3853134c237a58d1bf5c723327800a38b32427741748f0b0a36b01b35938939b349a0ab735b74c86a141a4972444c7251759b27cab23,
  0x13c7a5e1433e22473e31773e427b3e51ab3e8000a6638f9234cc1288923602e8890a1090fa4c88fabc88d9b0a1a82000054a4af4460a51ad7d12ee47b07993716f093173083b8bb9390836889ab079c90a3c4aa623d34863094802f7b23315488,
  0x19fe8e2ad5b96b42b6cbd79eaa6b0a50701757d38d432706b2f748e0b1bb71747cf1797c8071474bc7a4d1ae7ba1ad7d1a18a044ba361b98a17b937cc17ba6a9d87bf3c8a69a5ca5ba5aa68bd6bd07be6233af31425b32027f32c29a54b76f006,
  0x187701d41f26f425281109a72a7125d31a0973200a93140850086bd30e7b048630948c31b4802f7787c4bbd938938338137d3771771749997d542527a7c87879e5bd8070a6c8d432706b2f7bc7a4d1ae7ba1ab4720086bd30e7aa48e0b1bb7b94,
  0x110d0239e442a2924262894202773270bc3230b300875032d0c531d0a149333048f327499339489315af67d539512a38f11fbc7388108b8c3820f23800e7a4db8b1767cfa6c17ba6ac62bdc4cc4c64c24c14bc4bb4b94b54af9901af7d602810c,
  0x182e00929c32c1259718fc97ab3fabfb1e9f9c4d9eaa790a4a787d31747d60714741ae7baa04a184c73861ab7d74c03734ba361b98a179f59feb97c40c2eb1ebe1a6ba774720086bd30e0cd9fe3aba569dbbe0a76a27bd90a51ab7d702c988b6b,
  0x14b97dc2ed978bcd7daa5358930248408fbcc9c291bc18a0d903af1a46a453601e6a449178b5baebc2be68b3be506d2fa8c3a7b8bec6327f9d9c62c4f39538f38b388ad03198b80701777db0019cd03d7a0a32145c4e96035435185b1427da0cd,
  0x1a832ed978a82753bd836132d1437de0061770aa92ea0cb0392c94aafabe1a8138237c32117817406d7dd2fa48008293792e8cb92c8cca131777db3180e3b2ba80c538e4b2e90a8eca7ba6cbc5b2d909947b97c52c51be7bdbc4f37c8b8a48982,
  0x1c63917baebc2bafb237ddc498c641e01c983882883881a434b97dc3140d8b2b320104857a8082abe686fa7cbc694432c1258eb8ee90aa7bbc5943971967942909a868fca6ca780a134b3c8a69a5ca5ba5aa68a85a84c4ab78c33a70c4fa4898c,
  0x1c498c6b27c2b90385791782aa7d86fbc6a7cbc5a7b8fca86a899c2a4ca784c010591b941c40c3ab4bbebc54a8131427d1ab1770a49843217e005f14074c8869f2038a877a0a321437dea0da448bea0ebcc903a46a453601e699d9c28c398991b,
  0x109f7e37e0b2b8fca89320104a804bc7e1c53bf08c3a78c638990a3befbee9e6bdbc4f3141ab98c9841777e221d9c89d18ef89ba8a8f7bbfc55be1a791770a406b4bc7e104f9aba379f2a0e99d989888ba8886beda46bec943a458c48ee942bcc,
  0x1402a8c24118b23f18a9615622ddc28a4cabaab6be1a8b35131ca617e50ae8b4afda4032372b9889e4b7b9baa0b9ca4c638382b5cb23e87086f38f32da7c9b98298a04930b7c42c55c4da799c300816f7e49d2700a0a898c51be0bd817699006c,
  0x117984496923f16724116fb82a110505552b313b0478872431705572bc13d04fa370388267e5a0e99d99ca46a5390358930227c70599ba36a7d93e839a6ca4ca7c938939afaab6bebbf199a38238031c31417683a99985938f7e606b9ab96313f,
  0x18e49d1a8a8398eca438ed8eba8d16f7e48e789e8e88e6b9e9187e39b91777e2be686fa7ca2da7bbf2a78a4ca6ca838b3c42c1cc3ab00b72ab6bebc54a7995798506c7e86f9b0f34c6f2b13a4c90fc29be196834831c31813e03c0367e72c6559,
  0x144d35117499203c9327e949e13aa9004f4532baa8fa8c86e86a845c28558a8ea4b7e79f2821a45a0e99d903a0d8c3275414a44486094480082b6693b8b48c4afda4032372b9889e49bab7ba0b9ca82b4c63835cb23e38f7e682927b1c093a917,
  0x117817406d00809f7ea1ba94b34e872ab80474512b1a8f554169a8c905a8aa8da471ad6f7ab785486a869b2085ea53a0d8c394992dbe6c638ec8ed8eb0a5346a4ca7c9e78e78e88e68a089c85f8993b7bd6bd0a64bee9e6a92a91b76a70bdaa6d,
  0x1ad98a089bbe609f7eabf5bf206c7e8a78a83a6cbf4a4c899b59bc9c58c45b8dc571749857eb30c486094c499378cb8cc8c68ec9474b80e4318261b2741c018c2b8571770aa82a92e32010486f82892cb2ba80c53951c56c51be7c4ba6d3141ab,
  0x1893bb6c31bc3c54a7917717498c03d1427ed0028f006d2f28e48ea9d18e58ef89ba8a8f73b8a95bf7bd5bf69e5bd857f1ab17798c4bc7ec0098abb6187dc28558a8ea4b8a86f2a0d92d44d7e9a539499038f28e48ef8c39d1a8ac63adaa8d9e7,
  0x18fca89a804bc7ec57e19f3422a444703dbf89ae9781427edbe6be5a7bbf28c3a78a83a6cc63ba20a3c4ab78c62c4fa4898c03d1777ee3378b390a06d7ea9098fca89a80c534bc7eca7b57e19fbf88c3bf23422a49aec63a78a83a6ca5ea10ba2,
  0x183cb4bbe199a8c931831483b83a06b03d27d7f12ad44d044a0da444800829378cb4853028fb34c2b645104b17bbf9bd88c931831427d83b83a06b03d1437f070006d7ea8e4a6ca0a898c51be0bd83141ab84996d09f7ef3378b390a06d7ea909,
  0x17e4a438ed8e89178e49d18b3adaa8d9d08e789e8e68a05b39b89187ef1777ee03c7ebbe6bf59eda86a83a78bf4a6c899ac2c3fc43b72b8dc570701747f230299b8fba368ce34c2b64812f945104a5841a8140a11057b143487a096a1437f0903,
  0x1a78912a0a971a478fca77a89923af0bacc43abd753bd84651ac4c17f5002bd20717b7b58a14b72be1a813850a4bfa6b9be6bf58a18a0a8689ba7889a899bbfb04b6cc54a790a4a965561427c04462a43431f01709a37052b045383927d7f116f,
  0x1c43bce9f9b4ea06c571767f778534207ebc0c59831af87f2bfa9348ea933ad88f7a8dc53bf08e4a78a96a474c17f5a77a10af0bacc43b4bb8dc57a557f60c73607a24996de5687a147b07ea2da4cbc0c591777b4af87f2bfaa869348e432c125,
  0x1a99bfe7c04462a414346f00082200903d7f96b99b64bcbc8370b498f1c2d7f20717b4be6be5bf0a788e4a96bf41767f73c8a98a5ac5abfcc62c4fa97471c59af87f2bfa93493389b8f7a8d4c17f5978bcd7f6be6be5bf08e4a78a96bf4899bbf,
  0x186a845249a91a9abd834e85b2462449fc03713e7fc280b508b042502790531dc00022bff7bbbe0bd85905591aaa5500910b7fb8484b413f4b613d4b524775432328a31826531425c42602d41d019419014a4ca97b65abfb1eabcbe199f1400a4,
  0x1722b601ab7f39c9b5c98f9349338a5b698a68a20717b7b58a4e89fb688a089ca973bda5aa68bd6bd0a64bfcc33c01be21759cc7fe0098abb6113e7fca4c843753bd834e85b244140a612467fd04713aa9004f4532ba4512b1a8f554169a8cab7,
  0x1a6d4c04bd88b80587702210902110702010fbdc10cc024b613ea904b5145a9abd82469fc13a10d8037145259d57969fabff7bba62a2cc4cbdc1aa88b8018ca02110702042127831c8567fd10b7fb9c2bfeb10abab6aa4c03d7f917707da9b008,
  0x13bda5aa9ec4abf6c08be21750a480705f140803c07c06c5b10c804a9d4212783762f294fc04ba893f886a39bed979bd497390da9bbd3b1fa10c03c44c3fc58b4bbebbe999a354278add1760a4966009142806a9c9e89d57961aa801a9710fbda,
  0x1a5ea10a4ca1a9fe1acaa2aa1a56c099d7c4eaa30019b0a1ba5ea109f6a4c8209f5a1ab938071acaa2aa1a56c099d7c4eaa046fbcd80617707da9b0088058a69b6b4993a8f28f18f00717b7384a9fa52bc87fe27741a275419273418b58a4ea97,
  0x1c34baaa70bdc9f3a9910d80c4b413a803c07c06c5bae42f2c0427a7c4a209a7a39a13a6c90fc0aa328e48a7b18a9bbc5b17c5cc44c1ec3ab4bbebbe9a5f10d09fa9917680b6edc598d5c5c3b8c5ac0bbf9bd8385176c0a2e890f9b09f68209f5,
  0x1be9a8132c31c9f303c07080e3885d1249395336b237908c38c24990c4c500a5aa6aa2a98aa5a58a84c4ab78b77a9abd832c14298203917780d7908f18c306b3368c24990c4c5007147017680bbed8a7b1890aaa4951b17909c0db97c52bc9c58,
  0x1899bbfc55c10bf1a5fa99c0f35c9469a8945382772b3b9a48a49a98fd3806d8b37c07c06c5bae42f258d1c0c048f527a7c4a31a209a7a39a1317780dbeda9b8e4bd41ab12590d008750a0abd3b1fa6cc0ec03b02c56c41c39abc81c9f9b4ea06,
  0x1ac4ac3a6c0718108a6c0f9c9c5c3beaa7a68a67c12a94befbfcb77c4ea55a9938481107e835c168318ea8a28e589cac35c19d280a177470c5c3b8c5ac0bbf9bd835400907181047017680a07080e934c11c0210d80c9128e4a0a8fcaa4a89aa3,
  0x135b74c85f44c72527d1e6bc290a5d038cc5dc142466d9917aa4ada8a38ea8b3008801ad9b70a6c9d0c0ebffb97c2eb9ab00b72baaa70bdc38592a97c9bfa6131c8127fc13f72427d7cac13c11c02bfe87baba8a589fb60b6a8b38a4ac69d089e,
  0x1c0ebffba2c2eb9ac34baaa70bdca55a990a18142493953375d038cbf8c5dc14aa40088054bc0fc9032467ca27c72544d043b698a68a2b688a089cc0ec03c5fc55c10bf199a178a559c3a611418139a3417b3527600ab01affb3493a27b1c09a0,
  0x1bedc369714c6aa8a5dbc88143848118a6aa4c0fa9bc5cb97c40c3fc55abc9f9b8dbe9a5fa99176815337bf827c72490a5d038cc5dc142466d913e812c11c02bfe141813ada917ad98651ab7e88b39cda6c9d08a6b698eaaa4c0a384811b5ab70,
  0x18bd8bbbb8176815aa4c0fa9baa3c03b0ac3fc58c349f9b8dbe9a5fa9981778bc360368a880dc35a97c27628c099d7c4e32c17714298509f816772c078edc06948c5b946ae42f2945c049aca3127a7c49aba20ba8a399a78861ab125a13a6cc0a,
  0x1b9e9187ea9eda6ca8306c7e80716ee8e4a961aa80182e32caac8170a5aabaaaaa2a98a5ac5abeeaa9a7ea2cbdec5ebd997d81838cc5d5d1249c143953362467ca8658b39cd06d2f1b698ea89eb70bb2a42918816ae292447047a07d4990c48a6,
  0x170c82e32caac46fbcd819c0d534bdec5ebd981b91838797a9afb1b9ae3422a4a10a5e03c818aa3c03bacb04b4bbe1a5f8193179268ef8c3a8a3510fc8c28bd8bbbb84bd8059e7
]

def certLeftp7 : ℕ := 0xc50c4cc37c2ac2fbdac15c0cc05befab1ae1bf3ad6b1ebe9be8b59bd5be3be2bd8bd7bddbdabd5bcaaeaab5accabcaf0b32aeaabfac2bacb97ba3abfb32b9aafaab5b88b81b80abcb76b6fb72b63ad5b51b47b37b25b19abcb10b0aac9b08b04afbaccaeeadfab4ad5aceac1ab5ab5ab4ab3aafaae2e6195854a5727886880faa0a97a97a7f80aa6296515e2a134119d923804a73420a977faa94a9384d7f49e51e6a659d8a7ba77a6b9eda66a86a649daa32944868866a88a7ca7ea7d9fa8bc8bd82ca669e5a2ca34a74a6da70a27a15a6da66a58a639729708f09a6a563e081ca541cc89da09893908114828951a05868337864471893a47866a41a148689808ba084a1489381c89ba3f824a157008c488f89388fa34a1005c9fa9488e490a909899a149f9a15a247809fa88d890a1e358941892a19a17a168bb82e27ca0a868a060fe0d10cda019ff07c81c91a8e089298d8a79514819eb9e989528b8df8649d99d79d68958dd89288f9bf8e58594228bb86802a9cd8a389d8238b68969c65249b98aa8a19c89be9c98b38a489e89695471d87e38b9c48a489e8921ca89986798f8dc86c88d97b48c94d8a59aa9a83828b298197f8949593b92bb9ab9a98fd30c9678979a29a199b83c91699392d8ee9428b391292386b94501d8768730868d48c298586090c88f8f63b90d097697490d90c8bd88d96b2a96f196387b95c89588f3513aa8989539528948dc8e08900948e293c83c9389368e98db93188f92f9281d49258e28938918bc0a08988de8dd9010009188998e48909163bc9089079049028c088e9008638ff88b8f98eb8e689b8e28968948df8dd8db88a8c98628640128b28bc8ba8b283e8a48a289e89c89a89789582e89289084388e86487a87584886d86c86686182a84f84b84183f83281d0091751ac17b4c23b81ac3b529c8093c83ab8085c00a31f25282537530093bd7f87f33ab0a306f24914513d1704546b900935b0fa36f6bc03d0ce3b10a37df7a53886b917b7871437b62534131ab7d97d800743010f71f10741910f0075170007d41ac06f3c23b73b57d26282b27bb7870371ad1427c04bc3be3bd3b83b53b13ab6281421421b14bc09e10e7ac07b0dc7a50360a513f1747801dd1d42f90e40a079610f4af06c7872137533b079009f2bb00638975371f78b74c78810f36b78553430f75321300771f4305170a05bf4ba34e77e17116f47a7782e847374b37d34f0a400077470024513f7650061ba1a809511a3640ef0d971f3cb3dd36b0070cc0cb0ca0c934675b14075175074f74b26b12838f16509f73d73b59611a7350d944121073823f5257027877530302ae7324bc5c10001ad1416287bb27f06f78714575321010d0083853687021780a17230a172200021d3122b320d4c200506b31d0a817507071900820a0087167150a000036e48913e00827d09f29d1272ed70c04f00535c3532137031761427081730b738311c34870630b09508c58d06b5c54c04254261b508106d06c07031e4551400702dc06b09800475300003c03c00407040340440500503c13e31e3422ed07624124324514212711c38737e2b31770080560552c940635134a06d71f06b06a2d42dc3572c105f0586c910e3c930e1ad0a40a410e09f0c31743631b81c06c217417930d30c30435c3530f12bb23e37f3763bf1ad00a0b81d81d71d01bf32d32e0060ae06a2293700a14241a21a10a52fb31e1ad1766cc0704261c206b0713c40c532d1772291072b22470aa3e42ae09f3133ed27d14238836e1cc3540012d311137503a2493880a13760711792b21c227b05704227210e2080031b10e61ad6dc3630fb0db0a26db3170023120a02332132081fd1f237a35e35534c34321d00b3b811143d43e43f4404423de2d30651aa0a403c31a06d3133803762461420822fa30308c10937c10a42526a25832500a4202f53d807c08641f41d41e41c35630e09f0b03123240023d61b845271e3851aa13f4024004010390fb1070f10e60db0d036836f35d35434b3420033643b23ab3a63a039a3943dc3c612f3e13e03d03ea10e0086d304905f2b22cd03901c0180162612ba0500496c91790582c134c00810b01201126a25845213c1483f71611603d10082a82c23df3cc3ca0013c81421411402a904304252434e34810e00827d00024624317834c14113f03a0396ce09e09d09c17817413b14213e6c90093d240740840940a6c71713d717616e6c578627a6c200607a0790782f56c10036bd00400027d2711050f90060372a403b7523426ac0cf46c00020f69e
def certRightp7 : ℕ := 0x8c2bdfb8ab7daeabdd9afaa3343bfdbfbbb6bd7af0bb6bea870aea628be4bdab76b8dbdebdba658edb97bbab9aabdb02bb6941ad5aeaac1b8fa2eb9cba1abfb9ab8eb89972970b72b778d7ae1211b59ac1b488cdb26b1a843905941b04b09af4277890aefaedadead6acfac2abc868863858ab0834361569905a5831d9f94c1aa3aa3aa0a630719db9e524754ba3f57ea97420a702789ec10da95a63835175a7e59da94a93a7ca47a88a86a06a7ba65a6390f93888ea06a66a7da7f870a7c8ba8bba7a868a629d8a75a29a739e5a6fa6e965866a67a648a795198f27aa5775288f03c3558e6948895a5138b8e4a0a89486c59ca4103d898892868864a4782e97f8bc4818929fa89289c3439d7a2517693886689482e43097913b8928eda2e9fb8e492382e8645174c11ac8949f9a14a1f4b8923a05857a184ae8ba81ca159519be8683853761aba02a001779e288d8df89545590d90c4879ea91c89842a8de9b99da9d88248998e08db8b28d789d9bf2758bc88f1078658a489e88e9378e220e14388d8a98a79c98b28a19c88a68a08989c13568d92330029349338943219418680028dd88f86491f8f09b59a48a49a98fd89098096992382395a0399ac9aa9a83828eb8e293e94499c89088e8ce8cd94494389293482e8e494641e98887531506a8bd09f8659718909263bc4ae9779759729708ba91696c44d34996485495d89786b8f63b98e26de47b8988de8dd89217194193d8c09398b68ee8e042383c93048959306c9238db8928bb31c8998df8dc8d991a0a08e289288e88d3bf09e5b286527c89088f87e88a2768fe2b38ec8e78e58e38978958e08de8dc88d3858638614188c08bd8bb83c84e8a58a389f89d89b89889689489389188f86c88d86987687186e84386786285785084c84284083320c7508098083d837e3b88093b232d0a57f83c417521d3ab5b26b930e3d103c3c41ac5c03ab3943e13e03d20055562c24bd24200031d0a141300130f3a639a4b503c0004c03e13d75252100097d20004af0a53df69e3cc3cb0120113df3cb7d27d21790003d73c43ab3a671f3dc3c67743e103c2460004473753bf3b83b23ab3a039a3941767a534d36436321017547b37c1432c17800431ab1aa35a3565853193421ad4c30d07906bd3d03ca3b427d10e45317231e74f3ea0373481773220a53433e069e6bd3df3cc3ca3c874f36f21335c0f113f07a07907817903903d0034c34b43467382b206c00900546417434f3491733265c04ba4b471510f1b14bd1ae1a91a71a51a34ae47b14207132c43032331a3614cd55014213f3141dd4c73273152af00051740b1481763d83e01090005220fb3683ed2106c93de3c63e13d83d63e03d014300420c21d5c006d1ad1420390a41750025c13850000081110000a159148c1ad0a110b20e21003710720b3433c84c10a81ad09f6c20a40374cd36114345213c4bb4b95be1411ad17413b00616f5ca4c700035b58b48648400007022936e27b27d27716f07000817406d05f0580a403745f48610a3ed3ea07006b10809f23f2412431401421423880a103d46440740840940a36035a4cc4c632d1ad07013d13b4552450005b909f3df13d13b55e45e35b03745845514013e00032d2b31741ad1aa48949807b4bc31b31c27a09f00658b4875895bf5bd4ba34e38e5ca5c63c227c27a17127527327727949259617016f3123895c500827927527316f58548d2ae1aa17831a17958d0024203c84985240085c44c034c00948c71f52400358c7872b31ad2295c55901070380373564c203c3945d00031f20a224703935000a45444d27413f5bc09e5884b827d34d09f4bd4b40a403d58c06c06b48938a38338137d3775c65bf5bd5b95b33842b23be4c32a72a92ab2ad2b12b535745b1ad10e00848900206b38537c2ae1aa17148148517300438010e17931a31459227c27b07127f47b48027927527727337631517517348848e06a06f58a27a00038b24614224323f24100135035534f34d3493434bc4c14bb4b94b54af0a009f3bd3b83b73b53b13ab0a36285177bb78703b7531ad0a45c013f14145145914210910b10741d55745245013e31c14145434e10e00410910741f4192ba04f52810d24123f14521055155875321300703671f20f20d20b03914113f00035134c14203c32000417900924535400503c13d13b03d17317116f17a17600514414044c24624923f24124324514300617b17817427300027c17517817317116f47a07100030f10c6bc00500332131c00800103d3d100034823f3422b0346008534

def expandp7 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 2076 then sym :: acc else
      let shift := 12 * (sym - 2076)
      let a := (certLeftp7 >>> shift) &&& 4095
      let b := (certRightp7 >>> shift) &&& 4095
      expandp7 steps a (expandp7 steps b acc)

def unpackp7 : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | steps + 1, w, acc =>
    if w = 1 then acc
    else expandp7 4 (w &&& 4095) (unpackp7 steps (w >>> 12) acc)

def certTokensp7 : List ℕ :=
  List.foldr (unpackp7 64) [] packedp7

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsatp7 : ¬ FormulaSat formulap7 :=
  check_sound formulap7 ((List.range formulap7.length).map Nat.succ) certTokensp7 (by decide +kernel)

theorem lowerp7 : ∀ s, HasCircuitSize 4 fp7 s → 5 ≤ s :=
  size_of_unsat2 4 4 fp7 rowsp7 rowBoundp7 unsatp7

def fp6 (x : Fin 5 → Bool) : Bool := (4007706624 : ℕ).testBit (tableIndex x)

def permp6 : Fin 5 → Fin 5 := ![4, 0, 1, 2, 3]

def permutedp6 (x : Fin 5 → Bool) : Bool := fp6 (x ∘ permp6)

theorem depp6 : ∃ x : Fin 5 → Bool,
    permutedp6 (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ permutedp6 x :=
  ⟨wordInput 10, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp6_false : (fun y : Fin 4 → Bool => permutedp6 (Fin.snoc y false)) = fp4 := by
  funext y
  revert y
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp6_true : (fun y : Fin 4 → Bool => permutedp6 (Fin.snoc y true)) = fp7 := by
  funext y
  revert y
  decide +kernel

theorem lowerp6 (s : ℕ) (h : HasCircuitSize 5 fp6 s) : 7 ≤ s := by
  have rotated : HasCircuitSize 5 permutedp6 s :=
    Rename.relabel_size permp6 fp6 s h
  have nonconstant : ∀ b : Bool, ∃ y y' : Fin 4 → Bool,
      permutedp6 (Fin.snoc y b) ≠ permutedp6 (Fin.snoc y' b) := by
    intro b
    cases b
    · exact ⟨wordInput 7, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 7, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 4 permutedp6 s depp6 nonconstant rotated
  cases b
  · rw [eqp6_false] at reduced
    have := lowerp4 k reduced
    omega
  · rw [eqp6_true] at reduced
    have := lowerp7 k reduced
    omega

def fp2 (x : Fin 6 → Bool) : Bool := (18229718074599145472 : ℕ).testBit (tableIndex x)

def permp2 : Fin 6 → Fin 6 := ![5, 0, 1, 2, 3, 4]

def permutedp2 (x : Fin 6 → Bool) : Bool := fp2 (x ∘ permp2)

theorem depp2 : ∃ x : Fin 6 → Bool,
    permutedp2 (Function.update x (Fin.last 5) (!x (Fin.last 5))) ≠ permutedp2 x :=
  ⟨wordInput 21, by decide +kernel⟩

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

theorem lowerp2 (s : ℕ) (h : HasCircuitSize 6 fp2 s) : 9 ≤ s := by
  have rotated : HasCircuitSize 6 permutedp2 s :=
    Rename.relabel_size permp2 fp2 s h
  have nonconstant : ∀ b : Bool, ∃ y y' : Fin 5 → Bool,
      permutedp2 (Fin.snoc y b) ≠ permutedp2 (Fin.snoc y' b) := by
    intro b
    cases b
    · exact ⟨wordInput 14, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 14, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 5 permutedp2 s depp2 nonconstant rotated
  cases b
  · rw [eqp2_false] at reduced
    have := lowerp3 k reduced
    omega
  · rw [eqp2_true] at reduced
    have := lowerp6 k reduced
    omega

def fp1 (x : Fin 7 → Bool) : Bool := (340266789792571985983944602274446180352 : ℕ).testBit (tableIndex x)

def permp1 : Fin 7 → Fin 7 := ![0, 6, 1, 2, 3, 4, 5]

def permutedp1 (x : Fin 7 → Bool) : Bool := fp1 (x ∘ permp1)

theorem depp1 : ∃ x : Fin 7 → Bool,
    permutedp1 (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ permutedp1 x :=
  ⟨wordInput 41, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp1_false : (fun y : Fin 6 → Bool => permutedp1 (Fin.snoc y false)) = fp2 := by
  funext y
  revert y
  decide +kernel

theorem lowerp1 (s : ℕ) (h : HasCircuitSize 7 fp1 s) : 10 ≤ s := by
  by_contra hsmall
  have enlarged : HasCircuitSize 7 fp1 9 :=
    widen h (by omega)
  have rotated : HasCircuitSize 7 permutedp1 9 :=
    Rename.relabel_size permp1 fp1 9 enlarged
  have nonconstant : ∃ y y' : Fin 6 → Bool,
      permutedp1 (Fin.snoc y false) ≠ permutedp1 (Fin.snoc y' false) :=
    ⟨wordInput 28, wordInput 0, by decide +kernel⟩
  have reduced := gate_elim 6 permutedp1 false 8
    depp1 nonconstant rotated
  rw [eqp1_false] at reduced
  have := lowerp2 8 reduced
  omega

def witness : Circuit := ⟨[⟨.and, [5, 6]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [11, 12]⟩, ⟨.and, [13, 6]⟩, ⟨.or, [14, 3]⟩, ⟨.and, [10, 15]⟩], 16⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fp1 10 := by
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [FanInTwo, witness]
  · decide +kernel
  · decide +kernel

end PEqualNP.Outside.V_meta_107523__k10

theorem PEqualNP.Outside.V_meta_107523__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340266789792571985983944602274446180352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340266789792571985983944602274446180352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_107523__k10.upper, PEqualNP.Outside.V_meta_107523__k10.lowerp1⟩
