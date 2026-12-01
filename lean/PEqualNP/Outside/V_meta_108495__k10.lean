import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_108495__k10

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

def fp5 (x : Fin 4 → Bool) : Bool := (64672 : ℕ).testBit (tableIndex x)

def rowsp5 : List ℕ := [0, 3, 5, 6, 9, 10, 12, 15]

theorem rowBoundp5 : ∀ r ∈ rowsp5, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp5] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap5 : List (List ℕ) := enc2 4 3 (rowFun 4 fp5) rowsp5

def packedp5 : List ℕ := [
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

def certLeftp5 : ℕ := 0xc8d8f31d638c678a712e14c277b6f55f0c157b6f8e17c2b84f01610c0b7eefce04bf57bef6de958a0e5485ad2670620c801b5a002081600084f15b2c50da7204d07f4beb499194027c258931240fc85cfe1fb0044c5692c80da1ad082113ea9249dcbe804859224010cc1a51cbfe97c0020025b7fe98002a544d69680024e47c8d2ef9cd4cc995325ac206fe068bf64d8ab5563f2
def certRightp5 : ℕ := 0xc557831de39c6d886f4e15c2d812f5df9c0b7ef0ce18c2d85309611c1782b00605bdb7c25f5ea48899482a648207209c8344cb042d6809200a7d0023e4736b1372641a6951ff9fb3ee4bcfe9f926b18a2c3900cd0060024e47c9adccc6171ab45ff26b0d2e69659333f60096286d4d4ffc98806bbe66c9b2d62772f9fb2d2590afd2d00739e41c1c800008d5401b23406804ff939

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

def fp3 (x : Fin 5 → Bool) : Bool := (4277192704 : ℕ).testBit (tableIndex x)

def permp3 : Fin 5 → Fin 5 := ![4, 0, 1, 2, 3]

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

def fp7 (x : Fin 4 → Bool) : Bool := (65224 : ℕ).testBit (tableIndex x)

def rowsp7 : List ℕ := [0, 2, 3, 5, 6, 8, 9, 10, 12, 15]

theorem rowBoundp7 : ∀ r ∈ rowsp7, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp7] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap7 : List (List ℕ) := enc2 4 4 (rowFun 4 fp7) rowsp7

def packedp7 : List ℕ := [
  0x183135534634223e2417182ed03c46844703e83683583483383214347283134f34c34223f7172253420e483082f0005b23aa1ad0a571600b2b14b32b544982e82d82c2af4b282b82a1ae4bf8290a582817c21082717b20d17a20b179000212826,
  0x105384384245130484100035234c34683b13e03971b04e840a4130445005500034c34903c03a83e83d04113f04013d03f13b4c54462ed00034283c83b03d71983a03f13b4c54462ed03c83931d0392f313f46c83483814347383755d1a954e186,
  0x1850a4284d82a8288295bc3b42ac2aa2a82a61b00a573124634c10582f0005bc4b90a51ad73008014084c07f13d07e13b07d00083b84b00584a84984884784045884683f71b83e03d71900084534f34c34934634283c14403a14271c00584413b,
  0x184313b05384484145130484200035234c34683b85e00b2b54492af4b22b14b32b34b40007ba2ac2aa2a82a60a485d85c00f10b00e10900d10700c41228c00285b2e132d14682621385aa450e20094dd8578561af1071ad7304b83bcaef851830,
  0x127b49086427948f82927c17974708c17a86308717308617108516f08400086286125c35211b82f1ac0071ab739aef8511af11d85086084e82882a85f8295c23ba2ac2aa2a82a61b00a573a25a31e1192ae4d60005c24bf0a51ab73905513e005,
  0x101241729d31e0b53180a331209148a36d48435b47e34986da4610fa4508886a47a34051786986838738137b37717706b74f14d20c82714e21114f21315020b14c00086700f86610f01010b00e10900d10700c00086548c27200a27548d27748e,
  0x187403c10c86e03b10903a10703900010e87385c03c10b03b10903a1070394312df00285b2e100975000053532c32031a31410e00631f751004a4787086f4242c941e2b700032031f31a31410e0097502c142202810c86e01d10701b41d2af109,
  0x1b12af1a4d828a4ca4b88182f000388a4a0a57542c942502c87e87041e2b71090261070254222c031f75131b0ad00887d2df0052e032d0da4993943210bf31509b48736787c87ba4974f826873af086a00039438838738238137c37b377876875,
  0x13538988975851dc0005b22b3880896348756006895a5489248736787c87ba4934086187438325337d23d37a23139528a5bf2505b923a5b623038625d5d128734f1113490fb3460ef3762265c273a361148380247851a534b23aa88f5bc731850,
  0x18ab8aa8a9a4a8a84103b73c384e8a782a8a68988a58a48a38808a234e75b04414483d04113f04013d03f13b03e0001428a1000a4630e0424462ed0094da03c4768a089f23f472a58241473a5783134200689c89b3b10a5716a56a5589982a37d,
  0x10a54dea558c103c47682a8a0a5d23f472a582414738311ad8c044e71e4358a0006758a5814271c24171823f71734875634e75ba5c37a5902018be8bdaf48b98b84bf8b78b68b58b48b33d18b22b28b18b07548afaf3af189aa5906f8ae8ad8ac,
  0x18d28d18d006d3448c58cfa618cc8c48cba605b339c8c38c88c285d85088da56af189aa59a5f4ae0e58c7a5782957f4654463893432482408c687f03a0a475e4da00887d2df0052e032d08246533f8c58c48c38c24ae0e5826873342758a5eaf0,
  0x18c2a5ea558c782aa65af5a668a84ae0e557e1cb000a4a8dd83f33a8c736114834222485188fa5ea65a6484ea6382a82f03d4de8293891ad0a575f2e586d873a4610fa4518232c0d986a8a08db2451812431808da8d9a628d64983918d58d48d3,
  0x121010c8ef3187663c98ee88e38636f84e8ed58e1f882a3523178988ec48a0b60008eb8ea17709f06b03931f76543610e0048e98718e887086f8e78e68e541e2b08e4a683218e32128e28e146883383283523e75e8e08d68d2a678c409e8df75f,
  0x18f78f631f7658f58e28f431409a31a0ac8db8da8d98d58d4a61a6ba600a53f385088da514cc148af184e36033aa4c84ba6aa62879a668d38c18f327d8ea8f203900800606b76715d8f120b45a20d45b10886e01d10701b5212ab41d2aaa698f0,
  0x18ff03906d76b4163ba3c984e8ee82a8fe8988ed58e1f88a38808fc35376a7668f98f88f78f68f03188ef31e76940a3b43b784e8fd82a38035f8985881e68fa8a38808fc34d76824838035d8fb5881e68fa34c3055541984840a43187668f98f8,
  0x176e35da6e88ca598985881e68fa0004858eb8ff06b34d76d32190713c8e106f45a32a13f46d55f1b155d1aa2429061a4843a6d90584183190424683c14290335276c23290237a34d9015821d434673634d76835376a88aa59834898a6c8a98eb,
  0x18f591432c0d93220c74983918738e2af031a0ac31409a8f486a8db8da8d9a6248e37f8d58d48d3a5c76b8cf913a618c8a7591185d8cb91090f90e8caa740a53f3850af7a724cc148af684e36033aa6fa5fa65af58a88dda6390a83c909908039,
  0x11718f152a2d091b42702f10691a01220d15241729851b29931309247f34b9199025821d49013462f210b50a44a04613c83d47124491819513b05345130455530583e34d76d8f88f94840a48f68f791791648b36fa7658e1f88ed35276c247767,
  0x135577100592e84a84734e75ba7f922a7eaf492ba7d8c892885d927af3af689aa7ca7ba6a926925838a669248f3342a7789677000584913f92307713b076840922921a4176e9208bd91191f90e90da7aa79a6faf834391d9008a9a7787f09f76f,
  0x1342a771770a106d34977245994394294187110d0198e8a88a878e593d3201ac93c8a093ba8693893793693591692c3190a430f08993485e93347b343a858bba84a83a82a81930af3a7caf0a7ba6d83886a898a6ca803493422b3a771770a106d,
  0x120e10c10a945321773459943942941871a878f494459120035577110d0198e8a888e593d93c93b8a0a8aa869163190a430f08993693493347b34392ca898cc85e8c8af485d92ba82a81930927af3af684ea6fa78a6daf0925838a6686a8658f3,
  0x1a8a30f08947b343a483190a491686a8dba8c94a94993394848b94787a770a7e8608bc84d8bb9198baa8b92b93192a9464b38b58b48b376fa6b927b12af6a55a6fa5f925b138a88dda6686590a8c687f240774459943942941871a69a878f0210,
  0x113f46c5631b755d1a954e1868c08313422418c60a43557770ac31b2b09549538ce9429529518a58a483634f30b14147155719d950a7f2471ac94f92293792694e48d0be32177310d0198e88e5a8893d31409a480357a8d5851dc89734977293b,
  0x137709f3d05912004c1958777a6b927925af68a895783683713f46c13d46a55d1a954e1862407748afafaaf9a5f90baf834391d9008a9a4a23e7783e29568c335b3330a13a695590183691e88a3462f313d46aa558d2a6f03731d8a1a6a838837,
  0x146883383283523e77890b8dd8a1834a6390a87f95c0a491700487d2b000929c95341701131a0ac94295495b95a9518ce8eaa489529163130928f486a8a58a48db34f30a94994b92c9349339480392f3a62860a918ba944932a9092995992806b,
  0x10007ba23f1ac14213b0a477b4e220c95f4e920f4e591b94295b95a951247197935a6995e95d85785685d2ad2581a91182ab2412a723f1a71011a30ff2a922a1a50ea92793292b93192a946a92af3a4d554193a687ba23f1ac14213b0a177a8e1,
  0x121116352e2d952a2d05222b591b96842702f9538f594291495b95a9518732471b48e2af0967966a9796332613a85785685d2a724a2ad2372ab2622a926155f1af1a310a1a90f71a71221a5121a968c4a95a744c096196089b77aafba93885a55,
  0x177caef4c13d885fa534b23aa8308518280a477ba98b12a4d83617949182aa5f835832833a6a8de90a1ac14207023f77d4dd86da4630e0e28300a489b3ca09f3ac88e88baf988296a8778575178698684cc4c04bf4ba4b41ab77c96917520f171,
  0x15bc73138611d4c13d885fa538518280a4732a98b1282d82e82b82c1b196f96e96d96c8ae45700087f96b006895afc48736787b87ca493408618743802475bc73138912938311337d0fd37a0f13760e639514a82b82e82d82c38611d1ae0071ab,
  0x1a7d84e9287bb44409f3d09743b43ae1b01ae1ac1aa9734c078077c856aef4c13d885fa538510003c93bd3ba9723aa1b01ae1ac9713674860aa97089287ba5487ca4934086187437a0f13760e638024738912938311337d0fd39514a4b23aa830,
  0x178420d15251b299109012a69417298a9a21010c8ef3127852d042702f52b1718f187991ba9a21020c8ef10778410a962a993b84b80ff0003b73b497397611892b0a08b33ac4b50f70003ba3b19739751011a60071a50ea1a911892b1a30ff88e,
  0x11067888f98f88f78f68f03273233218ef31e78945e20e96945d10a91a78720b78621385a97997821010c8ef1067882c752916c8f187942502b20d45b00097821020a8ef10978700487810b45c10945a8f010c10620b78682745e20b45c87e107,
  0x197d37d97b31397c13a06d03c17378f18624076c14304a24718a54f2f384283190497b31323e90378e4618f120b45f10c78810778420d78a879a9a97a8ef21078b2be42302552716610678810d4608f097a2108ef20d78a2d952f17520c784968,
  0x117013a06d03c79300592e13d07713f07184792198200035b35734f83b13a9854768a0a5824147389f83123e03c9844768a014200593a849a9b3481dc84813f07194f983922982937a4178e35620992689fa6498194e9808de97f48d0bc97e000,
  0x197d98997b3218e398898798617006d13a79491846d24146c13e0058ea2451a484384455d32090584184235578ea9c35a21235620998d59638d98198c4930cc98b4870a816e98a78f8849847878ad8ac8ab8aa8a938f97d98997b321988987986,
  0x1a9e13a794a9d8dc3531f899494917709294a8de58f3719939349488f099299198937a97a8e398898710906d79532492694e48d0bc9708da9548a534f31245806d45205f14283d04813f06313d06245631a44a2f603c79317b99098f98e8a938f,
  0x1a6aa4842502b41e0218de8f039599299198937a97a8e331399810907023e797005a7f92e84a92284792ca6403978e98400099784534f34631323e03c79698a0c516f0cc48e38449238d593209597212357325996a413178ec2464f498403d4c5,
  0x11a81a297399d47214277d8de90a1ac07099c08214271f46533f03c79699458334b36021b3531f858f36f48a0b647e09235620959c3928db9261710cd99b98d99a8da9244923885923808d458a3658d5a5c79532c2e08f5a5f4309992c20092b8,
  0x14930cd9a79a69a58da4c713a8d53272d48ce9689529429a49a38789a28579a19a03c33b72b320e20c1ab87698617210a1088a29452117a085c45f99f943941a47a88a87a6993d00097894599e0071a71221a51214c07809743b43ae1b01ae1ac,
  0x194948b36f93b8d193806d371935af095d86095e85792a9328b992ba6858f9ab3bd3ba3b73b43b13aa31e9a88768750a17a285c45f1079aa95f7a017709a99b8d4a8d9a999ea6920f16c941a47857a879a03c39729a88761748a29453217a1388,
  0x18c4aa090e0003c99ab3bd97231e1ab09f7a386e45c10945a20a96917520f17187086f21116352e2d552a2cc41e2b05222b132613a9679654c63e79b39b25cb27e9b18a738f3889b03833644930cc98b4870a89af1770bea628d3a9f9ac3217a1,
  0x14c713a8ce8d999b3272d49528d49689a48cd9429a294d9a39a19a99b4878a4799e8578e69a03c39723212b39b69b594506b7a685c45f1079aa82716c94193ea478e621385a9799789459b47898f59148738e2af032613a967966a97963857a96,
  0x194934d1e6a8c9a496894899357f3449349b89339a29429599a39a1a4706b7a69b48e693b935a4895e85799da89aa8aa7aa6971afea94b14aa2a55aa1a5f99caf595c96b8de8659a03529989b70043217a70cd4923889a69a71770ac8da9a58d5,
  0x13449349b893300099138338037d37a37635232031a31427d98700606d7a891846d24146c13e83a07792135a21292e59638d9a79a54c713a4930d084a24719e9b984755630b98d92c90b98c85e8a14870ac8ce89c8db9523272d494a9943431cb,
  0x1afdaa2a55aa1a5f8e799c88231529f9a28e495c8de96b9a151d1598659a035232027d9b59ba2117a900994f98324719e9b993755630b92698d94e98c48d0be4870ac92c90b8db85e8a188489caf594a9943431cb94934d1e6a8c8de94899357f,
  0x106d7af87a37606d35e48d0bc4840a18f33808759bd0068da8d78d58d30009bc87698617206b7ab45f10c86e45c10945a99f8788f00089bb00699a8da1770bea628d58d3a5c7a88cd8ce9ae94d9529ad9a99a49ac99da89aa8aa7aa6971aa9aff,
  0x155719d9502471ac94f983a7f93792292c90b85e8a189c92634d1e69943431cb94e48d0be8db94994b94a9349b893399394857f3449aea89aa79adaa6aa98afa52b00878a4c8e789fa649ac8578988e48dea683523202b397c1ab1781720a1003,
  0x194541f7b186e45d10945b20c95f1635222b19659b25bf9bf3644870a820f17152a2cc96788d9b39bb84e9b1935a6982a9b08e485789898ba689ab9a810c1060a19be16f7b00ac9548a58ce9529a431b2b095394295b95195a83634f30b141471,
  0x1a8a84d95d95e92b93192a8b958f7a292887709f7a385799daa8971a94af7af2aabaaaa4ca4b99c96b8de95c86590a87f31e7b286e45d10945b9c593f93d9649c48999c39c21749c17b0870a699bb85786f0009ab3b12b32101ab8769c01708a2,
  0x19ae9158cb9c790f9108c4a95a744c096196089b3ca4be11a31e7b2873af085799daa897195c850b01afdaa2a55aa18828de96b0009989c60ab8d51747ab8ce9529a431b2b041f7b11770be2117a98d78d3a5c7af9bda9f9ac3217a73531f893b,
  0x14db1767449c98cca6b2ad2582ab2412a723f2a922aaa6aa9af3a598829c68dea5790a1aa9c80a17ba7979199024b20ee3122984160121080048e886f41e2b54182a39a39a151d15921078b96799c8f59148e28608cf9a79139668cea978cd963,
  0x1499399aad9ca8cfa619ae8cba605c496089b7baa98a93a55a4c8989c60a57bd0008eb1ae1781aa7be0018c703933a342224a6536114803d4de88f82f8c08511ac77f850b02aa2a59a648987538a98eb1ae1780a57bd000a4600785808886a009,
  0x117709bafcaad9ca8ce9648cd9ae8caa745c49608df7bd0a17c0b03a56a55a4c8989c61aa7be8a39980021ae7c1000a8a87795d31f11a95e85792a92b8b9a683ba3b43aa1ab0020a17c087d2df0052e0826873af032d0da86a0094db8db895afc,
  0x1a93af9aae8de9c68659d29d14d69d09ce9749722ae0a29281ab7c608817674400030e1789cf764879a97963857aa090e9749721ab0039ce73282d82e82b82c0a570c1ae4bf82a8299cd4b40a54df1ae7c182a8989c60009980022b37c2006895,
  0x1882a64aaf48409f8319098fc9d70cc9afa6249238d944a49377a5f17548459720d5911fb82938f3898620709d60da8dba548958929ca499399aad00039538998932d8760717c84df0a44b41ae7be1ab7c62af2229d59d49d39cf8e40027c28af,
  0x151d159a6859759134f3492ae2741aa86217114203c0032117ce034942a4742a2d48e68783262103201fe9dc00059759110c00327b7cd0019db0393049579da83683ea679d98bb9118c49629d890d850aa3a798fdab01415a213d56984b38035e,
  0x1911ab79c7ab6ab5aa0b06ab4a728792af4ac84e9bb8e9b05ab184bb048e4a638659e29e19c009f9ba1747cf57b13c8e19e030fab22f955719e5511902464bd2789df7cd9a327347e8649de9dd882a6496a8e9ab19a231529f9d12771fc8e49a1,
  0x10ab9c2a6898927c2749ba1757d017152a2cc20e96917552e2d53261ba9ea5623339e9a9e836844842ab231d55d1ac2464bd27b1fe3217a52117ce59638d8ba9e89e794e9e69dd9de4930cd9e59e49a69d79598d09d606b7abab99a7a75ab89d9,
  0x197e1727cf1757d09d69a7b089c7b0791eab4a79abbaba883ab18829d18e4753a809ed8f29ba1767d102010685c46010b45d10945b41e2b09c5a8893d31a1ec9ec98098c9eb959279486277485273483864a4b96aa699bb8e9ab106b3528e4487,
  0x1911abeabd9b2abc9c4a92b14a428998a7b05935af837d3538a68e4a6358e1f458b1eb5851d98c1a688ea9ef9be2797d448b9eb27348727548827748986427948a82927c0709ee0bc9445911fe32179e9ec9eb2791d9980a49352277482273480,
  0x1abaaf8a638f032027c2782762729ed1768a227a7d647d16e86348317348017147e9ee8849d182987f9f45699af9d117948f17748a8d79bd48c9f39f29f195831d55d1ac9f032179e84a93c849847a9b07137494992c48b36f83eac0a859d9abf,
  0x11ac94fa88983a7f9379228bd8b88b29f55911fe27a7d69bb93db16a7aaf387984e32179e8e9ab0ab1b1330f9f7900a8027c2782762729ed9f69be3157d731d92c8bdac08b8b0a8b255d1acb099f52464bd8afaf35911fb2af4ac84e27400a82a,
  0x1b168afa52b008e9ab0ab1b1330f9f7900a802442429ed1769f90a19be2467d91a993724000923f468836848a6d9228312462442421429f903c0373557d80099f823f46e1408e10769219204c63e75cb27e38f3895972103272d552f1759c5247,
  0x13809f55932055911fc2767d793c2467d9a86849a9ba7e83e90bb15a73af3ac5ab04479fdac49fcac327c2782729ed9ef0709be3497da0099fa23f4699f084a8479d99b28a78a658b1ec9a29a19b43201fe27a4bd9243889f29f19587d82af4ac,
  0x19219204c63e75cb27e38f38959720da7f9228bd8b88b29f55911fb2749df1da3157d72771d88d999b8d4584353a8d8973497dab1691eaa4af209f7d1ac59f4ab0ac68a1b04a639e29e19b79be2787db8e106f848982922a759b38b89b18b238b,
  0x18e98e79d18e496ba689e19d00707dd0099fa23f4699f084a8479d99b28a78a6a86849a9b83e9114b4a02a013532477d458b1eb5851d92787dbb16b1209f7d1ac5ab04479fd8ad8ac8aba009ffac39ed9b59ba06b7dc9fe5a316f5a21408e1076,
  0x198917a862a037095352df87932d7c88cfb088cbb078c39d59d49d30707dd850ab4a56a55ab0a9d87396a8788e99cf8e78e4a689e19d07de00694aa8c94994893348b94787a7dc860a91932a900a08b37d11ac79daa8b14aabac582aac7a4b96a,
  0x1a0413a7e4a67aca9d98ba8c4a969629e8b0688d88a84e9e79dd9de84ba6dac99e6aafac89e48a32469098fc1717e52f28d244a0469859f000035b35734f34683b9f903c03a13a7e44699f083413b4688311429f903ca040aa970afcaad9ca8f3,
  0x127b17a86217016e10c10a8bf7e81688f62107858f5877a9a31e31210c0020087e71b72400099b92431b156233323f46855630f9e98d289f8dc03732e955acb83135b35734f24603c13b7e6a051b79b92431b156233355630f9e98d29db955acb,
  0x18c4a969629e8b0688d88aacc9e79de9dd834ac99e6aafac89e48a327427290913a8fc1717ea7ab99b99a8d48d58f398917a862a0691a0261070114222c041629c0087e73131d299332220798197f97094931f1f687893458f3718f038b99137a,
  0x19d157e1c99dc8c0ac830e29397f4840a197ea68a0890913a90806d0091737ee1d9a0798027748297e1728637ecac69d19f482937d27486217016e07006d27a7ed00a86427948627748582927c27a2742720701757ec33f03c7e48c5aca9d98ba,
  0x12938658a3909a0900913a7ef50a87e24718310d03210903010701654b2ea4272d34192a68d23222079f09ec98598183e98090baca9139d98bb8cd9118bea9690f9629d8acd4af39caacaa3a569d484e8fd1415a43763448788a1834ac938035e,
  0x110b02241f2b831a1ec9ec24718354b2ea8be4af39c84198c9805b2a0b344ad48ee38637048a0b44870ab9c217498a7ee87857e1c99dc27a7ed1717ea9d78d2b0c985ad1ab99a7a75ad0a61ab79c7ab6acfa60a94af7a56acca64a4caceac830e,
  0x14272d39b8a6e9ea8fa9e934c3048788d28c19db2467e6acb9da13a7ef9d7b0cad1ab99a7a75ad0a61ab7ad8ad7b0db01afdacc8a1a6dac9864a5fa639d189830e293a68a0d862a0c0097f076c9faa0413c84c5218661070161090214192a6843,
  0x1adaad9ac9864a5faafac8000a0d862a0f00227a7f178e8bc8baa0a9e88ee9e78fe9e658e1f49e4a071707ed27b1c931229c41701110686e02257f75e41f2b83422ea10d0321090302771e131a19e55630fa0492d45806884944c04c241a0e183,
  0x19dc8c0ac8ae02742729098fc8ef1717f27e731378e9ea9e9a049dd8f98f731f1a6905ad48ee8fe58e1f48ba8d28f5a079e89db8772771fc9e7acb8c194e9e69de13a7ea2467e59e59e41707ed9d7b0ca03adfadeaddadcadbad8ad7b0daacb02,
  0x18d2b0c9dba03adf9a79aeadcadb9c79e3b0da7ab0e84bad9ac9a5f9dc8c0ac8957ae08ea862a0f8e17f33c98ee8ed8fe35231758e1f68ec31e7693191e49b8a6e8fa34c3048d29db9579da13a7ea2467e5a679d98c496285088eaa384bad9ac9,
  0x19aeadcadba969e3b0daacab4a51acca64a4caceac88c1ae0909a098ef2477f51a6905ad488e84e8ee82a8fe89858e1f6ae08ea8fc03931f7f43c98ed8ee3523173863708ec48a0b431e7691740063191e49bd9b8a6e8fa34c3049da9d71717f2,
  0x1ad7a95acd8738f5afbb0eadaa4884ea649dc82aa5fa639d127a7f1898000a0d862a0f00231e7f700583713d46a24076c83483190424623e14213e13a9033527f61985553058bb9d88fd38035f5881e491731f7f4a9c13b7f39598d0a03adfaca,
  0x191990210b50a9013467e413c83d5a4970949934a768ed3527f623f19355530583e8bb9d88fd38035f8f95881e49d71717f28f7917a9c13b7e69599d6ad2a060717c88cf8c59a7920913a75ab89d98cd9112477f532c2e08cb8c49c791f90f910,
  0x113b7e62477f58d0ad48ee8f58fe87758e1f69dc27a7f1ab991f9129109d996231e7f70097f0959ad19ae8bd8ceadb9e390ea60a94af7a7984b82aa5f89fa64898a638a3909a0c0021767f97e383223e7f600099784524614213a90313e7f87e8,
  0x12b37fa61b40562b4046213ff61f3fe61d3f90009e1a0c7fb2e032d7c88f58730094dba480707d286a1767f98cfb081ac79d8cbb07aa8affafd1af4b4885a55a4c8980037de9d10009e1a0c2b37fa46d242a0546c23f46b2451a413e7f8905a9c,
  0x143837634675244b06e43e61b40562b4046213ff61f3fe61d3f90001ac1aa0a47877fc79d885aa87bb4440a33cd3bca16a15a14ae1a113f46233f530e2926253f60064323422ec6273f71ad455a1003a4383763461af45775244b06e43e7867c3,
  0x11ad86216e0a113d7ff5a214083a5698349d183117814213e13a16f7fe79d1af4b4aa8b141b1a1cae2a1aa197fca180a4a174571ae79d8859759767bb4440a33cd3bca16a15a14ae1a113f46233f530e2926253f60064323422ec6273f7a1003a,
  0x1ac327a1ad8629f90a113a801470242a0546f23f46e89f9f883124603c14180087a37606d34c9e59e41708637ec9bd9d69a79ae9a59ad956a1f996a1e92c9f4ac0a1dac2a84919ae3ac1a81afe91eaa4b00b05af88619d1a6345f07790700027a,
  0x1a81aa590caa4a8fb0f883af8861a6397f4840a100027a1ad8621409ef1738050069ee17974717b990440a8c94a07137494993394893400038638037a27e27c27a27206d8043884930cda5c34c9e400038f37a8751718027ff9f016f7fe834143,
  0x19a79a595699695595716f0c348e37f9135c63de4c3131357325b0ba1daf49198bea83a7dafeaaca52b00b05af8861a639950009099c08a213b80606f98213a80191292d9b39229b18bd9b08b88d18b292c06d35e3897aeac0a1dac2a84ae3ac1,
  0x171a45b07145906a13e80113b806173805a5c80414180027b4509f4071a28a2744f24744eb0ba858bba849198bea83a82a81afe3bea26a16a25ae1a24ae4a1aa22a2196ca209fdac4a009ffac39099ef71f8078029a699a8d58ce9528a434f30a,
  0x18d3a9fa1fa1e45906a8d992c8d485e8bc8cd8ba92b94d9290a08df71690caa488ba50a5589782aac734971a787ac49fcac35b234c9099c089603c13f8089c10c38d78d948e37f8d38d49139ae8cd5c63de9ad94d4c3131a1f897357325a1e349,
  0x1878a6348a0b48f027ca2913e13a9ef07006b17580b7898f587700379e8f032732332131e8e300880a2073231b459238055f327b0b913b0a5c63deb0990c88ea8fb0faf8a634c313100045b27b8ea8a23568090719829129b39b19b098b9af8d7,
  0x131318a55630b35680993c99654f2f19d98a09fa45f07745a07044a046a049b2a863201fe924a9fa1fa1e9079f08495bf9bf364a9b31f1f658f36f9eb2794862774852754844870ab9119c48999c39c2b0ba85a5bae5a82a92a7ab12a59abab13,
  0x19de9e517086380b16f7fe13f80813b80692c9f485ea1dae6a5b8ccae5a7d9308b98afaf3a59ac78a1b0486171f807143ac39099f689617280c91a02610d01410b0131070114222c041629c00880a3262105963899ea9a79a531a19e55e326956,
  0x196c8aea2b9fb9099ef17680e3259959128368489b383e9229b19b09119c48999c3a7e8ba8bd1415a497f97e90bac29298b85c5a2a7ae17280ca1d84d8ccae5abc9308b9a73a5aa72b0fae7b04a638610009099f689680d376a9fa1fa1e9079f0,
  0x1a658c03c8a30ae4a2fac48aa9fb0a51ad8104db86d007a2e80786b30e7c59c90707d29d117680e8cc5b38b48b37fb0037deaf9aae881a17a57a189c880f00694aa8c94994893348b94787a80da1d861a89aa7aa6aa93bba25a2da24ae4a1aa2c,
  0x13f56253f66273f730e2923422ec3763466294163ba3cd00643203a43806e43e0a2444a1075244b78644c61b40562b4046213ff61f3fe61d3f9000a3177f1ad810885850b02a420001ae0a57ba81114836033a8d28c734222485103d4de88f82f,
  0x19ee0a581127d7b39f4b0896ba34b07abaa5fae8b06b02ae9a3509f8172e586d96687386b8c410fa450e20037c48c38578c2a98a93b10a57a360a44af81674727d491ae8a35a3477e0714df1ae8110a480f1794511ab453a107bba33a323f4623,
  0x17b3a34abaa5fae8b01afdb10865a3538981900694994a94b934948933884ae800038638037a1789c006d8180c39af8d748e3849441734825932055911fc2769df1f69d62791f458f3719139a7949934959a0690f9c7a764be11a31e7a31aa80f,
  0x127d7b3a3409f3d15c5a2a8199cda5fae83c2a3aa16a15a14ae1a24a39ae2a38868a379df1fe2771fc2751fb9242791f43217a6a5c8189bd58f7a231f11a86091984dabd0027c09469310a08b38179f493595e4af8161aa80f0a58119ee96b27d,
  0x1a3b000a3c4df1ae811a377bba33a3b9bf7df17709b8ca9cb9ae8cd9649e3acd8c39d59d49d39cf95e4af816aeba9daeaa93b10a369c881b0a117281893395991906b7a692b9469ee935963a8995e8b89320027c09318b91aa80f0a08df81196b,
  0x17fd55d31e1ad0fa3550c134909d9ca9cb9ae8cd9e390eacda99a40a0ba2808a3432e68a09f845806ba3f8a19842431a32411a223f1a113f06313d06213b06155a314456313aedaecaaea6daea3b0a3da39ae2a3335334d31803781e80f1ab81b,
  0x106213b06155a314456313a4181f3610dc4993993520b748a374a768cf4be11a3550c19ca9ae9e396390e8cb31e7a3a997c0a3eb11af5a32afbb0eb10a3600282071f46533a98423f1a855d320aeda37834a3200036035432103981f1243219ed,
  0x118c5512fc34909d9cba8d9a999e935857ab281e3520b734c0a534208a48a3744843629c995da898cc92aaa69309288e49ce002820a3eb11a5d8dcaeab0eb10865a363218211ad55d31e8a09f845806ba3f2431a32411a298423f1a113f06313d,
  0x11808e08d68a19842451ab23f1a855d320ab281e3550c13520b734c0a59ca48a3744843629ae95da899ad92aaa68e49ac34208a9c98cc9309289ce002820321821a3eb11a5d8dcaeab0eb10865a368221819502471822431808e08d68a198423f,
  0x135a48009d8cd911acda99823a171ab822b11ae888b0a3ae2a33825a2808a8cc8be9308b9a171ab822b11ae83abae4a330a1823009247182243
]

def certLeftp7 : ℕ := 0xb15b09afdaf5af2aebae9ab0a51ad5ad2ac0abea92a61a60aaca5fab3aa3a93aa4a42aa4aa5a72a54a73a8fa59a64a52a70a64a5ba50a50a4ea48a43a3ba3ca379cd8afa31a328a18bc92b96e8cc96ea12a088c59129ae8ce8c484b8349109e38ca850a0a9598d0a069d99628c090d84e95791282a8988848849ee8ab9fb8bb92a90b84d8be93293182a8649208ce91f90e8ca88d9d18398e79cd8c08829cb90c89a8c89309758cc93193088e88c88582a90d9ad99588298584097789b8af96491096291e88b8b991994688a89a94d94b93293584d93f8e69398608ba92b92a92986884885e92990b8a18af84e8828c69158bd8c98af88a88788982a8fb83490085d8348788688c58de8a18dc8818d78cd8c988384f89f8bf8ba88c82a89d86584f84e89389088d88b84f88888684e88488287f87a87787186b85885485284e83f5b20054dc3ab81d81c3bc0a341381a1ab0708150008138123ab78771f3af17b7533891ad47b1773bc3b53ab62827f17b44712631c3470a36282b27871aa7fd3bb3b63b53b03af62844a00854a1ad09f3763c909f27b00a7e92417e37df5b937d27d14317178714300046a13e4711430a13777d53885c44c100509e7d21aa1da00a1b332a3a523234c0bb08e3d11ad17845227b5a358645030a0531103b77cb7ca39e2273471787c70037c57c47c336c35a37e3470a43e37b30083b135209916f1723830037ae3837aa00319d35f07017a0a17a53de3c327337f0062683d51243bf20a0f81ab27e0063e710e4622b11634be45979e79d7980980ab00317835732e06f1d434d38b3867871457531ee3690c317337d27d1781747927901a93253843570c509838923e34631f0003213237827813bd0a23b177f0066287bb17b06f77e44a20d03412f14510e0f81243be5c409e2110e310477951f50900235505a13c0763690203c34f40091aa37b3b10a109f08e0b434c06c3a700337b00800416b1591582c329f19000018f18e76931d2f929337035e3cb3b939e41305d06a0013ca3b83a60033a12000e437713d31c32e13c3e242a1432404591092322437690b63c92e52731310fa3d93da3d03ac4232ed27d1780700692453173550393a50f075309f37124806d3b71060281682bc2bd0000be38909f00871e00525e11c1a627d1ad4320182922c229e28c31576413b17f0a545276043b0060a80990bc0bb2eb36435237600100233f28925223c2273ec3bf3ad4bf2e61ad1473eb00339d44e75d06d0e512611c1060f039d3d54b94b35b30a009f2681af0a541c78724914503b75300075c2523651ee1102b306b75900943d4754747580a144723c4580fa06b0aa0bd0ba0973c63b471641641040a4033fd4aa4ab4a84a944844244144b4551ad07000400337935506b43743643517806e75375202c02b02302010b00028c29144f41300074e00474d44317517674425e3ce73673210d00510f00730e4530071441431421413f342f3f843124813f71f05a04f06930a0363520460642f23162f803971a14123e14213d0372ec46f00546b43c46946e7523a14d74af4ae4b14b044c78670c20f709
def certRightp7 : ℕ := 0xb0bb0aaa48a1a52aeea8ea42a52ad6ad392cac2ac19ae9e3850ab0a6aaa4aa4aaca8f850946aa3892a94a52a8ea78a73a71a5d8bca5aa51a4f879a44a3ca3ea3ba37a3284e88288390b8bea238bea1ba13000a069a78bd9d98cd88a84e9c790e9628c98bc9d69f4a039ae9e38838c984b9959208dc8819cd86484e98f9008bc92b85e8bb8ba92b92a8e99cd8c59ae8c49109e38af8dc03893582a9d19cd9cc91e88584e9469769199328b98af88d84f8c89629ae9558848d293600009e85096591f8ca85088d92984d93188c84f8cd94c8cc93886094093e93a8bc84d8cc93293192f92d92c92a84e82a91e88b8a191c86091290d90c88b88688890b84d89f1438c88828794138d08c084b8348c08d88ce8ca88485088206a8bb88e84e89e86788b89a89489188e88c88a88988788582a88388006c87887286c85985585384f03639e14003d4031780a542a3f88120700000001798127537bb42f44c43540a7c344b2682723477444234163fd3f87c34434414c135507144844744c7c30001ac41c41641040a4033fd71e09f17f2b30a42274bf1762b327806b00923f0713b123c43b7c700675943b45524114024528c1763892733762683d513c0a11771ad31427a32255e4b35b637a48d47e5c40001aa05a00a14113f71f03745034e4b916f2750a15b237600027d0a447b09f2b248748148d47a1785ca07020c4b437d48100617625206b17338920b0702455890a11ab1782104c24ba5c738b16e3885c44c13c34594b52b338e1705ca4bb10d31b5230001073151aa23f17317575227d75235b45b34758338f38944244b43c34e58a48f00638331323e17603714324145a59258448f48138b27d35232143671e71e1a31a90000a43b70a517244843144c4421af75300842b32232c31a3143204ba3d03d100830f3191ad10d10b06c1264534c745f48641f5be1092442435905b817316f17117547f3705b700848c20a10620d21120f52851c31400224524300555c55000948b4855c35bd5b345514113f0364bf4b94b30a00a53544af59006a45845e35a4c63c276027d20b00437b00931831f5c300938a3563484c25c64c04b43be03d0001ad09f45900955b35703c5b74b275d1ad3865bc09f5bd4b810d21142352700432000017820e0000085c24be55a2b324771f10b00742441830f31b00300524100375334303b17616f17517317154a48648048c03806a03d39438237c3775d05be5b82b203723e3604cc09e0a171f14300234335435334d3474af4c03ca3b83a639e0035c54bf7323bc44144b43d43c43b4523885bf38358b4bb0000a14472462492452431430030a35b97874b509e17317516f1714bb4b55b23bb3b63b53b03af2ab2ad2a72a91b117b06f78775327d17810a00048d48100221310f00717a07017743010b10910d10700400800300571f74e74d51710c41327f00617847b3874be0391af00400043743643571f1aa1a91a71a51a34cd3c83ab62838100546413b14113d45231c35513d14144b45744c00113f00524014400500103b14113a13f14513d1410004ae2b02a92a72ad2ab7bb0002b2008534

def expandp7 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 2086 then sym :: acc else
      let shift := 12 * (sym - 2086)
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

def fp6 (x : Fin 5 → Bool) : Bool := (4277192832 : ℕ).testBit (tableIndex x)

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

def fp2 (x : Fin 6 → Bool) : Bool := (18445898553306939392 : ℕ).testBit (tableIndex x)

def permp2 : Fin 6 → Fin 6 := ![5, 0, 1, 2, 3, 4]

def permutedp2 (x : Fin 6 → Bool) : Bool := fp2 (x ∘ permp2)

theorem depp2 : ∃ x : Fin 6 → Bool,
    permutedp2 (Function.update x (Fin.last 5) (!x (Fin.last 5))) ≠ permutedp2 x :=
  ⟨wordInput 7, by decide +kernel⟩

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
    · exact ⟨wordInput 7, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 5 permutedp2 s depp2 nonconstant rotated
  cases b
  · rw [eqp2_false] at reduced
    have := lowerp3 k reduced
    omega
  · rw [eqp2_true] at reduced
    have := lowerp6 k reduced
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
theorem eqp9_true : (fun y : Fin 4 → Bool => permutedp9 (Fin.snoc y true)) = fp5 := by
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
    have := lowerp5 k reduced
    omega

def fp12 (x : Fin 4 → Bool) : Bool := (64744 : ℕ).testBit (tableIndex x)

def reorderp12 : Fin 4 → Fin 4 := ![0, 1, 3, 2]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem sameTablep12 : (fun x : Fin 4 → Bool => fp12 (x ∘ reorderp12)) = fp7 := by
  funext x
  revert x
  decide +kernel

theorem lowerp12 (s : ℕ) (h : HasCircuitSize 4 fp12 s) : 5 ≤ s := by
  have renamed := Rename.relabel_size reorderp12 fp12 s h
  rw [sameTablep12] at renamed
  exact lowerp7 s renamed

def fp11 (x : Fin 5 → Bool) : Bool := (4293970048 : ℕ).testBit (tableIndex x)

def permp11 : Fin 5 → Fin 5 := ![0, 4, 1, 2, 3]

def permutedp11 (x : Fin 5 → Bool) : Bool := fp11 (x ∘ permp11)

theorem depp11 : ∃ x : Fin 5 → Bool,
    permutedp11 (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ permutedp11 x :=
  ⟨wordInput 3, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp11_true : (fun y : Fin 4 → Bool => permutedp11 (Fin.snoc y true)) = fp12 := by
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
      permutedp11 (Fin.snoc y true) ≠ permutedp11 (Fin.snoc y' true) :=
    ⟨wordInput 3, wordInput 0, by decide +kernel⟩
  have reduced := gate_elim 4 permutedp11 true 4
    depp11 nonconstant rotated
  rw [eqp11_true] at reduced
  have := lowerp12 4 reduced
  omega

def fp8 (x : Fin 6 → Bool) : Bool := (18446742978237071360 : ℕ).testBit (tableIndex x)

def permp8 : Fin 6 → Fin 6 := ![5, 0, 1, 2, 3, 4]

def permutedp8 (x : Fin 6 → Bool) : Bool := fp8 (x ∘ permp8)

theorem depp8 : ∃ x : Fin 6 → Bool,
    permutedp8 (Function.update x (Fin.last 5) (!x (Fin.last 5))) ≠ permutedp8 x :=
  ⟨wordInput 7, by decide +kernel⟩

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
    · exact ⟨wordInput 7, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 5 permutedp8 s depp8 nonconstant rotated
  cases b
  · rw [eqp8_false] at reduced
    have := lowerp9 k reduced
    omega
  · rw [eqp8_true] at reduced
    have := lowerp11 k reduced
    omega

def fp1 (x : Fin 7 → Bool) : Bool := (340282366524796441984608255200557268992 : ℕ).testBit (tableIndex x)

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
    · exact ⟨wordInput 15, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 15, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 6 permutedp1 s depp1 nonconstant rotated
  cases b
  · rw [eqp1_false] at reduced
    have := lowerp2 k reduced
    omega
  · rw [eqp1_true] at reduced
    have := lowerp8 k reduced
    omega

def witness : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [9, 6]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [6, 11]⟩, ⟨.or, [12, 2]⟩, ⟨.and, [5, 13]⟩, ⟨.or, [14, 4]⟩, ⟨.and, [10, 15]⟩], 16⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fp1 10 := by
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [FanInTwo, witness]
  · decide +kernel
  · decide +kernel

end PEqualNP.Outside.V_meta_108495__k10

theorem PEqualNP.Outside.V_meta_108495__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366524796441984608255200557268992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366524796441984608255200557268992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_108495__k10.upper, PEqualNP.Outside.V_meta_108495__k10.lowerp1⟩
