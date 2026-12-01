import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_108203__k10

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

def fp4 (x : Fin 4 → Bool) : Bool := (63720 : ℕ).testBit (tableIndex x)

def rowsp4 : List ℕ := [0, 3, 4, 5, 6, 9, 10, 12, 15]

theorem rowBoundp4 : ∀ r ∈ rowsp4, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp4] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap4 : List (List ℕ) := enc2 4 4 (rowFun 4 fp4) rowsp4

def packedp4 : List ℕ := [
  0x17cf7ce7cd13f40113d3ff1414041434087c33427cc0057cb14145e13d45c4462a47ca03c0017c90372a714340a7c87c72427c67c57c42a37c334a7c22467c12406af1f03420cf7c07bf0005b23aa1ad7be157a3015620d15520b1540002127bc,
  0x17e07df7de44f2b20007dd34a7d17dc2a403c40c7db7da44703d24340a24540b23f4082414097c334230e7d9000a32a315167d57d400f10c00410f01010b00e10900d10700c0007d37d203c7cb13d03a4462a47ca00034223e7d17d02a403c3fe,
  0x110c00410b03610903510703400010e7e700b2b14492af4482ad4472ab4462a94452a74441ae4552b53df7e60007867e512d20c7bd12e21112f21313020b12c0007e400206b3090712f548509447b07900038137606e06c7e30057e214105f7e1,
  0x10061ab6da7fd02f10901c10d01410b01342a29241c26e41825c008b010c549933939512a3270bc3190983150864933307f97f838f11f3810f337d0dd7f74cd38f7f67f57f4071475a37a36a350a444a7efb007e5a337ea7873ed0007e97e8037,
  0x181301c41c26e10d0143270bc31909810b01341825c49333038f23f5cb23c35b11d7c0812b041ab4737f6a4080c80b31508680aa3f8087f98077f8806b037f7a3da3ca3b8017e87ea800b0238238037c7e90096db6bf00947330e0cda394af0a5,
  0x12fa4800863146dd7eba45a4481941d01c41801200039438b38037c7e90081096de3397f74980c57eb32c296803a35818a43a340712fe7ea00525848108500041939437c7e90083146dd3f720e8173f620b3f52113f87ee816008815292814106,
  0x10a56e182b26100325541a01841901382a81e82948631931708f82848330848d32381a06d2fa480086a3c10d82782682582482338938237f82210806a0083156e0270a4682081f00032031b7d581e00081d00326781c81b48f32c48431081a06d,
  0x121e3611285bf21b34f0fc4cd38f4bb36b38121338822838a23337e20737d1fd5bd2108335c62325ba2065b91fa34d0f17c03490db34a0e53541063561111ac8326dab04a4c7f582f7f47bf7f382ea4bb05a48a3da3ca35802a47a447e80007e9,
  0x1845844111812843a50840a4f1ab0d883d83ca4e83b83aa488397bb3da0a13780003be3b13148388370a40a206d4c36e410c836a4d35a4b90eb0003be3b50a40a2834b010c54993397f70712fe4810853156e01096de39524a0096db5d1247383,
  0x17e27e1a547df7de852a532a77d00005507dd7c285003a1426eb22984f38831f84e5901cc0003bca5184584d1642467c6166a5200031484a5516e98492d70372b955e18484884734d03c03a2416e71f25b33413762f24ae0d057e19f0003aaa51,
  0x103c6e71434092406e95506ec7cc85884485784d8128421ab0d8b08b07a58b06a558557c34c234931427d83706d00609f6ed47003c40c0086bf7db30e6c324340a24540b1426eb2497c57c42a324116123f1607e47c37dd7c23140065506ec005,
  0x1184a542406e9871870a628157dca6186e81c84386d86c86b30f07d86a84086986857f2f247b2f183ca60865a5f8625b38618356ed4c36e4834a5eb053481a7a3e86085fa5d85cb09a5527b1a5a43a345842fc7ea481085a3137d314a5b6ee6b5,
  0x16f147a20c87748020f47c876875873874143409a64a4781624113b87c2466f0b010c549933e87b87aa637f380880ba3e3762f5a3d47b07c803a357d4802a47a44009471a3987987887748020f47c87620d47a87587487324718713a87240055e,
  0x1a6813f40213d400143409803a55a64a34a678480002411ae8798890086f28320ee1ad0f0855a668864c388588488383535b88238130e4850973191732466f0881834b0b860880b03b0a87f85cb0934d2b980287884871f82324117787e87d037,
  0x1a688078038568018028968007ea0086f2a318958798892416f300487387481e247173894a6c89184283d8558901ad6eab0d88f09e88e37088d88c38a32838831f5921d55901cc3562d788ba536f188a13a7d240555e184a6bb07b0cb0a87fa69,
  0x124289f1867e11410667e27533ce7de7df55f2d70007dd7c230f24824624085003a0396f52a154a15ea532c289e89d34231a30f03c03a2476f423483a38a32889c5921d53566e78571ac89b89a8998980ceb0d897a63a6bb0eb0c80bb0a87fa69,
  0x15571785551715511637c38a934903c8a8009a528700368496f52476f4a6f858a6e88f844a6da4988d8607ef8a587fb0aa69a688a4803b0f32228931b2788a380089642702c41e0227d38a22408a117709f88900910b6f60428a085214340a7c7,
  0x12416f38a88a785784d8a68af8ae3146ee812a508ad1a78980ce8aca4f8ab83b897a638347f2a5ea4ea75a7480ba73a72a71a70b09a55807a3b8017ea800b028958798890096f80058538aa14105813b0558524502bd4522c6a532a7a5514340b,
  0x18b887d09f6fb267a7681941d01c0003223197d58b737782e88db10a458a54c21108b68a48b51778453236f9005a5413d06b13b06a87145e2dc86f7c914340c8b48b38b24b73535ba8b13038b031626541b01910c81301210b6f610701141925d,
  0x10088c087713420f1338bfa76a7c8198bc81e81c82886a8bba7ba5fa4d6fba6ba7ab11a45a47a777ea8b931b3151ae87987d10a6fc22984f8ba4c010548c0aa3206dfa798923236f98918421ad0f0841b0882da4ea78b06a3ba777ea8b931b837,
  0x18cda7f00038327d2471778cc31a6ff0078cb8ca8c98068c88c78c6a7f31b6df8288bb855867a66836863a7ea5ea7d805b067ec8c27ea8c124783717710706d87c0a16fe25a51d1340047fc2552108173f34190137ee7ec20f3f420b3f2816315,
  0x18cf8ce14013e10985987c34d7010078cb1ab10534f2c18908d788c7ce8ba8aa48c0aa8d63206df34c6fc31a6ff8d5842a845be8d48d38d28d188e6fea6bb07b0ca83a70b12a81a808d0a6741b0168a23158cf8ce14013e85987c1077001c28c6,
  0x17fd700a6bb14860a73a72a65a85b098c0815a3ba548d9a678718708a22472408958ce85987c3497020078cb1a389a8998986f94ba8d38d28d188e379834b1388db038a534f2c1a3d8a48d78033226fa7cea803181721450548aa7ea8d88d6000,
  0x1802a67a31a5b8dd6fc8c07ea8b98dc87987d3157040078ca8cb855a668c9836a7e8da80a8068c88c7a6bb14b0ca83a70b12a458c68788dba7f0008cf8798cc31a7030078ca8cb855a668c9836a7e8da80a8068c88c78c6a7f31b6fc34d701108,
  0x1a3b8dd7ea7d38e2a5b34c7066e98702416f2b167cc7d986e8a684386d86c86b30f07d81284086986857f2f247b2f11ab0d883c888a608878654b434d8648c45c58e18e08df8618353495b98de6ee8554c36e4a6bb15a74a73a72a65a85b09a55,
  0x18ce0a487d0377084701426b503c6f8a871ac832125842a848978e4b0da638347f382eb0e80b805b118e3a817e7807a3b8017ea8967d38e58b88590097078321258421ad0f0a848e4b0da6380b8078018e38960087048347f382eb0ea73b067e7,
  0x138a32889c5921d53566c5a537088a82416f27d0a61844a6fa6e84d34b70982eb17a747ef7d4a83a70b127ec803a55a678a37e48e91ae87909f87d1ad70a8b13048e85861b18e70003b2a5184534b7097022467c616684b8700008e6244240895,
  0x18bfa76a7c8198bc81e81c82886a8bba7ba5fa4d70ba5eb11a45a47a778dd7ea0097078e2a5b10a70c2298ba84f48c0aa4c01053206dfa793236f98921aa8ea70a34c706a50b08a6bb07a73b06a3ba777ea0097070008dc8b885909f70b23483a,
  0x170d000a5b09f70f4701426b503c6f8a8789780b8078128421a7898110855a6e88f09e88e37988d8a58a432228942702c10a707a6bb0ea73b06a888017eab02a5b00970e2780086fd41e02210a70c8dd71f823a5b31b70d87714d20f13352b284,
  0x18f38f28f18f08ef8815971dd8ee8ed8ec81c86f82886a0392d68bb03d2b683c8588678b28648368638c37f2b0bb068567eda778a37ea45f06b8eb45104f44f0480008468b80a187d13d71070a8578128caa50b08834b13b18a4500970e7ea31b,
  0x1b0f7ea8a3a394864848f62408b80a187d1ad7132128f138130e8ef8810004843b5a510a106d34c71213c20c87713e20f1335202688bfa46876820a79a478c08150072888163223203150083197110008f5821814820a7981b8f448430e492332,
  0x131b70d7d400970e86087f7f78788340a56e17e882eb14a58a3e85ca8eb12a3cb0f802a447e48fe8fd21d8fc8c88fb58b8fa2c18d713a8f940324289f1711410518d88d634c71213d710b16a618588f8a8da8ca8ba5ea4ea8a7ef7d4a3d7ec803,
  0x113b0558d65562c24522c134c1b98ff58830e8cd8f38d58f18fc4b90ee4bb0f91aa8ea7132477032416f248509731971181cb16a6186b57f2f284386d82886c86a8408698bb86883ca8fa60887865864a8c5c58e18e08df86183570f8c08dd8c5,
  0x12fc9149137ce3492a713f4037c79007da24517124116f1450541410518aa8c28d88d600038f37d34d27d91217aa9414288903771700617942790fa93a9286a8bb90a83ca60a5f862b19907906a909038389029014039008a08aa245178141058,
  0x1275a9aa9981fa7991ca98a6c88f37c2faa97a4f88d4800827f2a6da4a8a59167ef48e71a86d90ea96b1ab0f8698bb9188b68c200038834d8389121aba9414210a09f87d03c71d00691790f00017aa9448e71a0b84923329165971dd9158ec480,
  0x17d4a3eb1aa967cd8b69189298c2901b1b8f692c92b92a10a87d16e72040a24289f40b2414097da7c391292917192892724140045104f9267e014105f7e124316944f2b27de925a5371786c58792492392292126251e13892091f21114391e522,
  0x12e413f0574532c9aa114493593400593314104a13d0484512c07ca44e2b603c71d86c58792492392292126251e13892091f21114391e52227591d8678f584fa9981f4c01058753207118b791c88f5c693293171aaa0a9f8aca4fa9ea9db1cb05,
  0x193da9aa7c42b0308bcb1a93c81632731b31910a00894027581f52314393f91f93e91e93da9a7ee7eca9981632731b31600893c0541447d20518aa000aa393a2b955517186f9280392b27da8562434039397c393824684a93772206daa205645f,
  0x132271181e89489094588c8ff5963328ba8cd94448c0a548709c16e72017942786ca92868aa7aa694091b8f28938d5a9f8ac91a83f942a59aa5b1cb0592ea3e7d47e6929a55815a349188c29018b6b1b8f6b1d1ab72926c41d01c52113e93f93e,
  0x17d245e13d45c9334512c08e931924424224014413a03d72c0f31ae007b047f5a407f1808b1891894800038194d0a094c007834880a5094bb08b13b1891894a9499487d20667e27dfa539479467222416e784384083c93483a13b48a4c21108bc,
  0x11baa3fb05a3ea96918901b1bb1d27d7302b10369512c045005093913e72d8567c97c355393831924724424213a72f8512c19508d789d23e94f13b72e2b893a86f14340c03d72c24116fa5555417300094e31924724424213e03813a72d053142,
  0x127342227742427542385b00078627c9550b891649233295416f09c5971dd4863178ec8c786f95395091413a72f84b7c924516a55016555295272917942786ca92868aa7aa6940a988d5893a9fa97aa9a59aa5aa87ec8b694c38030d8568c2588,
  0x138b9582313572d345b0631750ba1730b949333038f23f24517124116f5cb23c80a34b2af34329d8d88ec5bf21b86f953856a4b8087533cfa3e145046a968f395091444f0479577cf9185bc21100092d2b192c91113b06d038732425278956426,
  0x18908aca4f839a9daaba348b694c38095a2110a137083388b0387322b04547533cf145046aaaa4ea8aa3e9557e627d73091888a8d7957b1bb1d13b7336da7ec7bf8db80d94c8b30a13703481fa88c5b81fd8ba37c2fa48c0a548008195990f86a,
  0x190295b2bd84893a2400099298a824716c24316903d2b67e092544f2b234b20634e21b3481fa8e8942aac7da0a13548029438b60003b73b23b134d2b123e1ab13a0a40a20393177342b38b434b20624648a8e88bc94381e14305a94089491ba6c,
  0x123c91ba6c3481fa91aaafa4faac95b2b045495527d73013b73392fa3fb0592ea3ea557d47e6a809188b6b1bb1d1ab73a04295c8718d686f934aa134914413a94f1427393795c6932931aaea938bb86786390baa786282eaad7efa9691894a178,
  0x148531138073f07042796200078606d9613107f900007106d38073f73191817873727d71594a9029602c003c3fe45004e7ce14340814140413d3ff13f40114595f3d02491665501608e995e40c03d2c995d45205a14273934e21b03973494035a,
  0x196331914223e7440584522c1aa206b45e9649512bf13b04e9339369637d194f45074300592914595f3d02471735552bc93313b04e4512bb1410667e27df84734c31924823e0397422bb03872e45004e00096323e03a13b7411b958830e34d09a,
  0x1961a965bc213960918a393812b396687d34c746404aa23ff13f40113b48a24716c55316723e744a8881635b3569633193171091427451789282471735552ba5562c286f24340303d2c945205724140213e96574303974213b741b0f7c335b356,
  0x105a03c40c95d23f4081427458ff8cd84384083c83a8bc4c211081e32271189489094588c5963328ba94448c0a548709c16e96709417509648430e88127c45490baa7aa6ab0a988d5893a9fa97aa9a59aa5aa8a64a34b1cb058b6a3e2b121094c,
  0x117309509f35b7f98823817477f2a36a58a3e961a9696078790396687d2b374a11f38e3304920ba9699687f837d0dd0004c64b417aa9406d1af74973a95e34c7468c093083baa5aa87eca498b6a3e94c7e69609187e494a96687d3817472c9452,
  0x15b91fa35b11d3490db7c07f47f60a483535a7f2a36ab2a57a96ab18ef8b99021ad74d007b04a409480003aa2b31b01ae1aa0a20a01ac74c1a057e2f327e3d647b08096c17a3d596b00006d96a3cb0066da8b68911af74916f093b047f67f4a40,
  0x113b7507238538d687186f93413b72eaa134923e7d103a97174917309596d7f87f97f637d0dd38172b7f480d1ae74c7f2a49948960b1ea9617997096f1aa9021ac74e33038f23f4920ba17496e0957f938121396896d7f837d1fd5cb23c5bd210,
  0x12437520661408f94039002416e77e2b0f7df00094e2467c193503c03935675141591697cabdabcb227c8900979b21976ab89758a8867ab727d6ea84fab683994b7f2b17b2084e4b40db7dab1f88b3482a9ab4ab1950ab395700027a912973972,
  0x17518a893413b750971b238aca6eabe7f2b1397d929b0fb20ab4a3d1ac74eab198127b3e61773e52473e498006d97f4ff95992690ba5490a8528668a68e883babe7f1a75b208e797d7cd7e5a9697aab4ab191790f7c87c700048e27c973935972,
  0x1ac0a687cd07130837e3037ed96a8a398b48108381631927c98aaa309f97217375602c10a98901910901742628910701641a26500032231631510e98816f92745194640200094e9350399879652bd13f40284824098675227d1d548f985984b24,
  0x13542ce7cd97496a55c1817c327c98a92aaa397232175736e88c84e38831f3542ce5901ca55c1813207119883231d33141a598d2791d15842fc593984b242d68eb13c7d253a27541727341631716c9258b28ad4b73538aba5ea757ef98c5ba208,
  0x1955b1f97d95e7ed93a9878a396a974816247973aa397227c75900691790f86a38bb242d6839ac17f116f4ffb2097dac0a9697496a8eb7c327c1ad92a97213d75853998e7e27df85888f5c6932931aaea938bbac2839ac1a7ab2084e97dac0a96,
  0x1b246c584d34b709b19907ac5ac41ad7d109f9729919561af97b868b228b431675500871199055f2d785888f88d8a598f48eaaeac3ab9ab8ac284e88b45805f3217578d95502ab16f53844d043aa27581737568a6a9eac1b15318172b209277cd,
  0x1b1588db207cd97d7edb1f9878a397497fab138a75b0007c197313a88903914275c8b13038e898b8e799534a2b216f51b93913e759246986752917991abea4ab20ac697d7e5a9690f9878a397497fab186a0007c197393597238a75b1d5593984,
  0x140c95d7c323e03c99918155d2ce3207118f898889099888c3181b798d8ba58830e27941c27541a27341948c0a8485096969a92ac9ac8ac78d934a2b25502ab16f51b17151c93944d99775999024675155f2d78588f38a688f99683b991839ac1,
  0x115b24115a00030e99f7217caaa123e7d199eb010760094704652ed03c75d7c353543136123e00699d0f19741ac74e1ab6da7f57bf3b499c99b906ac490200699a75c8a88a683babea36b25999a3d97d8a378796f8a923e17613a8890391ad75e,
  0x1979b218e8ab88e786734a6af84f81482097684e87597588b3432a2873874ab37cf9a18a8991aca8f2b23a97a6e99f8397f2b177d499ab25a34929a55b1f81597fab4ab1a398a11aa17687d24676615d7db23f1597da8029a000725224515c243,
  0x13f420b3f210a81303052227191f815a4752e28c42a28b81632731b1060089a216b5522b4acb98f916abdb2682c7efb1fab18e700044e27c27827224797317416e09f07097234b7673325971db32728ba463211ca98d98f4930b891690bac9ac8,
  0x18bc93e8d093d41b26191d9a293c31716c92534b76732618e31a179246766979b21ab8ac284e97588b5562c6ab38d744f0479a1991aca99d9a5b238e4ab6a9e7f3b1c7f0a3599ab25b1aa55b1f97f34c9a49a397096f8a11aa17687d769143a30,
  0x1109021b1f41f278ab131a17900055744e27c27827297317416e10e10c09f07097200924776b18e2464b532729342a03281656314213b00910d76a1cf97c98c99590f86a84083c27b1ca83a32027d4c29822d752814855e18893f322285a7c819,
  0x197910d76a008769b21ab8ac297684e97588b5562c6ab38d744f0478a89919a1aca99d9a5b238e4ab6a9ea37b17a3599ab25b00b1fb0f97fab134c9a49a68a19021aa76c41591697c90b27b1af97babcb228b431626541b01682c8757ef10b022,
  0x11af868ac284e88b88a9a1991866aa6acaab099d00929c9a532c1258af91b8a78938a69308e4ab6a9e99a9618921aa76c97da37b17b25a35b1fb00a5596a97fab49809021ad76d49f10a7fd01641a265acb98f916abdabcb227c887490024776b,
  0x109f00971e7703874cd1258398e39a900874a7e710f9ac9ab74e1ad74d96034d73c23e76e7f3accac5ac41769aa3878394cd1259a98e300874a1aa74e1ad76d7e77ed97f7f30a19a89a7ac5ac490223e76e41597cab997b916a93ab8a9290a27b,
  0x19b4b2761b9c19c09bf9be9bd3be3bc3b22b42b20a17720078348421b10f484194bb089bcb13acd9ba9b99b89b796c9b69b596b9b42b372a98171e7709b38967d39b29b19b09af9ae9ad00909f7713874cd1257f31aa72ab108e38037e7a3b9ad,
  0x19c388e7722b53df8057bb3da9bc82eaadacd9ba9819b99b89c29b796c9b69b596b9b461b9c19c09bf9be9bd6221ac09e2b27730078058347bb3da9bc7f1acd9b330e2529ba9810063c89b99b81ad3eb9c29b796c9b69b596b8888550a5358887,
  0x1775a3e81aa339182b277309f7719b39aa8968fd7d38fe0091ac77600788083488885588792f4c19cc9cb9ca9c9774ad09c89c79c69c5acf90699290394d09e0711aa7754751ae74c80d808b1891894a94909e0710a07740cc1a8007810a414ae,
  0x1a57a968038a37c00009730710a57799d00ba1730b917908896896d4933354812ff8f28ad8a691a8ab83b7f23b09cfac5a909ce9a697307109f7781258e48399cd4ae0ce9a98e37e77ed8b6b023c93aa0a20091ab7773428da4ae0ce9a98081aa,
  0x12f58658ae9d24af9c98357780a5779808a3e81a7e5a967eb9aa8038fd8a38fe1ad77aaaea9348f32c48d3231739d130838a23338822837e20717907f5c62328335ba20647b2f635611135410634a0e53761f13420cfa4c82f5b26ae7bfa5ea8a,
  0x100514303d14103c7cb13d03a13b0394462a2a5329e34207e03d4721789d007b17307a17107916f07847a2f58659d28da92f99f92e808a557d4a3ea80a968b69181aa7757e494a96607100809e77b00617907e17507b17307a17107916f07847a,
  0x11ad77a7e48fe2b377f1735552ba24698640345005024516a24140213e7d204a13d04813b04744e2af5522b0ac67c334c34b31923e14203c03777e2a2a5329d00054a44603c03a9d403d1427d203c7cb13d03aa889a000725213b03900030e9d3,
  0x1a5377e34a09034908835b0be34d09a482307a619d403d4721789d00ba1730b91719d69d52ff485311abbad19437da8567d4493335ab0a808f2aa08f3a9f8ad8b691aab6996a598ab1aa72a09e77b81a0097769aa8fd7f2a4ea757efa967eb918,
  0x147a2ee96c17a3d596b06a9d99d80d61a60078421b10f484183494b83b9bca4fb13acd9ba09e7739b99b39b79b89b630e2529810063c89c29b51ad77a96c96b9b42b377f61b9c19c09bf9be9bd9d718d24498618c2471652411615632e05512aa,
  0x1ac5ad7ad69497874279627879db0709df74c1af0d19cd4ae9c37841ad3ebad51793e79811773e59c23ab9c59c4ad3b299dc007888855887880834b278da948b0b1b19c4b289db9490a478407b17496e07a17107916f07817b9049db9119da080,
  0x18140003273147d510778911338b32448f0b232328a4269e29890281070254252813200a948c31b3881088d041b26631608e48230037e0e70086bfa349e17ea17678247a2ee3760d11ae74c9df0717759cda4c82f4ae9c3784948b199c69c5acf,
  0x1b11ada8b50a19e713ea303f420b3f252026891f52e28c00282b26141a01882a8b789210778988691b8824c63833816c65cb23e91c3170e4865b1a38f32dace9d2ad94930b8b2b3b49c79c6b2a9e49e3ad43141ab0a106c17178a258418011a9a,
  0x10a131478d78a9aa1709ed085adb9eb8ad9ea4b50d83156fdad99e77f33b09e9b2aa90ad492b0a110b78c81302b8d042728541b26191d9a281e8938c95bf9e831248709c91b4c63835cb23e815a3489491c3170e438f32dad9b279447f3b1ca8a,
  0x11338bf20e87714d52b284a76a7c7ee00728881981632231500810978e6fa1087fd78991b8924c63838865cb23e88238f32d3816c64930b89aa1709ed085adb9eb8ad9ea4b50d891c865815a348369e710b78c9d2ad9b2b3b49efb2db2cad492b,
  0x18b39765562c69758d78a83482a903872e23f3fe914957adf0009f093834231a03c13b7922c289e2467222414020368492b213e7d204a13d04813b04799995e7cdadf89d93831a03c44f79004b44e2b614276495e7cd9dc0009f093831603d78f,
  0x12f59da9aa27b1c09fc1770a0954ae48d58fc4bb0f932728ba4631971131b6df89481482010681378e91c31478d9e710b78cad1aaba348663170e4865ad9ae38628c39d22499f9ae29f69f59099f49f39c79c6b2aae19eeae0ad692b0a1793179,
  0x1a357d4b1aad91457c4ae29f6a039f39c7ae6b2aae1ae5ad692b794171244986169247172927987925a532b893a7e013b79244f7909999d403d78f95e8ff94534c1b986c860a01a008f28f04c711a9ff98c98b9959fe7e39fd8f38f14b90ee071,
  0x113a7542406af24716c8a89d4925aca143a0a1e686c9ff866aa68ff59c3378b095e94094534c1b93481a78c086082931408587f81b8f485e176006a01a09aeaa069feadbae9ae4ae85842f89eb87b8f28d5ae787a91a942996aaca9d0a1793ad1,
  0x1ae89eb8f2ae791a5bca0fa0e88e36f84e7ed88b8159a088aaeb7f2b15a3eb1fada8e214287e7d5039796a0c2ef47b07e57f19e9d4ad17d403d4727ec8b69e6962070786178794adf7f33abad8906ad7ad6a0b480a3047c91f91ea9aa99875874,
  0x13fe914aebadfa3fa4a0a3ad3b2ead487e03c7d531b79800aa8327fa129db27c2782742720701777978b13028e85861b14b6a11a1095248a8bc81e82848d31d8675901cc84f8b0ab08608f481b314085a831760069dfa01a09aeaa069feadbae9,
  0x134e7991728d824648a85788688238130a5891b78bc3197288d041b26191d9a293c3261db317a17a16a15a14a139ed7979df9fc95427d1dd2751d8a01a09aeaae4ae98d58668f28fc8628f08da8ee09f3638ec8fb86f953039796aee9999a023f,
  0x187e03979d07e47aa0c2ef57f19e962070786787ad434217979c1c098d98c99527d1dd2751d8a01aeaae98f28f08ee8ec86f9fc9540392cdae48f88d58c48fc8da0712f509f3639de8fb9daaebadf7f2a4b0a3ad3b2ead445e45931a9110a403c,
  0x179caeb03b9f8a19a03a18af0ad3b2ead413b03c34279e29c7e7008798a3482932c0c47ea176006aeaadb498336a0599e9fa95e9eb87b8f28af8d58a78578ad87a91aaafa4f5b8a0e88e36f84e88b88aa0daef9dca37b07accac5a90ad4178142,
  0x110698903210b02210902141a26542b29341f27800879810f8258243e631a7993261db317a17a16a15a14a139ed7979fc954ae48d58fc27d1dd2751d8af18fb953a01a07ae98f28668f0862a4d37e8ee35b96484979d92fab34af0cf9997cc179,
  0x11770c4a07adb498336a059eb86587b8f2ae75b334187a91a996aac94b4b40db8e37e7a1da348db24689f15c24315b24115a3482a9a5329da329cd30e7654ae0d054a77d34279e23f3fe9577cfaeb2499f9ae29f6a1c9efb2db2cb2f03ca1a016,
  0x1a12b2f37617747b7a61b99fd8f38f18efaeb7f1b10ada8c10a1a20471a1da327ec9e17ea17678247a7a1a1e517af2a1f2f59de06a9d907147a7a12f63762f047a07f57e19f96207078634279c787ad4a1e2f057e19f47a07f9621780067e39aa,
  0x130e27d0a17a78de2f89ea9134b50da3492a6a2595c8d6a1ab1699d9a54cc38caf58b2a204c19cc9cb8838353885d12493953364990c47cc86b8e357f2f0a1da357bea32860b00a249e1af4a5d87f7eaa1f1aca23a227c4ae2a21a91a02adeb30,
  0x17eaa24a1fa0daefadf7f3a3fa36af6a57a68ada7d3a263767a93535ba8b13025861b18e7aeb3b3907994b2948327d09f34b7a88de2f89ea9134b50da3492a6a2595c8d686fa1a7dc7d07d995eaf5a8da20ae3a8ba0daefadfb19ae699b994b29,
  0x1af0b30a12b2fa2716c8b392534b7a88b09878a89d4940971a1a99e82999d9fa9a58d58a795e8f481b8c03140858e48af8acaa985783ead13481a7a05a045842f89eb8f2ae791a5bca0fa0e88e7a786e30f07da3547b7a6860b007beaf4a5d87f,
  0x128a42528141b2663220b23200a931608e48e32448c31b48230038a23338822837e2075c62328335ba20635611135410634a0e57c0a4c82f0a48353414ae0d034219e80ca1da329e157e2ef80b7eda44860af4a5d87f47a2ee3767a9a1faebb19,
  0x1afaaefadfb19a02b2db29a293cb0060000094708db95d03c75da32a878f7af9af8ad5af7aeb9dc3ab9e5b28b2f30f1437ad32d9448f291a9597e38f3996adb9eb8ad8ab9de9aa9daaf73c2a1c9ef9cf994b2cad4a289e29890281070258d0427,
  0x19479467afadba1a7d0a29a87b329aaafbafaaef9dc3b499c9e5ad3b2cad41420374817b051b16e96751ca29af79dc17b9049db17417213f7af2f89138ad9ea4b50da3492a6a2595c8d6a2013ba2c951a2ba2a7ad30e7a77ccaf5a8db27b32afb,
  0x124140045f06b8eb93a926a52a54870871348a2d34d5b98de2f71719d69d57b013ba2c951a2ba2a7ada297ccaf5866a8dae38628c3b32afba1fa1eaeb2497c57c49f8a199f59099c89c7a02b2db2eb2f30f7b1538aa24ff9597e38f38f18ef34d,
  0x1a868159a07d986e00725230f7b1a297ccaf5866a8dae38628c3b32afba1fa1eaebac6adf7f2a5eb05a3eb1fadaa317b32880060009887ed8db7d77d8acb9ff98c98b995a01279a2fa2e096a00ae8aff8f08f19908ee8ef8d97db8ec55f2d58ed,
  0x187714d93e91f52b28693d91ea9a3261dbacb9ff98c98b995a01279a2fa2e096a00ae8a99aff8758f08f18c010978e9908ee8ef8d97db8ec55f2d58ed24140045f06b8eb93a926a52a54870871348a2d34d5b98de2f71719d69d57b0a1a86fa47
]

def certLeftp4 : ℕ := 0xb31afcaedaf2aecad3adca9cac5ad4ad2aceabba3eabfa6fabaab9a3eab5a57aa4a4ba9ba34a91a89a75a86a75a4aa36a68a3da3da55a49a59a3ea4aa65a5ca59a36a56a49a41a3ea3aa38a348f38da7be9dea27a0da28a24a1e80485885f9e07d6a089e57cd7ed9f2904a0ba07a05a048ad9e99dd9fa8369f79f19dd9dc9e59059e39ec9d78b69a79dd7fe9da9d999499299f9099a78c39bb9a798d97190a8668e77cd99396f90e84f82e7e598297e97b8688e897a9778698a783f9198a388a80496a8c094291682c83981582d83f7d486694392f87d93b8728a989393083992e82e92d8f581491b8ac9197ee91090d90b90890488885e8ae8c48f78087e68028ae7dc85d83d85e7e57cd7ec8c58c382c8bd8677f18b780581581d7f086080487f85e85c8a683b80989282e8057e585b7ea88785f80280c7d07cc86686382d85d80385983f83b8057e580385685385184b84684183e7f183583080982c8087ef7ed8218027ea7ee81080e80d8097ef7e68037ed7d67fe7fa7f27f07e77ec7eb7d77d67bd2751754b40360391437ae7ab7aa1770421f11ab1453bf7a57a27a00003b441379f3c23b327a58727748217278734a5525b809e7873777953603350b80b71b632d3093b63b01d732e3021b430a1bf31331203b7533c83c23bf3b63b427f17b34f3b006f1770832f734d3ab38378b7770a306f78710807c5177862ee06a78500078200078178016f48177d77c3434831756287533424c34b74af0a03b43b33ab1b10a30a43e061d62b62161f0003453903922a33933ce3ed3e16d73913a83a139b3963951ac71f1aa76f4730a362800012775317976875e3c87657647633ab62876275d1af13e35b0062b27bb78775a18841500500a41808c1ad10d75575424359338b4c23563e923e7533620f100a1ac2b33221c81c518b2e174d17603974f7870001730812f43d474b00608217117645003634c73174073e75373c71f7237375bc0065c704027b73109f72e24603d45b03834d1ac72b3502b31aa72a45113f1dd0b70e436410a72800813826272713a72304934a13f35b13a72105038a48e0d83460cd2b31ac17817271f0092bd0052b337f5bb4b631600815029000011011a37f3d83ee0b100608406a1a723e17616e0af0a80a530708c3033bd3b36287bb17b78700006d7150091c206a7143680fb34f13f10734224628b0bb21223e35f3830f011c2b82dc0641ad34d3530e63491ae38729c31b5bb4b75b337d7051ae3e40036e92b90552b821d4ba4b84b409e0181ae1423170370fb0f93683171c22c20a036f3543e827d6fd2563f13f000431e31e34c10a6fa3e91ab16c6af0e637e08f11c0d01fc37e34904f34d6f70fb0da3270b33eb3541ad00524517934f1121a31a91a71ab3412531ae1050f90ee00736e3770a12342292cd05c03c1000e135f4c14b70a02121b944a4210a40080082493880a46ef2113ef00448a49f13d2a62a70012531cc1b119f32731f3042292081f23793703550a000a41e41f42041d3d917706d1120f03d110e0430422ab03714436e1076ea16316223e03916f3561ad06d6e61d50f50ed32836335a0d623434837700327d1a437809f6e32271ab37c3733583ba3b43a00050040a00aa75310f00771f00017727c0250206df2850b309700202b00020d71e6dc02f1090070cc0cb0ca0c90033431f23643ad3942f121d3de3dd3e13e007d47141300010700300532d30c2fa0023863623503c53c03a639a3c73cd3cc3cb3d73e506a6d96d83e26d76cc6c606405c0492d62cd3546c50093d36c324c2510000066bf6be1411426b50390053d26b403b45b2b316916224914503b75234223e46d3466ae20f69f
def certRightp4 : ℕ := 0xafeafdad3af3aedadeadd7f3ad8ad2ad38c4abc9609588afabba9395ba3da7392ca9c517a953bfa73a4b86fa7aa4ba6da82a3e7ef7daa4e83fa6aa5e85da3da5aa4ba57a4aa4280530e7fc7ee8f28f7a28a249daa1e8da7bea278088f885c9dda1ba099c6a0b8159939f1a0da08a009fd8f3a029049fb8c49f89f29e38569e99939ee9159d89e69e59929e09de9dd9a79939d33bf9c48368080a399899e97b8688e87da99499297986797e95598383990b90a8668e79788bb8af8ac85b97491495b9619408ac0af82d8ab7d47f294292e90a8e883994114214093691b89283b92f7f27fe91d8768f291a7e681591190e90c90990585585f8b28368c382c7ef7cd7cc7d085c84187f85d80380289e8c48098be83c82d8757f07ec81882c8088057ef85d85f8a783f82e89383486085c7e687888885e81583986f7d986786482e85e85b85a83d83e8087ef7e67cd85403884c2b384283f8090a083182d7f17f08057ee8188037ec80281180f7bf7f28047e57eb8027ff5177fb7f37f17bc7ed7e67d84132101b61b40da79f6b56c527d09f17700044d5b37877953c534c0711790083c06cc13b7853ad1af00a30241808c3d90e62b335b3491ac2f51ab76307117116f2794924843c03a027359658727558827958a4863d33d17853c53c03b43ad3e23d935b3a63d80061734805b839a21d16f0093943e23d702b30e78017937778175378147b78078706a0820813434475b308c00639a3e10a136f3783543423b43a63a03943de34671e3a83a139b3963950a362862534262703a1af75278662361b61d62b62161f0003cc3e906d0a573e3dd3eb36074d3eb00313a71f54b03d1433a63940a51433170425bc1723c76d73e227d32327514027a2774822470040092410093273283771121ab00071f0a54b827427734a07127927324156234c1ad06d03874074b00616f37606e7871741710061ac7232dc34f27c1790a13d223f24613e0a121216e23444c00a17917534f16c00103d03a7522b31aa0a50001ac09f2b872335a4934b65be17631621020f51f10713e45144e34d03c00014203d13f2343273140a54af34d23e1ab17614324455413c5533042083530e420e20d52e0043233265ca17b78717517017545f58524617817217117516f0711734833ba3b43a03c73e23d83ee1760a124234e0001775be4bb1c20053554af27d00332638038e5bc5ca4b94c734d35b45a0070005bb4b63540004cc32d0003703553541fc31431b71f0a031455445345038236436335a34810b24717758a06d1ad1ab4ba38358b34f4874c14b775300010b51c20d20b10848d38800017710971f00055224634b20848235a34337c4c65b813d34f24534e34838a48e75300023e13e0095570004c20070f50ed0d64af30e23e32131a3181aa4c14c30035c65c435445806d1a31a74b837836f3545bd5891af27b13b06d0373945d017707100820b10610910b00544c55003600935534b34348f59158738937f3775c75c55bb34327c27527727927327f1ae0a435734c03b1a914113f44c00123e5c54c035524524324000155500027d09f3433571a31a95934ba4b81a738b4b45c709e2b31ae4c30031a55c40074c24c04b63bf3bd3b300010a31a3216dc3e03cc3cb3e537c00542441f10700532331807042600200800010d42b0041ac1a91a71a51a30a40a15b209f3b63ab3765bf1b10a378775347a0712536cc00400029629748548106c4c74b94b53c83c23b43b062821310f00706f71f1771af4307bb2b251717113d13b13f45b4593560392462491430030056be00830f41300514403d44713a14523f13f13b0395525510093d33d20003492442b04ae0a5008534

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

def fp5 (x : Fin 4 → Bool) : Bool := (65512 : ℕ).testBit (tableIndex x)

def rowsp5 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 8, 15]

theorem rowBoundp5 : ∀ r ∈ rowsp5, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp5] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap5 : List (List ℕ) := enc2 4 4 (rowFun 4 fp5) rowsp5

def packedp5 : List ℕ := [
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

def certLeftp5 : ℕ := 0xc46c44c38c2ec27c01c01bfcbfabf7befbeea90be6abcbe2bd9bcfbd0bc0bbdaaaa80badbaab9cb9ab98b91b8db8ab70b27aa5ac9aa4a96b60b6bb64abbb5bb5bb58b57a96a96afeaeab40b39b2eacbac9b04b1baf2b17b05ac9b03ac1b00af1ae9a92ae4ae3ae0accadfacaadcad7ad6aa3ad3ac1acbac9ac7ab9ab6a85aabaa4a8fa93a9aa96a8fa8aa80a88a7fa7e7fca7a7faa77a6fa70a31a0c8538818c6a32a13982a6180b940a6288a6fe91da27a3c98c940a63a289418827d799d99f84d9e97d0966a5a7ce94597b7cc965a3e48949e862a1ea1e9c39ea8a59629c49139c2860a48718841a3e00885e15b15a07e9b19afa33a148843922a33933cd2f43e03d362161f61d61b000a1a23387885329a9bb85b80e474860a17a12a10a0f8608199c795080c8079ea96b9f787f86095699f9f29dc93c15e9fa80b8649c50709f69f487f8a78c88ac9f59e006d8c29e69701c38809e59e393e98c9db87d2089473658d59230fc99692595e84291094888493898407d87e88788290d0703e585997e80c7559428865381ce93893a9a99a730e26813d9b092b28386a19d1748888829399378de9469a39a28a617699c0b797e87a83a83728b9579458af93a92597c93e93793b98a2dc8d098f98d98b94288687e81383b9593c727a3499012d298094a97f8b785997e88187b80c06d93a93b10673500647094d97a7342288879408e68e592596d96895172d96687e87b93c92588893e92596095e3208858a89581878a792594b94994694494188493c93a93880c8e51812ce9238a693b9399378788d98da84d1b92798cd81180b8d591f7078a787f87d90f90d90e90c9060719028fb8f926e1ac9008418fa8f88e38de8e38d58b188a8d08a687c8b38c18b98408278b484a8ae88388287e8078a584381388e88588387c87a87886f86886386185c85a80e83f85084c84b84884284083d83983781a0717f73860001a27f03ab7bb3b03ad1ad7ee7ed0a33b33af4b51a803b7531457e303d14310e1030ed1420083ee20f51c00237e31521117710c1b93765c25b84b509e2b80087c00b220b1061d41cb1b11a81c31ab0a17ba2b310c0a07b71aa7b213e0007b00086287871ae1a51a74b83d93b63b43b33b03af3ad3ab6280077a92523df1aa4be0a53e83c70083df79f10d00910f11a1010ec4ba4b84b409e0a14543d400017079d7982af2b12b51797bb17b06f78729c79237f18725300603c7860047852e178038737e37536c06d5b324703d46403714338177577437d76f01d76e15115014f29018e35a0700950a637636d2af2ab2a92a72ad2b56287bb27f17b78775334a0db35b75309e0a537a76814176676513d26830e7620a928b0262773e41457537513253293830a11720083ef3f000414d1af1a62f241941809607b27c74b27c37837e31c74441e17441c41d0b830a30932d48500273a0050b20bb08f0a108633230321223e38311c1dd0662d424725273735f0f00a82f134323e09e3e42f508b2f57012f41ad0a173116f0a831b2470b10ae3242332471703e706b42041f0700b12a406603c0a500014200027d3f43f63f52533e314237a1d41111ad32041b17417909e1ab0811a13153163042fa2fb2282081fd3711cb00b00a44243f43e43d4404411077531ad06d00616e06d3f13f23f371f02a28271f0003467183e01ad71771100534a0007087067052437011a91091074316ea6f710907c00607b07a0790782ee0021ae1ab3393306f113d4500f338000514017517871e1730c10c00ba48b06c1c210a12a47414d24124324500037717717317116f47a06a06d3d742606b02a0110040263d610c0704234214244224251be3ea3834af0a009f3bf0070390051802cf40605f11c1a51a902245000034d6df27327a1480fa1040004b64b01af21e1721711702ed0f01110fc0e60db0d010612737137a3423b73b03d02aa15e2a13e26d82ed01d13b0652466d50502bd0012b96d44186ce0000ee1250e40d91af0ed0f70e035f36736635535434c34b00334513e3c43aa3a439e3993940083c610f0070007865d000445545620a6d010731010a6ce2aa2a60370360350342960002983cc4723e80cc0cb0ca0c91f238f24540713d0073dd7ba1a61a200a4533d87522726b410b00327b3f746f40b0093d23cb3ca40840940a71e06305f05d2d32ca00134f34a3462401440050570480402c42b22a92c534403905034903a03c03b03a0392a423e14213d13b4460374012a36ad03c13f3d17523426ac1f03464483de3e17866a120f69e
def certRightp5 : ℕ := 0xc30b1cc39c2fbfdbfdc02bfdbfbab8a98865a98be2be3b27943bd8bd1b2abbeb77bb2a44bab62bb9bb9985da18b8bb71aa493eb7a8d0b58b70000b65aa48d5b5caaa9ca925af1b40abbb41b3a000b1cb1bb13acbac9991b14afeb04b01969af2aeaae7961753ae1a8f95aacbac98b7888acdad4ad2accacaac8abaab7ab0aacaa5aa38bd887842a90a8b860a89a8683b008a0d17791d87a8de853a6fa70a31a34a33a14940a62a1198c9829425bea0c97e962943954982a6188aa2710b96599c9669b555199f9b531b98da3e58199f97b91310b9c29258a5a3b8789259c7a3ca4a9c3a1ea49036a1e840a43a3e2432413420089b08c6a3288562534262703a37675206e3a53a039f39a395a195bf87a87a32ca2185c85a1af9fa88ca1380b1ad99503891a9b693c8789fa98b98c93e8de8a59663779f693754a8079ea8658d510c9f79f59e08d08ab8b19f69f495100000096c5868be8799e49cc96b9dc8a65b69485bb9569c54b68788419c992500694788393b95730f8a788488890f97a27b8ad8a893806b85997e14127393c9399aa9a837d31551d9b19af52286230f9a785997e93893a84d9449a20008d096699d16f88787d2d283931f99594894293784097588193c93898b35393e99094898c8b78888d092598795a71f5209816af03d96394c9458b094188488287d93b97c93c9374b934c3ca00917690d0715bd8ad94306a80b8de96e9230004b893d93e87c87a84d8878a88e58c995f48488788395931a93e80b8d694a94794594288687b93b93993784d3195558d593e93c93a93880c8d88db80b58541c00292787892541351788188187e91090e90f90d90b9033940c28fa3141b01448608fb4998f78e506c8a58c888b87f8a787e89784a8ba8600368b58b38af8858a88a687981384484288f88688487d87b85320e86986486285d85b85885685100027600484384183e83a83881b3e40a53947ee0007533a43dd3b03a47ed7876283d93b73aa1030ed3e03d03e006b7687b24bb4b94b517720c20b13e13d26838134200824614234837823e21235f0a444c03c3434870083ee34e34c34734534b2b310c06b0001ab3430713e844721101d10b10c3dd3e10000070ed0ec7bb3453b73b03aa3a439e3993941a81a330e71e1ae38779d1ab00607175347b00073a31a31e1a51a737e37536c35a0032b27877981721af1ad4404414423c67743e13d73d632d2465c255730e17046f14310a43055a27d4cc4be4ba4b810c1f23150012ed6b46df38327917938106b10b00520f20d20b52631e4b41ad1731715be5bc44244143f43e43d4403de3c63e13d83d73e05b54b05b83e33ea76637e23f00509e14320f51c58427a31800341d00a1773d23d124758a58a0001ad55120e20b20d10821131331157f27527348147b00017137637a78658845727717827327517158448048a0b106c10d13a31a31e31331731148a47f37c3865c24bf58f14155627d0070035b84b548547b5b324714271f47a47e07124606f23e14203600617548400017516f48638227c1ad7530a127b2790a148703d4534473ea7171703e700020b20f20d00971f1ad5be58b4bb27d5882790a800617327516f27348358758347d58138037b3795bc5892b227c2b12ab2a92a72ad2af34d7172470a117417007020b20d20f10b10741e3ca3e334a1407870000a542313c00070630f4131430091410070360350342b032c00430e17617517317116f47a06a47400749948b06d05f05d37d38613e14200617a00000617116f17533933058702239507152340740840940a37f00607b07a0790782ee00217b17900241f41410610906f10e10a27727327927527b2777534be3433420033ba1ae03c0003185542454513520f710141a2d32ca34f03741b0035213173183e84b94b239437f31424524303d34834e34b34734534334c3604b84ba4af3b63b403b54d30f54b71f14346541900513f17231513f44c03803755001d10a00431432c3133110071a91a71a54b45bb4b75b74b35b54b10a00a351d3c83b33b03af3ad3ab2106283cc3cb3ca7ba71e10c10710920c00900431210c0052ac2a810d10b10910743100200521300971f1a91a71a51a33774cd00923f03b1aa1b10001a81a427a17827f78627446400400000a10d00903c24624910f00724124324575213b14113d45245003600034d34924623e14013f13d13b44f44b44955334600144d34a03c14113f13d13b44624014400503a03900113f03b2412a400514500034423f3434ae2b12b57bb0002b2008534

def expandp5 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 2055 then sym :: acc else
      let shift := 12 * (sym - 2055)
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

def fp3 (x : Fin 5 → Bool) : Bool := (4294504072 : ℕ).testBit (tableIndex x)

def permp3 : Fin 5 → Fin 5 := ![0, 1, 4, 2, 3]

def permutedp3 (x : Fin 5 → Bool) : Bool := fp3 (x ∘ permp3)

theorem depp3 : ∃ x : Fin 5 → Bool,
    permutedp3 (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ permutedp3 x :=
  ⟨wordInput 8, by decide +kernel⟩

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

def fp7 (x : Fin 4 → Bool) : Bool := (64744 : ℕ).testBit (tableIndex x)

def rowsp7 : List ℕ := [0, 2, 3, 4, 5, 6, 9, 10, 12, 15]

theorem rowBoundp7 : ∀ r ∈ rowsp7, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp7] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap7 : List (List ℕ) := enc2 4 4 (rowFun 4 fp7) rowsp7

def packedp7 : List ℕ := [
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

def certLeftp7 : ℕ := 0xca4c9cc99c96c94c8fc8ec7cc83c77c74c55c48c4dc06c21c13c36c34c13bb2c20becc0ac0ac0ac0ac07bf3bf1b96bebbe7b09bd3be1b1abafbe0bdfbddafdaf0aefb96bd0bccbc6bc5bbcbbabb9bb1b8eb9eb95af2b8eb8db03b16b14affb06afcaf2b35b33b32b28b1eb0db19b15b04af0b10b0eb0bae7b09b02ae7afcaedae893785bae0ae4acba548a586199dadf83ca20adcacda4c8d2381a411f71e60d038fa23acbad08d2a7e87fa97a4f80faacab24cca9cac3ab3a9da18a21a4f801ab0a81a7fa4f89ba1bab087daae800a52a26a6b7fb2e3ab8a22ab2ab0a5821ca4ea23a51039722a65ab1aaf183a77aa8aaa95a7ed8f2a8a8848d08f88f5a1d9e08d917586a7e3882a9a152a16a9ba91a158a5a9d8a1a52a21a4e32d9ab8c68c77c98a186b8bca7803e884a3f8a4868a633de0f813a9fe0e6a31a80a5598b8d7a61a76a03a6f86389f7b0884a27a3fa6da6ca6aa69a54a66a65a45a578a2a62971a5fa5da3e0e2a468d5a58a56a53a50a4e86d8e7a4b38d3e3927a15a3812f3648da8f48a1a3725ba2c29399da408ab8a38a0a378ad8a9a3189fa3ba39a27432a3290fa2898a0051522992be45c3999ac9aba22a208a4a178f28a11ba0778d89dd9dc8a00558d49dd8fd1e48f88f58f08f087289f9fc77794f0859611d38ad8a906c9e918a9e80218d78cd7508d794638d13c2121b78ba8ae9dc8a089276388786889f8859c89c79c68ab8aa8d69d09cd9cb8b78db9b79b69b59c289d9518f694f9568a88969b09378d88d59a68e28dd8db8da95898a99b98a8689808ef97787c9588a08f28a28c89288d586686b8a895194f88594a9348b08dc9378a58cd94293889d8b18ac9288a48a291b8b38dd8f48d88f18d78a38ef8ea8e78db8d98d68d589f8d48c28bf8ae8ac8aa8a78a38a089e89d89589388a88488087d87186f86786251c84f46444714384b00084903817283382f3bd2451d43be82110e3af3b63b03c23bd0a38190068168150a372b6286285d03b33af80709e0a335711b3b34131ad3c83613ab51730f3b03ab0a314575327c0007f42e52937f07ef0387e91792b24642d47950712cb7c47e00097537dd7dc7db2e122744f7d839e2497537d64ac4811710001480061aa7cc7c802f7c93427c474f0a53b63b43b33b01ac7be0035851747b71ab7b41041454df14a0073f306d7af0e10e00de4ae0a43bd3b01b162878717b7ad02d02a29d2ca2a572c0ed06a0df3d70003b43aa3af3ab6282b27bb06f7877535b303d03746414379b11900727c10d02713a1040ee4530f934c43f0951ac1aa79f79e1ab11510b0f70f64484b40280002d479679579410979343671e7927916287bb17b78727f17b06f14503b7872b306d21178b78a35f2d444e00819830e06c7832b31ad02a34d34613c1421b33333e251f77813b1ad77605b51c1ad76e3604cc17132d1ce0a40052ab00829801200402f2d02733da52a10a37a09f03427e3e704f00200508e34c2323a745e46115d0a41dc09a0a14bd17127a1444bb00404606f18f18e3252f93de27337f0025a40c50a10981425690b117507127c1780a175f3b123c3523b506d00a4824814801721792893ec7537870002b31ad10e24313d5bb4b634a16300843715715643316c0002ae1aa00824110741e1da37235709900656944a43516845051c27b17010e00800930523e0392b129f00014048848748948a3957563bc75502101809a7501d91d836436535374339509f49039d4760e547375107149816f09935225d23c3c83ad1783a627d1423c31102483d43b94af34d3a51d40f07460a409e0a12b37490bd0ba0a137935e49137e17034674600a3763eb00247f3990d63cc1f734f13c3e73c34b74b34af0a009f42a27e2523883640cd0a43b11dc2b306b07707632e03932203c13e3b730524819801d00402501229800037a26918a1b112732a31f46806f0680610051862f333f5865a31eb3691312520f03d93bf3a50033a74233fd23234c47e0a908e2923444555292b317610c0083883d220135411b1100fa3c73be3ac41640f4034581cb45235f3b71e61061ad06d73d2ed00943d47247447573c06b06805504631f3042f200135404e05b0612f830a31334973a0020851471271062270e53d33b839e39d0033ec42f41d4093f844743144c4434411ad73934708830e08a0870864cb34706b39534a47b1777867360d80d70d60d573217344244b17673027900372c00400029f2c60f812551c00600133a72313f72204104003f14271e14171d00503743c43b75223e7183a120f709
def certRightp7 : ℕ := 0xade004c9ac97c3517bc0fc89ae9bcec75b61c06b8eadebc1c20c37b93c26c1cc21c1cbebc11bb1c0ba9aa9caf2bf1becbe8be3bddae8b9abddb1aa8a872b83b96006af2951af2bc74cdbbdbbb320bb2b9f879b3fa3199d000b04b17afeb32b30b49b0bb04b34b0997993a94e94cb16b14afb89faf7afc8848bcb038c8afd006ae98b00a5ae4a97ae0ac3acbade87f00914017b178ad503886738387934e34b493aafaceacd009884aaeaaa98a06f037ac2a4f0718a7ac4a54a1ba5ba22a1d246a4ea82a80a509acab2a9dabc8d20a5a23aae4cd5680073c8a66a65ab1ab759ca65ab3a52070142a22ab2ab054a8a0a9f8618dc13ba03a9a8729518db8d8a210028f452f9ce13f8d5a9f51aaa0872882a7786303b8a2628a51a20a999ac8c5962342a91a89a7900013b89da638a5884a8a5c64b54c7a843768a2a81a7f867927a628d0937a72a71a150a589f98b98aa6ea5aa6b3c8a55a67a51a24a598d590ea61a60a5e12430ea3f8a4517a57a54a51a4f93a867a4c5965ca8a58a0a4332206b8f58d9a318a034ea3800998ba419508d7a31a159dd9dca30a37a3c1ae99d71fa33a2fa2ca27a2d20d51b52210b4998b0937a23a218f020e8d88d532645f8f495194f8ef44e8859de8bc58692fa039278a58a09669e91738aa17189b5838f69569488e724798441d8f08e51708a509e4924c75975639e29518aa8a206c37c93498a86789e8db9b79b68ac94f8a45be86a9cc9ca8f89c89c79c69c389f8af8ae8ab8aa8a90069b19ab9588d69a79a58b095a9378d999d99c98b8c82468a397890c8f48d59378a58840a08d78d486d95690a95089f94b9368b38dd8db8d89459435b289e8ea8f69299278ef91c8fd8f88da8d98f28a48d68d58eb8d48dc8da8d78a38a08678c38c08af8ad8ab8a88a48a189f88589689488b8850044130058708682107c41767dd7227dc1ac81632c2f217610810d42300934742a1aa31840f42341681642a3fd0a516e0094984484133fd40328941d4091433ac4034804bb4167f40003a133a42f7f432c40f4033f844b43c4527f427c32d30e0084307b771f7b478a44132710613f32320c0a110e43b0a54470710055b271f0a50a144b43d1ab2af3577cc7ad3611724531ac03642714334651d06b00341d41640f4090007870a435709923f27c1774b632c0713951ae4cd1ac1ab1a91a71a33f33a142f41d3f844844c43f17110d1074174254180083123401a54c07914b54b24033fd3f843179e44c44144b3a700133f73a72231331a1aa00000410b32631731371f31506d78717b27c1ac41f2b20071a31a51a91a71b11af10d45500310920d41e00400910f00020b51744743144c44244c44344244143c43b75200200851c17958742a71f03931739534c0a151c2474245830f00461763225624c652a24500527b17745151f27c06c33f14752b51c27510a14031620e31241610810742638a5c600010c2321ad42b38e5ca14129f00017147f37b5b710b10d51e10e3484811ad24675027c1ad3cc10644a13b24524345a5504c25c738b06a14148f48248117013d4870060022b31ad1421724b45b937d3b717027a2772752730980063945d043345545832d2ae1aa0090052483b710652121021320d20b71f20f3222b31ad06d00900402531458a58448117416f75300752371f00027c17214203c24055324403c31931500214227527327727978617700035510910b31417627927748458858417151c0a41790a103c4ae24114349139900617548038237c5be5b817a4b32b31ad5bc4b937f5c55bb39e37a5b75824b23461423eb00339535517516f17348d48317938817634a03927c2274cc06c2750714985be58b11b35a4c64b83d33b83a639d0033c25cb5bd38f3814931715b85853b10a113d13b45e00103b1421404b734a5ba55241a10a1071094170045913893132434c055e35423f45b45845313a24154f03d13f1412795883563803474c25bc4b309e0a13be3af5b637a27348547e00757f75300030e1ad10e0a42695c559012734e34c3484ba4b84b43b63b43b078734375337e5bb5864b627d09f34b03d24624923f24324514314113b13f13d45944f44b03800013f13d13b44c45045234d03707047b36035534b3773434c14b75b34af0a009f3c83bd3b33ab0a36287bb27f06f2b35d007147b32d17917517316f47a00206d35434700600027317517317116f49800617b78717814300a00030f10c72b00300531432152900803603936000546414113f13d14403d00523f13c00114503b0003422414ae008534

def expandp7 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 2145 then sym :: acc else
      let shift := 12 * (sym - 2145)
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

def fp6 (x : Fin 5 → Bool) : Bool := (4294766216 : ℕ).testBit (tableIndex x)

def permp6 : Fin 5 → Fin 5 := ![0, 1, 4, 2, 3]

def permutedp6 (x : Fin 5 → Bool) : Bool := fp6 (x ∘ permp6)

theorem depp6 : ∃ x : Fin 5 → Bool,
    permutedp6 (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ permutedp6 x :=
  ⟨wordInput 8, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp6_false : (fun y : Fin 4 → Bool => permutedp6 (Fin.snoc y false)) = fp7 := by
  funext y
  revert y
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp6_true : (fun y : Fin 4 → Bool => permutedp6 (Fin.snoc y true)) = fp5 := by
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
    · exact ⟨wordInput 3, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 3, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 4 permutedp6 s depp6 nonconstant rotated
  cases b
  · rw [eqp6_false] at reduced
    have := lowerp7 k reduced
    omega
  · rw [eqp6_true] at reduced
    have := lowerp5 k reduced
    omega

def fp2 (x : Fin 6 → Bool) : Bool := (18446743940515020992 : ℕ).testBit (tableIndex x)

def permp2 : Fin 6 → Fin 6 := ![5, 0, 1, 2, 3, 4]

def permutedp2 (x : Fin 6 → Bool) : Bool := fp2 (x ∘ permp2)

theorem depp2 : ∃ x : Fin 6 → Bool,
    permutedp2 (Function.update x (Fin.last 5) (!x (Fin.last 5))) ≠ permutedp2 x :=
  ⟨wordInput 18, by decide +kernel⟩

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
    · exact ⟨wordInput 3, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 3, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 5 permutedp2 s depp2 nonconstant rotated
  cases b
  · rw [eqp2_false] at reduced
    have := lowerp3 k reduced
    omega
  · rw [eqp2_true] at reduced
    have := lowerp6 k reduced
    omega

def fp1 (x : Fin 7 → Bool) : Bool := (340282364464762665073855124798493949952 : ℕ).testBit (tableIndex x)

def permp1 : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 6, 5]

def permutedp1 (x : Fin 7 → Bool) : Bool := fp1 (x ∘ permp1)

theorem depp1 : ∃ x : Fin 7 → Bool,
    permutedp1 (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ permutedp1 x :=
  ⟨wordInput 6, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp1_true : (fun y : Fin 6 → Bool => permutedp1 (Fin.snoc y true)) = fp2 := by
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
      permutedp1 (Fin.snoc y true) ≠ permutedp1 (Fin.snoc y' true) :=
    ⟨wordInput 6, wordInput 0, by decide +kernel⟩
  have reduced := gate_elim 6 permutedp1 true 8
    depp1 nonconstant rotated
  rw [eqp1_true] at reduced
  have := lowerp2 8 reduced
  omega

def witness : Circuit := ⟨[⟨.and, [3, 6]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [10, 1]⟩, ⟨.and, [5, 11]⟩, ⟨.or, [8, 12]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [7, 15]⟩], 16⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fp1 10 := by
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [FanInTwo, witness]
  · decide +kernel
  · decide +kernel

end PEqualNP.Outside.V_meta_108203__k10

theorem PEqualNP.Outside.V_meta_108203__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282364464762665073855124798493949952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282364464762665073855124798493949952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_108203__k10.upper, PEqualNP.Outside.V_meta_108203__k10.lowerp1⟩
