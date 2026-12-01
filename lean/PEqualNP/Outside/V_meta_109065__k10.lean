import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_109065__k10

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

def fp5 (x : Fin 4 → Bool) : Bool := (65152 : ℕ).testBit (tableIndex x)

def rowsp5 : List ℕ := [0, 3, 5, 6, 7, 8, 9, 10, 12, 15]

theorem rowBoundp5 : ∀ r ∈ rowsp5, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp5] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap5 : List (List ℕ) := enc2 4 3 (rowFun 4 fp5) rowsp5

def packedp5 : List ℕ := [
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

def certLeftp5 : ℕ := 0x69fd3da234b690d1fa3b3f68bd0ba0b3f677cef9df0b662c238af0ae27ca7946fbe4ec3d7eb22e07c837b31f630c597e2fa60ec057bb01e00bdd82b04600c0b80f015f7bf37bef8defbdb79af200100401e6599698ea14668d30106589b8ca4028b000902466aa41ca6c000334c78bb8c5181cc39413001ebdad65a4b41662c996ed24cc20e30e5b0b195a5249dd372650045f573afd8ba6488386747b2be5703925891c1a11d43a871495ad954648c597a542a183308f1520004308f16725148a645e4b5962abf0d729c67ca40515ee51ca1006bcd78b2300126c1f03d0780ec1b807600406d6d7b000b465f4970cea814bae14dab2161a985b61ae4886950a2a16606b97d77c0048f4d0af97f2ed0080d57caf85ef22642806
def certRightp5 : ℕ := 0x2c5cf39bf4be0ec239034662e1a78333fdefcf59e069e27c3f98b2fe5cca994b0061ac0180b235e3c017a100839c5b8af14df5c3d7bf0b611c0382d92e0720f812fbdfcbf57d967df0bdc0daf28360ccbc83480026ae5001af3194804c91020010a81a137076e7a4dc550089c94f26c552a854c297720c0178c975ceb856dad16c48015003b53aa5d49a8d8bf1662ac4f0d0a696b06b0006597c9016cc3fdaaaf83970c1161c984ed7d4b2f73967dcfd9fd8c517142b8c4d00092da614d64d9cbb871a6b3d642c357d1700180519abc8019c700066c03c8f9121b4819011fe3f4009ccb5a0117c30092eb315f57b004e69cc2d271ab2562c605a0b0cfc8020cee556b2d15fabb647ddf70cafc9dcbe208004e7907072c8c9c998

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

def fp3 (x : Fin 5 → Bool) : Bool := (4294492160 : ℕ).testBit (tableIndex x)

def permp3 : Fin 5 → Fin 5 := ![4, 0, 1, 2, 3]

def permutedp3 (x : Fin 5 → Bool) : Bool := fp3 (x ∘ permp3)

theorem depp3 : ∃ x : Fin 5 → Bool,
    permutedp3 (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ permutedp3 x :=
  ⟨wordInput 9, by decide +kernel⟩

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
    · exact ⟨wordInput 7, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 4 permutedp3 s depp3 nonconstant rotated
  cases b
  · rw [eqp3_false] at reduced
    have := lowerp4 k reduced
    omega
  · rw [eqp3_true] at reduced
    have := lowerp5 k reduced
    omega

def fp7 (x : Fin 4 → Bool) : Bool := (64704 : ℕ).testBit (tableIndex x)

def rowsp7 : List ℕ := [0, 3, 5, 6, 9, 10, 12, 15]

theorem rowBoundp7 : ∀ r ∈ rowsp7, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp7] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap7 : List (List ℕ) := enc2 4 3 (rowFun 4 fp7) rowsp7

def packedp7 : List ℕ := [
  0x100d79732de000177abd4668c47f0fd1f83ec658ca1920cc1b1fa0031a20306780b19a028658096445800025a32c650c90d2012fcd56de23feab2f0800bbc7f0fd1f83ec1b2f00d7330018cb8d632a354c98d400066a043eb,
  0x11a400c6880c19e02c6680a196024005fa048cd8c30cebf20a06581d67463d9a97f00400068a7e012fcc02981bf09b44926e1357defb5f52661f6fa12f0e57cdcd21bbe4e44ff667bdf99af65ebbd57a5fe0c8bd179ef3198,
  0x1c069b8e7e02c03801398000da4e5fd85720401082a9239801ce58dc39236ce38da38a365b49d1838698808481fe11db09bfbf60d4d0eafbf8a814c28d1f80e9aa3fa3c77ec1a9a16e4189aa831000aa94683a0703f5fb80d,
  0x12662a8988a925e2a1c31f0272fedd2a30c0b7a735323c0e1b6ef3fe00e725481c751e715471cb52273549104c0c0d0808331fe0c9aa3fa1fafdd4c88b5422754606f726831cda1e076b2d558af74a8c1c31f0c0b9a6f4cbe,
  0x1c1e008349f57181cb025eac1c1af06e6dc168c65da3297a8cd2d15f51869c0325b0709865fa3457c7bebd26db589b8352679829125ca4096e8ee5aa369668d40060a3399b0acc087d69e456a5a0da025655e5bc79ac9a8ab,
  0x136d0bce4c2736f7f14f2965243f01d03780a151b41cecdc6b5ad038000a854903a0703f6021ac6b40e07e6065164054466e35d08870e681fea1afe2922080eb089febde19d0b39b130e403ededbd783835e0dcdb84042392,
  0x1c4ca7c9e625c497933ea610ef7e33e67bcf59e73c677ced99f08675d739cb38e705429b83483a80e0ac695f905032c138001a033b0980738ea3ce6a922080107f839206140808413963e0e48e938a39f37b5b35ad9ce435f,
  0x1c520d48200420e0dc818342020cc7f8321fa0c40025ac517e4078cb01cca4b2e6c31f84c68b0cbef7ce3394d54a75c67af66da1707f60651a728039cd2007247f1c51f98448285886073c808566d073b374051fb01357e27,
  0x181cfd0cba7ac4a6553c9934f17e335e81d019ff16677ced7c2f9defc219d75ce2bc559fb384668c419867c0dbf203c6580e6525973618fc2600139a601a43400400619d031471c400e71d479c952072d489cd5257fefe03a,
  0x13329f8cba7d32a9f0c9a7b1a1032fbdf319f0363394d54a75db685b8c651316aa18080dcdb03b3517f713e2651a46314625c49a1f3ea610efa1b42e81d019ff42683d0513cf6df0bded781fe10cebae73962acfd9c0330fd,
  0x10766a001000c5dabf13e2653e4f14691800a60714625c497933ea6d125a1b42e81d019ff42683d0513cf6df07f8321fb8c3d117b16562fc359cf39671ce03f0349998209f8cc00632e9f4caa7c3269eef2800af402317006,
  0x12891890de2889e7b6f139b1357e35967acf39e33be76ccfa22f6e8cd17a2b588694dd045760cc00633d7b0fe008405449c800e734791cb1e27147742837a32c0e903092d80de6308b48273740566a5ff08b931118a533975,
  0x101e32c073298258bb12df8bcb99530877c119ef3d679cf0666086774dd0473b6671fb03af7e88d738af1567ece18c46619600c6545b99316cff8c3bf12c8008000052ca00137a6033466004006653048d403a80ea348c2a0,
  0x11018a757ea0cf9aef2769cd37a6b3ae69bd7ae9328fc19e0ea0a8562000107f85c206125b41ce6d875db01bcd2ea80a22a429b6b724647c8da5b4ae94d27a4b48eb3d1da370beb12083f31900632e9e8caa793269e0675f9,
  0x182e0108284b2021207f847206195b09c46e67a01d415d2f95b126a4cab88f5de54d79816f7669d74994678fc82ca18e300739a3b0e28e71fc010e58f8206140808413923a6179c96ce721af9b684e6df135fb8b27f719390,
  0x16e418afeaa0288aab2e648c8f91b4b695d29a4f2de5ac79a4759e59cb18d746e17d62a4b2b9bc6c211b371b66bc0fc1d9e86e41887e416c4d164feb90100990b732c02b7f718656d419f35de54d79816f7669bd7ae8028cf,
  0x127918507b981249b0c0e6c2eaff0643f71878bb57e24bc99f6fbe08cab88f5debcccd7b16565ed7a020ccc1a0ca408021010903fc23b733d041425b61389a5f2b624d4995711ebbca9af302deecd3ae87e03b8330101d9e8,
  0x101033e0e0e58466bb13e60cbf788ffe45d5dab7566abd55aa7546a7d4d97b5e9cd06e9860da8939001ce58f82018182842f392d9ce41cd1ca714700ff07308cd735b35b7ef08e32c520ee0ce57c4f9832fa6081833e0ba9f,
  0x136ed7cdb42335cd6cd69cd8377ef08e32c5395f13e60cbe73f01601c0192323e46c8babb56eacd57aab54ea8d4fa9b2f6bd52c9841d41d4f4658031954f264d3c199835796bde61c89a574a693d25a4759e8ed1b8af0ae6d,
  0x14c85bdfa0bd32c01b2b9951a064c67e2780465330664cbe00cc7a6081984cccc1a19f07317697c49a1f3edf7af798f31645d5dab7566abd55aa7546a7d4d8bf0d6bd011078039cb51a72474902008404209c51c03fc1cc27,
  0x200c6582c19a08c6882a19e0a5a09a066e6399d99701107af25f74dc2693c0acc11aedd2228c9da71cd2168b5acf2ce58c6ba3715e15cdb080021050963fc201030764041d361388d78dd35a3620ea0ee268b27f5c8080
]

def certLeftp7 : ℕ := 0x358eb7d6bad3586a2d11a7f4ee98d1f9ef36e73cd190f20e3fc7b8ef1ce38c6d8d30be08c9b92f18de2c5994727e4cc95842f0e49c6191321640c7d8f31d60fc6f8d719e1bc3385f0ae0bbc9822fb61ec3b7c711621c3f80ef1623bc17d7105f4be5872f761ac3185b01e07bfd84b06609bed79b025fdbe17b6f18004cc7fc9b1f40eeb1436dad8d91996e2d6830558442292905009792c10e8810fa1740a8114f200af67fc9b1393f24c4fd9fd3ee4d63339e8c5169c913325eb59692ca0db0520993259303c008a02761ae04c082424a8b026d54e4e09291b234844ff9f6592b155f86d4064ee5f32380c0de01c020ccffa5f000802ffc01a7100040d2c243bbe41c1cdad4cc995325ac002fd86686e14601448073448840fa9ec0049512724947c8e51a26b4d49693025f4bc021363f2
def certRightp7 : ℕ := 0x352eb8d6da6568ea3d439ef4f66ad2188f44e74bff91321640c7d8f31d60fc6f8d72ede2c9d93325624ca794b2864dc978c70760abfd91721e41c7f8f71de39c718db1a2d1c358630b610bcb7e311df4be5872f05f5c41836f1e08bed88b10e1fc3d87705e1bc3385f0ae14bfe0d301804c117a2f6dfebe37baf20044e222138c5571890d1c95610e8a600a581faaa93346c3f27ecfe9f726b199cf4628b4e480026d0109c5538057e45205014025e4b043a2043e85d02c138050052a24e4860d4332984863441a1317fc9ac82b55526a5c04dad3fe7f4fd9f93ef1862cc554928f91ca347fc9b135bff676004e39334081b5353ff25f77c0057b7ec0116e2ca4b499932a6439e41c1c80006cc8c01a5b4e44d89a93173ce65c6b870d0b59692d1592b155f93b0d72f8cd8d300e80101939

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

def fp8 (x : Fin 4 → Bool) : Bool := (65248 : ℕ).testBit (tableIndex x)

def rowsp8 : List ℕ := [0, 3, 4, 5, 6, 8, 9, 10, 12, 15]

theorem rowBoundp8 : ∀ r ∈ rowsp8, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp8] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap8 : List (List ℕ) := enc2 4 3 (rowFun 4 fp8) rowsp8

def packedp8 : List ℕ := [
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

def certLeftp8 : ℕ := 0x1a8b56ea8d3ba534968ed1b9f344e7ece79af3a66cccd99b3365fc579831665ec877e32ae57cb78070062ecb5926ffdf6ca592f18e0fbdd9371d634c197f722de6c097c711633bf97ef085f3c557c31061cc35863035e3c0983705de6c157fb04606be57e6fadf1be37bef29073f21b41cacf58f3011b8a917662cbba989732d65a38d0d060d00a235fc994e31672b8144b892306a990014ac50c5f4c780300c280001b410c23c4c0b392a61cb1a915249dd370680ced2979ac557e1ae5503920210c21213b5b2980780e3732940d8191da3ace41c91a75ee524a3944838002f45e4c8c0049c06ec0481dadaf60025f49850c7ed4ba854f8b71692764dab1d61a7d0d724834a7c5aeb325f5df001241342be5febb8020015f4be57c1cb39834645486
def certRightp8 : ℕ := 0x1abf57680d3d8df49e8fc679cf1c67fc5b9f30566d97d9a333e60c5981f2fe45c03802ffe15cb996321e29bc1966fc655bc193319610bd593b1ce4bbed7cf2360cc158ab1fe34c658c7055fec577c710e1dc378670b604c1f8381a5e7bcb81083e07bfb7e8335f70d77c2f349c96924a4e4985ae19db2a664d87ecfbc600120d49aa764da7f532c260d6001009fb3ee3fcfe9c7074e1c3403b8b4a614f0ca32c990010094b698531a6b26ca7549b978bf15e2aa6400480069ac7586af94b2f90083fc7eb5b5f064c668cb652014688cd332655963f45e8bcc0190538ed500219b00f2424506d0036b4022f96032615f57b0cf219cc392720b416538f71ab1d62c585867e40106759eb217f2ee92177dc32bf2772f88203639e41c1c80700000d91939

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

def fp6 (x : Fin 5 → Bool) : Bool := (4294506496 : ℕ).testBit (tableIndex x)

def permp6 : Fin 5 → Fin 5 := ![4, 0, 1, 2, 3]

def permutedp6 (x : Fin 5 → Bool) : Bool := fp6 (x ∘ permp6)

theorem depp6 : ∃ x : Fin 5 → Bool,
    permutedp6 (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ permutedp6 x :=
  ⟨wordInput 5, by decide +kernel⟩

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
    · exact ⟨wordInput 6, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 5, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 4 permutedp6 s depp6 nonconstant rotated
  cases b
  · rw [eqp6_false] at reduced
    have := lowerp7 k reduced
    omega
  · rw [eqp6_true] at reduced
    have := lowerp8 k reduced
    omega

def fp2 (x : Fin 6 → Bool) : Bool := (18446743803034337280 : ℕ).testBit (tableIndex x)

def permp2 : Fin 6 → Fin 6 := ![5, 0, 1, 2, 3, 4]

def permutedp2 (x : Fin 6 → Bool) : Bool := fp2 (x ∘ permp2)

theorem depp2 : ∃ x : Fin 6 → Bool,
    permutedp2 (Function.update x (Fin.last 5) (!x (Fin.last 5))) ≠ permutedp2 x :=
  ⟨wordInput 11, by decide +kernel⟩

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
    · exact ⟨wordInput 14, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 11, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 5 permutedp2 s depp2 nonconstant rotated
  cases b
  · rw [eqp2_false] at reduced
    have := lowerp3 k reduced
    omega
  · rw [eqp2_true] at reduced
    have := lowerp6 k reduced
    omega

def fp11 (x : Fin 4 → Bool) : Bool := (65184 : ℕ).testBit (tableIndex x)

def rowsp11 : List ℕ := [0, 3, 5, 6, 8, 9, 10, 12, 15]

theorem rowBoundp11 : ∀ r ∈ rowsp11, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp11] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap11 : List (List ℕ) := enc2 4 3 (rowFun 4 fp11) rowsp11

def packedp11 : List ℕ := [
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

def certLeftp11 : ℕ := 0xd19a2f45682cc79ef31e64ce19bb31e26c438d2f4e47bc594f01e0bc3792b01dfabdb80b1de39c2b8cf195e9bdf8a713e25c45882f661dbef82b06606bf1807015febf37aef2c7bb5ab489c92f3f67f4fc9358c44ce2a1f7402e416b2d2590508418062a819c02ab754a0181d45c8b7168001ae31e05136b9a8c1161c82a95b8b49682c80da1ad9195d0025b8b294a6005a05596128e5144525c4b694d1c237004a7a242b43891588245571a4cc98acf596b140294f1385649e13b0fc9112624d4648c546a7e2772f944c4b0cc1a56286d0d72f80044a89200d552bb26aa895aaa400040d4c2925069e6ef835560abd575ac880ada1e006
def certRightp11 : ℕ := 0xcf39cb125f0cf98033d678ce39befd627c458d701648c3b7df19e0f3981a2fe632bf04ef1e63a2678d301dfac638ab14626c47886f6debbe182706e07c0181701dffbd37b2f313955f12802968156584a3945114a9535c3c00096e2529e530a4d30808532008005adaf60e8e21051a2d000100900acb5d225c4b694d1c0d3894a894c292506ad624a9d06ca814f2964007dc979fb3fa7e49ac627351822c3900ccb583686b3909ac830354648c625c4a51aa249b1fb26a7f4fc9f725f16dcbc5f8aae3567ac5890ad56593346e00941a7e890ad224931bbe000cdd7b00ab709dcbe880011692d0590afd5200139e41c1c80064680c9c998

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

def fp10 (x : Fin 5 → Bool) : Bool := (4294494208 : ℕ).testBit (tableIndex x)

def permp10 : Fin 5 → Fin 5 := ![4, 0, 1, 2, 3]

def permutedp10 (x : Fin 5 → Bool) : Bool := fp10 (x ∘ permp10)

theorem depp10 : ∃ x : Fin 5 → Bool,
    permutedp10 (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ permutedp10 x :=
  ⟨wordInput 5, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp10_false : (fun y : Fin 4 → Bool => permutedp10 (Fin.snoc y false)) = fp4 := by
  funext y
  revert y
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp10_true : (fun y : Fin 4 → Bool => permutedp10 (Fin.snoc y true)) = fp11 := by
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
    · exact ⟨wordInput 5, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 4 permutedp10 s depp10 nonconstant rotated
  cases b
  · rw [eqp10_false] at reduced
    have := lowerp4 k reduced
    omega
  · rw [eqp10_true] at reduced
    have := lowerp11 k reduced
    omega

def fp9 (x : Fin 6 → Bool) : Bool := (18446743803038531584 : ℕ).testBit (tableIndex x)

def permp9 : Fin 6 → Fin 6 := ![5, 0, 1, 2, 3, 4]

def permutedp9 (x : Fin 6 → Bool) : Bool := fp9 (x ∘ permp9)

theorem depp9 : ∃ x : Fin 6 → Bool,
    permutedp9 (Function.update x (Fin.last 5) (!x (Fin.last 5))) ≠ permutedp9 x :=
  ⟨wordInput 12, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp9_false : (fun y : Fin 5 → Bool => permutedp9 (Fin.snoc y false)) = fp10 := by
  funext y
  revert y
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp9_true : (fun y : Fin 5 → Bool => permutedp9 (Fin.snoc y true)) = fp6 := by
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
    · exact ⟨wordInput 11, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 5 permutedp9 s depp9 nonconstant rotated
  cases b
  · rw [eqp9_false] at reduced
    have := lowerp10 k reduced
    omega
  · rw [eqp9_true] at reduced
    have := lowerp6 k reduced
    omega

def fp1 (x : Fin 7 → Bool) : Bool := (340282366920938387923943235182970011648 : ℕ).testBit (tableIndex x)

def permp1 : Fin 7 → Fin 7 := ![6, 0, 1, 2, 3, 4, 5]

def permutedp1 (x : Fin 7 → Bool) : Bool := fp1 (x ∘ permp1)

theorem depp1 : ∃ x : Fin 7 → Bool,
    permutedp1 (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ permutedp1 x :=
  ⟨wordInput 22, by decide +kernel⟩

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
    · exact ⟨wordInput 23, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 22, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 6 permutedp1 s depp1 nonconstant rotated
  cases b
  · rw [eqp1_false] at reduced
    have := lowerp2 k reduced
    omega
  · rw [eqp1_true] at reduced
    have := lowerp9 k reduced
    omega

def witness : Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [8, 4]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [3, 11]⟩, ⟨.or, [12, 1]⟩, ⟨.and, [5, 13]⟩, ⟨.or, [14, 6]⟩, ⟨.and, [10, 15]⟩], 16⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fp1 10 := by
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [FanInTwo, witness]
  · decide +kernel
  · decide +kernel

end PEqualNP.Outside.V_meta_109065__k10

theorem PEqualNP.Outside.V_meta_109065__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938387923943235182970011648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938387923943235182970011648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_109065__k10.upper, PEqualNP.Outside.V_meta_109065__k10.lowerp1⟩
