import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_105683__k10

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

def fp4 (x : Fin 4 → Bool) : Bool := (63616 : ℕ).testBit (tableIndex x)

def rowsp4 : List ℕ := [0, 3, 5, 6, 7, 9, 10, 11, 12, 15]

theorem rowBoundp4 : ∀ r ∈ rowsp4, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp4] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap4 : List (List ℕ) := enc2 4 4 (rowFun 4 fp4) rowsp4

def packedp4 : List ℕ := [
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

def certLeftp4 : ℕ := 0xb67b64b62b56b39b3cb33b2bb29b25ac7b1ab03aabac0b13afea8da8ca76b03a9badaa8eae4a98a8bae9ad6ae3a76adcaada9ba8ba8ea98ac8a9dab4ab8a8bab1ab0aabaa1aa0a9ea9ba8ea8ca8aa88a82a80a7ca79a218549259a39a4a74a72a70a689ad90f84b841844a63892a64a62a619a4a259a384a84b9708c699091aa49a24a1ca1b89389597fa3a837848a2e84a8f8a268f28eb93c9aea218918528f38c29488ec9448999cc8e79ee89292f92d86e9f38cc93d9e78d184a87e9a69d79ce9ca9d58ee9cb93d8948938918e599490f8e49a59b29b09ad9a399c99b99686e8f889889889385397b89191c9188a68f28ed89289983f82e94394a91b93e90f89793c86b8948e48f88f68489268e78968718c28909229208f68f49138e78718d18e290b84b87b8798389028fc8a78a48ee8ec8ea89a8978958918e48d18ca8338c384b82f8b48a58a389b89889689489289086a86785e88482e87686e86986682b85c85985584e82e84284083d83a82d75324124324578724953443075310f00751781f14217817700044f7f28111ad6280076281771ab3c23bf3bd0a32752772792b227f06f1450044c44bc0a47fc3517f82470921ad1423b56281191787f04af2e512f7e85c84c57e67e55285252107da0001ab0a47cb1b17bb75371f7e20ee29813a1780081637a42a12930e30181f81252090707db0f901403b7531787d47cf03c27b7cf01200520b10b2115243c92053801425b30a07257bb3c23c03bd3b83b73b53b13ab1b16282734690050064d844b0a40a36287877be7bd1a431709f3b03c33b93c34c10a071f2931b31852f13263da29813e7b11072465252d416373b3893de2730a110a7ab7aa0047a920d7a47a230a1412ed1aa07132e32579f25224823d35e7593470072b317814279917a1ac0e10e00df0de7974510003a12b27bb17b7870007957947934464b20a41ab3c10f60ea0e93aa1ae0b13b73820713eb3bf2e572635e78578420f78378720f2b33425ca5c84bc09e05d2752731b32cb0311093263e738f2b100000003c0a117125e0011ee06444d2693b927d1773e713c32e3d43b93b05b94b500a1e11e036508d1ce1d617b06f34d06d13c0b476d3c911c31631f0040b63ae75371f0000701ad06b0110712693d23a51270f031f71713c3e23be4341420a138217817837f20138f38514276527e22739d39e3be1107521750aa0a90a842d0a400339e22734775e06a1e648848648548948724827e3b73e33da1060fb30442803c0700cd0cc3643880021dd0181e435635f06b21300771f20f20d20b00038538017200806d00627325e2323de3d33cb3ca3b83af3a73a600323d4213252524560400711ad10e07037f0c538d7591730ac00608e0ab0c534c37036943f2091ee37c1313d93ae0a175436c48f00a75258358444037100236538806e74454a74324974213f4bd3511413aa74113b14074039d1310723c10a211012711c1060fb0f00e53c34c14bb4b94b54af0a009f41c41640f40a4043fe3f844542f44a45310e00873c05404c3032fa19500919d00114f43643100804503773946b73801601c2a12aa04e05500046016d16800805d43543330b30a16216116044c52435134c00804e2fb2f23163487360690050613150392bd35414213e47400943b47347247147073000544944871e17648478672b48e48a48b48c48d4413470037260040002bd2b111a10e52400603a71713d2ed03743a439752342008707
def certRightp4 : ℕ := 0xac1b2d843b46b48b3d844b2cb2ab269a4abf892b03ac8a1f8f0a8eab684ba8bac0a9baada8cae3a8caea86fae4852add925a8eadaa9dac7aadac1a8b928ab5ab2488891a918f0a9fa9c89aa8da89a8986ba81850a7aa258949f585485323fa73a718ffa6a8c783f842840a649a384ba631aa892a249a299089186e89482991c141979a3a837894898a24a21a1fa339f084ba288728e896684a86e97f9a484b8a883fa118ee8f28e79ce9af9088988f28eb84a4ae9149948e58918529e08e48759cf9cc9d68f020e8cc8969a38928f49139af8d19a69b39b151789499d3b406c93c9388e789a8718925cb85391991b8a78a58ee89589a8918d19352b391a91492589886f8e489882d93706a17a9279258988948918e492392191e91691490f89283f87690c8d190687887506c8fd8f38f28ef8ed8eb8e789989686e8828c209e8aa8c48c20384548a68a489c89989789589386986b86988583c85287786f86a35686585d03685684f84b84384100441382e43b47047147247344943b70778543543481f14244b44f7f28117531781777cb40f4483fe1ab1ac74142141c3f848548648748844a4414492983e33d914232c1ee35a7cf48038d17740f3f83200005c839e0093240712733de10a41972216816306b4512b310a1aa4b242f4494480094b43143261ab06d52521000500930f41c35532335810e41931910d43a4392b31aa24613e00a1411090007aa7a97a41634c12775941723a739e41303979742842141640f40a4043fe3f844642f23f13e17000971f3a144644544a07106d24555d1423b40003c15c03cb3ca43430e32423f55156009f00514244c0041b30000032115245964c45c914210c42b10d10620b00810b24535103703d2b313f45e45c0375c15be5bc3823800711ac0001aa1764af3854531a91a71a51a30a571f7834ae42f79344a43f7941af47b2b21b11af1ac0073c31a71a51a33b01b016f4bb2480024cc5c032d00848743044700851743145632d0001103e33da3be4551e11ce5613254290042d44c627e31d0024530700080065c403835045871f5c63bc2b31ad5ca4c735b5c75bf5bd3af3a727a27727558c16f27527344144058507006917506b5c54c035445b10848c5bd16045344d09f27d09f10748938b5c75b94c24b435634835a4c64bc10f1ad4863851ad17a49059200038a00045f5cb3774af5b309f4bd35100617317116f3c810e09e0a15b237617736458a27927527327b27738338e5bf5ca5c84ba4b834e3c20a400817116f48849206a58810b31b58958b00244843543343116216116052438217607000217438c38937d5c84c35c54c14bb4b95b94b50a03813c035938478744745d2b313f0a406b49100017300631c17617117517348148d48806f59558d3803584c44b90035bd48907027c17916f17117b59106c06b00007027900034300954b0053be1107403b903d0051424540a14c545c0000a435035735534f34d3493434bc3d33ca3b83af3a639d0033bf3bd3b83b73b53b13ab0a36287bb7531ad0a45c013d13b45345155624224503651775371f03c13b03c24124313f10710941d41f45045200410d52a52821014121300755845420f20d20b71f00035434e03713f45144d45934c03945a13c13b45900132035614414003c24624924524324123f14313a78775300017827900017527b27327527727927f47a00030f10c72500500332131c52900803c13d00544600114503b00034820e534

def expandp4 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 2089 then sym :: acc else
      let shift := 12 * (sym - 2089)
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

def fp5 (x : Fin 4 → Bool) : Bool := (63680 : ℕ).testBit (tableIndex x)

def rowsp5 : List ℕ := [0, 3, 5, 6, 9, 10, 11, 12, 15]

theorem rowBoundp5 : ∀ r ∈ rowsp5, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp5] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap5 : List (List ℕ) := enc2 4 4 (rowFun 4 fp5) rowsp5

def packedp5 : List ℕ := [
  0x16b23fd03d2a44470398007ff14340714140313f40013d3fe7fe3427fd1f03420cf7fc2b046c0005b23aa1ad0a56ab00b2b14482b53de2a74432a94442ab4452ad4462af4477fb1ae4547fa0a52b26a11572107f915620d15520b1540002127f8,
  0x15686cc2a154a15e8088070372e624519424319324119223f19100036134230f24803c03a5686c16b214346f0003428060098053838044c711c0a56ab0005ca5b23c33aa35a0a209e1ad6bb80380203b13d03a13b45a4462a400034223e80103d,
  0x146a2b26a17fa5c43bc2ac2aa2a82a61b00a56db21c3540fb2b046c0005c44c10a51ad6da9e613f0499e580e80d80c0009e48018129e613f0499e514340b80e80d80c80780824980b80a2b50372e624519424319324119223f1917fe3619e403c,
  0x16e200b2b53de2b34492af4472b14480007ba2ac2aa2a82a60a41af6dd81c00f10b00e10900d10700c41224c00281b2987f8a7a32d12630e0cd00947271f3e81aa0071ad6da8177fc8168151af0fd8148137fb1a34674c036a1a54681a74691a9,
  0x124140824340924540a24740b1426cf9ea6e324980b80a2b57fe35b8298098283216e482740a24740b1428036e224118b5622dd9e92431858249e88238228217fe82081e23e81d6e317a80755d2c381f2454064580587fe81e24224023e81d141,
  0x11af0f30004ba2b31b01a81a61a41a20a53836fa81c00f10b00e10900d10700c41224c00281b29830e0cd32d1268177fc8168159eb7873e07f882ca7a00947271f3e80005bf4ba0a51ab6f940824000924340924540a24740b81f7fe82882b009,
  0x104f4532c013b45a03c7117ff7fe59c56936034f34831427e23e71280307413f07313d07213b0714652e78309ec0392e982b7fe59c56936027e82871119624682719424319324119223f19182e24882d21034f0f12b046c1ac0071ab6f95be213,
  0x12432a92422a724109f38810d3f752a14852814383c9f0a7b2100088363893129ed8348337ffa7a2791b62734134980c14930b848d09d8320007ba78675271e5d058b56983127620e20c20a07006b00817171304414280304313f05044c2ad13d,
  0x113f40013d3fe55016023e71284d84c84b84a42727b00281b2748498488478468451aa0075852f91ad1271a90f81a70e18441a50d51a30d44c63834cc38c8439f29f11af6dd8040a56db5c521d3611e783e83d2751e159d33839524a2ad2442ab,
  0x10c582e85149872d8520c31730c21710c116f0c00009f385385207b17307a17107916f07817746447a2f500037627a85107171f8502a284f44703980014340714140313f40013d3fe54b1599ec3426b17fe03c84e49e800247164143407141403,
  0x11ae85f0a21ac74510d1a60071a90ed1a51171a3116a7c85b3c13b71b01ae1ac1aa09f74400a27d1a82771ac2731aa2791c885a85985885700038a85634927e27a06d73f85533706d2f259d1e457e19d00039537632c30f07006e27b73e72a177,
  0x127742327942427b4257fa37634217974742617800683d86d86c86b27b19d07130786a2771ac9f99f89f786486347b2f157f2f28628588618597fa9f637630f06d7460f81a80071a70e11a50d51a30d49f283f9f574485b3c13bc3b73b43b01b0,
  0x103443129c82e20a10e00975029c0083ee43003410600481910d3f410b3f11093ef87032d30f20b74f00f86f10f01010b00e10900d10700c00086e6dd2a74432a94442ab4452ad4460007ba0a41af74a07e47a2f507042683d833273421275422,
  0x13328655971d87fa38f85417487d27575441b27887c41a2754192734188337fa87b07087a0068791750969fb8768758740008733839f387212f2107f912e20d12d5162519fa24c00975020b74fa7a86e82e30f71e75181c03710b036109035107,
  0x114088f07313d07213b07100080188e00103d2db84f45c06344703981280014355513d4fe88d88c88b88a48408a88988888788688588413f51a9ec38831588314153788248c09c4800810003bc3b43b035934388188087f16f75541687e9fb492,
  0x103975888e143557a0089f88789e88538a31f3883165921c85901bf89d27341589c89b89a88d89985c85e88c9f0a7d88b8141415399ec88a9fd8822774178977fa89687b2741ad89587d17375988f04989480f80d9fc892891144890039758074,
  0x113f51b4808b08af75927575416f75587a27d19f27b19d57f2f2a0689c8ad89a8ac8ab8998aa85e8a98a89f0a05a04a039ec7bb8a68a52f488286b0008a43768968808a330f75b03f14480380203b13d03a13b0390001428a2a02a7e8238308a1,
  0x18b58712960052977f843075da088b400729a0000088b303710c8b203610903510703400010e43075d15d24682715c24315b24115a54a2a280881f82f84e84f7fe44634330e03c75c005a0780e8088a184f88e8a2143556888886884883141538,
  0x117507b17307a17107916f07847a75b17976227b73e8bb17b8a52f48baa0a8b83763438b78a332c76342127200a27542227742327942427d4268337fa27a07017976275a44675ca098a18b58b37ff8b686e7fe36134330e76007614275782e144,
  0x176640624400924340524140481f7fe2468288c275b47b2f1a0617976227b3e51773e471e75132c7638c15b334130e76089c8ad8ac8ab8998aa8a98a8a0e342816a0d8a78159eda0ca0b3420cf0008b88b78be4af7643364990c48bd8bc06d2f1,
  0x185207b17307a17107916f078a0da807fd9ed81f9ec8caa7fa0b4af7640008b82b38808be47b7691fd8c937c2fb8c88c70003b0a0f87f34976821e3883168c65901c34c00fc0003bca0f87f3557672088c53803048c45881b10003b4a0f87f34d,
  0x100924116f2458d12c59ea2b900035434f24824682803a55676ba02a7e82383081234d76634976835576789b89a85c85ea0ea132f18c28ce5686c13601e659c33ba123364990c482b8058ba83d32d751a1127341c8cb27741e30e07c71f3e4176,
  0x182b7fb8057873e09e8a148828703bc38d35b8d534288127b2461ad9f387f009348770005a0780e8088d28d434f34814489003c03a13e76f0059e98238d434f8018d38d2005a0780e9ea2d49ec13f4025611857fe82934889003c24376c170242,
  0x124140181f7fe24624423e8027728e302b10702a42928a8e28e18e087e86d8648df27b9f38de10e8dd06d00938877100686d86aa16a158c68c54c00fc8c435476b34c2b25571718082440098db8da8d92434022414018d88d783813e76f8148c2,
  0x176b88988788538877110d01410b01341825c9f93151a64818ea8e98e88e78e677027d1e759d1e427a4528c28ce5686c18198b400729a82b80586b9e88bba148828baa0a47a3be3bc3b43b038d36135b8d58e52ae8e485187f32c773402242009,
  0x188b89d88a27741789787e83a9fe87aa1827b3e5a7f88271e75186b0008a432d8812742728808de89009f87d03930f77408c86287e8dc8f08c58ef8c48ee34c2b38ed5541694c21072420093562cd2413ff8eca1780c8088d213f772245171556,
  0x100031b3148f48f31c08f28072431695903172458d12c588981f8877fd5552b388288500048c3bc35934c8e527b2401ad87f03903638977641787e86517741e7fa1781748de0708f1758a0089f88789e88588d38a31f38831688c5921c85901bf,
  0x13203148f424777b00820d13220f13890020b14051d2595212628ff0008fe3142128fd0088fc8fb8fa20b13b8f98f88f700032732531b2128f62589fa28b42b03010881c01410b0138198b40003273141068f48f587126700525841f01b418011,
  0x121177c8fca088f987032590a3148dd00800377e3f020c00881a20b3ef87021020e00890d27b42602690c90b42527252a14852814300090a10e8dd00321177ca1c90886f8fba1b8f884a32618e906a1a8f9a1931916c213903902901563554325,
  0x18578ee8ed4c21073562cd45f06b45a90f90e0475552b380d88d88c88b82b8088197ff8e188a9f8a148b48828e048d09e8970005843be3bc3b438d8208e527e27c2761ad8d387f03c0360088af77f25741801151c13220c00820b3ee10600490d,
  0x19f84818ea8e98e88e78e676f8d289b89a8ac91385c85e8a985da0da81a0382ba1e9f7a14a1d8e58808d309f87d03c8f417478000484b90b9129119fa77e10d4b510b49f24777b9108633897763151a65622e12413ff3231ca8e227a00a2791c8,
  0x189e885919388315a221747808b600725230f7749f88088d29f927d1a84818ea8e98e88e78e676f82b8a189c89b91389985c85d816a21a208378b5814a1e23f916915a1f8a434232d2b388013e09f87d14078100aa111768af77f8f19f927d1a8,
  0x18de87d38878342027a00a8f11768af53991b85aa2427d1c386c2731bc8ef857864863a238ed8c64c21074c00fc3562cd3542c49ea2b891385d83aa2081482fa7f88245a05f4580584530517fa8b789587d03c14178200589480f9fca0089f887,
  0x11b758a30e9269258ab8a08a889f83a8a789e8148193191af9197fb9249239229184870967fa5883253202b392192087d03900817578600491f84b91e90b91d9129110003228fe10e005785a258cb8bc86d86c9f786486300091c276272178172,
  0x186a27d1b1862858a298c434c2b25602d8a288d88d713e7811417828a18b532c77389b89c8ac89a91389985c8a9a279f09ffa822af441814a1e9f723f916915a1f8a48e58e489587d78700490d92a10701b8faa269298f742892892781b78531a,
  0x1a02810a7e93345e9328502c593193082b9ec92f92e7fe38882027d24723e17706b03c3217891c25903138898878850003bca0f92d38978800aa118cb1768527868b692c92b8f29232467722458d12c58898878853887832771ac2731aa8da8d9,
  0x193b41893a8b29391403260bb8748ad8aa83b90091e90b814a2a7fb3217897873e09ec9e782b7539389013b038835b8d593793617792d03c93524778c1fd37c2f98c98c78c80004813b0a0f92d34978b3f220c00881a20f3f387021020a008934,
  0x10a193d48d3144853025901c38dc3542c58c555c1785881b18c481924477234c2b271f3e48828d70003be3b438834f93724693617792d03c03988f78ea02a7e8238d48d514489093ca02141051a7e4522b845e9328502aa34978b550165480086,
  0x1874943a2e875941a2d78789c8ad89a8ac8ab9138998aa85e8a9a2c9f09ffa82a189fda2b23f916915a1f8a43953428b793f07009f79078a84d90091e819a2a87020a10810693532078f77d90c90000927791e91f93e20f138a2a91d521262321,
  0x18b249fa1780c93193092e32078f20d13220b13151d25994b8f58f394a4812f9a2f8c74b48e676f13f78e80893c14194978c38978882b8a18b59488b300994707d8f631a097946a7a83d8cd71f3e43260bb2751d82731d73240b29452791b6944,
  0x13587960061770a186d86a9f9a168610009f632185106d7950701440059e90001428d394e23e38f32e94d5971dd0005b23c33aaa0f0a209e06b35a79345e94c00034224680603d7926cf80814580a2b582b7fe9e423e03603c791a1c20f3f610c,
  0x113e0a195535b7992c803c6f24590597fe35432023e14379875f8b34652ed0096c003c6e435a7933587963601e659c3377fd7ff8bd95488206d79585b3c13aa3959f69e48e58c38510a20a195306e32179723395295195094f0003c1a0f0a106b,
  0x186aa3130f746861a168efa1230a8ab5be35f9264bb0f058b1b992b55f2cc34f2b824676545a05f4530511407948239598a08ee889a1588d8448888c1843958842a308419f1954a81a1081a8148b47fba2b92482b88286e7fa56132093723e880,
  0x17fa32093723e88095d95535979d8d12c345805580089445b2cc55e17f00095c8018d303724579ca1c90886f8fc906a1b8fb8f990584a8f8a19a0892492b71f9015613278fe31400824779ba1c20d95b95a77e906a1a8f9a1994a93d8bc8b691a,
  0x196195327d79e96095f95e2a855016124082779c14194979b3260bb49233294a93d8bc8b691a86aa3130f746861a168efa1232e8ad94d5971dd35b7992431858248218229598ee8a0a928c19588439579f2a33a32a219fea8382b9e8a0ca0b86e,
  0x1178070963a1c20d95b95a77e906a1a8f9a190099477463240b23230aa93d94a8bc86a86d9f99628ef862864861a12325a3b95094f35979d03d6b214379881a8b49243217978eea928c1958a3aa39a38a37a7da83a1ea2b7fd753a1f8b83428b7,
  0x102884b21114881991191296787090a00896696095f95e2a855016124082779c24376c8249e88c282b8217fe95c34896581d96400a833a118cb27341c00091c2760701777a0a258cb8bc8f186c2731bc86a86d9f99f78638628648617fa9f627c,
  0x184a8f910b49f9048eb96613b04e3231ca9104522b8a3c913a2296b96a5bf2129fb3261db3837528749438ad94d8798e27ffa08969954a2e88296894e85b3b73aa38d38a3882b327b2461ad9f38900a295d06b0378f413e7a39393f184d90b10d,
  0x138330948709696a8d98da24477213e7a327a4522af4411777a0945879942876a3b94f8bd9649639598a08ee889a1588d844888843958842a308419f1a0da81a837fba2b82b8c28b4882a3d93693f95d9558f42467a4a1c90886f8fba1b8fc8f8,
  0x18f752c92781b96f1ca31a1725562b991396b9105bf2128e2a3c383309922a2248709696a1777a0879945a2ea418aca23a40951958a85898a81a0394f8d98da8197fba2b3592d38829238d87faa3e96196d8f413f7a51715562b991396b5bf212,
  0x18f920e77d90c8fa92a9068198f792990587032531b1060080037a81885612d58e292296a879a2ea418ac813a40951a85a059eea8694f7fa45da3e8548dea423587a706614096006413b06300080113e45c7a601b10600490d90692a8faa1a929,
  0x1a33a32a21a82a44a43a08a7fa0b9237faa3e85414295d96d8f41407aa9393f110a81c02884b2111489129679fa7a88f33151655512a892655f2cc8ec44c04113c90e04e4522b831a1725562b98199238923483252478018d30378f434f7a914c,
  0x104f4532ba55617320f13891f93e52126291da4531a1b73261db3191af27a00a8f12791b69714849708520969418758ab5be35f4bb0f034f7a992b8223587a79fb2751d82731d78749438ad94d96994e45c7a613f7a5a418a0a368dca34843a3a,
  0x19738b375393890197592123e88095d9740377ad41f27887c41e8cb27341c8338cd00091c07097354d9221748af53917153816f5371407aaa41813a40a858399eea86a1da3e97295d96d8f41767ab77d90c90091ea2a8f255d2c345805513a960,
  0x1a2b7fd973a1d8e597793f95d9747b01c889d27341385a96c8339767fa38a87b27607006b1717af03d4462a494c03c7910377ada468889f283f8399eea1892c7fb7fd8828b39237fa34288188095d9742477ae7ab82b8a13602e782d8b59e8818,
  0x197587b24788017010ea4200916e7b31e432d75196800059d30f27b7b26bb96983c94e83613f51a4930b716e9797af87a27b3e571e3ca0067a4879945a2ea3b94f9648c29591439787922477aea418ee8a0a92958843a3aa39a38a37a7da83a1e,
  0x10a209e06b03716f7b428042702792655f2cc8ec8eb9e593392f32027742502210a81c02d10902b10702a42928a92b82482282189a4c437a5c997c32482b8bd8059637fd8a0a48a408ca843a47a3f97b9ffa808e081487ea1ea2b87a97375397a,
  0x12b38e48be1787b67b38199232467a189a4c437a5c997c3248e087e87aa41959a00a1588d844888a49a308419f1898a7ba86973882a3d97d88016e0a19550091707b553714079413f51a82335a6bb83c8368824930b70005b23c33aa2b3977972,
  0x17fa3948318e4a4227c7b876227b4257fa07097e6bb96983c94e83614153813f51b4930b81707b527b7b259c33716f7b48bd82b9599638058bba920087b09579f2a33a3227d79e80483ba8009f7907fd814a438ca7fba0b4af76447b769a0a8b8,
  0x180603d7ba23395295195094f9648ce32d72d499338a2d33a03d9802e55682e659c1e727c7b87fd89ca008888ca4cc38ca4983f97b8168989efa10a865d124997ea1d3948318e4a427b91e327887c1e22751e12731e059d338a87833a2b97e973,
  0x127d1e7a4c1e559d338a8781917742096827a7b95686cc8308121439787ba8a0a4688889c4cc38c7fd8138ca843a4784183f95497b9f53885d12493957b6a4ba0da7ba449eca0ca0b97e0009758e48be7bb98175f00946f4652ed94c000361342,
  0x19750a40719834631748af46217146116f46027919b27719a27519927319857e19d1774708bba0a27b8510710097bc27791093091796a8da42502213e96049f13b49e10a81c02d10902b10702a42928a8e2879942876a3b94f16f7b49648c28ce,
  0x17bf46417672a49933e986a88a1371f0003c93aa83117a0a40a207198432248f0a516e8af09e17109d48c31917508d48430717707c47a2f58eea158c1958a309549f53885d124939533e49872d92c8b30097bc968179425a4b83a9fea44a0c000,
  0x171e3df03a3cd3762f47523e006e3d37867c062b3a76213a261f39c61d39661b3950001ae85f7c10c749933e89c986899a887bf9849830707bb1ac745a4ba0da82a44834987a0c0001ae85f7867c00d03427478c195497b8159eb7fa8b71790a1,
  0x19952e880884f88e8a21439949934739ec8823611283420cf1ac0071a91241a71231a51221a31217fc8170a47c18168148349929820009913aa7c27458347bb99098f98e98d98ca4fa4e39062339130e2526253920063c73422a36273931ad3ea,
  0x17c21ab3e81773e4865a51992a4b3bf99b99a999a509983ec1ae7c21ab3e871e3df7523e0a8999639062339162539262739330e2523422a33762f40063c703a3cd06e3d371e3df7523e07863e17ba3c662b3a76213a261f39c61d39661b395000,
  0x128931b0983270bc3250b3a4c0c548730c49333049132749933910f90299d39438e38c38217817706d7c799c0a517508d17309e17109d48e31b48430048c312a8797e38a1083880fd39512a3800e70714744c23734c036a8174b83580a474a1ae,
  0x1990a55a5499ba53a8a9a102310c8e39a025d42527891f93e41d266314085a4c75130e07c31808e3200a04802f747a2ee48430048c312a2d7c797e81999806f99f99e39438e38c38938238137d3770701777c826e41f01e86fa1b42a292906428,
  0x1a871777c83836fa38d11438f11f38a1083880fd3800e737c0dc3760d14bb36297e0714741a946a1a74691a54681a34674c537d4c73862b26a14c23734c036a4b83584b434f7fc39512a2a74432a94442ab4452ad4468170a474a865a518347bb,
  0x1a0914580a9aaa5782095c32403c13e7cd794823141949187a09822753a5782032413e81d7cc0591427a613f0574582c845d2db1459a9a5782932003d7cb472a4c126817a563c89a6a509a50a516e85208d17309e17109d48e31b48430048c312,
  0x117606c0085be7cf77224517f2471879255602d8a288d813e7cd23f9937cb9319469ae9ad83d86ca3ca2296a9fb2751d82731d797e07132c87487927b1d2945943a2e82fa5827f9ac9ab99e87338a38832432017606b7ce0058949e59fc9ea7cc,
  0x130e23e0717d075a44675ca0934274703d4719849830708557ce38e9bc3834c711a3277789bb90c92a10b93913ba3b9ba3257a89298fa8f38f79b996ba60846813a5f8ee8c1a47a5e9589549f535ba8d9b59b49b39b2a8ca55a54a599afa8b30e,
  0x171f99d0089c17f93f69c090890910c77e9069059bf4c437aa60846a5f842a5e9f53769a5a5681aa65a649ef3b1a8b4cd0089be8502e90372e73610c749933e986a88a1374734375c8b503d4718b39848b69839a5a63a8ea62a4ba6186e9bd446,
  0x1a6794648408f4800869c49c384e94394494194214580aa669b19ab99e87338a38385632331931597295506b7d52b28d7a288d882fa589c234c8027d402c10a77e905a60a5f9c1a5ea56a6583a3b1a8b3253200080a17d37f93f69c090890981a,
  0x193b20e77d9bb8ee90c8ed93490b9cb9009113227a28ffa458aba698ad8a89f48aa9ca9c10a17d3a8d9c99039b39b2a8c98f9c89c798ba8a95220a9720709c63207d605f45b2cca682ce55e18124676514076f13f7d49c58459ad9715852f996c,
  0x1321a6a8dd03c00506d7d92c555c9cf77213e0059ce82b89403d2c880f24517f9fc9257ffa5889281e24223e0397d8058933a682c555c9cf76503b9aaa5781e8289ce006868a3117708f86a8618ef862a127d5a298449cd8c93182629cc520138,
  0x124376c9ce9319ad8459ae83d85a86c2731bc859a2f9cc93b9bb90c93e91d3190e488c94588b8e188a8e089787e91b1770a1a248b68ef85786386492ca2384832c1258ed8c685c899a6e82b9cb9d1a6da8fa6ca659f7a6b9f0a7ba6186e8df323,
  0x117f92580893c9ce9ad931a3ca679469c492e9c39431769d99d89d79407d98eea708ad8eda6f5ca9d68c036f82b9d10717be9cba8d9d580aa66a8ca559c8a599d4a509d3a6a8dd03c0053237da2cc8eca1793355e18192f8242467a1821a687d8,
  0x16cf80893c9ce9c5931971930a6794648408f92e9c39431769d99d89d7940795a299cd31826141c016a2f9cc314777a709b98ad8c6a2c8aaa6e82b9d1a90a74a73818a72a51a713bda53a8a9d39d09559351077db05da179fc13f772247789245,
  0x148408f9ada6796c58a9d89d79403158ee8dca708ad8ed8c5a6f5ca9d68c035482b9cb9d19cd92e9c49c3a91a8ea51a71a81a618df32332131923e9551777dd27c4260263237da90c10f90299d9d3a6a10c10603c00510a7dc0864812f98c7348,
  0x1a061777dda299cd31826141c0188ee8ed9cb32227d52a14821078a10a7dc1077dba45a70a698ada6f9f48aaa6e9d13207d682b9c10717bea90a7681a0079b2a8ca559c899ba53999a50952a6a9c620a7de78da687589469ce9c5971943931930,
  0x116e13e13c13a06d03d1427e11c18638ae27a7de8728139bf8ab8ad97e8c685e8a88aa0717d09ca8a29d282b9d19da84ea91a58a2ba6ba0da20a619bd9d330e9db03c7e03f110a8e33ef1073ee9c110f90299d0089da00686a91ba248628ef864,
  0x100493494b2111488f59678f3a5f89f88689e8849198839768329de8799629503592db45c7a6a789488b68f692c9bfa6932c125a7c899a0ea132f257e19f3422a48a2a8d9d59a99dd9039b3a779ab9b0a55a549c79afa4e9dc8b987327d854174,
  0x18329de8799629503592db45c068a459b985da0ea132f257e19f3422a444703d92c8b3a7800946f1427e113f05713d0564582c8a2493186386427c45397e8aea90a76a08a65a2ba6b3bf9c79afa8b8733883273252b01ac17613a06a03d0707e2,
  0x12ed03c7e08139bfa698ad8c6a7c8aa9df9ca8ac9d29c19be9d1a90a769e7a72a51a4ba0da20837a619bd4cd46530e9db3217e47be1794719839a5a6317b9aba799a6a5003d0717e314896721078a84d94b8f58f3a5f89f88689e884919883976,
  0x1a69a78a7c9a7a63a08a65a623c2a549c798ba8a32085406d00809f7e516424649e84d94b8f58f35501608478868848838329de8799629503592db14305323e45a45c06345304e27c45313a7e286d2b196e12791a864a068ab8a897e0717e3361,
  0x110b03c2467e708c87e91a8f086291b8648efa158eea309589f57e59a5a63865a6b3bf99b99a999a503201789db06d7e60819e086a862a298619cd318262a2f5201389cc93b20e77d9bb90c90b9349009118ffa318ef8ee8ed9cb3227a2a459bf,
  0x180e84da1b84aa608498439f53759ba3257d69ea2d456179b8ac97e9be0717d082d4cc12692c8a28b3a7884ea9181f9eca6ca65a6b9ffa898d53483278fe3141429c62477e82ce55e17fa282447728d813e0058c213d49f82ba8e9c235623e13a,
  0x13257d38409589f537f9de83c17509616f09338f7529418759458ab8799425be7cf9c1876a2d7e682d8b39daa9181f82c9e7a72a51992982a213b5a8a9e132030e1789db0707e92bd55717245305131b26814000552313e824a0721078a45c2d8,
  0x10709c63207ec75a4467d01439949937e3a589bd30e9e27e713b49e2477e882b7fd8a13437603601e659c3379865d071320f3f384d83e8458fba1b9ad9ae27c7af3190e484796c5852f98f884a27b1d2841a60849a5e9768328484c63838448ee,
  0x1a56a6ba05a619bd9e130e23e14200803c7ed1872467a18228308129c593185834973f9ad863a408579ae813a858ee9588e18048ae09f37506b3249ba4910b23257de8cd9c31767e997e9daa91a8e83306fa5a9e39a299b99aa8a9e130e23e142,
  0x17f121e8c63883159d192e9a7a63996839a8917787f3217f07d3846842a56839a893250080a17ef1f29543762f29f5375a123249ba4910b2a91a51a64a8957f38d1770703247ee7de8cd9da9bf85ea6e9d11767e43207ec97e4cc1269e28b39a5,
  0x12e9a8e9bd9e130e1770083607f47e997e3217e48ac9be9e2a639969bd4cd46530e0081767f22298ed9199cb9c43227a23217f09488ae8f606b337a699869f4a887ef3247ee57e19f59d1e69c3a9181aa65a51a4ba218a7a618df360343974177,
  0x13424ae0ce8048bb09f3878ba4cd12532d7f59a5a560a39a49a69889dc8b97f76f21427ed7fd8a13437603607f48ac1767f29be82d4cc1268b692c8b59a7a639e8a58996a6186e82e7f503d4462a494c7fd3437f103c0019e20372e7039
]

def certLeftp5 : ℕ := 0xa84a63a759eca58a5ca5aa50a50a50a4da4aa2ba3fa349ed9eea04a109f7a019fe9f49ee9e79a49da9b182c9877ff82c86583b8ab8a89d29a78199829d08488509ae9a89988989a199699596684783f9b89b68a59b098c99899d9a19a39a298b98999699798a9888c098181685384281395788d8f68147ff96d96384484096e88193095184295684083b8898dc84483f95491b9568c994294085d8bf9118c58db85d8fc8cd91a81391783a8a78b97fb7fa90984c9058fd7ff80f8628dc8d68cf8558cc8158c38c08988658828b984e8198b187283983881482482188983a83883380c87787186886686585686085c85484183f83b83983783582f7fb82a8257ff81881180f8093c07eb38d0063880062134130087df58a59406a09e1453ab3213660fa1782467d70e40d91050032133bf3b60081b10aa7ac3597d23f510f7d15695ca01210f0ee1aa2b21af75310f00771f17b0a33b11d41cc17b78775375371f7c23ab7ca3c83c23bf7c941978700000016f3bd3b53ab7c50007c47c323f03d3d91aa0a33c23c03bd3b63b53b13ab62845424909e7be7bd34532d4643397b723e38d34200017103d1ad0a62b30087ac1423021723231ad03731d35f0062dc3e527d7a223e7a179f3290a113d13b44d09e35420b10c79137036735503c34307032537a1d41117946bb6b201208624700030f1dd1d075232e32530a06d17801608f78d77810820b71f27d1ad00578a2c30361c331417a0a106b75118701e26752c0021812ce2763e375324709f01802326127c0a609c31e0a809f03b7534130f027c2731c113c13b77d0040203203f73f403002c28200010f71f00014327431877a14c15013e28328c26877977800677717a7750a831e22936e05d00558537d5b94b43482b31aa1091d23290b038d16e10a2082d351b51a0650492a334f35b13e76e55d5b237619542041f41d0d034a0db1a83653530e61ad7651f20a13d607000200625375e0003951ad25375f3c775e10b04017017300223e23321237f37635b3a617b06f47a07075a2ed10736e22900a12711c1113873b808c2b309f05d2cd35634c14013f7570e63532083030fc0db36534a21e1fd2fa3ea27c17806d00606d27727a7530b00b80b732430932d38d75200371e00474d09f1bf07d08c0820811a21a13d73153163032fa09f0a437535a37e3c31c62fb30431f37c06b17672a17517803929d71a00402f02628b10511a0d90fa1a81fd36f36635434c34b1b900a23e3bf3b33ad3a039a32d3dc3dd3d808227a0013d032d7103df6f203735403c24506b06a0652dc2d42d33593d232103710d0053cc3cb3ca38f3c43943c621e6cf0410580552a92b22c414503b3480010091446c000314113f1420053d17526b13463e178620f69e
def certRightp5 : ℕ := 0xa36a6d9a5a639eca5da5b989a523ab5d08bd9eb957a35a10a209ef9fe7fb8269ff85e9ef81a9b09c19b29a19a79a182f9989828138c69ca9a582c99627a9b903683e9aa8189829878658159048498430a59b79b199f99b82c9a89a79a498e98c98a8bf98898b98998500898297f8438898428899488158350a18bd8dc9568817fa96c8ac95784183f95481388d8889568408f095784487606a8a88658ff8dc80885e90600a86d8ee91883b8399147ff8820089078fc9048148eb8648137fd8d006c8cd8372b309e83b7fb8bf41382b81a8118ae8988a78370058258a08988397fb8938780048698678333880a085d17a84284081683a8388147ff81403882681f81900581035434507146516e5d01703df7c317620b75230a32537f7c93a638d0a14c023e17a1414b84b44c209e7c93bf3b303c34d48e27c00010d20d3245c800023e4184c531a7ca7c24547c93df3cb3ca7c57c43a63583573d83d73d03d13df1aa3c40a53453c43b81af0123d67c47c50063b33ad3a071f7c37876286f271a7bb1ae3d93453bf3b83ad3a63a039a3942b239438817827b0a375e2ed06d17927a2334af3ea0066f227c48e78607017717858908c7a22470705934ba17435b71f52b00524635906d4901780050410400a13563f53f40365c75c55bd0705b309e38d5c85954c545f5ca14210931576500425335a27717659659458a0021aa10731903731401278a3ea2b323e00810b4592dc35559155c48c09f30f32410d41e28228332355f00771f27a27c1ad10b10d41d78617116f38a48e48c6b12a33ea34e42742532105d00510910810732221120b10910b4280023cc3cb3e321152932000520f20d21152c52e52200341900810732127717548f38b5c745a13c2fa2fb1fd34a0db3421ad00432459449100017010c38103717116f45d45003b3590001400371783431f224727b2792753435b94b45845c55bd4b827d14137700306f0a406a17630e00874d7862b300946471f32c00413b08200606c38e38c3825ca5c85be3b63e13d778609f44703d3574c35c627836035a3584cc3c048434317813d45b00035414200546434d4b95bc3803553494c14b55c45b837c7532b31ad09f17207000a27c17517317116f49048649238f06b00000010c41317527917717317116f27527317b48d5914854810031aa4c44ba4c600027558558959338000217849800617a00103723f10a10710942a32332631532134937d4c34c14b95b94b534e27c5cb3c23bf3bd3b53b138f0a31b127f4802b303603b00056875314300135923e00913d13b13f45e56045c35b24935403c00400021310f0074cd3c83ab62838903913d14113b44d4514593d23d134c03824623e03d0a000503c14413a14500023f4ae7bb000008534

def expandp5 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 2040 then sym :: acc else
      let shift := 12 * (sym - 2040)
      let a := (certLeftp5 >>> shift) &&& 4095
      let b := (certRightp5 >>> shift) &&& 4095
      expandp5 steps a (expandp5 steps b acc)

def unpackp5 : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | steps + 1, w, acc =>
    if w = 1 then acc
    else expandp5 4 (w &&& 4095) (unpackp5 steps (w >>> 12) acc)

def certTokensp5 : List ℕ :=
  List.foldr (unpackp5 64) [] packedp5

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsatp5 : ¬ FormulaSat formulap5 :=
  check_sound formulap5 ((List.range formulap5.length).map Nat.succ) certTokensp5 (by decide +kernel)

theorem lowerp5 : ∀ s, HasCircuitSize 4 fp5 s → 5 ≤ s :=
  size_of_unsat2 4 4 fp5 rowsp5 rowBoundp5 unsatp5

def fp3 (x : Fin 5 → Bool) : Bool := (4290830336 : ℕ).testBit (tableIndex x)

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

theorem lowerp3 (s : ℕ) (h : HasCircuitSize 5 fp3 s) : 7 ≤ s := by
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

def fp2 (x : Fin 6 → Bool) : Bool := (18446736003398893568 : ℕ).testBit (tableIndex x)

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

theorem lowerp2 (s : ℕ) (h : HasCircuitSize 6 fp2 s) : 8 ≤ s := by
  by_contra hsmall
  have enlarged : HasCircuitSize 6 fp2 7 :=
    widen h (by omega)
  have rotated : HasCircuitSize 6 permutedp2 7 :=
    Rename.relabel_size permp2 fp2 7 enlarged
  have nonconstant : ∃ y y' : Fin 5 → Bool,
      permutedp2 (Fin.snoc y false) ≠ permutedp2 (Fin.snoc y' false) :=
    ⟨wordInput 13, wordInput 0, by decide +kernel⟩
  have reduced := gate_elim 5 permutedp2 false 6
    depp2 nonconstant rotated
  rw [eqp2_false] at reduced
  have := lowerp3 6 reduced
  omega

def fp8 (x : Fin 4 → Bool) : Bool := (64736 : ℕ).testBit (tableIndex x)

def rowsp8 : List ℕ := [0, 3, 4, 5, 6, 9, 10, 12, 15]

theorem rowBoundp8 : ∀ r ∈ rowsp8, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp8] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap8 : List (List ℕ) := enc2 4 4 (rowFun 4 fp8) rowsp8

def packedp8 : List ℕ := [
  0x114140413f40180255717555016080134f80023f6ad7ff049141051a7444f2b24502bd7fc00055434d7fb7fa0396a400b2b53df2af4482b14492ad4472ab4462a94452a74447f91ae4557f80a52b26a21572107f715620d15520b1540002127f6,
  0x180a03c80d6a42431700372b900055480c80023e14403a1426af7ff03b80b4462a480a03c8092d40392b314340a14140655f185552169242009249a762a3a7580135734a34224623e5556ae80503980413a0050372c20392aa1458032a3143408,
  0x135434814481c81b00181a81981881700035734a03c03a8160764652ed03c40c80136132d2471436b881503710b03610903510703443129c00881426881381200527d8110005295204cd4c04b920e81010e0061ab6b580f03c13d03a4462a480e,
  0x12b14498232ac2aa2a82a60a41af6c22253201042ae46c1aa8226c01a90cc1a70cb1a50ca1a30c98218201af10881f81e7f94c03732b26a27f85c43bc2ac2aa2a82a61b00a56c11063552272b046d0005c44c10a51ad6c080f05fa7481d7fc000,
  0x1834833832b4682f81281182e71f82d4cd4c74c34c020e8101ab6c582c82b02582a82982810d3f80096c300527da7782582432d32332021120e20a1086c481503710b03610703443129c00032d20e20a10e1080096c300b2b53df2af4482b344a,
  0x140823e84240a24540b24140983e80124684103f14480f03c13f03b13d03a13b0390001428406b883f83e23f40824340a24540b24140980136132d83d00083c83b42b03041300d1086c483aa7b83835a4b96b50a5373837a7aa7900527d7f9825,
  0x10a56db85607c855b47851a7f30da7e5881ba84d7f838037734d30e07027d6da03710c82c03610903510703400010e84c00984b84aa7d06b84813b0638478465622dd45a2d3845a7c13f8432a4840249a762a384180135b35735434a8002466d0,
  0x12a94452a74448230a485e42427600a2798294262754232734228587f827c85d00a27742427982942627542327342217845427d6da2b14493810f385c85b1ae0071ab0cd1a90cc1a70cb1a50ca1a30c9a82a7a85981f8581ad474a8134d30e03d,
  0x11a710d4af34187287187086f86a86e86d3aa34331886c0a40a25b36df00386b86a86986886786607042186586486386286186047b07c17685f55917155716f556a8317355885d0008573c93aa32d30e2b31430a40a227c6de6c22ad4472ab446,
  0x187400058758538187931827aa8417a06e06c1786e246116e87846317746517546417146200027aa848758748221271ab0ee1a90ed1a50eb1a30f51a710d8738728718700003c93bf86d36031886c09f6e08220d01ab0ee1a90ed1a50eb1a30f5,
  0x106d2f23778916df89088fb4a88b57e19f88a88927c6de88885e0a56db34c2bf34a2b644f04b31725f45105234280503d30f24d51f139a89b74319268b48a7e88251712f834a8134932d14303d0032116e3006881880177097a8587d87c87b87a,
  0x18a555316b55d18089c8747873d48a48a381183a89b0004c04b64b44ae3b537e8a23188a127aa842478751440a106e03d1ab6e5472a8e7f803d89e4270714721786e289d89c89b1aa0071a910389a1a70e1a8d8971ad0d0a8ca8b892a7b8386e0,
  0x18b32978b20005354310088b138c86939533788a4cd1270003c92b38b08af3606e6a9116f0a5177097a8587c8aea908502f288b8ac57e19f34a2b63542d18ab81e44f04b45906044703d8aa8a9837a8f80e14145e81f8a88a78a624517f89d7f9,
  0x13ef10b3f282410c10800820b6ea00482710d0288c2a9671f3ca42527c41b2618bf0003208be2128bd0068bc880a9517707d8bab4ba936e68828b130e03d0094701426cb4462a43430d08015354ae4313c9a928a18750a18b403d1ad6e8296002,
  0x18c98b182844d0440094708a980e8a655316b14145e24517f55d180a8f8a88a78bd8a58a48a38111aa8226e881e1a91031a70e1a9da8da9ca9b895a9a8c78c6887a99a87b4e85981f888a7e8c5b4d89eb4c27d2471ae07003d0a16eb004827107,
  0x11a60071a30f51a90ed870a9f86e86da9e1a409f6f023338b3248d148f0b28d03232838cf8ce20b6ea10d01e20d13c8cd8bc8ae8ac3542d18cc8cb5202683186e52116e388087c88b34a2b644f04b459060a9587d87a89088fb4a8ca88a889882,
  0x13198be8ce0056f88dc2fa8db8da8d90003b02b31ab1778d53156f78d83038d748208f8d60003b22b31ab1778d53176f52830028b32628cf51e1380003233168d48d30cc1a80071a70cb1a30c98210a48386f086e86d3aaa9e0a20a01a46f110d,
  0x14500538e98e888a8828a980a23f17514145e80e84755e18855617a80ba755541738e7aa982e8e582f8e4aa8aa7aa6aa5aa4887aa3b4f84c81fa7e8c5a7784db4c8a12478de03d1ab6f90082113f820d3f620b3f58dd8c2a96aa041b2618bf824,
  0x13f21093f08278240088f26e732d6c90094701427ff07313b07114107413d0724652ed8c580153543103d8f18f00308ef10d0238ee42a28b82a41e2700028b36f83156f78d33176f51768788ed0ae48e3298ec3572db45a068a858eb5898ea2c0,
  0x1b4a88a8f585e2b11fb0a53468928c78f1b4e81f89e84faa0b4c34932d2471ac03d0a170183835a0a53464b90eb4af0ca1a46f10a16feb508f386c1aa1a61a20a21ac6ff0071a91038998938960003bc3b0a9e1a61a20a16fe3ef1068153f510b,
  0x1b508f331486c0a203d0a57058560851758fd8fc8fb08a4802f7851482300a7f33939512a37e0e737c0dc85c8fa4b63588f9821887884a8685b81f0a46dd82349931487506e1af7048560c58f81730c28f716f0c000032d8758f66eb87489088f,
  0x18940a06f1b503b23b09008ff1a41a20a21aa70804614400514304414104313f04200031413c13a44d7070d81aa6f11ad1271a50eb87387286f8598fe7bb3da0003c93bf86d8f33603141ae0a40a24b57066f11ab0d81a50ca8fe1ad4748f9821,
  0x1a8f8a7a8d4b57068f1a89b51b4e8a8888aaeaadaa08a589e85ea8190124703d0a470a906016109026aac41a26542428090390232d701aab1aa7088c9a8d44d707896a8ba8f886b51b4e8a88a7b48aa08a5a819012478ff03d0a17090e11a66ff,
  0x1315a932f74810851768780c216f0c0aac90390232d7038f88f749970485b37c0dc3830fe3810f31ae7054bb36b85a8f90a470ab52b4eb48a7eaa089eb4c24703d31470b6f99088f58f68e62b1247812aaf09e9077091aa7081ad0db8c944d707,
  0x13572db81f8f290e45a06600090d90c8af03d0081417130eb872ab04b40d50a53464af0ca0003b58f30a290b0d41a27088930a06f1b503b28f3a9e0a21a47110458a9a7400031514414013e44c70d0048cc8ee41c26e90a90931b0a148530c487,
  0x19171408af03d00320e71525751c1324180119168271093f110b3f310d3f60009010080039158f03f110d3f620c6c54c638391491391235b2e44cc12645e06d8ef9118d382a82f8289108bd90faab8a48b138b325896a8ba988ec8dfa99aa1b4d,
  0x13f782424620f10a03d13b71604844e2b692592413f0509239224512c092192091f8f591e177097a852b11f091d91c87b8abab484091a89c8414bb0f989b24770b31b27131926889a8a489e84fab3895ab2ab1832885b49a7862891882d90d810,
  0x18d013b716323aba10d3f720e71514171387a874890b4a06d2f288f57e19f88a8f52b11f08ab9158408288418bd24770b8f2aab8978a48c889ea7e8e78f1896ab9ab2ab1a98b52b54aa0b5332d92792603d71747b23e45b1068f048a841ab510d,
  0x138393191492f8df83682738f32d938abc4930b893700090d91710c93609e06b00317171827041f0208e49169358cc9348cb93381393293193092f8bb38130a87d92e88934d2c08c945092d92c84906445b2db92b1770b21738ed0ae92a929abb,
  0x171e85031e93d93c47b07b00038837606e06a93b0048ee8cc41e2708cbabf935931abe933938abd9301717181770b21738ed0ae9298e584f8d109f375833886aa2ab5abc8d082332292793910c93600306b71990602f8cc42a28b8cb82e8134c6,
  0x14930bb4c711a32728b91294b35b6d091692b8cc92494a34319f9499488cb94748f0b29469458cda8394493b7873d4ac08809410712fea95ab58eb94006f2f457f2f293f8b993e8b871f82d5883c338ba923222b324693910c93606d06a003381,
  0x171185990b7bb3da0a33453beac3ac2ac195039062339c3162646253921ab3e994f3422a36273931ad3eb71e3e003a3ce3762f41af3ed7523e106e3d47863d817a85607c855b4762b3a66213a161f39b61d39661b39500030e17894e94d33294c,
  0x195fa91881ac500087917aac406d72b3f82107f73f78308f282420c00810d72a40c2466cf80103c95c80d2a203729e34207e95ba8e03d6e47f854a44637603a95a03d1426cb00030e95995815d24915f24515c24315b24115a23f15900030e957,
  0x193d95a963acbaab8978a4aca84ea9ba9aac9ac8ac7b54ac6abc93748008247b07900090d91793686f1717333f620c72a83b41300f82430e963268834832915828ac68f282431931420e00400872f0ae16e87896296185072b96087987595d8b4,
  0x148a45305513a73683182434f80c96931414210903973780f40480223e958172a7596896513f0498a6acc44f2b296780180c31831414203913a73605414480f05113d04f00014296696572f8d381300928a93182a92f32271993887a8bd06d2fa,
  0x124718e8489739728465622ddad273797192492035a1dd94792227741892191f32728ba8382895c833ad100926e00525827b1b7ad0acf96e83182642b03096d96c58a31391cace59632e82438facd96931495e17010996a06b7381795562c6246,
  0x10a58b98ba93ba9373838e97997811a32728b93d42b03094e97795a96395781eab417173389a8a4aca840a7e8aa91a89c09f35aad3ac995cac88dfb74ab581f4bb0f989bab69692b39171761060a103c00310a73900997697513e73597413b06a,
  0x1b7592792600820e73c72ca85a9073aabb8d032328242702c10a73993d94e95a95781e89da9daca840a7e8aa89cad4ac995cac8886ac7b5481f89bab69692b39171060a103c00317673b08217072c8b893b8e9960a9217a95e8b406a73aa9116f,
  0x194992497197b93f93e97aa933129474850974870a0945ad786386017673b10702582991b91a4bb0f931b27189d82591989c83289b91531972f8288bd81193d94e95c95aacb03d7178a389a8a4897aca85884e8b1a9bad3892ac9ad6b56b748f2,
  0x195a14397e717abb09f3758288d0005262323aba51e13820e73c963acb81e8a3a9daca858a7e8b18aa894ad4ac9833b56aa3ac7b54aa0b5392792600873d97d05597397cad22b313f403552169242958172a755546af23f6ad34319f57f2f2920,
  0x141225300873d96383a888833ab590e9808c790b886b74b488231ae0a11ac73e0ee90993148530c92f38171e92e97f45197d06324718745a2d3845a7c81692492b94a94994894748f0b2945ac094194495f93f93e94093ba9371917173393d94e,
  0x141b2618bf00472f9838d3830ad88f29818243233198be00874e01741a26500881426700525896d96c0003198be00698300f10c98201010b00e10900d10700c00098141c27800a27541a8587f827c27a27627207017574582c00e10900d10700c,
  0x100032731b31621220a8d410775127082800926500525841f02041b01641801191698398400031b98610e98a314750004989aac98841898774e98382731516598432218771f3e400055f55098698500820d12d21112f51625130e7328dd8c28c0,
  0x191d0003832b31adac413a06b27c75300821113e8d352026c32228500481426720d3f142602b96d108906751830ad810b4a010d4b620b98d98c31b98624624514213d03700875213851f2628ce20d15021114352e29052227598b83c94b41f020,
  0x192581b96513f843805994558922993992ad99903430d0910a8ca8ba7b8383760a56c190f5c522827741838b32438931b07198f2ee8dfa99b4914153a98e48d0a792147b07a2a743e2a943f2ab4402ad441b4891f7f9a83b5791e7533eb58a313,
  0x113a06b1ad75623e91394c9129970003c32b38b08af99c8f002198941f27898800875210b4a010d4b699b98582731a1c03171af3261db99a99986596ead059632e91c99889d94c89c9978a89968479955512a897f84523f3ff45f06b44c041844,
  0x1a9821399f99e3e42466d09939929919903430d03606e691099c896a8ba7b99d6c197127c75358a3132a743e2a943f2ab4402ad44109f37690f5c522838b32438931b887aa3adaa8698e48d0a7b4891f7f984f91eb5891d7533eb0003832b3ac4,
  0x13ca8cc8cb8ef91182a30f24c4139a432331921220a9a525100481424c51775c4139a48d49a312d20c7f712e21112f21313020b12c00051775c45585e0a56a27f97f89a273e9a183585e8231ac09e0a475980f05813d06b97c846a7c81695c9a0,
  0x19ac81d3432a29689679ab9a083d9aa92b3601e694a92492059131d92294748c0aa32c0c448208f9458608cda839a9ad0b599a8b5813f05092959c33749833691cace92a80154a5354504464313959a7acd32131717813a9a675f00496310f99e,
  0x1ad6b56addadca8700925c831b5a840adb90e96582338832131493981c10b09f13a76100580295c1459ad3ce03b2d023e95818114105f8a6a7503d2b613f05092355d2ce81d96796844f2b200045035480c3212480397603ff92523e6ae14105f,
  0x117807003776280f04a13d04844e2b603c80d7609aa94a92492094796e96f59633297b4930b893717000694188027b1ca9441770aa8bc16f0a593e8b99408baa9375fb5b00472f9089988e6adfaa88f69579a2858a7e8e39b2adeaa49b08b19a3,
  0x141c26c98b9b6825ab351d1349639a54c06c58329a38f29088e78f6aa982f91b8e4aa8b5daa78e29b2ae4871aa4ac8ae3aa3b51b759b59171429b41787638b632e06d31f9128ac8f52b12275c5228998b5c9953542cc8015cb55d45e4593881ac,
  0x1adca87b759b59179b4142765074a7d0724652e89234512bb00036034c14481c039764b5e9b8880ace87ca7f30488b8f52b120634a2b3ae576255c18103d70b55216c24649f45f06a45805c13a761b5b31525aadb9b78ee8cc41e27532027d81e,
  0x12466cf03c72983383171f3e382331414376604aa7d04813b04744e2afad276434a0903610c734d09a4823079ba9b9a8e03d6e4178763b5b9af9b78ee8cc41e27541c26c98bab39639a58329a38f28e78e681282f8e4aa89a2aafaa5aa4b58ae3,
  0x146517146227b1d348c3224823071754640700029bc2751cf06d3049448ec88b5911cb9608b535635434b32317a06e27d7694ad99bae783e83182424221114213f10b0052467684ac24245d24770b83314376683182390121113f10b03d76770b,
  0x120c76c8560aab598808aeace87c87aae806d31fa7e88b8ac8338f58013959a7acd35534b34832d3212b01ac17876b45485d27d7693552ca8e5b5d2b12318333572d334a2b18015c755345a45844f8b53231ac03776a0ab1788780a716f08a177,
  0x18a524676897603d76745905e8189c081744d92c76514376631525ab5badb9b78ee41e27551d1348e43899bf9be6c58cc32027d41c26c98b825ab39639a58329a38f28e7aa98e582f91baa89a2aa7aa6ae4871aa4ac8ae3aa3b51b7520e1ac9bd,
  0x100039538187927d17976f04713a84904844e2af14104313f04244c2a600034b3497fa03776e29094b10682c3f31093f152f1509639a3a7700098c0080059c33118a048409a27c9c276b2b12063492ab34a2b234c2bb9c1ae576a55c18155216c,
  0x184e88988a8338c98f180153544c43139537c27d07003d771b5e9b8880ace87c84f87a7873d406d304000acd3172b317813a8b49c60504512bb13e764ae576e3480873610c74802fe14397e6e434d09a34a0909b99ba4823078a07879c5ae93e7,
  0x100034f34d81c9ca30e93a92e93034d2b9177086a959a95551718b848e32999b8e99ac9bc5532b18ec8449c997603d7718199248979c684db5dae7833ad1a988dbb557fd8d990e8179c80003b03959c796b31731590c1428de13f7720028ca8e8,
  0x13b03959c796b34d7fb31731590c1758de1427760029cb06d2fa93748008200038137c8b49ce00984a84b9cd9ac8a68a8a749679cc7fc9ab9ca92092497197b93e97a8e984e9cbb57abd80154a446acd34831727d81c96a17577497d05597397c,
  0x13166f3aeb8e789d91b8e5aa982f813b5d8f1aa78e1b5f833a98a89b4fb46abc8cf82327d20f9bd03d7786cf2476f99a203c72983383171f3e382390c8de14377704813c80f04344e2b692344c2ad4512c003c7748c583190e13f77284000054a,
  0x19495852f98da95f92087f92b9ce91c87b92a00044d38b9d28799d187581c8b403c03a06b77b77614377792097b4859d072c9499b893f8b98e98e888a9249c613b7162476f99ceae817976faed8d9b6091189a4262878d798b8d69a5963957928,
  0x1a89b4fb46abc8cf82320f9bd27d77d00984a84b8a69d58a89d49679cc7fc9ab9ca97192097a97babd94917472c93f9ce897b5db578db8319b89248d990e8b993e00054a4463b09c796b31731590c9d39b496a06d77c97d06397345a2d3ad22a9,
  0x19ab9aa84b9659d47fd44d77b9249499225852f948208f8da95f92b92087f92a91ca9085077c9ce13f77214397e778ae817976faed8d9b6091189a4262878d798b8d69a5963acb316abaaeb8e789dadf8e681282f813b5d8e3aefadeaeaab1aee,
  0x134e21b34b2063491fb3562318db8d92b04541436deb60911426287af085d27d77d8cf316aba20e76c9c382e98b9a582f813963aeb9a28e7ad6b56b4690e812980aafaa6b5f90b887b61b4909e759b480008ff0a47ba77e6ae9d59689cc3432a2,
  0x1af6af5b769d73906253926273933422a33762f462339c03a3ce06e3d46293943aa34531626494f71e3e07523e17863e20a23da62b3a66213a161f39b61d39661b3950009d600984a84b8a69d58a89d49679cc7fc9ab9ca34c2108169a0360247,
  0x14049cd80213b3fe1459ad9e41429e89e7a91a95ac5b648791789e39e274527741b273419af89e127a0709e0006855b47851a7f3398f617baf73ed39512a85c85b8fa8210a46dd1ae7111ab3e91ad3eb1793e732c29a1773e594f71e3e090b3c8,
  0x19f39f24ff8458a85512a859632e99894c99799591c45f06b44c04189d92589c97414105899697297c97f8449f181b935993afd9909349109659e7896ad33837562b29f09ef9e6afcae99ed9ec956b659ebaf15c627c9eaafb9669a603c0a1788,
  0x18d410778b02610881503242428010b03142b29398998800032732031910e00978a0504512bb13e7649ab9f984095c3611289f89f703d4748faa82145803afe9f59f4950af15b81ad0a57893025861af31674f99a86527741883f84796ead0482,
  0x196a09f78e25582831472f005261adb9b010a8f003042a78c96310778b30f9fb78aad800098c9869fa13e52026c8328d33222859c398b83c42602b96d10882c0319639a3830ad820b98d98c98610600842a78c27c98b83c94b424025000327320,
  0x17609fa32618e5622e145f06b9a892594814153a98e91f881ac08b893fa93756318172a0171f3e483f8a6967991a75a009689ff9ab37e72c9aa35a11cadf9fe9e79658e2ade4b89fd9f09efaf7afcae99ed9ecac3ac29fcaf137c27c9eaafb966,
  0x1863860a06858787af937627ca057643611289ab9f99f89f78408faa82145803afe9f59f4950af1a049e8a0378890f87a38b72c9e289a8950a099d7895b91fc09f78eb5daf8884835b00affafb96696a37c78f00a27b1ca9449403899bf9bea02,
  0x1b64ac44847971119103572d390f45b06338b72c13a78f93da07a0589ab0bad4b0aa0309f795b09ae2b083b3952b66b05a09b04037796773b03a9f885b02b0181c03709f79507b930b47b6495ea0775d30e72300947195b07042186582685dad7,
  0x18309848f282432331b8be00400879b0a58ba3899bf9bea026bb990a0e5b88dc2fa480081a9331291b9b148709cb10ab19d7a8888381fb0fb0e8de03916f79a83835b86a92f868381311866b0d9e5a0c9f4b6748547a0a40717980951729f2093,
  0x196793f9409489918e9a0006b3249ff98e37e72c81e91f8e5b139b616f79a8e1aa509e90736f4c0a022cdae579645f06a45805c45305513a78f071798484797a07a039e79a2858a7eb68b61884a79b0fb11b0437c79c1435222718328d3915828,
  0x190734c5b88dc79c071798a03484797a07b09ab1b123b1a11b06b05a09b0417679d906016aac10902b41a26590342728a00879b8bd31a179322187a0183f8485622e18a6aa03151a63211ca99986594435a11c8e2245a102c6a0f45b063ac09a8,
  0x18f88f79ba9b98e689d8408e38e0b69836b16b0fb0e07109f7a033e8e68f68e38b186f00947186a070421a98868865aa0376792ad7863860a0617679da039a2858b15b14820a79b0fa09b041ad79e53a1729f279a9cda747fc9909aba0ea1209e,
  0x19e80a17a4773b03935931abe383a168ad71d81ea9c8c6abdb5cb18aa2b16b0181c0a10371757a3794a0595b8c8b0aa03a1409f7a0840b6a820a79b0fb0ea15342a138ab0a099d4743abb674461ad09ea14341a138688ab37679203c79e176797,
  0x15397fd7fc990a0e5b88dc2fa4800828e99cb89d8e0a159372b2b1c9c59ada0ca19b1bb059d39b40391717a50b8a1899894c99799545f06a13a7359739fe93192f93887a9379e217079e1757a3a7cafdb1aa15a8ca9ab5cad5b19b6bb00affa17,
  0x1ae9a1c955b1da11b06b059d39e81767a86ae9ac9673432a2991a005ba8d83045861af9933167a6870999acbb17b083b39fcaf1555a1b31427b23e1ad8d503930e7a772f0052619b09af10a75083b963827981824a1b31430e3167a604113c80f,
  0x197798941f278988aac41898775d30e7a79683151a693f8979658db13b05ca2381d3486bb9924c136e31a1c099a5c422997a97b38831ea778e99999cba2248ca21a209d079e1717a59ab91bb1ea125bea1fa1ea1d9077a4a15a039e72b2b1c9c5,
  0x1b25b24956af5b23b1f95e81c8de13a7ad0069a9b59929ace87a8ca897b6d8db8e1b22889a23b21af79e5b20b1db6c95e13a8de3497ac066a7d06492345b2db4512c01459ad9e435734f34d81ca2400aad7945860863858af89e10701777a9021,
  0x18caaed584a32a312a944c04013a7ad9aba24b6e9f1b1ea125c6a2ca2ba2aa29a1e9fda27af7a309c4b20b1db6c95e81c8de7ae0069a9b5948ea2fa2e8ad85031fb6f8ac3546bb3497ac9aba24b6e9f1b1ea125c6a2ca2ba2aa29a1e9fda27af7,
  0x189c92e99697f45197d06a84699c87a9e21757a3a7c93d992a9db2aa8ca9ab0aa03a1409f7af840a07b10ab1b12b29b49a79b28b0e1767b07978f88f74857989ba0707ae8e60a5362a078e3872b69b02b289eaa179b47af0069a9b59929ace87a,
  0x184884689d89c99692e97f06b7b15622dda7c81eafdb1aa9c896ad4ab2a069e79652b2b1cafcae9a1c955ac2ac19509d9b1f1771429660a103c35b7b230a89d89c92e99697f45197d06a84699cb17b193b4b23b1f81c0a103706b7b121238130a,
  0x1a841780717b43324930bb32778d946a37a368eb8ba8b9a0600059658838f38896b17706d7b37a631a0a0946a36a3530f07d4863178ebb4b06ca3432248d0a932118155d2cc45805f91b91a4bb0fb58b1c234f2c145305883f84a243406a7d06b,
  0x1909b17b18b49b00981a3323e1ad17781c0a106d0374847b64812107f747e10682c49f10948a242009a7513a735973247172aa05542b983e9d782434a80031823e81081c10c03734d7b547100875d82617679430e72399995b27a6e1b6457e376,
  0x1a141767b0840b5cad5b19adaa86a79b28b0e09e7b81c297a91b91a4bb0fbb6a885628af14868b00a106d34e7b721289c38130e9965898ea7b59158288f28bd96383ba37a36a3530f07d8bab4b81ead9897b2a34329dac68aa895ab9ab2840a06,
  0x13b3b2cb1f8d534b7ba7b391299894c99735b7b292e13b05534d77397c34e7b74870a031b7a694638030c4847b6a36a3530f07db4ba937b10717b486357f19e34329d844941ac081b5871b05851a781e992ad9b1aa9c896b2ba9ab0a9e7a03a06,
  0x18668b194e959a989a3b4da06009471b17b1290b3c8af6af5b765893811781770717be8dc2fb8db584a32a316bb3557bc9aba24993b03870a9fa12b0d9c5ae9b20b1db6c81c8d57bd31fb6f8acb17b18b2db1f8d53557bc8d83048d788ba38b6a,
  0x10a09460713119aba18929acea24a988e6998b6e9f1b1eb4d8e39b2b70871aea840a06a12b0d9eea76afea399ecb2eaf4b6c1771429b406b3547bf2bb9ab9c09f913e79095c9f7a149f81ac7111ab0cd1af475a820a400386b86986a867868864,
  0x181c1ad7c12f9889aeda23b6a3b19ebaf148127da3b06b3497c0760991a005ba8d875f95796532027d8258329b09b7a968bf9c398b9a53167a6963aeb8e732c0c438931c13b05c4983365911cba3587daed584a32a316bb81d84da3a3220b231a,
  0x18dab609288ce2111489c352927d98b9a59638f210778b30f9fb78aa378aeb6f8ac3547bfa3a3220b2946a18929a90a347be9e75881ba06d7bd9aba12a249988e5b13b1e9b25c6a2ca3ca29a1ea1d7b8b4da061767b0b5caccb12b61b02b28178,
  0x144ab5cb14a99b4fb16b2fa3d01c1088150238ef91141c26e90a42628990931b0a13230b31767978f748731548f327902a9821399f99e3c88b232d7038f849933948530cb6439438a38238017806d7c24072448424069d48a87fc9d59cc3497c0,
  0x12ae8ff7c40288dd8c2a9642528141b26641925d3200a931608e31408548c31b4823004802f700875da77a0630e723176794851a7f7c239512a3830fe38b11438810837e0e737c0dc8fa4bb36b4c337d4c03734b63588f93810f385ca8285b0a4,
  0x1a47a46976a45ae79c8a4495c9a0a43993aefab0b33b3284da9827c7a9aa0071471a0684eb68a893b1b31af139537c3490091777ca2bb9c013e7909f89ab9f99f744799497e474a82b12836b16b01a42473980a40b781ae009a4146c980a40b78,
  0x12a154a15e24645327b1e4a479ab59c1e7a45a4aa492af2451ab125a43b6eb1e902aaf8e1b5fa9886faa0a468fe71f3c8b35b338b2a07a44b21af7a309c4b34a25b1db66a489a434932c9eaa1727d7cb16483fa352451634817c05502ab87a9ab,
  0x15502ab8d79aba38a46976a45a4eae744d92c7a827d7cb47ba4d7ca95c9a08978e6a43b3789d8dbaafb368e0ab07f6b33830a41a4ca3da4932d29c10f038b5db68a893b4af4b66a489a4349a4b4317ccb5e9a9ace48e961a3498f891341a13342,
  0x1870a9fab01773e51433e371e3cc10e6d94317ccb33b323bea25b1db31af1a4ba511635502ab9aba4699b976a4aae7b35249b389e434d34924613f7cd2fb8e95841a69cba224859d072c31416407198f891341a133422a154a15e246a4f16389a,
  0x19c8a07a3db36b22b72a49b09ae2b12adca87820b009819e195e10e09f9587d147003c7297539e4009a567ab356a55a54a53a3ca52a1d7a103c7a81777a9a1527d7c1b32840adcb02b2f13e0091427cf7ab03c7a827d7c113f7cd2473e4993b03,
  0x1a591767d3a918bc8b98bab648b595e17016e06d7d28b632406d30398e92191f9e027b1af9c631626541b01691607198f89134110902baaca1342728a9033422a132218731516554a15eae19cca0fa389aba4581a99303d2ad7fda41b6db3a818,
  0x11777d47971754644857980708507d2b6f89a9c18d755c17fa389ab99ba4581a8e888f97699359d1e403d2ada4127a453b3ab739c82af2458e61ab1250a5362a4ca07a3d2477d1b728e3aef4b89fda1ab3ba50afeaf6a5b9539fcaf132ca5a10e,
  0x1993b36b2288ba475851a7b21af79e5b20b3eaf137e34b34827a1ad95e09f27d7da1e759d1e427c7d332d29ca4384ca41827a3d873999887b2db3da5927b7d9353a38a4599387086fa420a1355964b08884a79b0113f03ca5c7a90714719e1009,
  0x19fe993b35a418e6b6db3fa3d8e38e1b5fb5dac8b14adcb02b2fa591767dc7da27c7d327b7d932d29c89aa45a5c9a07f6993a43830a41a4ca3daefb7210f038b17b12a89b2db3da594317dbb5e9a9ace92987a8749a82791ad9435921d5b6d942,
  0x1a45976a5c9aba4a81a9fe9937fda41b73b35998ab4a3db729b24c2a2ba1fa1e9fda1ab3bb389ed9ecac3b3eaf1a4b09f7dd8b632406d30398e92191fb3a9e027d1b19c6ae832c29a31626427b3e694f71e3cc10e6d94317db89aa45a5ca4a7fd,
  0x178606ca347b494194293b2791d12751cf5871b05851a757f19e9bc8ec84eaf8960a9235635434a80030f17827d7de22938831d9b68aca2d9c155c17f48c0aa99b9fa985a3a946a1887b31777006aa3447188ba4727c7d4a061767dc89a9cca0f,
  0x1a2248ca21a209d08789629618507d293da07a05b3a27d7de34329d992896a518e55532b18d1844a628199c9976ae7817a57a14840a5681ead9897a9c5bba61a60a5fa5e8387dda49a42b32b09ae2ad1b19a99b4fb40b00981a3ea5d07d8b7176,
  0x1a589c9ae781797613e7a895ca1481e9598aa9a39a1826a5da429a2b15ad1b19b52835b0082434a32d27c95e09e9a61ad7e038399791435b2dd91356318e5971db32778d318172a0183f9749725542b9b03935931abe9993211ca59131d933938,
  0x1a401ad7e08b17f69a3ac6a4c10f038b41b7834a27c95e09e9a64317e111c4c638335b2dd91491356318e5971db32778d318172a015542b983f9749729f19359fe9313211ca5532b1abe59131d933938a2293cabd9309a9929abb844a62819a4e,
  0x191f91e87e8e58e187faceab4b22b21b42a26b2eb23b3d06b09f7e33248e598e8d191fa62a4ea589c913e7a8a144479943e30a099da637c49e02af3ea27b3e671e3cc10e6d94317e1a3db09ac8b080a39daaf134a27c95e9a609e7e20cd821980,
  0x1a07009a6ca6ba0da30afeaf6a6a952b66b3da696e7a9821399f99e3c88b2000008a687868bc8ba8e993da0706f9deaf9a9295e06a7e70cd30fa67a663ea8219802ae7c4a40b781ae008a65354a389a1a423b3a649daaf134b09e1ad7e40b0929,
  0x11767ec0fb34f7ab87103c7a827d7c183da439939feaef872b43a69b41753b34b2eb23b3d13e7eb2c003c6ba9c003b9c49e435780c13f7ea2338d138b325a628ec9c9a14840a4483d3606e627c7e206a7e793d81ea9da9cad4b0a34b7e4a42b43,
  0x1b693abb6749947a0a4a6d00386a86b8688698668670707a994e9a3826a5da0685db693abb674991770a427c7eda91a4ea588b927d7ba8e9ae889aa5c34a7eaa4a8e69939fe06b7e38e3870872b439c0a69b4113e7ebb5daf8a893b4a28af1a09,
  0x131b79b8bd3220b2a3648e3298b9a358b8a378ba8e99bcabb8ec844819a629c9817976ae7a4495ca1481e8aa89789295989a895a6d27c7ed9a194e86434b7e4a429a3b43ac6b41a06b10b68a99aa1a79b2f17709e7ef3439a186b868869866867,
  0x17707fda18ace88b9c8a0f87a9ab89aa4781aa5c97634a7eab73a449a083d27c7eda98a6d94ea43998864aa09a38268739b2a68a06356a70a6fa6ea53a2ba1fa1ea1d7efa42a65b41b5cad1b14b61b02b2f1777f017983f97497234e7b74870a0,
  0x181a34a7ea89aa5c9768e9b26a4aa6d06b7e3ae4b739c04980c393cabda07b1eaeaa6913e7eb1747eca42a65a3da5d1777f0b45b3ba50b24956af5b44af1a7131d8ac48c0aab6f9c155c17f99b9859cc3497c09fa8daa3a3147a631a0a0946317,
  0x1b0d9e5a0ca28af109f7f37e6009a734750a47591ad7e4a8ea71af87bb9d834b09e7f20db4b57fb2aaa7255074f37c2fb83f5841a624517f3147a655d2ce9a39929844c136e99931a1c099a3171afa0f5c4229a229ab38831e97a97b93e27d7ba,
  0x17e6009a734751ad7c90a49073555ba8d830748309034b7f209f7f3a8ea71b6a3b3a649daaf17f509a9fe9b91ac77e1af44a89d0a5362aeaa8ea71
]

def certLeftp8 : ℕ := 0xb76b71b62b53b49b3cb39af5ae4b27b26ab4b1faa1af8b14b12af1b06af4af9af3af1a88aecaeaa85a7eae2ae0ab7a85ad5ad5a98aa0ab8ab6aa2a87aaaaa1a98a77a97a94a8aa86a79a80a77a1a9eba659e5a3d835a56a2895e8189eea4ea519c49938709c89dda42a3d9da956a3e9549d99d98948c8837a33a2d91b803a269d98e0a27a258b09fea199de9d99908df83783381f8338879f19d79e384e9e181ca0d9da8c89a184f886a0b9d9a0a9e89fe81fa089d69ea9f689a8089e99e69e49d79de9569549529dc9da9d88d687084c8db9779a38729c48f697591e8099b18878338d79b391b9b18df8859ae88499198486283e96489289380d96496f87f87b96b8c595783a8c79648368268b895d95595395194281392f93a90e8d192889283181f82382789d8348c68c58fe87383584f9048a386d8e689d8e38e18718e08868368838278728d28978aa89489383784c8c38c08818b78b68a28808ad80a89f89889589388c88688588482087e87684f82185785285084e84981b83982081f8308268038067fd1af1fd7f138238034c7ee1af2b23b37e97e800771f7e60a31ac1114b75b95b30a07df7d83b417800951b7cf7d034e34c4c24b87ce03b24551c1773c90092c02534137ba2a66ba7c11277c97c877e3be1787c34ba09f0bb3c20e60aa08f08607127d4b434803b4864841074c25be4ba5bc62817b3be3b67ab0db7854874855bc4b809e3bd31906f3b132d1423817a27a10d07950a35562d834a7873b40a31ad1741ad7943e579214279035416c3532080f02b262800978d29d0f10cf3c83b43ab17216f0fb27f17b2493c23be62817814203c78778775300017478627c78506f7873be1b10a36287bb00078077f16570d14238127d1742587750052aa3097736ba04238377014575376d1782ce0505c54c009f32540233e31108f00436e20c09f26137f3643f401801375316c0012b80b01d038806b75e00075d75b0036fa10f71f0a57550091b73e623e11c0f02dc1431111070e60db3770b000032700010a01b26f00831674f26474d10f74c7112b803d13b2c130e3175ca4c70044034011782b82c21c21b61b41d701c01237e03c3182bd2b313a7353d173248e06a38b72c1761707292f57287272477263bd3b63b43b33b13ab6283c872338f38302f1cc1a832900a0974211c81a21a11ac31f2fb3042f50a871d0961783090940a136821d31209f35f0062121b944d13e1d43253243f41ac0a10051b104e30208c1b900609c31230a21d36814371f1ab00471423e32e1dd02a37a2333e92b31ab71227709833e0a110701401325c6e73141b01ac34b17317116f38f34f0c30c17034543bc3aa6fd6fa10902c02016f1d430e34d00233729c2492330f938837e37635b3c007000437c34a0860d937e3530e406d0066f31aa37a10f14c00800601c2672fb2ad1f23423433d278671e0180120112583146e90a808231e3032fa2f106b37e06e00529a6e71ad06b31d06a1cc2a43700051611601691640d90e437627d4276dc6e421235f0ee2080d50d41fd36f35535434b34c5b31e51e31e21e11e01b11e61a84553c53b93ac39f39a6c908108c0960942f930230900237c1732762721786e138735a3633750033bf3b51ae3883432491f233e2f500a0c542041f41e41d1756dd6dc0d14753623de3d975217707b07a0790782ee06d3d83d74276d940440713d18b1852dc2d400103d2436cf6cb0093d36c928b2530ce0a009f3b33a53dd13e3e10083e03cd10f11a00010b10728227b0003cc3cb14871e7ba1ad3463943c72292cd13e6bb2d32b20650496ba10d0030ee12510520a14145d03934a45c45b03714517116f44700103b3ff75234213f0410402a93481423e278620f69f
def certRightp8 : ℕ := 0xb771a5b63b55a889bba57b308e181e8e58e5b1bac79a2b17ad6b0cb07af5afaaf4af2aa39cfae4ae69a29a2ae1aa091e833ad6ad5831aa1ab7a99a88000aa2a868300008b988ea87859854a782b2a19a689e6a5d820a579549d89759dea58a56a508e58e19c09f6a23a41a11a3f9d6a256289fc8959908df9d69b69939c59c4a289b12b2a269d889d954a1a9eb8979d79d79a282084f9d79939649ea9a29d69ea2b2a0b8978c69a29d79519da9d89e99f18369d681f9e19c49929ee9e317b9e58339df9dd9559539519db9d98d787396489796c8f28e08039089bb00603887084c84e89a8d68e58e18878869af83789a8278618338c589589503683e97091e91d38383e9598c88c68338378308b995e9569549529438e493493281f8e56f389482082690e83191b91989383386f8e385981f9058118f48128138738e28708728df88588483087186c89a8c88968928867f68c48c18bb8b806c8b500648480b8a089989689488d88783783688387f87785885a82385306a84f1408444af8368358318278088077fe7c85b817811121d2120717df7c33b309e32c75d3cb1ac39f7c94c335535434c3430095bb3b327c09f16f13e1431110fb0f03633493d300917179471f17803d30e77f06d03734a13e3600a51ac0a47120001af3751ad3263c54b63213173150020001a80db3e13243124c03763753643633a575b7803b903d4b427a0a809f36435b35a78031b75b3a549217631207103d4ae03739a17855e4b575b78039427c17800047b71f1771ad0a51073174b75ba34c35a39f75d32003734d3427803c53a508c00634e75b3d93e17803c039a1ad17013e23f3d83e178017606d0001753d83d73c53943de3dd3c777f7537bb24714017838331509631417114055106b03735744d38b5873e13d120d6dc35445022936e1ab06b24149948517710a5c520e13e3165ca5be20f41a4193d224703803717327738b07000374c30f2b20a003d3cd3cc00335a24431871f38e4c74b935b6cb35635534b3492f548f6fd71e00410c10741d25c3192470071090044131aa34d72973545258858a23e38310824323f24545055634e27927527341d41838107031a55455313e45103b10d0b032400017617817414347a17944700954b3b93b33ac3a539f39a39400647b23e5ca42b35534959227c31827b27927527327759158558707148c1754851ab38148510a4ba5bf3834874b81745bd58905004235659248e10b2b31ab13c34b13b58748234c17216f4865883825be5233c71ac10620d5cb38f5971074c25c771f7ba27d1a541e31907100300410d10b41800871e3aa1ae0a107b07a0794cd4b417517149827c3bf3b020b36100410b1070b05934841b906c06b00939438a31a5d04c65c65bc3c209f10c1fd5b94804b42085bb4b609f00820f1ac5c64c352b20e17610941c06d3483774af5b31457ba75210b10910741931600517517148d48348147b00238807000000732c27d0a148d3095903425c514224123f24355131531737c2b307027c1793805bc4b937f1a51a337d4c15bb4b74b55b91f227b27927727527358659d5842b23c83be3b63b33b136116f17317517148148348406a37e00627827417a0714cc4b84ba4c209e0003b71b009f0a15d15b239537627a4982792772752730061af1793760714b91b127f78600617517317116f47a00217b06f17943023f24500524124345e55e0366ba00914344724624914300300930f3420033bd3b40a35217872107532133223263e900402c42642500210f0075280000000074ae3ab62838945914203903703945b44e13f00400031832c32120c00513f00134d13d13b0013d32452412a403c3d213d00034800513d13b44d34a1447bb000008534

def expandp8 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 2038 then sym :: acc else
      let shift := 12 * (sym - 2038)
      let a := (certLeftp8 >>> shift) &&& 4095
      let b := (certRightp8 >>> shift) &&& 4095
      expandp8 steps a (expandp8 steps b acc)

def unpackp8 : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | steps + 1, w, acc =>
    if w = 1 then acc
    else expandp8 5 (w &&& 4095) (unpackp8 steps (w >>> 12) acc)

def certTokensp8 : List ℕ :=
  List.foldr (unpackp8 64) [] packedp8

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsatp8 : ¬ FormulaSat formulap8 :=
  check_sound formulap8 ((List.range formulap8.length).map Nat.succ) certTokensp8 (by decide +kernel)

theorem lowerp8 : ∀ s, HasCircuitSize 4 fp8 s → 5 ≤ s :=
  size_of_unsat2 4 4 fp8 rowsp8 rowBoundp8 unsatp8

def fp9 (x : Fin 4 → Bool) : Bool := (65248 : ℕ).testBit (tableIndex x)

def rowsp9 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

theorem rowBoundp9 : ∀ r ∈ rowsp9, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp9] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap9 : List (List ℕ) := enc2 4 4 (rowFun 4 fp9) rowsp9

def packedp9 : List ℕ := [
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

def certLeftp9 : ℕ := 0xfb3fa6f5ef94f8df88f81f7ef7cf73f5ef6af65f61f56f37f37dc3f40f3af28f36f29e54e9df1cdf4f15f14eb2dd0debeedee1edfeacdd4e99ecedf7e53debec9e00e2be9fe21e9de99e6fdd4debe70e7fe65ddadd9e40e72dd2dd0de8dd4e49e5fdf4de1dd1e4bdd2e4addbdfbe3fe3ce34e19df8e25e0be14e12e10e0ee0ce0ae06e05df6df2de3dd3dd1dc3a51dbfdbdb81b10db8b67c96b8ad500a4b06af0d25d3cd8dda4bcdc7bd15bb8418bb8b82d04af5c0ddaed2cbcfd8cd97d01b83d71d8dc93b80119d7fbb4d1ed5bd96bdad9bd01d8fc93cbd5bfd9ad78d56d6249dd94d90d56d54d8e9cfd07c0c75603d5f1c99d1fd872ffbb3d88bf4d85bddcccb9fd77cac629d1ebd4b38ab4d52d4dd75b9ed72d71c0cbd2cb6d3bb84bc6cf5d6cd54d52d50d4ed5bb36b7ad57d55d53d51d4fd4d64d64e64fd4ad2e66c667661656651bd3bd1cb0d45c10c0bb71ca1be4c12c0fd43d41bb7c0ccc8d39cb6b833cac37c15a87bd2d03d31d27b3d1406cfcb8b7acbdb31b2fcb6738cf9a7ccacbb2d1bd05b5accaa78c0ec4bc5fbb3cd4b37bcf2685bb53331738bc4343ecd0b40b47d0225ece4bb3208b82b37b3616461eb98cd4cf3c5fb71cb0cb0b5fc95cc6b40b87b87b82ce4b80c53cc0b3bcd5c76cdbcd3cd4b85be2cdcb59cda178037576117b91c49b8ab89c0ccc6cd30a1a3fbdab4dcc4119b8cb8ec95cc7bcfbcdcc5b20bcf800c6bbb7c1dc68508b71badca0b8db38b7dbcfa24a23a22b53126ca7be3b7fb37bc0b95c9cb36a17a162f7c10b86b8cc900a4c16b2bbb6bbbbb4bafb32c17c72ba2c6fba0bcfb34c48c64c63b7abf7c33ba6c4ab1fc5852fbb2be2c50c4cb3ac0d163261b372dcbdfc324c42e854b5b9241c2d184c294bac25c21b20bf5c1cc1bbe0badb6db644f5b5ebfb562be3b41bf0be9be6b8eb88b84b3fb80be2b7eb7cbe1ba8b580069e4bd7bd3bd1bcd27bbc4bad174161b86bbfbbabb8b82bb2b709bdb9fb9db97b95b93b8bb89b8560eb81b7fb7db37b7bb26b5a2c9b6809cb65b2ab5fb5cb3eb50b45b3eb36b334240713afb1820fb13b05afe342afd03c03b3b41ad3be3ab13b45aaf21ae3ab1ad3ab4cc3b13abae8acb06f3c23be4626dbae409e003ae234351717b7877bb3c83ab2b27871b14131aeada000ad9ad803d26109e02200444743e9e60a003b2ffabdabb13bab7ab627d0003b63abab17bb3b319955a71f71d49ca771764c90a43805bc0a2753aa57530a31af3c83be3bc2b26281b117b06f78738749b0037bb0a33bc3bb3b63b43b33af3ad3ab6284124a26ac6b22461ad6fc539a9361e1d11ab082a9116009e14207008107f0c63cc20e9d04b072071e16027c0386c42970394124112439a96cd3b73bb1c4a5317a20ea5e6446174b809e1620711ab36558506c0110050040114184ce08000534d7bb787145753039a5ba5a4a154a41140d413a5800127ca56a540a54af0a0a531ac615a51070a4f4c91ada4c47b07120e1782133210025599a80fda3b00010f00718200771f0082834ed07b0780fc344142587a2c5c34fc413a3ea3ba3923a45e4131227227237257246c5356a3445e23b321a330d0533a2fa2ea280050800099d000375371fa281c5175a263e81265863d200016f1e40065ee197026022433495a1ea1958761b1d006d9c470440906b31b37b5c00036be3bd3b73b238b10632c6c90a10080076cc6433c93bf3ba27d2972634e84a90014ed32031b3ba1ad06da0fa0e6b2a0c4964956c7a0a06b2d51e63a61a45f309e320a091734c909e14043320f10a19945822d2223875c34be35255a31e3795b553325f25d25c6c80063175784e82993654f500517014209f0046d56d771f00700021135b3451764d100a7000f25535543915e218f27d0003862a42896e250d4fb4d74d10b00a208607f0710646cf3b035734f1ad00813f9f86e56c429f4f22401175385773705c76061bb6c616e6ea6e927c17807003913b24155c0a435703d13d03735b14003855e27206d0a132002602a6d81a21975f75ee3a639b56255917461216118d0070d567266b6ac4630709e92289e69e503a11f0fc0fa57d5593c739b60e5ea2b39e10026bb3c73d258612a9c17866ff6fd6fe7529d41711763b23aa30f1e11e01cc6286166981a11c35f25e960d3bd3b51ae0066bc27c17717816e9c12756bd27c9c010b9bc2071d01c518f1791631bb16e1af17e17d38a18a3733671b73b761b6125da5e45e35d15d25c95c85bf60760809f5c268b68467e66566065a6556c26b500114503b2459b330e0007544a323e2a60096e86eb09700529d29c0a24ee4ed4f613f03d4471436b635534a3421419af6b700349b2370082051ce1b900020a10703b45d00971e9a810d73a20a7ba2a80a41090020056b16b06af7571aa1ad3bd64b6a96506ab6bf2aa2a60630974a84e735234414299f03945907a35599e52b6f07521625c378620d983
def certRightp9 : ℕ := 0xee3e57f74f95bcfc52e81f7ff7df5ede1b46f66c1ef57f49f35da0f3adf4debd72b5ff28f25ef2dd3bd4bd2e64e5fefdeeeee2ee0cd5bb7dd4005e9adf6e28b69e9acc6000e9e517e00e07b38e70dd0e80e71b92ddbe73e3fdd3dd1e70e65dd3df4e4ae54e53dd4e4ae4be47b86e40357000e2fbdbc5ac1ec2ee13e11e0fc20e0bc0ac01df7b36bbcdd4dd2b401760a4ad4b83143d8cc01b3ab85d75d3c451246d56d8ebcfd94bcfc0e418bd2310bb2b83cbd345c7bcb60a4d8fb37d5b517c93d32bcdb7bb8348ad9fbd1bb8da4d56c43d8cd9ab7ad8dd8c0a1d4dd52d97d96037cb5ce4d57d55d4d30fb5ab7b03dd074b9cacd1ed88589bd1c62bf3d86c5dd2bc5fc88bd45cabd2caccf5343d79d78d25b9bd32d33cf3d1ebd1d6ed6cbc4b834aed61d53d51d4fd5cbcfcc61b1d56d54d52d50d4e623625627d4bd4962b62161f61d61bc5fbb3b7bbe4c12c0fd1bc2fc6ed45c10cb6356b83b36cc9d3acd5cb32a7bc6b68317bb8000d02b3ed31bc01add2db59cf0c82c80bb32b0bc051fc99bb8cd4b83b37cc9344b3ac0db9fbb2cb6b7fb5a311499376321000d15520c2fbdb247d03243d01bb4361b38be2cf53764c3b95b97b7bc6bb79b5ab36cc6c49c0cc17b8eb89c95413b82ba8cc41aacd1cc6c75cdab93c49b80bcdcc6cdb2420a158f48ac53cd4b8ecbbbcfbcdc7513f009cceccdb7331fb86b8db87cc8c9ac0ccbdcbdb37171b9fb38c1eb4635bb26bcfbceb8cb83b7fb7b27d4c01acca948fbd3b80be2b7e17ab9206ab7a17736034bc96b85b8dc911779b4b79bb5bbcbb2c83c76b7ac73b1e06cc6db36c68001c65451b5f09fb3ac0cc4b210c5947bbd2b81c51c13c11c0e4ae54ab80580b33c3334a275585b6e5d92b14b4c2a348c26065be0c1dc08bf7be1c0cc09b67459bfc144486b81002bf1485b52b8cb8b0a0b40b81be3b7fb7db37b7b004008009bd8bd4bd2bad00abc5ba6bc01abb87000bbbbb9bb7bb324203dba0b9eb98b96b94b8cb8ab86b84b82b80b7eb7cb36b2bb71569b6913db66036b59346b4020e2acb3fb37b3403a9c16601aeacb0a509f3200000390a46b767e3425c267e0a40a20a10006a900068b6286656601aa1769e16a969842410d20f643411071000ad89e16bcad95c2684ada9e1ad9ad8343753ad878762816230f64441a10a41e41c31e1766b234c24620da0e30f03800000868466b27c9e167e4b95882ab2a703706c20e34d5c355939b1766c51796b7a285c2a516a968b6509e16ab6c66bc6bb57832d0a46c26be5c268467e67266b66565a65565030e34200603a6c820a2775810370a54c2a544511414afa2c1ad0a013f13b13d2ab27c1745c72ad2a930e2a603c71e55a03c00730f0094be71f3bd5c24c01aa1ae00027c5d05c65ea5e94af176a535b248d06e41400810810741555445113c3556ab6c66c56b614214303d343000005003a4c54b03c0001713560035c30a21ac1ae4c11af17617945027c51753300232120a6c435606c06b323485319a2f6b16b03156b16af20c31835514113b4853561765923200a503b30e20b00347b20d52800948c2a72a92ad2ab78700000500352900020f30e47a41303906d13e13d24414109e6b56c40a14c100614338e16f48e38a6cf00632616e5bc4b941d10b41b32c00306d38b5c64c300227c2793940a135337b5b30a07bb3bf3ba3b53d201159371f17706d1ac7534cc0003c33bd2b324523f55b54d03803734458e00027d09f35345975344900500371f14300227335a38234e5be5ea78634500603745808231600802234c31e52320f5773bd6061bb4e829953837007124524123f71f17227958f35255a37703d13a17616e14010610910b6b06ac4630083b034f1ad45127a27917348358737f5bb4b655200437d24324523f56255e55603d45f45b45345044c13d7533b235b35527203900544823f75324755c24217547d48b3795b55c34be7bb4b02432412b31ad09f06d00529d29c13f00000100500100014203a58827c07000334510910710b31a3184ba4b85bf5bd3833810fc5c430f3171aa16f3b63b471f0070a420b52121110d10917317517148c4843883805c45bc3202b206a06f5c55c738b48f0a47ba2772732757861790061783ba3ac3431a51a31a74c64c23c21a91ab4ba4b84c00003b71b017417b75200617a1701af00a27f78617900443036035635434b3473433533450071a51a32ab1a72a92a71a92ad4c24c04b55bb4b74b35b75b54b14af4bf5c30030a33be3bc3bb3b33b13af3ad1b103b0366b76b600914340d00200903d24032224623f24545614024324113b55c45845a99f99e4a39af14535735234400544724900000952621032c32231f6cd20c00410b42400000010800410720e0002aa2a600449500021310f0070096cd0073874cd3c83ab6287bb2ac2a813b1414494570003461440390014ed44e00013f46503c0003424ae000008534

def expandp9 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 2846 then sym :: acc else
      let shift := 12 * (sym - 2846)
      let a := (certLeftp9 >>> shift) &&& 4095
      let b := (certRightp9 >>> shift) &&& 4095
      expandp9 steps a (expandp9 steps b acc)

def unpackp9 : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | steps + 1, w, acc =>
    if w = 1 then acc
    else expandp9 5 (w &&& 4095) (unpackp9 steps (w >>> 12) acc)

def certTokensp9 : List ℕ :=
  List.foldr (unpackp9 64) [] packedp9

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsatp9 : ¬ FormulaSat formulap9 :=
  check_sound formulap9 ((List.range formulap9.length).map Nat.succ) certTokensp9 (by decide +kernel)

theorem lowerp9 : ∀ s, HasCircuitSize 4 fp9 s → 5 ≤ s :=
  size_of_unsat2 4 4 fp9 rowsp9 rowBoundp9 unsatp9

def fp7 (x : Fin 5 → Bool) : Bool := (4294507520 : ℕ).testBit (tableIndex x)

def permp7 : Fin 5 → Fin 5 := ![4, 0, 1, 2, 3]

def permutedp7 (x : Fin 5 → Bool) : Bool := fp7 (x ∘ permp7)

theorem depp7 : ∃ x : Fin 5 → Bool,
    permutedp7 (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ permutedp7 x :=
  ⟨wordInput 9, by decide +kernel⟩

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

theorem lowerp7 (s : ℕ) (h : HasCircuitSize 5 fp7 s) : 7 ≤ s := by
  have rotated : HasCircuitSize 5 permutedp7 s :=
    Rename.relabel_size permp7 fp7 s h
  have nonconstant : ∀ b : Bool, ∃ y y' : Fin 4 → Bool,
      permutedp7 (Fin.snoc y b) ≠ permutedp7 (Fin.snoc y' b) := by
    intro b
    cases b
    · exact ⟨wordInput 5, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 5, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 4 permutedp7 s depp7 nonconstant rotated
  cases b
  · rw [eqp7_false] at reduced
    have := lowerp8 k reduced
    omega
  · rw [eqp7_true] at reduced
    have := lowerp9 k reduced
    omega

def fp6 (x : Fin 6 → Bool) : Bool := (18446736346996277248 : ℕ).testBit (tableIndex x)

def permp6 : Fin 6 → Fin 6 := ![0, 1, 2, 5, 3, 4]

def permutedp6 (x : Fin 6 → Bool) : Bool := fp6 (x ∘ permp6)

theorem depp6 : ∃ x : Fin 6 → Bool,
    permutedp6 (Function.update x (Fin.last 5) (!x (Fin.last 5))) ≠ permutedp6 x :=
  ⟨wordInput 10, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp6_true : (fun y : Fin 5 → Bool => permutedp6 (Fin.snoc y true)) = fp7 := by
  funext y
  revert y
  decide +kernel

theorem lowerp6 (s : ℕ) (h : HasCircuitSize 6 fp6 s) : 8 ≤ s := by
  by_contra hsmall
  have enlarged : HasCircuitSize 6 fp6 7 :=
    widen h (by omega)
  have rotated : HasCircuitSize 6 permutedp6 7 :=
    Rename.relabel_size permp6 fp6 7 enlarged
  have nonconstant : ∃ y y' : Fin 5 → Bool,
      permutedp6 (Fin.snoc y true) ≠ permutedp6 (Fin.snoc y' true) :=
    ⟨wordInput 10, wordInput 0, by decide +kernel⟩
  have reduced := gate_elim 5 permutedp6 true 6
    depp6 nonconstant rotated
  rw [eqp6_true] at reduced
  have := lowerp7 6 reduced
  omega

def fp1 (x : Fin 7 → Bool) : Bool := (340282366920862219694359296766463967232 : ℕ).testBit (tableIndex x)

def permp1 : Fin 7 → Fin 7 := ![6, 0, 1, 2, 3, 4, 5]

def permutedp1 (x : Fin 7 → Bool) : Bool := fp1 (x ∘ permp1)

theorem depp1 : ∃ x : Fin 7 → Bool,
    permutedp1 (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ permutedp1 x :=
  ⟨wordInput 36, by decide +kernel⟩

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
    · exact ⟨wordInput 26, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 26, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 6 permutedp1 s depp1 nonconstant rotated
  cases b
  · rw [eqp1_false] at reduced
    have := lowerp2 k reduced
    omega
  · rw [eqp1_true] at reduced
    have := lowerp6 k reduced
    omega

def witness : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [8, 6]⟩, ⟨.and, [5, 9]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [3, 12]⟩, ⟨.or, [11, 13]⟩, ⟨.and, [6, 14]⟩, ⟨.or, [10, 15]⟩], 16⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fp1 10 := by
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [FanInTwo, witness]
  · decide +kernel
  · decide +kernel

end PEqualNP.Outside.V_meta_105683__k10

theorem PEqualNP.Outside.V_meta_105683__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920862219694359296766463967232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920862219694359296766463967232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_105683__k10.upper, PEqualNP.Outside.V_meta_105683__k10.lowerp1⟩
