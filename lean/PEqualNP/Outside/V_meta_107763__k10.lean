import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_107763__k10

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

def fp4 (x : Fin 4 → Bool) : Bool := (65160 : ℕ).testBit (tableIndex x)

def rowsp4 : List ℕ := [0, 3, 5, 6, 8, 9, 10, 12, 15]

theorem rowBoundp4 : ∀ r ∈ rowsp4, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp4] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap4 : List (List ℕ) := enc2 4 4 (rowFun 4 fp4) rowsp4

def packedp4 : List ℕ := [
  0x182730e03d82614282503c13f03b13d03a13b039ab28224462a48213422111448200494512b2ab12a644d04200034c34981e13f6b081d3fe44703913a81c40181b14340814140413d3ff81a35734c342819157ab015620d15520b154000212817,
  0x113b0714652e8ab783182e3611283420cf03d47483a839838837836ab60a13717bb3da8344c11060005c45b28333548321ad6c203f14481c03b13d03a13b03914103c00014283140c83082f24540b24140923f40824340a81a03c82ebf9ab3828,
  0x183c84f84e83e81e84d82d036109035107034431296abc298817abb82700729a82132c2110086d900b84a2b53df1ae455ababfa84684503784443129c10b84384232dab810e84007383f13d07213b07114107400083e83d82507413f07313d072,
  0x10a40086dd00487587410902687387282787184087032c19586f86e86dac786b86a869868ac6ac55682e6ac4861860bfc85f85e819ac2ac1ab285d85cbfb857abe5c48554c3abd833ab88321ad6dc00513b04713f05013d04f8524512b2851850,
  0x112589f0086dd1ad6dcc0289c89b89a4bf89989889789689589436dad5c01ad2bfeabbc575c65c4ab80a46de004875874109026873872ace88d88c88bacd888887acc884883846acb881880bfeab287dbfd87885f877827aba8764c34c12111ac,
  0x10004cc2110a58b51283602e8ab73420cf83dada8b3474c048b04cc4af0a51ad6e60821708af0811750ba1730b94812fa8ae8ad17707d06b2ee8ac38837c37730f8ab8aa8a900a8a8c038a48a317845400088e2b01ac8a26d58a12b344a1ae8a0,
  0x10868cac058a91794278a23860fd8c58c484a0714751ae8c36e631f27831425c83a4be36a8c2839422023419014acbae18c0ae0adf8448bd8bcade38e38830fab81aaadd10e0a50096e8bf9ab382830e0cd839adcadb8278b7ab28220094738b6,
  0x18c1ad21a746a1a946b1a54691a3468ae0adfabb0a46dec578cfab85c46eb3e18b77863d88ce17a0068cd17707cc0500030e1788ccbf9ab38270096e88b582883a82283885e836c06000ae438e388ab8add0a530f6e98cb31206d2fa48b0a0480,
  0x13741a746a1a54691a34680003bd389ab98da1aa0a56ed0048d98448bd41825c1098d86d932d0c53150868cac078d34812faae62ee8cc30f6e91794278a28d238f11f8c58c484a3891090714758d18b51ad6e683a4c73864c13748c2839ae5892,
  0x18738ebace86d86f8eaac786b86a8698e98e88e7af1ac48e48e3af081982085d8e2bfbc0aab282785f89c8e1c09abe8cf3c33bf8df8de2111ad0080a16ef007889aedaecaeb8840a08dc6edc01c083892b3ab91aa09e1ac6ee1091ae8db46b4c1,
  0x132c2ae0a28f30048eeaf28738ebace88b8f288c89c8e18870a08dc46c1aa6ee1ad6f08f18f0838af5c0b846880acaab2bfd87785f82788facf8cf5c52110086f16e683a8390a48ef6efabe8cf3c93c33bf8df8de2118320081ad6f00048eeaf2,
  0x102d8c089f107afa8d86f15c46eb8f1ae5c0dad2acaabb2adaf8c0c8f5ab85c66f44072440098698f48e98e88e7af1ac48e48e3af081982085d8e2bfbc0a89c8e1c09abe8cf3c33bf8df8de3222111ad0a16f338caf64cd1250a546c0005d03c9,
  0x16f83315961deae62f89018ac37d35b3488aa27d6f7009afc14081c4b724719589f8c0ac282482e107afa8428565692408ff84113c8fe0096f66e683983aafb1ad8fc6e683a8390a48ef6f31ac6ee8f08f32b28fb22432128142402832328a426,
  0x137632730e27e06e06a27c6fa27f0063c871e3e07523e17863d927e91b1a491a27d1cb919b0191691591400091337d35432017a06b6f90061794268bf91291191090f90e90db00aff1770bc90806f30f907906905afe8ae8acafd32727e27c06d,
  0x127c6fa06b6f9b053552cb92e92d30f24d87192c87092b8ea86d92a929ac792834329d82f8e4927c0e92586a92444703cb035164243bd922921afd9202b327e1ad17ab0206e03c03791e1416fb00a8a8c038a417891d91c00291006d6f88acafd,
  0x129100052f42b0083266ff00a8a38a8c038a491093606f2f493500037630e27c0716feab382800051641291e93419d27a4658ca30e6ea17907e17593393293193091c6f757f19e8ac37d37692084e34834217a06e27d6fc6ea17907e47a91c6f7,
  0x1b08b076f83266ff0716fe27d6fc92c8f092b92f92a9383496b045905e13e8256fb42a031af18e384d858929934b0681b06f30f93782e8e092741300e42502700088e52f5275163bd922921afd92084e2b31adb0203c91e10b70028dabc28f007,
  0x11a4bfc85e940b06c0fbfb93c916b09942856855abd48f8332b327c276272946b0a17894383294137d7024219128ca91993fb0691593b94227c27827627217817417216e9413897014219128ca1790879402791a491993fb09b0193c91691593b,
  0x1b0a943832941705004af28ebace8ea86dac782f8e4c0e92586ab035163bd922921afd9202b327e1ad17a10e10c10ab0206e03c03791e14170400594d13f6b094c00034c83e94381e03794b00a94a27541e8ca949869865860354948947701279,
  0x183206c07070700a27d4278a391006f30f27b1e559d33a1789500c590f90e90d911b00071307aff8d3907906905908afe00039438e94f94e32d17a06d70670217908794bbfc85eb01c0fbfb93a93c914942856855abd83338b37d3562b327c946,
  0x1af18e75682e68e38e4bfc8e285c95b85b95ab119598589298e189bc588e0927b0d95585f82295495338f23fae5892af4c1084687eb0badfc0fab2bfd5c66f4952000ae48f5b0a7087059518be942856855abd83338b37d3562b327c946b0a943,
  0x16293943aa3464af0cc1a89614691a34688b51a746a83a61d3a261b39c62b39b62139661f3959602ac95f95e95d1ac0a570a004109ab46fd30e6fe07070735795c06513e82570406d70610b7008778270096f623f18a27d6fc52e152b1292a94b,
  0x183d32c12582e88a81982035321cc0234d2063431f089bc585b38958dc70a883c13c12c0abfd1af44935623188f7528765c72111ac2b170b39162239030e2526253aa0063c83522c762739371e3e003a3ce3762f47523e106e3d47863e27ba3c7,
  0x1940b1493a93c93b00091337d3228ab06b71a1144c337d9548468a18b91ae70a9425c73c93bf2ac95f95e8da0a57126d52b344a8a18d187f1ab125aba71e855ab9ab81acadd0a432c7109621962451942411925692e73612488e986384d34f211,
  0x184684088032c7108a2c028e189bc584af8968958dc7122b170b1ad7085c66f4955b17ae5c16c10bfe82f03b969968967966c15c1496400690e911aff1770bc9069089038aeae671aadf17942794238e913afd37d32732227d07071b9500b293d,
  0x1830c1754a2a2ab7000529516446354348248ab810e81e00634371d96215dc1754a2a2ab783182e97197017891d91c71b38f23f38896f37196e32328292d42702c42502792c10a00492baf296d8eb96cace8f288cb1895988495492995a95b827,
  0x18765cb446348248ab817903a38971f0038fc9781ac6ee9778f32b28fb23a32729342a032883b1b8c0acabfd84489f10b8438428495d05cb389377ab810e00971e16531425c41901410c976afa8d800082800527d32118155d2ce5512aa30e15d,
  0x107103a2b37213c78b96293948b83aa6f575397b70a1af4759602b0ab997a0710a57206f51ac70a1af47583797897784688087700971e3762f547b07e34371d3550ac48d323971883528148822070427838ad2979aeab0bc06bfdc038a88a4aba,
  0x12ac95f95e95d0a57243c03c338683697e4c611f88f38f2b397d4482ae6d51ae455abaab92b272296215dc1754a2a2ab796bb1d970935889aedb1cc099278840a08dc7202b12313570b548f32c5c6234c13c1297188f44638bab924821117909e,
  0x134372815d830c1782f8b78ce8cd00030e54b727427979b1f8a48a58a88a394207098272138a9816de5c594771f34908883182e971936935b1e8958dc7244812ff97d88397f838ad22b2722bfe82fac1964c5737d30eab80717256f51ac70aafb,
  0x193c987b0772b179986725b1296db2284087096b32c6f22af43db2195b889b20ad6959c584af9858dc70a97d97f9532b2722883acbc18b17bfeadf85ec069642adc15c149849500c5c078d3000394afd32d8ab06d72b98381f29e00054a44681e,
  0x185c98816f0b72751d889b98798c88598b97f9538fc883846b1bb23b0b984964c5732dab817817294138a72f1e759d3389794980c598a94a8ca2771c7919b0691594239438936132d27217817217016e94117472e95008517598908398816f0b7,
  0x1bfc85cbfb89bc1ab259538838fcb24af4c10c19b06c0f9842adc15c1417817294132d7311e727c98f1e559d3388a398e4980c394239436132d27627427294117573000a27d1e727b1e559d33898e4980c317472e2731d72771c759098d96f6de,
  0x1982000c1407073399899799699599481c4b713d4b613b4b510c976afa8d86d924719585eac2abb82eabe569ab803c32c7329932f892b90192a94b8e68688e3862b2699297994a98a1769917302751d898898798c97f964b0193d91448e99072f,
  0x1ad287eb29213968967966af8c0cab8b2899f70386286485d86099e89c85799d98b99c99b38b32499a99948f0b048d0a7481083172731b0772b32c7325682e6bfc95385c89b85895b85b95ab11959b27c58b0d883b24c16c10c19adfc0f984bfd,
  0x18391ab46cafbbfa95d0a573847597e88f2b30711af73700b84a2a94452ab4462ad4472a74448a12b53df1ae455aba9a00c58cac0700032d8ab498735bf96fd82700947130e6ea8ca17907ec05935929846070733858b27b0d952984883822838,
  0x1883b1b9abaca39533eb2f9aab2eb2d9a6b2c8410a400807173e2e8ab12e783d82e3610c79710707261787358bf56873c8b8c0a81a32d9aa19624699819424319324119223f19100032d24856873c00f8c010f0109a99a89a70009a6007c1b9a1,
  0x100052351c41f3b63b11abb3500375100a8a3c5994227c27a0709ae00982fc0e81a24623e03c9ad00690e911aff906908903b31959b309560003ba9ac2b38ab17606d0a17426bb44672882e97197093693554b72792993492751712e88520e734,
  0x19b44bb75500693d940b1493a93c93b00091337d8ab1769b393930c06b31b9b2b38000389382b378aa17775389436c0a135d96e4ba0ef32127e31a9b19b075100052852351cb363bd3b63b1b3591e1ab7528ef35d09f3484ba0ef96d31a26996c,
  0x123f40824340a82f81a24614375781f2d30392b29bf9be9bd13a00583d1435568594b93535bc20838030314153813fb4548408ab4427d1ba34e0f0173b4327b1b8908905b42177753b41b4095a92cb3fb3e9b69b5c1fb0cc1ec1db3a821b37b39,
  0x1258c209c342302141801283431a26b318262821528526b4832db391099b400575bb4786981b82e13f05013d04f81a2468feb460761426c84652ed03c9c22bc0372cb9c192e00036135534e32d32031e31b31931514403a24775940b2449c0409,
  0x1005ac54589c79c22bb141051b4681bb4ab499c682152a528b4851c36135534e34934231b2ae1ae9c99c806d00824675c005ac54589c79c22bb141051b469bd9c683d14375724775985c9c59ba9c483889285a8364bb7558b932127e31f275314,
  0x19d1b548f0b53b529bac231ab752b4fc1fb4ec22c21b2d9c39cd82154a52a528526b4851c32d1ae9cc9cb09f75e9c22bc0372cb9c192e24675c3437289bd83d81bb4a83182154a52a528b4851c36135534e349b372ae1ae1099c806d00814275d,
  0x12cb3492a795792755f18792e5511640009d63ba9ac922322b373142b31ad8abb028aa03724776127eb5500052842491e32176003d4462a49d281a34230e9d42ed9d39d214275d85a4bb755ae671a31a26932328332127aabc75b85c9c599e952,
  0x1bfb887c27c26c18c19c25c2496c8318349cd32328382152a52351c320b399c90a19dc003764062144005ac5000b569da30c95a9b29571767420003ba9ac31b2b38ab0a106d7620029b39d917775395492c9d88f092b9d792f92a95a3572d4355,
  0x184e32d32031e31b3193152ae1aa17614294103738976681cb45b44b1427d1cb91ab58b05892890acac25b3b93814105f13b05c81a5b23201ad17614209e9410374587654531770a991ab58b059384599dd051b469c6247761b0776231a269b57,
  0x1892890952c28b59ac27538b09e184e32d32031e31b319315b399c909e94103c03717676737a8859d78fc1ac9e02265c42299df8f19bf98b9de38b32414153848f0aeb4427d1cbad58903552cbaca92ec252464538b8b1491a8b7b58821459361,
  0x185bb5a8a07521a99e89e79e69e58998989e49e398589475e529147520138c01c2bc5ac2954b7278cd9c34230219cd41801252b14c52714252213d51d133b2c30e1ae1099c8818768b479e29c62471808613549489477663602e745876556873c,
  0x195b1a59e79e69e59ec9eb8989ea89436d892c2c8b7bfe8849828ce7873ee99c88f5919e94803532b30a48aa91e388769b479e29c624718086186085799c99ab38176767b0776231826231f27531425831a9b19b076432176084db499d4858859,
  0x199b38631637d2fcae631b3887695901cc9013492ab9ee4810855511643522c496c83cb5d8710372cbacab3800527d92e88f529b5c44c3559ef2471770a48aa81e91e32076a34d96d99b96c99987195187006d31688c9ee88a9edb5b8892b121c,
  0x144c9d63b63b131b9ef95d06b81e09f76c81f2c30392bc85bb5a8a00efb60b524bf3654bb35cb5fb5e8920a135e8365c221e5be2137bb3da38631538230c00055b55748b4874579f09ac3b131b2b395d8abb3581e06d76b8ef36709f3495c221e,
  0x19b248a0a19f69f59f4b5532076a893c01b4eaca9799a0c2d98294a27741f98a27541e27341d942529b5c44cb363552471ae83e9c881e00895076d8c30f11ab0ef4bb35c5be21338230b9f334e2bcab12a69f291687db53b52b5fb4f000557487,
  0x1b28bfe3522c4924b2f83c869b2e82e8ce14505b13f05713d0569f920f14220d14120b14081ab5c45245041f2472442429461ae0a49f803c91e03676e6db0372c385b8599f79d158b30b8891ab0ef89e95aad6aef9574b99ea89476cb0776b9c1,
  0x17700fc9d13522c31ab0fa9f69f4b5586e86103676e951c029d9c2e882ad387fc22c2181ab5c452450b363552472442429461ae1769c803c91e09e76f2ab5511649f2b6421c916b1296db22b6398288a07133eb5bc02498336b62aeb9fa885c2c,
  0x153a1770a190e27d1c3b6795b9fcb6698288a07133e3522c3b601ad0dab529aa9f6c2f32c2989f49fab16b5d8299e2b28ae08179d582e9a0b4c84b86e03d2d28b88ce9f920f14220d14120b140928861860b0345744c4243552471ae9fb91e037,
  0x187d92c9b9b699b85b8a009ff76f45104a17776db16b5dae086b24674482e982c2a03d2d2c20b0492545805f86a45305192481ab68b361ae1419c891e3557720009fe8709fdb219cfb5b8890009e94b535395d8ba91e4be77100694916f538173,
  0x158ba058cb31ca04b64226383a03a020efb6e9fe9fd88db6d106b6a87db52b699b89ceb6cc16b4ec22b6bb2e0392cd81a51c45945241f3541ae13a9c891e4bf77300694916f53817353a90e27d1c3b6795b9fc4be7713522c4ab1770b42954b6a,
  0x18aa91e0377760bb492332176742ae632eb70a0988ac308ddacc8d0882ad3c085965849e93262b31ae1a88aba088aab6f77500787887d1ab0d81ad0da9cf9c49b89ce0003bfa0734831495d1a809f774181246b4755d2cc9e2a061438b32bf9f7,
  0x18d9a0d8ce55a17800042241924791e2457770851767424802fc8ad92c06b31c92b8f092a92f1ac7755971dd35b2dd5b389589477456318ea0c315a0b84c27dc26c18321181901bfe55d2cc928a0488fb6845944c42a3549ef2471ae1a88ab0a4,
  0x192855d2cc036a1045e0392cd245777c5baeac5ab2e45805f92481ab6842a4224193541ae1a81419c891e24777942191227741f98a27541e27341d8a394227c070b71004a0f10901ca0e41f9b19b027031b17355717131916c55516a82431e179,
  0x19f9b2db1745805f86a8215d142a42442241f419a140a49cb14177c0009fe8709fdb2187d1ad106b74889c2f0009e94be3bfa0735495d91e09f77b00787d1ab1048781ad0da9cfc5c742ae654e27a749174a1153a16f538949b7127d776321181,
  0x1a161fc92b99996d48108596caceb21c02c2ec2cc089e92b31ae1770a49f8b6f77d9392f206b337b7559d1e6b641f097ca1534281d744247779b1e9e398589477b8894bf77335577252814846407445305144703cb16ae19fa87fc22b6b9258b8,
  0x19c39cdb77a14a1ca089cb1777812cb92ea1d9de860821320b7e037355780c5d9dfb7b86084db499d485aabf85ba161ac77daefb7ab25893c01b79b78adbab68cda19b17b7727da14177140a0800806b77f94731c92fa040005b2833b760a29f8,
  0x18333542b395d1a68baa1f9f891e27d78210488a89a1ad948947320a04355780b38b5792d8318719d400526a34319fb8134d1b131b0989f757f2f290790490858ba058cb77f88995b89e95a959888b1c887b80957956b7a885c01c12c33c298cd,
  0x19d9982b710716fe107025b1296d96c82796aab014220d14120b14038896f37196e92d871b6396bacdaedb1c887c27c34c18ae0c2aabb8b88ceb0342435427c1ae0a1b6f78327987188d87089a88c99cb6d77e38931c889927a040005274be424,
  0x13219c903713b7851119df89c9bf98b13a00538b32413fb4548f0aeb4491ab0dad5890acac25b3b7538b09e159127c1ad176172170b7e09e94103732078428ba218f21080048e18eea20873b8288b4930b789c9bb98b940b1438b75493c93b951,
  0x17859521ab0ef9f49f5b5532078484db149ca91593b8318f09d492f85babfb5a78327d78295bc30951b10aeb9d9b27892c0baeac5ac298cd85f9c39cdb77a14176a1c91f9cb35478705083f13d04f000144b56a222cc55c18145805ca1d821354,
  0x1c0db79c5ac298cdb17a21b77a141409cc9cb09e78a00698816f0b717598908398793c97f92ca0a92ba0996da0c96caceb21c02c2e8d0c2cc089e942a2b31ae8ab1760a49f8b6f78981cb4516e991a2331458e1c127a4532471735572baa2213b,
  0x194291338237d34f31b94178c0639de862860a2a3559db03778b000870a29a28a27b8527a749b84a2698827d1d4b0998798c91493ab83a0a9d84c711c9d7a259dfa24b7b86084db499d485babfb5a7893547879519d917778195bb62aebb258d0,
  0x190d90790458ba058cb78cb319fc9b6a2fa2e3522c534e2bc9f69c19f4b6ea298eaa2d8e2b8795992ca2cb86a2b9b58d0c5bc358be4b80e68b834c2b2823a219cd834a1da249be8215271ad9c99b403900813b78d30b9f39b2a1e1767549828bf,
  0x1ab68239cd8348219e9b7e09f9cb1ad79184c26a9fe31b1b83141a55842fc27a749a301748af78fb719828bf173b4327d1ba8b890890581a51c41f38237d34fb5607091e06d79051b83f9bc81b81a27c178b5616f78f00a90fb0027b1b827d1ba,
  0x1ab178b9bd992a323601e69f791491559c33758b30bb0730c9b2a1eb8fc29a3100039591338237d31bb7e07017779226a31b09882948730b9fe9f3314085a1e93c176754b07790c37b8c13b78db8b03778bb41b40b8ab3fb3eb89c36b88c5ab59,
  0x187db87b53b52a34a2c9b89b9c398d0c16b4eb3cc38c24b2da219cd4577948219e93951aea1c09f9cb14279505b14481c05713d0569f90009db4577942c583c9f60372d303d2c8937a1d9bf457055b90a3331f9c913b7932bc9c1a1d13a786851,
  0x14230219cd9a6b2c20c1ae9cc30e7960058e88e686245ea359c2b8c13b793b265963324930b703d2c8b819f799297990db0159232948f0ae9bb90f90e173b4327b1b8907906908905b42177792b319fc9b6b664ba0ef9f4b6ea298f2b6d79197f,
  0x12d28298ad44c04545a068458061a2906b3379fd88b88d8f259d1e688a9ed1ad1272b1247a159d39d2142795b54b6ab5292c9baa2cb51b699ce9b509e78a14177c9fab28b17ab076817998673e20b3f09c3418012838c34b4eb78c21b92b91a21,
  0x18b832c2978b7430035b77bfa20c17710906d00579c738838b13b94b930a4796b2c30ebfa20c1091ae79b12d20c81812e21112f21313020b12c000a370a19068ca95b94093db149fc4802fc48e32948c320b66901a1aa049f43492ae3572db355,
  0x12f2b75955a3bae5890934a20aeac3b817b98c06a19a3ac3a06d38e79e38f4cc12a97e1ae79b3943399aa32c296abc79c838836b2fb96934b9282320d3f1430035b95821bfa17706d00810979d3c53c938f8364cc12a97e394339b2f1ae79b9aa,
  0x1c3ab9c208a2b3803034b80e448408f0003b42b31ab1779fb3197a0b9b8d9a0d8ebb9a00032732131510e10800379f84503710b036107034431296abc29832d73d8d38d21ae73883a83710979d9782af1ed2ad1ec2ab1eb2a91ea2a71e9977376,
  0x11ae1430a406b0057a2008a3d20f3f7ba1ba08c0b9fa0e0049b079f3197a010979d88d9fd8f2b1db60b524af341a2cb9eb9d8dc7382af1ed2ad1ec2ab1eb2a91ea2a71e997d38e79e9789773762f2b75a3bc3c881ae1934aeac3bb98c06a19a31,
  0x137d7a5ba7324a42ba60003bf2b31ab1770a106b3227a33f520a0088c021114320f13d20d13c10901cb9fba552326b41f26aa0e88c31b0efba4c0297cc09af6ba333759d1e6a159d332c298a3b838c0b934aeac3b817b98c06a19a3ac3d5b227d,
  0x10712f588a89eb1c97c9cf889c2799d8870a08943495b99937a5af9c18a3b47b07cbfe9349a0b6b826c068b8b9c9d2a3aa19a37ba81aea380a47a608531504544d2ae9f291693c95107146527b19cb75a3b9348be8268238b8b9c9d2a3aa19c3a,
  0x1839bac1ae7a7b9cadc47b07c9a0b6b9348268b88239d2a19a31a37ba8143bab8a00cdc1b8399a10a47a6b1bae09348b98268238b89d2a3aa19c3a1ae7a73f110800420c00887520b14a8d9a0dc3e87352a283b9a51ca0b84c7a23227a39519fd,
  0x14b50d70003ba3b1b35a4c2970049b029600729a000535431008a4b03710c82d03610903510703400010ea4a0cd88ac1b8399a1afb30e95da49006c078d3ae62ee8cc8c48d298283983ab1bbac628a48baebad3ed00030e1761af7a92ee8c4951,
  0x12b6175a233149510712f58cc45305245104b9ee3522c84570599d9bab9ed1790c631b0ef2b11f0a4188cb1da3b95bb20ad6959929a15a4cb62c11b279aa9d3a49acbc18a4b934c3fc2ab98bafb92ab2a3ac3d1ae1430a17af0f88870a0894348,
  0x13572db45a068b42babb642479fd88d88bb6d127a159d317998633e87db87b7492c9fa9ba9b8b86b659b5a4e9f1a4c9aaa49a4b9348269d20a17afad5c41c40c21bafb92ab2a3ac3d1431ae7b02bf9f758b30b486094a4daff4853025881b134c,
  0x18aa30e7b2006c058a930e7a9bab9ed84a8b7a3a3896eebfd9ab8c48c58d209f3879828398c283a9a11ab46c838ae138f723bac8a1628a48baebad3ed1ae7b0000a4f2ae44c0459f25842fca30a2693f48c320a043552d2458061b0948e329a1a,
  0x181a39438e38738338137c3771788aa1777b40148c08eda0d41825c8ec42a2923150863270bc4812fa8ae824a318ac37c17700906d7b32eeb0733947b07c1767a91ae7aa837978883b1b9779abbfe9aab2fa4b910a369a681a535431394377178,
  0x16ee1ab46c8a130e7a9bfd9ab8c48c58d209f3879828398c283a9a1838ae138f723bac628a48baebad3ed0001af1767b501c10884502341f26fb9f41d26642327831a09731808e31e0a048630948430048a312b077b3bb030e7b2bafc06a31b95,
  0x149847b32c30f27d0700095b87b8007c1b9a18391ab473837978bb18fd1b08320095b37b77b48c58d23860fd3820f23800e78c48c283a4be36a4ba3614b835838f723982a4383997eacbc18b78b6bb93a311767b5000a5007ba268c8ae28a9389,
  0x1aca916395336b2f951c2006d2f106f2f4831bb249847b37d32ca170703767b9c5d9dfb7b94d86094c84d99e85bb11a169d1c3099dc2ebb3738ac99ca34319f57f2f08f3ac8ba3336b072f12af1eeb1e7b709f349838c16c42c28c24a50831bb2,
  0x199478681b851bb234e34230f8fe0397bd2139b638230da2e9f30003b6b769fbbb481f2d30392b29bf9bea2a34c81ea54208a2b3803044b80e65881b10003b4b769fba53c5d9dfb7b94d86094cb5785bb11a16858887c27af68fcc36c0b9f29ab,
  0x1a509603bfa0732c8da09f7bf76394d86094c0369c27bd8584af341a54a53bb4ae63369bd99e9c585d9fa85c9ce9c49b8a4e9ba09e7b79773767b9c36c1892cc40b6bb59ab65b87b8834bb549847b32c30f27d0700091ad7be15e54b2a1246a55,
  0x1baf20d3f18b7abba361afbb8a18bfa1097c2007c308ddaccbb37388f3ac8ba3336b072f12af1ee2ad1f72ab1f6b1e7b75b87b809f7bf1ad7be4990c447a07dc36c5ec3332d29c8b8a4abb0753a5c967a5ba5abb7bb6a5712588a9d0c439bac2f,
  0x1959929a49b62c11927ae5c0dc5fc24bbdab2bbca50bbbbbaa580a17c5008a3dba08c08ee20b14a87587320f14c52a283abb821bb9003a608183f7a3dba184b8c08ceb9f211143a5fa0eba500031e31810e108a5e7aab1bae00a47968b9a4b8b8,
  0x1a0a38f332a094930bba0ca631068454b65971dda2510b4a0a62bc19ad8198f48e8ac484da549ca34319f57f2f2992b819f734d1b1592329907905904ae6324c45ba6a60bbf1097c22af43d2ad2182a920b2ab2012a71ffa41b21a4c95bb20ad6,
  0x10e4ad69bac2f4b9353c1fb0c5bc208ae0b2fb59ab6380303a1948408f1afa66a5631927d1a81779fb7cd04394c9e2868862860a4fa2a355349a653f720e008a3dba1ba084b821008a648183f7a3dba1ba08c0b9fa0eabb821bb90053187c723e,
  0x19ee1afa59ba29e94b548b3ba9ef1b08ba09f06b91e3537d1009ac655c2cf9da24717aa69852a68850bb535531f24823e13a0393527d099481c40113d3ff81bbb213aa67a5599478624716c8515552b3a54b8bbc285d9c599ea53bb49d18781ab,
  0x1a4ea49a34b51b699ce9b5838c34c5fb8fa6b8b8c0aa36b92823bbc42702a1afa66a6aa3e31920c17710707000509f7d37d082fa6781a35535231f03913a7d20009fe8709fdb21a4ca49b5b838ae14bf365aca5c221e8b93863149347873ee9cf,
  0x1c5ec33c29bbca50447bc6485a5809e7d5c5d0003bfb760a106b3567d4009c46a6d45fa6c99f7d224717aa69a683537d148a0a19f4b17ab014c83c52a287a659bdb263220b2992a329f23601e698cb0891591659c337b077cd9faa4cb83b60bc3,
  0x17c7a64c20a36bc8bbca50a4f9a6a70108070a6f8c30e61ab0e44b93535bc2083803025881b1bb14853b43199ef1b0add09f06b34d7d61fc92b37d2f892a9013497cca163567d495184d06d3039caac0959abfaef956886b271ac7c5885bc7b16,
  0x17d87d320d15052e290a6310682d4a0bc19ad24716c5552b313f6b0a67a54b8b3601e659c33734d7d6a659f2a323260bb992916915987914b077cd9fa97fb548f0b539cfa4ea345c6a74a73a72a71a009ff7d548408fa4cbc7c34881c5fb8f318,
  0x110702000010c4237da21e3863169fc9eebc96dbbb4a539bd8ad85c06b3249d19541ab10fc434cca75a74c317d8a4ca49ad5c01c5fb8fc29bbcba61afa66a56322a580367d981d6db85885985a85b1ac7c5c09c0bb94c29a31447bc6a580360a1,
  0x1c33a6f8b8a76a36b2dbbc413bb63567de8c31111ab10fc3089caeba4c885a498f1838af9c18a60bfe8718b9a6f8b8a76009a7aa79a78a77a5abb8356a585c67dd3f120c796bc7b13b94a4bb96bcaabba361afbb8a18a7602410e82d022109021,
  0x17e011aa0c88aa631ad11ca7ba2510b4a0a62bc19adc30a678e1aeb03d2db8e88688f4a4c885862863a499550367d9ae5882c18a60bfe8718b9a6fa64b3ba76a36bc8bcb3567de71fa5aa66a6abb65ca7df329ba6ae632538a9817dda60a1a871,
  0x1a4b30fa7e471b1bc40adbbafb92ab2a310707e01afa59ba2a7d0bba0ca6310682d4a0492332ae632e5971dda25a62bc18e8a1e9ada6703d2db8688f48628633567de38ea7c7df0367d9bcca6fa64a76a36a579a0b6bb3b8b7ab2a31143a6abb6,
  0x1ba28fd1b0a8872754a72897196bb1d970178a1109e16f09317508d17108b93548a31948631048430792995bb20959ad6958b0f956b7ab25a4c3bbc47a83bcea80a46a7f3eebcd447bc62b309e07103a0a47e207c935929927af6ba333e9aaa49,
  0x1ae0b4c8b8b3aa7d0002b30711ad7e63e075273d8b649933e88a9fac4332c7bfa4ec5c7e4bb3a8da8cc60a83bcea80a893eebb130f2b30711ac7e50ce88ac308ddaeebb13b68de30f8da1a80a17e4473bb08238b688ac1b30e7aa9a18391afa59,
  0x11ad3eb71e3e003a3ce7523e106e3d4a5061d3a261b39c62b39b62139661f395000a8ea4033ea4e9aa09e7e2a4b817bd2b13b94b2ebcaabb8ceb9130f7e51ad7e6413a3e0712b37e70c3a268d6ae71790c749933e9fa85ca4e9ba09e7e2a88b1b,
  0x152326b41f26aabba64821210bb900531a7eb29ca4abb08238248b632c7bf88ac43c5c7e4a4cbd2b16c5ebd4a50a37bbaa90007c43c5c7e4bd387f7bb3da0a33453c8a8cc60a8f3906273936233916253aa3762f430e2521ab3e90063c83522c7,
  0x1bb235535231f13a7f005f1407944592d24562c8bb535535203d7ee3f420ea913f320b3f210a9767ecabba64821327323bb90052107ed14c20ea9115052a28752e29042702a84ba6ba6382132732385e0051077ec13d20ea9113ca6b10682d01d,
  0x1affafe959a2b4b80e43187c7b4a90e27b1c190fb6795b9fcb669f485f2107ed0049b07c488b8f288ac43a768ad8ce9b3b91b83bc3a90a34a2cc61bd3bd7c34881ae1c49c38c48bbaa922c39f624674486a9e24589c79c27d082f93703d7eea67,
  0x120634c2b2956249a963ce9be914c65bdc951c30a648cebdbaebb91885a69937a90a92bdaa68bd3bd7af5af4c4caeac4bc48a4f9a684f23e1ac13b0397f21b134c2b2ab12dca249be03d7ee13a7f0a32590320b81b26979596332275415c4ab00,
  0x17f4b9b8748eb8728f288d8e189aa2099cb8299ac4a9ae27d1d4b0927b1d2b08c65951c30bdcbdbaeba648ce885b91a92a90a4cbdeae5c16c4caeac4bc48bba3567f31dd98cb70a09a0ca6335b2e1a7b56318b10b49f2400098f48e9a6e992b64,
  0x18f4abba424237da88cbdba19863be2c5ba93c4bc4fb90322be013a10cbdf03c0030377f6b9b8748eb8728f288d8e189aa2099cb8299ac4a9aeb0927b1d2b08c65bdc951c30a648cebdbaebb91885a90a92a4cbdeae5c16c4caeac4bc48bba27c,
  0x1951a69852abba64a60a199d9a68850982c5ba93c4bc4f821352be013abdf0080030397f7008c3e51c2569fd99d99b999a30a26988987b70a09a0ca6ba63a7b20d14687452827a87288d89a5c594731ca049389da9adb0993abe3009277951a67,
  0x1a2a35203d7f97f6a06835a19b90322be013a10cbdf03800303c7f8962180ac655c2cfa3259098d96f37196e32127a52914620c008a6ba7bc3ea0d51c256b9a9fd99d99b999a30a2691148730b95a957b0993a9f3954be49d8a229daa42a67ac2,
  0x1a98bb8a972d30369c27f2a6d45b99f7fb03d7f9a193567f3937871c4dbdcc308cec1ab91885a90a9227c7f4a4cbd2c5ebd4a50bba3527fc7f70387f8a60a6403d7f9b90352be0bdf00800313a7fb2d14599dd0669f94562c83557ee45b2dba4f,
  0x1907b4295b954bc39fcb869b59f1beba97bdec54c53c28c52a393537fe8a502788d10ab9b8eb8f289a8e1a2099cb8299ac4ab0993ac65a64a36bdc8ce8cdc30a90175a2331495195b9d9958c2ea929ee27c7f43527fcbb3be9a9da9cc60c63c50,
  0x131e1080060020088012f8901b1292a3497cca163567d4b57951bfb06daa38998989e49e39858947ffc0497baa2be9a8cc60c63c50aa1bc6aa01ba905c376dba533537fe8adbf0bc2c649bac6183d81bb3abecc1fb0ca93c4bc4fa3909f7ff1c3,
  0x1aa6a7caa511ca25a6293f919a6713c703b58a549ca8f095195b85aabf24516392f9d9958c275502a73557ccaa0c0abf1be2c01bd987ec35c52bbbb95a2a91f03734980301e41e26e10c7da42227700031e31aaa47ed211143ba5829821327323,
  0x1bc60a103735780680399e99d09f349a97bf4bd4a2a0a10375b880578f141538aa0834beca939a0bd4bb513aaa8c56934aa4a5fa27bf2a28912b8598e9afb841748af78f85245705686f31b1732469c016f5572ba45204f9632771c78e9863596,
  0x1bbbc3d0a103713a80854e830c0e912c59a26949aa082f834beca93c38bea00023e17216e06b03c1418076c209f36d93899c9da99a14153948daaaa1108394093c37caa9805aa8a549ca951abf9d9886b27aa0b3abecc01bd90a3a81be7c50aa1,
  0x12a713c703a5f3221d2bf2a28912b8598eb84a2693f91999e99db585b9993754b0524317024116f9385572bab019daa2214180792793e91493a9549ca9d809f37595195b85aabf9d79d9b80aee357806a67aa8aa0c0abf1be2c16c4c87ec35c52,
  0x193ab70be34c711ca25a2413a8089d7357806b578589519d995b95885a8dd859aeeaa0ab6bf1be2c0dbd9c35c52bbbb9584f0a180c02d42728a10c7da42227700032331e00980bc56934aa431b173246998163a27596aa6a7caa511ca25a62550,
  0x199f7f024717aa69a68b8bbc28e285d9c599e9baa2cc5c80c83dac2b3abf5c3c8c1c12bd4a4f84f31f80f18e830c46a6dbda82fbf100035b35732624403c03913b80dc5630fa7e80ba5fa28b853221d2bf2a27912c59b84a26b0998c988987914,
  0x1a71a00b7280c31f80faa083dac2b3abf5bd7af5b3dae1c49c38c4fb9584f8121432107ebba5a768ce934a5faa4c3d31e31a005811c5630fa7e80b86f830c4632680da6dbda8cea5f82fbf1c3d35b35731e24403c03913b810009c46a6d45fa6c,
  0x1813a91146a6b52827ac3ea7ba0da7686e51c256b9a934a64830abc811aa43141a5ac631b1b85842fc55c2cf912c59a309059daa67174a11b43908c37b8caa813b81084ba698528e28248cea68850a2ca5f8ad83cbf0bc2c644cca75a74a73a72,
  0x1172006911908c37b8c141813aa890e9068adb8bbf895b85cc649fc9bac61b6cbc981283dc0497baa2be9bf7bf6aaca84c63c50aaba5613a81453a17200694990e906b4295b954bc39fcb869b5b6cbc9812aa0bf1bdec54c53c28c5200016e141,
  0x1bf2a27a283191af912596332275415a95a4db00affafe959a2b4b80e655a2c634c7bb45705513a81490e90fb678adb8bbf895b85c97fc649fc9baa34c61b6cbc9812aa083dc0497baa2be9a9da9cbd1aafbcfc63aaeaada45be5aaba56816095,
  0x1000a29009277a634237daa5e1068454b510b49f10948a824247179007264
]

def certLeftp4 : ℕ := 0xc62c55c51c4dc39c47c44c12c32c31c2cc2ac1cc11bffbf3bedad4bd6beabe7be5be1bccba4bd9b4cbd8acabcdbcfbc4bc0b2fb74b13ae1b78b99ba9ba2b16b2fb97b4fb06b8db16b61ad4b6bb7cb72ad6b65accadfb0caeaadfb4ab2fb27ad4b4cab6b50b4db4bab6b3db2fb3bb32b2aaebacaae1b19af4af7b15ad3acab0ead2ac1b04ad3ae4af3ab6aeeae9ae7ab2ae2ad9ad8ad6ad3ad1acfacaac8ac3abfab9ab4a65a8ba87a88836a763e6a979b385d9c599e982a2fa7da9ea9aa47a45a992bb9d88d0a4f1ab0a198288c8248879bfa93a4d83887fa8ea8ea88838a8aa86a84a81a50871a578b7352824838a568e9a6e92c85c005a42a5ea1e8b7a31a4fa61008a3ea3fa58a567bca5281aa516fda4aa46a4497e7a8134133a39a1b0b227488aa40a3e3f53f8a0fa139ff7a18ec2558268b8a388179a68b98b784b8cd35783d9b634ea229bd92c9b58c18f09b731409f95432d1c38dd9a0a1c325a1a9de92787e9a0a18a1719f9cfa128ef778a0a1ac8298c3a018be8f09b79e99070fa9ce9e088c9588a38789c49f18c14570fc1ac8b89159ca13a9d587d92c9cf9b89c49ce87f9a08bf8b88b783152192575a9bc9ae9119b39548f09b99b789198281b8341aa0a931b41f0a22772759af95a9578b983582332d9a49a28bf7348e01dd88583887e87188a89e8a698097c92989097497288a96a89284193f87f92b8598878dd9568fc8c18a394493d9149398bf92f92692391f91790b9099039029008fd8438828f88f68838938918908ec8e582e8dd8e088888788687e88f8d68d48cb8d08568c88c68908368be88e8ba8368b88b48b18a589e89d89388288185e87a88f87687088988588283687b87986c86686486282081b84b85a85885685384c82484984784183b83582c82a82982381f8183b527f17b3b01431705b880400238e4c78024bf0a54478001793c83c23be0711b11771af7fd7530b80a67e77f120d7e96287e83c83be3bc3bb7877e33b73b53b03ab1b10a36287bb7870097e15ca00475300730f71f7db5c64c25c44c05b81777d72d83fe45b3ef4131782c57cf1437cc7c802f06b1ac7c42767c341310f71f1af5170707c000023f7bb7ba0a50007b67b13880067ae7ac7ab7aa2b27bb17b06f78773710f0e43954130003f601875f3e327d14379725303637f34e1cb3e50840fc0f12e137e35335728b1c11db0062dc06a48b78603023e0a177848a10938b1d43e830e1ad77e2ed1ae4c04b417303d01626101328b00238311a09e3b100106c1cb5bf4ba3664b409e2560d836506d24905506b1ba17a26a2741ba1a70033ba27d1c34545c34bb0a051c1a51a71a34bf5b34af7635b22b12d376314107014076374237a1113bd27975f0766b60070d70d634801c0a40082a410907003648a10636c0260391732410630472ed4ff00638737637536d35c3490707540980040034197497443b424973d00e00d00c73a0cc0cb0ca0c96f573613a0da34d2281fc31b2f724524324123f14037d1d417538a27b41c38832e2334201730b832d0710a072c0387265c65b323e44a7230d01ac1b000a3431f210715c15b15a15947207e5c41040d82560ce13421310f0072ad20e71c0a72471a53c92a82111ae45b21e21320836735e35537f23324a44200217738235b0432a67034215395c538923e20c1ad13a78606b0840a60b00ae2f731b32406d2ca2c76ea2f56fd17317116f47a6c21802791fc34d0da1f22a63434054040435273aa38b35209e00647a0702791c91c61d01ce2f831c32538900a0943d41bf09f1b41ac1aa08c08a30c31631530d3043033801a740620e03c3aa6f52af10b2ab2a92a70005ca1876f211a3762280a102c03002f28b18e18506518b06b06a2dd2dc11c3833423b63aa35d0a51a91ac0140080c30c20c10c033912a0073c05c63c82526ea06b00607b07a0790780dd0d11ad35039a0043d83d74584571a61a23e23e13e03e96e714303d03b75300016f33000238e17806e6e44264234244254223d96e34481ab6d10eb0df37a38c3714bb4b94af5b30a009f3b93b23a73947ba7521040fa10f0070f80e136635400344a3883ac3a12463de3dd10b2442432422411016d95d002a02728227900027418718017a2c340705800506317e17d05e05d2d42d32cb2ca1430081111270fc0f10e60d06c271e4cd4ba4ae0582bb2c435234c6db0053cd4497862aa2a66d510d45610900020a6d10051426c800129d38f3463c50033c73d13eb3aa09e6bb0093d36b610b10910741200024d3f84701413cc3cb12f71e6b503703a03c13f3d27526ad20f69f
def certRightp4 : ℕ := 0x954befbe8c4eb51bd1c2bc2c9814c2b16b3cb34b10c00aa7beead5ae1adfbcebe6bd5bc0bddb0cb78a95bd6bd5bd0bc5954bbe87db0cad4aeaaeabaa517ae5b99b95b50b2fb8e838b78af5b7fb7db7389e9b8aefb61af4ae1b2fb3bacaaeb893b4db4bb51acab4c8b8ad5b3cadfb33b2b887952ad3b1ab16af8ae4acbb13b0fb0c81b86baf9af7af482faefaeaae884bae31458a7ad7ad487cad087fac984dac02aeab59b3a8ca8aa978c180171f8349bd9548f092ca97a01a8ea9fa9ba48a46a4434e954982a7d27d108a88a5ea769d9a24890a94982a938be8b9a4ca88a8ba87a85a82a7da60823a4aa2f8b7a498b48e7a2d8f0a6513c9d8871836a36a578319a6108a5da59a3e14334f1a9a4f1af008817a47a45a4317721120f9a698148f527a415d1a3f20b211a3c4c2a1206d0044188369d2a398b8a378368b88b7a368218be95aa2e2bb83c9c59c48919549b958f48a97f38f353958a1e142a1b9d79bf8868908360002b357e878a139ff17797f91e9f51aa9f18b98789c45299064be9c427c8708878b987d9b89ce8829e91ad85a83d93b84d9db8299548789d09b99b79b58c19828b98be8359ca52374445251b9bb0958ad85c85d9ba9b88928368b88351ad48d3204240a498e41b41a95b9589a08b88b78219a59a38365d092735a8e084695296c88c95a8a737788a89d83897597396b85f89396596389092c85a95895788688588183694593e93a06a8a38f09000000a291890c90a90438686b0008fa8938f98f78858d08828818ed8e684d88788689e89d8dd87f8368d78d506c8388498c98c78c187f8bf88f8bb8908b94478b28a688988883889289189087b87988e87188a88683887e87c87a83086786586382e82f83585b85900085400284b00084820e83c81b82d82b2518240382103ac3e23d93a77e10a61fc16f7c432e3830097427fd7e127d7e37263c53c03947e77e87e11ac3d349348d07109f00830f3947877e33c53b93b23e20a53ac3a73a139a3943de3dd3c73d86fd17723e1062533e03cb7c010938737637536d36c00000555e23f06a20b7b124555b23f7b603710d42b45f0003230070057b63e03cb3e57b617730f7b174413b34d7ae7b61af1435d01701a932c4300a53c77363e23d83d70714c331924979773a20d10b34271f0001775170092dc5ca35235471f4814be4ba5624c65bd00000331f32617435b45f09f45242b5cb0a227c24614037a59375371e27d35436121137536c00600110741d10b3272565ca4c70a43bd03630d59121335c0a13493480033145c309f39413b09e34f55a31a31e58a34809e3bf2b358e27c3663673545270f80eb0e10df35434314071e45435713a76309e14245906d5c64c33bf00314346403c1ac1a91a74b441e10907003d1420a42ca13b3544c042500155600945b45003d13d16e4cc5c64c25c45bf5b809f06b48626a0002731751413b65d149810b1091074131a91a71a51a31ad2b20633484b45c55b938937d0094074064054041fc35600632400a27931c5965c72790841714927263421ac2a21792331f238e0a41af1ad3eb21127c0a15b200424524324123f03d3422284c14b531530f51d3d13cd3cc3cb5d05ca1730090070002aa2a61b02d33873833815c35bf5bd09f38a3952af06a00638638014144c34927b1716c222824020e20a13c00007017517117316f48048c48e00235503b17847a30f07b07a0790785c455d32137c5b84b53773495b324123f44d7523b138e35b0a10086ea2f500a27b27527727358459059238b27a17178727917527527727317316f48758f48b58b58948538258524323e13a3c90a56d54562442432422415d02471ab32609f38800310b10910742a32624313f24113d13b56245e35a4c64af3ba3b44bb0030071b010d45717517317116f4993951ae3c25ca71f00747b00217617517317116f37d3760074b53b010c17b06f10b1091a81a47bb78775371f1ab6bb6b63d23d13eb00649306c00017a07047a27b27527727927327f27c2af00732d1a51a34c24cc4c036635d3543423430033be3bc3b73ab00078632031f3221aa1a91a74bf4b90a01af09f3bb3b52af1b10a31a32ad2ab2a92a71a532c71e10710b42642400200532232031f55b24545614013b24324113f13d55e45a55c45852621035636035334f34d3433547525b24be4b814145345700034e0360002132b17ba2ac2a82b200410745845720c00913e1444640380374cd4ae3c80a462803b7533bd0a244724624914300400e00d00c00400310d00900510f00751700003d00103c2a400514500023f008534

def expandp4 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 2071 then sym :: acc else
      let shift := 12 * (sym - 2071)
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

def fp5 (x : Fin 4 → Bool) : Bool := (65224 : ℕ).testBit (tableIndex x)

def rowsp5 : List ℕ := [0, 2, 3, 5, 6, 8, 9, 10, 12, 15]

theorem rowBoundp5 : ∀ r ∈ rowsp5, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp5] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap5 : List (List ℕ) := enc2 4 4 (rowFun 4 fp5) rowsp5

def packedp5 : List ℕ := [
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

def certLeftp5 : ℕ := 0xb15b09afdaf5af2aebae9ab0a51ad5ad2ac0abea92a61a60aaca5fab3aa3a93aa4a42aa4aa5a72a54a73a8fa59a64a52a70a64a5ba50a50a4ea48a43a3ba3ca379cd8afa31a328a18bc92b96e8cc96ea12a088c59129ae8ce8c484b8349109e38ca850a0a9598d0a069d99628c090d84e95791282a8988848849ee8ab9fb8bb92a90b84d8be93293182a8649208ce91f90e8ca88d9d18398e79cd8c08829cb90c89a8c89309758cc93193088e88c88582a90d9ad99588298584097789b8af96491096291e88b8b991994688a89a94d94b93293584d93f8e69398608ba92b92a92986884885e92990b8a18af84e8828c69158bd8c98af88a88788982a8fb83490085d8348788688c58de8a18dc8818d78cd8c988384f89f8bf8ba88c82a89d86584f84e89389088d88b84f88888684e88488287f87a87787186b85885485284e83f5b20054dc3ab81d81c3bc0a341381a1ab0708150008138123ab78771f3af17b7533891ad47b1773bc3b53ab62827f17b44712631c3470a36282b27871aa7fd3bb3b63b53b03af62844a00854a1ad09f3763c909f27b00a7e92417e37df5b937d27d14317178714300046a13e4711430a13777d53885c44c100509e7d21aa1da00a1b332a3a523234c0bb08e3d11ad17845227b5a358645030a0531103b77cb7ca39e2273471787c70037c57c47c336c35a37e3470a43e37b30083b135209916f1723830037ae3837aa00319d35f07017a0a17a53de3c327337f0062683d51243bf20a0f81ab27e0063e710e4622b11634be45979e79d7980980ab00317835732e06f1d434d38b3867871457531ee3690c317337d27d1781747927901a93253843570c509838923e34631f0003213237827813bd0a23b177f0066287bb17b06f77e44a20d03412f14510e0f81243be5c409e2110e310477951f50900235505a13c0763690203c34f40091aa37b3b10a109f08e0b434c06c3a700337b00800416b1591582c329f19000018f18e76931d2f929337035e3cb3b939e41305d06a0013ca3b83a60033a12000e437713d31c32e13c3e242a1432404591092322437690b63c92e52731310fa3d93da3d03ac4232ed27d1780700692453173550393a50f075309f37124806d3b71060281682bc2bd0000be38909f00871e00525e11c1a627d1ad4320182922c229e28c31576413b17f0a545276043b0060a80990bc0bb2eb36435237600100233f28925223c2273ec3bf3ad4bf2e61ad1473eb00339d44e75d06d0e512611c1060f039d3d54b94b35b30a009f2681af0a541c78724914503b75300075c2523651ee1102b306b75900943d4754747580a144723c4580fa06b0aa0bd0ba0973c63b471641641040a4033fd4aa4ab4a84a944844244144b4551ad07000400337935506b43743643517806e75375202c02b02302010b00028c29144f41300074e00474d44317517674425e3ce73673210d00510f00730e4530071441431421413f342f3f843124813f71f05a04f06930a0363520460642f23162f803971a14123e14213d0372ec46f00546b43c46946e7523a14d74af4ae4b14b044c78670c20f709
def certRightp5 : ℕ := 0xb0bb0aaa48a1a52aeea8ea42a52ad6ad392cac2ac19ae9e3850ab0a6aaa4aa4aaca8f850946aa3892a94a52a8ea78a73a71a5d8bca5aa51a4f879a44a3ca3ea3ba37a3284e88288390b8bea238bea1ba13000a069a78bd9d98cd88a84e9c790e9628c98bc9d69f4a039ae9e38838c984b9959208dc8819cd86484e98f9008bc92b85e8bb8ba92b92a8e99cd8c59ae8c49109e38af8dc03893582a9d19cd9cc91e88584e9469769199328b98af88d84f8c89629ae9558848d293600009e85096591f8ca85088d92984d93188c84f8cd94c8cc93886094093e93a8bc84d8cc93293192f92d92c92a84e82a91e88b8a191c86091290d90c88b88688890b84d89f1438c88828794138d08c084b8348c08d88ce8ca88485088206a8bb88e84e89e86788b89a89489188e88c88a88988788582a88388006c87887286c85985585384f03639e14003d4031780a542a3f88120700000001798127537bb42f44c43540a7c344b2682723477444234163fd3f87c34434414c135507144844744c7c30001ac41c41641040a4033fd71e09f17f2b30a42274bf1762b327806b00923f0713b123c43b7c700675943b45524114024528c1763892733762683d513c0a11771ad31427a32255e4b35b637a48d47e5c40001aa05a00a14113f71f03745034e4b916f2750a15b237600027d0a447b09f2b248748148d47a1785ca07020c4b437d48100617625206b17338920b0702455890a11ab1782104c24ba5c738b16e3885c44c13c34594b52b338e1705ca4bb10d31b5230001073151aa23f17317575227d75235b45b34758338f38944244b43c34e58a48f00638331323e17603714324145a59258448f48138b27d35232143671e71e1a31a90000a43b70a517244843144c4421af75300842b32232c31a3143204ba3d03d100830f3191ad10d10b06c1264534c745f48641f5be1092442435905b817316f17117547f3705b700848c20a10620d21120f52851c31400224524300555c55000948b4855c35bd5b345514113f0364bf4b94b30a00a53544af59006a45845e35a4c63c276027d20b00437b00931831f5c300938a3563484c25c64c04b43be03d0001ad09f45900955b35703c5b74b275d1ad3865bc09f5bd4b810d21142352700432000017820e0000085c24be55a2b324771f10b00742441830f31b00300524100375334303b17616f17517317154a48648048c03806a03d39438237c3775d05be5b82b203723e3604cc09e0a171f14300234335435334d3474af4c03ca3b83a639e0035c54bf7323bc44144b43d43c43b4523885bf38358b4bb0000a14472462492452431430030a35b97874b509e17317516f1714bb4b55b23bb3b63b53b03af2ab2ad2a72a91b117b06f78775327d17810a00048d48100221310f00717a07017743010b10910d10700400800300571f74e74d51710c41327f00617847b3874be0391af00400043743643571f1aa1a91a71a51a34cd3c83ab62838100546413b14113d45231c35513d14144b45744c00113f00524014400500103b14113a13f14513d1410004ae2b02a92a72ad2ab7bb0002b2008534

def expandp5 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 2086 then sym :: acc else
      let shift := 12 * (sym - 2086)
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

def fp3 (x : Fin 5 → Bool) : Bool := (4294762688 : ℕ).testBit (tableIndex x)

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

def fp2 (x : Fin 6 → Bool) : Bool := (18422814306411266048 : ℕ).testBit (tableIndex x)

def permp2 : Fin 6 → Fin 6 := ![0, 1, 2, 5, 3, 4]

def permutedp2 (x : Fin 6 → Bool) : Bool := fp2 (x ∘ permp2)

theorem depp2 : ∃ x : Fin 6 → Bool,
    permutedp2 (Function.update x (Fin.last 5) (!x (Fin.last 5))) ≠ permutedp2 x :=
  ⟨wordInput 6, by decide +kernel⟩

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
    ⟨wordInput 6, wordInput 0, by decide +kernel⟩
  have reduced := gate_elim 5 permutedp2 true 6
    depp2 nonconstant rotated
  rw [eqp2_true] at reduced
  have := lowerp3 6 reduced
  omega

def fp6 (x : Fin 6 → Bool) : Bool := (18446739679431671808 : ℕ).testBit (tableIndex x)

def permp6 : Fin 6 → Fin 6 := ![0, 1, 2, 5, 3, 4]

def permutedp6 (x : Fin 6 → Bool) : Bool := fp6 (x ∘ permp6)

theorem depp6 : ∃ x : Fin 6 → Bool,
    permutedp6 (Function.update x (Fin.last 5) (!x (Fin.last 5))) ≠ permutedp6 x :=
  ⟨wordInput 6, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp6_true : (fun y : Fin 5 → Bool => permutedp6 (Fin.snoc y true)) = fp3 := by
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
    ⟨wordInput 6, wordInput 0, by decide +kernel⟩
  have reduced := gate_elim 5 permutedp6 true 6
    depp6 nonconstant rotated
  rw [eqp6_true] at reduced
  have := lowerp3 6 reduced
  omega

def fp1 (x : Fin 7 → Bool) : Bool := (340282020773077095847528565173410332672 : ℕ).testBit (tableIndex x)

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
    · exact ⟨wordInput 14, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 14, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 6 permutedp1 s depp1 nonconstant rotated
  cases b
  · rw [eqp1_false] at reduced
    have := lowerp2 k reduced
    omega
  · rw [eqp1_true] at reduced
    have := lowerp6 k reduced
    omega

def witness : Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [4, 9]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [11, 1]⟩, ⟨.and, [5, 12]⟩, ⟨.or, [10, 13]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [14, 15]⟩], 16⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fp1 10 := by
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [FanInTwo, witness]
  · decide +kernel
  · decide +kernel

end PEqualNP.Outside.V_meta_107763__k10

theorem PEqualNP.Outside.V_meta_107763__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282020773077095847528565173410332672 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282020773077095847528565173410332672 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_107763__k10.upper, PEqualNP.Outside.V_meta_107763__k10.lowerp1⟩
