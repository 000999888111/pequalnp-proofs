import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_108898__k10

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

def formulap4 : List (List ℕ) := enc2 4 3 (rowFun 4 fp4) rowsp4

def packedp4 : List ℕ := [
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

def certLeftp4 : ℕ := 0xcd799b00653bdf86af6e18c0193f21e05c857faf1e02c838ff17e2ec5989f19e31c0f8af0d618c4986ef7619bd982301601bf57e2f5df4bcf78ef15ad0044d49c4b93980125726426e1a8011c24e6a6c099b44ea260019a1554a86bd86d19c2cd36a9106eb98040740e603cdc88f0103340a825044708ee8cd188aa5501b310cba966b3f5ae4debda5b934000e69042fa018729982d858c4c2760ceb2161afc5184dc0184309684d0e20e0dc1692322baf4a6c820695e2c8e49c92000c0d06c915f2b5ccc80310820c410815fabfd79000642c8191a685c0b455f2ec601234038015f12287f8355eebcc1c488
def certRightp4 : ℕ := 0xcef99f00b9fc857fb0ce2cc0587c1a62fc5d7bef5de207590318605bdb80f1a632beb802f7619c4a1a2ff61ac3019b03de2bf77e6f6323bd779ef1b000cc0140028c4024081a8983283383426419a000658098b2e40662a48cd19179b0326e9b5c6b99002b581c0ff1fa33594a610d400c678d1196cb59aa724e0e79ce0074b6b7165939000735789b300724500937534660c9aa252ea4d32b91004b256286b000804040ff202d6daf83b20240db5362000a8c830021a7245c3beb0095ec1c86dbbeb440300026a4cc9892f2776b4cdc8838e714e5b865a8b315fcbebbe4e4e603639ed540200120f6b41d323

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

def fp5 (x : Fin 4 → Bool) : Bool := (64640 : ℕ).testBit (tableIndex x)

def rowsp5 : List ℕ := [0, 3, 5, 6, 7, 9, 10, 12, 15]

theorem rowBoundp5 : ∀ r ∈ rowsp5, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp5] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap5 : List (List ℕ) := enc2 4 3 (rowFun 4 fp5) rowsp5

def packedp5 : List ℕ := [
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

def certLeftp5 : ℕ := 0xda3b2f666cad91b1b61ec1d5fafb58eaed4ba7733692d41a7b4a674cd1a6340e6cd23a3b3ce78ceda1341e80ce59ef3be75ce59b72f667cbf8e302602c7790f2165bc8d7cb0860acab9531e5fac4795b08e0bc1382327e4cc6f83f06e08c9d79702e24c718731362ac838f31061fbc189b125fec057ab19e2bc538970ee1bc3385efee12bd57bf0d618c2d80309dfbc057e2f060ec1981efb605c07806fe5f8bef7b2f3de35a2e7a339db00020d21a3a393179aa93945200965c5c4cc994aa0958a22306980900e4cc98ad65a4b3165ac912a274ae2ff56ca201bc56b5a0eed6d7b19a0b0e10d300e96c00452550a90c51898a233ebd8b815ec8e281722d45a0559591389952e24a4921acb10a528c4f09d87e4ac9551da32462a4962abf0da4ee5f25b0db1293206953a1b435cbe001126240005520155a2a3000b5d4ba8c4f377ed680439600557aae55b1061fc3b
def certRightp5 : ℕ := 0xbe5b3b66e69d93b1f626c2d81aff5aeb0d4da934f6a1d23a7f3369cd3399f41680d25a3f44e83cefa16f9681cfd9f33c676ce79bb36668cc194302e03c4791315641c778e2f060cc1782726e05caf91b0860acab95303e4ebc784707609c9f9331e626be57831be43c858f71463ac7189f12e1dbf580483e30c5589b1261cc358630b602bf187b0de19c2f8570a5f60db84af960fc1b822ff2c9c09808335f9bd57b4e65e48922e13483b004985c9b9100e414eda8d89e1a14906712b1454cb924cc9955b2a43151422544953aa5d462884ce9a14d200b5ab2c3390555c00556ab600632d9d2a9548626280031a75ec0480700a00d542724dd1212d9f93f67dc979fd26b19a3145c728ad0fe9353f67e4fb92f8c2e662cc5571ab4541a7e4f311d5a39a5064cdcf0025ac9fa23ab38904c6ef8043364d89dcbe87e715692cc57ea8d5790200e0d8e7907072d5591939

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

def fp3 (x : Fin 5 → Bool) : Bool := (4292919296 : ℕ).testBit (tableIndex x)

def permp3 : Fin 5 → Fin 5 := ![4, 0, 1, 2, 3]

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

def fp6 (x : Fin 5 → Bool) : Bool := (4293574784 : ℕ).testBit (tableIndex x)

def permp6 : Fin 5 → Fin 5 := ![0, 4, 1, 2, 3]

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

def fp2 (x : Fin 6 → Bool) : Bool := (18446740263805157376 : ℕ).testBit (tableIndex x)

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
    · exact ⟨wordInput 14, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 7, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 5 permutedp2 s depp2 nonconstant rotated
  cases b
  · rw [eqp2_false] at reduced
    have := lowerp3 k reduced
    omega
  · rw [eqp2_true] at reduced
    have := lowerp6 k reduced
    omega

def fp10 (x : Fin 4 → Bool) : Bool := (64648 : ℕ).testBit (tableIndex x)

def rowsp10 : List ℕ := [0, 3, 5, 6, 9, 10, 12, 15]

theorem rowBoundp10 : ∀ r ∈ rowsp10, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp10] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap10 : List (List ℕ) := enc2 4 3 (rowFun 4 fp10) rowsp10

def packedp10 : List ℕ := [
  0x1bdd8f31de3ac700e5325ad4e600036de751c710039c952072d489c751e73549639068404198ff064d50d0e38bc6a347e03a06afe4d6b5a0718dcd0b550620014928dbc23f5fc00d1a400c6880c19e02c6680a196024005e0,
  0x1bf17dc04acabed94ef7deac7d79ef463d51a1b6d63fb21a728039c9218714851c751e735496390bc4042eb6d3b43fc2ab693a30ecf26377f23f5fc2ab15ea94532a113aa4c3ca8c0dee951839f44ee6d0f38d3f40ed65def,
  0x1bd57c71d60007269d46bfcc7b7fc02df1ca77faf7dfd57f7f118cbb464968af9374e20192dd7a4db6b1fdde797a8ce5aa409668ee60a3a9728da5ba350001b546bfcbf62d0cb8b332a2c8c98b17d457afd0032b37e403a5e,
  0x1c0f81b2a1ec00a57801959bf180efbdf6ca78f2f5e3ebfcfadff06dc057c16eabe2701ab008b53357ec5a19716665459193162001f5bfebf62d0cb8b332a2c8c98b17d457afd00959400cacdf900e97afc5f7bed94ef7de7,
  0x1530a5937038075005479c600e735496390a03f4269cb1f07147a9c91d23fc239010838e1b39c885e726139b76c26fdaf9b6bc6a794c2960740de0000e19582c118d105433c14b292d4cdcc733b32e020000074bd82b04e08,
  0x167463d9416266c61b1ea734de984cd0038060d71c8342020cc7f8321fa0c6f2612af696f088004b4d560110039801ce5a8d392a30810042021588285886073db41cec8471c821c520783a1a1d8c1b8e01bc00c000030629e,
  0x1c2a9d701e141a03380419380a00c67a79c075ed2d807c26578ca5fb19064c628cd03265c610d104032c0ebfd302cbcbbbf72f0cd4c03eb7fd8f5362664c866802c042b2968af8064b75e92f8d2c160a06881119e04065822,
  0x14da24b0f26711387532880c38a348c355805845c61f7c3718508b9340f16d0461a8b27fe279edc3386300deebd97a81ca640ce7cf22612bf380e2a920bfd7dd499aac86d696bad0594b2162a0139a4dc3500806b0193b0cc,
  0x1bef80321e21bc202081c084f233b05a77c07850680ca01065603c01c4187e332248c486dcf8a37362693998f4de6199d82766e0886560b4ee6500319380a344088cf020ca0b119917265c5c3f02c6008000058080ecd4608,
  0x1100990b7bf417a6580319580e344100cb03a64c62b35300664643fd3037e801c034da24b05609c10e6507e07c0d95108c60278a78e463780c730039cb51a725461c7516715453660a0d6c1de11c9191f1e624cab912fce45,
  0x1c07802fb86dc057c310902bc2014cbc0b208718039c52070d0ec1cb1c6724714223560030629339c7301ac0a36ad782090000990b0760d06e6de130ec20aa4af26000018314b265205784e6c09254a58dbc593fb09876390,
  0x11fe11c808416c26fdaf9b6c6f028e6c09199854113363178762da0672422533178c398830fe09c4d164fee258c485f034543e619b021fe7202013216f7fe331fb0c27e82f467a7a01258324647c7988f25649c758e068a7d,
  0x1c3d8830fe268c283f12c6242f150f9866c08842fee3cc499571d638c06e6049600bef90d36e21204340675e100a7320684120189d431c600e72474b5f36d09cdbe38bc6730e51c42084087e03a06ea5a062e01f80108284b,
  0x1172660031978177f7275ebc9b932fce00bee40e045ffc5392ef080800b03824100c4e11db09bfc3b16d03392112998bbb2e0323330a81365a5b9328807227f62c12a52d030828521fa134e58f838a3d5b39c885e7271bc0a,
  0x1ca193f256492778b2fc616bbd5ea332013f87e8fc1f639b8ac660ca06b8a8cb40f0084041d6426b46ab0760d06e726170fa20aa48e640d19e04194167c4d150f9e1e8c283f10608c4b951083981249b0c08d14fcff0643f1,
  0x181e334140cb04ece8c7e0a73c89328a20ca17ab01de93f6a94fcaa43eea8cfeaa6bef90eef20139b92c1ae2a8cd0407242235789a2a1f771a1d9309637e22e4cc006bf24db170902622149987d25e1ef0db9340f86b28a20,
  0x12c782b04e08c0f81b178005aeb4d6293700619e09c00c3d8770e46142316d044593ff95b1d5e34020e81b8698240132160ec4119a08101074d6a03650c9f92b26800bbc804e6e4b20c4108162a06b0453e8d000633d3d196,
  0x150c71542de3398728e403a1ff05c3090600990800104204401b6c1600c66c5d19917265c5c000c56fc60a8063362e8cc8b932e2e1f81634c00f0824116b501b2864fc95937265e340392c8103a06b8a8e6c1480666c5d3f0,
  0x119ebd466ae06db0587e62782e4141e10107472c719c91c4d68d542235789a2a1f739b051c6876c1a984b183782580df8c1520702328c1300400308e48c8f8f31de44c997df0000581d7ff1499426f7840419283001ef29c7,
  0x170ca3310c1c3297eb08e48c2e800041ff54e7dd519f95487ed529fd54d91ef52034d98eb0960abee00e09e07c870099d2d75a6b149b8080cf06e028d14f633d3c61401064e0ce1504ece8c7e0a73c8923394d54a75c68b0b,
  0x114787e3121b4e663dcd89a4de6180100000a5bb0ee1cc3c9944045b411164ffc61422cdc1132c02786b28c1b67609c654071a29f2018d03290601d9a86ab00afee3cc499571d19383384804960c220e4d3df7c321b7015f0,
  0x1c9d9571f20056d7a30003934f90d4613883e1f49962e12186b0d8005a0b209d13826c4c09706983c2149800525e1edc9a0726a2430d9330fb8930d5e9c317f833a1fc86b5d652c82744e09b06a73d0751246729aa9600b9f,
  0x1194020cac220107dd541f95527ed551fd5567fd5620155a80d365dfc609cf21939842020fbaa83f2aa4fdaaa3faaacffaac402ab501a6cbbf8c13993883f90d46420c5c1d499874ca9078988a025e27dcf41d26f07300e47,
  0x11404bc4fe078c485f033873d64d43a9330e9950f6deebd91388c650bd7935002b6be39301ca6427308546420bff782f1c240083f4311050b23fc2a9030bc4042eb733d0da4eb36d3be00155e0c4de4181dc2380e3453e614,
  0x1c637f118cbb464968af9374e20192dd7a4db6b2121398432f519a8c8417fe5aa409668ee60a3a9728da5ba3500109813b3a83632a114031a0652071938337e80496007708d55156c4182401c13ca587e36229c4b7defb131,
  0x1c5c1d499874ca9078988a025e27dcf41dbe37f835e36c6b8d319e32
]

def certLeftp10 : ℕ := 0x191b1de41c7f86716dedc47892f4de4c517af0be01bdd88af2de9c2d83f025f4be57a6f85ecbd57a2f35e4bc4b5968acb592b115fdad3e44d433cbe32400d009371fe481102494888fc9b94d2884f09992a4207f83700255a00065d7a4b69b4af85c0b675c00aa119a28c4d07643e858330694bec8dffa617fa99cf7cbe3320013006d4e20143606b0d41a5358003e09612a24e4728d12d26e7f440d33265b580d41c3f6
def certRightp10 : ℕ := 0x18932338cc81844345fdc497b6f55e832988af5619bfb88ef46170db84302df5be77c591dedbd77a4825e506c7bd2a2494888fd1ca6e7180140126b32802000192008a4a332d1596b2500aa4540a7d4ca97732e452d868272ff4018002bf6b4038ff1fadb01a2a50069c93726073ce68f90021a6ff5c3dad0db77c35a3400c010cda5aaf64d89a9332624bc9dbf670cb716b2d2588afe5f5df272010e79070000041d323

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

def fp9 (x : Fin 5 → Bool) : Bool := (4292919424 : ℕ).testBit (tableIndex x)

def permp9 : Fin 5 → Fin 5 := ![4, 0, 1, 2, 3]

def permutedp9 (x : Fin 5 → Bool) : Bool := fp9 (x ∘ permp9)

theorem depp9 : ∃ x : Fin 5 → Bool,
    permutedp9 (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ permutedp9 x :=
  ⟨wordInput 3, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp9_false : (fun y : Fin 4 → Bool => permutedp9 (Fin.snoc y false)) = fp4 := by
  funext y
  revert y
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp9_true : (fun y : Fin 4 → Bool => permutedp9 (Fin.snoc y true)) = fp10 := by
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
    · exact ⟨wordInput 3, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 4 permutedp9 s depp9 nonconstant rotated
  cases b
  · rw [eqp9_false] at reduced
    have := lowerp4 k reduced
    omega
  · rw [eqp9_true] at reduced
    have := lowerp10 k reduced
    omega

def fp8 (x : Fin 6 → Bool) : Bool := (18446740263805173760 : ℕ).testBit (tableIndex x)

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
theorem eqp8_true : (fun y : Fin 5 → Bool => permutedp8 (Fin.snoc y true)) = fp6 := by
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
    · exact ⟨wordInput 7, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 7, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 5 permutedp8 s depp8 nonconstant rotated
  cases b
  · rw [eqp8_false] at reduced
    have := lowerp9 k reduced
    omega
  · rw [eqp8_true] at reduced
    have := lowerp6 k reduced
    omega

def fp1 (x : Fin 7 → Bool) : Bool := (340282366920920030904775032972517572608 : ℕ).testBit (tableIndex x)

def permp1 : Fin 7 → Fin 7 := ![6, 0, 1, 2, 3, 4, 5]

def permutedp1 (x : Fin 7 → Bool) : Bool := fp1 (x ∘ permp1)

theorem depp1 : ∃ x : Fin 7 → Bool,
    permutedp1 (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ permutedp1 x :=
  ⟨wordInput 14, by decide +kernel⟩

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
    · exact ⟨wordInput 14, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 6 permutedp1 s depp1 nonconstant rotated
  cases b
  · rw [eqp1_false] at reduced
    have := lowerp2 k reduced
    omega
  · rw [eqp1_true] at reduced
    have := lowerp8 k reduced
    omega

def witness : Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [9, 2]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [4, 11]⟩, ⟨.or, [12, 1]⟩, ⟨.and, [10, 13]⟩, ⟨.or, [14, 5]⟩, ⟨.and, [8, 15]⟩], 16⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fp1 10 := by
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [FanInTwo, witness]
  · decide +kernel
  · decide +kernel

end PEqualNP.Outside.V_meta_108898__k10

theorem PEqualNP.Outside.V_meta_108898__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920920030904775032972517572608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920920030904775032972517572608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_108898__k10.upper, PEqualNP.Outside.V_meta_108898__k10.lowerp1⟩
