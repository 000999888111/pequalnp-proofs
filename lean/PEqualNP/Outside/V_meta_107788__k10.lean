import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_107788__k10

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

def fp4 (x : Fin 4 → Bool) : Bool := (51328 : ℕ).testBit (tableIndex x)

def rowsp4 : List ℕ := [0, 3, 6, 7, 10, 11, 13, 14, 15]

theorem rowBoundp4 : ∀ r ∈ rowsp4, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp4] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap4 : List (List ℕ) := enc2 4 4 (rowFun 4 fp4) rowsp4

def packedp4 : List ℕ := [
  0x124423e884b091f03420cf88c2b046b0005b23aa1ad0a56aa00588b13d45a13b459b0814145c03c88a6a2000558351885244242b07144b061426a32bdb05b04049b03b028860005583518858840396a215788320f15620d15520b154000212882,
  0x15168a58a400f10c00410f01010b00e10900d10700c0008a30092431698a25572b38a1000885248b0c23eb100058a0b0f89db0e89a899b0d8972b15561698968950392a989489389289189088f885b0c23e03c88e45c140d7013b45988d000342,
  0x1d73b178b7896de0000559531b128848a98a52476c303d88d03c40a8ac89423f40624540924340824140788f34230e1436c26a324540523f4028ab8a213f049b038a1b028868aa7533cd0372b92431700003518858848a98a82510048a724db11,
  0x123e6c68c48c3b1b45a13b459b0888d03c6bf8a25591715511632446c41458bf2a3b19b128bd8bc23e1428a52426c5040b1a8c289614140313f400550161b108c188e2476c38a8b092498c08bf2a3b19b128bd8bc24223e1428a52446c40058bb,
  0x13fc44703913a8893ff13d3fd14140223e6c61436c28ddd788d84bc35fd778d3b2435b8d1d76d75b1fd7430e8c68a55c06c70058b8b1d8b7b1c89613f401b098c55581705561690392d71414045641852426c51458bf2a3b19b128bd8bc1428a5,
  0x18e98e88dd8e78e68e53b932d1ad14414013a03d09f6cb8d23870a134b8e48cd8e38e28ca3612ed3482ad7bb3d846407444d0430003c13aa1ad8df03d8e18d235a0a13428e04ae0d03512c03422a4b294470390003b93aa1ad8df03d8de2a403c,
  0x106a1786cf09f8fc8fb8f68fa7873d20713238f40008f98f817016eb304916ce8f751a16f5191790998f68f58f48f38c88f28f18f088f8ef35017613f06b6cd6c2142d7088d8d88d3b246cb8e18deb2fd7ab2cb2b8ed8c68ec005143076d798ea,
  0x100606d320d7c00059438d276b37b304906d207e47a2f507042590237634227d1796d1901420de11786cf8ff8c888f8f927a24717613f06a27c6d052b27600a27541527952c273414172b334916ce16f519b32b3117151a88f8f98fd24717613f,
  0x148e0a107146390b1766d306f2f488f38d90790635835034e34232331c24713f27a6d46ce90a17109d9098fb06c9083234906d2b3a58b1b01796d15951cb27c6d006b6cdb3906f2f488f38d90790635835034e34227a24713f1766d3461905172,
  0x1b4eb4d8acb4c2451863592cab4b924b4a036b493516c68dc9238db922b27921b488d791f8d691eb2591db47b46d7fb43b428ca883b4124340124140023f3ffb40d7ed7d913b3d46006545d05e454050b3c00091090f90e0a190d13f6d5315b3b,
  0x18fb9328fa93192d00093090692fb301766d708017a92e07b17107916f07817307a0008f892d92c08eb53903b5292a92990517151a06d31627d1c29285921c117942458d1b727a6d432227242602110892702c10702ab51b50286925329188b4f,
  0x1d8189393f93e93d58d5248adb59276274272b5890d27a6db6d193b8ffb57273420de190237634293a92702c10702a109021b51b56b502863230a13290b38fb9398fa931b5593893700093639038a37630e9359341776d800690a17509fd80909,
  0x1b5f94300058db5e39038ab3717417206b8a527b6dd9262868b03291d394327a6db91b2754152771d02731ce8837873d2599326919d819384940b093d58d5243908adb59b5894290d1736dcd828bb8a08b7b17b5dde08a8b5c8ffb43b1f883b5b,
  0x1940b4106f2f4893d7d92d93d52439038a94b906b64b6317814290d1766dfd828bb8a08b7b17b5dde08a8b5c94a8ffb43b3ab62b1f883949b5bd8193f89393e94893d58d5243828adb5927ab5894290d1716de1c1947946945944b615981d3b60,
  0x1b6c8d391c953b43b428d1d7fb6bb418c7b6ab69b3e753952951910b6894e10e90d0a16e0d828bb8a08b7b17b5dde08a8b5c2771d02751a2b6759932694d4940ae48008116e8f76deb666dd1736dc93f8f58f0b656d7b43b328c78837873d2931,
  0x16e495d3fc8c713f3ff13d3fd88f94e03c23f6e3b71b1088e8c58a8b7089388f35f89988524695c23e6e295b3fd13b3fc23e6c694158c95a6d893b959931937b6fb6e1766df13f6d593a954b289238da922b6d8d89208a45cd379b2691f8d591e,
  0x117714296cb7b6e99262748b0b7a8af8acb7989296bb78b77b70b76d7435f35c35935635123e95c8a50376e8b753149679669659643beb7295e3576e718323e963188245186b74000329248240b732349623903269619600004953c4b7295e35d,
  0x1d7435f35c89994e03c8a5b852343903289629609610003c4b72977b84d82b8389a89914494e13c03c03935c6ea0058bbd73976b83b826e83576e735d6e4b8148e0a1b80b7f8b28b3d838b18ca8b08c994196f8c7b7c8f08f288f93691096e96d,
  0x109fb904628fc97fb8f16f45f92a000385351d8617a1760716eeb75316967966965b85b84b8d6e993b95907133ed8597bb7fb8ad83b89b88955956d8423f6e391197a88f93691032d90f94e09f90d92c6ed05613c6ea45bb866e81458bf9786e3,
  0x14970b716e006b3f17541817341517141390239338a17898b98a00a8ffb57b36b98d861796f18f709d8f4b97b96b95b659864250716ee98559a1deb945941cc06d31658c1ba983b819259238ddb93b929678e6d88d879669659023853572b3980,
  0x109f8fc933b9f8fb932909000b9eb3798eb710396ea89a35c89914494e8a913c6f5b710396eab9d13d4fd88f35f35c89927c17894e03c16f6f46ddb9cb9b98d94598a1796f18f4b97b32b95b9a902b5e98c90727cd8698bb7b6f31bdb99b8d32d,
  0x141448608c984172006ba99004916ce17109d2791bf8fbb99b8d6f798aba8b8bba7ba6b42970d8ab6bba48c7d89d7d99491214104aba3902b5e45338a99327c24824096d8f816e09f8a98a50706f86f3ba2ba1ba0902b5e98c90727c98bb7b6f7,
  0x1965b85d85bb0ba6d8bb89bae2498c08bf9786e3bad93691035c2b398094e96c8a51786f934a8e299d3482a837c2fb99c99b314bac106927018bab2618b18908b0998b4f8af14340a8ac8c596a89e96896989b924036b498dabaa98d382303273,
  0x1891d7499327c23e98096c0398a513d7010644602d3b7889a35d89988403770042027200ade18ffb57b989a19a0424273420de11786f9b90b85b81bb6ba6d8cb6abb5b1e99398094e96c8a5bb4bb3b8fbb20706f889289113c6f516f6f4bb1b90,
  0x1bbdbbc91ad8dbbbbba9a1bae1750b1944b9dd7d938994911939b195243902b327c23e9809a49a38a506d7030b0939b8d31bbb94910a74880950003908ef06e9a2bb3b8fbb20706f897c92397b967bb88ca96516f4fdbaebb7b409a191189296b,
  0x170313d70123f6e39a29549628aa961037700974ba8b8bbb4972ba7ba6b43b42d83bbfb6bb9db419a1d89d7d9129139119ac99398094e10e9ab90d27c7040408c288613d7018d98aa9aa03770099dbb437c2fa9a99a89a79459a2974bbe9a6bb6,
  0x1b3eb3d9ac9939b89b794e9b690d0707061fd9b59b19b48e20004813b0b7295e9b3bacbc19b294d10948810b49d92124717a9b18b28e28b19b09af8b08dbbc09434c33658c298d5c621e9a99ae9a738a6f3945985988b948f5992987ba0b659ad,
  0x1883b2db41bae913b3dd7d9ac32db6890e0a40081407072089bf9be9bd9bc34e2b2b3c9bb8878bb88645bb867009b3bc39459448f59a2b618f29549ba96206d6eb961960bb49b917942527c704974925b8bbc2ba6b43b7ed8ab6bb41b9dd7eb69,
  0x170bb3390392997fbcb981bcaba5bc7b2d90cb8fbae92a90245b4549938c60718a917670a2f590592d98e93a923bc9b48bc891db47d7fd879022b398006abc7bb39c397fb8fbb20707061776ed97c8dd97b4bcbc66e0bc56c78ecbc4b438e48cf,
  0x107090d17770d88a2d60372b8b848dd8fa8e606b6e98d18cf93b8ca956b88959955d8403b9c5951b1e46145499396d1771429a38a509f70c9c134309f3885b21f25d12493762f539533e93797a17670a8e4d7590245b4543858ed2b38c68a9071,
  0x1b6893c90d0a170e097bce48830e9ca8fa005274928b7a9c9b793519c888a2d68db8dc8d68d7b2470cbc56c78a48acbcd953b43241403bcc93bb2d8838abd8e956b88959955d84919d818eb9c713d064b3d9c69ac4614542b324424296d90e0a4,
  0x140424540523f402460066bccb051407078ecbc4b438d18cf883b2d917b41d7e912913911d7d9ac9cd9b89cc0a400814270f8f7de28f33519c888a2c4bccb051406e093a8db8d89208d68d391c8f58d08cc8f08f28ca9179cbbae995b3d93d910,
  0x123f40688f03c9ce96340a23f40624540924340824140714270f8ecbc4883914b41894bd2bd10009cd9b89cc0a40085247109ad32790c4940b14890969548fc962171de29a1961b9035c2d6356b862b88dd4bcbc670e17770d07170bbc56c7243,
  0x171b3ed9b210d3f310b3f01093ee71f9d79d19d69d53ed10d3f320a00891920f13810b01899991352326241f26100021020c10e9d431a7198a7257005bac9b2bd310d3f491300725b51c13200032b3149d19d040a2469cf409243408241407894,
  0x18e2961bd93482aabd890256555138232d9d99d806a03971e31107042548809abd717871c8f693890239539038598f35117206a17671dbb3bd6bd5bd471b00039539038598f17a176172b3017871c92e0b190ad8093990993200039098fb3706d,
  0x172141a8fcbdc9a1b6790ad8027d1b127b1afb3ab629dd9099329dc8fa8ffb3f90298f34f31b17606a07072090833e9db97a9da00039537c32d315b3017771f90833e9db97a9da17671d9a297c954bcb9a692197b962981bdb9b18e48d1ba5bda,
  0x19918f190298c94b34f31b06b72592c08fd8000031b92f17416ebe36fb27d425902d860701797230061790c799f173be2be1be072017771fd902a8890b78bdd71e8e8d859228e7bb0ba69bede3d879bc90256555134f32d9de90f1449a48a906a,
  0x19deb689e2be845117708f27b1af9329dc93d38231b2aebe714206d72772106b725983be6922982be59bed91b209bc99c8b590234f32d3299de90f1449a48a924772600a27d1b127b1afb62949be3179723985b9793f984071323b32992987b9a,
  0x19502461ad9e706a03c17672b004bf0000bef9e43fd13c95d3fc8c714340614140213f3ff88f03c9e3bee1790c799f1730c2bd6bd5bd472724772606b7259228e8bedbec9be8e7bebbeabe93548e4d918cbd879ce8c7b7c9129bc93d32d32931d,
  0x106a03c24672d6e28d9d939aa4ca9e99e8bc6355970d8a996b2d3827278c999dbf1b3d37c2fa93d48134e31b95024694f9e206d72cbb31730c2bd6bd5bd42fbd906e2d8599b17942497bb7fb8ad92bf29c4b2dbf1bc7d7eb3d93d34e32b31d315,
  0x1b1cbdd2b39ed24672dd92d75bf3b7c9ce91293d34e32b31d9de30eb689e206a72f6aeb81bb6ba69ec9eb1adb0d0379ea9c134309f35b5b21f25c12123762f5385311bd472c9374880989da17672bd7abd991193d34e32b31d9de30e2b39b89e7,
  0x1005bf78b7b739f113b731894b2b35c348329898037733403b04400b2b89813a9f16e68a2b4b9f0460063bc0bf634832924803713b73195b048d73b1c8b7bdd2b38b59edbf634e9ef8848a92477300029319db9379dabf5176709bf49ee9eab1d,
  0x131590f95e17773796316c8c596a924968969036b49894bf989289188f9f28bd9ef03c13d736178b792446ad96b13c733bdd734247730b288d9b268d4bcd8cdb20d94bf188f34e9ef1ad03c0a17351865652d72446afbf688524824623e039734,
  0x1983973bfdbc29824c49f99f8bc6735bf1be88ec9f78a49e48b351712e9f653014c31a7199f531c26b9f4524710d9232c2988cbbfcbaeb418c7b7cbfbbfa95020c94f9350a49d47382f999b92198d9b127d705bdab6a8e2957b6e9589da902349,
  0x174103610a9fe03510703410d0379fd9fc0089d69f4c05009293524268c04c0396fc02c019958f2b95c003938ef9fa177003bff082bfe94599b179424bf2177737d906e224716c5572b3b8272e13d7368f4b97b95b6572f32a28f532151974925,
  0x15c121238594c9ad3159239ffde4d96c0948f4882b3a00a060a47430f6c081a71021a90f8b7f4c3365be9367d95a01a008df9ff46cc0637f0a134c5cf2365b81f42a600b9708cd2ad4452ab4442a94432b14472b53ddb2d1ae4538c99022ae2b2,
  0x174a0d41a20071a90f8a098d48d60003be3b0c11a1aa19102971be93544ba0e10003c13b68dfa189ad30d06b2ee3850f3c10de58e43b1a0fa0e3d9a0d88c00058d47a3b93aac0c1b0a00a060a5744a0a0e11a90f8a091a30d48d58d68d4b2435b,
  0x1a25a24a23a22a21c13a1fa1ea1d744071463c1258c1bad9ad99a1c8c7d9897f940bd990b9379c6bb552b35131c31430e2b32b0c0ca0093510600317774b17e9698958969f188eb1013b49d2471728c58a8bf1b7094089393d89988531c10b03c,
  0x137792fa06c1a425bd7902070a2e7412b37108c80a546b9129ac32d2b0b639d1c19425bd707147090203d17974f005143044a2dd799c7b088e903c74aa2cba9c1832527942902710a9fe021b563230a148f743c17c16de68faa0590c1a3a27a26,
  0x1c20b41bd1c1f90bc00a332b02aea0cc1e070a3217775d005143044a2dd799c7b088e989aa3131414403d75c97d2ee06d33993797ac1aa2ea17c1d071473a16de5c1c8cdc1bd879028edc0ca00a300c3174a2fbe2be1499339b8d2ee92d000394,
  0x1c2a89c89d5642d435c733bdd6af88e2471728c58a823fa3bc29a3959a332497c28328284a3742c02a10674bc17c16bc9941c1558c30ec148faa05bffa04c27becd9dbeac25c24de4a30a1cd9cc22c19179a35741bd9953b43c21b42a34d94883,
  0x193e143c29a3cc17947c32da0945a39c129419888f48f59928f0c318f29ba98e17775dde6c08c27becd9dbea9c4923a199ffc24de4a30a1cd9cc22c19179a35c30b3f953c21c2fb9d883882d9fc2dbd1000a332b02aec0cc2c07075ed9e89f8a0,
  0x1b822a755116493eb579cea41348087a40a3fb38177085175084c38c37a3e07075e921c36c08c2797cd9dda2c24da1d76a30d9cc22c192b2741bae953c21c2fb9d883882d9fc2dbd1000c35c0cc2c2b075f889049887c34b0288645bb862b9c33,
  0x1a4ba4aa493ea5b81fb9ac32d31c2b12ae2aca48a479d1349762088a3f9331770978f548831090a4812ffb5448730800038438337d34931c17a071761007a09c3b9aa972bcaa180a134c970d8ada4a309025b98edc0ca461ac760da3c394652e8,
  0x14b50da9129ac34832db639d11ad7632eec3f33993797ac1a179a4f7613822073761f139524a3852135be20634e0e55b26aa37c1fc5d12475c1210a4ec3ea11a0da4d0a44411ac7608a48e48cfc3d9531af4478ca8832b2c30b3f919c3c20fa4c,
  0x1886b02b822b9c332466e234f20635721c23fa3bc29c229bea29c08358226a36c42c41d9dbeac259ffa18a301ad763c211af447349762bc4883bd12b075fde4da4c2fb9dc20b4120ba51c40c352aaa0bc2c2ac76434f8cd0a44418cab2c2b0757,
  0x13555be2015b91f609f36d1af4445c92222aa765b2fb22da4a34c43b5bda5c352a8c2c2a67661f75b81fb2b0757a52c44de50a49c136709f35b1af4455c62185c120d2ac764da6da4a34c43b5bda5c35a0bc2c2aa765005a3d88713f049b1d976,
  0x18cdc4ab20c49c20b41c2dc48a00a55008769296b5029800729a000535431008a547412b32082af4467873eb3820e7a161ad43ca15c47c46a4da10c0637f5cf2365bf1ff0a134c5b81f4baf8cec45b2dc091aaa531fb2b0757a52c44de50a49c1,
  0x148708e31b266a5800038c383177a0600910b76d01d10a9fe01c10701b000935a5730cb8d31248809848f0a032327842602331c26e42101e00038b384177a0600910d76aa5612d20f12e21112f5166be30e75a2ad4452ab4442a9443a16de58e4,
  0x1a4f473c1da17c52c47c464c2c51a4da1088cde7c50d89b1f940da51aaa551ac7703fe9988c1ba3c4f247164c4e4522afa5ca5bc4dd8ec4c88fa5a34f34931403c76fc4bd799c74652e84552bb000a5a884a590aa49131e324280b8d300429027,
  0x102141e0171089d502f42e29232b0bc3611e759d33a3481a75842fc4973303511ba58d30d3591cc59531fb8d2f748108531525d9e410d76a10b76d39311f38d10937c0dc38a0fd3850f33820e74cb3864c5374a5f00876993bb6fb6e959c1a179,
  0x195b03a13b039c4f44629da5cc4d9ce3420cfa4eda7c551ac770a11c54c1cbbfc53b2cb9d94071f9d79cca6019556819124648823e4598c2c3445b2c989e45c2d114346e03c76f34e1b03561c259231758a30548f0a048708e32327831b266426,
  0x127710902b42c289b7ac5ab7993a97cb28bf59a6a67b26bf4a669ee9eaa65bafda8b44882b2d8ab919baebf38ebc59c2d9ce9118e08e3bfa45b454a5a8bc32cc58a6410a0a4a631ad7730029db06b336a629dac5700039537c32c31506e009a61,
  0x1bada5a348c5c9e70091ac776084174a6945fb675851a7a1c97e179087c388f692aa3e8c807077488f39590798f3503482b01ac17677530a9c99baa1c98ea2e8f6b3188f90798f3502b01ac98b7748f7de28f58f3b9a9cbda901410c9d5020426,
  0x1b448ac9ceb70882b2da6cc6223f191940c61b3fa6b3492a6c2da60911464074bccb0544d043000360a6a2401aaa64a6314177733b59d1e68fa93b06b336959a62c60c5fc57176775de6c08c5e2b124797c972bdbda2923a189ffd8bdaada4b87,
  0x13492a6c6424340146407345d05eb3c44d04244703b13e8c47779f1dacd99c4cb70882b2db5bd89c2d911a60000a5aa6da64a6313a7788f7de28f58f3b9a9cbda901310a77393a97c921b489a6a6791db47a669ee8e09ea8e31ac776a65c63dab,
  0x194d48008116e8f751a9848f5c128f393f991b9a9cbda9013a6ec67c66b4eb4a45405010701610902b41e26542c289b4f9a2c5a92493a92597c8dc8dabf59a6954b4da678d78d5bf4a665cd3799ee9ea8e0b4c8e31ac776a65c63c65a6b3592ca,
  0x191cc679eec66a709eaa658e4d83d99c6abbabd9145046c699118e0c688e3912b1144d36035e35034232c31cc58142a640a40371ad77a00aba2c128f3ba1ba09ba98a98e931b3293892d9023953933908f994b90635031c8f877900a2751a2b67,
  0x1de49cec6d882a07c0bc6cc61b3fc2da60bb5360a6a9cca6313c77b2f1b3b47a07da6290b176779925b4db4c3592cb5611803252814280251069fe02b9545cd37910b013a7342c289a72c5a9f093abec97c8dcc6bb6d920a66a71a678d7bc8b6c,
  0x1db0dafd87bada5aa6d8f8a7477c006179090c38d7cb52a3e929070774c75164a5b348776de8c71c27c709a6bb0c26c6f923a199ff1ad77ac64447039a65c63b4ec65c62241192a6b35f2dcb4a34f2af46407146306ab29453047bc013a778c6e,
  0x18e09cb920bc8b251ac746b47b2477cc76b7dd998c7db224515c23f159c679408c9b32c7ac66a60a6f911a7092db1145b453a5a31cc581aaa7503700917877da2f083d7ca3e92990598edb1928c149c9c79a1c9ffc78c77a36c709a6bc2bdbc76,
  0x145da5a34232cc581aa93503717977e08b94548730217341658a1ac27600a98598a992983a71c6835f2dd56718e32b29342e03016f4fd108927013a73a729f0c7c77bb0914304b1070168f5c128f393f41e265b9ab4f9a6924a66931c6bb278d8,
  0x1d849199fca60911c00488a5a32cc581aac7e0371ac77f26631a16ba5810a72a41925d5562b031476f34e090348775b52de6c799ffc71c77a36c709a6bb0bdbc7d9c4a18a650a1343de78825b21f2db2b5ba400707583766d98c9c69911a60000,
  0x1959a6290b955956b6f17677d17977ec67c66a65b4ec63c65c62a6bb4ac64892c8145c05d96bc8089144703a13c77b8cfb2dc6d882d84b5ba60911da5a6a9cca633607809ad30ec7f9a59c99c493ba19959a18a628eed76a65a07c0bbfcc60c5f,
  0x18faa05928c719a6bb09a5c25c77a364bc781a18de79c9db293bb6eb6fb6ac8295947a07d9119fca60a62a70b11350a6da760097822f18fac7f920a6691cb2435a00058c47b3b93aa2b38dfa064bc7819ad30ec7fa66b2435a8e01ac77f9c993b,
  0x188f35935635088531403678a2bbb298c2c349768aab9d9ce88f35635013e03603c789b4903d2adb3c44d042000885b06a7b12dc8620f12e21112f21313020b12c000a7a3f4c8620f3f52113f691993d20a008c8530e90bdb3418a77772921c36,
  0x19dd909de6a3ca05b99983c78923982bc2a189ffd9adaada49189e4a7d911c0052c52335096ea7c177bef0a49770081aa78c4058ab244009b709f1c8724223e14213e13a03c13c78b05d998143044ba34522b6a2d45d2d2b0803c789a7b8c7893,
  0x19c98eebbf93b8ca918959d84b6eb889139e4bb552c5232b3a7c177befa74a8135078d178b792446ad96b13c78bbf196a03d2d289e24718e89f96989ba8089c03678aa3959a332c8cc8ba2c9b2ba9999c18c8aa7f9caa7ea2bc89a2ac889dc932,
  0x18cdc50bd989491197a9dab1951c44d35c34232d96e244b07c8f17709f0378a531578f8d237ea190a538fbaf8d08cd4cc1214cb116b2d1a20077bb3d91ab0d9a090003151b0c8fa841fd9b137c2fac8e9da314a838a727aa821aa78c8fac7fc8d,
  0x196a969a2cba98fac18bffa7f9caa7e31578fc6435d2d3ba8c90be5d8c93bd848c5894959b6eb88911968b1952c51c46044d4464193519cdb079fac8f1779ab8a503779096316596a9f0969a2aa2c94d9919ba9db07133e921bed9b1beba84b2f,
  0x1b82790461064ba8c90bbdc91de4db28929e393bd8403d2c0917959b6eb8891196bc8089044703ab1952c51c4193519cd9faa7c1770a49ab8a513d792b753169ff8fa1ab104bffa7f00059352c4c5c0798c9939fac111778dfa06003791963180,
  0x1c97bb98f5c96c95a04ba8c94ba7c93db4c50bae894893bad495a313293259de96ec8f13c95e03623e79406145d2d214295d45903c88a2a9145046c4f00035934832523e13cb0644d7939ad2fb06b2f9921c929da314a838a77919669b4bb79af,
  0x1be6ba7c93ba5c45b208c7bb58be52341935196e9fac8f17713c09fb7b7964061428c440213f3ff9c78e98c703c72988f35113c23f795a870e01ab110997c9b996a869bf3903269bd960c9abd8c99b738a19f18aac982ad887be344d793a2e988,
  0x19569c69119e400053152c52351c2b320c1a8177befa74a811ac79927a9caa82a7ec9e31578ea0900052c4c54191b0c8f1a28a54b4798a3a2c01426ae4549c879423f795c9dc9cb80a849da8b331a262314a838a773ca39c02a2c9928f1991983,
  0x1a7b8aa897143c29a3959a332497c28ca1999c8ac89a2b9329dca3c922b999be923a29a2c9ffa05ba91ab104c18a7f9caa7ea2ac889dd909b8d79637dca079813d79235078d983c78b93bbda18a54de48c7c9fdb293b940b41d849fc959b6f955,
  0x1009892247180b77a89b76ca28d9b844b579ab8d31bbbebbddb5bbf93b8cac18c5f959c60d84d8ea7fbf1bad52c3512b39fa1ad17709f9a300379c005888d73886b83bf6348884a882fb9b4921a529b10003b0b729774b579a005a3d887976886,
  0x17a021114d5312860009359d4a8c3948ca3aa3468c9ca68c8ca5ca40094711aa771ca32aea557a228542c02a9b2bd3c8620f14c919531286913c482109359d43287a00b18fc9a29389390008efb3717016e06d39079f4461ae4532aec30902a8a,
  0x1a92a918eca901ac7a7c9c9c4d88db9de9a54c43db6a8cc2dc0ea60517ca8a75a8fa8e9d41aa7a8353a29996a053826f6a049239729ffd953b637c2b31b0a46a85b378df9771ac7a7003a8d09f377ca6ca70005cd3c43aa32930e0a20a01ab7a6,
  0x1c0bcb0a8ab6ab31ca5ca4a8c517ca810ea8fa8e9d47aa082909caf9219a69259b19a59819449c4939a8d954ca65cd7a61aa7a88d1ba5b44de9caecada8ccacca810ea8fa8e9d41767a972fbe8cab32a28f31a26253215052213731c26b20c738,
  0x120ea182ae7668eed76bcea07c4ab2dcb2ca98838c820f3f2b5bcb1c485c92a820cc2c10b7ab261c89a5893210a72a922a939bec88a29909a05921a041ad79a9b19729c4a07a601ab7a6a8693b390327956958c5fb809591767a9c0eb7e8ceb44,
  0x153014ccb552213820ea5613251d257c881767a7970db0909a07c0bcb0dbab31b5b9e4cb1c4837c2101aaa85bef09fa8ea321ac7b020e2ae7acbce0005c12a8c2c5247af766a538c9cb3913bce0002ae2a8c2c5247ac003a1909f35b1ad4405c1,
  0x1c5e9212a91f5bc2ba6c919b1db5d76de9c49b70c9fb5ba609d6c2d30f24d517ca89cca96a8ea3210a7b52b28da4bba95a946f6bb1965bb796b891998d73b830003be3b637c35c90fb378849770397b400a8ffcb6959b982742720701777b1799,
  0x13f110a7b59b19819c48ee8cdb2db2c9ca940ca40057aaa600004b5935a979341aa7b63efc86108004c0510702fc04c03cb9cb88ac892b77a89a80b76bdd7b48dcdbb79f1777b1bf1d938ec27d79a1ac7b0b679f45247afb9f2751a29099dd925,
  0x14b417810ea8f06d0081ab7b9268cb28839d6995994b5530f24dc05009293c04c03ca332b32531d9faa9a004bd3c8610702fc059f4c03c04524268a99cbab7fbcaa8dca61aa7b6b507aad8dd75caed9f913ca3935a979344b57b77ab2a91f520d,
  0x19e431a262a928ec9d2522137a5420c738a90a91882cc4cc3c3c9fcbd2a8cca394f9350a406a9d47ba303948922caf9be1770b3944cc2939cc1954a5896210a72aca7a93cc0cbfcbe925cbdb7fbe5bcaa8d970db4b21dbcca68c8db6cbba9bca3,
  0x1b039becc78869bc8aac9aa9cb81925bfdb7fbe5cc6db4cc5dbdb1fbf189388f3481ad9ab06d03c2467bd3fe8c1b78b77b70bf1b7688f35f89924603ca9c88a2aa0372dd99c56718e89a34832a3158a92477bb28f32b72fbe853215031c26b9f7,
  0x1a8106a7c125751c1329e49d271f9d731493500320d7c00049d29d310702f20c7b8c03c85919cb9cb89d6a6f969a800009f2a3131d24790ea320377bf0059a89a9caf17741f98d9442791d12731ce939599328b3ab629549dc96292227d6eb961,
  0x19a89a9caf17779c944cb59399f595420d7c0962a7227d6eb961b038a1cc7886b827bf31c269b507ba2467bd9f49ce8d9a92d93a918eca90c441ab7b9c78cc9972bbdbbccc81afa1d34fa094b57b7970db4c45de9a54deaa579fcbfba7a9fda8f,
  0x1cc6d8acbcb6a9f68c8b9d9f5b5bca4c48ccc274ccb1ab90ecca2107c62ad44d79303cb710009f2a3132523e88403a03813c7c50cd88c8ccb20cb39131aa77100030e10ea9d0069888f48f5c318f2ba8c90be59ec9eb2b3b3717006b09f7c3005,
  0x11abdbf1427c82c389603d45a8b696b00055f35624003a13d7c79752a803d45ac7c7c523f167a2a585aa0ca00d999c9f79e40392b3a2bc97350a9f9a01af9499229bec2acc29ed8b531a719a8cba28b193fccea9accda99925a82cbd982bc2c8d,
  0x18ea8e903cb718b613d7c7a3cc97941cd527c6f3c2a8b5947bb14c20fa8b48b2b43cb22107c6cc0b94cd4a9a991cd3a99983a8292594a9aeda0cbd97bcd2971cd15c09f8aafaaeaadaacaabaaaaa9a35aa8aa7aa6aa58bfaa4aa3aa2aa19d7ccb,
  0x1c41c42b1fcdd88f5cf5c15b8584cdc2742721ac17803d27c7cb076142da39c78ea8e9cd5941000dc132d14413c03d27d7ca4522b124727d1e61ad6cc3612ed03c7114640761427c8ab1cda8e4dc0a54cd9cd8b5bcd7a9bca3ccbdbfcd6da39c7,
  0x1db0c7bdc28928c8917b41a7d96b891a6fa60ce1ce0ccb1aa13d10e95e90d1ac7cd2c0c8094113c7ca27c7cb94dc9cba2a2893fab1ccea05cd3cdfdc4cd2dc3dabdb9dc2b1f1ad6cc88f4818ed2741aa1780a495e03d7cc75c3491fbbc198d8ff,
  0x1cd1c93ba5a548cacd8dbab41a608c891796b9d6c2dcd6a7dca3ccb17613d935ccf27d7ce14321071952b274b4f8b1924a9aa2bcb9cb88af949969a80968922896b7a9be0392c4ce2c97a29941a3cccea058f0947a04ba8c5e923cd2dc39ff970,
  0x1a8cce6943ce5ce498d27d7ce984ce393fcceb9c8f0a04ba894a9aeb9bbc3c5ecd2cd18e6c91d91dafcc5dbdcb3b41cb1cd6000ccbdbf13d7cf27acb9cb59699f59ca8962119bb7380392c4a92a91a909b91ac7cda2c99103d7cc9259aeda09a6,
  0x17d188a6ea89735d232c41358226c42cdd1ad7382af230a8cce6ce4ce594398da8a8ff9ce9a88c8b9d940b41cb1985b940005cf5cc5c95c159bcdb27420c1aa17817113c93590d27c7d0927018bf041f261a9331b1afbc1c32de81ad7382af230,
  0x1b9c8f0ba89aeb9bda0c90cd19a5de4d96cb4dc5deac69ca3247dbf20c7d2005887a7b886c17c32bc9a3dc15897976941c14a2ca39a3c8f0a05991992947cc9925cdf923a18bbc981cd29ff964cccc073b63b096e1b0a46b0d8df95e03a0391ac,
  0x1d92ce7bfccc4cc3c3cb9dc69912ca3ce0ce8a75cca1ad7d4bac8b19b20037c0bd3918a72a6f8a1000356348ce810eab20397d32089bf9be9bd9bc34e7889bb887a3d8869769b39b91ac7d18aa897941a2ca3927c7d0c987cccd613d7cfce3cce,
  0x1005b0f8a0b0eb5dc987ca13d7d5a548828c79199419fca2ca7da6f03bab3dc135f34827dce89d10387d6716cb8a72a809f089603d2c0c8089389089aa31ce810e03800813d7d51659f0cab890cb8a89a80bdd7d39b99749a69ce9729a59b38ec,
  0x1a099aa99d9b59b43487d71ad7d4c3b972cebcead8aa9dd9cca9c3ca6fa7da7a964cccce8a75cca27d7d88a77c0a7ea728a10387d6a39ab1ccecd3ba8cdeba7ce9d8c418011ca99b28c8c859189d29d3a7d9d6a6fce1ce0ce81ac9b6a9e3487d7,
  0x191293d4cb4c54bd34832d31530e2468f81711420a41ad7da041b1aa89bdd2aa9ce8d98ec1ac78e9aa99d9b599b99ccabce498d27d7d820c7d2b94cceccd9ae94ada0c27c90ab0dc3d91dafcc5dbdce7deac69ca3dbfcec11a32b716c9e31578e,
  0x1b9c1790878aa7533ccc8e913b9bda003bab337c3483152461ab17190ea9694203600803c7dc2620048a728bca19d25221379d391300726400032b31a935a567db0059a89a927d1a799bbf2b03a918868c98aa1ab0d9b1fa9c8934b50dad938ec,
  0x1315dbf1427de7caa438eacd5000dc132d27d144ab6debceda3c947bb14c20fa8b291a2107190048a7ab47db31b0e4baa9bf9bdc9ac97941cceccda99925cba9a6a1cb93bbdbdb2b1232970db0ce38ca8a2b03ca9cc78a18869e3dc61ad0dab41,
  0x19a71ad6cc8a388f5c1dc18ed1781711420a403d7e045d03c711c87cf17dca9cab6941a2ca3993b1aa45127b1a6cf02af1f99b1b94ab1a84ccecd39ae1ad7da94acefdc4ab0cd2971dc3de3db2ce7a2edbdcd8b1fb417533ccc2dcec893ca3348,
  0x1cf232ea7159b1db4cb11a32bab47c09ca9ba0057a59db329110921cbb1aa7468d7b6cb243885d12473612edc819989a9ce594398d94a9aebb94880949c7a188e9c858e4d83b22c429d69a6db29a8cddba4ca9b8727d7dd994b1fb55009253b94,
  0x199da9dd9838a3149b58a410b49eca99669b4b41cf18c8bb79af913a7d96b890a7a964481cf41ac93595e03900813d7e29cf186b748925652d713c6ea35d232cf3358226c41c42cf1b70bf99a8cdd88f5cf5cc5c95c12461ac17817103c27c7e1,
  0x1cf5a2ea9a988ba28f593f07133e4983369d0c96c95cd3a99ba8a82cbdbb0ba7c8db8ab7edb08cadbd23fa3b7dfdc6b5b9d6a9b00725b0002461ab13c93595e03c0390083147e3004bf0cf5cbfa99cbacbb972ba61aa7429aaceab7dbbf5c621e,
  0x1b9c03d7e0b9bcf1ab1ccecd3da0ba8cdeab0ba7dc8d76db2cb4dc5deac2dcecca3dbfcf6debceda3c947946ab01770b3b6196027c9a01afb62bb1bd8b73949be34c20fa9228b29be91acc29f1883cc195413b49d20f3f2a58962a6eca7bf0a8c,
  0x12f999b92198d9b127d705ba2c8e3487de93fcce3147e38f09ae9a7ba88aa9a6ab0ba703772e9a5d929ce8ca8eca2edbdce7deacf6cec9fca9b517cf713c935ccf1ab7e51fd9b59b19b4c8e3487de3147e31aa7d113d7e2cf3c97350a9f7e1ce3,
  0x17e8cfbcfa9f68b19f5cbf3157e6943ce4ce5cceccdbe6bf2982be59ce9f4d8d8eca92a90a91cf9ca9cd88c8b419129d6c2dcf6ceca60ca3dbf1aa7e77de8d99aa99d9b59a7ab0d929ce8ca8eccb4dc5c43db6cf6cf83e499bca327bdbf3157e6,
  0x1cd8ca9b41b1fcfdbd2ca334895fa76cca2467e9004bf0cf5cbfbc1cf098d9b127d7058e29af10b49ec7c7e5cf39ceb8b9748eccf6a98cbe1aa7e7cecba2ba1ba09aecefbe6ab0972ba7c8dcc6ba5bdacb4b6acfccd9c9fdb6c2dca3935ccf176,
  0x12467e99ce9b38ecd92ce78cacd8ca9b41b1fcfd9da9c6912ca331527da76cca1ad7ea7a58b13290b3a9ab6120d7db954c89962487302961960922cc79bec01c028aa9bc9bd96fc31a9cc9a8f2974983bbebfdc4ccd2bbdbbc8ec970db4ce78ca,
  0x1cc91ad7ea97bba7bbcc249c4dacd76ce7c0bbfccc4cc3c3cb9dc2da7d9daca331527da76a8fa9e20c7eddebb70c4ccedc8724013c13a03c0393567ec041b1a99899cb0f8a08c72467bc9ceb0e89d88f9f2a31315a637eb041b1aa89bdd2aa99c,
  0x1cfecd7a7d9c69daca327da76a8fa9e3157ee71921114352b2743230a1b969239ff1ab110dbb32631b7949663567ec960b80b03c998a2886cc78a1b827eba8ca2a8b194dc4ca9a921ab6c01a39c02a2c96f9419b1ab1c968f1991b9aa8497cba8,
  0x19a5bafdb09fcdb2995ca99eda6f90248f32331bcff0a495e0392477f00071ab0e41a50e0baa9bf9bdc9a48608f31a7dbc998a1b827eba2acf0c921ad7ea20c7edc4cab6c01c97941ab1c96ba0c71ba8cc9bb0ba7bbccc8de3db2ce7ca9cd8b1f,
  0x17f0c4cab6ab1991cd3be6bebce9d88a07a54d98a9d882ca98a4919dc600725bc2da7da7a96432331b314cff93510b09fa9e0397f12b3a2b94948608f1767e8c859d692200929c9be32c125cc21aa7425c6b753149663562c58b4bb98f29a68e7,
  0x1cc120f3f2a58a6ebf0cf5cbf3157eec4cc97ab6b5cc01c0296f9559591767e8ba2ba1c31c95ab158c95a7c197cd01dc4b93dc3d00d91d96a8ab6aa54cd9b9dcd8d9fc2dca3a8fa8110e7f2debceda3c9479239ff1ab7e39f113d49e13b49d247,
  0x138a2aca0b1b0a000a57f5759c1dc10ab9dc988cd02c500a47f3c092b3a00b37a065c77f4742d88d96c095c7ab79e77f30071ab0e41a50e0baa9bf9bd34e2b18919989edb0f8a02467bcb0e4549c888a7f148e0a18b21ad6e948608fb43cb2883,
  0x192206d7a79be921a299b1a05a84d09c78c5ed08bc2bdbcc81afa1d7f5de79232ad2182a9216c4ab2d5c77f4dbab31b9da7dabe3299de27dbe7d071ac7f6759a2e17babdabc3ebc1d071473c10dcad05abb8caaba7bb3d910e77188c0003be3aa,
  0x18a28868a19b39a7ab0c3f6eb35c6eaab5c349b0976cf39e3ab659c1e75941cc58c1ba9b98e8d939a68e7b7fbdbdacbbfcc5db7d94912abe31bcf41ad93c07009f7f7005887c34a7b886976a3cc178aa947c32a9cc97da0ab6941cced0a8f09ba,
  0x1d0c45a2c1c4dabfa4e3560fbda7abaa11d0bc5410e7a2da6a91b20d8ec4c911912c5500090f98b0a57f93fe8c1998dcbc59d0c45a2c1c4da4e3560fbda79e3a11d0bc54c55c067f71ac7f6da68cbb20d94a7dabe3299debe7d0727d7f8d9e887,
  0x1b3fb70b7cbfa9cd8fd246d071ad7ff6be91800946e71f3e1142005d0e8ea8e830e6cc8c78e79128de8e1a7a8e59eb3aa32d1ad8df09f03d7fe1b6bdcba2992ba09ae983be6ab0982be5d8cd0db32911ac08fd17609f9427fc3fe8c1998dcbc59,
  0x17a7a848faa3606b7fc8e6c249c40a57f52ad2182a921638bac17f4d9ad99c4ab2dd0db3f1ad7ff911abe3158fdbe7d072b3800009892c4ea89a5bbdd7b48dcdbb79fb9f909d907bd9e303d7fe8fabe606b7fc981c6f0a57f98e4d83d99b2dd0d,
  0x17f831425b623d1532c29a32828831a2641433e1acb27b3e4d14d13acad127f2ac9ac8ac7ac6ac5ac4a81ac300b2a942f2b13ea2ab2222ad20d2b53dda05a18d118cec3b1afd10a53c50bc2bdb786aa83d89c4d952b2b630a20a0d0f1fd9b137c,
  0x193d32831a10ca3220f8088057ba3dc1b0a1f0e18d58d0b22dcead2acbacad19d11d21d20d24d23dec0a1ad93d8d1b8ccdcead2acad19d21d20ac2d173e0dec0a17bb805d1cdc9a08d0f7bb3d8d1b8e4d88d1aad2d19d11acfd18d10dcc80027d,
  0x10e4a9b0004c84c24ba4b4ab21ab80a92702c10702a109021b51b56b43210a567c020f8089d6dd0dcf31b0e4329110cbba9b3230fa1aa746a071a70e1a8dd778d38d1d7fc50ca9ad9ac40a1008ada14c53128442c02a9b2999c8a9959f6522138,
  0x141a5921bfbdc98a92398827b1dbba28f491f987cce8f18d09cb8caadba2edbdd2798c32a2471ad13d0a107027c80d41c27400a958cb69598ffb98070adb02c10a9d502a109021b51b56b43210a567c0cbb3230fa20f8089d6dd0dcf32911031b,
  0x1983a71c6835f2dd56718ea38ca1999c8a925b4db4c3592cb5611802466adab5ce289213c733328808522138ca2d78d77c4cd83b228eccf9dd1b9dd28ad9adaa9da7f940ba4ac38a49f6cb5007264a7a93d20f10c070a3231a80e09d945b96175,
  0x1adbc9690238a8fd2762741729423938110a94903201766f6b8d31c00038d93090632492fa065948101782446adce289213c78b89e13b48824718096a89b969bf988f71e356885324142109a6335980f0a9490320176709b8d31c5951cb27c80d,
  0x120c20a10ca8100471e813537170a695368f58f29a6a668e03512b8b058ab89f89c9744ca3835cfcf281192391f9708d0b899cbd29bae9a1adb912d278fd2761ad17214213e13c0a107003727481209db9617092e41a5921bfbdc988985b329a1,
  0x18f49ed8f1b661c99cbadb27d1cb984594810925b4db4c35980fa7f1089d501641e25e9f6cb531a80e9f59f4a92a90ca28dc1ab80a8dbc6b8dab6d920b26bc88d5b6c91c9ceb46d7f8eca91cf9dbabf3c9fa9d9fc9ca8a4ad9adab5bd25ac3ca3,
  0x116f8164188fc90abfe5841a28f6a2e17341517141390237c176942275815d708de8e188d03c73531a2648daa8d8d88d58d38eebe4d758c7328288ad99121433e1aca0001ad0a1adc08116e006bfe1754181714135841a227481213f049b1db1c,
  0x18fca2e8f617341690217617016e0702778181ac94994817092e419276811c388f69a19023939308fd27417616e9424818170b7987983a71c6835f7bbb661a694d8d99218d491d9708cd9cbd2bca9917ad9d2a48008100032a31594f93c0a103c,
  0x113a0a106b03717381a88952c141538172811bdc27781899048181798527581592391f92291e27d1dd992983b03a71b1ac6889635f7bb0392aab6d99cb6c93e9708d0b229cbd2bcb4b6ab9dad9d2a16f81600032a31594f93c0a19a327a819419,
  0x1d2db7ed76dcfd8e9cb8cad2adbaadaad9ac3517cf710ca8113c81b52e98d27952c2469cfd2c4019e3b4b03d2a446006544703b13e8c453827741627541527341493147b07a8dc8d89208d78d391c8d1c539f1894d29b6a912d2727c1ad178898,
  0x18958c59688dd4bc35f5c1212385309489096174a2f81a990bfe27d1a799b9f189f89c2477bb9744ca3835cfcf232e59b1db16f81627a8191ab80ac8b1069270134182559d33147c020c813dd0c5aca2c4c8ec8dcb6da548d7d2eb6c882a9d9d6,
  0x1d2f6adab5c99ce29f0bf989289088f356885315a6313d81f735cc1a58a6e9e6cfa328add81c8ec8daa548d5882a9dd2d8cedcf8cad2a8c9adaad9ac3a7aac4a8131481d7c020c8139d69cad25adcadaac300031410ca8100481c8c440413f401,
  0x189f89c9744ca3835cfcf232d497c28ca19d310b01341825520c8139ba9db9dadd0c5a17681b13d81fca2c4c8ec31481dd78921a54d7791d8829d6d2d970bcdb220a57a2dcfd8e8caa91d2add1adaad9ac3ca3ab2ade404b04401b2b89813a03c,
  0x1adfa22a21c138278e59eb8ed2b317a8df0711ad82807c1766d693a47a2f5b48b47c53ca9d2730e1ad0710a18279752e7a59dd317892cd33b38d32d31ded0005694653c99eb9cd17a8840718a909f8250659bb8b7d305641862449637bbd2f9f1,
  0x1464071b298c2dcbd0c348087a3e921c92cab20c7b8dd0a99cba1aa780c4ddd3178beedd4c37d35c27c945d0adfae29e8a21c13d39828a18dabdb9dc2cfc9e3d94d28a9d940ba48a4994007288adeca3dd5328829beedd4c3797fd35bcb384ae0,
  0x182b2ba558173b298ac8c2dcbd0c348087a3e921c92cabc2a5642d435c0b4d3449432b92aa99954a98a36c94962bdbb7ebbfc509e3b70ca78c9940328829070758a40911a9bac0a1b1ab1a6179142a64a96037a5682aae3192247173569825b4a,
  0x1a9a49432ba98cbe20d82a954962ca73288299711aa780c4ddd399ed35c5ebb0bdba54dd6d8ac6db9dd28a08c6cba48c9994ade911b55ac0a1b1a6179898a9690d30e82c04e4552ba8c2c4f558173a5c8acc4ea5b00035031d248b07b0d037349,
  0x199ed35c3bcded3cc91c6db9d9c4de3a7ddb2bd7baed3b911adeca3ab7d3a0a490d17982d963196a6ca6b46407313e8c404ad2fba34522af34e090b529229becc2cc1a58a6e9e6cfa31578e9aa5b8ae42fe48108734982bc2a5642d48b135c0b4,
  0x182e8e4a08b20ade911a7aae5dd52b382f768d28ba49c632d0c517600617982dd7cd32d31dedd00ba5b2dbaed3badebb5ab7dd50a482e07146582513a7325681928c1c4ea5b348775de6c79d3dacbd1432c29a71e3c90066be30e82cc4dc70dd3,
  0x1c5945a2c1a5da5bc4d3560fbda7d0bc54abfd127a2a4ea11da6d2bb2cb70bf9bfa1ad89803c0a5831007d40dcaa4da11d0fd1b8e4d88c3ddcead2acbd13acaad1d3fd3ed18d10dcc82fd3bdecdd51ac8307c48a4d25a9bc9edca1af473a110a4,
  0x190d71e83571194071f3e100003cd4176832d828882d2d213ae7ae6aa18320a5831dd7dc2b399121ac830adeca3d38142833006dd492997f92abcb9a6c26c6fba5dc2b399120a18141779fb8c607171f8320739bb4652e7d305681942440099f1,
  0x129ac81c7c833acbabfaca71e835aded41000ab203c838d398149ee00071f10c0a209e0080a4837194244009c6224119223f191000248246d43196c65c62569825be9d39828b2fd42cbcdc5c818929e3dc6c9fd2d13c833d41adeb5bd25a7aac4,
  0x117807100809f83abeedd4c37489aedaecaebae0adfaeac13827dd7a54b2dd28cc4baeba4c3c17947071f8320a5472912ca307103d0081ad83988a2e80372e7a4e1acd1cdc91af4730a483709f825dd7c0bdbcd43787ae9ae8aa43cd14504632c,
  0x1acbd13ad1d3fd3ed18d10dcc83b0a1d39839179470ade03c838dec00810c83c6be91830e7c4995a9b1aad1cdc91af473c0683a8e4da4911a7aae51780a00710082b383b69d53576891932d0c5d449c6176b33b38d32d31dedb2fb89bae911ac0,
  0x1d41a40af0d02a3fb2da5fb53b38a8abaed4792ac7d929d463958ef14410e03aaf11258e7be93424ae0cedd88e53aa32c8dfaf07711ab471aee9fdaef7839d691310f03843003710c83c000aee007dcad40a11a4dd0fd1b8e4d88c3ddceacaad2,
  0x17fcd48d0a9ba98ed4dd4cdedd4bb91d7adb7ddadd9dd893db9e31c9a4036176842c4bc39a7b8eac17cd5c3227c7fc948d48d0a9ba98ea61cda8e4d8caf2db717974f419014d46b9e32c8849ab03db0610d841da3c394652e8b82780d34a4199e,
  0x1844c4bc398eacd559c33ba7bc17c16b3bc5727c80c90b17684231dd50841de8af192397cc78c5ed3dbb0a18981bdbaf0de3d4fddbbd9ddadd9d4e9a403d0361ac8436a3a2b94994124315b24115a9488f024515c23f159a2ac33c7a94d93e27c,
  0x1a1a14213a97703cd522468460071ad0e61a50e04bba95a94304c3b9bdd3c34e6ad970be43492a7c50551162ca9895bf89e389288f27db0c1aea1a97703cd5213d845005d0e8ea8e18de8e81ac8438e7dd7d7503c001b1fd51d4993d9a4038036,
  0x19abd5227d848a777724190141767a7d57921d569b18afa28968a053507801ad127361ddc24684697cc3b97b8e7972d54af0de7db2db710f0388c843029bd5332c27d24417814213a0a496cd5206d847009d2f9f113d8458949e388f27d2441ae,
  0x1a36a04d54972d953b63b02b31b0a46b378df9771ac84a4522b12471ad12788f5d14cd27c1783608491e6361ddc93e1770c4af3498336ab1c3f84703d2c089d97cd4c97baf0d02b2d913cb4bd910f0388c58c843029b968d5335132c14213a0a4,
  0x1a18bdbde7db2db7ddadd9d4e9a403835184c162a5b8958923487bd9e3d59c81a891ac84ab8d33759d1e4bf22471955682e6360849adbaf1d4cdde8e7af0981dc8d76d4fc0bd58a8abaec82bf8ddd8c5d49968d4e3519a403727c84b7a7c9cc72,
  0x197c177782a04dc4af0bc2a18bdbde7db2db7d4adddd539b6d5a9d501610948810b01341e26531b727247172db3418a7777217684ab8d32e59b1dd35f2dcde81ad72e46306a8bb45b05513a84898327c84b982968036844d4dd4cc71dc4af0bc2,
  0x1c3f84ad4d97cbe6af097bbe5de7d5ca07a5fd98d5ad47db7d49af4d46b9ecff17614409f03a71e85446e03c834008af5af446e03c834142451d4bd75d4add9d4e2ae27a176d5b775c9d27c7fcbc9d48c15d0ac149bac7906d84ad3dc77c70d4d,
  0x17f8d5e32828931a265af2d43d5d42d02e41f01a419015abf10e3c771e854de6a19a05923c24d3d0a538f8e7c78cc9bc2bbcbafdb0c45b2d894a8abaea7daf4d463511ac9b714409f03a27d8552b9c33036842db3a73a72d5bd4c8a1c9dd48d0a,
  0x1a53c0bdbcaf6d94c7daf4d53a0007185b0748aba44c39af4000144af6759c1d179a4f473a1788ca16dcad05b3f8ca9117bb3d90003aa2b32a61b01ac9b70a5859006b53b3892a9290008efb37071856da3c39465825a40a3fb53b3892a929070,
  0x19229bea29921c36b99b8d336a05c3b923c57d3cd3d1768559e3d59d5fd5c97cd5ada2a18d8bdaaddbbd9af6a5f07185bdc6d51c2daf4d53cff9cc85d825a40d43abfd5eabad5d17885610e8409a692597c9a5981da2a07a180a58598e4b7dd99,
  0x1c50ca9ad9ae5a1a0a185f85b0707f80a1a1fa1ea1d859d14d5e32828931a265af2abad5d42d02e41f01a41901510e85d8eed7fa53ddbb2ca7d143af7af5a0027d85e1b134e788037ddc8ac9bbd2f8878a28868a1a2a8bbab59b0c16a3d976a3c,
  0x10a48628569a1c7d27d85e070860be65c8aeac1385fa188eebe4b2dbae911aeeae59e72b386173d43129c99532c1e471f3e427a7fcab1c3f84aa07cdabe985fc6ed88ddfd87adb9a191127d85e008af5ab79e70708607461afa1d3588d58d0b22,
  0x13abafbafaaa8af9863abbd1283e0a48620a185fae5a1a864007ab8c0fd40a4dd058cead3ad2ad0ad1aceacfd24acd0a48620a1806ac2af8dd8ac9ac8ac7ac6ac5ae5a1a787863801d1bd13d88d1aad2d19d21d20ac2dcc861af8dd8deca000a0,
  0x126507183227b3e4d14d5d42d02e41f01ac5b015abaafdd61ac094f0a0d609752e70392e8a4ea11c558e4b20d43af6d949121ac864abfd1283e1ab4711a7865008af5afd7450a538fb2f8ce0a3afca0e3d9d404cc1234ba0e10001a7865859c4a,
  0x1a7237d2f89bc34e7888a15851a79bba3d38b313b038869b39765931c29a7ab09b9037ddcd5b17707d47b2f0af3ab1c3f2f257e19fd4ddedd5fde3af6d2bd5ca5fb9ddb7d5a9fcbd2af4d63d623763431ad9b627d8687f827c7ffd5e32828931a,
  0x1b9ddd1912d65d63d6294fafe79b8d99aa5b8ae47b48dcdbb869b8d7fcbe6be5b46d76d64db7a2e912adbaf4b981ad9ab03927a86a00a9ae2791d12771d02731cecaf9448ff5993289398f6adba2e9028ef8fd07006d390869a948429bedb3a73,
  0x190996135c7b4d907bd8f6a2e9a6925d599a5981d5fb46d769c4af68cbcb0bc7d29bd9adb912d65b982742461ad07003906a86c2f2b8d33759d1e457e19d27a86a27d8689205b33413420cfaf1d5ca5f97cbe6d5ac2d97bbe5d60be9342b2fd7a,
  0x18d18cd8d8a91b2dafeca9afd30eb00aff8a698994f07003986e15ed668ac8d89e3afed599f1af0d5fb03a5fd02245186b74af68869fcb2d5652d7b708d99958c98dc9128d4adcad98d7d6530eb00aff8a63c43b01ad0390a186d79f954b9f962,
  0x11ad0a2038d688208959f18949e3af488fb0c13c03c13a8724b513e95d4b3af493d24614414013c10d87184d35184cbd29c4d60d65ac094f0a20380a086f86c27519906b33759d1e457e19d27a84fadb97ca5f97bc2d9c4d60d670a186dd668e4,
  0x18afc7ad5baf3ab197ca678e3d68a5fd448c7d2a0a086f8c5d6bd458e53c7d6934e8bc2b39b89b70a29420385598740098a2b749f0b4b460063bc013a87288e2471955682e69e3896d598dc8d70a086fd4bc53ca9af6d94d6a9ecd6988532c244,
  0x127d24494f13c0a2a0603c0a08776ebbd8b3bbc5c1386db822b935078290b31dd5087155917117684fd30b9dd6799591256418654b15cafddd893d3c43b93b095027d27a94f13c0a2a0603c24587681932b293b0942e03223f159c5b014d57d56,
  0x1876a5f27b19d9fc57f19e995dd88e53c7d693b63b036134295027d94f13c0a2a0603c71e8784b3d57d5696fb659ad79a8e29afbc013a8729a69a58cfbda17684f8c9d678c827b19dd6691257f19ed609c403886fafdd6bd4593d3c93c4342950,
  0x131dd504b489027b19d13c87857f19e27c86eaf1be6cdabe5d5fd67d6603d2a44472a09c403886f8d8afeaf0d6eaf6995dacd99b9dd6ca91b2d912dd1afdd6bd45d6d0a087a8670a181410e3c7acb00090fd6c873b278d503986d8d40a0877245,
  0x18d99fc8d503986d8d4995dacd99d6cb2d917ca90a087ad6add8d6d03c24787c172968246836350780a6bd68ab5ce2db3418a7781f892d6eaf6896995d8ed6c912aee9ecd69b018bc2b394f0a203c03813d87b00290c06d79a90b8e29af17684f,
  0x113d87b3602e7d78896b2603986db25d43970bcdb22af6b400a087a24787c8d8afed6fd44b2fb2ed6c8cbd64ca9d6ad61d6d03c87d8749319cb92dda9014d57d568af97c968a6793a3507808e3bf5d6824515cbf48fea91c7a8d8afed6f8da896,
  0x13e71aa862d11d210a1806ac278687fafd00088129c9fc32c83f995d02a9b1aa861b2d1ad87eca9afdd4687fd7088d8e18de8d8ba58c7afe03c87dd6fd44d6cd02dc2d6ad61d6d87e0659bb8b88b7d30564186244873
]

def certLeftp4 : ℕ := 0xdd2dcddc7db6db7dadd99d9bd97d76d8ad8fd7bd71c0bcded47d55cbcb9dd49d45ba5b7ed38d36d34be5bd9d26d25d15d1dd16c4fc0fd03b91ceeb70ce7cdec91ca9cdbca9ccfc9fb32baecb7baec7bcaab3fb41b46be4c83b2dc15be4c0bc74c72b46ba5c5dc5bb23c56bbfc40b20c3ac25b91bc3c2ec2bc26c23c14b7db44b2dc0dc0ac07b9db8bbbfbe4bdebcfb9dba5b89b7db22b3fb23b3fb8eb8bb87b7db18b3eb54b44b3fb3eb38b34b2db2ab27b25b22b20b1eb18b15b13b0aa5f9fc1ad879a70afd9eb87315e2a1af48c7aee902aee8672e829b03884c84f84d2ed9a176b26f1958e688f037aefa78a0793daf12458e48c8995af39fc9028a39958368cb8340e971eacf7f38e6809ae11ad90d90492b97c09a90099e92a4058208d58a42438ca912a8a9fc0007a59183ebacd6233deacead8ad6ad4ab9345ad3ad01af7862b3252abf3e810e3e9ac2801a438c9a5c36aab1983982a97ab88e4a15a118cca048e41ac9199fca549e6a93a54a501767e48b1246a9c3937df921983ab59b07d9a189708e420da9da9a1c91db2337c748727d98397b45227658d97b8c88a49fc7c91e699297c982ab0935a9e99198348120ca9ea369c479b970a2ea8a9190e42618b19d0a82a98a8a0d9a9818018e390957147a8a94013e9138fa79f8a4918517716a2e8c94b51100cd940913a8ba889b29e088200794d9b13776e2165a3aa2c9928f2972970a84a18982a850d99a50bba3726008f086246008783a79014a5f07204f9a693546f13ca0815ea059250f09703149bea29a05a042109c48e48949409228cba6f11c01e26ea6c29d1961938c99569579a6a072b3a687330552470c4a52472a108caa15a0d8ca88ba5da599cea45a088c8000a13a11a0800788221023c9d79ad0f18cc8c8a36a44a42083929a282ae8bb17294d8f18c98c89d6913a3289518475ca38a368e6a19a078a42561349409fc9cc12a8e4a087597570a9a2a9dd9b1a289c11b7a1ba16a14a12a10a0b8cba077baa04a028d214727a28b0a90bb9fb73c2f98dd8829d69f39e38948b935c92091c8c74519e39e510a0c59259839819829c17281aa9a69a58ce7241719c30709e19df88a00a9a58ca8fe2d76fb0c199e9ad9d29129155365382688d00588dd9c492191e7099c19c09539a79811a60408cd9739718e68839193118d02c49729516fa99f92a9679729708f688f01141f9963209259818e68cf9950479849928f090a98f9173240af8f03169898f531498793f9729818ee6ef97e27297d9748dd8e48ca9588fe9756ec6eb2d69759730b39718d18d091106b17a2c36ae8c596838a1856e695f8978c79579558d98d48ca8ff91694f1a127b94c8851aa1ab3268b28b08ae89693b9199162ae93c42427225208b90030728492616c1733711062d52ba2b28d88d38ee8ce8cc91a3f69189178fe91491104990c1ac8c89038f84214224239008f68c806a8ee8cc8ca8c888f04f04e8db8d98d68d48d28cf8cd8cb8c98c78ae0482b113d2a88be8b82c38b58b38b18af8ad8a66af89e89b89824403b03a6ac2ad23e0360518898872b234e00841386b8666286282b278739100885a0008511e425c84083f83e83d39438c3845c024903b10f0071ac37c2414c410c5d05c882100481480c80980662161f61d61b0003903922a33933cc2f43d230e3e73c63a63a139c39639510c8023df5c72b33e232d06f7873e33ca1231241ac7dd17820d0000083377c33c83c63c03bf3b86281797bb17b78714575321300771f37d27c0087c47bc3e77b811a0ee07009f5be3822587574404410a006a3467a500079e72e79b1a52341a678e0041040082dd27a2583e61a878878542010d31510e10e09f25c1653832533e20041aa1942e72b316f41938c35f76810e03746f77277129c1631622a62a735076e01876b20d0a57687670da43071f07112835820d20b71f7532a81aa1aa0740730720710c774f0062fe0581c314303d1dd28b02f0ed2b229631c00334875a1737580431cb1b11a80e00d538c1a93844ca5c84bc5c009e1a71af0a54521ac1a67467450d10071221210d60d738f34f6287bb3622aa2a61a70d53dc44806e0071163c13b91ae1aa74210910e73d00020c5c04bc2583f200813e0003597322a831b00316c3c73b972e4c44bc0a401201172a72903c5b94b43483152fb3042fa0862b309f00071a1070053ef3f10087162457112b310e7090001b903604e3e37870030c009e0a15c03023531b10e60050026ef1ad17609f2f91a870500434a2c52a941306d52407034a51a53708221235b09f03c7026fb27b0c333e1fd1651a64180170053532083ca3c62b332e31c08237c6f600a38d0706f227c0b732d1791d71c723e37f36d17609a09406b2493880c503823f06d2c403711c10637e36c3be09727d1ad03c05617e2cb2b93651c30fc48f2473771121d51ad06b13b03c13d06a41f41b41d41e41c23412f7870002ae1aa1402f906a38241230208b31409d0060ae1b706b1b93de1b645171e14200a6d932732a07c52b10c00808c3032f53821781756d617709531132330a10b0052282b121e2081fd1f236735534c34314d1433cb3c93cf13d13c13b3c73e93ec3851ad10e0083090970812fa0713853760020a60a57862730a83d73d527a00631500238a1761713d60960a71b930931b30a3853b130e6cc0502ed2c012738735a3c93c31270db6ca0f00a26c80f01120fc0e60db0d037836635434b34209f3b93ac3a53a039a3943db3c53e03df3d00a417114113f00500914503b53134e3420560660650632d52c518817a28627400026817252435600900500103a6bf0030000066be6bd1612aa05106a05e2b82dc2ca35f35113c6ae0010093d12ac3fe0480417526ad2a434604203913f0410402a934814200869d
def certRightp4 : ℕ := 0xbedd1f401dbedb8daed8bbc9c0fb91baf537b36d72b22bedb9d2e6c0bd4ad47a708e48e4142d37a41cdea8a002919d22d1ed17c4ed06d04ce9c2b8c8baec27c26b2d59dcc5cd0b1fca9cbcc9bcb4b22b2dca9ca5970b46c84c7bbc9b7dc5d922c73bafbafbe4a61b46351bb8430c0b00597b8e4946b5b401972c0bc15970be4a08c0ec0b000bf8974b91b91bdfbd0894970b91bafba5b6ab91b20278b8c8c9b7e005b5a933b458c9916900b35b2e8ebb28b26b23b210008bab16b14b0baf0a5f90271faf49123c436124754bafd8caa708a3af410f36032c43103824635003d8ca10c421569a18aee038917a798ccaeea2e2afaf0a5f9409a7aefaeeaee9fc5688cf1431b1ad03de5c79720a1142809ae190090392a3510c592b9291412438d69fc186a91adc8c7882ad99269951afac2ad371eacf62bad7ad50070a38ccad1aceacd79eaccabb2afaba1ad3eb0a4a449a1a5b4c2ab097c97b93cab9a11ab8a148e49839c427d9179178f60049e58ca430a8b1aca9327d8aa23e14394d9a7a3d9762478e6a079a5247a548b132432a5cd55f964481a049a62b027859597ca9d8829181ab360ab18f09729811769ab9928f0487247a969a6a1835c8e68ca8a48c94ba31aa8ca9aa999a68ca315a8232432aa8695652da2e8c8525a608ca1708c89409133148faa8aa8b4c84af8a4918517896a379e19171aaa2a9214c934e247143a399879919a69a59b19a59a6a1b4b4971497a3841f31b31588f20c10d31da788fe464454928177177890a0754a923a041ada18a619219b1a2897c2b19a5a189e38ca9238829fc4cb10d4208ac34332d243919958955a368cd32c31432913b2b34990f103da0d8cca1636aa08a2da5e8969e3005a53a549d6a14a128cd1ac8c835035ea5006a3518ce918a04a45a4317399e9b1a33a3d559949987741a349189fc9cc9bb241a3a0bb9259819c4a188ca31551d8829d6a0b39588c8cc1761ad491a2b9dc9bea29a2027b1b0a17a15a13a11a0ca088ca000a05a030a420f52c42e32432a71f06b4819a68ca9137539178c88ba00092191d8fe27a9ce9e693592c97c9a697b9a509e34f2469259818cf4860c20c199e37d9e00362788e68cd8c935c27c1719c30709d391391616f17331d8d145a9258e692291f0a19c23848a494897231544c8cf9259819a58cd8ca0718e43568dd78735c00699e92397b8e48c991199a9999975949839829718ee91913b98593f99199038a8c73914958f259300098848f8f198498297197027d92b27606c97c9738e68cf9578ff97935635d4610389744949729708ee9178a532355f13c96a96921e2435642b300189495895692191d8838c991395027393e4888ad2ae2754958b38b153189d9419409188851aa27b42700717192b48642d00231b31d5c84c556555988a92091c8d18d08cd91b10d9198948f69159124528fa2778f690417a2752772790068ff8fe06e8e48cf8cb8c98c713d4548dc8da8d78d50a08d08ce8cc8ca8c88be13d45303b44d0008b945b8b68b48b28b08ae41303989f89c14424688913d03d44c24003a45514088845335625383d4af0a53db3943c53e062385146483d14327b3140711ab0a500831124922836d3df3d13cb3ca0001fd00936d13c2123880707a571f1771ac7873a63a139c39639562862534262703a37606e3911ab00662b62161f61d61b0000a075221e0002470003d63d517771e1a71a92b303d2457b82ac10c59c17035a3c33be3b13ac3a53c579e3e03d63df3cf3de3cb3c92f91b906b0a503771f00332a31c0a010c3532084195242af2b110c0700a53287852b213c0390075cc1a84b42583240705663250057531ac13f51726f76b25c1771760a44183155ce30e71f10a2b324556935000625c5d05c000813c03c0711770a532d24524344c55036003941e42000810e32c2a734871a73d7583614ba13d13c71a3c72aa2a61ae14113f13d13b36103d17848014135772971135e32b42f1a975832c5240083510a500617914135834f3494ba4b41162280ed21237e36d35a35b74674544827c1ae1aa0a11a73761ae1a51a31a71a94cd4b439a3c54bd2ac2a80071a51b11af0701a41a33c73be1b01ac5c70040004303e321236c35b31410b20e2113e935f2415513290a05560003c109f37e36c1aa10910741823f0a41fd34a0db31b58558b06d4803151ad3c720b00400810910b10e20d00914332d1aa06a00258d2b813b71f3cf09e16f35a0032123825bf58a4ba13e06a3572ae1aa10e37c5843491065b955f34827500200009f4b513f1414803845c014207017317900a1754995b855058425810913c4bb5be10f71f38559a59417138206d27a39317627578616f4960022732773925ce5c81ad1791710023945d04982c43cf09f45b00135e3584ca4c43c631c2b323e09f45a2435605585c75924c20000095cd4c859827d09f00514200530a27b2732772792753915173e93ec2b31ad14258530938527358b48659348e17016f31c07035075327924600017627c17949506f47b53110e06a17348707138a17a00647b00617348949106b00400038c55738b38337d3775c75bf5b95b353052a21300703b20f20d20b71f7537875242b314203c06b48916f48100238a37c07017116f00000a17527f06f27c17448f06c38d17800617b17517327d48849058c38d3c032d03d13f4654553604cc4bc0003c84cd4b41414bd0a413b35035d35734f3493434c94c34bb4b54af0033c53bf3b83b73b13ab0a36287bb7871451ad24500504313a2403d13d075235134813d14113f13b46103956455e32832200400331c52b35c24614003803c5580006bd00830f41324155114113b13f45446245c00035914203703624224903b24145244c00013d4464ae13f00100513d13b44d34e144210534

def expandp4 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 2178 then sym :: acc else
      let shift := 12 * (sym - 2178)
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

def fp5 (x : Fin 4 → Bool) : Bool := (63648 : ℕ).testBit (tableIndex x)

def rowsp5 : List ℕ := [0, 3, 5, 6, 9, 10, 11, 12, 15]

theorem rowBoundp5 : ∀ r ∈ rowsp5, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp5] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap5 : List (List ℕ) := enc2 4 4 (rowFun 4 fp5) rowsp5

def packedp5 : List ℕ := [
  0x10050372dd0392aa13f400aa914340714140313d3fe56318a550160aa881a8191f03420cf8188170005b23aa1ad0a56ab00b2b53de2a94442ab4452ad4462a74432af4478168151ae4548140a52b26a115721081315620d15520b154000212812,
  0x16b11e583627d1b134c2b645104b32c19531916c835834824833aad83082f82e82d2731e082c59c58856955427e1436b000582baac828aab8262bc5561700372d4143409141405561185825824aa9aaa00082182024623e5556ad81f03981e13a,
  0x185485385285185000084f14484e84d84c2d30392bb84b84a00035934e03c03a84907684883582c36132d2471436b700b2b34498161ae8470e3ab21a30d41a70ec844ab184184083f83ebc92b53de839aae5bc3182ae2ac2aa2a82a61ac09e0a4,
  0x12a82a60a486586403710b00e86310700c43129641224cab629881221386186085f47230e0cd32d12685eab56bf1af0f285c2b26a1bca85781785683a8388158558145be3b62ac2aa2a82a61b00a56c00f034f2118180005be4bb0a51ad6bf005,
  0x187086f86e85e86d4c54c24c020e86c1ab6c427b86b10886a02c42828286910d3f70096c286852a14800727f86732d3253222118660041066c386403710b03610903543129c00032d86610e1060096c200b2b53de2af4472b34498168372ac2aa,
  0x134224223e889888bcb13b03982813f45c03c6c62431695556ad81d81982c885ab814288340688288188087f87e5622dd87dab784924987b87a2beaa887987824624223e14203c6c60000092800032724270258771066c3876875874873872871,
  0x15282718673243210080036d20088732113f720b3f486786688c6d1296ab629800729a00053543100888b03710c86a03610903510703400010e88a2e6ab7849888243193569195aa988381982c361885ab832c1426cdbcb13b03982813f45c000,
  0x189c89b89aabe89630e03d0a56d61b1589304abd31389700038938089689527d6d56d120d3f589420f13d10b01d00925cabc89152326b41f26a41925800032631a31410e0056d414d87452d28489042802a1068646d120f142abb88daba424270,
  0x1833aad830000ac335432631a1433146d98470faab21a30d41a70ec8acab18418ab000ac23433218a80a16d84442a86c12ab4452ad4462a74438370a48a7ac18a58a48a32778a245327d6d58a18a0ac01ae8470cdbca89e89d81783e83c83aabf,
  0x18c20071a31161a710d1ab0e3ac91ad1278bf8be8bd8bcac86d88a70a56d634c2b645104b31925f8ba8b98b88748b78904138b68646d18b5abb8b488d4242703246d2528271320059ab66d4ac78b24582c883fc01ac4834abf2498af86186026d,
  0x18c20008c48cbacb36034f32631a8c70a203d1ae6dd0078461ab0d91a30d41ad0f11a70ecab1841aca34f8c78c60a16dc8bb34b0a53464b40d54af0ca0008a98c51a56db84711a1a31161a710dac91ad1278bf8be8bd8bc0008c48c33603268a8,
  0x12778a245389cace2b01ac8d53f420a0088732113f720f3f620d3f58670088d425651d134874acd3246d288d5282718908d3abbaba4242708678d210c0088d16d000947232d1268d0ab485885781789a0a48bb6dc1a56db5348cf8ce861acc26d,
  0x132d8a81ac8e5847126bca85781789a8e43aa32d8a803d0a56e38e30c5bcd8df4993398de485303abd2f88dd8a08dc8db39512a8da89d8d95851a789f8578568b0ad0acf27c8d746c0a46d78388d681683775234832d03d1af6e2ac18a58a48a3,
  0x18f02638ef8ee8ed41825a51d1348b900031931510e10c1060052116e826c52313e8748738908ec86731b8660080051076e710d8beac835d4ba0ec8eb3b68e88ea1168bfac834b4b40d48e93b08e88e71261aa8e61241a71231a51221a3121000,
  0x18f78f08ba88b83545f8f62538b8bccaafac48348f58b7839ad4ad3aba833aad8308f44250218f38f2000ac32108f11096ed8470efab28ac841bce8408e78ea8c283fbf9abf8a783736034332631b0a46ec3ee10686a3f11093ef8688d4867008,
  0x19048db81458838290331527d0706ef3f38f88738f020d3f286787410b6ee9020831770a0bcd90148c312491326ad63318ff8fe8db8d58dd8dc8a18fdac0ad589e8d91ae6e389a0a46ec3212708fb8fa32528331a2698f952213d8f88b335a2e3,
  0x13bcacb36034c32d31b3158a81a61a28e803d1ac6f30078461ab0d9845ab18408c98a93158a81ac1a61a20a48c56f246217290f46317146117746416f46017947100027a278276ad717a03d90e00690d90c17708690b90a9099089079068d8905,
  0x18f28b38ee88b10b6ee8d48f08b283583fbcfbf9832833830831adaad91b191f91eac391dad80068df1770b3bcd17947191c91b0706ef91a85c91991891786f9169159149138be8d08d58b0ac99122b12058388bd9118d89107bb3d909e6f2ace,
  0x1bd08b29279268675164ba4b44ae86691d03d1ad6f500309f3750a13429254ae0d01ac6f33592db45c068324285924adb3182628e71a79236e31af6e23492ae8ba44c0458b831425830f2519220049216ed52013851712e8f88f742802b8f3920,
  0x152a148ab291a93185cadd92ebcfad892dadcad292c92b92aacf832833830831adaad920f1389108ea7bb3d98408148ad5295205163c1929acb20c8a81a291d0a48c56f686a00e86392800492126852313e30e03d31a0528748d48f08284522bf,
  0x16f700690d1770b290aae193d93cae048730b93badf06d2fb82e82d2731e091293a9399389379365bc6b18ff8d531925f8fb2b11fb34e2bf8699178faade45305200527d93593444d0442af43c9338714c56c49328d08e51ad6f5ac78f08b2835,
  0x145805a82f944914943924ae7adb06b33782e82d9429368d027c8d7127941912ac92b12473942498bc5ca37fae63266da5d038809e6f6ac78d4ae58b283f83588d856bfabcfae251712f910abfacf832833830831adaad9ad81af93fac391d0a4,
  0x13552c952e15245805a87488d9448738f094394b8b220f138ae700052952039438e38938027d94a14389503d0063196f800690d177aebaea909908ae9906adf2731e0ae82e445e06f85c9189159229469458934192583156e827b1c18973552c9,
  0x1ad831504593644d2ae8db8d539512a8fd8a1aef8a08dc94d3486e2ac089a8578fc89e85589d8d98171ae6e30a46f7ac78b2bd383ebc9bcfabfaeead3bd2bd0000ac391d6f90c117094c0c01750ba1770bc1730b9499339aecabd31332628f897,
  0x12e345f06e8fdaef8dc94d8f531b2678fc8558d98179578ec8358b183daaf8d38341799568d746cad4ad395588ebd2af2ac00a46d7abe42541934d32d30e21220e20a8f11af6fa8e3085bd490194f94ead63045886b055516b3196f8568196ae2,
  0x1af43156dd8c21af6fa34e2bf34c2b620f13845305245104b5212608ba8b88b731b2678f5ab626183f9588728b3c0188a891834abf824955bd2abe42a42541e41d41941232d21220a143af3006950173083177097af194e90194fad63318fe35a,
  0x13252838f920e9601399248ba52025fadb8b820d132af38b38b78f5af48f088bae58698b283f95fc01af58ec95e95d95cac4910834839ad4ad31066f9aba8a7bd295babe95a0a43146fc8470faab28acbceae50a09596e332027287587420d132,
  0x100696a1770bb90baf693c967ae048d31493badf82d2731d78fe35a2e39663546d994191796593593a06d2f282e82f9644c510f9378ff57e19f9369148d08d5ab28ac9632b11fb91a962bce96192c92a8408c245f06e31b267ade44d0448fb8fa,
  0x1ae609e6fdadf82e82f27b1a62751a22731a15851a73492aeacf910ae544c0459369148148c48cbacb36034c32d3158a81438e803d27d6fe2073816ef96c91a85c96b92c92b9109141ac6f28408143bcacb34c31527d8a81a61a28e807009e6fd,
  0x18f0ae58b283fc01834af58ec95e95d95cac4abf824830aad8331066f9bd08a7abe95a0a47006e12b12051ad0e5ae6ace3b534c27c09f6ff06897197096f96e1728e308690a90790d96d91a90991990686f9169058d09179121ad0e5ac98be913,
  0x18b289aaf58ec95e95d4138b66f9857af88170a47008355348cf8ce8618609733e3834830aad833856af783a8d8ad3abfabe97296012f20f12e20d12d51625100492124c30e03d8289278ab1ac6f284009f6ff27d6fe924adb8b33146fcaf388b,
  0x1008005afa00e94586392851712f1076e7874aba8d486731b31530f86c00800520e705bd517707caf094f94ead63288ff8fb8fa3252838f920e96013920d13252025f8b7af4af931504544d2ae3486e2af38db8d58ddaef94dac01ae6e488b8f0,
  0x19438d1afeafdad9977afc97630e07c975974bd490148c31294f94ead6708000394afb38938337d37794a89532d7093394980c51769020b9bcdaec8de000394afb32d94a06d70800486310700c92851712e10b6ee21114d86810d3f68f986730f,
  0x137d17710e0708f606d70e0b997abcd8deaecabd70c000afb38337794a89517670d006af094eaf194f000383377b0006b70c2893250b38deabd30948709731b26faff00038c3831770708f610b70a00c8d392810b3f21093f051712d20c705afa,
  0x170e0086d032d7098a18a08dc39512aac4aba97517670d1799568d746c8168fd8ddaef94d857ad589e85589d8d9817bf9acf89f8388d60a46d783775297c01941c26510c97b03010702f42a2923270bc31908faec48530310b70a000afb383380,
  0x197790138821d37c1fcb035b81fb8183540fb3480da981bca89e4b498097f47297e09f388b023953364990c432d29cb019758e48cb3b58a93832b38a81770a20a08f606b71086402310b01dabc42527841f26f97dafc97697748c31294f901ad6,
  0x12fb9889379873480da818986981bca8fc4b498097f47297e27c00a09f376b0427b42027941f27741e89c8689839820714709758e98c38a93832b38a81770a20a006e06d00938c71131248d0a032127842402310c86a01d41f26f97694fabc97d,
  0x100927b7191b758a30e31b26f48709698e96ab0698db0502b8f398b38327bb0017016e06d00910971842027a98a41f27741e89c81427cad70701777170e08bdac834b4b40d50a53464af0ca0003b58a90a298920534d0e65bc20889d38070e37c,
  0x1720701815142005b097533cd03b2be85385213f05013d04f8504532bb00088424824603971d00a89cbd681427c27aad707017571a266b0758830599298e96ab0698db0502a95e10697b718af286899199098f00058438d383381b0017016e06d,
  0x1383719af2b0fb0e991868b0d99098f0005849293aa99d35b34d34999c97917016e14299b03c00927b7222a6b0c99a972815b0999994b99887f87e95b99787d00035b34d349314248037721074b0b072b0a13b04784899500036134d34988903d,
  0x138db1a9ab9aa99b00934972400585213d05d8509a50009a988914013e03972340282599a9a8b199a724117d85214105f13d05d9a655f2ce8509a5b18721b17b16b15320277b14b13425021b123883158eeb1110701b98e41e26e90c9a0908b10,
  0x18899b600587e13d04887d997b1d7239a4b16b1438a31f5921c89a3b15849b139263883169b55901bf9b4b1c9b39b29b19b017290f71a27b7221790881777172751a22731a10712fe90b90a27d1a89079af03d72091ab1baee919b0d9ae9adac2,
  0x18a68a38a59bd27d1c32791bf90b90a9c290789c9069c10717280009c09039bf17a9be06e06a1727290919bdad191c91b00099d34d9bc9bb0717280029ba0712f596e47b07a98b3769b99b800587e99813d04813f06587d99745c2d300035b9b7,
  0x172c95600a9bd2791ad2751ab96a939071335aea2731d79cb93c9ca4929c99c872aaeeb1f3959c79039bf99c9be09f27a72b1bfb1c27d1c39c29b19060712fe275416b21481083172729b20aee9049c5b1f38d903b1e27a1ad9be9c472a00a9c3,
  0x1acf9d79d69d59d4bd8b24bd7b229cf09f17473018e8f52464898f48698ee86895b95faf28675633149cf10600841972f13220c960143529272af4acdaf987795d00032532031421220a9ce9cd006aea96706a7299cc9c09039bf94a9be06e172,
  0x12b39dc9c4070732084b2b07090031506b3009a199200038890306e9dbbfb89341972f9cdafeb279909d800972496f9af9c29069ba0712fe96e48108317272cbd017942598f27a72bb269c69199c59ae3542c45622e13482a9b182dc03d2b799f,
  0x106a732bd0b2d9849759851767309dbb269c69199c59ae5622e13542c43482a99e199f89b0372dc03d2b7b0d9d79d69d59d49adac2b2fb2e99c9de13b7340c588bac4aba97500947049933e000395177b2d1c39c29629dd9069c6bdb9c5b1f355,
  0x18963219e710b03656373740299a82513d49f03d2c88539a89e8b0f8509a60008ad35432124023e9e710b03973621e9c63883149c596600048d3bcb3109f06b355735bfb89341972f9cdafe9e59e4958ae048d3149e3b309379669e293c88a9dd,
  0x195883d88a8389daad9bdc8159eb9e3b30975b0d9679e293caff8c93959c736134d9ea9dc9e710b09f03606b73945c13e9e945d00024424288913c13a03d73804388144c2ad13f05713d0563497204582c803c82673623f18ab1b8800008ad361,
  0x19ef06a73c00585313d04f8504532bb8499e10003598841449e703a03603c73b21338230d9189389ee0003b6b3199b34f73a21338230b9189389ee34e71d0389ed73824318c13d49f24718f24518d5637373557359ec48c0a19229448759439d9,
  0x107284844c2ad349720b0a99500036134d1449e79f2739945b339e39e206a73c88a9b686881d9757539f18aab233618859ab9e69e71081069ef17773db32b0a13d07297199584803c73b34f73a3557329b6906b1b89bbd88aa3aab2e9ea9dc9e7,
  0x19eb31808e9e39759e5974ae08db91a94807132c96a8d89199e296793c98290d96d9379ae0004853bc8c8b23b2e9ea9aa9f606b3497424258369bdaee177717814278276ad71749f516e07027c7410009f495f8ef9200003193149ce9f3043b0b,
  0x1afd9fcb39bd083431808e9e3b309759fb9fa974b389f98db34974227c7412731d79e8b199a69e1b37b0fb0e94890d96d2791ad2751ab07132c96a939b0d9e29f8b369cb93c9ca000ac2b2f9df8799ab9aa9f606b743bdebdd73d9f3958b0195b,
  0x17470009da00526aaff9458d410facc27f00043132532231a108106008746717b04b2d81439527c1777450061790b58e18dfaf191b17773391c9fd07090030d85cacf9189829ee9380003b639599d35934f34d99c9c427d74472e10673d8f09f3,
  0x1a019939a283498eb3c9fb16f51a84b99a9e8853aeeb0f9fa23f16085413b0402771b52751b49a685098299e9f985100058a4313be381879b3b9799f51421089ef06d9ff348748004b3a10d02d9fe42928a00874600043132532232031a108106,
  0x18bc8bf8be91334c6ff91190aac6bdf83a9af90783891a9e8b19853852bdc815aee9199a6850b0d9ae9ad3b0354a042741ad9799f51429ef06d9ff349749a03a0226e8ec10674732318155f2ce9a4b169a0b14873872836b129fcb39b3d71f3e3,
  0x1b0d9ad3b0a0a87934fb3ba099c49ff07074a0009da00526aaff9459f3107a03a08a07724b39324b40b3ca069fb84b99a9a013d05db109a585c9a4918bd0b169ee990b0798fb1434e73b836b125883059b6a01bd69a2992b3fb3ea0591791298e,
  0x173b06b7439e1b3781db0eb0d13b7349adac2b2fb2e99c9de35474b27700873f42502110874888ab07ad9836588305b399fc71f3e3a0199399283498e9fb16f51a9fab389f93497492771b52751b417909ab19ae1b109089069e8b0faeea0b9a6,
  0x199facfbd83b6b2f359b229bb09f03c13f74fac18a327ba0d9fe8a274d89c99482c1769bb13f27c74e51a16ea0c51bb4282c27c1769bb13f17874d7288e28df91b91c00099d34d9bcb417288df95391c9fd07074a17774527d74485c9189ee34e,
  0x1881854851a0f4b534a5b81fd37c72c81dacfbd83b09c7a0e9bfa049d09bb84e9f603917875100694896db36ad63168db962b419c6acf9c5982966acabd7355b229bb1429f627d75000694896db36ad630d85c9189ee9388db34e6b9b4127c74e,
  0x14532bb8499269b59b29b427d1c39b39c29629069c6b1b89b1790b59ba9c5b0d96e9b0b4338d35935599c9e79ef9ff173753ac18a327ba0d9fe8a275127d75013f74f9e1962b379c6b1b89c9c5b0dacabd7355b22a109f6172752a0c53816f537,
  0x18be8bd911b48ac6bfcb45b44b1b83899e83709f1ad7582739439f7af50003273209cea13009824245406a1282c24624023e03c14175690031506b3009a19921747521737539e1962b37b419c6b1bacf9c5b0dacabd7b1e9aa9f617675404fa11,
  0x1160a169fa8549f98513497429ec9229439f4b498f341da1573da139589e49e39eb31808e48d3149e2b36ad631696688a9ddad9b2db049751767549e19f213b734b209c535474b9b6394249b3f941b3e917a05a149125d03888bc5ca37f8bf913,
  0x1a1ca1906b03c03610b765229b12a1b48e0aaa1a322746a1731b763b01b4a9ad3b6325319a18177a1900806d7642139b39189ec9150003b6a1817799b31b76386226a9f48f38ef00031a3199cea1721391838230b9ee93834e6b913e9e975623f,
  0x15969c89007648d483b95883881db5381589b999ad9870b5297586da248aa38f99d325b51a19a2217776617a9a624671da2134f1baa2058b30bb509c691848c0a1b4f9ec9159449228759439d99e1958b4eb4dad99dab4caffb4b8aa359a1ea1d,
  0x199b00810976808d98e94896a96d96793c93d9cc99db0006b76705f9a5881a2985413b040a28849851a2734f1baa26a1b58b30bb5748e0aaa1ab5632227c9189199439ec9154800869169f431a75ab4986b41da1586a765b55a25970b549cb9ca,
  0x1006af6a31b20b4f320a30a2f8f1a2ea2da2c97b76886f8be8d48b095883888ab58ad9982b4c942ae186da24a2ba1897910699b48676990f0a890aa2a907a2791aa1b919a1a91632227cb499438728d89f485e98286b8ef9ad3b0319a189799f5,
  0x1ab7bdc82c356b5b242142a3303c24076c17a834b5a82424540623f403a1245805882c354321240a3214176b01d41f26a9439dab28a179339b59b49b3486769abd7671777668d4afdad98d8b598dbb52870b4bb2438f99da1ea1d9dea2210676a,
  0x19ea86c1ab9dea2200517676f0099e8a169fab5aa34a389d69d413a76da37a36ab7bdc82ca35b5b14203c13e76e05f88145b2cc13d3ff55e17d24076cab7b1b82c356b5b24284e03c13a76d0099a7a16b5ca3423f3fe45a05d44c04113c9e976b,
  0x19dea227700099e8a169a69f9b182d3a39a069fb84b13e76ea2959331fa27a1ba1a32227d52a14821081313d52326b9339b59709b496f9b396e9b097a90ba26a2190a9af9c2907906b4e06b767b5d8db8d89db90485e9829ad3b638f9c09038d2,
  0x113f7710099e8a16a39a069fb9a69f9b38b55a21a26b54970a25a20b579f89ca9cbad631548008648c0a117676f20d15052e29091a9199169623142589c6943b4f9f7320757bdd76a8f0958bdcb4dad989bb4c7879d2a1fb2438f99d327a1ea1d,
  0x1000876ae7ae29d900727600927785e94286e42502286d4c04b91ab10b772bfba1386eb15b133883169663542c84590579f33150d94b534a5b81fd37c2fb90690591493789b8d4ad9924ade98285e450049b0c000a2b381a3a319b519ef03d008,
  0x190f0a890a177098ae1a2a907908abd337936a27a1b36173ea1a32227c13b047995a255886ef86b91a85c9199189439169159f4b4931a75a41da1586a772a13b3381d88ab5e8dbacfb4cb524c10f9007276b4bb24395381a3ab519ef03d320773,
  0x1320773abd77713f77103c77095881d88ab5e8dbacfb4cb52b4bb24b2fa3ab519ef77900696a96db06909b609143592db92445c0639d500099d27d94a9be16e06d03d13b778be1b0a13b047971995970a259ca9cb00039599d27d88903d06b777,
  0x131903c13f77b0724652e713c9e940556819382523f1832471882451862411845612d5b1d2d6bdc13f06582c3603583259e703c45d77a0b097a949ae9ae82e445e06db06b603592db45c066b0b0564582c813b7781770a1af6a21a319c2b20b4f,
  0x10be3590b53610c703d4719bd8df34d74cb6149333549933e91c8d88e0994b4e17773391b82cb2f32531914207177dbe145d77a81d82c36035832584e03c13a77c18d244a3b16c5632de5552b1b1d2b2b4ea06a399fb45e06c45004982c35a34c,
  0x12b11ab84e9f69ff31577fbfb9cd9f3afe86e3150d9958b154b534a88ab035b81fbbd03542c43482a985e9428709d69d4b4ba2b3252b11ab09f03913b77e1868822411842471885612d52431695552b1b1d2b2a3845c0639d513a77c13f77b35b,
  0x14c07809f38d431577f95881db4dad9b4c942b4ba2b3272b1a239f69ff13e781000876ae7ae29d9945a1310da07a3fa3e860276b4c94286eb4b3271ab1084c0780009a169fa9f9245406a1223f4038818548513491fb919916b0f753a3da3c3b0,
  0x1ae6be2bfcb62aaea400099a89e89a635521c9c63200f94c0780a179339b55be21134e6b9a399fba0613e78113b77e9588709e1824b53b5eb4a942b4b3bc8c8359a3a2b11ab9de03603c782bdebdd86a49fa118539a89a685035521c9c63200f9,
  0x197c839b64812b4daba85785e8e41ab0a5785a4106c9f0aac45f2e4aab7829b634c6ff35a23c3582312b06e127d77907177d942394249941917912910972b0999932611a86f85e8d08e78a78c15d03888bc5ca37f8bf1ad7589131a792337d8be,
  0x1173416a4317ba45a44a3d3e300027c24717413b07027578e42227400a8a38a58a49c389c81427ca4346c98185b8170003aa2b08a81aa1a6a420a578b0254262808d388eaf29fe99100032232031410e0097864720086d032d6e41ad4412ae46b,
  0x19999c194b17708517908790495bb2b98b90334831417a1740717920b217676793cad678fa438d89c1a0b27578e9cc9c0a0a32431b24717413b07027c7908e3098ae1af6a438d8b6581438f9c0a0a31b27c27407006d78f4f216ea0c41417741d,
  0x12840717929179359259db9fc8d83592d4904a349d498256118700042941f3c138fb6834c3482b324721286c1ad13ba4700332479385d0daab48584b498097fb673435b21f23762f547b0791700068e017308391b989b6683caaf910be397c815,
  0x124713b070796006a438d89c1ae11770aaaf6a0b908b69000b6a32327e27c27406d795006ae11770aa968908b699069db9058d89049148db81438ab6834c32307027d7948e3098ae1968b6590690591417995679031a26952213d20e96014d52d,
  0x14898f38ef96396183a88b838ac4b588f7abaa349048f098294b9d48f442802b9208f28eba4cb6dbe4106a479ce10979700a9b1b2197a2799dc0bbaea27b1db9cb4929c99c890079527578ea4327d794aee9db9c1904000a49b6834c326323318,
  0x132079a30548508e9149069dd9ba89bb6fa4e81499d34c324318070177799006ae1968b65abd7679db0009c7b6894a89517679800695217707c17907ebe50707963226c3874acd3247938b79db91296c96b34d2b055516b31925e8f5af99fc246,
  0x1106a479ce79c78c27d426814070a5178c27d4261787981777990717929db91291796c93596b92534d2b03592d455516b56118731925f325282869876ae29fc9d924649eb28868a348d810979794b9049d49820072768eba4cb6dbe410ca50a4f,
  0x110c7a1be798e939be69cab72b7106d79f381798aeea54a518149c738ab7035a34d32327a1760707a00068d8a519c1ae11770aa071319af6a0b908b69000b6a38037c34d32327e06d79f79710886a49e86894b8eba4cb6d878a522461ad9cf10c,
  0x12108133f620d3f58f0873891955424023000008a5cbd517907ebe50707a034c2b132227f55416927b3e51773e471e3ca00679cbe82d45611858259a832079a9d58d89faa38b76a58a34a579e899e9d79d444703900055c8c3a49b70be4a50a4f,
  0x1907908000388a4ab00a5d7579e49eba31ae9abdb799dd87289bb6f97581438f38835a1070700081777a412d51625120c705afa9438d1afc97697730e07c974179087bd48f0872a5c48c3199fdb2ba4d86741d41238fb7034817a0080717a33f7,
  0x1a510717a3872891be82d45617a695e9558774138b67a1a38aeea58a34a579949d79d4447039b7ba5c00055c8c3a49b70be40a1a4f7a717a32072e9fc324b408248f0b5d8728919559e89fa877a37000b7a23e1070085617a600696990aae1a31,
  0x1b808d89e8a54814b7a3c1a49a5fa0424823e1ad979b7f03700910e7a900489210d03297dabb42b2933147869feb7cb7e9d8836b7d89cbd6bea814597a4b27c10e07006b0091757a8757b7c9d8836a20be99a198e939be69cab72b71a5d1777a4,
  0x176e31425b27b3e5a6232027771e3cb42502410e7a9be6b72aee93bb76a5482cb7a3c1a49a5f35ab812b323e1ad97984e0a106ca320090707aa0048ed10d02d10902b10702a99142928a9fc324b409faa37a36a05a61983a6097aaea1757a8967,
  0x106345b05c9d6b84929acb2b08a81aa1a69cf8c51a27ad7869e59e4b83907a31a2aabdb799dd86889bb6f975071470814a49a6535a009a64bd5be50707aaa5db4282cb7a3c1a49b7035ab812b323ea6384e0a1a320091767abbe793998eb82be8,
  0x113e03c23f7b20d48420a09593464af0c9a407bb3d98e98a90a2a692f547b07e07079b1787aba349d4a640087a7b8aa68a58b5abfd87ca3891084d03d2d1994b1b9a3927926a0f9a499e981b88ab1a67b87b868abb8513f0650a578b9899d745c,
  0x18370710091797b5786868b8c85e932ab50fc846b8b0a0a6b9237b32b121c3540a292e5c521d910787a443e648c3198e43c13beac28a8a421798c50710093887b40cb1a678b817a6a8e43aa2b02ac8a8a420a57b33fea1113b3fd81d82c142140,
  0x197a949af649233448d31abed98838821db93b92987b03994b919863540fb99eb901af4748fc8b1628a713d9ab483fa6a85789e8178e4ac21b0a42979071a7032ba6f4910b4a6ebfe8da4ae97fb67367b133887b4b8fb8e856bfab8dbe37533e6,
  0x1a3c4c24c04b40091ab7b9bd5be585c963910b4299985e1aa7b7865bf092ab86b85a701774701797b5a69be283ebc9bee009a74bd5be585c963910b4299e981865846bf084392ab86b858eaa70befbf9bee9790711aa7b76c0adda723833119b0,
  0x1000354878889a7890f7a8171a77a761d4b9cb82b9ba64941917bfd986965a6d935a67b9ab991ac6f29644c510f8408eaa69327293a750a534f83f42a03242802da519108b1bf1aaf894a7497cbe3892815acf97d994abb314786b5e9feb8c71f,
  0x1bcb82803c84c2cc13f05e13b05c55e18100045b35634232732332088903a0382477bd05fb0b05d000889a33a7b32598d91727a4529352471739255572ba3596b987ca5781c84a44703b8673c134ea7a31b2b3bf2a09a7903813f7bb2bb84ab38,
  0x132d35b6c94930b7a05a7da61ae19831750a848730b38d32548f31d58a1b898d5921ca27a4522477bda7b13f7bb9a3a0fab18b183e83b93b838a5da51b58b09a0b81c99e8673c1b6d35682032732432332031b2b3bf29e710ea7c0380091767be,
  0x16cdb3fa054cc38ca61b0298339533638d324ad62f1a4e4990c447a07d1767be31a26eb0502a8ec32629230e25395795c8d388e32278632d29ca7888ab0995494bb3ab7b99195b9fe8e4a66b6da82ab8a81bf2142a80a7f3207bf383a7ea6838f,
  0x10369ed81f03aa11824aa913f05e13b05c82ca35342a8714003845b7c1383a7ea6838f7ac35b6cdb3f4cc38cb02395336358a86a85a84324ad62f14990c447a07d994b7ba4e8e4a66b9eab832c32430f99ca83a7f1777c0383a7ea6838f7ac35b,
  0x1b7b03d2d18eb376a8832499ca09a80a5e45a7c36b913e7bc03d2d145b7c1a05a619839b2a6017290f7a8be6b72b9f94193bb09965a5481c99ea688e9a89a5fa88a7a2b39d09e710eb7f03800935a7c20099a7247187a37b5ca362413ff23f7b2,
  0x1af232d29c3207bf99188ab9fa78868b0994bb7b95b0008c4a89b709a9878a52bf2142a80a7fba376bba2ba188824319388056218f569195aa9aa835434232c32732123eba02477c4be717474e93a27d1d4939b82be86b989c13e7bc93b994b1b,
  0x10369ed7c8824aa981982c81a246ba035b7c9bcb82800035b342889a3303d7c876da12ba2ba114587aa8c81b356b5bba003c7c745293a9cabe86c92477c413f05e45a7c381935a7c2b9b1777c030e253326292b0502b8f28f4108a8b020425278,
  0x1836a209a4ba79261ab7b9ba68eaa69be99a192dba5841ad20a56ab83f98e8568b0ae3bc9939aeaa649722af44197cbe39ca9672b123c941a51815aeeb719659945b31f1a54a6899e8e938db9eb3bb7f00935a7ca406882a12880881ba45622dd,
  0x12af441838b644c310699e8e9a89a5f35aa88a529d09e7a50a5e0380094257cc03242b293894b3a9fe3217c732618e2467c95622dd0369ed7c8abcaa997d82c9a981a315ba000935b7cb86402d88fabc42928a9fe86897db279d898fba313b7ad,
  0x113f13a108a50a7f1767cfbe1aab76e320277358a86a85a847ca4257cca559f8b9ba6438ea8fa8ea8d7cbb9f84db09892b7b97db84b6da82ab83152b39aaa80a7f13e7cd98c02d3247c2894b3a89397dba39a3b561ab7b9a0fba5ba985683eba8,
  0x182331a747baa88aa14868844b279d8b7e98f5572baa90836b7d9fb87c381731993beaa78a5717474ea279a3ba627d1d4939a67bce9caae383caaf9b893b838a5d917a51815aee935a06a39b76b1ba5492599e84a44703b8ebb70358a882b39aa,
  0x132593bb6006d2fa9dd480086b041767cfbe86b903d81f03b13e7cdabc97dba32af441bfd13b7adb48b4499f927a0f9269a39a499e2b14421ac8477b9865846bf092da6784392abae84292cbad840a698eabe2bfcbacabfa74837009baba3b173,
  0x1a5e1ad7d36c0bedaddb92a72b91a6c9109811af0f285785683d83a8388159c1a0b0004bb1b01aa1a81a6a420a5a916c0adda72383710bedb92b91b9093bab4b48857a6aa690a135d855989bb0b8dbf3be0bafabfbaba7497583706c0091777d1,
  0x10701af7d570dacf1793e68fd8dd8d675270f94d1ae85d7d31777d1a91ab4a6a8fca69af8989817b66bffabfbaba7483700906c7d470d988a6f987a6ea91a6c986a6dab4bb2a6a8fca69af8989bb1817b8ea51acfbf3bc9b8dabf99e8371760a5,
  0x1bf59758371781773837d771106c7d417670dbb2a6f988a51bf4a6e987994a6d98699ebb1a6c9811af7d5a74a91ab40a1366bef8178da8fc855a6a89ebf9bab839aaea9311f38e70d8ddacf8d694d1773e41793e6a9275270f8374c64c44af383,
  0x149233431b098487311b8348f323b3049032b07070939524a38a228b925c622738821db0337c1fc5b81fb3480dab913561063540fb8d98574c237389e988a6fbb2987a6ebb1986bfe8178da8fc1abb6735e9b4bf488bbefb8dac4856bfab5dad9,
  0x110686a3f251712d1093f020c705afa9438d1afc97730e07c48c319b2ba4d962b8992a5b9a95a949596c0bedb0292f9763957339948f0999ad9930a5c975a729fd000ac23822b31b01778c5008bb5bde8f4bb4747a139e448d31a9e54812ff9eb,
  0x1247187a3782c56145ba353422442401420383247dba9632e9659474c7a8d7d93250b3491326ad63288ff9ddbdba05994a6199e983b84884bb6a1ca7c38c7daa4106c9f0aac45f2e4aab84c2d4a78561187b1b883000821ab8a8735b7d900c928,
  0x1ba6b09ad996592d92aadc92cad2a6799ea69975a68b84929acb3822b08a81ad1a6a1c0a20a109e00835a7de7db24117d9a7b5ca7ba3684987c14587aa8c8219a9820a87a8a03c7dd03042a28baf99200003273149cea974031407c123e009824,
  0x17e01d496f9dd906bdb3597d99949999ba975a4e98b35bab8a1c0703247df00582bb5f828aab7dd13b7ad1ab10f4c411297096fa4e325746a97a139e5b839eb31b0989e4907a2aae9b65abdb799ddb26a2738c7da941bb5910bdba7888ab17926,
  0x181935a7de38c7da2b1442a78bb89a392691aba6a6792aadc92cad29dd840bb58eab8ebdbbfa972b8db1bbf599e8373821770a41ad7e16c3874acdaf98f7bb4746b839cd9e431b0989e5b6990890788b812bb7ad98f071fa98b6d32517700806d,
  0x13c3a181770a106d3267e32838f986920e6c495f8f7bb47469cdb8c9334c41108d0b88adc932bf68e588b8eabb9ac48f0bfab5dad9bf59751ad7e18373821770a43257e220796ca9996b91434d72587c888a375601888839709caad67e03247df,
  0x1bb5b04a5c38cbbb10f86e932ab57e13257e291a962a2796384692c92aa67961843bf6b488eabb9972b098b1bfcbafad9bf59758373821770a47e549e247187a3613a7dd87c99981c8673599a9820a8710b03803c7e43324930bbb8a964000596,
  0x135e9b4910b8d9999753827e6bbab66bffbeea9a7d2ab48178551aba467e5bf7ac683dad0b62aae1773827e600582b9f0aac828aab7e4945a97a133267e3ae87d934319fa2959331fa78a219c234f1bab10a269af57f2f297096f9069ba9dda4e,
  0x11ae6f292cb9a8ea840a70bf731425bbf9a62bbdabf1ad3ea1793e6a928370717537e932b4910b4a6fa6ebfe8da8171787b6a6a97ebba0a135e83f9b4bf9910bbdabfb8d8373830717527e832b07079b4910b41787d7a6fa6ebfe8178da1abb67,
  0x129d34207ea4d03d471bbfab50f1963846841bad8438ea8400004463c18aa3aa34f2b32488a8a421798c507103a0a47ec03f144bbe82b88613b039000142a9b07a97a950a4d963b85a708e4ac22b31b0a4217a9be16e8c50711787ea6c1b97b98,
  0x1bba8fcaf8bb0bffa9d839aae32d1ac1aa0a57f079b787a443e6000070a9e0cb1a678b4ae97fa467ec2b121134e0991787eaaf1a729fd3837e8910a9b8d897cb44b4e7537e9bf7bf9a9abeea9d15d246a9c15c24315b24115a23f15954a2a2b18,
  0x103a03613b7f4be1aab8262cda7b000a3514484e03a03613a7f30514522b8140a4106587f87e45c2d387d00088534f8890377f26c1bf092ab861aeaa1a6b9237f032c29a31425b1ad3eabbcae4b46aaf1ab3e8a62be3a92837aa07d5a9fa91ab4,
  0x1b4ea39b0c00082184f32413f7f6a3b1879e8b3c9a69e19fb03d2e4a39a0645e06c84b13e7f313b7f40377f2a29a21b7db1198e970b54aea9cab9cbdca9eb7182c38d38aa5f34f32427d17aa090709b938f7f52d103c8262c445b05c9d60009a9,
  0x1b5748c09c480081a7da259db9cb9123190e496c4b9780a9732611a4c6aa2a967f59709ca917872bdc934935a9e93b85e82c4cdc0034fa81a1d9bc9f5142a7c9b90084c47f8066881aac00014484ebc0b409e8b3c9a6b182d3a0684b9fb03d2ad,
  0x1843932bf6acf8eab8e994a9e8b1bfcb45bc3bbdabfbc28371ac0a41097fa14c20e6c48b48f7af9bb47469cd8f0b8c88aabab4a86f86d4c24c031a3141ab0084c57f97b223e00999824716baaaa37997baaa36ab703d2dbbc013f7f6a21a26a20,
  0x1aeebdc934935a54a9e4b9780ace4cd4c4c00314a1817684e108b7f0083277fb6b12af43c930b97a9038173198e9b8917935aea4c57f99678e594188b965ac4964aba3277dc31975a71f8cc25293b933bbfa5d8d096292e85cb89b88b87b86bad,
  0x13427dd87eba199fa9baa8a35884a8703c0387fc7b223e00999824716baaaa37997baaa3687ca78a26b5703d2dba2534f7f8a2197027c00a273412a2048c09c480081a7d96d2751ab93d3190e42791ad93a9399db9cb9b89ca912bc091793b96c,
  0x1a811ac1aba09a7c00834f7fe2e19d713a7bc9a556318e24671d0387fc03d2dba29a21bc034f7f8b5497027c00ab7d993bea98eaeab9cb8a9643277fb93a939b8293b917aeeb0fa54a9e934935ace4cd4c4c00314a18a09108b7f00813e7fd29d,
  0x1ae82e4a90a99914924a93ade5c521d5b91fc45e06c450049b0cbf78ba910bf9a9b97cbe3972b6403c6b97533cd970000595a6534e94aaa313f06b03a27d7ff0941707f848730b9388d52b1211b71a5d9178d885c935a54a9eace5be4cd4c4c00,
  0x19328d08468ea1097fab9bbfd92da67843b87b86badbf697291089cacf83f99499fa9ebfabc297caa0bc4bee0a41ac80011a3277808e588b5348cf8ce861acc252bbf8d01097fa8468ac4c63838448434afaa4a6b9237b32b11fb92e5cba9632e,
  0x1a90381731bd6bea93b89cbdca54814bc5b9ea8899ca09a80a5e03ca4f1758037a7b5ab8aa68a589d79d6b84aa5b70884bb6a83a4f13b802be717474e27d7ff93993a93413e7fd34f7fe9b89ca38cbbb7f98e588b812873933430a3eacc252bbf,
  0x117a006aea61f3a362b3a162139c61d39661b3950009799bb4938062dd56318eb3e4c6aa2a96aa71db327757106747a1731b17331816b5572ba8349fba3984aaaa88aad9b7e9d8b2798f83627d1d49cabe86b999a998baab7d13d048997a14844,
  0x11adb00a10a809b906b00827c808a0c53816f537881ba4b3e4c6aa2a9632d13f74e49380681dbc7b3b94a9be9e7a79037bc63906293946233913aa34530e2526253920a23d9a623422a36273937ba7f1a9203a3cd3762f47523e006e3d37863d7,
  0x11819fc8349a7a17b7c9f8b8aa68a58a34b5ca379a058b30bb072413ff45f06b44c04123f7b2a7b3247dda369b08249cb91296c96b34d2af451048a11849a05a61983a609b2bc687c88aa78ad981da5781ca9b98f000bc53823769a9878a5227b,
  0x1a86a85a8432598d325747a13a9788ab7eb7c9a09d8990ad95931cb8fe58b1b98975851a798f35a80927c80887ca78a5781da9b81c000bc5382a82884bb6b00a10a809b906b00827b80a23e96538f32ea689478e9b31a7935a809bdebdd746323,
  0x1ba5ad2940b46aafa9d838bc2bc80a5386b1b9c14c611d000bc537634e99cb00a10a809b906ba3235b80d1b09cb91296c96b34d72535880b0008c335b99c889a7903727d80c325b609179359258ebb31a7935880b20796ca9996b91434d725358,
  0x1962ba792691aa0f963927a6792d92aba5841ba9bada9b84089c972b1bae31ac800a40bc2bf483fb8da9ebffaa0bc4aae0a480e2af451048a14a11844849a90a05a99a615891ad983b1ca609b29b1275416b21bc627d80c27b80a9a4ba7ba692d,
  0x1986a6da91bec8fcaf8a6a817bf497ca9ebbaac6af7ad00a480e994aa0bc483983f83aaae80f2af451048a14a11844849a90a05a99a615891ad983b1ca609b29b1275416b21bc627d80927b80a35b80d17580313b80293b87ca5da78a57a279a4,
  0x139162239030e252625392a623422a3627393a9203a3cd3762f46293947523e006e3d33aa3457863e10a23d97ba80f61f3a362b3a162139c61d39661b39500081170d988a6fbb2987a6ebb1
]

def certLeftp5 : ℕ := 0xbf9bf8bc9becbebbe0bd9bc9bc9b9ebbcbbaabfacfae4b9db46b97b63aaeb94ab4b89b11b74b77b74b73b6eb6babfac6b5fad0ab0b35b34b1bb2cb2ab28b25b1ab08af1af0ac6aadae3ad9ac4ad2ad1ac5ab9ab3aaf89caa68078c3a9aa9d7d08c37f70ce887a4083fa5aa6997c96287399c7d8108a401f16ab83f99992b8aba407d02b084283b85c92792b87d7c587f87ca8a8d8a531aa967a5d92b9619309318392442418d8247128a6c98991099486e84396596392d84192c840a660aa9b884f93ba5e1caa201db99e550947a5ba59824993a01a559f89b8a53985a4da4a81a9cfa48a319038bb856a3199483f8398e11d482a8688732cc8d22c385e8d82f991a9b61dd88a942a2385c0fa99f999870a1f85e73f89b94083d97c9948aa99474c83412711c1872d8a0088f17a6ba9f293d95f1069589f09e60b299d9b773389b2fe8759d99451d291a9d28c89c79d04159c68c99ab82600a99f88517584c9a336e36522921e31e9a130d81d8d898204299604981d41a1ae32998c98421c2498689799468d488a0a038c70695f85583d9688772576fb8ed9529500f28d883333090c94833235b25f8bd8e78b083e8b993e2f990e2ad92f84104c8738726f42729008da8d88248ab8e083b89b8998b48cc8a98c88c08bb88b8b183e88a8ad8a98a681683889989889288e86888681a84d86285d85a85884584283c83a83783182982782281c81b5973c338a0a01725cb0a07f10077ee7ed2457eb7e73010007dc38f5b30a07d63df7d22075ca4c735b00010703838a34e1424c45c938d0a13562b30a100923e0060707bc32406b7ba16f27d28a7b81f52127bb7b623423111278b1a77857ae11c3703c137c7ac1783c737a72637606c7a57a25c84c53592dc2a44191dd2f43762b379b0a10080b22f538f38837c38a3820370a478775378c1a213f78343010f71f0002473254003fd1852d43562a813a03731500452821042910a3b031e1cc31d2291a81b03be14203c1c33144b92b31ab14236e10509f1ab75a1651080e57574050051420db38127917130f38114210d00940111127c20b0094181ad0392773101654021612aa32e28b09f17025e73f73e0000660700f103d0980bb27d14117813a1ad0860a10c433600138f35b09f7171777312826ee1c106a05504704078700039517613b00672e38f30132559606a38d3650fc06a4233163d338834d17400617617232406c72634d72535c21330c5394170952fb0db3be3612b314235417a17f2c52cd1070fc0a809f1b83d03ea3811ad06d0053df04a2af13d2b73e041b08d25c1a63e50061d242838d27971623f23c11d41c41d2333ed0074ae1ab00325d70f10900617602c0850973e400671f7012db1d43290b008b3560e50b009f09c32d1c338311a1f221e34321125801601100c25b1430a529c02f27c02401409609307a0793092ee0d116f3c71780b80b71dd01d0042740000e323e3b30000943003240021d21d01ba1a81e637a1100ef6f21f420c20b21836f34c35e3673bc2510d00f11112b70a526a00301262800010630832c1fd34a35c2330d90ef1b03762073524541756f008d09508208130530c2fa0023012fd37c1732f706d1d51de11f3862da06714c0083f000928b03001c00d0036eb01700401301b3c16e63c30a26e51a96e43c91770b10af0ae08c3271140dc42637d34f3d71ad3ec6e16e00043156de00743021371f0073bc3b53bc3b01b01a409e3c33b56da0e20e037e3753513870a12a413903d24c10614c2836b746f3bf3b821378671e0d03423b63aa1ae6d74224254244211780fd0e847436a3593d83d647375206b1c234d06e0040120113c83ee02202114110d6d06cf1426ca03c03a35934e6c900900518b06b06a2dc00114503b3543480202741430083cc3ca10512510f0fa4cd20a02610b0003cb71e20c6c110d00d00510f0070093e81ad2130cc0cb0ca0c938f3c43610410580552a92c434813e6ba0370650506b92ed1ab0f80d535636634b35d0033453ad3a73a039a3943dd3c67ba00a40b00940a4084094071ac1e31e175203b0640632a403c0390093d216a1683593424470013d12a335b3426ac46c3464483e178620f69e
def certRightp5 : ℕ := 0x8354c0ae4a6da27b47bdabd1bccbc1989840bb39108562aeb47b98a69b96b95b90b50b74993b78b75949af0b6ca40b63005b46ac5000957824984274b29753b23993006af1835aedae48738348438e2ac6005ab4ab0815000172aa6a9daa00093c345c30f005a9aa69a5b98983fa2788a81a071920a933765b281783a84196183a0a455492c83d9a3a0f84387f31488187d84ea51a4b1ad9f893b92a92c92ea73a402ad2a79105d1361981a6983f97c87192d94191a84692a92b9610003239ca3569f80a1323a28326a5455c32e38ca5a99400aa5694896793ba489849fda4b34e99c38aa2aa48a4683f90881598983a8e25959f099999955f84f55d89b81558585c9e135a99f9829ea9624c082488a85e0008723149108b083e83a9720008d807118736035a3245602b395532113e9b69679f795d8d40052b33249e09df0719854809439da9783249629d39299d19ab27396298235503627881d9ac23f0389a44c34c15c65c438a9a258b82499f99e44d14013f9942773184903259855c45d188a17a9788f095832038e20f8698da8b096995751d31895495395138289c8304930989494929470039118ea8b194087590c4818db34893084345082486821027406a8fc83889b8428e183c8d80008b58cd8ca8c98c109e8b38568b08128ae8aa00a89f83983706c89388f87388788487c0021aa85b85984684383d83b83883282a45d82381d00032e7523b53421763836f27531ae1790710094471773813e410923e34c34300971e3825bd23e38311c3d000413a3c135632411137a23314237631413a0705cb16e0a145a3420a10390b80b73250712a95bf3c60a538d5c93592b00031ab1a34c75c73c33881771ad0064c438d38807006d10d23337a11135b03d27527d06f37c34217910603749147a3b538a38238f3880a17853d73e01791a400509f29c6cf3df3e800932723f23f24356035955113e03c48d2740002826ee02c3bc48f35759338b34934c4b91ab0703555914cd32527d1775c74c21062b310924701734c10724313c17434938842500606f3821766eb6e02413582b372e6eb27327c03c42448631524324155159600313a17200310903d3ea14109f4ba0014863262b300524514227d31532132c49803839536114227c1ad17500321032145f45845044c3ea3ed3aa1ad14200810700058859432d32e38f5c54c009f27759178738d35517617817a17406b06e1733590374bb5be3821412774865854b400038134d1ad35624724555d45b35735548e48c31b03b75338d2b309f13e75314145000545178727948541831571f17459528a00000a1a538f5cb35b2732755c97871ac34f3460a44191af00417217842931431a71f1763ca14345d3585944911715bc4b917317516f4925905ca4c73773895b300800541c41841300771e00300942b42610f10d17516f17317148647a37600671f17a17116f59741e10a32000431838e3bf6d717148449006a27b27758a58459d5c832531b3152a72ab2a92ad4c35b95bf5c53be41234334f4c534d6e631a0004183dd3c614348549137d5b95bf38c4b44ba5895c83805bc2b200607117517317116f48448748106c06b06f38100648000259459638f4c735845d52d20e20d06e32742b41e41314320b41d10810b41f0001a70000a41a30074cc00000617517116f17349138d37c1794c54b417b6e178727c10d1063210031aa69e6cf3cb3c73c13b60003b63151ae0a23c93c109f1a91a54c64c44b84cc00334252144730f00c20f52c3610093c23c03d27ba7521ad4af3bc3b01b01af27527b2792734233883810714c04b927f06f1ad78600259135407010c10910771f20b10b10920d00832c43014403d14113d35b35424624414024113d13b45e0363d23d135934e42400552821021300732332c32432100020c42600400210f00020e1af0041090003cc3cb3ca71f0073831a91a71a51a34cd3c84ba13d14113b44d45935414203900145d45213f4650071a91a54b84c14b54bb0a00a33bd3b73b43b13ab1b162800027a03c24624524124323f27727927500013f13d13b4462db00124224924524175234e2a403c14503b75234823f2b04ae2b17bb000008534

def expandp5 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 2066 then sym :: acc else
      let shift := 12 * (sym - 2066)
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

def fp3 (x : Fin 5 → Bool) : Bool := (4206938112 : ℕ).testBit (tableIndex x)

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

theorem lowerp3 (s : ℕ) (h : HasCircuitSize 5 fp3 s) : 7 ≤ s := by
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

def fp2 (x : Fin 6 → Bool) : Bool := (18432371260404006912 : ℕ).testBit (tableIndex x)

def permp2 : Fin 6 → Fin 6 := ![5, 0, 1, 2, 3, 4]

def permutedp2 (x : Fin 6 → Bool) : Bool := fp2 (x ∘ permp2)

theorem depp2 : ∃ x : Fin 6 → Bool,
    permutedp2 (Function.update x (Fin.last 5) (!x (Fin.last 5))) ≠ permutedp2 x :=
  ⟨wordInput 11, by decide +kernel⟩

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
    ⟨wordInput 11, wordInput 0, by decide +kernel⟩
  have reduced := gate_elim 5 permutedp2 true 6
    depp2 nonconstant rotated
  rw [eqp2_true] at reduced
  have := lowerp3 6 reduced
  omega

def fp7 (x : Fin 5 → Bool) : Bool := (4039147520 : ℕ).testBit (tableIndex x)

def permp7 : Fin 5 → Fin 5 := ![4, 0, 1, 2, 3]

def permutedp7 (x : Fin 5 → Bool) : Bool := fp7 (x ∘ permp7)

theorem depp7 : ∃ x : Fin 5 → Bool,
    permutedp7 (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ permutedp7 x :=
  ⟨wordInput 7, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp7_true : (fun y : Fin 4 → Bool => permutedp7 (Fin.snoc y true)) = fp4 := by
  funext y
  revert y
  decide +kernel

theorem lowerp7 (s : ℕ) (h : HasCircuitSize 5 fp7 s) : 6 ≤ s := by
  by_contra hsmall
  have enlarged : HasCircuitSize 5 fp7 5 :=
    widen h (by omega)
  have rotated : HasCircuitSize 5 permutedp7 5 :=
    Rename.relabel_size permp7 fp7 5 enlarged
  have nonconstant : ∃ y y' : Fin 4 → Bool,
      permutedp7 (Fin.snoc y true) ≠ permutedp7 (Fin.snoc y' true) :=
    ⟨wordInput 7, wordInput 0, by decide +kernel⟩
  have reduced := gate_elim 4 permutedp7 true 4
    depp7 nonconstant rotated
  rw [eqp7_true] at reduced
  have := lowerp4 4 reduced
  omega

def fp9 (x : Fin 4 → Bool) : Bool := (63616 : ℕ).testBit (tableIndex x)

def rowsp9 : List ℕ := [0, 3, 5, 6, 7, 9, 10, 11, 12, 15]

theorem rowBoundp9 : ∀ r ∈ rowsp9, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp9] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap9 : List (List ℕ) := enc2 4 3 (rowFun 4 fp9) rowsp9

def packedp9 : List ℕ := [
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

def certLeftp9 : ℕ := 0xcd799b00653bdf86af6e18c0193f21e05c857faf1e02c838ff17e2ec5989f19e31c0f8af0d618c4986ef7619bd982301601bf57e2f5df4bcf78ef15ad0044d49c4b93980125726426e1a8011c24e6a6c099b44ea260019a1554a86bd86d19c2cd36a9106eb98040740e603cdc88f0103340a825044708ee8cd188aa5501b310cba966b3f5ae4debda5b934000e69042fa018729982d858c4c2760ceb2161afc5184dc0184309684d0e20e0dc1692322baf4a6c820695e2c8e49c92000c0d06c915f2b5ccc80310820c410815fabfd79000642c8191a685c0b455f2ec601234038015f12287f8355eebcc1c488
def certRightp9 : ℕ := 0xcef99f00b9fc857fb0ce2cc0587c1a62fc5d7bef5de207590318605bdb80f1a632beb802f7619c4a1a2ff61ac3019b03de2bf77e6f6323bd779ef1b000cc0140028c4024081a8983283383426419a000658098b2e40662a48cd19179b0326e9b5c6b99002b581c0ff1fa33594a610d400c678d1196cb59aa724e0e79ce0074b6b7165939000735789b300724500937534660c9aa252ea4d32b91004b256286b000804040ff202d6daf83b20240db5362000a8c830021a7245c3beb0095ec1c86dbbeb440300026a4cc9892f2776b4cdc8838e714e5b865a8b315fcbebbe4e4e603639ed540200120f6b41d323

def expandp9 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 1504 then sym :: acc else
      let shift := 11 * (sym - 1504)
      let a := (certLeftp9 >>> shift) &&& 2047
      let b := (certRightp9 >>> shift) &&& 2047
      expandp9 steps a (expandp9 steps b acc)

def unpackp9 : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | steps + 1, w, acc =>
    if w = 1 then acc
    else expandp9 3 (w &&& 2047) (unpackp9 steps (w >>> 11) acc)

def certTokensp9 : List ℕ :=
  List.foldr (unpackp9 64) [] packedp9

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsatp9 : ¬ FormulaSat formulap9 :=
  check_sound formulap9 ((List.range formulap9.length).map Nat.succ) certTokensp9 (by decide +kernel)

theorem lowerp9 : ∀ s, HasCircuitSize 4 fp9 s → 4 ≤ s :=
  size_of_unsat2 4 3 fp9 rowsp9 rowBoundp9 unsatp9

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

def fp8 (x : Fin 5 → Bool) : Bool := (4291332096 : ℕ).testBit (tableIndex x)

def permp8 : Fin 5 → Fin 5 := ![0, 1, 4, 2, 3]

def permutedp8 (x : Fin 5 → Bool) : Bool := fp8 (x ∘ permp8)

theorem depp8 : ∃ x : Fin 5 → Bool,
    permutedp8 (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ permutedp8 x :=
  ⟨wordInput 10, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp8_false : (fun y : Fin 4 → Bool => permutedp8 (Fin.snoc y false)) = fp9 := by
  funext y
  revert y
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp8_true : (fun y : Fin 4 → Bool => permutedp8 (Fin.snoc y true)) = fp10 := by
  funext y
  revert y
  decide +kernel

theorem lowerp8 (s : ℕ) (h : HasCircuitSize 5 fp8 s) : 6 ≤ s := by
  have rotated : HasCircuitSize 5 permutedp8 s :=
    Rename.relabel_size permp8 fp8 s h
  have nonconstant : ∀ b : Bool, ∃ y y' : Fin 4 → Bool,
      permutedp8 (Fin.snoc y b) ≠ permutedp8 (Fin.snoc y' b) := by
    intro b
    cases b
    · exact ⟨wordInput 7, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 7, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 4 permutedp8 s depp8 nonconstant rotated
  cases b
  · rw [eqp8_false] at reduced
    have := lowerp9 k reduced
    omega
  · rw [eqp8_true] at reduced
    have := lowerp10 k reduced
    omega

def fp6 (x : Fin 6 → Bool) : Bool := (18432371810159820800 : ℕ).testBit (tableIndex x)

def permp6 : Fin 6 → Fin 6 := ![0, 5, 1, 2, 3, 4]

def permutedp6 (x : Fin 6 → Bool) : Bool := fp6 (x ∘ permp6)

theorem depp6 : ∃ x : Fin 6 → Bool,
    permutedp6 (Function.update x (Fin.last 5) (!x (Fin.last 5))) ≠ permutedp6 x :=
  ⟨wordInput 11, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp6_false : (fun y : Fin 5 → Bool => permutedp6 (Fin.snoc y false)) = fp7 := by
  funext y
  revert y
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp6_true : (fun y : Fin 5 → Bool => permutedp6 (Fin.snoc y true)) = fp8 := by
  funext y
  revert y
  decide +kernel

theorem lowerp6 (s : ℕ) (h : HasCircuitSize 6 fp6 s) : 8 ≤ s := by
  have rotated : HasCircuitSize 6 permutedp6 s :=
    Rename.relabel_size permp6 fp6 s h
  have nonconstant : ∀ b : Bool, ∃ y y' : Fin 5 → Bool,
      permutedp6 (Fin.snoc y b) ≠ permutedp6 (Fin.snoc y' b) := by
    intro b
    cases b
    · exact ⟨wordInput 15, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 11, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 5 permutedp6 s depp6 nonconstant rotated
  cases b
  · rw [eqp6_false] at reduced
    have := lowerp7 k reduced
    omega
  · rw [eqp6_true] at reduced
    have := lowerp8 k reduced
    omega

def fp1 (x : Fin 7 → Bool) : Bool := (340282061496063090442141606855672070144 : ℕ).testBit (tableIndex x)

def permp1 : Fin 7 → Fin 7 := ![6, 0, 1, 2, 3, 4, 5]

def permutedp1 (x : Fin 7 → Bool) : Bool := fp1 (x ∘ permp1)

theorem depp1 : ∃ x : Fin 7 → Bool,
    permutedp1 (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ permutedp1 x :=
  ⟨wordInput 39, by decide +kernel⟩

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
    · exact ⟨wordInput 23, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 23, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 6 permutedp1 s depp1 nonconstant rotated
  cases b
  · rw [eqp1_false] at reduced
    have := lowerp2 k reduced
    omega
  · rw [eqp1_true] at reduced
    have := lowerp6 k reduced
    omega

def witness : Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [12, 4]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [14, 5]⟩, ⟨.and, [10, 15]⟩], 16⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fp1 10 := by
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [FanInTwo, witness]
  · decide +kernel
  · decide +kernel

end PEqualNP.Outside.V_meta_107788__k10

theorem PEqualNP.Outside.V_meta_107788__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282061496063090442141606855672070144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282061496063090442141606855672070144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_107788__k10.upper, PEqualNP.Outside.V_meta_107788__k10.lowerp1⟩
