import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_107929__k10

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

def fp3 (x : Fin 5 → Bool) : Bool := (4293590208 : ℕ).testBit (tableIndex x)

def permp3 : Fin 5 → Fin 5 := ![4, 0, 1, 2, 3]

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

def fp7 (x : Fin 4 → Bool) : Bool := (65256 : ℕ).testBit (tableIndex x)

def rowsp7 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15]

theorem rowBoundp7 : ∀ r ∈ rowsp7, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp7] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap7 : List (List ℕ) := enc2 4 4 (rowFun 4 fp7) rowsp7

def packedp7 : List ℕ := [
  0x134f92423f7ea28f9239229219203aa1ad0a57e906014000591f44c39813b04f13d05744938444b38d000550b1491d0397e100b2b551c91c2ad5842af5852a95822ab5832a758191b1ae59291a0a59191c62109181c520d1c420b1c3000212917,
  0x123e03c1417ed92b04b13f04a13d04913b04844637f00034224023e91d03d7ec92b04b13f04a13d04913b04844692892a3a603938eb151435465551ec54e1d792534d34634223e2417eb92853b44704892713d53c92614354514154113f53e925,
  0x100091d93893307291f4523ae9379369301417ed92e03d7ec2417ebb1523f7ea92534f9359349242461427f093304f13f06644938444f39f00034a93293113c93092a3a503938d45106c44a05700034d34692f92e00992d245544243543b16240,
  0x11ad8033e103a92a3dd0393de00056946503c3607fb04e14492b04b13f04a13d04913b04800014293f28f2b07f727d22391a93e57e2782762742721ac93d00a93c93b17859100093a2b02782762742721ac27c7f709814093909713d09613b095,
  0x19359349242468183dc03695237c56921954a1cd00036134232c30f92f24780bbed371b1a373917bcd32d1860095b071f948947110bcc94292191994191a5d05b23c93aa1b01ac0a20a58074829404b91450a57e90005bc5b23b53aa34c0a209e,
  0x11a95a81a35a591991a5ba3b22ac2aa2a82a61b00a5821bed95f18694195eb21b2095bb1f0095b095a0005ba4b70a51ab8207e1b1e394000b1491d92f95937195800795750610f047005373000535431008956009bcf1427f023f7ea92d92534f,
  0x11ad82b00b2b551c2af5852b35879672b02ac2aa2a82a60a41af82800596613f08913b08796545a3c993696296435293593213c92f14282307c1407ef4573ba00035296391d13c9622bb34a13a9229611ab8201af13c4b647b9601a75a71a55a6,
  0x12451e02431df95996b93844796a360b1496924814403a14282dbed95f186917b1f0095b071f94894715d1ad82b4be49694195e95d96891b1a35a51a95a81a75a79191a55a691a5c23ba2ac2aa2a82a61b00a582c2dc35215b9220005c24bf0a5,
  0x18363c997113a93908213d0814583c09643551449310378353c093645908293013e00513d5dd13b5dc96d35535296324614493192f10b83400497010b03696f42635d96e958b1910d53596d32332121100400882f21624096c2155697fb2471e1,
  0x1b221ab5b091996793a9230a50098403e557f22227c5911790a297a9253773422b01ac06b83f04697997897797600010e975bed95f09a4653e394a97497392553551636134224797214383905744b38d13c7efb1e83596435534a91e91d92f140,
  0x127c7f727327f27927027725427525359d44b59343958b41e1730cb99399216f0e4991485414481402990b2a83f3762905b280798e98d38b17498c38315338114898b98a91c1ae0071ad10e946b29b28989988987986985921b27b26b25b24b23,
  0x134241832796e31a14e31412d3201649a09581a314a99fb2db1999cb2c99996d3bf3bd3b73b53b1b2b99709f8438282ab5832ad5842a95822a758191c9670a499600496f99510b03b97042435b41832e4263643210e93150bc3230f2994179564,
  0x184900a27556027355f2795629aa93c17859193b00093a2b01ac27c8489a952f10952d20a9a81b510d0379a7b1f4253569a496d3202100039a695153210752c9a59a420d1b552835510b03696fb1f96e96d2109a39a29a102a99510b03696f41e,
  0x11a91589b4b2e9b10009b03ae3acb2b1aa0a184c4534ae10d9409af0a55b04139ae3aa0a209e0091ab84b00f97910f01010b00e10900d10700c0009ad1859ac9a09751a314a99fb2d94a9abb2c00884399996d3c93bf3bd3b73b53b1b2b00409f,
  0x132035b3133269c19c000038838037c37b3779bb07006e0099bf3f647f0b21769be09f17309e9bd9bc97a00037b3773129bb06b84e007bcc4ae9ba9b984c1ab84b09f84995ebd2b33bd1bd0b2f96d1ac0090041ae84d1361a60071a511f1a3113,
  0x171f506b369c410e10a0098513499c39c299541832e31b0d73150bc9941730cb48741d48541497cb2f99399216f0e471f50648140299000038838238037c17810e10a10800906d8500061730cb9931770e999216f0e4485414481402990b2a84e,
  0x19bc1750a81710a61730dd97a47c3ed48a423b3c8509bf17956427c84837811b9ca5c282c376290bd35b280798e98d98c38315338114898b37a1269419889879869854b24694b046091998a91c0a49c584d00537395eb39b38bd1bd0b22b20b37,
  0x19d49d39229d20a59971ad85580798e98d1ae0071ad7e994195e97db21bcc7875119219d106f3ea0003aa2b31b01aa0a59d030cb1a311bd49729ce18d20c91818e21118f21319020b18c0009cd0049cc10d03241531d4233533100a931e0df994,
  0x195eb24b47919b3e956b46b40b45b1fb449d29979dab433220f13200e848e43c48c4330709cb44a39530a38b2f43892e95d13075c72f15c52e69d89d73571723551679d09419899889d61ab5a995eb3597fb422af57fb41b40b3f919b3ebcd95c,
  0x19ee2345823fb9ed9ec9eb00047e3aebd69e83e957f222b4e9db9e59e49e34af4529e21ac843b4d4549e19e0b27b26b25b4cb30b479d8b4b9ddbd5956b46b40b45b1fb449da9d299737785744a9db98d98a1ae0071ad8559d89d01ab10cbccb48,
  0x11438392468189fc9fb9fa9f934812f9f89f7b2c9f39999e89f0982bd7b52b51b159cd92553547e361969b5006d97209f85c13a9f69f59609f40003b2bd69f33f19f258022c9f13441190003acbd69f026158e4289ef4bf4919ca00048a3babd6,
  0x148448047e9693123109eaa02972361860416a01b539204843b53aab500a209e06d9fe92881c4479fd839b155511e19cd925535361b1496931231097224785e2b15b847037d4044b512f58523d0004803b1b500a106d34885d92881c93f5511e1,
  0x1980b54b5ab219179cea074810bb95cb5994b949929a06315328b583432235231ad5211a8a0592057e27da04a029a321186125858a41f3822d25be48b4bb15034f81824785e9f9b5734885d9b4b2e9feb5685c9e0beeb4cb23b5100093e535486,
  0x1bd9b4cb23b51b5d94bb5892034927d24721020a1ada0e0a4a0d00309e86337fa0a974000a0c30e247143862b5ca0ba0a23f545bcf14282d34885db574b3a09b5b4b34cd18736186047f0b231331f3113164870d631b34351b1995191949e095e,
  0x1a12b609f39f009e86303da119fd862b5fb39b33b5eb21a1095cb159a69d355d20497392034934232030e27d210a04a020032478640019620373a692e9fea075551efa065211a620c91819d51c3283141e19599f99efb579b49b1b2e9e09409b8,
  0x196295992e92db5d925352a1991e246a1834d8662a7a175b7464582235a163468189fb9fa9f934812f9f7b2c9f39999f0982bd7b52b51000a0ca152461ad06d09f8652de3864275c349158e2624be15c35282313d0814583c5b1e3c1a14b62b61,
  0x1b1f96b4af10e92909f865b5893f920a1d934924a152462101ada1c06d9a314286900992d24153d23f53cb1624424203c13d8685b9a1ba1a92d95b96d24624424220f14210703c13b8671eca1ba1a92796691f5543a69659379362451e02431df,
  0x12101ada1ca029a334986a2e8389431a2159126a4c11663553c155d20124096c54114093386791f937036952a208682451e02431df10695153410b53120e9a81a652033a3180cd48485f34d866959940a1fb6397fb23a1091b9a6a1e95cb599a2,
  0x182396b93f96435293534692414403aa242f3a2338b43a4c317159327300048e3bfb500a106d35686c54523e009bcf92db1614386b96c545bcf1428699f99efb579b44bfa22a09b5b8652478649e0b65b54b5ab219ceb649a2949b5892034227d,
  0x14183273140bb48040458523da109a6a2ab69b575b84704bfa29a28a09b5b46b4b512f34986a9a22118619d19e0bdabd1343223996b239e79deb679dcb669e6b5db1f787511a2730f0a1b5806f3eaa2647b3e7000376a04a259a306d86e7ee13c,
  0x145303937da2fa3100054a4654463c93aaa2e0a203aa30a034b30a145395e97f4cd187a2fb233613e334237f91b97495c46409ab6a92532d30ea2ea2db5cb6aa249fea07a065211a635686c20c91819da2b32335d4270399c299551c32810b01d,
  0x1b5fb6dbddb42996b23b40b3fbdcbd5bcdbdb9d49da9d3000a1c9971ad875436a36a235932734c31710003bfb50a3aa39b433220f13200e8a38a37a36a35a34a339e0b35b6bb5195895bb449da9d206b99709f8711879ab3613e3a3203c0010a1,
  0x19973218782f3a44a23a2ba43323b43320876b5fb6bb51958b739da71fa421aba41997a405046294ef91b3bd49d95c5c52e895b38942c9d4a3fa1ea3ea3da3a320876b72b53a3c9efb71b70a399b1b6fb6eb56871b3c86eb4e9d1a27377857a2d,
  0x124fa4f380a4e482a074b9143a06a4d9f69fc34522c93d356273a4c9f59f8a4ba2659243a9e7b76a27968960b75942a36a49a48b74a45a23b5fb6dbdd1ad875a2ba43b6b96f32382f5211a8bdcbd596e9d9b46b5db3fb73a409da71fa421aba41,
  0x1a43a2b000592a50a4106d32287d3564240349c294a10d5355281b796d32010a1089a321187c54424400924354323f54192db1624003c14187b0814583c513c822b1e3c100035535296391d92f55c87ab5cb6a000a0c30e143879b5cb6aa2434c,
  0x126aa26a4ba4c9f59f89e7a54b76a35a27a21a4a942a1ea3fa409f2968960a47a453218781aa84ca46a49a48b568439e09969da1ad875984b39beeb24b23bdcbd5b46b5d958b45b1fb449d2a53a525046294f691b3bf4a695ca5195b38b43a9d4,
  0x19b39b69cc95d4153187bb51700931394b3111180a3495a5795ab77bd49b03ac1ab10ea56a5591853420d53320b53297997042635d32287d21187c59327310b83435783614187b24720424120155c87a03da119fd87993d34522ca4d9f69fc354,
  0x153320b53294b96d008a5a9a81bf20f1bb52e36b52a362a594270391069518802111b7a10b1f96d32732310aa5652888100894b20f53420d53396d21020a10d88000821153520b53297920f1a210b02251f33441b33331713920d19751b322a58,
  0x1b419dfb789dd7bba63a62a61a60a5fa5ea5da4249248a48147f32d30e1aa17709f88645797fa5ca5b95d09f4aaa577bb5174c717aa55bd43c93c39b03ac32d32610e1080a20051ab88553120e9a853094b96d2109a510b88453521091853420d,
  0x19e07bba63a62a61a60a5fa5ea5da4247d47a1ae1aaa0e09e4b088782392ea4d9eda4c9ec9f99689eb9f79f39eea6a9f0b2a43e38e2fe5ca4ab27ca69a68407a67938b7cb7ba2d9e09619961a314a99f0a5473b2db7a99bb7999995ea64b68bee,
  0x13de923a739d71aca72a71a70a6fa6ea6d9ba9b945c4b088795eb31bd0938bdb95b9d444796a47d47a1aaa0e09e1ae888b72b53a3ca399e7a6c9e606d3f0a279efb719f29e49429f79b1b6fa46a3ba451ac84c0a0a6b460b68bd9b24b23b67b78,
  0x13505271b051a19795ea649b8bddbd0b7fb7e32736b9d59d452f1bf00048147d42a42232d30e177a5620d88b007bcc1ad5b19210003aaa751aa03d0a588a4029db98b9d89859d0b7d919b4198a78752aa7496748147a1aa06e1af889001a31039,
  0x10a488e4a1a32a43a550003bf9b03ac32210ea250a20051ab88d14a1a200799fb2db2c999b4d84c0003ba3b73b53b23b13ae3acb2b0a40a21aa88c84c1ad86f0a0a6b88a974a2c14288809f8861af88947e0b33123221ab8854930fa48b0df31f,
  0x120a88f82392ea4d9fca4c9f79f89689f99f09e89ee9f3b4eb8206b435071407a66a36a14b819aba34a12b7909e888a2b938a2d1ac88c1ab88d9e0b27b34bd7b5e97eb239deb809ddb66b7fb5db7e47ba76a4248a48147e47d32d32230e177a56,
  0x135031633431332352b1bb5271b151e1a251b19820e9a888b48c0e94800bc47c0aa32035731432a42302f41701695e9839b797f31031897eb47a5942703942403441801b414011b3eb429c295cb40a57a5a10b88495bb1fa529d4bd4210177a53,
  0x110cbccb4895e9b8bdeb3e91991a49948b47a30e0a589152f10a9a152cb8596da53a782e69223551679615c42e91af18a38842f39444ab8441037e2bc5ba821bd39d8b831ab10c946b29b289889219190a488e4820c547f0b232336248b0df31f,
  0x1177a5306b893b72b53a3ca399e7a6c9e606d426a279689efb71b70942a499b1b6fb6ea459e0940b68bd9b4cb23b809dd9deb66b7fb5d9d300048b47a1ada0e0a409e8923075d030a9229d71ac94718a39444ab8442b9ca5c282cbd39d8b831ab,
  0x1996a2d0a589148a0e031e34f9d695eb68bee5261b295695d9d521088fb40b809dd9de91bb49a57a78b1fbdba529d49d3b869d2a531ad8940bb31532ca7910a9a102a41e34731a0d65231ada0521088fa78b85a529d44803ff48641a00038337d,
  0x1a521ad8949b8beeb30b4791b956b46b409cea78a5a753a7ca7ba7a957a42a531778952a7a175b7464582235a163467ee13c8239ef4bf491b615c22de9f39f0386426b2a893b4e9e5a679e3a66a143822d2b819e2b7a5be487b7909e8929e0938,
  0x195a000998a25a7f1ab89a1ad2109a81bf9a452888152234752e36ba599c39c2a78a5ab1f96d32732331b108a7e10a8999a102a10b01d41e34741832c31a14e31412d99b999a32a551aa88c1afa7d89148a0e031e34f5261b25231ada0521088f,
  0x13ba495a8006e5110a251778651f62b4d16214cc61f4cb61d4c661b4c100009f7bb89c88c9b8bee97eb230009981aa0a47ba89b19e51c32c210884a7910a89900484331412d99932617a32216f31a14e4c64aaa1299bb87b26b25b41b51a7895b,
  0x127355f2795629aa93c1780061730c216f0a51710af1750deb8848340b47d3f047f3f948b42691a38637e37a378176a8389e89a1aa89b9967bb89c9c4108a8209f89d4bd6224bc30e3126254be00650534237e6274bf6294e9a8103a50b3763ea,
  0x19be09f17309e171a8ca8b3eb00054a44637617a17603a0718a31cc246a8a1cea872431caa8623f1c800030ea8904c14296a30ea880092471cca87a862431ed23f1eb54a37d5553a9a85a3100035434c34834330e24892f4468a0a84564275560,
  0x10031078a703d10e00497010b03b00010c108a8fb4332216f3201644c24a64c049d958a515c52e8949a4438942c95aa8ea8d0003bf3bda50a3a9971738a55649e727556027355f27956293b9aa93c91a0701798a437da85a313420a203d5af178,
  0x1942a49b74b8eb5689d9e0b22b8da8fb8c9cea5ab7eb8ba64bd29b7bd11aa89bb231778959969c4108a827ba8a814e4ba48b5bf2d238341a4870d5b8a0f749243e38e2fe5ca4af4c717a327366a5997cb2f31b34295a9c30003c33b7a50b89a3a,
  0x1312006505a81a8078651f62b4d16214cc61f4cb61d4c661b4c1000a9712d4b44705b92b137d3ffa96a95a94a37a35a21a3f321354425036315327a7910a9a18a7a93a38a36a23a4332335d1738a5b1a87fa6c1798a406d89e0718a3968a4ab8f,
  0x1000a9bb9206d8aca725a81a75a71a55a61a35a5bd3b830a489b9e07878aab24b919c41aaa9910b1a8007945b174ae9ba89b1ad5281af52aa8097fbdf7878aa4bc6254be6274bf34237e3763ea6294e93ba4956234bd03a50b06e5110a251730e,
  0x140897a00037f3771ac17706b8af09fa959bd9bc97ab3c8ac000a9ba9da9c07006e1768ae9be09f9bd9bc97ab3c8ac9d098c38b174b2291998a98898978752aa74177522a991ad528179524a81b3597fbdf1727538ad0e416ea920ee992990991,
  0x11043230f249944a991b2a8af37a12638114898bb40b1f71faa88ae38b17498c3831531ad5aa91c98d98a9859869879889899414b24693c8b94aa5aa4aa3aa2aa1b9337fa9da9c0a506e1af8b085110b02241b338a9eb193160c430e0a09d4482,
  0x194a0715ae71fa42a9b38238037c37b3771ad9bb17706e06a0098b343348d0e51709be0de48b42ba9348e43c0708ae000a9b387a9da9c06e1768b20f2991322364b845ae00889500042638a1ad10806e06a1778b103b10a8504263649bf00895f,
  0x111935516734f15134913092234d146923a731acaaa8b037e2bc9ca5ba8215c282cbd3b83919b22b6403ba5e8ad9869879889894b24694b0460985921bd2b33bd1bdfa9caa98a0a8800035434c34834324892f30e8b403b4268b110a8509bf9db,
  0x14233539cc41531d3160c431e0df3100a947c3ed48240848a4239bf06a8b3a9e0713ecb1947a0a171faa88b238b2f437a2a637829b3892e93832d337d2b23812c85c72f15b62a55b429a5c52e65bf2d05b92af30e8b45bd2c5357172346124344,
  0x10098b8aac5ada2ca24b5d925357a1d34692400934d8b783d431377a9eb1932c10330ea76aa89be0baa93a944803ff498447a38a37b97a36a35b96a34a33b4d4549e19e097c99697a95eb35b7db23b951ada9caab3778b603210c9a902241b338,
  0x134dab09ea91d06b03a0a18bab729ff09f47da004b9145981be0920b5006b34c8b92c73814129ffa0034d8b7b99b61a394bfa22aafaaeb5b4b45d1aad44749910334322357f3e6b3694a47a0a19d19d49af95eb68bd9be09ad925376a15a04aab,
  0x133eb9d3543180cd3200e8484411a37a01a35abba33b4d8baa30938a2d20b52d20d52e9c141d026b8d1088959569ce0098b8b4034c8b9b5dbcd9d1b583c8abaab9ab8be13762b3a04aab27d8bb87435786db99b61b9bb773beab5ab4b9aab1b93,
  0x12fe38f43e4930f745f08e92792613f659a64628b93abf27cabe93113ca3a0371718c0557b8a55297c91ab89070abd85330e0a00095ae47a3eb07055eb9e8bb9e094993b9969de9d49df9dc9ddb953761adaab1778bc0089a42111a8528359520,
  0x148b5bf2d238341a4870d296b9efba1b70b5d93f9b1ba0b6e984b343b3ab3b9fbe293e2b3abe142a3a16f8c89be0baa93a944803ffa38a37a2aa36a35a65a34a33b35980b91a3eb9206b09f8c75ad974a2c9250091438c43d235a17c4c64af5cb,
  0x1ba1b70b5d9b1ba0b6e93f3bbac6aa4ac5ac4aa2b9fbe293eac3b92a3a1428ca8ab1ab5261ad528a811af52aa8078651517a9be0cc1710ca000b89ac23ae45307293692793013f65813d63c14167527d8b9a3ca144c24a6a51a4448f0ed9fb4ba,
  0x18ca9e4a3bb568c71778bc9d13778b69e097c9963abbe3ba3ba2ac705f93713e9330724523ae34812f9fb4ba48b4b44705bf2d238341a5b92b137d3ff4870d5a96b8a8c027d8ba96696593696292e9fa4b84825bd2c7381411ac216f8c896b9ef,
  0x1039acc83596696596435534d91dacb9cb89e0718a3968a4ab8f942b22a49b74b8eb65b54ba6b9554a4462b317606a03a0a18cd09a465870342879b8d9569ce0098c4b40bcd973a0fa2c95e97fb23ba5a2eaca508ac997330e879a2c0098c4142,
  0x141d0269c00003193129721098d202241b333ace9cc415318b9d35da8fb85acd0003233163109721088d106d13e93306b00014493113c4508d067516ea926761750de27d26248b426a4c9685c34914be15c3523ba45607c9b895dba5ac3b929e9,
  0x153ead345b0893172459f59602432022412019f455c3c54b613bba834a39f92dba745908244e066b35b6c95dba53192b327b244ad2a0d03997213f8d438554c1d4345ad145b5b429c3783f158022a9b5b91a3e27b2471ad9e9039ad0339958acf,
  0x113b8d7209ad3242009a1a9712471db2411d792754f38e92e9eda859ecacb9eb9faba8a1792db5d99aba7582233984b633afaa1b93abf27b2441ad93113e09fa0d3138d6464a169eb34638ea1754e1db5822333128d21088d1ad032220b24696c,
  0x1170ad4070a0d97216e8da32cb9d327a05a79210884acd00031520a97210b8d91b252734f21088410a899b9d35d31f1fe32621232220ba0b24120f5623d7a8f45f08e243209a5aad392d2451fca78acda1a97192555a35b35731b10803c039972,
  0x11fc55b3bb9ef4bf49131a2565c22de38642658a41f3822d248a0de4870d535a17c5be48731824dad8accad7ad6ad5a85277558273556a96a4facba95b85a01b81ba8b8892db5dacdbaaba94c64aa99cabdac2a64bd2b2595db95abf27cabea9a,
  0x197227c8dc3f09f29f14b011a34438444804f13a93965813d63c47c0a59263adab1b93abf27cabe9319e9039ad920255c3c52420092478d3310318b9d34224153d23f53c4590819c313c9338d74140111069a98d9a781098d23138d613f8d4245,
  0x11f54b011a5563b334438445307244804f92754f38e92e31824d9edad79ec2772669eba54a6a13f65927355148d0e547e0af1708da92dad5a4fac2abdad9accbae9fbbada14bacb88b5d99bbaaa12babb35b38b6cb52b95abfabea9aad4070a0d,
  0x1235a16346836b619f39f027c8dcaccbae9db9faba8b22b5d99aba7984b63b6cb52b95abfabea9aad406a03c9720708dd2459f59609f44b613b34a3a05521e93168d132220ba0b243209ad3a1a9712411d731122aa4b1098d29f23138d69f1245,
  0x1a0cac3a0e06a97209f8e000514507196613d06c00014213e13a4518df00699316f0b799248140748d4340708dda2aa35a65a3396ba32a300a18cd9389e0a8897cb5d996acaac79ce3c8abaadbadabe3ba354aba29721768de2a7a175b7464582,
  0x19ae93aba2adc38e54e1db9ed9ec9eba6a47e0b33128d23181ef5543aa4518df13b04f44938413f06644f39f9f99f39f72468659f09e7b769e59d6956917a85975acb96bb1f9fa9e3ba8b49b5d93fbafb4b9d410889599a9e2ba7be4b6cb52b95,
  0x1a1e32135493696292e9fe958a07acf3198d23130b347f3f99e7b76a279d59c19c01088959efa4a9edb619429b1a479b3b77a45b568e0bafb4b1768de96ba309389e0acdacaac7b5db49996b8d0093130073123c8abaadfadeac5ab3b9fbe3add,
  0x10a81710a616f0ae47e3fd47c3f40708e2968a4ab8f94297ca49b74b8eb65b54ba6b95ae1a9c06aae089ea4147b3e79db97b91a38637e37a37837630f06a0708e22e8a213894314c116659126a3553c045908213e8df13b5c72471ef5543a6965,
  0x12ae1aaae50093428e780b2468659e44af4525b2ae43e747a0a1b36a9ea669e7b1993ba0f9ab9e6bafb4b9d4bb1bb0ba3ae1ad2070a0d1778e55aea9eb4499499299316f0b748d43448140700038937d30f17aa9cae2508ac99d40095ae1769be,
  0x1acb9fabe6b79be5ae0ac71736771408d013d5f34518df13b5f213f5f410c9a902710901c10701b41d34141932f27d22231824dad857e22117956327a5902b2ae6aaaa7d84024780b9acb2297596bbdb94a93fb35b25b23ba571e58958536130f,
  0x1bacbdbbaab7abab9d3a2f3c8b94ab9ab8be1ae127e2782762742721ad9e93438e9221b9e223a269425b3452a2f3428e7ad6a9627755827355693bbb595cbb42af57fad595e980ba6ba571e589ae12741ad1aaae59e90091758e88cf9dba85ae2,
  0x1ad9acc1770e81730e6a9448c43159126832135c42403410695101410b01310901241431cad0b9e2231790a347b3e7a269425b34521ab185b36a9eb19973246a8a1cea872431caa8623f1c8a85a6754a870acb93893faca97ca01b7b0a54bba14,
  0x124780b9eba6a3438e947e0af277266a5427355148d0e51709be8e8ad5a4fac2abdacc1778e5be7ae2a01b7bbe6baabb4be5ae0938ac7aca9e0ae793bb229ac996bdb9759afaa9b7ebe4b3297db919ad96d1aaa9c00916e8ea4165898e8ac2a95,
  0x19fc9f89f79e89f027c8dbacc1778e547f0aebe7ae2b7bbe699abb4be5ae016e8ea938ac7aca9e0ae7b22996bdbaa995b9afbe4bd897db919ada98a9c00971e8eb5dc10a9510371095c713a8df13f6594508d092e9ed9ec9a742535cae8b9e865,
  0x1b79be596b0a18cda3054b8ecac717752224752193893fadc9e093bb22acab5d99627b5233c8b94ab9aa3adabe3ba3ba271f8ee556b8a55197c91ab892738eda8a1cea872431caa8623f1c800024654b8ec2bd9f437e40c4b613b58624734a836,
  0x19ac9abb4d4534ae10da9eadc0a55a99752af57f94ab8b95cae99d3bb1be1a9caeb8eb008aea9578eeadc95c9d3ae7996aa97bba9fa9cae9006a9417555848c43159126627600aad52738edabda4fac2ad9acc27d8659dbae2a01abbbae9fabe6,
  0x19819b6be0aefa901768f30089a42111a852835952033e9c141d02620d52e20b52d94bb9d36632617a4c64aa42b03faee9493181430a54bb320164aec95abb899c95ea64b63b919c41abaed84d0053119af99695a0a55b0a97b869c41abaec185,
  0x10f632736642b03f06a8cd16e8f3958acfa589c09b39e0aee940996a1fa5bb8db8c9ceb73aedaec95aae9aeba649b63abbe1a9c1768f5411ac2380a4e4824b91433198d2a5806a8cd9b39e0aee940996a1fa5bb8db8c9ceb73aedaec95aaebae9,
  0x1b843f447d0a9a35a21a3f3198d2968bb9a889429609f29e093bb7fb5d95ba40311118a1e321878acfa589c09b3a469b2b8eaee940996a1fa5b9ce949aecaed95aae91768f5aeb3bcadfadeac5ab3b9fbe1172af04af5cb2fe4c717a38f43e493,
  0x1af3b8caf2a469b2a453adac1be21ae1790a18f70824583c013e8df4508d013b5c714187b036952a20af124f247204241201a4f55c87aa011438799f65bc48296b93d34522c35426a9f5a264b9143a079fc9f8a4aa4d9e79dcbdca4ca4ba549e6,
  0x130e8f8b8bbbaaf2af095e97db91a3e1720a01ab8f910649944fa669e3af31ac8f29ab9e295ca32af2a1faf0a5bbb1be1a501720a030e8f8549a2c1427fa4468a3a899ceb8baec1aa8ab1ad11a3440ab03d5af1775a293c97c94247c3f49f29e0,
  0x18a4af098a0a49c58fb7bba9faf60a347b3ec9239d04ae9baa038faae71ab8f99e0bbaaf20a18f7af03abaf5af4ab6b931721ae8fb10649944fbbaa669e39d39ab9e295e628b93ac317909f8fa10649944fa669e39ab9e209ea6b5b01ac8f1a9e,
  0x19e4a51a445c52e838942c9b19f99b49f79b2a45a3b9ed06aa773f406d40b93fb8facab5d9b3bbe9d3bbd97bbbca8ea8daf847d0a7af6984b39bddb91afc0a11ad9007df0a49c5592afabbbaf67bba9fafb5a09aaaf3afabbbaf6000af752a786,
  0x13131ad176ad427a906842a991ab8f2a32afd97da97afc1ac9028a506aa773f4acf9c0aeea5806d40b960a489b39f2a46aec1aa8ab1ad900996afbbbfbbb47d0a7af6b359b7b54b91afcafd8b927c677140836a3c96ba144c24a6a134c049d9ef,
  0x19c0bcbb06b05be7bc7938bf1b5da57bf09d3bbdbe9bcabc9b27b26bd7b91b86b09176ad4a7e109907822a4d92ea4c9fc9f79689f89f09ee9e89f99e7b08b07b06ad6b05a85bc8bb6bc7938bf1b5dbf09d3bef48b0ddaf8bc1be8b6dbd8b9196d,
  0x15533a0bcbad8b06ad6b05be7bc7938bf1b5d94abf09d3b0abbdbe9bcaaf6be4b553adab1b933421adad4a7e27b9080724523b313a8df5571f54503aa5551ee2448d614167727d858a1758223327a90613f066acd9fb31232144f39f00731299b,
  0x1bf193f938bf0acab5da329d3afd1ac902bef48b0ddaf8bc1be8b6dbd8be0b86afca7e9091ee5543aa24486845106c13c7ef14167727d865345ad145b5b429c3783f12478d358022a3103184140111069a98d9a78109907a5a94917755e2431e6,
  0x190b822a4d92ea4c9fc9689f89f79f09ee9e8bcbb06a85b05a679db938acbbc7b5dbf19d3bf0afbbe948b0ddaf8bc1be8b6dbd8b91b09ad4b0b822a4d92ea4c9fc9f79689f89f09ee9e827ca69908a30a89a57bcbb07b06ad6b05bc8baebc7a67,
  0x19d3a33b96b0bbbdb02bc3be9a8dbcaaf6be4b55b91b09ad434490c84421182fb0a322271ae8ad7b0759243aad6a54958bc8005909bc7a35a360a54bbb9700731ba33a349abb96b0bbef48fb12b11b10b0fb0eb94adbb0db93319316310b0ca7f,
  0x132131531010e00990d0049a710d01410b01310901242535c41431c00890b3181ef3171e9ad02468682451ee5543aa45106c2431e613c7ef5533a0bcbbaea67b06a13b7ba14b05141677b60b7a94ab0aae8ad7b07a54ad6bc8938bc7b5da35b97,
  0x190d10fa7a31bb0a322271ae8ad831122aad7a4bb07b049f2a5459243aad69dbbc79f1a35a36b974b011aa33a34b9634490cb0ba32acaafd9d31ac902befa8ea8dbcabe89809b50a3ab6b93b130049a710d01410b01310901242535c41431c000,
  0x190fb13b0991232dac931512e30e10c985921b133b0adabe20081ab91132dac9aec31512e30e10c1aaaaa18a39444a985b48b13b00bc0b7db919c406d9103dea85938a31b5d9d792393fa739d3b48b13bb1be21421ad90f84421182fb1a909009,
  0x18f10089111aa9141ad9120009160029d898a9d0a9906d9101ad912b13afbbbfbbb47b09eaf697fbdf914549a2ca739d3142
]

def certLeftp7 : ℕ := 0xbecbebbe9bd8bcebc6bc5bc3bc2b35bb6bacbb2b63ba4b93b93b91b90b41b31b4bb5db33b54b54b32b4fb49b3db3ab34b31b21b1db1bb19b17b08affaf6b049e5a14a12b0293bb00afe95eafaa48af7af9af895ca479ab9dbacba2aa65a33a32ae3aa09dcacb9faa1399c99aa12a1399c95d925aa093aac89f99b4ac1a84abcab69b3ab29ed97d9e39e291aaa6a9fa9aa97a98960a45a89a0f95aa92a9097c9849ad94aa779d0a67a2a9df95c94a97fa14a66a12a659dc9b29e69f2a46949a019ed9e49b3a3b9819b695da0a9f99b89df93b9b792d9819fa9f799a984996a0f96ba0397d9269d49f7a039809b59ff95d95c9ea9e99e69b99969de91b97b9219d695c95b9d49d99d595d9759ce97b9ae9cb9c89c69b898194b9759839829b79b697f97d95b9b299d99a99898f94494198498298097e95d97b91b91794a92a95394f94d94c94994594392c92991e90e48d4824811723c862814290a5231ad47623a2bd40b5553ff5545531010b90b09010a48ff5120c80c28fd8fc1b10a38a452434c8f61788a88f28f18f00078ef2688ab1ac1423763ab8e42b38e33bb3b44138e13b03ab8db23b00a40424c09f3ce09f4b18d33210045058cf8ce8cc8530a48cb3b63b33b01ad8c93ab6282b31788bf00347e3bc3b43ab0a36283bb3b33af3ad6282b34b74b139503d06b1af8b51763be3bc3b63b43b03af6287bb00085317a1723881728ab1aa8a90ba0060e50ed17117616e8a60ef0e616f47a2498a28a11cb1c900127d06d00851d51e0080050a521310f00701d89007171f1ae8425b11a91a71a51a34cd4ae0020a53f927b0713e318746c4fd27f06f78714503b75371f00310c88303e12331100587f43100887e2f31ab4165bc2624273f12a749347846645d45443516f0000a18771642b317786d45306b87443542c2f32e84a249900337887010f0a486f86b0f12b14b74b33eb3e80a486d4a64b349d13d4570e834a10800953b34903c3fa12527d1711664a14471b450e14203c34200904c4b10a00cd33a19e17709f06d2c724f80385f14323515014513b3fa11a24740c47685b29c45b85a15c8591254642a71ad06d85800a55e44f10f3094b429159255d55a55b55c0028568443e41881040a052252817729085441385385201106d2dd28b28a2892881ae1ac02a00403501784f17509d09c1780a40a14e94d64ca4c547746545c4923b231300084a3774b356110b20d0348450081b600384410700714012c12b49848647d46b1ac00484201e0060b80e743842f06b30918a1691325b24a94a048e4854734f64ef4e34dc4d04c051b51a5155143e400404504404383d54952100608703903535471e23f37f0003142de7ba06e3a53573448220072bd32d50250451e51d52681c00071f81a54654754803910d10b10910743100550a5095081aa1af10b10a1091082914bb0037fa5b27f956351675213f7f339300134a34613b1441407ef03a7ee51024614103737e03c00550f75234210e5aa4575b205f34414258651f7867df20f7dc
def certRightp7 : ℕ := 0xb62b60beab38951bb5bb4bc4bbfbc0bb7b7cbb3b27ab7ac0b9cb98b4197fb6c9dd95cb68b33b55b332b3b4a517b3bb35b32b30955b1c94bb189f9af8afe9dbb039e39e2afbb01af9affaf697ba46afbafaaf9af3a4999aa85a67a669aba1299c3c8ac09dda85a01a35a33abba65a14a1297fa97ab6a9fabe9ed9b3ab227a004ab79b1ab39ef97fa2aa65a97aa7aa09bb95da979f2a48a8895c949174a9193ba649cda5a06c9e19db9fa9dc97b95b980a2a9fa9ab99a9de9b49dba4aa4795b4129f99f79b49b29b89b7996a2c9ef9849dd91b9b895c983a139f999c9e09b5926549a0899692d9d39ed0a09b79b6a009b591b2b39ea9e709e97f9df9dc93b94195d9d59ce94982f95697e91795891b9cf06a9c99c798398295b9ac9849b89819809b597e95c9b399e99b1b006c94594395e98398197f97d97c95d95c94b03895495094e00294a9469440009263490a40ef0e60c20b98fc4d01ad27d71f0004b72795ba37e27706b27527349848147f0a10002b278717b4821791724c051b0707537ee17800010809f0091ad8531aa3201ac59217629150207130f0a14ef4e98a930e4ef4d016f31427a58427914255e1ad11a31100510a71f14103714300617206b4e94dc4d62b34854c54c07521ad2750005bc5024ef4dc4c051a4f64e94d64ca4c53424654773095490a48ab0a55225024f64ef4e34dc4d04ca5048a900837717838a1761ae0007bb48117417116f00617817242748f48d09d09c00954b44724524103800a0700a471e75209f00884251d50a50941920b0020a01b00a403d00710b10a1091084bb06a00337a00a55e03d3605b83c251f51651451e50f50e51d0a44af10d42b31330f1080a15901080045c72b35882c735358f58137b5c35bb5b75b55b338b4c352217706b4c10001ab34d4af0a135648e48c38a3885c65c409e0373434ae1ad14324648f37c49247707157f1081425c64925c48220a548d35217724023f34a14237a4b22b33563544c237f20b03b17706d75224644746545c48531951d1ad0030a43805895bc34c7fa34734e34c34b58334534b5875bb4b73795b54b13535c33474b35b627d09f37b27c27b0713433945d05b22b227927327527706c0a521006b36149847b71f7530005b337685230f5171070023862ad2ab2a92a784200041f10642541610900617116f17a4570033bb3b33af3ad4b74b34b14bf3ba30e84a41332d4cc27700400810752920a20f0083210041aa1a51a91a74c04ba4b84b41ae0081af10d17617117548f48d0025d139538937d0714c34c14bb4b94b53be3bc3b63b43b03ab1b10a317b06f47a10c10b10910743003c71f00845b10710942400000903d7fa34238700014145000034a0391ac37f81a3c862878775371f55000250832c24124324500100404604504404300021310f0075260071a91a71a51a33774cd0a044775234327b27f78600546444c03634d34900534414203903c13d24975200500103b37f13a1450003443422b04ae00013f3461442b17bb0002b2008534

def expandp7 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 2327 then sym :: acc else
      let shift := 12 * (sym - 2327)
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

def fp6 (x : Fin 5 → Bool) : Bool := (4294900928 : ℕ).testBit (tableIndex x)

def permp6 : Fin 5 → Fin 5 := ![4, 0, 1, 2, 3]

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

def fp2 (x : Fin 6 → Bool) : Bool := (18446742892592558080 : ℕ).testBit (tableIndex x)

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
    · exact ⟨wordInput 6, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 6, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 5 permutedp2 s depp2 nonconstant rotated
  cases b
  · rw [eqp2_false] at reduced
    have := lowerp3 k reduced
    omega
  · rw [eqp2_true] at reduced
    have := lowerp6 k reduced
    omega

def fp1 (x : Fin 7 → Bool) : Bool := (340282345133175562595523823855237857280 : ℕ).testBit (tableIndex x)

def permp1 : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 5, 6]

def permutedp1 (x : Fin 7 → Bool) : Bool := fp1 (x ∘ permp1)

theorem depp1 : ∃ x : Fin 7 → Bool,
    permutedp1 (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ permutedp1 x :=
  ⟨wordInput 12, by decide +kernel⟩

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
    ⟨wordInput 12, wordInput 0, by decide +kernel⟩
  have reduced := gate_elim 6 permutedp1 true 8
    depp1 nonconstant rotated
  rw [eqp1_true] at reduced
  have := lowerp2 8 reduced
  omega

def witness : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [11, 1]⟩, ⟨.and, [5, 12]⟩, ⟨.or, [10, 13]⟩, ⟨.or, [9, 14]⟩, ⟨.and, [6, 15]⟩], 16⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fp1 10 := by
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [FanInTwo, witness]
  · decide +kernel
  · decide +kernel

end PEqualNP.Outside.V_meta_107929__k10

theorem PEqualNP.Outside.V_meta_107929__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282345133175562595523823855237857280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282345133175562595523823855237857280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_107929__k10.upper, PEqualNP.Outside.V_meta_107929__k10.lowerp1⟩
