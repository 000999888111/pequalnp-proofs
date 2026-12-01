import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_102746__k10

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

def formulap4 : List (List ℕ) := enc2 4 4 (rowFun 4 fp4) rowsp4

def packedp4 : List ℕ := [
  0x14c603c00185f00055835186124424286614403a03614270d30f86586486313d0468624512fb44d2f200055835186186085f00b85e2b14b12af4b02ad4af2ab4ae2a94ad2a74ac85d1ae4bd85c0a585b17c21085a17b20d17a20b179000212859,
  0x127a00a1784bc8752b125c27d1f885c7525c45902782762742721ac35571e00187487387287100035d34887086f040ace4c613d03f13b03e4462ed00034224423e14486d7160e434322586c86b0005b23aa1ad0a5714005acd13f047868867141,
  0x148187585c88907088888748e27748c27948d27548b27348a178006875886c2588288188000037627c17a17607172a291acf28c41387c51687687e00f87d10f01010b00e10900d10700c00041387c87b87a8798780008774c04bd8761ab72248e,
  0x14462ed03c47489889724147124347224547323f47089634230e89547c89489317347e85c88a89227372e55c27689155d89088f1435be27347b87513f5831415a013d567ad188c88b2ae8892741aa88a07016f72d48427800a277483275482273,
  0x17338b001dad641f2aa8ad8ac31518a8ab8aa8a9ad58a70718a645f3278a589cad403932988c5621b471f44c8a300052f5298a28a13482478a010e10c03c0057321a63202bdad331c19e89e89dad289b89a00087735489924787087613b731042,
  0x1acd86786803c00185f03730b55919d24473389587e8bfadc88cae003b2ec20fc278b68b58b4ad72478b123e73470d03730b24319c24119b8c231d2b1ade73213b73103d71689587e8c08bfaddadcadbc2603b2ecad88b58b4ad724723e8b1244,
  0x189c897ad40392f324318789689924614203c55173703f8ca13b03e4462ed14104813f0478670008b28608c92ed03c46644703e13a86e46c13f46913d46723e73489587e8bfadc7538c88c78c6c2744c0008b58b4ad78b124773586e04813f05c,
  0x185dae5ae1ae4ae38d6c288d51ad10e8d48d30098d2ae255d3175552fc5512f300035486124824623e8cf0548ca45330313f46b5561958ce8a68cbae18a589d8968a12468668a08cd73800924146a23f46913e8cc0468628a68cb44d2f18a589d,
  0x146a13d46888d8961428f88f74eb2448f64e92414e88f58f489710b5071094f288cad88f38f210c8cd13b73b18e8ce8f18cb8f089d13ac2a8d023f1855517372477358c98958efaee8ec8ebaed4bc3c38e8aecaeb8e38e28e1aeac29ae7ae68bf,
  0x190290130eaf300373f006886c2c88190507000290489306b36506d37188258d1ec5901f688090388b90290132131caf317673e1958ab8ec8e6af23e28fd8dd8fcae68a98fb85d8ca3492f0c2b14146e13f46b5511878968faaf124373d46daf0,
  0x1ae023f467afa35d32e8d3c28af98728d59002422401adaf803700813d741212917916af790c06d34c875880913c2d90f90e85c39137c37635c31530e17774090d37006b36490c48c0b690b47b90a73e3202bb8bdaf5c2888031d2b1000909425,
  0x156727d1d306d3565962089045841d293290317774093131429832693087f73f42402592f41801110692e50010b50892d92c8ed92b92ab009289279268e7925924aff9228e292109f3e2afeaeaae8ae7afd91d91cc2f8c08bf8be91ac2e8fc8bc,
  0x146c13f46923e94174213d7418f724373d13b73b8c0ae1af58d7c288d68d5900b03b0203774393f3dc93e93db0135a327ae645e07193c85d93b35130bad114146f5621b255919d8961ad93aaf124574200693993893793649493593493372a16f,
  0x195094fc2c489746943904893b0688c90388b39138e38b385949af317674700694e94d16f09694c48535589394b88207136c93794a94988a06e06a489746006b0593893794694594400039138b385b0494346caf046913d46788d8968a094286e,
  0x1b0d95f95e95d95cb0c9599589579560a13af87193d9559218ca35a32934c2fc920b0bb0aae814146e13f46b5621b155418eafd91d91cc2f8be8ceb09b08952ae0b07c30c28037743af98d3000951900244b03b0213a74893339006d3824940cf,
  0x18b98b720d170c2d96190e96885c52f52439538e90235b35532d87617774a4e82408f64e91068b05071094f28f413a7488c0af589720fc27967966951900b03b0224474900096587b3270c8964936c31383963b0f962c2d96190e176747b0e92c,
  0x132821097559838d974973b14894b1390489396e88e96588c8ba9393211f632720896d16f0b18d696c96b59738396a00052f52939138e38827b17610e10c96974b00087b87a9643210b694448d36fb123835901f89639168bd9148bc9628bbb11,
  0x114374d97b0cfc2c97a90507090d74b94390490317774a92cb1c35a3295621b292bb0d95f979b0c959b1b3ca97835431755c1a4244749b1a743921b19b18b17afd91d91cc2f8c0addb16b08ae0b158d320fc27967966951900976b0214274c2d4,
  0x1147988b2103c74c9548dbc3314374dad1753966951c32246750736aed8e48e30003b03aa98586d9848fe3e39839829813913909804940cf47b0878fd94f8d8c2c7bb442905b1d3852b397e97d97c74e4712408f647224547323f470897896246,
  0x113a992991596990b2217158489627c27924788a89213f75548f27c89148d27348a27548b27748c87527b48e85c07098f0af90598eb1d38535198d17698c98b06b45b324af005cacd86800098a86098986e08013f07f13d07e13b07d46533f360,
  0x1b09c38b2c9ad8892722479769ac9ab9aa2747580f09a99a89a78ca9a69a59a489499113f755b26b25b2bb2ac37b16c369a39a288a8928a09922797579779a19a099f99e86e5a2b26b258ecc35998c348d899785d996c2b9958962b399499313e,
  0x19ae47f274758989b30b2fb2427372eb23b2e9b1b2d88885dc38b2c9ad27a2479769ac9ab9aa27c75a56713c86e5a013f58388d89627c1788a09b10f09a99a89a78ca9a69b09a54809af9ae480276891757989b30b2fb24b23b2e16f72db2d888,
  0x100035a3578709bf0019be9bd9bc45205593b86fb329989a99979a79969a69bb9a40009ba9b99b886014013a9928709b79b632803730a45e07286500035a3518709b59b438395c96393d9b3b3199235b75b0f09a99a89a78ca9a69b09a54809af,
  0x18be85d8749504890abae58bb87294fc287539c644e8ca9b70008773bc9ba3859b92b327b2479c588a17216e86013e13a9928708761407609c434d95d9c39589a88ca9bf1419c275b9899b33b09b99c19858a099203a9c09b63289be45e0719bc,
  0x18bdc2baf5ae3c2888b9cb2ae2479768a09ce9cd76238292c95095c94f93db3335a9cc7609919b19c0989b30b2fb24b18b17ae9b28b16c365299cb2b327b9a288a8a099287613e7611b45633298a38ee89f9ca87b8e09c931c1ec8d89529c89c7,
  0x1b38b0bb0ab2eb3fb3eb3d8d88beb09b08ad1ae4c26b2c9cb9d29a28ff9ce00813a7649b438195c96393d0004933c2b319d135b763006b3cb3bb1c1715849cf13e76127a75a9b19c0c3b98992db309608ef95bb2b95ab38b18c3a91fb36b35c78,
  0x135585c38894935534d06d768745915b39953b20c3985c39138b3859c19d51767669d43640714cd90b94a31c27a06e06c17776532e87289c8ca0393299bf1419c27639d35621b48a3ad3964c3175fb0f962b40af696117676298995fc3c959b2b,
  0x19589559dc9569dbb479dab469d89d776498995f92d99c9608ef95995b99a95a999b19b23c3db44b36b3d8d88bdb09b08ad1ae4c26b2c9cb9d29a28ff8d409f76900a911b43b429d698f96d94e27d1dd07135994d16f096b4196a94c589356485,
  0x130cb4a30e8a389f55819f87b00052f8b535024786087087631d76b1ee9169de91491587590c880b49b4891385c9dd35030e06c17776a0b63202bd48d36f89f5901f887b91631c765af7962961b49b4817676606d76892b92892a97995d95e978,
  0x191598fb0688c88b3853823502ae27a2471aa9ac06c07076e0a089448735d17347f58a1e027400a27776c27372e98fb4185c3828892789e19df16e76d1e19e09bb89498f89317348085c3821768929df27776c32745e072af005c5621b4acd455,
  0x1c2f8bf8be85db418bcad1ae4c267539c68b6951c3214277136558d1ec91527a76e9e417776a9538dac3e88288088b90238290135031c30e9ad2478ff9d57700b748c37498eb1d90235498d17698c9e455b27472d13a75916e76db4b9379de944,
  0x100032dc325247721ee9169c791490b912b489d698f96d2751e094e07135994d16f09696a58b35f94c48535506c77031d76b3517358ee92b8edb518eb928b008e992a9e6c3fb4f8e5b4eb4d924af27699218d3246750920aea8ddae8ae7b3fb4c,
  0x17762a952215d9ea2111635242b1002b53ae09e9b5241801288b31d31a31420a0081097754578f510d45d10b45a109458ad88b19e83eb9574cd1470a139d36133f4ae0e503c47434273046408224674d142771954ae7ae68bf85dae5c408d6c28,
  0x1ade2e132d7728598c0ae08d69f4b55b1e9f32b231d7759f21089f101641d2a0315296ade2a210d45f10b45c9f09ef51d15320e9ee8c72d18d69e800032631a31820c8b19ed29751c152002b534180118f5b549ec0079eb8b631410e10800820d,
  0x14509fa75f98914377b99d8eb36014799cb2f9f99884c29f8b563b0916954c41ae8914ae6962b40af6b09394394c2b9f69618d738035500048532d2b39f591896977c33f46408203c47424674d89636132d14377b8b003b10903a1070394312df,
  0x1c42c2d90e85db11c30b598d748f0bea0191300032d32231d31930e9b810e8d417778027e9273913898fc5992120003c5b31a009ff0019be8739da89a9fe3488709fd9d437607136cb58b5700048e4893bf3b92b306e06c09f77d9779fb2fb9da,
  0x1b5f99096d94e96a94c000388949b0416e06d782369489746b5e36594a94988ab5da0731d55f1ac89c898039316a06a05458064b078649fd9bf99c4c23d586fb5c9ff38b376916af78c990c895aeeb008e9b5b4b5a04a03b5a77d06d77c8fdc43,
  0x19b535078386fb65b64b63aebb62ae8b1fb07c3635d3192b3a088a0a0a0a17840059a59b089494d485354932b61937c317829b1b4ba0798f9e48ed92b9219e7b0e8e7925a099e5b60b17ae9c44c39ad193c8963192b3a0893a8f90a1350783355,
  0x113d88b35dc46b671427873db93d9c935a75c9c88ef95099994fb019b1b33991c45b158638d745104f88b9ad994a0f8a0b66141786006b3cb3bb1c9cf93b9b79b39ba9b92b39c588a16e860a0c9928701407851918f1246a0b9b62fb45004e93b,
  0x156332955d3179f9aee9f69ca4c13c93803569c95c425e9329c8388370a1095048c0b494f95299187413f047872ad57859b79b198f1417869c098b06c766b0db25921b0cb249fcb1b784c49c48c47afdb3dae68937bb443b07c301b11408d74c8,
  0x1b469fa787a1294c9285b978bc3b92db6fb2592195bb6eb249fcafeb17b6d8da91dafdb6cc78a11b15b2cc46a0a09f78c7879fdb308eab2b9a9b1b3a7b23b6bb1fa11b15b2cc46a0a5b978b74d24747489603ca111918985552fc2431b18d28eb,
  0x19b59fd9bfa11145a162ec89635a8a18b232203c357791006886c2588100038e380376b0407178f35948509ca1585c38034ca1478292b92a925924b7098f8d8071350a12b1694c85c37c2b31760a1a1378292a92b95e9799559789db9dcb479da,
  0x1a1c8e7b79affb18b17ae8b72b16b78ae1b77a1b88b3223192b3b680a1a183567931fea10b76a1d960a1ca1b3577918ee8efb32b754bc3c3b748e38e0c4ab72a1a85d38536488e4890ab8963229b8a19a181757921aca1755e31dad28718cab71,
  0x19288e99299268e8b4f924aebb7f923b7eb18c29b7dafdb7cc78a11ad1b7709f78c88b322c46a0a794009247191ae28d28f18aa89ead28f489bb7b89086f99da1f982a1e9a59b097317097b792b76b0507178fa1d946a1492c9608edb7ab00926,
  0x100052a52552143142141d30ec320037971474cca2293f39d954c334ae0e588e36177b34273089632d30e1ad0a4a2113ca1f8fb9828caa1e9a597389494d485354932b619b1b4ba07c4b7919fd9bf356793175792b8178fb8092c8eeb5192ab64,
  0x12b332c2e1acf797920c3a43003942702ab8892fb44b4cb85ae68f585987e85d10b45c10d45fae0ad1af9a24b879ef000b861080a485a798751b25b24b2103c7941777803182a0a21920c3a32c2dfb44b4cb85ae685985d8bbad1af931c2b2b84,
  0x1b2c42641d3159878ff9ce9cd79c782a1292a92b94c95e97992895597895d9db9dc95895298f34877e9be98bb8a0a53c68ef99ab89953c3dc33b22b779da89b8f088b322a26b68a25a0d13b79b751b25b24b2103c7941777803232c7a2193131c,
  0x1b09c2d90e9a685c4812b39f5144a2503a06d79d1d2a27a1092894f95d99195813f06a9a845a06913c7859b71417869b19c013b79b3232c296e94b0052a194331978c98f98998b99d92d99cb58b2f95b99a95ab89c49c4db44b4cb85c3ec4c8ba,
  0x14b50ef8829687534500005234263b638b34f3483159b8a2806e06c87627d7a12f355018a95289803730ab8cb8b86589689931586603c1417a0055453304b479bc9fe34e87013f79f77e98913a75fc3c8eac359a9916c4eb2e9148d80713519a7,
  0x18763487a223d38035495eb909559dbb479bc45004eace7a0b0786f9fd989a01a2193132c2e1acf2c2b8f946b814cdb8e5851d392f8f587e9ec51714da2bc3c9f320f798c350a53aa8fdb29ae8a2a8d88599e81ab0ee85db8dad410d02d10902b,
  0x1421008a2c87f2b20052b331d0ad90507048927a00a27d7a106d79d34e79face7a0b7186f9fdb6fb8ab2fc4f524161c34a2b8d8b889e8b49b4885db118f5b8dc2b21117220f15897190f96810d02d10902b89652e52352042a426a269f5a2503c,
  0x18d8914912b48b92b11c36489481a2d9f50700a17a98a779f9fd00034e34886014013c8703577a836658c1ef8ef4bc3c3a1a0004893b9b31a003847a70039838e1981a1a98038536c00048947a3b93aa2b30a497c7a62b2ade2b30072b6000525,
  0x19b80a48761777ab9d434b06d34d92895d584a30a2f7a28db9168d8914b43b94c5090fa1189652e52352042a426a269f5a0e87603c7aab93377a1c593200a1b3577a886f9b58c9895a2e9de3847a79ffb1234c8eeb32928b75b74b7fc4ec4d916,
  0x153041d3573159b89ac0a18763507ad2e1acf2df0072e3000535431008a318c12e10032df32d79614275103c7aab254c29f8b567a90717a6b29c5143003985985d8f5b8dad197110d02d10902bb5991390f96889652e52352042a42631d31530e,
  0x13191dbb96b5f99094ea325841d2b619b1b079fd42702a9378f5b4b9449eca07915a2b07174eb8020f7989f38ed9219e78ec8ebb0e1ab0ee8ea0a53d88e7a09b95b79b4e9e6c53c52a2aae69e8c2eb8dc3071f43010d0191090174c212793c896,
  0x13563483158faa0a13d7af18aa178aab0789ca35873a34ad57a89b53507adb65b97b749e6b62b37b1fc3653052342641d3159b89ac0a18763577ae31d55f1ac89c898039316b8b458064a3386f99da1f9823913895992103232c23292d5ade2a1,
  0x1798c498dcb37b4cb99c2f859c2e8bbb98ad4af99f39e8b55b1ea372c2ade2bc3211f659136f48c0b492b9258df8d8a1085d88e3227928964264259a3a369df94097b7b01ab91a24718a24373d55f31e45a0698aab0789ca35873b8ca34871896,
  0x14809af97b7b0b05b76946a1db8178f13d7af960a1ca1b3577aeb8092c8ebb0eb009e69268e5b60affaf279c1777ab52f17052215c521157a21a31a2c43003942b02f42702a424025b8892f8f587e9ecb5431477651714d53117552416120c85a,
  0x10a1a391767b300586313b04c9a54512fa89489c88898f8930392fcad155419188c03b2fe88f88b382861319315a38a0f17216e93a070a1827a7b287f2d50052a13281ba31919156432f8f1ad2b7b8909b099da1f88f982b8ea1e58534b9a5973,
  0x1953c52b1fb118a33182a288e89fb9ca1b8d700329688b52f52151c35631d30e9ad97693aa199403157b400694e9d0a329365841d259620827a7b2b05b76946a1d915a1392cb9b926b9a8e0b73b2dc5488c88b38b3568613273193159ad1aa93a,
  0x1b158baa119754180128d7a1b88b52f52a52151c31d30e2ae20a97613c109a3b9403567b69d437606d35e48f0bea3a00038b38232231bb5d1777b537759320091591606d35e90eb9fb9ea3a1767b3b9db52a379609e7b640a5714a1c9e58e5aff,
  0x1b7ec43c52c79c54ae1b7709f78c88b357b6893aa0a3197b997732f03930599d5651baa40a1f88f98227b1e4a1e9e09739bb17097b792b05946915a131777b5a3fb84002b5331a7753157b49608ecb9ba1c4bba3ea3da3c8fe3d0c58b73c79c55,
  0x1c79898c55b8bc30863b078d745104f88b35732231d31b3142ae9769ac8f9a391417ba1dbb96b5f990937b339b19449e327a76e915a079e4898921b07a0986293cb8b44d048a1435175ca33a138ed92bb7a8eeb518ea9288e7925b798e8b4fba2,
  0x11730a11710a027d1e6a4358b35fba3b1b3b89208ddc79ba0b228d7a4188b31b2ae97697d9aa34f7bc0069d0b339b199196c9c0b3a92c92196099d92d8ef95c9fc95a99b95b4bcb563b893da4135a32834e305b1a31d55f1ac45e072c59c4aa40,
  0x1a399cd7bf74592196092d9fc95a95b9579150a13dc06d7bc93d34e79f9cface7ba920c4191eb7cba4b34c45c4cb2c35732231d31b314b6893a0a4a3913a7be32f5651bab4a305a4000035d34e32831b8702477bd72d16e00688827b1e42751e0,
  0x13507c274592196092d9fc95a95b9579150a13a606d7bc95834e305956952a409be2464f245ba449d77be31529631a7773272cbb84ade2a242b0303197b9c58b2eb4cb99c2fc55b15b9c21116d9e9b2c52a52352151c35731d2ae97693a1090a4,
  0x18bab52b2c52f52a5233579c19f593a109a3b94006b7c475ca33b65b97b749b39ba98a98593a8700a17c377531b0a4a48a4394cb5e365921b9ba09b9aba5a47a378deb73916a2aae690eb9fb9ec501ab10f9e8af99644bda464892b39f5918a45,
  0x152215d9efb4cb99c2f9ea85db119e99f28bbb98ad4ba8a119e8af9ba713cb020707c524838235da42ba6a4134e305952a409be2464f29da8909b59bf35b763a3a9d3b9d32693087f2c3b8f94696095ab1b7c3b0ab73916ae690eb9fb9eb09c2b,
  0x1a4b0e534208a8e31780068e2177088c258e147a7a6937a1a48836b0003b93aaa2d9c50a497c3847c79c434d95d9c3958956b1aa4aa449d775f99d99bb1b7c3b5e7c43507c2b0fb59910b439111767bf3567b651d153ba9c59b73a2452e171b87,
  0x1baa92c1a91181a70f692a1a50ea1a30e99280a53a19268e7b798e4b7f8e0b70b37a4db2dc549e8a35c5aa3490388b52142c3913853502b3af313da199cd7c908a8818e99298e3923ba5b8275398e1770ad9053847c7a4c3b93aa31da2d9c598c,
  0x145405bad57c59e7bae9219e69e5b4ea09ba5a21a4bc58c4dba9c7aa249f09efa31b09afb9ea859c2bc5b9759f2c409e8ba88d64bda46c32a502088a3bab89fa4f52e1710032d49909ea3282109389379e99b1917945944ba89e3915a4ea07a13,
  0x1a348a9ad57c59169e69148ecbaea21a4b8e6b4eba9c58c4da249f0c7aa319eab40b94b09afb859c5b9f2c2bae0a37bb0a508d7968ba717710e8d40a17cb77531b0a4a48a4394cb5e77fb0f910b439111767c924719f55930cbaf89c8fc8738fb,
  0x1a3294692891595d06d75f9c3958a359a8a3413c7c5b26bb199bb91b1b7cbb0fa21a4bc59c3aba9c7aa24b87a31b40b94b09afb9ea859c2bc5b9f2418012c40a37bb0a5071fa51c321777cc775a488ac94ca178ab94bb0789c06b77fa358738fb,
  0x194ca2731b7bc9289919b134e30495d9c095295894b8749a894392db6fb8aa2c95bb6ebb29f0c49b2e9eab69c5d8d89e99f2c55a37bb0a508cab78ad4b8d13f07813b0768d714105688b52352146045341fb68a3b94009f7cdb530032c3a48b8f,
  0x127d77fa1792791589c8fca138738fbb65928aedb635b9a53a52b5a7cdb71a35872a348a9ad57c598fa4ba2c52215d9efb521777ccc59c4aae7c7aa24b87c2e9eaa11b15ae09e99759f28d7a508d69e8ba8b55b1e03c7ce00688894eb8e314775,
  0x199ab211434d8a4c3b93b03aa98598c009a553d0a1b957357751984a21a5003c7ce87ea249eaa31c5ba379f39538dbc33859ad1c408d69e8ba7918a5479199c4c23d55c7b9337648f0bc99088827b210a3fb84ade2aa8ac8ab9389179459b192d,
  0x17469964880aa995990888b8e27d1d494ea12a55943a2794c92dbb1a54921928c5e0a53c6b8995dc34c44c45c4ca298d795888ba26b68a259aa0393497d20058a613f06a13b0688a545a31c89c00035d98a31c14493a8700387d17518ef99c999,
  0x1000a57b68b6600910b7d497ba560a11710a096ca43bb395ca4293da419cf34e7a893b9b11417a08f79c094286244d2f23497d20387d1c3cb2bb2ac5fb28ba0c38a11b2c31ca26b68b6613c7d39fa7564512fb13f79f8eb8ec9f99989f6997380,
  0x1488369380781b8abb2953b6d8d8c55a12b15a1194c89658c31c9a3a0817013eb6637c7d51ec9c7a104890ab94f94e94c9289b199195d9c095813f078a359a8872a3413c7d331429c419013b30bb4b2bb89b18c37ba0c3831d2b8a118d7420022,
  0x17bd13f79f3292dc3262d234f7bc42c03442b02f31a2ae41f01b31d2b8b8810692e01710b7d410d01941c2a531978cc3bbb7bb1a11bb4bb6b91a559fcb38c41c47c5dc3ec4cbb5ad8b869ce1767d69779fb2fb9da4509fa7568eb9909f99379f6,
  0x1b2fb91a559fcb38b18c3ac7ab09c4cbb5000b869ce7d823295d37c34d9589c3956b1aa4aa449d775f9899b3a5b98aa5a985a2503a06d7d771713c7a8349a59a589c47d593849438d27d1ef9b58ee9ca5ca9b438359620859921058d1ec903247,
  0x141f01e41d019bb90221090211070208d64212b88eea11b51b97a55b4f8e4b7ec4ec4dc7ab09c4cbb509f7d8000b869d531d7d937648f0be3232ca42602dbb90221090211070204212b831c765b127d727c887a5c4d9c601767d699dbb1a11921,
  0x186f9ff8ec8ee8ea8e68e88e40003c53c23bf3b99ba9b8860a0087027d7db252385365a09a474bda463b9b31a003507da252385365a09a47b8275ca3399c4c23d55c7b937b586f9ff91606aa5da5c4d9c601767943232ca31a2ae3182a542602d,
  0x113ac2a8d023f1855517372477dd249a5ea162fea1189635434e86131c30f03c3517de70d24319c24119b24518154a18394286986803c00185f03730b7534368c200035186131c30f86003a2477dd3d55c7b93377a1b5932003577a89b53507da,
  0x11ec9e227d7db9449deb817e0c4b7dea11a5571f4300072b631d7d9a149e78ec92ab648ed9e5bbaaeb8e7b7e8fdc43c5291dbadb3ec78c3030e293bb509f7d841387cb869d57e14d917674eb1d3852b397e98c0090717e018e8ce8f18cb8f089d,
  0x1bb902c10702a10903542c2db4202b74262c90003283228790097e308947b34330e293a5417678d9299289235b9a3c8fe7d806c7e192091dbadb3eb37c6188e8d7a60ba79187e276e8988d2ae289e8f18aaad28f4b469d89d775916e76dbbb27b,
  0x139438a38437797eb5d0060087ec08c17a006177088886c2500030e178a6314d20c85a14e21114f21315020b14c000a621181a80071a70f61a50ea1a30e98e7aeb0003bc3b43b01b01ae1ac1aa0a17e803cbb903b10903a10703900010ea61023,
  0x109a31409148c36d484352480349a2971fa5138938137d17700906b7ef08794f88588388447a340b127ed00038a38437797eb5dbbe0bd94fc2cbbcbbd00038a384b0406d7ed0da4993949d6c2c1750bdbbdbbcb5e340a6387ea31517a64535431,
  0x17ef38811d0087ecbc4c62968bbe3851133800fc37c0f1179a744dd39113f38b1293760e639514a4cd3f3bc3a734c03cea724b83b34b4bc23c8a71a70bc1a6dbc0a6aa69a68bbf4550000a5a650284252c1bb901841d2a6ad641929d3200b5318,
  0x13f73422ec37634662342003a43606e43c6293f83aa3a03262d100643071e44875244978644a0a244262b41062140b61f40061d3fa61b3f9000a79007c6386b8daa4d8d8a650001ac1aa0a57ba7f17e33290d13230bf31d0ad49538bbbcbbdb5e,
  0x1a801789e1a7f1371a40071a71221a31201a910d4c8a7e9f8b567e8b23c3da4d8d9bc8a7d1aa0a41ac7f40071a51371a71221a31201a910dc359570a57f10a17e81af4551ab4511ad45371e448752449b23c3da4d0a3a7cbc7a7a3f46253f6627,
  0x195e97992895597895d9db9dc9589523487a89be13d0629dab469fa75627748027547f27347ea1248108f9b59bfb659ca99827d7d70713879c9997c3cad49c8996c358d7bcf27fa89bcebcdbc1a85bccbcbbcaa82a25a0d1737f60aa990af4bc9,
  0x1bd498998bad4bb7bb1bb48d75cca93a92a91a90a8fa8ebbfbd3bd2a8da6bc6431d2b327a1ad9ac9ce7f85a1a3386fb329989a927d7d79979a7c3cad49969a6c358d79bb9a43c4bcdbd0a8abcbbcaa82a25a0d1717f700a90e91417678292a92b,
  0x127b44e24744c14344b0064301ac7f4a961ab45117744dc653bebc1bd5bc0c64a95a941a491aae289e8f18aa8f489bad2b8cb7b89635486124603c13b7f92f28ea9529a99be9a79da89a9a613a75948008d16e0068881717f727d7d71737f694b,
  0x11ecb619e2a5f9de94491590c921a63a0931d10f9e7929a9893c9e5b4dbd6ae93aba6aa69bca994a978920a106c3507fb76d9379b1944b4b915a079e4c4bc2ab0713b7f9b8092b8ed9e78ec92a8ebbae9e6b50b95bd7b4eaf27f831c2b6ae1b77,
  0x11ac4bc944bd99e3915a94a07a13baa2b1250b0e0a53a15c0253924b7fbd68dcb37bc894a35031c2b317816ea191767fd1639ed52473520d776a178f7109775942a119e8a99879bd94b50ef4bc11188b8a2ad732631a3181adbd88cd0083517fc,
  0x186f45a31c8a5c3cb2bb2ab29c663489858a087003709f7ff1ee9c791690b06c765911b40b421767fd31d10fc4b7fc8eb8e990ca63a9ea98a9da9ca9bbdaaee8ec929a29a2ab5bbdeb4db11bddc48b72bdcbdba8216eaf10a17fe7fbbdaa2a937,
  0x11ad860a0c8700390a18028a707114106445f328459316aeeb5bba593c8e0b450a3a7cbc798593a8f90393508017dbb1234c27c75948008d16e7fe90ca63928929a989225b3a03b5a7ffad4bdaa11a2abd9c68c4ac67bdba82af18008a706a8a6,
  0x1c5fc67a628968999b8a97a0c9ce03c14080500a914c60875787a8027c0701778040a448735d176745b1235f9e792db58a4298f95bb57a41ba6c69bdfbd0a9fbc735134f34831b9b88608f9a0e03a27d80307193b45f3289b58ee8e88e0c66351,
  0x11ad8071f627a7f896bc3b92db5895bb57c69bdfbe3c6438835132131d2b38fa9ce176806aa00a0b3ca4396cb3a9b117780427d80331a103ba3a4134e7a892ca4b95c87e93dbe29cfa6193bb9c92dbb1be1a11ad4be071f45198895bc4fc65b0b,
  0x1452a5a247aa39d103934f8089d438106d3829639d3aa2176806320119be69789dc92c32612fb1c45806435a9cc805a4b87ebe2be04cca2293f8028794bc11135080113d04644d2f2b1a800a11ad4bdabe5b9ca2aafbbe4c43c67a62bdb178b67,
  0x19997534508659548dec6a899a5a8661aba28a1814180b23d38035495ea01be93181905542fdb903b5aa4bc7450a5a247aa39d103934d80a12f3270c8936be88e0c66597be79d14c7809248a4238235d4ba104a3a31a197556306ba63b7a9fbc7,
  0x19ea8b78b800021221052480d00096587b8be9f400032631d876aa700096587b8be525aa6aa57761097758ac3191915573055552fc34f80834d80a3157a0898b8b45305645104fa9b4c78099e8963be235a75c952a61be0879b8c03730ab9c988,
  0x117520c85a80eaa7a9b4c7809b909dbb479bc45004e9639cface80b86f9e8aaa356200be2917a1da61b07ad4be0bedbecc6ba1175345098895bb6eb24954b23b6dc6a899a5aaa313aa1809f80f2cf52e171acf2c3a2300032632387620f80e162,
  0x1350be79d54bc814252a09385765ab1ab0c6dbf0befa99a984c7aafaaeaadaaca52b5a80fb9caf7bd6aeaae9c44c6c899a5aaa313a9d503c070811776a2910945988b314008aab23d38035495ea01be993192f89f8f50032d5b549ec109459531,
  0x1008726954c67517a644311ab0a4006ab2777aa7aaba9bbefa99b63aeb8e28e1a1a385365a47915aa20717a6b598794bc814b9ca9ea63919bddae9c44c6c3502b3a971779d530e815365a47915aa290c913921929a98a09b4dba5bd63b8aa1c64,
  0x1818aa2a9e071390ab2bf3a61bedb9cbb68fd8d8bdcbdba9713a9ce03c1778192329a695d90fab5314810a2baa720f80e3278179e8aa8c6bb24c37beaab4a289698182749c895c9d3ab38e0c66be79923278173eb4cd145b1b39d32d2e54ae0e3,
  0x1b9c9998c0bf2bf48dfae9c6a3142b3a979e117299200821181c80c9eda9ba9c9ca9989c99979c8996bcf99094ea9d9f99f6380746943b0d879a12384367937b0c99994cc69bd3bd2bd5aa4bc74892b320c1ab88a10e992876ab681135081506d,
  0x1531175a1294c928aa995db9c99bab5314810893bf6b70b28beaab488a99200820d820004ad68adacf2c310d45f10b45ca239ea9e8c62aab88b3238bc31481e0a0a4389416f0b196aba34ba104b9d41e01d10a004ad68ad89f92b87b979879bf5,
  0x19a99a7ab6c6fbe8ab3bf720d820b3a07174e1778199e8a9ebf892dbec921c6b95bc4fc7bc3ac6ebdba97b6709f82285a80eaa70072d100032331d21220c20a008bf7782be64c011a3202bc92a95ebe993192facf2d54240258f5b549ec109459,
  0x1ab731c13c8f835a824c2a247735bfe58b35fbfd59738334d1dd5893563431cba2e9c73551f8aa290b96b17678d57f34492bbb3b0e929b07a11b8c925bfcb60923a7aaea8ddae8b72bfb9cb34831c2b31ac13a10e0a1a3996982381e21181ca99,
  0x1abaab9a5ea16abc450aaaa2ebc9a805c459958d38e38838034831c1ac1789e117013aa1827d82646b93b8a68ce8cb8a524719eb07a11ae189d000ab731ca0c8cd82500924719e8cb89db4a32845e07124346b93b9b5241abbabaab9a5ea16ab8,
  0x1878bb3a9c92ac07c06c3fbfcbbac05affaf2822a63c041aa7f41ad807a11be5b9cc0306fa66bd3abea6ea85bccc02c01c003481aeb6717882770c8c22467393551f859136f48c0b134d1dd589bff096b1a82516e00693993696335a82486f23f,
  0x148e481093a15178827b71c0cc72c5ac03893be4c53b37c6ea7db6734882986e08013f07f13d07e465339b4a33b0003603551448a087056982876d16fac08269e227b210a07938bbb917494935b10823c7fc09c08ab18c0ab08bec6d90ca9b92b,
  0x11c22469411c02431bf2411be23f1bd00032d248c0d0092471c22451c02431bf56982835476fbe6bf5bf2a3121081ea9ea99aa8ab21aa7f41ad13c1774cd3610dc35d0d349939997a95f92d9219a99595cca93a7ea90a8fb563a75b89c435027b,
  0x18c087a881bf092b878c0fc3f923c73a613488298e288cb9c8bebf2baa09f82b893bf6c43b20c6cc0e8f31ab176b6707182d332b1a2e75641b954b18100035c34387024582c0dc49939998e95f9219599fc893be43bebe3c64c0e97d07109f82b,
  0x1c101ad0f0929b8db5bb9aaff71f451c7bb45b73b72bfb87747a35b35534fac1a978760a18301a355c31845906393b86a14104845530d44c2f4b1a2f055118724294182c35d0d334208ab7197ac7d35476f351753b14921b13a0996e1787ebab1,
  0x18f31abb67071833390bf3bedbb6957983981376ac290a82dbf8b9ca15bf6c51beac0e8f31abb6717983227e927a1eabf973a3f894975a121730a1bbb974a3248735d944b14915b1306d34dc09ba69c3c12ab0c08c1190c21080da9bab1878b9b,
  0x18345901f821080da9ebf89c3c62914aa2919bddb45b6bc6c877ac3ab4a3b17783536f48c0b6be63202bdad3915bf58798ba06d818999bd6b45c6a591877be7a4509f834390bf3bed17682bbb6957983981980a63179832bf8b9c8fdc51beac0e,
  0x19379eda32944aaba2e9159c3a9ea07a13c11ab2921c13bb3a9c92ac07c101ad0f0a99a61a09b5b926b95bd7b4eb9c8e28a471f45193eafbbf6aeac29c6e896355ac12461ab88a8f9a394bc836765921ab0a0906d34da9bab1928b5b5b9a3c8fe,
  0x192c95bb5795c957ab30a13ca32680cbf58794bc836177835179a74833360828c0da31c04c0cc728b8c5abf2afbbf6c43b6bc6c355ac12111abb672468379779a19a099f99e824bfdbfebab9e0bcf990938aaa945917c7f96e87a8c0ab0adda12,
  0x183e048af006313d06244c2f445831855d1a5b1a2f0551189878a998e78e48df3b1a83bc7ac32471ab1448a08700a183d390bf3bedbb6957983981980070835913bf8b9c8fdc51bea877ac3ab40a417783c3a59a7ab5ab631481cc6fb3a92db58,
  0x1c7bc37beaab4a0e9cd8407e2a2a1ac7f4a29a947bba7ba95ac63a59a7ab5ab631481cc6fbe894bab394332680c98fb0dbe107182b5ccac5ac4a8fb5683d17783c8b8360828246837c0da31c04c0cc72c5abf2c65c41b6bc6c355ac1211b671ab,
  0x1b4a2fb8f09fe34c87013b843a589c434b9c3915aa290fab5bd63b1a83bc7ac1aa3a0e06c3158420018a49be87388c9da89aa9413a8299fe1ae178a0a34884181c21081ea999a99a7ab6c6fbe8ab3bf720d820b3a9e892dbec921c6b98f95bc4f,
  0x1babbe88c0525aa681e9d3ab3bf7aab31584234884198914377b35620036021ba1d59c392350815aaa917b1281895fbec879aa217684095995ab249e8a31c04c7292dc5a95bac6c0398f06fa66ac7a71a87bd2bd5aa4a69c00a95a0e84431c9da,
  0x198e36182ba318971770d197a07084492d95baa999b9219fcc04c72c5aac6c0317bbcec15c14c01c00a95ac80018749bd8728a98ca13b843bfe9e0ba3a3a34d1ddb9692a95ea014ba104b9dbe993141e01d41c01810a004ad68ad9bf9b5ad3bfd,
  0x1829c7fc09c08ab1ab0c12c6dbf092bc1692ac07a99c0fc3fbbac05aff8a4a618e288cb9cac8ac6c03c7bb45c52c6ea7da0a13a84776f177088881bf49533abc64902901a2d0a4071846080af007f13d07e13b07d465339b4a33bc0da1103d4da,
  0x1849354b5fb90990a129dba32b1a2f09c3c111ad0f08a4c10bf48965b85504b44519491789e1170a1834984832eb4a9a099f99e824bfdbfebab9e0bcfa2e990a07a12938aaabbba32945917c3134d9c3c11179a74846bb335583ebfcc101ada2f,
  0x1bfb5c15585545504c33912b313b0a40a103c17684a4bc9e32b125035130b1ad126ad2357841349848937944938945b7b915a0790ca63c0f923a618e2b9cac8c178a4928baa921bd6c51bfb5c15b85585504c34b43913802b317613b9d503c178,
  0x12464f242602b52a16d9258a413a847a11c7fc09c08ab1ab0c12c6dbf0c16c07a99c0f8e8aecc05affa618e288cb9cac6ac8c03c68b45c52c6ea7da0a84b9b630d0372f935175334c78ea1517884945405aa13b0e8a4924b4e921bf49538dcc42,
  0x103d87614384d0491427368673491d43431cba4894ca2757f34406c765aa291488dbd689638537c37631c30e07003d17784c71e35473196b1ad111a2e9c7c603491d4a2706c765aa291490c90b47b90a84a4c21258c25551905511893222c492b,
  0x1b72bdc89687739131c30eab40a103d00607084f00586a14107913f07813b076868461336a2eaaa00059958d14486d27d84e83035a32c35431a34e3083482f645f07345906545305744d049a9bc16a99b5bb74aea8ddb28bfb87747a2b3a970a1,
  0x1addc18c13befaabc06b5bbdeaffa9e8e2ab288cac6ac803c84ba61b9cc03893bf6aea3b7bccc02c01c000a41ae8507363432253492302b04bc27d84e917915a13a0717784c1ad74f92114384da09b0ea6388dab1b60929a9e8e792398fbd6c3d,
  0x1c19bc9bdfbe3c741780090718537260079eb4510094db30e0e2c198dabc8517a64aca00b2a74ac2a94ad2ab4ae2ad4af2af4b02b14b12b34b21ae85085e7bba7bac90889d68841750cf1730ce16f0cc1794da88197a07084fc7f96e87aab08c0,
  0x15c425cc205bc23b5b82305b271486c35d13dc1f35411bc1e34c0fa3480efc80bc34c03ce4b83b3c24c19c69bdfbc1a6dbc0c7410e0091788544d99d6938b0593749438f48e37d48836b39127fc23c225cd27cc21c2086c35d13dc1fc1ec80bc3,
  0x14c63e0c24c19bc9bd3bd2a8da6bc74071856094481351a1537c2315b823086c3480efc77c76c24c19a7a3b1a6bc741798557e33290d13230bf31d0ad49538bbbcbbdb5e7efbbe07185339127fc2338825dc2238023c37c2313762265cd27cc21,
  0x14cd3f3c19afbbe43bebe3c74858821aab9e83270c8b8f964a48b8d9689d6938b0593748135149338700985349438f48e37d48836b17985539127f38e273c23c2237c2315cd27c5ca272c21c205b823086c35d13d35a131c1fc1e3480efc80bc3,
  0x17ecbc4009854c62968bbe07185617985539528ac23c223762265d1287c21c205b271486c361148c1fc1ec80
]

def certLeftp4 : ℕ := 0xc7ec7cc75c71c70c68c56c56c39bc6c1cc1bbc7ad4bc4c0ab13bf9bdcbf1beeb9cbeabbfb18bc8bc7bd6bc7bc5b9cb1fb9fae9b91ba1badbacb9cb18b23b99ae6afbb06b45b37ae6b06b89b0ab37ad4b82b73b0ab6ab69b68b16b20b45ae6b29ae3b50b16ae8b25b39b37afbad4b28b27b24ae9b1fb1eb10ad4ae6afbaf6af4ad4aefae8ad9adfad9ad03aa269253266250127111acaa65a73acbac99eda94a9ca8ba8c8788be4bc230ab22b382a897a3f97496e87a928929922ab2a96a8ca6987c4841e620a9e58969d096ca618218fd722a7a0d19f4aaba9ba9d88baa9aa88bb88b0f995caa397988c954aa12e5879145a708e58e0a60a9a7e2a2913a8e5a7aa8498fa87a8ba7ca85995a88a86a6ca692b3a81a79a7ba77a75a613ea86ba6ea6ba667ee3673799379248b090e99d99ba548ef9e79fc99c9f39278ea91c03a3814b2a2ca379761e693e91ba4292285e85d9109112aa8ba92892291f88e8e83548e691138b85d99a1dd0be1d2a298a4a069219990209f098685e2c3a09a20933a138e38e291b91d89a92a92488e8d72008e88e48db8d88f78dc96095a8dc91b8d98dc91da0fa0aa0d8ec8ea8e68dd76d9220989d406e2688e78fe0ad9219fc93f98745e29801c9e78e79e58e48e391c9e29b69129109be9d98de91f90e91489391291d91b85e93992c94398b9208da91e91c8d95a18ea9b299c99b8db98f88b99a8fd8de8d889699d8ef99995388e9848d985d8d497f93d93f9779548e08df8938a497196f90d91990d91492896095a8fd9538758bc94288e94788a8ff9408de9299238fd91e85e9198978d79189149108bb9068ff8fe8cd8a78cf8ed8e98e68e48df8dd8db87e8d888e8bb8d78d088d8ba8c38c18bd8bc8bb8b98b78b68b28ae8a88a487b87388d88387f86e8691b16288528518453c883f5c65c034947b2b327d13a3bd41375323f14324900035181b0ee1ab13081672280c4c14bb4b94b581021213a12480c21020d6281778043ab1716282930f91041302b30ee0e31784bd0a47fa4c85c64c25c04bc17b3b10a33b83b117b3c43c33be3b73b56281787870007f54c21ae6280007f37f20e10e00df0de0713d83c63c43be3bd3b83b53b13ab6287bb17b06f7877f00007eb7ea7e47250ac14527b07135d27d4b55b82b31737d07cf4b54af0007ca0c50074463bf7c845b2ae0921ee00000844c35e3b71061982d45bf5b90a00700a403c27c7b10a10610627a834b7ac4b43481ee2b37a50084aa43409f34d2b309f14e16c09e7963513e73883773d512625207003c73803b75478e78d08d78872b17607003c13a03603c3c317678146e46f5b34af0a009b06b77f35777e3bf03913a3ae4bc09e23d17716377902110716215821377745b71f00845977424874f3b976f1ee1eb17435d06b3653763162fb06845044c13a00606c06b0c82ae06b0c675e09f1761403853db27438236971f17a37c1d435b2b375f75e31c30406a0a03b03571ad75d03975c38e3c21ad7595841701732ae14209f06d3a571723234c5a108e27c1ad03946145213c13c1263e23d03be3b724835e0a11ad14206d75600675474e17a0a27533517513eb1ad10e14474f39e27e2273473aa1780a40711753903c911c0371aa0350040cd0250312bb2cd0000b438237137006d44d7530002cf0ac20a3990da2682893ae3a53db3e33d13ec0f00032f20fb42d41c00132d0c600608e09834c00238537c0bc0ba3763883647457442450080a13be13211000513c0c50cd0ab38148806a0711db2a100401610927e27425e23d2272323e73dd3cb3b039e3a725200b4a74a64a84a94ab00943f0a438900a00248908848548648709248806d3470ac1765240aa0a90a836c48e4bb38535424614209f42813c7171420a403c73c24300446621110e2fa04c11013211c1060fb0f00e53dc3ca3b83af3a639d0033bf42341640f40a4043fe3f844542f45343152400873a1a418e18673900903713d19d00573621300720f20d20b71f19e00546014f17216800843543316216116000035a35134c34200810b0120112981983032f105413c13f05d30a4392cf35434e13a00031530b00106104534800943b75273000644016e2790054bb44943a44871e17627a72b27b08708608508443c3473460037260040002b12bd10e11a52400644132e2f207704603a71714103d4d53a105b05a3122f623e05d00504e04534814270c44744a78670a20f707
def certRightp4 : ℕ := 0xc1dbafc63bafc71893c5cc57b34c1dbc5c1cc1ac0cad4c0bb14bfaae6bf2bc8beb8d817bbd6b20628893bd1bc68bbb34bb8b0a95bbadb699e9adb920920b35ba1ba0b16b23b6a8dab09b918fdae9b06b83b29afeb45b37319b2dae8b0ab37b188bb8e8ae6b4599db3ab29b1fb22b29ad199bb23b20987488afaafc85d91290888e738ae98b98c5ada8854b438b3855c75c1357351a4e85ba72acc86b9f4ac6878a70aa1a9b8c027c2b1929361568a11abf975921a09a9da998e5a9ea94a6ba7cabd35434f35b926a79a7f939ab2326a7a4c08934948bd9eda9ea9ca6092d960879a794b892c2b392ba61a7aa8b00992132ca888e6a7aa7988b1aa88c1ab924919a85943a88a86a8ca8ba4fa81a87a84a83a7b17b8d8a69a78a768594c93aaa6fa6ca6717648948fa5f8e610c91192d95b8d792192c99a9609e892d92891f4305971af87e9f3a4958a8e291f9e78e491e98f91291431aa299e79e591d8ba8ea5899e591026891195a58832227b8bb897a0599c9fc420a2398791d3239214bd06aa149229208da91c8f08eb8e5a118a427d8e98e68dd8da9428df99d99b8de91c8db8dd91b98713aa0e8ee8eb8e88e027a92448406c0705c78e8a0248896095a9f700010d8c141e8ec9258e692292391e9e303691190e9524588df91b91291087590e91f91e91c9d096c94b98f9998db91d91b85e1718ec2b399d8ef8de8d88d799b9999538db8a498999c99a8fd8939578da8d898600095c09e0389208fd95385d88e97297006a87593491692a92d95b9548e085d9198f791994817a1ad9188e08ea8e492091f91b89388e8d68ff9159118bc9079000a08f914089c8ee8ea8e78e58e08de8dc8da8d98bc8a48ba8d18978bb8c40028be88d88c8ba8b871f8b38af44c88d89f89c88e88400413e86a3f84461ab0a409f7f31aa3e33d13553473497594c94237f243973c74478843975237c4b42b34c630f4bd31d3dc3ca3b83af20d35c3283222111637774041ab27c40f00640a00931931b32734831530f1ab2b21ae71f3e33e23d13d03bf3be40f3f841c40a4417f342842340f40a3fe1ad4407f34883e20004457f27877bb1a91a71a51a37544c34bd42d42841c41640f4043fe3f842f44a44043f1af7ea47b51743041317743b0024893b02b30f03a571e0c603d0083a73a644d3504921ac1b100007131c00031558d1100700684875bf4ba5563293b83b93a70a44860702ae1081ad13b45914048132c1d40f035030e31c20c2af10f17758531514251752b3eb1431104c83915925c64c35c10a106b24643a07017906d16f14327a1aa09f06d13c7380a45c01ad58c2432453a639e39d4840a135c00013b5c031c04c4b93d03be5bc1ad52521142000452452000821010b43320e20d20b38303d5bf07127d27917658b07058c38535434c45b06104c0451760a400249232d09f17535a0a400875c5244c75ca38e58c4531ad23258475c35127d13f03703945b4863b635d2b317100114127400027d16f13f08e0062b317613a0704b53485b837c1414802b324732e30407705435c3564c84c24bc4bb5be38248627c17809f1731721791782b30a407135703d4cc2ae1aa1ad0a10a15cd5b23763bf17a1760a20064955c54c00011ad42d10849510710b42542b00217549359148d00871f43145300531c59607149838a3945bd5b95cb5cc5c65d04b409e3484b83c83be03852449217417117348106c00038017316f48e49448806b23f00903c00309f4c64bd13e1421731711754933883640025883182cf41c00439038f38938137737d5cc5cb5c55bd5b35b93842b22a92a72ab2ad2b124406f10e59827c06a27b47b27327527748027900207148908871e17317116f48917927a3883762ae1aa0033c44c935d1ad13a13a24100910623f24614255545035035b35534f34d3493434c74c14bb4b94b54af0a009f3c33bd3b83b73b53b13ab0a362875371f0000a45c024524324103924203c00524513c03d44843543316216116055900010d51752e52821021300720f20d20b43152435434e34810e00410910741931b55755145204600514145403b32635a35114200455d55803645844c35124624900014317017b17400a13a24678714575300017827c17500a17517317116f78747a06f00030f10c72500300531c32152900827f03703946144c03c13d0051422b04ae13d13b45544c24045514013f13b34c1440392b57bb0002b2008534

def expandp4 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 2137 then sym :: acc else
      let shift := 12 * (sym - 2137)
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

def fp5 (x : Fin 4 → Bool) : Bool := (64640 : ℕ).testBit (tableIndex x)

def rowsp5 : List ℕ := [0, 3, 5, 6, 7, 9, 10, 12, 15]

theorem rowBoundp5 : ∀ r ∈ rowsp5, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp5] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap5 : List (List ℕ) := enc2 4 4 (rowFun 4 fp5) rowsp5

def packedp5 : List ℕ := [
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

def certLeftp5 : ℕ := 0xc50c4cc37c2ac2fbdac15c0cc05befab1ae1bf3ad6b1ebe9be8b59bd5be3be2bd8bd7bddbdabd5bcaaeaab5accabcaf0b32aeaabfac2bacb97ba3abfb32b9aafaab5b88b81b80abcb76b6fb72b63ad5b51b47b37b25b19abcb10b0aac9b08b04afbaccaeeadfab4ad5aceac1ab5ab5ab4ab3aafaae2e6195854a5727886880faa0a97a97a7f80aa6296515e2a134119d923804a73420a977faa94a9384d7f49e51e6a659d8a7ba77a6b9eda66a86a649daa32944868866a88a7ca7ea7d9fa8bc8bd82ca669e5a2ca34a74a6da70a27a15a6da66a58a639729708f09a6a563e081ca541cc89da09893908114828951a05868337864471893a47866a41a148689808ba084a1489381c89ba3f824a157008c488f89388fa34a1005c9fa9488e490a909899a149f9a15a247809fa88d890a1e358941892a19a17a168bb82e27ca0a868a060fe0d10cda019ff07c81c91a8e089298d8a79514819eb9e989528b8df8649d99d79d68958dd89288f9bf8e58594228bb86802a9cd8a389d8238b68969c65249b98aa8a19c89be9c98b38a489e89695471d87e38b9c48a489e8921ca89986798f8dc86c88d97b48c94d8a59aa9a83828b298197f8949593b92bb9ab9a98fd30c9678979a29a199b83c91699392d8ee9428b391292386b94501d8768730868d48c298586090c88f8f63b90d097697490d90c8bd88d96b2a96f196387b95c89588f3513aa8989539528948dc8e08900948e293c83c9389368e98db93188f92f9281d49258e28938918bc0a08988de8dd9010009188998e48909163bc9089079049028c088e9008638ff88b8f98eb8e689b8e28968948df8dd8db88a8c98628640128b28bc8ba8b283e8a48a289e89c89a89789582e89289084388e86487a87584886d86c86686182a84f84b84183f83281d0091751ac17b4c23b81ac3b529c8093c83ab8085c00a31f25282537530093bd7f87f33ab0a306f24914513d1704546b900935b0fa36f6bc03d0ce3b10a37df7a53886b917b7871437b62534131ab7d97d800743010f71f10741910f0075170007d41ac06f3c23b73b57d26282b27bb7870371ad1427c04bc3be3bd3b83b53b13ab6281421421b14bc09e10e7ac07b0dc7a50360a513f1747801dd1d42f90e40a079610f4af06c7872137533b079009f2bb00638975371f78b74c78810f36b78553430f75321300771f4305170a05bf4ba34e77e17116f47a7782e847374b37d34f0a400077470024513f7650061ba1a809511a3640ef0d971f3cb3dd36b0070cc0cb0ca0c934675b14075175074f74b26b12838f16509f73d73b59611a7350d944121073823f5257027877530302ae7324bc5c10001ad1416287bb27f06f78714575321010d0083853687021780a17230a172200021d3122b320d4c200506b31d0a817507071900820a0087167150a000036e48913e00827d09f29d1272ed70c04f00535c3532137031761427081730b738311c34870630b09508c58d06b5c54c04254261b508106d06c07031e4551400702dc06b09800475300003c03c00407040340440500503c13e31e3422ed07624124324514212711c38737e2b31770080560552c940635134a06d71f06b06a2d42dc3572c105f0586c910e3c930e1ad0a40a410e09f0c31743631b81c06c217417930d30c30435c3530f12bb23e37f3763bf1ad00a0b81d81d71d01bf32d32e0060ae06a2293700a14241a21a10a52fb31e1ad1766cc0704261c206b0713c40c532d1772291072b22470aa3e42ae09f3133ed27d14238836e1cc3540012d311137503a2493880a13760711792b21c227b05704227210e2080031b10e61ad6dc3630fb0db0a26db3170023120a02332132081fd1f237a35e35534c34321d00b3b811143d43e43f4404423de2d30651aa0a403c31a06d3133803762461420822fa30308c10937c10a42526a25832500a4202f53d807c08641f41d41e41c35630e09f0b03123240023d61b845271e3851aa13f4024004010390fb1070f10e60db0d036836f35d35434b3420033643b23ab3a63a039a3943dc3c612f3e13e03d03ea10e0086d304905f2b22cd03901c0180162612ba0500496c91790582c134c00810b01201126a25845213c1483f71611603d10082a82c23df3cc3ca0013c81421411402a904304252434e34810e00827d00024624317834c14113f03a0396ce09e09d09c17817413b14213e6c90093d240740840940a6c71713d717616e6c578627a6c200607a0790782f56c10036bd00400027d2711050f90060372a403b7523426ac0cf46c00020f69e
def certRightp5 : ℕ := 0x8c2bdfb8ab7daeabdd9afaa3343bfdbfbbb6bd7af0bb6bea870aea628be4bdab76b8dbdebdba658edb97bbab9aabdb02bb6941ad5aeaac1b8fa2eb9cba1abfb9ab8eb89972970b72b778d7ae1211b59ac1b488cdb26b1a843905941b04b09af4277890aefaedadead6acfac2abc868863858ab0834361569905a5831d9f94c1aa3aa3aa0a630719db9e524754ba3f57ea97420a702789ec10da95a63835175a7e59da94a93a7ca47a88a86a06a7ba65a6390f93888ea06a66a7da7f870a7c8ba8bba7a868a629d8a75a29a739e5a6fa6e965866a67a648a795198f27aa5775288f03c3558e6948895a5138b8e4a0a89486c59ca4103d898892868864a4782e97f8bc4818929fa89289c3439d7a2517693886689482e43097913b8928eda2e9fb8e492382e8645174c11ac8949f9a14a1f4b8923a05857a184ae8ba81ca159519be8683853761aba02a001779e288d8df89545590d90c4879ea91c89842a8de9b99da9d88248998e08db8b28d789d9bf2758bc88f1078658a489e88e9378e220e14388d8a98a79c98b28a19c88a68a08989c13568d92330029349338943219418680028dd88f86491f8f09b59a48a49a98fd89098096992382395a0399ac9aa9a83828eb8e293e94499c89088e8ce8cd94494389293482e8e494641e98887531506a8bd09f8659718909263bc4ae9779759729708ba91696c44d34996485495d89786b8f63b98e26de47b8988de8dd89217194193d8c09398b68ee8e042383c93048959306c9238db8928bb31c8998df8dc8d991a0a08e289288e88d3bf09e5b286527c89088f87e88a2768fe2b38ec8e78e58e38978958e08de8dc88d3858638614188c08bd8bb83c84e8a58a389f89d89b89889689489389188f86c88d86987687186e84386786285785084c84284083320c7508098083d837e3b88093b232d0a57f83c417521d3ab5b26b930e3d103c3c41ac5c03ab3943e13e03d20055562c24bd24200031d0a141300130f3a639a4b503c0004c03e13d75252100097d20004af0a53df69e3cc3cb0120113df3cb7d27d21790003d73c43ab3a671f3dc3c67743e103c2460004473753bf3b83b23ab3a039a3941767a534d36436321017547b37c1432c17800431ab1aa35a3565853193421ad4c30d07906bd3d03ca3b427d10e45317231e74f3ea0373481773220a53433e069e6bd3df3cc3ca3c874f36f21335c0f113f07a07907817903903d0034c34b43467382b206c00900546417434f3491733265c04ba4b471510f1b14bd1ae1a91a71a51a34ae47b14207132c43032331a3614cd55014213f3141dd4c73273152af00051740b1481763d83e01090005220fb3683ed2106c93de3c63e13d83d63e03d014300420c21d5c006d1ad1420390a41750025c13850000081110000a159148c1ad0a110b20e21003710720b3433c84c10a81ad09f6c20a40374cd36114345213c4bb4b95be1411ad17413b00616f5ca4c700035b58b48648400007022936e27b27d27716f07000817406d05f0580a403745f48610a3ed3ea07006b10809f23f2412431401421423880a103d46440740840940a36035a4cc4c632d1ad07013d13b4552450005b909f3df13d13b55e45e35b03745845514013e00032d2b31741ad1aa48949807b4bc31b31c27a09f00658b4875895bf5bd4ba34e38e5ca5c63c227c27a17127527327727949259617016f3123895c500827927527316f58548d2ae1aa17831a17958d0024203c84985240085c44c034c00948c71f52400358c7872b31ad2295c55901070380373564c203c3945d00031f20a224703935000a45444d27413f5bc09e5884b827d34d09f4bd4b40a403d58c06c06b48938a38338137d3775c65bf5bd5b95b33842b23be4c32a72a92ab2ad2b12b535745b1ad10e00848900206b38537c2ae1aa17148148517300438010e17931a31459227c27b07127f47b48027927527727337631517517348848e06a06f58a27a00038b24614224323f24100135035534f34d3493434bc4c14bb4b94b54af0a009f3bd3b83b73b53b13ab0a36285177bb78703b7531ad0a45c013f14145145914210910b10741d55745245013e31c14145434e10e00410910741f4192ba04f52810d24123f14521055155875321300703671f20f20d20b03914113f00035134c14203c32000417900924535400503c13d13b03d17317116f17a17600514414044c24624923f24124324514300617b17817427300027c17517817317116f47a07100030f10c6bc00500332131c00800103d3d100034823f3422b0346008534

def expandp5 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 2076 then sym :: acc else
      let shift := 12 * (sym - 2076)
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

def fp3 (x : Fin 5 → Bool) : Bool := (4277190656 : ℕ).testBit (tableIndex x)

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

def fp2 (x : Fin 6 → Bool) : Bool := (18446461503247745024 : ℕ).testBit (tableIndex x)

def permp2 : Fin 6 → Fin 6 := ![5, 0, 1, 2, 3, 4]

def permutedp2 (x : Fin 6 → Bool) : Bool := fp2 (x ∘ permp2)

theorem depp2 : ∃ x : Fin 6 → Bool,
    permutedp2 (Function.update x (Fin.last 5) (!x (Fin.last 5))) ≠ permutedp2 x :=
  ⟨wordInput 24, by decide +kernel⟩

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
    ⟨wordInput 14, wordInput 0, by decide +kernel⟩
  have reduced := gate_elim 5 permutedp2 false 6
    depp2 nonconstant rotated
  rw [eqp2_false] at reduced
  have := lowerp3 6 reduced
  omega

def fp6 (x : Fin 6 → Bool) : Bool := (18446461503260327936 : ℕ).testBit (tableIndex x)

def permp6 : Fin 6 → Fin 6 := ![0, 5, 1, 2, 3, 4]

def permutedp6 (x : Fin 6 → Bool) : Bool := fp6 (x ∘ permp6)

theorem depp6 : ∃ x : Fin 6 → Bool,
    permutedp6 (Function.update x (Fin.last 5) (!x (Fin.last 5))) ≠ permutedp6 x :=
  ⟨wordInput 10, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp6_false : (fun y : Fin 5 → Bool => permutedp6 (Fin.snoc y false)) = fp3 := by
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
      permutedp6 (Fin.snoc y false) ≠ permutedp6 (Fin.snoc y' false) :=
    ⟨wordInput 14, wordInput 0, by decide +kernel⟩
  have reduced := gate_elim 5 permutedp6 false 6
    depp6 nonconstant rotated
  rw [eqp6_false] at reduced
  have := lowerp3 6 reduced
  omega

def fp1 (x : Fin 7 → Bool) : Bool := (340282366524796441984608202420777910272 : ℕ).testBit (tableIndex x)

def permp1 : Fin 7 → Fin 7 := ![0, 6, 1, 2, 3, 4, 5]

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
    · exact ⟨wordInput 28, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 22, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 6 permutedp1 s depp1 nonconstant rotated
  cases b
  · rw [eqp1_false] at reduced
    have := lowerp2 k reduced
    omega
  · rw [eqp1_true] at reduced
    have := lowerp6 k reduced
    omega

def witness : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [0, 11]⟩, ⟨.and, [5, 12]⟩, ⟨.or, [13, 4]⟩, ⟨.and, [6, 14]⟩, ⟨.or, [10, 15]⟩], 16⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fp1 10 := by
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [FanInTwo, witness]
  · decide +kernel
  · decide +kernel

end PEqualNP.Outside.V_meta_102746__k10

theorem PEqualNP.Outside.V_meta_102746__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366524796441984608202420777910272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366524796441984608202420777910272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_102746__k10.upper, PEqualNP.Outside.V_meta_102746__k10.lowerp1⟩
