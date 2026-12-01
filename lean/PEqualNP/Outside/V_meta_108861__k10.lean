import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_108861__k10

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

def fp4 (x : Fin 4 → Bool) : Bool := (64192 : ℕ).testBit (tableIndex x)

def rowsp4 : List ℕ := [0, 3, 5, 6, 9, 10, 12, 15]

theorem rowBoundp4 : ∀ r ∈ rowsp4, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp4] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap4 : List (List ℕ) := enc2 4 3 (rowFun 4 fp4) rowsp4

def packedp4 : List ℕ := [
  0x10011b2272dd57c8089d06a748fb88c5e55181bcffaac2700149b86d70c7c101a6c0d80089a8abd5578434a2d0ce8a4fe9533f6548fc9513ee5400046c89cb755f25a2741a9d23ec1af780cb8d632a354c98d400066a043eb,
  0x1bd04107f0fc38efdd471c400e71d479c952072d48de9bd073082bf655b79501a6c3feab0005de3f87e8fc1f60d84e5f906f2700149bac670c7c2f3de53fe458365e645a969f61fd2a67eca91f92a27dca80674504d455eaa,
  0x1be4002ef3a46e6d501c1398040dc835f1068404198fd0623fc195f0bde568015ee2bcfadfe5ec0017b52dbfd16a6680319916865c5999516464c588007d6ff0068d2006344060cf016334050cb012002f628bbd77a880a88,
  0x126d80855eaa0009e700e00335021f5802bdc66da0403bff7fabda5b00e67800008bfa0bc6800319e0b86682d1960b0000d268100c8bc4e7dca34d0834bf8b2efdde54069b0ffaac06e78d558afd041b1f95f8d037d6fa5f3,
  0x1590b1132e012644c30796dc1d837060007eacb4042648169faf01974fa6553e5ffc166480460a4ea328018d14f633d3c0cd4ed82400608c0e23f02e833fce403e8005a2b230260611d817419f57181cc002d1589813018ad,
  0x11f83fa078ee388af07e0041fe1008183b6bc6e9ad1b107586606c281e60dcd74221ca0014ce184dc9b533a654c241b0983839b038d66171fc0134261400108d4ca9220d84c1ac0d3fd84b0892f0e44d44ce10736864002d2,
  0x1d0d886febfd18ecb009b2801d82ccbe20c3e32e092d1388af342b5a0703f2078ff821a1b05a96c3465f098cb069044dd35f081a170b800c300e01a0ff820a34e5007392a30e2a8a38efdc1d9b16b60eef5de9bd57a30d613,
  0x1596b1100e36c6b8101aa9382903f0a8ff09d851b31c5069044e6c0e4de62d499218aa7d1c60774c05971a6338b27f40197ec2499844632c238c747e2ec5b8b302e2bc5583d3240b7fe331fa0bd66e08b4768dd19ab355e87,
  0x10697b54941800a4dc48e8f4da5fb16605c1d8ab1b86943498472c6228b08cd72a03a20dafe1b16b60ef4768dd19ab1b4057bf1a06f5e91d217f4e640fbd0ff194a92c418d41a5ed1f905c02684c298c716e833ed15090800,
  0x18377b8c163c000ff19a5ed4db06800637c798ef19611d1ee34fa62cc0b8ab018693ec0019a3295a2b2d62601265812f6c558338e914e39bf78e1559e85186a342b720c4d681c0fc82fa37416abd257befede87f8ca710635,
  0x1c0f826f7e40c278231fe3a4538e6fde385567a1461a8d0adc831e171fd06346e82d57a4af7dfdbd0ff194e1827184ef683483a16db61d7c7d86dad038000a954903a0718f506b9912384747e2c000b4565a6cc024c898067,
  0x15485363322473e28d3998fc1d8bb1bc604258edcc891c2390c9a899c684bc395e77368662c9ffc219083463a8369b60d2932431560cb3b050cd40f32801e330018cb82433d3d3fd18f80f4c697c83ab74a6abd25a4f10dfd,
  0x1c86d541963bbcf84321641c4fa52fb692d2786f06607c8ad9c27617000a493220126e348348081ff080140cc00632c13b3a31f83b10e091a60486881119e0431b8004e69800464481e734838ff09d0d0ec36638a0d20ee3d,
  0x10aeda4e8b5b35a00150292c6d8d41bc22c34fd88200420213c7f84e20e1334203b39ad98e2dad4c78500029f5329b0e70358420031e60dd3233b2380f19603b2264673c8923394d54a75db685cc64e6109461276a7ce2e3e,
  0x144918d0d642d397e74de90bdee7c51de85248049b904c6a1a5394252eafdc61a66110e4904c5b264a6610998c949e717460424e6448e8b4da5f6fb60ed358370edffc19a6705a64402658c91370d20d4040cf8460e07e5f1,
  0x101e32c076444e5095509458c68687fc20c7699606611c87a389a89925e1caf3e2973686708642d2fa5b4569dd03a4748693c7f826f7e074f192d49138c2782034c2620f0d0ec1cc81f8fb1e83784590d5214d542516f3c66,
  0x1c6393f15e2dd39a2f4de90d277ff10e07c12d86138005249b50099626e413270670103fa15050bd63f426b6739a0014fa92c6d8d41dc2901e330018cb01c000690d019d93426106009a12f86356c309e11834c9908867647,
  0x1725942f3426c07a634be27d2ba7b40e91d0d8ff04dfdc8184f042928579286319919aff0c13ff3158cf1e64919d0a3222611ca73207a6f136e6d0c46228aa80e8b680af7af1ec2335c0dafe42906a6f15214d8cc8832362e,
  0x185c15ef58fd07f7aad6a6320a1107f8476d2744808416be6d800360540a654b26539c0de169b2075930e8b680ab949b384ec2e0015029f5260e07fc2c35b95329e526e418db384ec2e3fa15611c5caa8ab68fca38ae36229,
  0x14dc629ff0cd331928633fc3058c716e348b27f7092642dd8cf1e69919d0a322646c77847172aa2ada3dc69f4ca38af27c6c452e4b285e63ed15090a928578ff01e98d2fa73566abd35a4349dffc43826fee070018830f8d2,
  0x14b64dd38d7a4be34a175fd9829125ca4096e8ee5aa369668d6f861f2710c002e8fc598ab07e8ed1b7e2f086b3df7eb56e940009e53293826d2fe17df10ca3f4313733d00eb2642d6c309c1ac141ff0b1509458c6861cd09b,
  0x1d544dd653a54617eafc5f6bc21acf780057c4e00486d8657c4328ff0c63f4315ea6e7009d2a300d8fcafd5f2be77d2facbecafa7d39def00184c9cc3134e0e130a8d4676b1374bc4637792d4bf85f2ed1925a2be990b8806,
  0x12004121b0ac4f2681d222868100f419ecbfce1837645c237e2f0e58d1c4d72d4320d67bd2d160bf5ab74a5ecc800265fc354321a31d204734265c9887000b4965e04cb2211c9650bcc7d5c6072000b2d62604cb02ac9a005,
  0x1bf41b1f95f6be57cefa5f5749008005de6e6d51550382730e114dfbc558e71c0005baaf95528dc088061ba339788c5461a79768c81c2614b4582d626ebbc96a5fc350110c09cc31bd9305224b94812dd1dcb546d2cd1a800,
  0x121e730039cb21b0ecf163e392a2721a8d86e0dcf1e82d0271d441c550fa6b0f6aebde403502794021b32ea300d90df006232730e1461a86aa0d5559e86e419d2dbfd4f19716483ac34fdb41689d37a1b10d7b4de0032da30,
  0x18c24ef03a9f38a33e1ddfec7d8331de45ca699606611cbba3b2c659d1a0dcdb5fdc699c711c593ff8416e670d6d0a1461380d30f048a6d2fae610960e8c24ef06e0c53e7174ce27d37a89b3eaf4c88049b86906a02067c3b,
  0x119604d9b98965a5b80267287a9820fe07c9a00139a6e4da990cd0d21a17b46743ec94318cc8b932e2e1fe17e7e058c0026d4c2668c900387a5d1978184cc2206564703ce4904b342fb8ca2d9327308494c9bdc1d8df26e0a,
  0x18800031e60dd3233a1f26f136e6d0c46228aa80e9265100e44fec58254a58db654ca591b17651c9f8af41c3cbff886180ff8523c705607bfd9141de7ecfb9f33de7acf396b3c677cb99db3ae74ce7ad9461383970ff23823,
  0x1c0f7fb2283bcfd9f73e67bcf59e72d678cef9733b675ce99cf5b26439a4e033c420018f306e990009b5325ed19f104fec58254a58db654ca58bb15e2ac1f8481de7ecfb9f33de7acf396b3c677cb99db3ae70d6ca309c265,
  0x1c217f83463a88591532c4039801ce5c3f392a2729e11cbba3b2c659d1b7f738e23bf590756e9ed0271d441c550fa6b0f6aecff96f2028c886485491ae8aa7d2110e5ca9949c60774c107f268cf8838bb06651c8d93f15e0a,
  0x134d950e4a894b61bb29e1170e7af2ee8ecb19671568dc737f41a9a1c719c546443c47a335669dd0271d441c550fa6b0f6aebdf9ff2de40888535529d88cc8921a90773e28d39c1fc9a33e1d834c986db05634c7781e2c9ff,
  0x17e58a6f95f3be97d5d2402271112fd5f6d25abaf7900d41118039cd1ba72c6e41c
]

def certLeftp4 : ℕ := 0x1ad759eb1d5faa3536a4d41a874ae8ad11a0336e6bcd395b34666cc998b3065ecab7e2fc628c457a724629bf589f12df9c3b87b1161ec5f81b00628c4d892fbe23bd58770de15bcd7e6fb5e286c4d9551312664bc9aba44f08016e2d65a600e1aad35a0b2964ac52761ae5f1076e4d9daf1004c41143204120a0021d0098721b61a433bbe0e6d68013d07160d86643e34a140370006540f81519a28d38c1f3507b52a13883c0060e17d0ee19cf69182ca4107f12a000244990871084ed02a0441c0091824f49290d1f23956c9b92f1040109913680135a7301aa92072124231bc200200029f5818000b7171af50292e00881301d0686a80c4d49c4054c097e0203b2ac9611a26b4d496955aaa552aa0819047fc014033fb008995335ac2301a4040aa1522a133806
def certRightp4 : ℕ := 0x19bf5a6b2d61aa753ea5d47a8b4b68bd137933766ccd595f2ae67ccb98f30e5fcad892fce41bed88b24e06c018a313624c1588b11deac6180f14dfac4f896fc5f6c4587b0e6160cd7eafbde32007a002c3a80d01e19a3080b0d55b2584a800004a5849e92521a3e4729ad3526208a19027841b5a41db935e86d0e55540420b0d09a92f4b49b9320360760d53620473c401940018080199ab2c0069cabdb2907713d6b00032e0d07e8034c200834c4e00a418802970089b14c13525ea7a2d3928c019836ad35a0b2964ac540177c039382000e6d683a06ea4800a966b440c7eb60208e409b38d0d200802807000346bd8d23264cdcc06c2620149d3a433634d3c0018dab715f93b0d72f8fe9fb3f27dc020006aa0000432320441ce780051a009001332624beef998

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

def fp5 (x : Fin 4 → Bool) : Bool := (64224 : ℕ).testBit (tableIndex x)

def rowsp5 : List ℕ := [0, 3, 4, 5, 6, 9, 10, 12, 15]

theorem rowBoundp5 : ∀ r ∈ rowsp5, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp5] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap5 : List (List ℕ) := enc2 4 3 (rowFun 4 fp5) rowsp5

def packedp5 : List ℕ := [
  0x15ab79880ad2bcb788820fe1f97916d9ca00e7156c1c95b471d6cde3bc473082c4067e3f2f0d7a398418815e019e4121f808406ad900af73febd8005de3f87e8fc1f60d84e61e0f1330018cb8f032a3bcc98ee00066a04435,
  0x12020e07f8371fa0d800104bdb7b0c1805310fae2366f0100192dc471946680319919265c6419518e64c630007d7118068d2006344060cf016334050cb012002f505b6cc806f48373d37a1ae5e70700014fa945180e080c42,
  0x117a0013cdfbbf473604435004000029cebeb9c2bdaa500e74400008bee0d0685f6066334190cb062000695f50f6a34ea5e906e87c1db1570c8b1558c4be81b21e5f3be57c6f85ef001779d23736a80e09cc4c07841af7039,
  0x1c0818db4a0dbcc3fc1f0fd07ad6cf0000540a488360306f1596419800c65d6399558d7e40057a324023010a4c039c51d38e11200168ac60d81ab0009172090338a317181fc005fe0d81aafe8c226d7f06013317e4c45f12f,
  0x16be130002d75a2b25372624c0804cd1370d20d404006c0e00c68ac519eb0afc0cb57f5ed5280931401cc4a5b306648031991b06546b6067e867d9619ecde9cd36a6533465b029997e4348025ec362ff4708004da98804006,
  0x1c2203efc57b54a024c500731296cc460ec1b83305beb88d9bd372624c066802c5ac20b1707e0e19a03f06e0cc1778702e0a73c9a63397754a84f0260973095e3096553e805b68686ce169320947209162c953bf0a5cf7e08,
  0x1becb0866ac0196aff390d201186cd426613ae492745b2b8a64fc3610a586b0cb5e3df8622c245c2e994cfbf71bafd46c6734024df0ade00d20d4019998b86399400e1957d9618cd582fc0666724c184f091958b7841628d0,
  0x14b61eb1c637bd18d81bc56c6aa349ce34c66a84b7e7e70e8a227a29c61155194634bf9f62fe7cc5d9ef53e76ceb9d31099b1b37b71066f7ea9b09c603c2633836003c3e9030b936bf82730f61dce6992fde1c0cf17d628d0,
  0x1bf787033c622dea822b6338aa8ca31a5fc757a146939bdb13d148005a4b115f20120d80c1c0340d3185671c400e7248c1c722f86b0c9cb2167348d35e3df098f842e4058631ce078b09163025701262af4e17732299378b0,
  0x1d12a34ea630cfc0d230e7d8c499cd3ea4658679379ba4c26370fa6d362ffc733f119b9f343e86c5baa341681d019fc67ac4c0588b1099b1b37b71061bbeeff470bf41ae0031e63bc2465e3180526e2749a89cc3d87739a66,
  0x1c0e9bc58638c6f8db3e689c7d8c33f5fad0d9ef51682d03a2b01622bf3887101978c786efb800c798ec1ae120d31908d642396b5ce4ad638ab52f35e41fa149b01f8c831692742e404e4c4ee398c095f03b9914d8e31b5e8,
  0x1532a5c83603c8d169378b0c6f8e31b689c619f8002d258cb10cd5fbc3801434c678c20d63267d8be994cfbf5c8b18f3e687d17aa341681d159d30ddf7ce58f31de128cc364cd006332360ca8d6000658c96448b866321c5b,
  0x171c2331ee2bd08988cc5f36540574067f19c00f1160dc4182c0020132c6489b904bc184c6606700a9823543f39a41a129ea06d91cfbe191fe132f2e740015e94ba944c780c678346bf1a42961ac323fc2635e3ded80fc000,
  0x126f80f098cc0ce0147f46c1ff08cf0e42396b5c1b6473c87256b1c55a8d6c205e4bcd78f3fde2524984825e00683f235906c85094f51cb5afa30e4ad638ab51b9071bcd7907e84b6bf1a72364cc979070c45747392b24e48,
  0x1c8d92d3c0c1c83863253a44db9272463dd457cf45674c0d7d70464e00099500937c0784c338057e91b400e4d06e781b906e6b40f47e46bc671551838c10698235646c979070c64ac939231ee7ac517cf45674ce4804cb192,
  0x1c457e710e20bef86f27e0301034a379ed6ba1141d00106e781ad03e000a51490380683fe37106398d02129eac9915d1cb8e118988cc32a02a33801e0dc178ddc6a308a8509491e0d18dc837b5a07c3fa361971af86c049d3,
  0x10dc3f2358ff8dd8ce2aa3071820d3018f65003865611046cd0da8cf588ff470e46c839322ba3971c2313145732d195fa46dc3192324e09c6d92c9a89cc3d92b00e1dca19c633804bd919afee8ed1b9ef51627cef9db3fe02,
  0x15576b15c5de5492fe391375775e9548d28df7de60a88972a125ba7f96a9ee59a7a00180c041388e601744e30c639f638e7cd0f89f29651d17aa0002792704da5fc721384d002e1ec3b9cefd936c3819e389e06b40f746372,
  0x10d44da3b0c0268014978bd26ec51d2a75c7b89ef9e52ca20015f138c3802436c75bdc1c47f86f1fa1baf2b73898e953a86c8798f6f85f1be57be5f655ca994d5eded00180c9cc7431201952a5b4ef2e93b4bd4f0a30ed038,
  0x1ca395f45ea8c9e0265fc798a18fb1edf3ca4e905f6510017f95f657182e9136a793a79c5145f570c1eafc60826d1d836c75ca2968c566f5bab4965dfe57d958049308ee01744e30c639f638e27ca4001692cbbfc4e30e06c,
  0x10019653746d3019631f069453a3750c4e27389312de2554a353c9388f69e25e27651876a5da77070aad2d18ab58ae2ef2a497f1e4044732731d2f54c15112e5424b74ff2d53dcb34f4000801048f42fdd2a750d914499477,
  0x1ce1a634be96d2ba534362cd4fa99b90706b9a973143cbe17c6f95ef0db9862663dbe7a99b90706b9a972dc3cc7d7c2f8df2bdee92261388f6a30edb55074aad123720e696e23a78cb4c4c1d2dc3991031ee8fce9886bdab9,
  0x1cc580b4ce70d31a5f4b695d29a1b166a7d4d9988069086309833c7fc863a8cc8dd80471dfb1ac6760b35260ec9d832f0e05c8981131e65473158a5a943d3a3305609ca099a3139e4c980738a295551ec1a9d489c4e701699,
  0x124109c85de8cc586f5069fd3da774e69bd359ed6466ecdb9b335e6acd39572a653cd199f529cb90190c751991bb008e3bf6358cec166a4c1d93b065e1c0b91302263cca8e62b14b52910b05639c139413346273d87d29e01,
  0x1c8472e401c95a77a33161bd41a7f4f69dd39a6f4d67bc559e7509c75a471568e8007394f34667d4a1a64099fc889904a60472091704c592a6e612ba973e1184b2de953f1081b9e90040032663800b19e2ba3bc659f63fc30,
  0x18ac52d4a442c158e704e504cd189cf61f4a780738c81cc580b4ce70d31a5f4b695d29a1b166a7d4d9988069090654d4b9f08b09161390cc2f7a53299f06e7a722604c12e612b80200001633c612caa7e2164c8ae8ef1c632,
  0xe431d46646ec0238efd8d633b059a930764ec1978722605c0898f32a39
]

def certLeftp5 : ℕ := 0x6a3d43a4b48688d079e73bdf9c4382332663cb78f70063ebf57df12e57c4797f2f65cc498fb1ee4dc5b7971ae06bf58bb15e29be989b12de3c478c717e00c598ab14627be7892f2e22c2d852ffdf8bd6b1d62abf2761ae5f1076b8119c7c728f31f9d22ac094400828008fa0263e0028f04caef839b5aac515c5f27068d1214b3009b9252410771a0cbc6532a01cae01d0069d5511041a4004b288c1060143f0ae2848e918a5e0cea794ca9351aa1d4127e56aad1802b855cadd542a68c0265249308ba01027153128b24820001a000c669930060540719831e2e0532bb8b20662c457201151294510d2b122813527113d552a989c33e26a79548bd179af25ea40e24003001114009db6aa01157c415616b0000fe
def certRightp5 : ℕ := 0x685d45a4f48e40d099eb3c600bf18fafd5f7c4b95f0de21c1199331e5bc49982f3e5dbe7802fd63ac7b8931a63fc7d8f71662ac5189ef9e24bcb8c8345fdc5b8af14df4c4d896f1e230015ec335f9646a1d4127e4f2ad55a2ac094d7046136012a353adad20f1223d47c273138828662624e1522b855d77c35a64000cb01da955551b22d4580020d632bf500c7314c32f1941b56e1382000d94f2634c24d897935526e3dc6b9b004b5969ad0594b2163ac52761ad005df0736b403d7b4c84bdc91323263f081a96722b2c832a61a402001c541a033c65b2b6529c93657b1fe33401997208345cc133004b2498805274e90cd8d34f000da02bf97c7ecfc9f73fa011aa80088ac8c1a03b08c408839c739e00002100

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

def fp3 (x : Fin 5 → Bool) : Bool := (4291622912 : ℕ).testBit (tableIndex x)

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
    · exact ⟨wordInput 6, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 5, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 4 permutedp3 s depp3 nonconstant rotated
  cases b
  · rw [eqp3_false] at reduced
    have := lowerp4 k reduced
    omega
  · rw [eqp3_true] at reduced
    have := lowerp5 k reduced
    omega

def fp7 (x : Fin 4 → Bool) : Bool := (65512 : ℕ).testBit (tableIndex x)

def rowsp7 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 8, 15]

theorem rowBoundp7 : ∀ r ∈ rowsp7, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp7] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap7 : List (List ℕ) := enc2 4 4 (rowFun 4 fp7) rowsp7

def packedp7 : List ℕ := [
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

def certLeftp7 : ℕ := 0xc46c44c38c2ec27c01c01bfcbfabf7befbeea90be6abcbe2bd9bcfbd0bc0bbdaaaa80badbaab9cb9ab98b91b8db8ab70b27aa5ac9aa4a96b60b6bb64abbb5bb5bb58b57a96a96afeaeab40b39b2eacbac9b04b1baf2b17b05ac9b03ac1b00af1ae9a92ae4ae3ae0accadfacaadcad7ad6aa3ad3ac1acbac9ac7ab9ab6a85aabaa4a8fa93a9aa96a8fa8aa80a88a7fa7e7fca7a7faa77a6fa70a31a0c8538818c6a32a13982a6180b940a6288a6fe91da27a3c98c940a63a289418827d799d99f84d9e97d0966a5a7ce94597b7cc965a3e48949e862a1ea1e9c39ea8a59629c49139c2860a48718841a3e00885e15b15a07e9b19afa33a148843922a33933cd2f43e03d362161f61d61b000a1a23387885329a9bb85b80e474860a17a12a10a0f8608199c795080c8079ea96b9f787f86095699f9f29dc93c15e9fa80b8649c50709f69f487f8a78c88ac9f59e006d8c29e69701c38809e59e393e98c9db87d2089473658d59230fc99692595e84291094888493898407d87e88788290d0703e585997e80c7559428865381ce93893a9a99a730e26813d9b092b28386a19d1748888829399378de9469a39a28a617699c0b797e87a83a83728b9579458af93a92597c93e93793b98a2dc8d098f98d98b94288687e81383b9593c727a3499012d298094a97f8b785997e88187b80c06d93a93b10673500647094d97a7342288879408e68e592596d96895172d96687e87b93c92588893e92596095e3208858a89581878a792594b94994694494188493c93a93880c8e51812ce9238a693b9399378788d98da84d1b92798cd81180b8d591f7078a787f87d90f90d90e90c9060719028fb8f926e1ac9008418fa8f88e38de8e38d58b188a8d08a687c8b38c18b98408278b484a8ae88388287e8078a584381388e88588387c87a87886f86886386185c85a80e83f85084c84b84884284083d83983781a0717f73860001a27f03ab7bb3b03ad1ad7ee7ed0a33b33af4b51a803b7531457e303d14310e1030ed1420083ee20f51c00237e31521117710c1b93765c25b84b509e2b80087c00b220b1061d41cb1b11a81c31ab0a17ba2b310c0a07b71aa7b213e0007b00086287871ae1a51a74b83d93b63b43b33b03af3ad3ab6280077a92523df1aa4be0a53e83c70083df79f10d00910f11a1010ec4ba4b84b409e0a14543d400017079d7982af2b12b51797bb17b06f78729c79237f18725300603c7860047852e178038737e37536c06d5b324703d46403714338177577437d76f01d76e15115014f29018e35a0700950a637636d2af2ab2a92a72ad2b56287bb27f17b78775334a0db35b75309e0a537a76814176676513d26830e7620a928b0262773e41457537513253293830a11720083ef3f000414d1af1a62f241941809607b27c74b27c37837e31c74441e17441c41d0b830a30932d48500273a0050b20bb08f0a108633230321223e38311c1dd0662d424725273735f0f00a82f134323e09e3e42f508b2f57012f41ad0a173116f0a831b2470b10ae3242332471703e706b42041f0700b12a406603c0a500014200027d3f43f63f52533e314237a1d41111ad32041b17417909e1ab0811a13153163042fa2fb2282081fd3711cb00b00a44243f43e43d4404411077531ad06d00616e06d3f13f23f371f02a28271f0003467183e01ad71771100534a0007087067052437011a91091074316ea6f710907c00607b07a0790782ee0021ae1ab3393306f113d4500f338000514017517871e1730c10c00ba48b06c1c210a12a47414d24124324500037717717317116f47a06a06d3d742606b02a0110040263d610c0704234214244224251be3ea3834af0a009f3bf0070390051802cf40605f11c1a51a902245000034d6df27327a1480fa1040004b64b01af21e1721711702ed0f01110fc0e60db0d010612737137a3423b73b03d02aa15e2a13e26d82ed01d13b0652466d50502bd0012b96d44186ce0000ee1250e40d91af0ed0f70e035f36736635535434c34b00334513e3c43aa3a439e3993940083c610f0070007865d000445545620a6d010731010a6ce2aa2a60370360350342960002983cc4723e80cc0cb0ca0c91f238f24540713d0073dd7ba1a61a200a4533d87522726b410b00327b3f746f40b0093d23cb3ca40840940a71e06305f05d2d32ca00134f34a3462401440050570480402c42b22a92c534403905034903a03c03b03a0392a423e14213d13b4460374012a36ad03c13f3d17523426ac1f03464483de3e17866a120f69e
def certRightp7 : ℕ := 0xc30b1cc39c2fbfdbfdc02bfdbfbab8a98865a98be2be3b27943bd8bd1b2abbeb77bb2a44bab62bb9bb9985da18b8bb71aa493eb7a8d0b58b70000b65aa48d5b5caaa9ca925af1b40abbb41b3a000b1cb1bb13acbac9991b14afeb04b01969af2aeaae7961753ae1a8f95aacbac98b7888acdad4ad2accacaac8abaab7ab0aacaa5aa38bd887842a90a8b860a89a8683b008a0d17791d87a8de853a6fa70a31a34a33a14940a62a1198c9829425bea0c97e962943954982a6188aa2710b96599c9669b555199f9b531b98da3e58199f97b91310b9c29258a5a3b8789259c7a3ca4a9c3a1ea49036a1e840a43a3e2432413420089b08c6a3288562534262703a37675206e3a53a039f39a395a195bf87a87a32ca2185c85a1af9fa88ca1380b1ad99503891a9b693c8789fa98b98c93e8de8a59663779f693754a8079ea8658d510c9f79f59e08d08ab8b19f69f495100000096c5868be8799e49cc96b9dc8a65b69485bb9569c54b68788419c992500694788393b95730f8a788488890f97a27b8ad8a893806b85997e14127393c9399aa9a837d31551d9b19af52286230f9a785997e93893a84d9449a20008d096699d16f88787d2d283931f99594894293784097588193c93898b35393e99094898c8b78888d092598795a71f5209816af03d96394c9458b094188488287d93b97c93c9374b934c3ca00917690d0715bd8ad94306a80b8de96e9230004b893d93e87c87a84d8878a88e58c995f48488788395931a93e80b8d694a94794594288687b93b93993784d3195558d593e93c93a93880c8d88db80b58541c00292787892541351788188187e91090e90f90d90b9033940c28fa3141b01448608fb4998f78e506c8a58c888b87f8a787e89784a8ba8600368b58b38af8858a88a687981384484288f88688487d87b85320e86986486285d85b85885685100027600484384183e83a83881b3e40a53947ee0007533a43dd3b03a47ed7876283d93b73aa1030ed3e03d03e006b7687b24bb4b94b517720c20b13e13d26838134200824614234837823e21235f0a444c03c3434870083ee34e34c34734534b2b310c06b0001ab3430713e844721101d10b10c3dd3e10000070ed0ec7bb3453b73b03aa3a439e3993941a81a330e71e1ae38779d1ab00607175347b00073a31a31e1a51a737e37536c35a0032b27877981721af1ad4404414423c67743e13d73d632d2465c255730e17046f14310a43055a27d4cc4be4ba4b810c1f23150012ed6b46df38327917938106b10b00520f20d20b52631e4b41ad1731715be5bc44244143f43e43d4403de3c63e13d83d73e05b54b05b83e33ea76637e23f00509e14320f51c58427a31800341d00a1773d23d124758a58a0001ad55120e20b20d10821131331157f27527348147b00017137637a78658845727717827327517158448048a0b106c10d13a31a31e31331731148a47f37c3865c24bf58f14155627d0070035b84b548547b5b324714271f47a47e07124606f23e14203600617548400017516f48638227c1ad7530a127b2790a148703d4534473ea7171703e700020b20f20d00971f1ad5be58b4bb27d5882790a800617327516f27348358758347d58138037b3795bc5892b227c2b12ab2a92a72ad2af34d7172470a117417007020b20d20f10b10741e3ca3e334a1407870000a542313c00070630f4131430091410070360350342b032c00430e17617517317116f47a06a47400749948b06d05f05d37d38613e14200617a00000617116f17533933058702239507152340740840940a37f00607b07a0790782ee00217b17900241f41410610906f10e10a27727327927527b2777534be3433420033ba1ae03c0003185542454513520f710141a2d32ca34f03741b0035213173183e84b94b239437f31424524303d34834e34b34734534334c3604b84ba4af3b63b403b54d30f54b71f14346541900513f17231513f44c03803755001d10a00431432c3133110071a91a71a54b45bb4b75b74b35b54b10a00a351d3c83b33b03af3ad3ab2106283cc3cb3ca7ba71e10c10710920c00900431210c0052ac2a810d10b10910743100200521300971f1a91a71a51a33774cd00923f03b1aa1b10001a81a427a17827f78627446400400000a10d00903c24624910f00724124324575213b14113d45245003600034d34924623e14013f13d13b44f44b44955334600144d34a03c14113f13d13b44624014400503a03900113f03b2412a400514500034423f3434ae2b12b57bb0002b2008534

def expandp7 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 2055 then sym :: acc else
      let shift := 12 * (sym - 2055)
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

def fp6 (x : Fin 5 → Bool) : Bool := (4293851296 : ℕ).testBit (tableIndex x)

def permp6 : Fin 5 → Fin 5 := ![0, 4, 1, 2, 3]

def permutedp6 (x : Fin 5 → Bool) : Bool := fp6 (x ∘ permp6)

theorem depp6 : ∃ x : Fin 5 → Bool,
    permutedp6 (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ permutedp6 x :=
  ⟨wordInput 5, by decide +kernel⟩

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

def fp2 (x : Fin 6 → Bool) : Bool := (18446736347057129472 : ℕ).testBit (tableIndex x)

def permp2 : Fin 6 → Fin 6 := ![0, 5, 1, 2, 3, 4]

def permutedp2 (x : Fin 6 → Bool) : Bool := fp2 (x ∘ permp2)

theorem depp2 : ∃ x : Fin 6 → Bool,
    permutedp2 (Function.update x (Fin.last 5) (!x (Fin.last 5))) ≠ permutedp2 x :=
  ⟨wordInput 5, by decide +kernel⟩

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
    · exact ⟨wordInput 5, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 5 permutedp2 s depp2 nonconstant rotated
  cases b
  · rw [eqp2_false] at reduced
    have := lowerp3 k reduced
    omega
  · rw [eqp2_true] at reduced
    have := lowerp6 k reduced
    omega

def fp10 (x : Fin 4 → Bool) : Bool := (64232 : ℕ).testBit (tableIndex x)

def rowsp10 : List ℕ := [0, 1, 3, 4, 5, 6, 9, 10, 12, 15]

theorem rowBoundp10 : ∀ r ∈ rowsp10, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp10] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap10 : List (List ℕ) := enc2 4 3 (rowFun 4 fp10) rowsp10

def packedp10 : List ℕ := [
  0x14c82a49b0052662789a8c32623049788a720a2af8677bdb7b2f5deaceda3c9cc86bc1161ffbf43f87e8fc1f6ce61980306c90ed00ff008402d06f0de03f87e8fc1f60d84e64310b330018cb90a32a424c990800066a0447f,
  0x16b8149aa83d000a5149a8c0717f00210507e40c1f10107a3fc1e0fd076d510703abf69701aa2c8745461392d000aa94be9020c0e0e6c8bcf17dafab223697d00025ace602645678bed7d5911b4be8020005f300674af95f1,
  0x1524a3483607c0c1048360507c4041e8ff0783f41d8002098133c0cf0177d8658096446cb01e020066b804b5ec03800003fd7d4e61c386d00c4de4832338c01ce2b22396c94e4b24bff7f8e610591c12efe834bf68941da0e,
  0x1468d842f034bf684dab042000a6547607c34c98e648ec0d8670c67fc2b8509bc90d239f306e7bc157f9febea5a38255f1fc3f47e0fb13a00c1b64985920181434367480d7d170ff0943f424b5b4380db04207c080014f296,
  0x11864c46092f1158af15629c50801a5684cef7b713625c491624393990d7b036c933fa69cfd9a63f2694fb9a40ceacef5e23d07a4b47e7cd00ffdfebf67e8fc1f567300d1b24b61e0b040c2635e4577f40061dc3986c1ac95,
  0x16ce199ad04abfd8db0ea013998d41a0ff92f814378ff0dada71a60892b8681da0ec08416471cd916aacd5a781ace915bdfcc678ca2a278c62e344be30c5e99ceda653a58b804c8abe78b5318a1be57c49b005c584cc4f135,
  0x1cf8aa8d5000c76b4b1d1cc20986f1a834403264039cb642725901c763e7158f03b4c0dc83edffbfcaace61039304b0e50073924e61323085c908e3b1a38ac65af858c731814c685549188ccaa04938deffe0e076885b406d,
  0x1c86e9159642c83902f263fc7c1a5520007fefc16ead2597824cb63d2744e06963500d18e4dc863eecf0fcb3d3f6cf8feb3fbc01b31e2868b25f54bc97d0aa92311995409254921cc6e0ed303720f6da036b5a0943fb02c98,
  0x1c098f2f063b7fefc0cb63d20986c6903400c1b24ea606e41ec1d5fb492da036800556a801c0341ff2701a0d00063341bb3b3fb7d5a0a06be8020005f3be2e6d516464f0359390cdc8a4d802e4426a2589989525e2b8988a6,
  0x126c19e4fb2639923b03615c339ff0c61426f24348e0dcf782b43e86cf99d3403fd7d401836c9ec8ea6034a658c263e2715a53e9154620e0757ed24b680ded9834102c3d271551aac52801a54639377af11e83d05a1b3a67c,
  0x1cf841650de0c76ffdf8299c3aa38cb63d20034836006075289931cc91d7f81d1059420149989e26a30c988c125e22b3bb89c9791e4f8005a4b2f4413a2718d7240a6260014978ae26a25899895c81907210005978249d138,
  0x194f2448283f6a88381d4a2c658c7182673b77f319c544f0e344be2fc5d7cc04c8ac5116243e8ac59946f8df2ca193f2764dc99a26f7684c917b2f5e94d277873a60ec797831dbff7ecfd1f86730d8018334a392a0d24ee1a,
  0x17f83f1fb8f77ea3c9f88e87d637b2b19800d9572a653af6bc139e4f06834001df519a0dda0a06be80013ce730132a00ab28388338018cb01c3340f325372cb0eb603c0594c019d27ea3c9f88e81a2c4b292654c2970cc808,
  0x1565919330b24c82a722e41c81908334a38d925b2463c0db279ff1017f83f1fb8f77ea3c9f88e87da38df58de33001af5e23bd5a4b47e54c0594f4057ac7a65a548cdc89922f58669478f321e94d271b24b06d93d9d1ff101,
  0x151da40e7106070412568731f9814260ff0e97f5b624fcb38748365806b2b0f426c176e614be03c8d917210007f8fc19a2d158a4df2b867954041921bb19c00c6582265c77c6681e6587592e4a71a2c4b018099509e06b3a4,
  0x1c5e9e100002cb8731318a1cef8a74562dc597cb12689bdba1034647954d001bb3b064cd41432d03d7ff3e5fe812ff32dad7c6da2345e35cae336570426ae84c7e6050de3fc36b69c698225603b41d7f302659540a5d4a293,
  0x1bc98f8002d1c139870e6350772c42735b4438cf22c544e990b42caf075286ff2c5d178d482cb007ed510762cbe5a100068b20a0ec34caf41cd541f83a94241256e288b0a2b302653a37c72fe33cbd1513c65d71a25d399f5,
  0x15279688263507595c33cb32327324cc1f4284042935d44b8df07000c76b4b1d29451c975009041f98d41d0349641a3311010c03f424b6748ad851e0ff094d6d10e39c658ce302988b4a3e2a274d0a9962715a51883b02621,
  0x1bfadb127e595278730d835968010808672061307f8746cc8f6feb6c49e0d25962a8ae9f9c70a14c4732362b3cbf1995561ac57145366398c0a631945a51ee2047a5c37380f23645c8590ef267cc7d7fb2db255bb8d965e88,
  0x119d95c364b60da3fb0286f6d38d3044b4cbf97b2ea733eb7f30d632c638c1339da005970dce29d158b716624d137b713868c8f2cc1dcb1cf8416585fe81396da0b3a65cc956ead7c6cb2f4468bc6b95d49cb509840b0f074,
  0x1c0600cd7602c03800003f57d4e41c3e5726f2dc4be2f7189e00165c3738b5c4e4bc8e9d22a96b5272d5a00366760c5978226480386500319b2bb11e51ca193326e4ec9f922f5e43d07a0b49de1ce98f3404097f996c690d0,
  0x1ce9a0331ca0c797aef5692d1f7809b06c97528703615c339ff0c61426f2df48e0acf7834364b61a2c4467b0e7fa3edfa0f17e43b1f88e77d637743e868111ff3a67cca980b29e80af465c044b8cf033c05df6196025911b2,
  0x1bd6e1843665c8779b31de4ccfa3301664ca496c044be1b99a0c98db7d46cb33e03012d78019adc0382af35e4d1994f00664ccd994068d2cf033c05df61960240066494381b0ae19cff8633de0dc29a4705687d0d9f0364ba,
  0x1cd40d06781f196075979e26767f5969d94cc2cb20a7219a99054e44c81a153200897d7af21e82bcd79346602c0180732e6670f2fc188ca006ce8fd0d162033d868cd6179a7341931b6fa8d9603ca600cd6a7219b91342a64,
  0x119ec3066b0ac0464a5499598399f466520119bd880d000633d868cd61780b290ca01065660e4bc8eaa5c408fcba9ccfd25c372cec18b2401d7af34e43ceb9a2f2667d199bb36e6ccd7996f938797f99333005197300118cc,
  0x1438a4e56e1acbf8cb2f631cbb8c2f62733ec99ced6690cea1728debc5d9a330650c9d93327e4dccb90f415e600b3033732f04598ef0de4cdf99f36e56cd99aed6af5c6ec8f382a052ea514769039c41b2c60706930f3530f,
  0x1457869b323d06930f1cc60538e645ddec4da791fe8fa0cea1728debc5d9a330650c9d93327e4dccba1ef30059819bb31de1bc99bf33e6dcad9b335dad5eb9932caa0532a5d4a28ed2073b0e60720131037902c3c12b38b5b,
  0x14ba6df34bfd1f4fd4783ed1c38bb3403b962416580059819b9a003666e0b19782265606321dead1d9db46c088ff9bf33e51bc37aef35e4bff9f32a66cca193b2664fc9b9974666dcd77c9c3cbfcc999a62e050b43fc3335e,
  0x1982b225cac496eb0e59abf0013225de5626f316ff4c6c108f41ba256ce19dae05220131314e39cbf8cb1468ac598923029ccbd8c62c28ad1389c3464750ae645de5dc61981379ec4da791399f64ce769329d24f0801319c8,
  0x805d23828364babcb8faf5abfce4aee5dabc4b46ce5eabd00cbbd4620d272c1ebd301070bd6d64c626f3165aacd
]

def certLeftp10 : ℕ := 0x682ceba073ee79ce9886f3e55cb58af13649bd379b1c5f0c457a71061fc2d84b0860ec177eafc5f7bdd7a2f35e4bc52f924800984c25779b4366344824a99704de5ecbc976011008a9342ab8668057e04dd5290000cc0980af45e55e804337674ce19db390d0b19604a00ce7004baa95d09cd47285004becc949a8dab24c7869002b44350362d6619498b23800004795a2c65d4cc97d4ca9b9402a45d8b756bac7b583fd499041f92505f087158269af80510820c410815f2be14fa8d4f69a16283507124881c91000bcc42b055f56b10cc8c06e9b93125a018029a6b4b3e021862a644fea8d368024ceb8d68acc584af97faee328349805de
def certRightp10 : ℕ := 0x5ead03a0b3f67aceb88b1065657d8ab12e4ac4588033627bd5886f4000c2f84f08e0fc18a32fc803bdf7a6f3de5bc6af9b4cbc19464ebd80900e00e0199432e00036b2326c4095f391549199cf8007e68040010401177ed699b00e001001f73fa7e4ff9fb4dab256293600400d3039e5ace31c93900cd77cca139b58b454f00206cb4836249524a622d3934c20092ea8d51ea5550a9689f1462bc635b8b41652c4bbc0114b9062003f54fa8c52ea4c1d93826a4cc9892f20e0e5ccb9171ae19648010744100235500834d2d57b39e001ad1010029e53225c1a2334678cb00a96d37b8771ee6dc48680d6b4d642c7582afc9dcbe32c64901800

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

def fp9 (x : Fin 5 → Bool) : Bool := (4291623040 : ℕ).testBit (tableIndex x)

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
    · exact ⟨wordInput 6, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 3, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 4 permutedp9 s depp9 nonconstant rotated
  cases b
  · rw [eqp9_false] at reduced
    have := lowerp4 k reduced
    omega
  · rw [eqp9_true] at reduced
    have := lowerp10 k reduced
    omega

def fp12 (x : Fin 4 → Bool) : Bool := (64128 : ℕ).testBit (tableIndex x)

def rowsp12 : List ℕ := [0, 3, 5, 6, 7, 9, 10, 12, 15]

theorem rowBoundp12 : ∀ r ∈ rowsp12, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp12] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap12 : List (List ℕ) := enc2 4 4 (rowFun 4 fp12) rowsp12

def packedp12 : List ℕ := [
  0x17d203a13c7d103b14103c13b45a4462a40003427d07c87cf0057ce13d0417cd7cc7cb7ca4542c6000558a227c80396a300b7c72ad4462ab4452af4472b14482a74432a94447c61ae4547c50a52b26a11567c421115720d15520b1540002127c3,
  0x17e77e655c2cb0007e531c24823e0376be2510047e424ca245167db7e300f7e210f01010b00e10900d10700c000a247e07df7de7dda234c24bd7db1ab6b943c7da7d91af4470007ba1ac1a81a61a41a20a42af6b70017d87d77d67d50007d47d3,
  0x12b37f97cf7e77f00007f27f87f77ea7e90366c77f67f57ef04a13d0487f444c2ad7ee03c7f36a30007f27f17e90367f07d17ef04a13d04813b45a44c2ad7ee03c7ed2c20396a35591797ec7c932031c7eb7ea7e92476c517e2427e817d247179,
  0x100036127e27a59c6cc00a27d1e72791e32771e22751e12731e059d338803802a274980c14800827c539437c36127a0701716cb8007ff0c21710c116f0c0499338a2633a59c1e5a251794251774207c539432d07027b6ca0097fb7fa5512aa555,
  0x140314340714540c80c13d3fe80b34280a08017a00617907e17707c17507b809a2800034230e8068050c51790c71757ff0c216f0c0499338a2633a1716cb59c6cc27b6ca801a257c539437c36132d0706cd1e727c8041e32771e22751e12731e0,
  0x18330392d683245a0668313517d383000482fa2e82cb83315165829828a2c7fb7fa7e68268258247d782382281280e821b8281d81ca2a819b81815a2281413e13c8131406d545a81281181044c2ad0003487ea80f80e0394462a403c3fd13a80d,
  0x18198151ad10e8428412a444703d84082782083fa3083c80b34230e1436d883b01ca2e41f26ab8331b173829828a2c83a7e682582483983883783683513e6d583082180e81da2fa2a7533cd819b8103b2d98153568347c923e13c8131426d7001,
  0x18657d786485d7d53556aea233be3bd3512471ad8630a2a3b3486dab868628298278617e786083a7e685f82485e7d785da397d513c6d71436d880a85ab858568554bc368854a37851850a36364a35b847e3a328468457c681d844a31a2a843b81,
  0x148609587e87706e87d00687ca3f879a3e87086700087838aa3da3c06e1726de08287616f081000a3c8748737fe3270712fe87248108400087106e06a87086f0b886e86d86c86b00038f86a86986886728686282a8607e08598298547e6866824,
  0x1863a3b3516e21a889088880327b88f323a27802a42a4148c0aa7c548138937c3493211776e1b8688e88d88cb872fb88a889888887a42a41882179088a4087d8810712fe7c57dc87838aa3d3573497db4806e00834802fe07088031b06d30c87f,
  0x127b4257c50708ac4268ab8884880a327342127542227742327942427b4251786de1776e14806e087d8aa8a98a88a78a68a58a48a38a255c2cf7f97d8a4a89f89e89da49a488988978968953486dab89a45a32b8885d7d685c7c57dc8912471ad,
  0x189e8a08068bc8bb8a98aa89d8568ba8648b931d17a8b88b78b6a4d3552ca35b2dc5592c386682409f3638b48b33516e2568196893b8aa33a32b888b24640727d68b1a4b8af32d30e8ae863a3b2476e542627c8ad421275422277423279424801,
  0x17d87e0a5488d8c6b876e6a2345b45845344da3d27d7f78c017707006ea3b38a6e70098618c583a8608247d78c4a538c38c2a528c100045b45344d38a87727d7f78c07d306d6e63178bf8bea51888a50a4fa4e8878823946cd3602e78ac87d8bd,
  0x18056ea6e78888878bd8aa89d8ba89e8b78b68b58bc866865a59a33b8cb8b881a4b8ca45b45845344d38a8917f78c01770a4a3b4c06e90017d80392d689f85989a8c9a5637900045b4583be3bd1ad0a40a27d35c76e832688a8c78a2a557f982a,
  0x1a3c8630a206e7d33556eb0007e07df88d88e86b88ca262fb88a5848d0a5d33e89d8a189889c8978a28967f98957d8a5ca5b6e938b8ce6e8894a4684a848a5aa272476e585d7d685c7d54980c5b8b47b07ca4b8af32d30e2b32488c08cd8cc8cb,
  0x138b8ce6e81776ea7d68dcb89a457e38dba65a64a328468458d77c6a2581d84185f844a31b8db8184385d85c8d58af32da628d28d113d6ec6de87da6189da608a18a6898a5f89c8a38977f98967d88957d685ca5c0003c9a5e3b63b038a3858ae,
  0x189d8568ba89e8b8a66a6aa4d8bc8667e3865845b8eb8481da3280e81ba69a25a2b8198e58e4843b818418158e38e2176a688424c06ee88b6dc8df00038a8de06e8dd0098c586186083a824839a67a668668658643556eb17942527a4522476e5,
  0x18e68908038bd8f08ba8ef8b584b849802821847873a6cb8f8e4b8171f3e50008ca3898de8e327b2468e287587480f8130a16ef0018ee7d7a6b8228128ed13f51a1415378ec8eb8ea8e98e838f6db8e78e6803a3e8ac8bd8dd3516d78068a9b85,
  0x1844819b81881841a6e8ca38a8f6a62875a688422466f100687ca3f8798678a089ba566ef802893873a328dda6d8e58e48818410008ca8718e327b2468e2875a688423896f001882b8f58f482f1070118f382c48408a82a8eb7e08e98f28f18e7,
  0x1188a55a2d900a2335635535024714480fa3b31d6f286f0948ff8fe8fd58a1b85881af8fc8fba778fa8f582f10701182ca2d8f28f18e68908038bda768baa75a7484f36d8f83896f027a452a3e8dda73892a34849821a72a71a70a6fa6da2a8d7,
  0x11b55881ac27600a90a31d6f28e8909a7d8e68908033516d78bd8598aa858a7c8ba8548b7853a7b8b5b9084980284684787381da44b8f81fa7a906b81a6e8ca8de3558e324723e905904a688d10a16f380d06690390245b2d5a79901a782d755e,
  0x1bd70a16f86dc88138b32c87290da51a82a818de8698680716f62fe48108790c7c58f61796f500687ca3f879867a60a5fa566f3a3e8dd2466f1a5b6eea73a80a658dba64a32a6d8d7844841881a6e8ca38a8f6bd71786f486f0948ff8fe8fd58a,
  0x1a5b6ee0716f6a73893b8a846a72a71a70a6f1796f5a44b8fa85a2b8d7819843b92815348bd737c6fb7f606a90245e2dc9019103557c890f90e6f48068a98568b88517e38dc84e8498458dba65a64a6f1796f57c681ba848d7819843b928158f6,
  0x155038237d34d2b324824223e90586809f06a0390706fc00a90a27d1ba31d2718c29198aa7df8a88628a68278a38388359188c57cd7fba8a7ca5512aaa898308598c991791627741a38a6dca88a7d9148c19138bf8678eda6085aa87a86a566f8,
  0x1a6da2fa7a80b37d3558e38e28758e192306a03c1406fe0a89149224812ff87e37d8698680716fd2fc5851a54810843151658278c5a8a8598c9917921a8e915920a8d87290d91f8ff91e91d8f091c171094a8ca8b91b8c28478bfb8891a7fb7c5,
  0x1841815bd73487005378eb27d1d51750b11710afa52925a958a5a941406fea936fd867a6085a89ba86b95b94a7a80b38537d3558e38e21768e192303c1786ff6fcb9334c2b28a38388368359187cd5512aa7caa890716fd8ed89ea8f893a59847,
  0x1700a73a92b97821a72a71a70a6fa44b8f8d7b96819b92a972ae8e292680fa7e1727026f61790a3a818de35117a86807170133e90c4980c71786ff8a136012789f89c4cc38789aa5634c5b81fd37c6fba7389489284a8dba65a64a32a968d7843,
  0x1a8991035534c14480f7d3a9e7f60477ce7cb8574b9353a9da9c5881af8fb8fa8f582f10701182ca2d8f1a9b27741aa898308598c991791638a6dca8891427d1a8a7d9138c18bf86717992770189d8a0a9a89e85a89889ba99a86897896895348,
  0x1416b98a2a8abb818e58e481984184387f48809e4860959288152b38e280fa7e17370523438a3288a788a8a527c539a94a9e857a9a85a4b9353912aa0a56355b8ea9fa32a9d7c638030381fa7a92880b2b390517380f8cc06d7047f60477ce7cb,
  0x18a98ba8b8a7484f363a35b99a27b8b8b3a4b8ca89192b0a47db35070683b01ca2e41f26ab8331b1b88f4a9b8e8aa38f33516d78598aa8588f0aa28548b78538efaa1a3636d8f890992a8e680384ea59a9882106d704848a6f8ac929273415275,
  0x18c591ca8a92faaa92e90ea9aa99a8084b821846888a6f887a42a41b98a2aa2f8e4aa9b8183003b2d90008af35192c92b1428e009f0708d13567086d7a67aa2a66aa1b90aa8a96a973518e280f8130a1707b8688e88d925aa7aa6aa58888878bd,
  0x135670827ca5d33e8a189ca5670735070647b07c4980c5a57a5817670217370513d6ec7e384684581da2a819a73a718da8d7b9289484e8db7c7b8caaba9732da62a7e14270900983883713e7f6489931247188a2ea55b8393088d8fdb873048f0,
  0x105c7c6812aad84414340714540c14140380c13d3fe3426d380b1ad0a4aae3874cd127a56342894b99aad933844932aac80b32d30e1ad0a403d14370b00924740b83fa30142709820a9732da6210e84203c70ab8688e88d88cb87328a9588a8a5,
  0x1891a3c09f9387fe2f1a5147a07d071470a5000038537631c30f06e00917771212dab020f12e21112f21313020b12c00093780d05faaf13d0564592d27f489f85aaa00003bd3b98e21449359340038650a13428648928493552d2a3203c3fd458,
  0x101700038237634d30fabb00910971500a915a8d92090d27b1af91f8ff171094a8c91e91d91b1737048c28bf8f09388e59348dcaae8dbb9d93cb9cab7a91b9b8acb88ab491aa6e38234d3191ad176ab3070714006b9aab1a6086da5f86b000a5e,
  0x189bac4934ab85b3341ba1a3303729db9e23f40083783683545905e44703bb88918844a2fac3aadac23431ad80f13a09f1407168000a81790a3942a8292248994171417771289eba0ac0abfabeabdb9fb9ea6daab31d27831826584342002141d,
  0x11a6a7d91427d1baa8c8c19138c2aa694b92770117771287dac88953482aa94aac741901331d27842002210a94902510971510d02842528194810f94794615d8a490624694515cb938baac634c2b254a2a255c2cf8a38dcabaac58387f9abf944,
  0x18a09348dcaae8dbababa3b9cba1a33ba2aaba2fac3aad93794c80f13a09f34371841b27800aa7d91427b1af91fa8c8c191391e8c2aa694b92770187d8f089eba0ac0abfabeabdacaa80a9fba2a40aab91aa6e87734d319abb17671700a91527b,
  0x132d07147047a07d4930bb176717b9334e2bc32729355617331a26e42a03241f01e8ba5b3341ac889534c2b33482aa55416c94a318265ac741d0194190147e2ba595094830e15d829a6354a2a25582c69067f982703729dba483244703c140716,
  0x1b9e887a4fa4eb98a85a2b80a84307147030e253a2434292bab300971b4422b000bb9d93c2b3208b9cab7a91b9ba96a9c84392f91a00027d1ad09f06d34d71a004ba510d0289504252818d688d95492d86b8e700086a17700906b7197fe2f106b,
  0x120b3f181b8d581d95800095700526195641c0160003273187db9550082113f720b3f420d3f520f3f681b7e271f3c7ba500032231d10e7db42071c2a154a15e7f9827833ba4832a9e34d71aaa6719ba68edabaac58d7acba87ac493493bb9f888,
  0x1ba988c498336ab1a2632888a27ca5d9590a18288295552b35582c68a97f98a78278338a5ba4832a94a9e934aae8a1a60a7393fa9aac085a8d78dbba8ba70a5358894b95b9bb8bb98a63a85a2baa94b90e500092bab300834c71f3f37c420d3f2,
  0x195f00526a95d41e01c00032131a7db9622b455516b9308fda26304588961a5d9590a18295582c67f9b8ba27827833844a31ba445104a83280b38538035134d23e17703c14172096028595fad410895c02342071cad3ad21ab10f95588e32c0c4,
  0x10707243f781d20b3f420d3f520f3f681b8d50089670082113f720b3f420d3f520f3f67e2962955ad79308fe8fd58a1ba92f888884887885801ba907133e966909ad6a84ab1498336ad571f9658f739596496338034f34d92b10a84206b722000,
  0x1a4fa44ad9a84aa991a4200228fa00034d92b09f00810b72628dad82733270bc49333581a31d0a192da8152f42b42138f38517700807172500b8db2b3208b9d93ca9c89babdaca92fa80a9f888b9e8bf887a4ea4fa44aab91aa6e34d92b09f06a,
  0x134c71f10d96971ba4aba6ada93eac5acb8d7ba8ac4934acfa47baaba27c3b9680ab8d84334371892d94c80f13a09f17772726193082a8fd7e092f88d88886b88706a72407172552e15242a0318f08a0ba0ac093c8d7a5facfab7a91b9b968a4e,
  0x11d5925a528bf9388ac8a90717288a7ac68a58dca948dbababa3b9cb95b9ea6daabac394c86809f03c14172c0a890d1790a3942a82922a8186a35117a17607172883bbd8adb96a07072406b722b938a37f983590e13e80d7208f091c10b72691a,
  0x18c28ff91f2771ac8aa91d91e8a88f08a691c8a3aaa83883783545905e92e90e13e80d72c173704934aa694b92772817772780a343718ba68ed93fadfba3a8789aabdabca46bacba2a40aaba2fac3a24abb13a72d00616f5371750b11710af27d,
  0x172e34a5b81fd89537c2fb3482aa5841a694a31425751c132ab020f138521260ad826141c01696fae110696eae070296296796d30f15e8a48278c5a8a31b1b854b2a155c2cf859b8d1ab0e38c971f3e58f4917921a8ea8d92091587217486f51b,
  0x127cabb17673195c014ba541825c95000872f8d68d556331d7eb14213b21073003042a28b91932618e970246489971931a6310772e9589678d55637eb21014213b00872f1387c420d13252126051d257919970a2aae141c01696f8d57eb81d107,
  0x10087025259737301ab0e35622e18d68f18f471f3e5a9b916a88914a7dae52771ac9138c191d91e89d8bf8989388f08958ac91c3482a9071728aaaac6ae492e90e8dc9728dbadaadfba3badab8a80a9fae3ab5810b88ae2a6b822b9613a72da6e,
  0x190a31d0a187a17672800058d86a35117a07173383bbd8adb10b72696796a0094707c3070420b8d921a4e92da4f1767318a192e8dc9728dbadaadfba389cbadab8a47a91b9ea44810b96ae282284313a72d000abb27c73295c014ba541825c950,
  0x131508600971992dba9930975176713ab18fd80317992773389d06d3048988f088989591c3482a992faaa92e03d2d28ee81045805ca6b44c97472d58c1c327c7328a0ba68edabaac58d7acb912a5fae6abcb97ac9b94ab4ac394c93513c734464,
  0x1ab1a2632888958a1ba88aa63888a42a4f92d887882a958a58a28a37f98ee8dcada93eab9ad0abd897896b9584a8dbac9a3287d8958acb88a5c84481e23f3fe85d8b285ca6e878a3d3558cd8cc07073500095f97042597797696e726955967a63,
  0x173587da6189d8a68988a38957f9a5c8ee9728b28b145297a7348a1a60ba0a9aac0acb8d7ba8ba7894ba1ae3ab5a6daab03b9798f79351ad97895797095696f10696e95bad232c0c496210d9697194983361ab10f88ead7315086ba988c8fe975,
  0x12c78b48b185b98334d03c9820aa92298189e7da2b24541af7372af6b7b9dbaeae9a5fae6b9fae8a9681c92d0001ac97c97b00b7c72b14482b34490007ba2ae2ac2aa2a82a60a41af73796e036109bd87c3ad6ae7adb92d00947096a176701070,
  0x198f98e82ab8231871d3550ac98daf6957ae181ca2aaf5981af4bd992287aaf1989af089eaef8e5aeeaedac4ab8b89bac7d9baf8e498895696f98721093598610773b0744652e898581f7533cdaaf03b2eb4552c400036035080f9842af82403b,
  0x199498621073c2867dd52a14b8c9ab091720f13d38a32b52326b48f0b49933572d44bb35c55f1855be21399238231024718148709955d2cc34f2b845805cae445304e812811810245bb144c2a6af88249849823486f5af789d9918988f099091c,
  0x10148e498895e41e01c97198793598600510973e04e8128118104522b844c2a681f8247533cd03b2eb98400036035034f34914203c13c73d14752827e82a7c495f20d3f020b3ef95d10894973bb8d981afdafcaefaeea99b9fafb998997bb210c,
  0x173f49724499b18524717ab085592c38248b485f23f3fe8b113c73d3486f521073c82e41d017b0734e099b064863108a98aa89da3198daf68a78a889881caf5b0599a990b04bd987aaf1b03bb3b01b00a99abdaffb95a457d9bafafe8fc98f10d,
  0x118190024699b18523f183245bb1b08af8824984982af79918f091c98e31871d10683b73e3550acb07b06a9582ab0b7e052a99c97373cb8298daf681ca63af5b0aaf4bd992287aaf1b03bb3b01b00a99abdaffb95b09baf787bb210c09f98610a,
  0x1984af6982af134e099af7486310991b07a76b068a891c8a999a98e8a78fc8fbb0b82ab0e95fad999da778fa10a73fb8298db0daf57deb0cbd987a989af0aefac6aeeaeda48ab8a47b8ab09baf787bb210c09f98674080d05faaf4592cca7955c,
  0x10002b278674328142402800872310c741981afdafcaefaeea99b9f7d9a5a9888e499e97c2b3742004ba59500087408d67deafdafcaefaeea99b9fafb998997bb297c10c741005aafa7990082723f183245bb1141051243185af84522b8b08824,
  0x1912aa00a3345bb43ab9a03906233b66253b73222886273b83562d90063c71ab3e838a32a03a3cd71e3df06e3d31af3ec7523e062b3ac6213a761f39c61d39661b3950001ac09f99f7372ad4462ab4452af4472a74432a94440a56a11ae4547c6,
  0x19a1b0d7deb0cb11af0a60aefb01b00a87ac4ab88ac894b95a459a47d9b10b8899f10f015988ad497199e92310974805f1407d19a205c7f44592d20007e514480f03d7470287e2b0f42528195195000032131d10e9a10077d9980aef97d7bb3d9,
  0x1a26304000a5e3853803192b386909f07006e5897497d10507cd4532bb7caa8983003d7478c3a538c4b14a549a6890593326aa39a5ad5803888802b138c7a4288388788448008688287d8a989d8a78988aab059908a8afe98f99a82aa2bb1295f,
  0x19a974d16c82782582083823f40083783680b34c31924403c03713f74c0057ce13b0477cb0007c97c890f9a8005aaf7f403c703b14a549a69a5ad59a7803888802a27a42a4f4800867c55889648de31527a7c890f07003a17774a08f1767138fd,
  0x11ac589749b17a2b91c89881c98e99098bb11b1689eaef8e5aeead0ac4ab88ac3c29b79b69b59b49b39b29999b19b09af9ae9ad9ac9ab978319315ab314074e0097fa2471657fb825826ae482344c9747d174c7e77e68249a8bb5a223193159aa,
  0x10387ed2a69a79b881e2b11fb80b5b858855544c1ac17803c3497501fb2b04533486d491f81f34c2b680b5b858845023e1ac17880f03d74f00590380c7f423e6d403c74d8c39a79a6888916a88914a7dae59138c191d8bf93817774a27b1af277,
  0x121b3512c1a782aa34975055416c94a82794d03d74f44d04345104ab1b83223f40314074e589749ac899098f8f082a91c95798e95696f31871d10683b748967a31bb8b0aaf4b11aebbb7a99acf8ac893b979a4ae8bb699f98899e99413c7512b3,
  0x19179a681ca8e91698b8728df0004533be3b63853273219bb8c01ab99406d03700817575314bab0ae120f13d52326b21114d52b28682a9579569ba962ad69670072888d532732232110a00831a75209f91417708fae5aa791391daa6aa527c9b9,
  0x16ae96785f23f3fe81ebb898c981b04b118a0bb393cb19ad0ba7bdaae8bb68ac8b285c7d599f0003481ac13d99407003c75520891c38030398e48408f0003b49bc17709f06d31975400924717386183a8c48c2a6199a31a7527dd7e78c97e6820,
  0x1b1d072b1c8b1967bb898c981b04b11a4abb393cb19ba8ba78acb89bac9a4ae834c2b6bb685b99f13c75198899e99403d75621338230c8a8b1399ab12931955319754176800753b9a49233248c320aa632e9be9bd27c9b922635b2dc8247d7355,
  0x199a95fb129a18a1a60b1e8e5a49ac4acfa47b8aaa881a10f0159a3b8898bad49717c53491ab17809f1097576de8a989d1770981730958a789891bb059908aaafe98f8a882a99a95fb12ad49719319559bf4b9353a9da9caa6aa55889619b9247,
  0x182a95796f95610683b75734875513c75103d756967bb8b1eaf4b11aebbb7a99acf8acbb43b19b39b29999b19b09c09ad9ac9ab97893510a7581a88888908878038ab06d3274800864880a18c7a4fa4288287da95b05afeac89908aa98f8a882a,
  0x19a1b1eb11b16b1fbb7ad0ac4acfbda888ae8887a2b99da778fa886a41885b18a2707173881ca6310a75899f98892d00093517775a0018ee83945f9c297a7038309103567e59c11447e903c759086176713975a262fb5848d09b91fbac899098f,
  0x117775a9a1a63981b04b11aebbb7a99acfbdaae8bb699f98899e9c3005aaf13d0481410517f47ee4522bf03c7598c49a7a53b14a549a6aa38f35933269a5ad5a263278f08aa8a991c8a88a748408f98eb1399a8c7b0b8fb8fca55b0e82aad995f,
  0x175e6ddae591391d00038037c86990406d75d3948473aa3467c69c68447e3b0d98b9c5ac25c13b91ab0a575c35398e8fba9d38030348408a16e9c409591ba6199a8fc8fa1750b11710af9258bf9388ac9a4a9582ab0b95fb0e99da77ad910a758,
  0x19c5ac25b83b01ab0a57600cd7e39cf9c50a48c8343849a325b21f2a693762f598b8e447b07aac29bc09e07117375f9c49ce9cd9cc9417fe75d8708a9b178b8b200a09cb75c5c021e3bf9ca9b59b49c99c89989c09ad9ac9c79bc87509e06a385,
  0x11749c49ce9cd9cc315a9376184eaa4b9481a8e438575e98b93798787509e06a1ab762006a289d38baa749cb7605b91fc37d2ff87386d48831917375f3b19d29d19c89989c09d09c73849bc87509e0717613948473aa3467c69c68447e3b0d98b,
  0x13510fc0004cc4bc4bb4b94b51420a51ad76500924740b83fa3083c14273d98282036112834e0f034c0e53480da3510fc84303d4731ac9dd109bba9d84c1374bb99cf894a91b84ae8b219871aa0a53897630cd7e39cf9c50a48c8379917a8e872,
  0x175d8708a9b178ba8b8b20a749cb76684ea98aa4b94b269871789de176767006bbb4993394893158bf39512a3850fe0714749df1ab7621ad765bba9d8bb99cf894bacb27b94b269878759de0a576673d36112834e0f03480da98234c0e503d473,
  0x17c452326920d3f020b3ef41e01c919970971931ad6ae795810772e8d531a7eb0089e01c358d31685a4bc36884d847b215c121d0009bb1ad0a106d38476947094800794607c92d9d3ac2376278276274272869177071768006809a289d30707fe,
  0x14bc0fc9a6916a5031d271b2c4272849197df846b2b93096796d30f07d31508691d47b2f1913384769ad788e91b80a9258588aa857b17b2a8ba8a9859b298528efb28a4d8b8854866bdb93aa327c37c6b8db26aa9a249bb1778d206d1ad76b13d,
  0x180a34319fad788857f2f291b887a937681a910e8a98aa1a70e1b171a50d51a30d48ba8548b88b78528efb28a4d866a35b84a319897d9848b2ea63b88a5788592d884b261767679e19871789de0a476c96e036b2d32d70a85e85b1ab0f913c6d7,
  0x19c5ac24af0a50061ab76f6bd0079460cd9c571f9e79dd0febba9d79cf84d849ae8b219379871ac0a538576d0098612471797e783a7e682485f83985ea3913c6d7a539a6916a508e59e6b30bbc9e39e29bf7da1ad76b8c38c1a528c48c29a791e,
  0x10a148d31e49333048931538f11f389763008770adb4993398bf39512a0714749df1ab76f38576d4c73861ad765bbabb99d89cf0a476ca6392d176767a47bacb27a5a7fc8e49879de17877103610a83bbd87c3ad6ae78d532c0087706bd30e0cd,
  0x18f08528ef84b84790c7bb9979c78ae1790a17749eb10e1a70e11a50d51a30d4854aa18669890a577284ea98b27a32b219871aa09e0711ac7734749dfbba9cf0003aa1b01ac1aa0710a577202f10695c02342a292420277bbd3210aa3270bc31d,
  0x144703c827b1b94d23f4039859034552c413f778bb535034330e1429a903977929d44703b8248b44540579833437d313f7784729480079460cd98b9cfac23aa1ab9ec7659d8bb90a4003894bac848a5ab260a17749871791421ad775090991857,
  0x198234e099af7b0713f7783426ce486310991b063517018e5b30b0e17707c8099e09d396db348ba9e3b33b328a9b298b5851b28a7b8b8854b82866b0d9ec71f9e77731ad775a35b8498da3290ca6d8e417877109f9ed7e19de2b377a2a254b15d,
  0x103a3cd06e3d31af3ec1ab3e81ad3ea71e3df7523e062b3ac6213a761f39c61d39661b39500009e9ee10e1a80071a70e11a50d51a30d4854aa10003be3b43b01b01ae1ac1aa0a177b185242945bb124716bae413a80d0514522b8b08af8a78779,
  0x148630948430047a2ee38a1133820f23800e73760d14c237c9dfbbab359cfac23be3b63b43b03aa1b01ac1aa86906b0a577d007bba9cf0a48c877b7d97bb3d90a33453bf9ef9b49d29a03906233b66253b76273b83222883562d938a32a0063c7,
  0x19a881283080e831a2224823e7c813e10e03a00913c77f77b8669890a577d8acbdb0717737d9848bbe9ee9f109e06b9f001610696e01d10d02d41d26641f26fb2c42728a31808e31a0973220b294810f94794607c92d17680007b809a2848e324,
  0x138238027c10e07006b00917378504144d2a894aac74190147e2bbd9519f2950829a2c8617e683a82485f83985ea3913c77fbb53569c17f881413e10e009351780004b3610d0199e895141c2659f2950828829a2c7fa7fb7e6825826824823822,
  0x178902010695c014bbd95041825c8f19f2a9b909a7d00058d27e27c27610e00958478809417080541e8fe58a1b58ff8fd5881ac7fd7c538238017887406b9f30197e2bbd9519f295041c2658f28f49218f38019099292754162734159287c558d,
  0x105745905e83713e780350789b85b2a854bc0a46b84b3a8ac2b29b09af9ae9d09f69f59798f7b3907000910e78a00a8858878841766dd9755847889f31737858e8909b38b378aab179e58b7b2084da34aa8bbf8b37c590510e0a107006b009350,
  0x100a92091417378b27d1a72791a42771a3a409757c58f627a87506b9f84162748ad4158017c527c27a27827617378b00a915a8d92090d27b1c91770a99f216f51aab227d1cb9668e78c689e8298bc8278647e73552ca7e6824838839972835454,
  0x1265ac7a7d9f81773e441d01a4190152473e327b3e571e3cb10e78a8aa858a7c89db2a8b78538efbc184db84b3a8ac9a3a447879fa8f7b39070b3c17099283a85f45297a74d9727cc7e79f97e60366c7bb59c17f831931524681435178d419274,
  0x12782765847910af88c17080541f5921d17fd7c538a17887416e06b2797902dc824a6b80e9a881213d4fe13f51a1415378ed8ecaa28eaaa1b40893a98b3fbc2ab4ac34930b700027cb399fb78717341727600a8e890986db3eb3d8b335178d318,
  0x17c97d09aa13e03c0372467941612400097fa8268258228230007c97f77d003713b79300ab4217678c5847912797908a98b89f3a7685589da758508b6b41a98b3f9f7b10a449ee9fb09f9fc27a8e28749f427c7921a227400a90700027e27c27a,
  0x19979ff9fe9798f7b399fd06614074b45b2d67f97d27cf7e77f08313557f27f87ea7e903679821d9e53853138b38be0003b99bb1ad0a106b3507962288bc38931c8649be0003bd9bb1ad0a106b35479517099285f83a45297a7f6793a2f80b34e,
  0x1823a638129067d22467947cc7e703d2d29029f97e6901036798b85b2a854bc0bdba5aab4ac37ecb3935579a23e38f32e8bb9bdb447037d27cc03d2d29f9901036798354795350796859857b2ab43b3b3c2a03a029b69b59b49d2a01a009b19b0,
  0x17cc8649fbab4a637e69f935579ab459067ec8e280f0a103724779c7919f827b1c99151748050a9a408e99667c559148d8f627c17817216e07006b32079b25882a95f42597797694972e3151658288268a482582210bae06d710d96978055c2cb,
  0x17919159f890d27b1db1770bb9a586c8a08bbb442dd56318e32771d9ba96231b17383a83531974c13e7f605c4592cc55c18110bae06d796732079bb3c071323ab29668e78c685989e858aa289d8548bc853aa18b6a92a59a98b3fb3abbf7e7972,
  0x190624679d32079b966b3c071323858b3f9398e78c689e8bc86435579a7cc9f99fb7cf9fdb4885985789db2a93a843a66a6abc4b8ea34bc3b10a449ee7e79c37e67ec1aa8d203779e40124000983813e79482080b34e7c97d09aa03c03724679d,
  0x17c97c80397a074b14106613d06445b2d67f97cf7e77f003779e80aa2b859857b2a843b43bc484ea98b4ca32bc59f18d2b4a41b2787919f81770bb17479227b1dbb4986231b17386083a9a586c8a08bbb442dc85d45f9c297a79cad3ad2a048d6,
  0x192987f1727a1b4db3eb3da91bc281f9eeb458b39c39832478e29aa0a103713c7a27f67f551ba7987690017742031ca057928ac86d8abb3eb3d84d9f7bbe9fb81f9eeb458b39c398324723e94090f0a10371727a106614074b13d06445b2d6831,
  0x148809e9289f19aa8cc1737a4420a0627a792ab28e789e8bc8643556ae13c7a28248ac86d0397a08ab86b8598e5aa28549e5aa184eb979f7bbe9fba2b9eeb458b39c39838e29aa0a103c2477a32c3900ae281290290189fb4e8f28f827a78b92a,
  0x1a088cc1407a54899319553261db8129029a58a08bbb447039017d2ad3ad2a0496710f947a073e5b3c8f489f93a2477a327a78b929909b508248e59fd0397a08f3b4e9e580aa2b859a7cb2a8f88b3b4fa7bb3b92ab47a92b97b4ca32bc5b4a87f,
  0x15391715389fb9fd8ac17b9d09fab511749f40701417a600513d06b13b06a45e2dca787a08ed13f51b8598ec8eab404930b817080542027a7921737a48ac8ab86d86b9fb8e59fd9e580aa2b857b2a8b3843b43bc4a92a9fbc3bbe9eeb4a09f9fc,
  0x1b5c86db50b37b5bbdcb58b57a37bc8bc7bc3b2eb55b54bc699e1ad7a9765bb99f09d80a47a7894bacb3abc599ea090487ee13c6d403c7a51417a6aa2b4884386d8ab86bb3d8b3b4a856852bc484da98b4ca32bc59f18d27a7420a0627a792173,
  0x113d7aab41a98b5da2bbcab54bc69103519c181403c7ac2c683255917982794db1b1407f60477ce7cb9e6bdcb58b57a37bc8bdba2fbcab54bc67ec9c18149a90397ab2bb7f985e8ee8b2a399109c103a13d7aa78b9291727928e83510fc80a856,
  0x12798e5919b5b7df9e4b0eaa3b2f7ddb34b32b61981854b29a7bb3bb4e8668f89ec92ab95b84a2b9f7bcab18b60b5f87f48809e486095a24814b5e40213e80d4059922471797e724118b13b06a7e65622dd45e2dca787ab9e6bdcb58b57a37bc8,
  0x1b63b38b37919b5b7df9e4bbc7dd993a76b62b61a66a75a6abc8b8ebacb5da2b9f7bcabbfb60b5e1aaa0c9ed7e134c23e80f1407ae051985aaf4522bf7f403c7ac13d7aab148c49a634d96178b9298f39289a538ea0ba0a11ab49b5c9eab50424,
  0x1b38b37919b5b7df9e4bbc7dd993a76b62b61a66a75a6abc8a92bacb5da2b9f7bcabbfb60b5ea09b52a0d80f34c7af86f0b886e86c38ea0ba0a11ab499ea424279981b4e8f838931c9be3556be8249a880e9a63498d07918908739f38ac90ab4d,
  0x195598c8ec8eab404930b8b2c4272848469e0b58aa184baa8a96b64ae798b48d0a6000a5e32231a9bc0a106b0080031717b086f0b886e86c38ea0ba0a11ab499ea4242793206c5827b1b94d80e1407ae9a63498d07918908739f38ac90ab4db63,
  0x1b2c9a63498d07914930b716e86f7b04272849f39198f0b5c7df9678efa2b8d6801890873b5e8ac8abb6386d86b8e68e5b5bbdc7dd9bfb338aa9e3853b43b288b7851b56bdabc3b2eb55a6d98bbc699e23e7b13718f892a4c110432127999d8f5,
  0x1b1cae203c3fd9b88ac8abb37b30bbc8129e39f714540c14140380c13d3fe9443426d3993b58b66aa18b5851b56b0d98b84ebacaa4b10b651ad7a923e7b11aaa0c9ed7e1a0e6c532127924649f99d8f513c7af9559a798c8ec8f38eab4048408a,
  0x18b5a1a932b75bcfbceafbbe007106a0a17b647190c84082783cb72b71b70a1bb6fa1a07c9d317675eb3dbd0993b58b66aa187986606d2f2a1957e19f9c69b89327e3bcfbce848bcd06fa17a16b6bbdd37c3763492b01ac1ab09e06a1787b4aa5,
  0x1b58b66aa11aa773a367b7a1fbd3bac8400a39c8be00a40717b833e4980c390d942a828a197b87a8e589c93ba1ab77bbe84481ca1bb6f1ac07109f7b77b409f3639e43482adb0e44d0449e09e29bf9931aa77b989b7685189d9448ba853b43b28,
  0x1a1a933aaca04b7da47b6d848bcdbe1b7c6dd173095975b638fe88986d86b58a1ba3482ad9e6b3d34e2bf44d044bd04530529bfb338aa8b7993853b43b289b8b769449c68b5a1a932b75bcfbce847b7ba6dbe106b0a17b97b6a5187ab3dbd0993,
  0x19bd9beb1c35b2e48bf3552d245405a45e06f9b80717b8a1f4580617de89e98c8a02b12470a53749818e5b7c911899a8789cae6a1a933aacb75b7eb95840b6cbb6be109f4c37bb32e9bd35b2e445e06f9b898c8a02b1247a8789ca567b9b769c6,
  0x127c9b92477dd2117bc7de98c98193b89989b89c4c37bba937b81ada21374b7c911a99a1a933aacb75b7eba1840b6cbb6be109f7bd6b9b0ea18840827bd6b70b7fb6f4c24bd1ab2117bc3278a98c78a732210fa0686db9aaa749233248c3208be,
  0x17d90a39c8be009e0a47bf19f9b857f2f29448ba8b5a937b8b7ca367bdb769c6a1a932a04b7db6d848bcd7fcbe17be30cb138aaa0686db9a8a8aa749233248c32099a8be9bd9be31a752b1c35b2e43552d295845405a45e06f4580618e589e8a0,
  0x17c01ab7bea04b7dbb4840afbbe07c28050c51757ff0c21710c116f0c049933939512aa937739dfbba06b77d1ad4739d88654c13749cf1ab7bea1aa04b7e84ea59bceae8b7ba6db80b72b71b70a1bb6f0a57c077b866a1f9891ab7bebd3a98840,
  0x100797d980aef911a99a1f98909e7bf0a5
]

def certLeftp12 : ℕ := 0xbdfbddbd4bd1bcbbc9b84baabb0babb91a30b0db78b6eb74b6bb2ba4cb6db18b69b67b0db59b56a34b52b4bb47b46b18b3bb3ba40a6db31b2fa82b24b22a63b19a25b15a91b02afaaf9af2aecaeaa48a98adca34ad1ad0acfaceacdaccacba5aa4cac1a91ab5ab9ab8ab5ab2a5aa27a98a2ba91a25a90a29a7ea34a2aa46a63a44a57a4ca46a25a43a3aa38a33a2da2ba2983ca1b894a187ba9a383fa0ea2084da197e39b0a1683e84481c00084e840827a149f6a11a109438549ee8d60a089d9e39ee9c37ad8209099e58469939e28549ec9a398ba099e18e28e68543718ab9f79c379f75281f86684884335b85288484c32d77486b9e578e8518479f48e68e59e99d58aa9e29bf9e89e496d81c96b02b9e08568b78507d99c39db9d99d69d48e48b697f7de4642c994f81c8e57c689d98080b1dd0987219899a395296881a98b6b99817d92d40b432b11098b8a189e93c89c8942857da9809999951682b00900c700698b94296a72898097e97d91297b97f93c91284796793b08c3fd93a0553ee95a93e96c0022980c58ed71e9600988d68e695d95b70a95491293b8db95194d93c91c7c789825c8e589f89a84394393f93d85a89b93b89392393e8d791189393a84781f9238e98e700890370e0d00768447f98438473178808be84830b85585091184b70320830492189f89a84a8158448a76d692484e84d8a68993274191b584b2d790e8df89b91182084481887b00089280f8d19078578528e42c37f301d8f08ef8f98dc8da8d884881d8f77fd7c606a8b67c68e08588538d97c781a8d38a889e8993bd88f6ae4c07c684c8858838c82861cb1d53283120a08848868b584c8b08a089b89989389284a8017fe8858837fd87a8738778757db7e085b85785284f84d84b84984781e83d81f82d7e07e781e81a8168077fc7fe7fc7e17dc7c90a51ab70b2462b223f3e27b534646f23f2412432457877530071425177b223e09f5ca4c77a814271f00627a7703bf3bc06a62814503b79900078f7532c178c77a24903b0a17877451aa77e3b577c4137761a90270262801aa0fa3686b90ce0d96bc76a00706a1af0cc0cb0ca0c938f36b36135834f2f53ab0a378734617116f4890a53b80a36280000cd47217375b45234c17b0e41cb1dd1ab27d0042b14533bc3b83b53b10711b12b27bb27f17b06f7871ad14003c74b1b11c232e74274313b7456287441420275252430ef6287bb7871ad14209f0ef0093070d92580e447111a3e80c34497362b300800573a3507391041161021010f807173813c7530004181082f913a2102c901225801110b25303429633e0091437231c775338938272127c00527902b02610d21152448871e28b02f71d0a90220210202784054044061ad1791651076bd00730e2451f000009e07014223622222136b3644410a771371005709f70f2ed6d800408f1b17033e423e17731b41708c07117632707109f32300a4181b130430335330c0e600000523431741b6dd2fa37e36335b13c6fa0066e40a41c01bf1a21a13e317817405505e2ca17a08a30b30226a2610180a02280003480041af3021c01a62083552dc11c38300623e0a61c231b31321d3ed2b31ad14210e09f37c6ed00b44243f43d43e2183cb71e23e1aa0a400827c27b5c713d03c00847a3770a10b331c1861ba1a830d2fb23e0021c22f53713831f211c37935e34c3432c40fb06b05652b3851ad2736e431a21323435c3770f11121802bb2d624923e1062281fd38837f36c36d34a00334b0db3c43bf3b22b32f90710b30a032606a1d51a800a42041e41d41c41f6de32a06b0a73896df09d09c31a00238f37c0061761726dd0b137c6dc1710b709f32d3123851781726db00336c1060a41881702d53ff2b606404f0480fb1120f10e60d00db37835d35434234b09f3b93ab3a63a039a3943dc3c614d12f3e03ea0086d940b40840940a4071092ba2bb40240104905034e2c10583566d601201801625826100017916c0092a82b10010470403f73d23d13d00083df3cc3ca3c814214114052414200800504204313c6d41414007526d307a0790786ce1772790022fa3d817517306d3d73d616116900134224613b13f2c903934c1446c61412b603735131414403a2411782c23510036bd0040002712860f91105240060073dd2ca2a905d04134803a6ae13f23e6ad0490400582b22a93481423de3e178600869e
def certRightp12 : ℕ := 0xbd6bdebd5bd2bccb5a84ea92af3adea62b7aa85b79b75a1eb73b5ab6ea98b6cb6ab68a32b2bb3ba35b53b18b3ba33b3aa6aa37b18b109eab0eaf3b25b23b1aaeab18a2f893aeb99616aa82a5aaebad0a4cadda9132689ca48ac695394fab9ac9a80a73abc93aabaa5fab686eaa47c6a91844a92a5a8aaa83a7f84ea2589381ba32a58a46a47a44488000859a3482b8208187fc81aa187e306b82783ca1b937894a1fa04a1da1c83f83d820a0ea18849847a15a13a12a07a0f8537c681c1779bf9e298ba0917384990a9e69e496d9bf9e386681a7c69ee9c38f78ab8434c09098499ee35132780a9f09f79fd8b985488584e38f1798e68e50098509f78e286d86b9ea9d699389d8f09e99e59e084796c1099688558538b68498e49dc9da9d79d57c68ef89e98193335194e9a197d9a38f08a081e35a48631a7da84795384681c9814c27de84b55e35648e4c27de98997e8e597d91132298b9891b197824155434c36117898c98a7da3518a197f93c89c7fd98097e97d7d981a89a17323f84a45420b95b89f03596b96032d93f21000231b81b8c695e10b95a0bb89b9118dc95294e85a91193a89d31489e93d89981e5178db93e8d793c89991194093f93d93b91c84b7c784414293986c20c93623f4ae4647fc91a92d84a48806c31384958b85785289a84d1405bc3808f28ed91284b8437c68a935606c8938928a891238a27527784e55f7f991591289984481a84187c87a89386890b9088f08ef81e45503641e8aa8b75b38e58db8d97c78477537c681d45f85281a8e18598548da8d88d68d48aa8a089b3c38cf34889f84789288488609e32235435759306b48988388585184d0008a189c89a89484e84c7c688b88688480187b80286a17a7d37df85c8588530a084e84c84a84882083e82082e82a82781f81b81780880106a7fd41300035170b0001ad3c60093e171f1790a50093d640740840940a3d23df3e27b21420007a823e3831aa1aa3ca1761c032c3bf3b939477a3e03d127d75b16f3e045458506a3e03d21422773210001ac3b978775b0a500710b1094243e831d5c04bd30f3154132101ae1420071a91a71a51a34cd4bd4ba4b84b447a39a3943d74ae09e09d09c0033b939a3dc3ed4af00900609f06b34e3e13195915972b32b310645327c3bf3b23ab3a039a7423c67433e13d83d73d674414213c03934d3505960712b205700939478700042514d0094ba3dd3c63e13ed2b310a31b2424844b43144b803d32671f1751af1ad00007114003900013d3201a31a71a51a909f17704f3d073602601248104014303d41800541800400910743149972352510d2773e438f3851091b100000342642500471e14331a10b00342b10732010b1091074212432412450007135500040083cb3ca0092b171017331a1ad2a72ab2a90a55c02af17306b51713f14203d36134210831958834c71f2b31ad3892774846e41aa48f00213c48d27a27327d5894855bd4874b800213e5c658c2791744814c64bc00014003717407010e27b27927527371f1ad17613b13f45855816f48748531a31841c3435c53ea37c10a31958931c3153815bd03735a4c616e5cb17127d48c58c38478734823e17213c4893851752b22b12ab2a72a92ad10f0002ae1ad14203c1a800a2341ad0a403a5244c300348e59024534f34958b58524006c58d0715c45ca3774c75c75bf5b95b30394bd45f4547865242b300a17907138338b5bf5c74ba4c232034e35639438e35438837d5d05ca4c05c45b909e0a14b43c83c23bc38558542032331c48f31259258427c27b27727527327917606f00248d00017317116f48907039538217017817448048e38a17500616f17549248838917a17606b0a009f4c113d32324355f24103d45a45245135035734f34d3433494c34bb4b94af4b50033bf3b83b73b53b13ab0a362852a5177877530a45c003c24124324523f00455703924324145045235103745500014110910b10741941d00431c31924655155503645044c10d24914503b21075321300771f20f20d20b00023e10e13a13f14114203d00513f00023f17317116f47b00600a06a06d27f0060c300217b06f24124303834824800505545500135134855804245000100031823e14200924555835500030f10c6bc00300531c32352b0081aa1b103703945944c35503c13d00524403d13f13b14145144d34c1442b57bb00020e534

def expandp12 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 1987 then sym :: acc else
      let shift := 12 * (sym - 1987)
      let a := (certLeftp12 >>> shift) &&& 4095
      let b := (certRightp12 >>> shift) &&& 4095
      expandp12 steps a (expandp12 steps b acc)

def unpackp12 : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | steps + 1, w, acc =>
    if w = 1 then acc
    else expandp12 5 (w &&& 4095) (unpackp12 steps (w >>> 12) acc)

def certTokensp12 : List ℕ :=
  List.foldr (unpackp12 64) [] packedp12

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsatp12 : ¬ FormulaSat formulap12 :=
  check_sound formulap12 ((List.range formulap12.length).map Nat.succ) certTokensp12 (by decide +kernel)

theorem lowerp12 : ∀ s, HasCircuitSize 4 fp12 s → 5 ≤ s :=
  size_of_unsat2 4 4 fp12 rowsp12 rowBoundp12 unsatp12

def fp11 (x : Fin 5 → Bool) : Bool := (4294965888 : ℕ).testBit (tableIndex x)

def permp11 : Fin 5 → Fin 5 := ![0, 1, 2, 3, 4]

def permutedp11 (x : Fin 5 → Bool) : Bool := fp11 (x ∘ permp11)

theorem depp11 : ∃ x : Fin 5 → Bool,
    permutedp11 (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ permutedp11 x :=
  ⟨wordInput 0, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp11_false : (fun y : Fin 4 → Bool => permutedp11 (Fin.snoc y false)) = fp12 := by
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
      permutedp11 (Fin.snoc y false) ≠ permutedp11 (Fin.snoc y' false) :=
    ⟨wordInput 7, wordInput 0, by decide +kernel⟩
  have reduced := gate_elim 4 permutedp11 false 4
    depp11 nonconstant rotated
  rw [eqp11_false] at reduced
  have := lowerp12 4 reduced
  omega

def fp8 (x : Fin 6 → Bool) : Bool := (18446740762284034048 : ℕ).testBit (tableIndex x)

def permp8 : Fin 6 → Fin 6 := ![0, 1, 5, 2, 3, 4]

def permutedp8 (x : Fin 6 → Bool) : Bool := fp8 (x ∘ permp8)

theorem depp8 : ∃ x : Fin 6 → Bool,
    permutedp8 (Function.update x (Fin.last 5) (!x (Fin.last 5))) ≠ permutedp8 x :=
  ⟨wordInput 9, by decide +kernel⟩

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
    · exact ⟨wordInput 7, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 7, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 5 permutedp8 s depp8 nonconstant rotated
  cases b
  · rw [eqp8_false] at reduced
    have := lowerp9 k reduced
    omega
  · rw [eqp8_true] at reduced
    have := lowerp11 k reduced
    omega

def fp1 (x : Fin 7 → Bool) : Bool := (340282366920900986191117431020741197824 : ℕ).testBit (tableIndex x)

def permp1 : Fin 7 → Fin 7 := ![6, 0, 1, 2, 3, 4, 5]

def permutedp1 (x : Fin 7 → Bool) : Bool := fp1 (x ∘ permp1)

theorem depp1 : ∃ x : Fin 7 → Bool,
    permutedp1 (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ permutedp1 x :=
  ⟨wordInput 19, by decide +kernel⟩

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
    · exact ⟨wordInput 11, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 11, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 6 permutedp1 s depp1 nonconstant rotated
  cases b
  · rw [eqp1_false] at reduced
    have := lowerp2 k reduced
    omega
  · rw [eqp1_true] at reduced
    have := lowerp8 k reduced
    omega

def witness : Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [9, 6]⟩, ⟨.and, [8, 10]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [12, 5]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [11, 15]⟩], 16⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fp1 10 := by
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [FanInTwo, witness]
  · decide +kernel
  · decide +kernel

end PEqualNP.Outside.V_meta_108861__k10

theorem PEqualNP.Outside.V_meta_108861__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920900986191117431020741197824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920900986191117431020741197824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_108861__k10.upper, PEqualNP.Outside.V_meta_108861__k10.lowerp1⟩
