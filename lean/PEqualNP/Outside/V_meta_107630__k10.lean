import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_107630__k10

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

def fp4 (x : Fin 4 → Bool) : Bool := (60032 : ℕ).testBit (tableIndex x)

def rowsp4 : List ℕ := [0, 3, 5, 6, 7, 9, 10, 12, 14, 15]

theorem rowBoundp4 : ∀ r ∈ rowsp4, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp4] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap4 : List (List ℕ) := enc2 4 4 (rowFun 4 fp4) rowsp4

def packedp4 : List ℕ := [
  0x11a61a41a20a486e00924118624318e5512f35552fc00086724824624423e03971804644d2f2ada45906200035534886b86a30f86986813f04e13d04613b0454512fb44d2f200055835186786603970c17c21086517b20d17a20b179000212864,
  0x105a13f04714104f13d04d87c44c2f64502ff03c87b70c00035186786603a03655872f28cadc291adb51600800687900f87810f01010b00e10900d10700c0008778762c687587487300052b5244c24bd0080061ab7224a58728711af4b087086f,
  0x173889244089117a00689017908a177088c2800034230e88b0d817488a0d71710d616f889393ade39559c21aadd88588488339432d07027b73388204113f04013d03f13b03e44688187b71888055872f00087f87e24824623e86603a03673087d,
  0x18a28758a18a013b076ae146232e00052f52b52435f35a89d24786600800603773a27e89c89b89a8998982b389789635e7391ef27c89520658d366894ade35589388627748027547f27347e4920c54880aa48409888338e38438035127a070173,
  0x12734812794848b61790d28b58b4ae58b2ae4ae38ab89a8838af8ae1721708ad06b35e7404872768954882734852754868938838ac8ab0424468814748aa8a9c298a534230e23e14373c00513f07113d06945f32745b31e5621b455e1ad8a48a3,
  0x103d3128a1880ae1036730ae68908a53518c287e23e8c42467481958c345205413c87d04c4512fa55418e0008c28668c10378c00098a98bf8be8a52462448bd13f7450068bc8bb1750bd8ba8b900038a38037c8b88b706d74300a277483275482,
  0x100813e74a2f155018a8d78d68d58d48d38d28d18d08cf44c8c78c606945b31e55e1ad8a30048ce4608cd8c58758cc8cbae78a08a120f16220d16120b16071f44c89e89f8c889d8672478c410e0080377491865512f144c8c78c64682400098c0,
  0x18ddae88da8d98d813e74a8c835a89d8c287e10e00823e74b88204113d03f13b05a4462ed87c03c87b32055e1ad8a38a28758a055872f03774924674814373c87951714f8cd21086516220d16120b1608c5ae78918d98d88c889d8c287e23e10e,
  0x1c2b8a51ad0a490931203c46645405a908143470c2b23e74b904903af5af48fe8fd8fcaf3af28f7af13bfaf0c2aaedae4aec8ec8c81ad10e0a40088eb8ea1728e9aeb8e65232ab8e58a28758a08d18e48e3aea8d089e8e08c3ae903d2f6ae7891,
  0x139d4cd14790f9173aa9160a203d9152dfadc2e00072e300053543100891403c10c91303b10903a10703900010e91214d20c86514e21114f21315020b14c00091191039d09f3be90f90eaf990d90caf803c46644703e45405a8b0908af790a470,
  0x13b3925924b01b00affc2c8a58c232d31d30e922757afc921afb91e8ed1784bc8a52b027a1ac91d46021086545f20d45e20b45d8ca91a00891c8ea46020f45f20d45e20b45d10c9130221090211070204212b3afa91a9199184dc0a48f63eb0a1,
  0x194875734f30934d300452058450051915b11c30946c2fb0d914b0cb0bb0a94294110f01a918940b0993d93cb0893b09e93a10b7580069391770adc2e935934b063535891dc93291d27b733b053800fc92f39514a92e1ae92d146c2d928b024b8,
  0x132d31d30e92275a00b2b34b22ab4ae2ad4af2a94ad2a74ac95086e1ab1251a9123c312b1225b16b15951b14b13946c328703433231ac09e0a475900b2b34b22ab4ae2ad4af2a94ad2a74ac95086e1a91231ab0f9c312b12254c394c94b94a949,
  0x159a59039338a38932327d17406a07075c369b1a4cc4890ab00058c38527806e06a17575b006b199391770da953934935499394b0637759320093291d27b73339514a38a128b0592f92e1ae92d146c2d9284c23d7c33924b17af9affc2c8a5356,
  0x10061774cd16f4c91734cb1714ca1794da07075c17575b06b3922791c72771c62751c52731c495d89995c95b95a91d915b1baf8c2c8a595938a95836035e3543503433232b003d27a75d0069578b51770bf1710bb95649638d8b9955add932883,
  0x12a72762ab2572a92562ad24dc352b12501a910db20b1f96296196095f7590a575a35732445a06d35531b4580663202bdb1e46207b32a2d8b1dc34b10946c2f90cb0d91445405fb0cb0b9188cbafab098a394051795e87a53352b52914393a75e,
  0x1978146872914c2db0b928925afa0a475fb1b977c329769751af4b187787091630e1ac2b1761afc92192097491f91e8ed1784bc8a527c1ac97328796509eb252259173aa9169719701cb27c4bc57f1c888427a75db2496d872c361af4b296986e,
  0x110d97d3b997197c4b29692ab4ae2ad4af2af4b02a94ad2a74ac9468702b00a497b39439514ab28979c2e939934935b06340978932b0597a92f1ae92d146c2d928c33924b01b27c3788332d30e27d922763088979b268cb977975c2800030e178,
  0x12f644d0491770ac31d05f87c99199098f98e98d98c98b87298a06d34496a94fb2eb129879869858fa984983b1597b0a098298176395a9802b176109f3beb1db2dc30c2fb0dadd914978943b2cb2bc38b09b2917897e4bc7661238fcaf13be4bd,
  0x19817639802b176110b758b1db2dc301b199e99d99c99b99a9992e0b0c91291c8cb91bb09940b0893b09e93a7689130271090264242b9b309989970092dcb2f00032b32131d2129960504502ff99558935448409817200699416f08d993992348,
  0x1b0d914943b2cb2b91cc38b09b294bd97e09e76b86515d8e95232a99a79a610891301391b99710d01400031a31421221010600341976a1529a58e85212a051d2978ca20b4579a49a391a3183142109a2b33004b3299f98c872c31b3197b0a0982,
  0x19af9ae2728b817407176f75e5321778cd52816893b93a21176d75e5321778cd8cc9adb368ca5282beb0942502700032114393a10b76cc399aa9a141976ab339a95242b1adc768b3587398c872c318fbb3197b951970b343c6915b11aefc30c2f,
  0x1873b3eb22b2395a95b872986980b3d1ad147947b3cc35965b3b9b7b3a4c09b59b476b91487991c93fb343c64bc766c72b00b0fc37b0cb0bc3893eb2997e178771b393559b3b389b20003b49b11779b03197700061774cd16f4c91734cb1714ca,
  0x192097491f91e0714da1787718938ed8cb93e00003d9bc4599a58d5aeb8d38e541d9bb770979b408b595649638db1a76f17575b21176d95c90c45405f10b76c95d35531b458066899b1e46207bb3f06b39227b1c82791c72771c62751c52731c4,
  0x186813f07f13d07e13b07d0008669c41c88798c90094d927a4cd9c31769c24cc1734cb1714ca2791c72771c62751c516f4c92731c4b2957f8b89c104414488204113f04013d03f13b03e0001429c04da07048f7879bf44f9be03d9bd00ab41921,
  0x10acc329cc8b09cb8835d05b22b39ca9c900321177d2cd9c88cc8ca9adb3642a03191a3269a29c72c48cd8cc9a720f15d8e99975232a942602b9a600032231a31421210600310977b0088ca21116d20d16baeb8d9b428e50003223189c69c5080,
  0x19ca07000877f9d177bb3321177db48b479c5b4698cb359cf98b87206d344c319878fdaf3b1597c951c3dc3c323759c32c3bb439869c388359c57f3431ae9ca9ce00809e77e76492e950c311ab10eb318f79519cd09f3ec97c385364924c3a489,
  0x1c3597bb3b9b797c9d4970c72c3e09e75987091632c3231ac0a478026996e38a37996db4a3227798a2319770996955873b3e06b39287296cc35965b1f9d395f77e986b3db34763c72b00914c32864b2bb4391cafab499c395b95a9d2b2991627d,
  0x1484352ade7819d99313800fc950c2d9d89274b83b31ab4db9250a4780b4f912b4eb0010f9d702db4d871b4cb4b8709169ca9d60093237822db32b0d142f9d591302749738b4242c091b3210b69c393500039238817710c10800906d78192d145,
  0x197106d785007c2d1ab4db9250003aa1b09dc0090a578402310c9d10264242c04202b73210b631d0ad935934b0637610b02c10702a38a1284262c9b054c23d7b028f4b0191b0a4764b4cb5092e87048e1779d60091af7839139db9da2a631809a,
  0x19e31ab13e89603d006003107787007c311ab0e38faaf2af13ecb47b46ade785b347842b29e278348f0be3237824990d9b4f9e100877f924b2dc40c3f9128ed91b9d295a95b9c3adb9169e00709df39696c965b52b5134400059c57f4983c99dd,
  0x19ec9939eb99234c2ff3482f645104f44d04814087d05a87c99099198e98f96a13d0779854633369ea8b59e9b578b49e89e79769df8b398db2e98c30f0e391589cb16984983af2c43c429c18eeb5595aafeb549e6c419e59779d29bd9bc9e4adb,
  0x1b54c419d29bd9bc00095827d13e06a03d3807899d177b1077879c7b5bb5a98cb3530f0e39cfafa872977c310072c8b598f8b31323759af13ecb47b4695bb5891597c9709248f5c45c44b558b0b54c419d29bc8779be9ed03d06b7880068bc994,
  0x17889869df97b91597c970c72c3c9c1b0fb5595ac46b54c419d29bd9bc8779be13e03d0a478a31b3541f759037248d0b217000699048836995c90c45806145405a13a88204f13d04d4502ff8bc8bb9959df8ba9ee915955b1b9c18eeb5595ac46,
  0x19250a33a00003aa1b09229f90069f816f08d9f79f69f59889f49f39f29f11750bd1710bbb618b9b6096f8d596e8d48d396d8d232277998d4b93ae5bcb39789b5f996976c488739b930f0e39b89f0c47b224af39c9b7b5d9ef5c0b5cb51344b06,
  0x197ac339f90a478a9df9159c1b65af995ab0fb5590dafeb649c0aec9bc9bd7539fc13e03d27d78e37048c0b48b6c2e934000388384b6306d78d75232d763b2cb2bc389119be92200871e78c752b0bafa32d1469f0872c2d009784928924b62442,
  0x1a0275289244a62b41062140b61f40061d3fa61b3f9000624a0678b3aba05a04a031ae9227ba790006c2847a340ade78d17944f17744da02752760b0597a92f1ad4d5c330a4764923af992eb62a01a009ff4559fe9fd006c2847a340ade78db05,
  0x133f36075f9c4973145a0ea0d794b1b0a57908eeb67a0790d9c09bc9fd9fe03d1ac795a0ca0ba0aa09b687593222c897cc34b0fb67a07b660064300003439dc0a471f7943f76263f43763466293f83aa3a06233f506e43c0a244230e292006430,
  0x137630f06a27b79800617948ab268cb9770072e32728951eb8b59902771f32751f2b4027b21998f8b41770d998eb6aa10b6959c39200095995832c27e27c06b79777646533f8c53607538ec1ac79527d78e924aedb67a0790d9c09bc00013ea0f,
  0x1567141c4916e0069ba95617548217347f2748951f48abae3aec2731f18a538927ca1124717814206d59079a55cb6c567141c4916e0069ba175483173480887956aec5911f38a538927c2479fb14207006d2777993449559c1add57e1c9884883,
  0x1b7006b0001448c413aa1b4848b6a128bc994b6f8ba9f6a1ab2e9b39f38f1b6e8ab8b0ae3a19a188eda173482f28ec8cfa16a158ac9aeb6da1306d03913b79c55da1227355a893908aec13d567141c498a58ac9ae24717814207016f79b55bb6c,
  0x117200627200a1750bd1710bba248b9a23b24b74a1b13b79c16f79b2751f259079a27779917908b8ab47b34327b79896b98730e1829b65b339cb738f4b7295586d8b1893adda20a06c4a9c0a0f90fa07753a1e3438af247a1da1c06a07079e069,
  0x1247474c2903d772000a29a28006939c2e48d375a271794ce07079e8ab27b79806b7979875b339cb4f00872630e1828aac36b78243c4bb20b76b73924b4eaf986d8b1ae3a20a06b75a1f9c0a0f90fa078ecb294313438afa25a1c00614279f47e,
  0x18668c103a13a7a40b448d3758b6938a27b225c4961b5cb51a2c7a20003bda30a2fb7ab797a3790a060a4794a079fd3422ec1ada2d450a0203a43675289244017a006c280009fb47b7a20a9a2796a5c0b5cb51a2c0850003b99ddb79a2a0098a9,
  0x11737a60068bc9948ba9f6b2e9b39f3a19a18a173482f2038b83b828cf44c8c77a4903b81b80990b7f488369b06365b7e96a9b7b7d8b2c4cb6e8abc2cb71b7c00059358c2b38ac9aeb6d1428c107009f7a5062458313b7ba0fa1ba31000356355,
  0x117488a7a60717a3923af9af8b87ae3b891afa3c8aca3ba3a9ed1707a77388fe8f75c1b88ade743a3898898996fa37983984a36af17a55921fd58d1eba1227748027547f27347e0717a38f5b17c42af8b87ae3b861415a2b85b849fe8aeb7a9ed,
  0x1a3a9ed1787aa8f63c80a13b9b8c5be248b8b38235d00059058b4873bd3b62b397106b7a993337806d37996fa36af17a558d1eb8f45921fdaf8a12986b8ab86b8523fa3da1e48f4818ac274272b6d8c19ce2767a8484a12277483275482273481,
  0x191f920b918ed1787aa753a1e8aea3a9ed27c7abb830392f2b82a1690886ab7e900b90a3fb523a7a3e37c34cb067a95911f358a1e12767a827547d27347c0717a11415a148e0bb4860a048008e1707a78b2b01b8faedb8eb43c4e9fdc4d9fe8ae,
  0x1869a1b868a4286aa34903a338fe9009b7b819d49efa3fc4fb92ae4b80a3ec4a38a379a0f37c34c8ec48e0bb48008e000a438c49b01717ae2f2038b83b82a1600035f34886ba420bb1707438b998898996f983984a3697da41a2f9fb06da40afc,
  0x18d800035f3558668c13487b246f244a4746e24146d8a98a52468bda4634e37c2315851d3900a3fb6eb939d2a452b38979b05b97b0790a060a4794a079fd3422ec1ada2d450a0203a43675289244017a9c209017308f000b7a4817af001a44a32,
  0x1a5096f902ba39019889009878ffa38a36ba2ba1983b158f8a37af17b3969c3dc3cba0c53c52ae3a46b8dc4d877a4527a246b9c06d7b47ab8ab27d1d4a1ab9bb9a7b2b7eb90969b4ec738b1b95aecb84a45b941409ed06d09f7b300586aa42a0f,
  0x1a53a52739b4eb62a51ba8a1e3489e3a1d8c106b0a17b59d177bb339a95242b19c7b5bb5ac48ba7ba6ba530f0893270c8b50ba49c34883691767ac96a95c93298527c00aa242771d890e2751ceb6fa238b99f78ba58989d748071350a1a47b343,
  0x1b698b4a1098ec36b20b76baba18969924b4eb923487b6a4ec55c5498ba56b43912a46b8dbaab2ac4dba4ba99c3a4527a2461ad9ed06c1777b77b2b7e4cab689107b5969b4ea4ec55c54b95aec23fa3da1e8978c19c93487b625db8ba55591a54,
  0x1c37a468ed909bad9949af246b9c4807b900a97491f920b91b4117800699095798ea1006a954350988b229f3b76bab969923b92ba0c53c52ae3afd9948eca18a451ada3a0a406c3497b850813c87d5079aab3299fb5fa5a99632c0d9baca59ba7,
  0x17b2b7eb90b4eb62a51ba8a1e3481ada5ba1c7bb8f67aea40b1a7a11707af9698f4c42c57c56c37b8d23fa3da1e481b6d9ed06a1767ba36c4880afbb05c0960baf3a7a3e37c350bae0709337b63497b827c7ab1777b706d7b4969b01b13c57c56,
  0x106d34cbb0988bb19f3bab9698f3c73c3fb89a1800048134927ab9c1767be7ab8ab27d7b606a7bc06d34c988983af17bb9698f0ba0c53c52b8db84179093000481b941409ed3487bd43f06e0028edba98ec1767ba0004818aea149ed06c06a7bc,
  0x1ade34dc36988b20b769f3bab969924b4eb56c73c3f9128edc588ec9c3992a189bea5d1770a4a5c3497c034b98b992ba9a561767be06d34cb9bbabb9a7bd4807b9969c73c3fa468ed909b7c9afb9c2467bf0afa271787ba07093334b99227c7ab,
  0x11407b696cbb5bb00a53c6965b3abb1c748b19128b0afab4913f05c8d89c3753a1e45f4543489e3a5d177a5e09f7c1b393549b3bb334c2fcb3855419194193c9aab3286d99f0372f0b5f996551189a5abaca59ba7ba432c0d98b4a1098e993b69,
  0x18d8b7c1407b600034827da5d17713e9c97c245a20a0089aa20f17121116d20d16bb328e6b4299fb5fa5a32c0d9b693270c8b5049338148f378a3896fa6196e31518a59620aa60592bb69965512f3a5fa21baca59ba786d45a06b8b4a1098ea44,
  0x1a378fd8fca36a4f8fbba19839528f897b8f5bb9aeebb88b19c08b0b8dc58b8487791a3488971770a406d0a17c477b1088a232231a3142129c610a003a62b8898595cbb730ab7b9038fcaf17c1969b2da49c55a4e946af8b9345e07245a06b869,
  0x1c34a4ec3fc5bb7cba99c39be27aa5d9ed1777c574524719e8e189e8e0ae98dd8db13e74a99158c36996a4890ac8eb9ccbbca62c5abba08947b3433270c8b50ba6ba5ba4a508b99f78ba9f603d2eda3890490396f9f59029899019889878ff986,
  0x19b7b5dbb1bc1b17af9bc0c371777c5c4ea0f2467bfb849be27ab9c09f7c8006990b4098ea100009588b8a3a06b7c70afbaea27a2a0003bda30385351a2fa3ab797c6269b7f96ebbfc5ca1b869a42a64b7e8feb1f9d3baf7c4b067c23497c0b58,
  0x1bb8c5dbc2a0f9d29afb9c27d7cb08a1787a21774cd47a34700037634227a2789ae27217a0717ca7acb14b6e955c469328839e31760a106a0707c9269b7f96ebbfc5ca1b869a42a64349a67a66a657b04817bab067c79320717c6b7e96bbb0986,
  0x116f14213a27c7cd00ac5f1787aa8ab27d7cb8937879bfa1e8ae9ed16e7ccb8898595cbb730abc532845e072455a687b6bc40717ca1777c5a242771d82751ceb6f5932005891dc5851d3903901904af4987b168fdaf2c5e7c82467bfb588f5c3a,
  0x196aa26a58a6da6ca6b00048947a3b99ddb797d0b8898595cbb730a455a687b627c7cd179093b7ba1ba42a349039004ca3e78fc4b5a6a8f63e35cf27eb58b1cb92bc0ae4c4e393388c4d4970cc48008da6916f13e9c97ce567b70c498c58a5178,
  0x10009581ada6f9c97d200a920bc61787cd27d201a24a23b24c5ca1b869a42a64900b7e8fea3fb1f9d3baf3b0a3e5bc23d37c34c380355b1a7d04880a847b08406b7ce48409648008d16e7ccb58b1cc60bb8af8b8a886c4e909b7ca699eda6e36c,
  0x1a3496ba3396a9869b79b6b7dbc1b01b998b18858b0b86aeca6e909bc79fc8979eda137d4269b7f96ebbfc5c8fe4bcbaf7c9b58b2da4eaf8955b43a1bc4e13f04e13b045b8486945104f44d0489bea719ce06a03c1417d37c7884887b89a6ea70,
  0x1904af48fcaf38fdaf2c5e7d5af0c3caf8c48bc8a758eda6e9d2877a699eda747a31770da953a73a2a0707d432c21959c21c36014796c986b3b96597b924b01bb8af8bc8b26a6e7539fc8979ed09f7d523237c34d9f3992b9a7b21417d3b067d2,
  0x117ab7a10606b9197db5b6174a775a11735a2884b26bcb8a527c27b23ea3aa5ea7636596a58d1ec8eb9ccbbcbcab5b3231ff5932003191db5891dc3272085972093151d25851d3bc488598a987b58a4e31b1e458b1e591c978bba1c9bc9903af5,
  0x1340b4eaefb1352215d9788b120e008879c619a7a7aae7c5bbce9a6911a15a79210a78a5e9a21097dc91345a10945820a8651718e632720821116d20d16bb423231ff894bcdbcc48e0bd8b693848936658c1ed9188cab30a7500038e38a38427b,
  0x18960087dd31455d1a5354a7f3ccb8cb8b5911f5321767a7e8a09e889e8b38fe89c8f789a9cd35f7ad3853649084890aba768b6a74a7013f05513d054453303bcf8df909a7c0393058859f5902900a7b58a1e455619898aa4f8fbaf231a2a9377,
  0x11474cc3f0361338b47b465691c159d219bc52ea8ff8f8924bd2b4f8b0912bc291b54a1838eca759e1877a15a79a78a5ea81c39bd17dcadc7db9a952474ca3896fa7ba37a368f8af08efc62afab4991ca75b7c9cd0003842b3a79a258b7a80106,
  0x1a28bada750003512b3a79a258c18960033557e1c399aa998b2fbd4ae589a35f7b2a339004c03cc8f9b8cb4e8f091c1097dc3897c78b1a819a9a76c619865242b1afaa63909aec9fd31c1ec71f44cbada70bd398f000247a719ed8960033857e0,
  0x19d57dd9baa10bd54c1a537e18fe8f75c1a397e09039008fc8f9c34b6ea81a768b0986909c5b9fdb7ca70bd3000247a719ed8960037e2c39bd17dc998b2fbd4ae59a989a52474a35f7b2903af5af48fcaf3af28b2bb9aeebd291c8b0a81aecafa,
  0x18d08cfb6c077463330bc53325661bbbd4a708858b39f5901988a7b98a89ca4f8fa9838f83773408b2c3c978c6291cafac4a940a81a0fbce89ab08a15a79a1d8c189600535e7e331f86da1b03732fa42a344ca3e75cf27e89b59b210bd69e542f,
  0x1a32452054a82a1ba313557b2a4235e7e3a76b5fa810037e2bd8900bd78f9b17b8fb8ec619fd909c5bc48a70bd3b7c71f44c000a719ed8962477e40ab8b698e9f899496aa7c9938eb58a1e45841d29cbb618ccb60a7a8d5aeb8d48d38e58d28d1,
  0x13ccb8c9903897c798f98e96a985bb77488ffa462477e4af5989900988af3984bdb8f88b2b01c3cb8eb2aa28c619fda75bdab71bd3b7ca70a69a6f9c90a17e545720a008a859a920f15d8e9c6352474c5232aba839cd8e33857c78c396b8dfa55,
  0x1a87a258b79b003c13b7e77c7b225c4961b5c7e5a70b018eec62986b858ecbd3a69a6f9c97e60069948bc9939ec5841d25881db8d7941004a862d40092b89e44200209a49a3a8510d51d1094f210b50790886a31c1ecbd4ae589a35f7b2354a7f,
  0x11ba3231ad246a471b15633292411a93191db54b2ea566333904bdd5ca2742451aba8955f320bcc9038b6b818bcb808ba9ee38a7439899b3a1934ca88b83b8216f08d3151d29f6a1ab9bb9a7ada349b7bdcbb9aeec62c48b75890bce8cfadb342,
  0x13497e90bd8b69f89f79f59f4a8ca8b452054b700488b9b24a2244c2f4356a8aa352f0bb98b1afea1bc4a1717aebc7a1e3492b3a3ba3a8c413a9b05507e83059024bb3b75be24838235f58a1e455619831a7c39989c7b2f9d0bbbbba1838e432a,
  0x17e734379f1717aea28b7eb909efbdeb067e69098b2af0c60af8912884885c4698691bb49b719fda75badbd3000a8d9ce7ea468a31240009a462471892451882431873151d25507e8a1ab9ba188f0bd0b93ae6a28bc7a1ea8723ea71a8013a9b0,
  0x1bd10211070200009c64207ed7a31770da953a7396c965a58a6da6ca6b978914bba1c9b0bafaa75a2a9869fda7457f775884a6e0707eab65af9c5db89877a699ed7eb9c20c61730c5a50a38a61a60a5fbbe45e072869a643497e916f7cd8fe13b,
  0x1bdf91b3220beb4c48e783a8f1ae79087059d9ca10c06e0090a57f14748aac299438a98cb93e03d772000a8e009247474c299431427ee3420e43611489259280a47ebb1bae4c64bc7a1e13e1ad7ef87b33aa209c49c000091614486b1427ee022,
  0x17ed008726c4fc42b2ab0fb4c91187059d30f9ca06e10c7f410ec47b909ef898a9231cbe009f7f376492e8700a4a900048d310b03141d2a642b2d331809a3260c748435249237fade7819d938e1339313800fcb4d9d84c63e09274b83b3b4bbdc,
  0x12ca42e03742602d10c7f459c21ca56a9aa8f00872630e1828aab78243c4bc4fc42b73c32a998c986d8b0b649c3a209c0be2883a989ca14486ba970e38f8872c31b31000be130fbe0a95007c311ab0e38faaf2af17f331d2b81a9a94a937f1420,
  0x1964bb19abbe693d93cbdcc459aaa568b191ca9ab43976c48b328edae68909409c399fa8eb088a53422b323e1ab177a1ca5c0053147f804c13a79d4512fb45b31fbe535634c14413e0397f792d13ac359b7be4a95be31af78348f0be32b2dc323,
  0x1a9d09f7f90092414688c0a3188013b507a4689e24773abc57f735b20a8944920c8be8a38bcd34f1e6a6196f58b35d9959e9991be796eb4a9f55893549e898f9898a44c27228a39f498b9b39c8b579f24860a406d770b389b28b396a8cc942941,
  0x118a5512f3bbebcb869a643541f79919e9a9fb6a98f9e858534bade34c480092b9b9f13147f8a56a9a0713998a2b28a5a32c145b3b996b3e872a9eb2396896bb2196a97cb209b79b6b7da9bc65b92c3e912986b43a97c48c649c3be5a291ae9ca,
  0x1995a9fa239eea1ab0638896a8b39854890ac89c9ea9ccbeb9e6b579e5beabcaa569d0a9a9c598cb358749cf98a91c87296f9f588b976989c31988987be98fcba2aa0ba1bdbc5e7f9be3bdcc45c44b8eb43a97c48c649c3adba299caa9d1ae7fa,
  0x1340ade78d47b7a293093292f92693197a9279259f9b01b27c378839e0176aa678110d02db4db4b9553220be06b3419d993197a48e783bc99d892792500878c92faa5aa41ae7fab4ebd2b43a97c649c38a5becaa235faa134e74a99158c369be8,
  0x1a5e173800054b7007213b04c45330445f3284512fbbe535a8c214413e0397ff0cc8b416e7c78b396a96b964a269b6898a92a2f9fb06b09f7feaa902510d03710b036bed4252c142f2dc91bb3e9f0c479b7be4a959e1877917aa8be1be0971aa7,
  0x18a18802471baae156632fbc57ff35b20a8944920c5bf3bf2c5aafa98c87498dbf1977872975c318fdbd7aa04b994ba6a8f67f3bf0c78befaf834f1e69958b0aa658b35d589354c64aa21ad7ef4860a1484098bee38eaaa35f35131c27d23e13e,
  0x198589c9ea9cc9e6b57bf3bf2c5aafa9a898d98c8749cf977872a3896f9f597598994d988a37be98fcba2aa0ba1bdb951aa709f7fe97c986c78befaf898b932c46aa6c4aaa29c0bee27daa31a61a413e06c03c07080187d4e813d4682400098c0,
  0x1a419dda98be01a61a417aaaca2b03780334788b987aa0952000be13422b3be00710a18022f845104da318a134c74a89faabb7ba1ba42349a6734bbe8bcd48e0bb34f1e658b35d4860a048008e17088a8008b59909919e998e98f9e88b496a8b3,
  0x1bf5aa6c64aa2b219c0bee27d23eaae06c03c4c18050dcbae953a7396ca2a9659173bda30361a2faaca2b09f8041c28aa2451c02431bf2411be569339914b0b3610dcafabae9f0953872a7396896c9b7965b52802a2aaa7aabc664653c93c7a92,
  0x1a62c5aafa32111abf1bf7874977872975c31aa04c7ab1ab0aaf94ba6a8f63c74c1805bf0c68c67c44bf68b0aa68edaa28a527dbec06c806009247182b78243c4bb7334273747a347987aa0c5e804a99038a3580307080197cc76986b0fbf68b0,
  0x191a3c23be3b03809b1b639b09191078104e420e00820d4e12114e820b4571069135071094f2b6c468baab30bee71e246140a9d91924180f2eb86da20c6654a86bab3182246a47c4b23f17e8a98cb977975b7800030eab21685292bb9e7424025,
  0x19409f042e03693d93c51795e87a3c23b63b49b18b89b000510b8140264242be10891345c529167b3091a321106919bf916bb4220c865171874b815c6bf87432111728e69cfbdd5ca274a89bcc8b69948bc20b4579f6b9b9f18bb8d78ca8ba9a3,
  0x1ab3977afeaa6ab29769758778839e017606d86b30e8168109899b39b29419a491a3c23bea419b1b639b09191078151308a4bdd9c85ca2748cca89bf9bcc9b98b69d4bcf8bb9239f78ba8b1ba38b0bfa8ed9f21777709b2976b36b0a998942941,
  0x130e816aa206c806c79bc29d2b29bec27d81708d9f616e9c20c6a50a38bcfa619f7be79f59888a49f49f39c89f29f18ccb61a7a9a7b608d5bf910b814107815b3f9b89b9872c6abfba9ebde93298a37734597cc69c2a98688bbc991cafab0fbf6,
  0x19efa269f49f3b1cc67b6eab3b579f29f18b0ab28ccb61aecc5891c940a7a9a7b60a8eb088a571e2b123e20e1aba1c03c919109819007c6abfba58a9530e292006430b66000aa8be1be0971ab4007c6ab66bfb71e433a58006726a95bf0a90aa6,
  0x12469f49f294293dbd18199efbf935e27c9b9bfd964b7dbdcc6cbfeb93ae6c5891cbee71e2b123e1aba1c03c91910681a77998d3231ad4b93ae55f3205bc23b86d34c74aa44357267bcb86996e140a5227c35425b4c2722bfd34f246349230b3a,
  0x19418d79a49a310681ab3fb3eae7872a9ebffc3535425bbfd97c964b90b76a9bc799739fdc4a27d817beebec09f81b00924180f8c024773a8a1880ae1bc57ff35b272a61357267be796e8a44c27229c8b578cc9ab9ac34d23b9b39b294193c34f,
  0x1349230357267bfd9859ea8cdbbcbcab5bbf1874bf7ab3872ab234f24634d23bc3191c879c48be98fcba2ba1bdbbff951be39739fd27d81709f81bc78c6bbc21ad7efa0fc6dab52fcbbe554191bcb455a68a5227c34d23b3492309b39f39b29f1,
  0x1c0130b35081d55919e96aba3985a4fba18f3b45c37bc2bd68a54c14bc458455ab739332a31c2b30a1a5c24781e38dbeb1767c9b063898999802b12501ad11b35f32f355ab687b30d886bc28a55c15664c145845539332a2b30a1a5c35081d74a,
  0x1ade38395c59620a35130b35a327bc581fadd93288356355845fab739338ec0431c07086b27d8200ac97999098e8bbbcf9eca7cc6ec05000ab7393c0431c27d8b89d603981f006bcf1770ac9908bba7c98e9ecc6e9329801ad0fb2b123b34eab8,
  0x19e6b57bf3bf2b488e29c58e1bf1874bf78e098a87235b27298794da37b599528fc8f9c6f3c85c525b9738dd45405cae8ab523f19a88b879c3bab4aa7be3c78c6b9861ad11b03d2ed8edb219fdabaaab9c0be28a55c15584c145827c037821365,
  0x1528168bbca38a379f5a4f45405c98a8b3987bf798989c9528fc8f9ba19869511afa933f34cc14688b9e6ab3924bdcb2dc3c9149e5ab2af88649d0879b8ac708cab49c074300399e44240259f0c6d1ab10709eabc00882227e39381e89c9ea9cc,
  0x1c310a53d7b318fc97da4134da911aa0a18243dc951be70a54db3262d20088228f5af8b9342b02f000a2910709eabc1ab82300ac5f9741784bc2b123b1ad0fb34cc0182127d82055919d5621b224474524781e96a9854c011a9ea3202bb9cc8cd,
  0x1be288345f42e42a35434827cc0909e037abf1ad82774027b210b409e8ae589a8b28b1b879fda1088338935e32a27c1ad8ad06b8261489281ac78b0a4910824b11aeec3ea17a998704654511ae1aa09eabe7658f38eeb676254021a80071ad0fb,
  0x109e86babf27c8287ac88488527a00aa242771d82751ceb6fa239ee989984a1ab0682635f32fbd698a9e588b9d08790092d28e4aea8e096b90496f988987a55be9983952951a7baf0bdfb13af84af0e403d2ed986b8aaddaab9fda82ac28ec9c0,
  0x19279250a40038b2b729c40a1829c328a9b71b439d2c0a41927d1aa10809e1ac82a0f61a6007b121a9a94a933d78fcb31c3ac328701ac1aa0a1829007c31b31951be31ad827aba3492ef8df8f4c42abec6b9fd883465ac345144c42e42ac091aa,
  0x1b728c9af88d98b0b64bed10f01a8bf8dd45b06aabd8db8da8bec649e49a4ab5c0bac5c00107abc09e82c4d592eaa48701adac4005c2b13b46623e7f603d33f3607863421ca57e34198ba8f06d78100878c10d0149c39d993197a1767fc9f99d8,
  0x182e38898bbeb0713999e5b289d0914000535c0f95917706e06cabf00882d7c41767c995598a88b8790092d23492efaab8e4aea06b36e8e096b904987a558fdc0e9483d74c3126c0d35731cc0cabe986ac41ac82a27c82842b02f9a31ab823af0,
  0x1421959c04039abf17782f2c1424025a59a1098ba8f00882d96b2b29e2a933cfb5d09e82c23f46913e87d05314104f13d04d03d33fa99923a85ab99c48b191b9eb8c5b439c310d03710b036beda179d2c0a535ab7c0f421959c04177039abf27d,
  0x1a5fa9986dc120a53cf96c96a8b3b20b7d986bb4c11aefb009c4ac4af88c5b8aadd8ecc0a535c10c0f42109f86babf1ad8319c20c617909d8bbbcfa508ba9f700038eaaa34dac606d8300da914a730094d907048927a73f27d82e883535ab7c0f,
  0x1036bed00010e10642e8332d49b89d0872aa71ad831864ae78d910f01a97ca909680a53cf1a7a0aa09b6882c430039420020c798ddc15c14c079e49a48a58bdaa983200ab41c5f9741787fe06a95480406d83017782fba3a38bfaa61c13a60c05,
  0x1c11aefb00ab2af898b879ac7b87addc7091c91bb49c07997c6d2121ae17610606c03c9a20708367c38748fc9c798c9a89cf1aa829b598f9951a9b8f5bb9b1391c91bc329978702121ae10609e9a21ac835afcb41c5f974883070ac703710c913,
  0x197c8910004653c93c73bea92a419dda98a91ac60a20a007186b0a483715d20e0089a95232a9a7a9a752474c9a68d59c75c1a397c78e416f58327d1f7b6a8e396b8e2a558e1a828e08c3c71904af58fdaf3951a7b4af0e41ac83509f7feab38b2,
  0x1458ab73c7a923b63b49e32121ad8b81779d686b8f683b39996cb28965176837a58a6da6ca6b00047a4653c93c73bea92be132d2b3a98a9117a97186bc160e49251ac78b8efaff8703421aeac88031ada53ab687b33a361804b21abd9d4ab5a58,
  0x1bc2997ac2c6d2121ae106a5c9a21ad83d1d4a1a3487c4b0636ebd5c0dc71988901983c6f83bb4ec2aaf8a56ac7c46a9a9c3883458ab72b32121adc1700317783c81f31d767a5996aa10a26bac8b4c03ba3bfaa8cbb3c05adabb5a33b3a9d4000,
  0x17679b89b9c47a9e4cab688351ad83d97cc16ac888bab3c76ab2c32879b87bf58c9c64997be28a532d23e21210603c9a21ae83e830c1ac19bfaa60c13a5fa8bc18c129d4bde06c83617783cac8ab38f5b178f2aeeab2af8879ac7986afe8c9c70,
  0x1c1b0a584178110d02db4db4b3220beb063419d9bc948e78397a9319d8925a97a8f1767fcaa59279f98b2b72affb43883a981440a5c1b1ac8407631ad82baa5aa41ae83e8799149129d0b2a8b09978ed21317d1078329118a553523eabc00883f,
  0x1465c1c9e30a406ec1b177844388c039899b3bb38f1a178b186d8b086cc148b3a33ac28ec9649d4000496ac9aa83b62b38979d686b09f84312635731c8dfabeac41ac84009f3c79271ab4db4c23d7b178b145b06a8db8b0ab59c4891c0aa98144,
  0x1986b4eb56a90c37c1f71e465c1c30f897aac86b07084625db8ba55c0dc71901bc48fa986951bdfa90af8abd8b0ac288371e465aca30f27da71c1709e8457c4a9fc1e983b0636ebd5c0dc71901c6f843beb1ac7fdc1dc34c3cbefaf8a8f9c3870,
  0x10a40090718484c916e7a31790c048e37d2731f135731c96fa3645b06a95dc71901c21837a2a0708461778441ac7fd97c986c43c60c20b0fc37ab59e19d287788371e465c1ca980a4c1b27d847b393569b3bb3a17ada955a3306b7fe4c0a08845,
  0x1c69c2aaf8b87add9fdac2891c1faccc1c30f27c248acba25c1717684a830c1ac19bfaa60c13a5fa8bc18c129d4bde000c103c23be3bd3b6a41a43b6397186b06d8497a316f5831794ce1774d9a2aac21ac7fdc1dc34c40c5d986b858a527c13a,
  0x109e84c48927a73f17684a07184827d84732b2dc42e8331acacda94a938419e191b99713b04510783200883f21317dc799c48bec708da8bf8edae6c07a8eadba29abc53584b32f35e826bd6bd58e2a828e1aba8e0ae99049018fdc6f7feade849,
  0x11ac1ae84e7fe98bac707183723f469ac206d830a38ba3c240a13af5bdad3ad2ad1ad0acfc23c22a7fa0884c986ac8c78ac4c328a9c468ec883563465c103421aa17686b1ad84d3279048fd8df9518f5abe8eebf6870563acc4511ad1aa0a486b,
  0x19a898d98c8fbb31b45b6e1aa8298701ac9c60050a1851763aa41ad82bb939d227ca3c32d30e1af8507fcaa5aa41ae84e1ad84dab354b181b6617744d5621b224474524744c8b09c4c70aecc07bee8bd71f84f81897cb1cc60c3eac887071f342,
  0x1bcdb24b4a96d03d3369e9c259648b2ae44620788edab59d297d9e3c091ab17709f06b039323854379b24b4a96d32277931977097d3b49b11779c609f00506d853816b067fe8b2b01c37c1f30e2b39e0a1386b176852004a848d39a1a838d299f,
  0x1c32afa8bec708bf8b0bf571f84fab5c64a8eb088a58bd1ac85623d9b33803549b2b383187793238549eb34ca88c221f7b6aade85396b1768529b6b17bfeb43940b088834584512b3248acbaa31ab9c6a13c2627d8551ad246ad41ab55f320be8,
  0x148927a73f88327c0701778578ea1728e9aeb8e65232ab8e5bf198dbdd4bb3b74b93ae5ca2725be2465bc23b35aacfc23c2225b2b04bc27d855872c6aac7bfb9b6c16a5888b97c0a1851ab3986a9b91cab21af850a5a94032c2e100484bc78b0b,
  0x1aafc06859b45c27ae4883c10a439c69cec261ab85a004c638d3a838d2ba6ba5a7c9ecc6e27c857176858c1ac19bfaa60c13a5fa8bc18c129d4bdcc67c37c1fc10a431ab9c6070c2609f8597feade830898a9238eaaa34d2b38b809f9d6176858,
  0x1bdcc6cc40c5db64af790aac595e87a8bd75285c004c63a838e38d38d28d1aea8d08c39028fb9018fa56384c8dfabe951ac8ab3b45ab2ab5af89408ecb08870accab7c091ae1ad1aa9c6c2609e85b10494293d9aa8d38d298d9a199f98c8f94bb,
  0x143600075385d016a85c638d2a83ba5ba69eca7cc6e27c85717685838fad9ad8ad7ad6ad5ad3ad2ad1ad0acfc23c22a7fa0885b1ab85aac7c16ac888bab3ab291ca5a94032c2e000484bb0b986ac48bf8bec70afa71f84f1ac856ab58a9a1f924,
  0x1986bff97cb3daa69df9c19929bd89995ab1e3482f627c7954620788da91513e796947342881860924bdcc6cc40c5db64787ba885dc6609f861005c2b13b46623e85c145a0e85dbe503c86078bb27b670a4794a079fd3422ec1ada2d450a0203a,
  0x19d089b1aa829005851bc4af1861c3b986bff97cb3daa69df9c19bd89995ab1e27c79546207891513e796947342881860c79bf5787ba885dc6686301299f8d598c10b814107815a3fb3fa3e9b937c34d9b8872955c35a9e06b3898b3964b90c3b,
  0x12d49b89e44ca3e71068355cf27e
]

def certLeftp4 : ℕ := 0xc77c75c6bc42c3cc59c50c34ae9ae8c06c02c00aefae4bfcb17af0b45bf4b17b71bd9afeafeaeeb91bc3afebbebbdbbbb01b2ab9fb9db97af8b9eae4b98b96b17b71b84b56b77b71b6bb2ab21addb45b0fb1cb13b53b27b43af8b2db13b2aaeeb36b2aaddb22b21b01b18af8b12b10b0eb07b03afdaf6aeeae2adf8ee0058b39f4a88aceabba90883988924aca0099f5a6186d86b83a8dc8eda19a33923ab742e949a828dfaad883ac0abdab58f6a17aaaab99eba35a29ab48b12509689b79b381138a98da909c4a9c9e7a629a897c8718a5035a9d0d09e4a362011309aca9ca58a9b911a9686f8f1a403db8f59838ed01c9028fb1baa559e8a6e8b19d1884a7d8ec3780c67b19c71ca8b0a7292187b7c98f6a1f8b28ee201a44a639e791c30f8f2a4e351a2296b8b2a198ca9ef8fe9107a38ec0d0a578ca4cda0e0ac0a409b092989a4f8faa4da4ba498ee9ed9f3348a4ea4ca4a946a28a488ed8f091e9d48f09868ed25d36e8938ec3658b0a289fd8ec32e0763d226937aa33a26a0fa32a2ea2b18117fa268a9a212eb8efa1f8821cd8b1a148c658336e391a08a064519239c49fb9fa8d78d691c9689b69109c59768fb97b9cb8f194790d9c09109de0bf2e592302b9c32ca0bf8ed9d02893928f18ca8862c648f9ba9969b89709443eb9b638009b9ad9ab9a89817699a08f991c2d49888f38648798c997f0da8718ed97296e8b396a9669649633369248f48ef9549379259238fa9528f18ef94d8f49478ee9458b08ed9128ca93e87793693393092b9299268f38ef8b18878ed89391f91b8ef8b190b9059018ff8fa8f88f68f48f28f08ee8c58e78e18de8db8c98c589c8b08878a689e88e88c88888687687a86c3833815cb5bf5bd2454c64ba4b835a34e3541a945f24032a45383983417651782b4587ef24223e0048250630040a031335634c45103681c8188088074c34bb4b913e1430a42e63801073bd7fd7fc78f7f21ac7fb1e67f51d47f303c00078b48933a23e7f63aa7f51af0a53b91ae7f24d97f013e10630403838203827b00300401d2aa11b7de13e4c02100a035d3a14592470a11717d744e7d63997531767ce13e7d139e2273470a01ad14058537d5b97b24747c33db13232803c1ad03c1402e50b50033a673f3cc4c135535e7873823b94ab4a64a84a94aa4a716e2437b148030a1ad7ad3b07ac3a523275300017816e3852743dd3d403713c11b31f0053aa17a16e27d47b0717a123e7a036c3bf1ad1fd37a12731f2e643900014209f79d34d0fb0f02fb0452b316e07000a27636d79675371f1a31a71a54ca09e3f67911b162800044817b06f78727c78f0001767bb78b0a135e34c2483b73a51040ee4513be3560a43541dd72221238976913a2d403427d1af2931ac7863762b31ac10741d13f3ea10d06e1063c74bc4501090001300702522b116317706b17277c10c77977644d17577577475327d7737723190b211913a3e23c85c009e3ae0f91ab06d27a27445c45a45b00416310445801c0080160110030120112980a36284643427bb32c0344327671dd08e34b1d41ee0ab3653640f90ee00234723d2322274bd3c33b03a71a90a576000003d3be7657640e600676243029329248e7605b20a275f2693d212528925d25200b1361171163ec3e34c05c45c04bc09e4131f71ee21b1cb3933850b33720020710d539e0030070f60ea0e94b94b55b30a00a533f44708273c4702aa2a12914d844b01d0181430050b40aa0a90a837036706b48f11e1134dd4b11ab0e10e00df0de3f33cf3c63a142d4160a548c48a48b48d75675543471e0057543c934375375210b7517500a10e51102ed31214514374d00546c4694671321271060fb0f00e51103dc3d33b83af3a639d3c309f42341d40f40a4043fe3f844544945374c21115c1581562cf2a21b41987451b23270012fb07105504e0474312f52980120040180162a11912fa04c10d16d00844843543352413a13d43a13e30334c13e74746b46a03c0980963553791781700060cc38827e42842f44a27c1ad07027a73f00943b4734724717522cf2c600005d19e30a30b3513e738913c2123c71ad06b2793814417864362ec08708608508473717349906d44043f48948e78614103c19d34c34213b3120390007260047250052b112510e0074467ba1a872000131303a71705d00534814220f707
def certRightp4 : ℕ := 0xc65bb4c42c65c59bb4c51924abac084b9c03517b17b0f967bdcbb4b01447bb4b75a84bd0884b01afb5b3af8b74aecb48af0bb2ba0b9eb98b96b9fb9db99b978b2b8da0fb171808ed5a08cab5e8b0b2db13924b568edaeeaf8b278f5b45b44b2db37b0aae4b23968b1c92787194faeeb0f938b04afe907aef8a8ae08f086b9e8a61ab8a354b98efac7a1a97cac986ba38989a179ce071abd8dba8c86c8f5ac34315b395daba447a8eac18dda1fabba8b38598baa1a8897faa78f13509669d49f420f26998c8b1887aad9e59e49cfaa7a90a8e109aa34979e78fd3574c69ad1439d497ca8e3b4a91923a584c78b28f99091099038fc56796ba7ea748ef10a8b19f8a75593492246a6257f88403d91f03606a9498ed97ba4e59286da1f9cb9c59768f48ef90e2018b39249eba1fa2696a95f178a0f32aa588c507190b31c31b3193159f58fb984a4ea4ca4a946a48988a188f0a4da4ba498b027a8b08f39219b78f28b1a285c53898b08eda399868868ed909a354634c35c638aa349d48ec8df9fb0a42452419b68eda2254a9238c513c2738f01ad13a13f5904989638b11ab92488617a6289429a68a28729d49b49d091c8fd9868cd8f38b19c48c509e97232332d8b21098b142748e8c99c75d13958f291c8b052b27d9578a29b997b9454cc96423d4840089ac98d1a91079a18fa91b42e9898f48ed91291b5174988ef88791096f96c96b9679654ca35f9158b292406c9389268f48fc8f98f48f094e9248ef8718b19449438648cb93f91193706c93192c92a9279238f18718b088600a9208ca8f38ee7879069029008fb8f90a08f58f38f18ef8ed8e88e28df8dc8ca8a98b38b18938a789f88f88d06a88700241386d27424823d3db3b77453ae1321060fb3283137fd4652424514580a517917a7f01af45f13e24824000603945903c3af35506d30445331313e71f34354b3dc3d33b81ac7741763433820043c70090a527c0a423e17758a30f34931c13e7f00a527b3602483433b00a17657f23bd1b01af0711431ad4ba34e31f38e2fb2b300010610b41f4c100916e11b32a1714870a520d27b1ad00614171f27d4997961ad16f17627a0a15b23763a600005d1d434d2321401431065cb4c635a06b24707014200932009e0a127c5c41f711b7b244a4935bf2b12a72ab2ad2af2a91ad0091410000372b313b3b40a14b55b874d78f1ad17625238f5cb5c700135e35403913c3b92b31704533470a21717521434895c023e2795934c235603703b4531ad13e45a5854b84b434c44c00017809f27827a48c03d43a4480071361171163c76257bb3f844642f71e44a44043f0001af45017842f1ae1734874813835bf5b94ba4b471f4bc58913e4855884bd35e59a2104cb32b42f2b34bd30e27d1772273aa1ae0180163934cb4340700344c03c77530040023270a45c131d5251ac0a452e10b10e00546471f0060714474490001791432a117132032a4ca5c43c73bf5bd4b82b309f00027620f20b20d10a21131b20b41e20c41c41800810910741944644542f08273c44a10771f00334d17148158435017558c48831931506a07138137d3772b25c05bd5b900376527c7501430001a91af37617647b71f00900727b2b039e0a42b138b5c74c23943883842b21a31a71a55d05ce3e23c73c83bf3be75059158d59d57e39538917348c06c00216f5b30a01ae1a71a51a33d33af3a639e0033612b546434223f31a31830f00971f41e41c00003d17517317116f48d4890021793893850712b10071a91a71a51a34cd4c14bd4ae3c83bc1ac27727327527927c10d10f00000831c0003601ad32c0044305170034ae4bd34235144943a23f13a14113f13d35b35734f34d3493433504c74c34bb4b94b54af4bc0033c33bf3b83b73b53b13ab0a37877535c000820d20f20b52f52132731b24624556303603945e45245044d71f03b31441810810b10741d31955545000052a21075321300700004500514514255734e14024324324123e17316f48548f17a17617416f4963923c66287bb2b327a0a127c17724624924524324100032632200414131c4545583565ce3934cb59b00027d0a100a59727f44975303b17517317116f47b0060d500217b06f1771790000052ed24535134800545500172530f10c41300000332331c1aa1b10001ac2af03803703c13d45514034c144008534

def expandp4 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 2148 then sym :: acc else
      let shift := 12 * (sym - 2148)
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

def fp5 (x : Fin 4 → Bool) : Bool := (64128 : ℕ).testBit (tableIndex x)

def rowsp5 : List ℕ := [0, 3, 5, 6, 7, 9, 10, 12, 15]

theorem rowBoundp5 : ∀ r ∈ rowsp5, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp5] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap5 : List (List ℕ) := enc2 4 4 (rowFun 4 fp5) rowsp5

def packedp5 : List ℕ := [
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

def certLeftp5 : ℕ := 0xbdfbddbd4bd1bcbbc9b84baabb0babb91a30b0db78b6eb74b6bb2ba4cb6db18b69b67b0db59b56a34b52b4bb47b46b18b3bb3ba40a6db31b2fa82b24b22a63b19a25b15a91b02afaaf9af2aecaeaa48a98adca34ad1ad0acfaceacdaccacba5aa4cac1a91ab5ab9ab8ab5ab2a5aa27a98a2ba91a25a90a29a7ea34a2aa46a63a44a57a4ca46a25a43a3aa38a33a2da2ba2983ca1b894a187ba9a383fa0ea2084da197e39b0a1683e84481c00084e840827a149f6a11a109438549ee8d60a089d9e39ee9c37ad8209099e58469939e28549ec9a398ba099e18e28e68543718ab9f79c379f75281f86684884335b85288484c32d77486b9e578e8518479f48e68e59e99d58aa9e29bf9e89e496d81c96b02b9e08568b78507d99c39db9d99d69d48e48b697f7de4642c994f81c8e57c689d98080b1dd0987219899a395296881a98b6b99817d92d40b432b11098b8a189e93c89c8942857da9809999951682b00900c700698b94296a72898097e97d91297b97f93c91284796793b08c3fd93a0553ee95a93e96c0022980c58ed71e9600988d68e695d95b70a95491293b8db95194d93c91c7c789825c8e589f89a84394393f93d85a89b93b89392393e8d791189393a84781f9238e98e700890370e0d00768447f98438473178808be84830b85585091184b70320830492189f89a84a8158448a76d692484e84d8a68993274191b584b2d790e8df89b91182084481887b00089280f8d19078578528e42c37f301d8f08ef8f98dc8da8d884881d8f77fd7c606a8b67c68e08588538d97c781a8d38a889e8993bd88f6ae4c07c684c8858838c82861cb1d53283120a08848868b584c8b08a089b89989389284a8017fe8858837fd87a8738778757db7e085b85785284f84d84b84984781e83d81f82d7e07e781e81a8168077fc7fe7fc7e17dc7c90a51ab70b2462b223f3e27b534646f23f2412432457877530071425177b223e09f5ca4c77a814271f00627a7703bf3bc06a62814503b79900078f7532c178c77a24903b0a17877451aa77e3b577c4137761a90270262801aa0fa3686b90ce0d96bc76a00706a1af0cc0cb0ca0c938f36b36135834f2f53ab0a378734617116f4890a53b80a36280000cd47217375b45234c17b0e41cb1dd1ab27d0042b14533bc3b83b53b10711b12b27bb27f17b06f7871ad14003c74b1b11c232e74274313b7456287441420275252430ef6287bb7871ad14209f0ef0093070d92580e447111a3e80c34497362b300800573a3507391041161021010f807173813c7530004181082f913a2102c901225801110b25303429633e0091437231c775338938272127c00527902b02610d21152448871e28b02f71d0a90220210202784054044061ad1791651076bd00730e2451f000009e07014223622222136b3644410a771371005709f70f2ed6d800408f1b17033e423e17731b41708c07117632707109f32300a4181b130430335330c0e600000523431741b6dd2fa37e36335b13c6fa0066e40a41c01bf1a21a13e317817405505e2ca17a08a30b30226a2610180a02280003480041af3021c01a62083552dc11c38300623e0a61c231b31321d3ed2b31ad14210e09f37c6ed00b44243f43d43e2183cb71e23e1aa0a400827c27b5c713d03c00847a3770a10b331c1861ba1a830d2fb23e0021c22f53713831f211c37935e34c3432c40fb06b05652b3851ad2736e431a21323435c3770f11121802bb2d624923e1062281fd38837f36c36d34a00334b0db3c43bf3b22b32f90710b30a032606a1d51a800a42041e41d41c41f6de32a06b0a73896df09d09c31a00238f37c0061761726dd0b137c6dc1710b709f32d3123851781726db00336c1060a41881702d53ff2b606404f0480fb1120f10e60d00db37835d35434234b09f3b93ab3a63a039a3943dc3c614d12f3e03ea0086d940b40840940a4071092ba2bb40240104905034e2c10583566d601201801625826100017916c0092a82b10010470403f73d23d13d00083df3cc3ca3c814214114052414200800504204313c6d41414007526d307a0790786ce1772790022fa3d817517306d3d73d616116900134224613b13f2c903934c1446c61412b603735131414403a2411782c23510036bd0040002712860f91105240060073dd2ca2a905d04134803a6ae13f23e6ad0490400582b22a93481423de3e178600869e
def certRightp5 : ℕ := 0xbd6bdebd5bd2bccb5a84ea92af3adea62b7aa85b79b75a1eb73b5ab6ea98b6cb6ab68a32b2bb3ba35b53b18b3ba33b3aa6aa37b18b109eab0eaf3b25b23b1aaeab18a2f893aeb99616aa82a5aaebad0a4cadda9132689ca48ac695394fab9ac9a80a73abc93aabaa5fab686eaa47c6a91844a92a5a8aaa83a7f84ea2589381ba32a58a46a47a44488000859a3482b8208187fc81aa187e306b82783ca1b937894a1fa04a1da1c83f83d820a0ea18849847a15a13a12a07a0f8537c681c1779bf9e298ba0917384990a9e69e496d9bf9e386681a7c69ee9c38f78ab8434c09098499ee35132780a9f09f79fd8b985488584e38f1798e68e50098509f78e286d86b9ea9d699389d8f09e99e59e084796c1099688558538b68498e49dc9da9d79d57c68ef89e98193335194e9a197d9a38f08a081e35a48631a7da84795384681c9814c27de84b55e35648e4c27de98997e8e597d91132298b9891b197824155434c36117898c98a7da3518a197f93c89c7fd98097e97d7d981a89a17323f84a45420b95b89f03596b96032d93f21000231b81b8c695e10b95a0bb89b9118dc95294e85a91193a89d31489e93d89981e5178db93e8d793c89991194093f93d93b91c84b7c784414293986c20c93623f4ae4647fc91a92d84a48806c31384958b85785289a84d1405bc3808f28ed91284b8437c68a935606c8938928a891238a27527784e55f7f991591289984481a84187c87a89386890b9088f08ef81e45503641e8aa8b75b38e58db8d97c78477537c681d45f85281a8e18598548da8d88d68d48aa8a089b3c38cf34889f84789288488609e32235435759306b48988388585184d0008a189c89a89484e84c7c688b88688480187b80286a17a7d37df85c8588530a084e84c84a84882083e82082e82a82781f81b81780880106a7fd41300035170b0001ad3c60093e171f1790a50093d640740840940a3d23df3e27b21420007a823e3831aa1aa3ca1761c032c3bf3b939477a3e03d127d75b16f3e045458506a3e03d21422773210001ac3b978775b0a500710b1094243e831d5c04bd30f3154132101ae1420071a91a71a51a34cd4bd4ba4b84b447a39a3943d74ae09e09d09c0033b939a3dc3ed4af00900609f06b34e3e13195915972b32b310645327c3bf3b23ab3a039a7423c67433e13d83d73d674414213c03934d3505960712b205700939478700042514d0094ba3dd3c63e13ed2b310a31b2424844b43144b803d32671f1751af1ad00007114003900013d3201a31a71a51a909f17704f3d073602601248104014303d41800541800400910743149972352510d2773e438f3851091b100000342642500471e14331a10b00342b10732010b1091074212432412450007135500040083cb3ca0092b171017331a1ad2a72ab2a90a55c02af17306b51713f14203d36134210831958834c71f2b31ad3892774846e41aa48f00213c48d27a27327d5894855bd4874b800213e5c658c2791744814c64bc00014003717407010e27b27927527371f1ad17613b13f45855816f48748531a31841c3435c53ea37c10a31958931c3153815bd03735a4c616e5cb17127d48c58c38478734823e17213c4893851752b22b12ab2a72a92ad10f0002ae1ad14203c1a800a2341ad0a403a5244c300348e59024534f34958b58524006c58d0715c45ca3774c75c75bf5b95b30394bd45f4547865242b300a17907138338b5bf5c74ba4c232034e35639438e35438837d5d05ca4c05c45b909e0a14b43c83c23bc38558542032331c48f31259258427c27b27727527327917606f00248d00017317116f48907039538217017817448048e38a17500616f17549248838917a17606b0a009f4c113d32324355f24103d45a45245135035734f34d3433494c34bb4b94af4b50033bf3b83b73b53b13ab0a362852a5177877530a45c003c24124324523f00455703924324145045235103745500014110910b10741941d00431c31924655155503645044c10d24914503b21075321300771f20f20d20b00023e10e13a13f14114203d00513f00023f17317116f47b00600a06a06d27f0060c300217b06f24124303834824800505545500135134855804245000100031823e14200924555835500030f10c6bc00300531c32352b0081aa1b103703945944c35503c13d00524403d13f13b14145144d34c1442b57bb00020e534

def expandp5 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 1987 then sym :: acc else
      let shift := 12 * (sym - 1987)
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

def fp3 (x : Fin 5 → Bool) : Bool := (4274831360 : ℕ).testBit (tableIndex x)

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

def fp2 (x : Fin 6 → Bool) : Bool := (18374347833311494144 : ℕ).testBit (tableIndex x)

def permp2 : Fin 6 → Fin 6 := ![0, 1, 2, 5, 3, 4]

def permutedp2 (x : Fin 6 → Bool) : Bool := fp2 (x ∘ permp2)

theorem depp2 : ∃ x : Fin 6 → Bool,
    permutedp2 (Function.update x (Fin.last 5) (!x (Fin.last 5))) ≠ permutedp2 x :=
  ⟨wordInput 14, by decide +kernel⟩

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
    ⟨wordInput 14, wordInput 0, by decide +kernel⟩
  have reduced := gate_elim 5 permutedp2 true 6
    depp2 nonconstant rotated
  rw [eqp2_true] at reduced
  have := lowerp3 6 reduced
  omega

def fp8 (x : Fin 4 → Bool) : Bool := (60544 : ℕ).testBit (tableIndex x)

def reorderp8 : Fin 4 → Fin 4 := ![1, 0, 2, 3]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem sameTablep8 : (fun x : Fin 4 → Bool => fp8 (x ∘ reorderp8)) = fp4 := by
  funext x
  revert x
  decide +kernel

theorem lowerp8 (s : ℕ) (h : HasCircuitSize 4 fp8 s) : 5 ≤ s := by
  have renamed := Rename.relabel_size reorderp8 fp8 s h
  rw [sameTablep8] at renamed
  exact lowerp4 s renamed

def fp9 (x : Fin 4 → Bool) : Bool := (64640 : ℕ).testBit (tableIndex x)

def reorderp9 : Fin 4 → Fin 4 := ![1, 0, 2, 3]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem sameTablep9 : (fun x : Fin 4 → Bool => fp9 (x ∘ reorderp9)) = fp5 := by
  funext x
  revert x
  decide +kernel

theorem lowerp9 (s : ℕ) (h : HasCircuitSize 4 fp9 s) : 5 ≤ s := by
  have renamed := Rename.relabel_size reorderp9 fp9 s h
  rw [sameTablep9] at renamed
  exact lowerp5 s renamed

def fp7 (x : Fin 5 → Bool) : Bool := (4277190656 : ℕ).testBit (tableIndex x)

def permp7 : Fin 5 → Fin 5 := ![4, 0, 1, 2, 3]

def permutedp7 (x : Fin 5 → Bool) : Bool := fp7 (x ∘ permp7)

theorem depp7 : ∃ x : Fin 5 → Bool,
    permutedp7 (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ permutedp7 x :=
  ⟨wordInput 12, by decide +kernel⟩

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
    · exact ⟨wordInput 7, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 7, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 4 permutedp7 s depp7 nonconstant rotated
  cases b
  · rw [eqp7_false] at reduced
    have := lowerp8 k reduced
    omega
  · rw [eqp7_true] at reduced
    have := lowerp9 k reduced
    omega

def fp6 (x : Fin 6 → Bool) : Bool := (18446461503247745024 : ℕ).testBit (tableIndex x)

def permp6 : Fin 6 → Fin 6 := ![5, 0, 1, 2, 3, 4]

def permutedp6 (x : Fin 6 → Bool) : Bool := fp6 (x ∘ permp6)

theorem depp6 : ∃ x : Fin 6 → Bool,
    permutedp6 (Function.update x (Fin.last 5) (!x (Fin.last 5))) ≠ permutedp6 x :=
  ⟨wordInput 24, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp6_false : (fun y : Fin 5 → Bool => permutedp6 (Fin.snoc y false)) = fp7 := by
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
  have := lowerp7 6 reduced
  omega

def fp1 (x : Fin 7 → Bool) : Bool := (340277174227005825349840408942403911680 : ℕ).testBit (tableIndex x)

def permp1 : Fin 7 → Fin 7 := ![0, 6, 1, 2, 3, 4, 5]

def permutedp1 (x : Fin 7 → Bool) : Bool := fp1 (x ∘ permp1)

theorem depp1 : ∃ x : Fin 7 → Bool,
    permutedp1 (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ permutedp1 x :=
  ⟨wordInput 28, by decide +kernel⟩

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
    · exact ⟨wordInput 30, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 28, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 6 permutedp1 s depp1 nonconstant rotated
  cases b
  · rw [eqp1_false] at reduced
    have := lowerp2 k reduced
    omega
  · rw [eqp1_true] at reduced
    have := lowerp6 k reduced
    omega

def witness : Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [9, 6]⟩, ⟨.and, [7, 10]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [5, 12]⟩, ⟨.or, [9, 13]⟩, ⟨.and, [6, 14]⟩, ⟨.or, [11, 15]⟩], 16⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fp1 10 := by
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [FanInTwo, witness]
  · decide +kernel
  · decide +kernel

end PEqualNP.Outside.V_meta_107630__k10

theorem PEqualNP.Outside.V_meta_107630__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277174227005825349840408942403911680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277174227005825349840408942403911680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_107630__k10.upper, PEqualNP.Outside.V_meta_107630__k10.lowerp1⟩
