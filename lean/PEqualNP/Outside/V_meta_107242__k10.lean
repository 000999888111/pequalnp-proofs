import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_107242__k10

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

def fp4 (x : Fin 4 → Bool) : Bool := (43136 : ℕ).testBit (tableIndex x)

def rowsp4 : List ℕ := [0, 3, 5, 7, 9, 11, 13, 14, 15]

theorem rowBoundp4 : ∀ r ∈ rowsp4, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp4] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap4 : List (List ℕ) := enc2 4 4 (rowFun 4 fp4) rowsp4

def packedp4 : List ℕ := [
  0x12a403c3fc13a8743fd87314340613f3ff141402872342871870049af4af3af24542bd86d00055835186c86b0396a200b2b53dd2af4462b14472ad4452ab4442a94432a744286a1ae4538690a52b26a015420a86815520f156211157000212867,
  0x12b356117eaf888087e00087f86c248af723e03a03c6b087b2d40392aa56518455016187834887787e40124287d40087c872af723e03c13f6ae87b2d387aaf687987834887787603b13e87403a4462a413b459af500034224423e86b875039446,
  0x188e00588d13d05d88c14346e13b45988b88a00088988800903d6c588703410903510b03610d03743129c00032d20eafb10e0096c288640a24340888524140714288407188313f0731410744652e7afa2e9d0187256936023e03c6b787b2cb039,
  0x1b0110d3f60096c28a3b00d0389d89c89bafe71f3e70004cdafd4c020eafb1ab6dc40724089a40823f40624740a87c88587203c89900189889789689500035934c877894053142005d0200031d14414089187b2b889045505188f000354351877,
  0x187687e13b6ddb058948998b387252987f35486c23eb038a703c6de8a6027b028a542827942527242cb018a33281878b28b18b08af8ae8ad8ac8abb0487e4580558a900052987f35486c8a8b038778a713b6dd8a6027b028a542827942527242c,
  0x11e02751e12771e22791e327d1e700036132d27e59c6e7297b0929600729a0005354310088ba034b0803510b03610d03700010e8b846e8b78720098b68a6027b028a542827942527242cb018a33281878b28b18ad8ac8ab8aab07b068b588f8b4,
  0x127424717813b0706ec0028ca8c95951c75881ac00038d3808c88c74171748c641417141216f4118c117741b8691780708c58c407817307a171079b0c8c38c2b0b8bf5991cf17541817741c1794215841a28698be8bd27cb0a2756e81e58bc273,
  0x186937634227d1796ef8db423277422b141786ed8cf2756e8000b13b1227ab0a27c6ee8c607a8da8d9b0c1714608d81774638c10706ecb0eb0d3768cb274b0a1786ed0068d78d6b118d38d2b1017541a17741e5901bfb0f8c7d048c5b0eb0d8cb,
  0x16f20068eab151770a98d78e88e74903208e60716f02731bc1796ef8ca8e58e48e38e28e15851a75911c227c6ee8c18e0000b13b128df86c342324b0a27a6f14601708de46216f45f17746317346100027a8dd2742728dc0716f007eb0c070425,
  0x10a01734618d848c3190708f833159a1dc8e58c25891ae1794245991d227a6f18f7532151b1814852d27b3251815612cc45c05c8aa8f587a8c189e8e03212708f48f38f28f18f08efb1703b2a38ee8a9b163928cdb128df86c34220c8ec8eb13b,
  0x117107917b08000091ab24919151211152b239189178aab07b062414038b546206d88fb226f2916915914913912911d085c837190d90c90b90a909b20906b1f37587cb1e8b38f0b174c5106904d0790190035c358b1c8fdd061ad6f3006d05177,
  0x192c8d80708f86fa8ca8e592b8e28e192a87292992892135c3588ff9273282b01ac17a06e1786fbd0a925b27d099220005983913889213288dc06d6fa0d51a49200f81a70e11a30f54b534b91f91e000b2591c1ac1aa91b07b1748c407817307a,
  0x18b3b3995195014294f94e94d2d48aa94c87a8ee8a994b35d94a8ec87713b6fe42507131994948d0a2279423b38277422275421b141786fbd59941940b322b1226b3193d93cd0f93791b1ad6f38f5d0ed4b8df86cd4a35c6fc46192d1770c5d05,
  0x146206d88fd4e3549278fdb3fd061417018c60951770aad054893118d80708f86fad4d8c2d1292b94292a955b3d2b1231915b31b3cd0f93791b872902b3b35c35935435094a32595292eb3a06e1ac7002d494c8aab07b068b588fb226fe87eb05,
  0x1b43b0e95c35031c24791a13b07006b7030851766f54802feb0c0008bd3141780717022de913b4290b8f795b95a09f3758a19049591ac7009588b18ab3586fc34d2b094d8aa95755516b8f5b07b41b4089e8b38f48f18f08efb17b062414038b5,
  0x1b4934d2b08aa55516b87a8eeb4896870194d8f58f4b41b47b1e8f18f08efb17d4e951d4a178705006d1448d967966965964703b0b8698be96392135031c24717813b0701767044f216e8c641627600a27b1b727d1b9962b459608c5b4495f95e,
  0x10a2279423b38277422275421b1417870594d8f5b2ed4b354d4a34870600297206b324971970176704071702b4a91491190e90f9105c035f90d90c909906907908b1f3754bd0f04c996f70096e96d8f731d26895a96c8a19599588b18ab3586fc,
  0x15b21f23762f5b24b549849839779829810b598049532c1a30f5b3db53975b52b51b4c36797fb5097c97bb4f38831986a48d0a2d133bc35432d3202b323e1aa97897703c1797079760f59401ad111b4e97593cb4db4c367b4b31907042594948d,
  0x1d1599097098f869b58349328b5798d98c0db98b4b534b000b25349b570a170b97434309f3885b21f25d12493762f539533e47b07c98a1769897078c1d1393298535432d32098823e1aa978987071709006d058d8173095489311b56b55b4c343,
  0x1946b33b5fb32b31b3cd0f872b583492b391c1ac99cb5e17870f133b18134213135000afb99a2d48aa94c8908ee45805599988eb5d94b996354328144b1b8771ad70d9950db1a30d44b534a5b81fd37c2fbb5c324994b3db5394993cb30b5bb5a,
  0x18eb1ac713006b158d7b278d3b61b100008cd9633288dc8c859171221c3546ff3491fb35c231b395cd5c45b895014294f94e2b1711423b0f27d425275421b148cfb388692760701797100069259618d78d54812f995eb61b6099492a90e2b11fb,
  0x18d7b278d3b61b10b67910b65948b4c366000591b6b9a5b3a8c84c17171d28bc96000032827e27c2789a4b6a70c17670f3487069a3b697115917121797108c7b37948b35d10b68b3db67b66b52b658f59379368f1b0b91bd4f9a0b63b6299e99d,
  0x148408c92db15b278e7922b6f910997915948b30b6a937b6e0a13669a99a88f53547188f1b2ed17b6d1ac713d4f9a0b63b6299e99d8eb27671b4222767108690709a770db529378f50a170b8738f13487068b3d4f9a08fdb6cd06354718006b15,
  0x19109169489399379b10a13660372c29aa9a835471855d1799b027b1ae5911beb711ac7135951c717341617541917741d5881ac27671b3212708f4b70d178f38ef1799afd50d4a07071c0018970372d49ae94c9ad8ee9ac9ab999380303141538,
  0x19b500310971f6b75681963610c79b092c2af22f94193a93d8729343c532d9a527a23e1aa1799b407103c09f71e2f5911909b1f3885d124939533e98a47b07c0003c99a09880a497717771d9685379b39b2af28d69ae8e79ad8e69ab8ca3806eb,
  0x189913f3ff13d3fd87203c9be1968b023f191241d1800032d2489bc2fe48108790e9bb9369ba906869b25b741790a17200fc98b91eb1f71eb381789b871d35470907071c3212708bab738f530f24cb41b729b78f38f14139b6d5023e91cb628fa,
  0x131816b55c2c25542b000035534d34924710e1080090377262d7b792a755116456418831525db7810888702ab779c100035c34924710e8770093297254462ae00b2ad4452ab4442a94432a74422b53dd2b34482b14479c00a49bf402b223fc873,
  0x148c3194843074802fed08b7bb7ab3e0086e68b094232d721241d189c95696b78999be35109a3610c735d0b503d47048931192c9368b8d0194049532c0709af8ce5354bd9019c895cb579c710e09f9c60239c59c410b01842527841d266320179,
  0x19ce91a9789cd9cc03935572a0069268e9925b279238e78e8922b6fb6a8c79cb92837c32827e27c2782728dc8c838072946f982b542b3b3a00907172800588313b06313f0651410664652e84612d6b797268a59ca3297253540a234c090348087,
  0x194c93693bd179389ca8b698c869b82b8124723eb3f10ed1a34972b96430906d31548909648c09f1748c653817153716f5368b49b3894af29ae9ad9ab9d13807294602d8910b6e955997b679489a9954b309d0d19b7f94cb7e9a8b7db7c37c9a5,
  0x1b8a8e2944b899d72b12263592cfb88b878968958725c95604c53b4952b86178b8503913f72c02810c8870254292818b15602cf10b02289642427713e0058b213b05588e9d54592c435572a9d14602d890e9b194603d6c59d4997b848a5b8393c,
  0x1b3b950b3f10eb919e088672e717d513512bd3542c445505188f14087072c56118032528142802596d9dd9dc9db10d01410b013b8e8a593fb8daf396b8739ca8b693bd1b86d5512aa0009cfb7c3489a59dab8c10e0a4b8b9d972d3048e690f8ca,
  0x1b96b4db3cb7db95950b3f8fc0a4b94730717d519e69e594045905645404f8725c14bdb6b9a591c9e99e898399d9e713d72f717d519e69e545905645404f9e49e39e2af513b45903c88272d34972b9bdb93b4eb92d179e18b6b4db3c8b8b0e902,
  0x13482a99ac8a93542c49159f29999ec916b9c936b9bb0bb7f9394bc9f19f08ceb9ab812ae246b3fb9998d03913c73440524487d40387c8b587224623e03c9ed05513a96805800086b94f9ec70f9d798c3592d29ebb98b97b2245913d72fb4eb41,
  0x19fcba1ba091490e9fb27d1e79fa94659d1e49f99d4b9f9f8b8398c9f73482a99f687913c734941b9e9ed9b19f49e103d73097a24772e8b89368b686ab0bb9db16b2bb812ae23eb3fd1a13e735729910b6e90fb369a9b359a89f39d4b8398cb88,
  0x18c5d1dba4b16b2bb812aeb3fd1a23e737006924ba29229fcb6fa0316f519b6ab6e9a99148c79a89fa90fa029f9947ba69f79f32446ae9b1a0103d2c0916b84a00ba5881915b2fba4872933b7c9a59ff24623e8dc13fb91ba31ad736006ba28ea,
  0x1a0d03c72213d3fd55816e23e737941b9e9f491597ab4eb92ba8b9693bb66ba48b6d07b3b2aeb3fd1a3287381789d52446ae9b103d2c89a327c7298e39a9459057389a0ca0ba0aa09a08a07a06a05a0499573624772e13e735915ba7b8dd0eb9d,
  0x139538032c3198c8a1900000926fa18a179188ee13a8743fd56718aaf5a0d55816e00324c8f0a16a15bae03ca148ed30f142a1323f739006924d14922badba1d089fb948b3592ba12d1227ca11a10a0f1279e5baca0ebabbaaba913a8703ffaf5,
  0x100526a9b1881baea158efa1623f73903d73bb395c45bc38d96334831c30f1aca1b13a109ba313e73c05d88aa1da1cb109dfb692069e634c2b6459056bb013c9680438739e28725bc9283481aca1ba1a0709e773b8f830306b336baf4990c4000,
  0x11ba9f892a2471802b120656072cb883502bb9479b1944bb288194293eba5a22895b395c94c53b4348324bb191c1ac1aa9d691aa20ba313f73d2bda1f95fb109dfb6920634c2b3554a1e2650088bb24c96d3542c42467334550519ec8b486f86d,
  0x18d38d2bb98d1915bb88d093abb79df000b58388355349952b8cb5e27d73f006d14d09b6f92b92a9debac9e503c00187ababbaab4873c13f73da24a19d59b5fbb6b31b3cd1e881bb4b7c9c832c32431c31930fa21bb3a1ba23ba31ac73e1b758c,
  0x1bbe0393547440028d09fb5901c159d1e427a6ec2756e89115b33414ae0d03422a154a15e27d73f910a19948b219a8b35a029f39d4b67bbdb883482a9b65936b0b9a78ee9ac8a9869bbcb3ba25bbb31930fb6c8ec98d03913b7400068d6bba8d7,
  0x1a2c8c19b09a7a2b9aa27b1c18e394b91d929928a2a355351bbb31c319a219ff1ada2786ba1a09fbc00395907453539ab9f338030434c2b38e6af89fb8805881af59d1e4a299f813c731bbf8afb054592c49d5b393b4395bbb319a21a28a278fc,
  0x18f28efa16869bbcb3ba252aebc5b8013e7470068d78d6bba8d48d3bc4b10590745bc39a835474403ba31a308edb25929a2fa2ebbb31c319a219ffa2899ca1ba1abbe039176746006bc2923b6f5991cf17141317541827400a8c7bc19f334c2b3,
  0x1009036748009a298af9e49d59eda37a36a35975bcb97c9ae3883159ad8e69ab06b33648c0a138073a4990c417674613b7409b103d6c523f739358a34a3396f73e9e1955b678b89dd320277325281bca30e253954ba4bc9b5b8b6d04d1fb6dbc6,
  0x1a3a0028c9a395881af58d1b79f8a19bc12471809f356072ca019b103d2db9d0bce73e32528146006513e747bca9dd30e2538efa158f2a1610888702ab779c13287380717289c69e193fb53bcdb73d218b6936bcc8c1d20d07b3ba25a3892eb91,
  0x19be8ae247195a0d24118403d2db8ab5682e6a3c8adbd787c9d0b9fb5dbd64cdafd4bd32c0371ad74c2e6b933601e69b094927b1e4962960bd5bd4bd3bd2b21b7bb7ab3e94bb25929a2f32ca219ffbd1a20bd01a374b006d14d09000388921bcf,
  0x18a6013b8ea40a3f5893044819659643364990c410901710d01994941c26599131973a99099217674b8c7b21b354b8a05a0499574c0367482af245bda7289c69e1941b67b68b3d8b8bd9d22b52d04b05b728b6b165d14cdbd8b3bb74b91a3d009,
  0x1b78be03148a7a48008959a47211143958a46529272bdf89ea4420b3edbdea43000a4232532031400810774f2b1af89ac88013a8706ae9bea0daf424718724118403d2db9d1a3cbdd8adbd7bdc58c30ebdb4890979709dd32928a9dc42c02a106,
  0x11a3a4f55199635491c9e9be38770374b47573edb083ee8a0a4d10b3f094b008a4e3f320a8683f420f3f52113f689e94b008a4d018be2b0926896c8a189ea4ca4b20b3f0a4a94bbe1008a4901410c8a601310f015000108106419753282bdf8f1,
  0x1873872246142a1a03713c759040999876a5088ea5abdca5995fbe4a5837da57a5675787534329e3552c223f17554b15d8af55d179a550009964813b095ca54a53a5224291c9e986ba518c803a03724775800586e88e876a50b5d3490db980b3d,
  0x1beab7e4c8a5ea5d8ed4813c6b58a54315be81b0be7be6bd075b1fdbeb9468e69438c294292b1ad9812d3af613c75913b48824775893ebeab4aaf9be9bcc5cc9f08ed4813c6b58a54315be81b0be7be6bd024275a733be52b634d2af45104a8b4,
  0x188c9409a77873d2a6088a0004bd3bc38535931d2b3bef9c786b98d9e7763becbeb9438e69428ca93e9d78e20004c54813b038dbeeb86b85bed45c1406c788b00035131d24414403d75fbecbeb9438e69428ca9d78e23592cb56117e24275ab87,
  0x131d315be8b578ec8fabbe1a3764008a6a211143a47a69529272a46bdfbdea68bf9a48bf892292bbacbaabf7d259e3a3db729e2a44a6771f3e3a66a5aa3f8e717674a923bf58e8d4d8e6d12b67a39942b9eb65b9ca659c9d24d239e5bf0891ba8,
  0x1768964302bffb8a9f30004853b4bfeb8534d7676b0a0da365586a2bcbb7975b894a5abdca40bfda59bd4bfca6f8d1a6ea58bed99ab21b5f916bb6a4ea47b35b3cb2fbb5d010092530072529bea16bfb4b8a05a4fbfa485481933a6b91d32ba54,
  0x1c0b9e49ed9b3a36af2bcbb7975b89434d767bce9767649bebaf97103d763d27bfda74a73a6fbeda6e949c0899a991c0707132c93fa3db53bb8a47c06936c05b51bb78cfb47baec04d26bc68f0a16c02c014940b34bca5dd5032920fc00be6177,
  0x1b7ab3ea241a2995769915b4ebcd93ab4da7abcc97fc11d23a78d28af98e19bfc0fc0e319a53a52a77c0da13a76a2676a0059b3af49d1a75bddbd7afa2b3a2c9b0998b719979c071e99634c32031927aa27be38771ad7699642f98bfc0c9949d4,
  0x18914817628e214104a359763a7b03c76a93fb87bcd93bb7ea7abcca73d2abf1a6fd2800325e8730092530072529bf8efa15a16c0fc0ec13be8d29a7606e13e76b0059b3af4876a75bddbdc8aabd40392aa8d1a2ca55a3a9b0b372af1f990eb7b,
  0x13e3a5a8e717674a923bf5d08490320948b359154817629168e6d1293dc16b7eb9ca39942d24d23a659c9bf09e5ba88918e29a7c15940a2b88c3597630004bd45c3bc38531d2b3bef9c786b98d9e776c0069618d7a7c490320a658e69e5b468ca,
  0x127c178a7d1f99462ae451943a36942c1c9d78aa3596c803d76c897896c1b76bb4ebcdb4da7abccd2abf1a78d28881c1a8e1c0fc0e31d319c1920fd29a7606e27d76d004a4810774fbf892292bbacbaabf7a4d9e3a49a3dc189e2d2b3240a971f,
  0x1a2e86ba1a03777187b2b1897a2c9ac8ee94bc1e8ec87713b7702f95841a6a7f8bcc1d962bba9608d495fbc495dbd38c7d4da63d1297a942b9bb67b68b3d8c57873d2d22b52bb4b953152b327cb57c0da13bbe1ac76f2262b04529d78725c94c5,
  0x1c0fa5431d319c1920fd29a7606e34c7730068d7bba8d4bc48d1c22c21ba0c0b5841a69e49f89eda36bcbb79771998b71bce76f13b770894915a7dbb8b30d1b97fc11c20b4faf99be9c0c1f320c132b327c1aed29bbe772051bdd8b49d1bd7000,
  0x1a47936d288c1d2cc04d269bfbc64139b6c25388921329a5cc241427791f9946b33b4ec06c23bf3c20b4f1ad4409c031592e09f2af77800a962960bd400095c27e8cb9a406b775452b8f9e589114104aa7b03c77227d76da7ab3cb50a61bf0c1a,
  0x1779a73c09c3199ac07d2eb53910955b2193dc30b51948b3cb35d5abd9a47d28b0bd2f9bfa6da71bc6d12c2ea42a5cc241a377a3029d8c2d34c773a7ebfda73d27961c2ca6f95ec2ba6e8d199aa7aa3ac07d2eb67b68c05d0f177768b3cd52c27,
  0x176814377b998c3577abfda73d27c3199aa72c34c33b32b31b5f93dc30d22c32d53a47bd9d28c04d268c1d2c9bfbc6a16c2ea4220fc2427d77c75f8738858b787235131d14377b0b349532c9828c38d0a399dfa659e635175f4590598858b7142,
  0x127400a27741927941a8cf86927ca84070a830e11a69950e61a30df00034d1b0b86a824f58ee13a96853613f51913d4fda7e27a775b45c3a95e8738d2c39b39c3827e27c27217ac1206b77d006a2d961c2cc3795ec2b8d1bffb8a9f334c773c36,
  0x1558173a559b29b0a83c3cbc2a781ac4529235893042b1206381a87a86a85773d27c04bfda73c312af77899a8e6c0706b77da3d915ba7b5f9f5c3bbc9b3c177768d5a936a47d2827d77cd19bae9bfbc6a16d26b6dc2ea42a7799e98d142781418,
  0x1785781c36768c3d32427ca7d27d77cc3199ac07d2eb53c3fc30d22c32d53bd9a47d288f2c3eaff9bfa6d000c2520fc2432978306188a8b7872359325c3d2a88a98aa9990392aa8763490db4b534a5b81fd03d75fbeba0d13f51a141537480082,
  0x18eb06b787006bbabc2bc4c37c480008cda89bcf8c8a88c47304b8ac46c45876be5763a1d594320a41bdb9498e634970c99107133e98a06b3248bab5f916d31b73b3cb2fc43c42b5aaf9b72c418f19704910a9c02c01d4ec4031dc00be6003177,
  0x1933b7cc402b39ff1adb3abbe13f78974a910b36b7a4b4a4f3bc3b038098491aa8a1a37886ada24c4c1ad0e5894a40c4bc4aa88bda32ca1c9c6b43941955b31b3286700926590f93d954c49b5bb30b44d209be8f49478efb164b9d16b749b4be6,
  0x1bb0c4c13f78934c0e5bce976788bc2923b5c7878c5a7a9c6b5f93eb3294186790fb3c938b3093d936c50b44d208f09be947b0ec4fb7cc4ec40b579b4be68eb4b978a73624718056072cc4d93f97b9791ab1049d0c06a8b939c238819be896872,
  0x1b797719b3af69f6bb0c4c894c3c9d098034d77f1a30df4b978aa7a9c6b5fb31c292af22f915867b3cb2fc43c42c50d17b728f023fa148cec4fb7cc4ec40b579b4be600303c78b0ba9fca8c9148ea9fa8e89f990e9f79469b19d40372af9f6c0b,
  0x1be600314278d70f9d798c3592d29ebb98b97b2248824716b5541678f413d72f23e730b4e8a4c41b4db3cb41b96a45a448ef8f1b78b16b6b9d3314b57a1b99eb9413e78c006d329fcba08e627d1cc8ca5951c99149f89fa2471879f95642d89f7,
  0x1a718bad2eb53b5fc05b30b66c55b73d5aa158f0b0bc1ad03d2852413dc54532151000c25c2420f78e70f1ad1279eba0ea2246407313e78c03c78bc367853152569c699ad31955867c53c52c30c42b3cb0bb72c4142dc51c4fb7cc4ec4031db57,
  0x1bd3d59a24915b4ebb8b92b6dd04bb5d34b16d3391ca2713ea239ea1ac790554c59a0ec5887259d32d17816f03d14378f0c592c9828c38d09109fb948a12d519e6a0e35175f459059c588858b714278d3212718f7c5731c269c56286a6d329783,
  0x132d14403da9170f1ad1279eba0ea2246407313e791936b0b1799af8cea90d33b57a239ea17679200514307613b07188388c4652ed88ab9f9d01ac790873938b0ea90d3391ca27a239ea13e7912ed3601e6ba9c4abf714378fc1db45bd58d4c5b,
  0x1a94a93a5dc5fb9537cb3fa9299eb9400813e795086a7248176232870c3592d29ebb98b97ba79409498b4b2eb9693bb7e93c990c5eb59c5db7db95b3f177c5cb948a745479400514307613b07188313f07388c4652ed88ab9f9d00004cd4c54bd,
  0x107313e79594193d9f497a949b70b5a990c5eb59000c5fb9537cb3f17799eb940081427968bb2688a3a96a67a7c8e78e6a39a659e5454794bc3945942a9196c8a29f58a19f48ba94920f78e97ab7393fb68b92990d15b9bb96c18c60c534c8a95,
  0x12b08aa8909ec99994b35434d318c668fb877c652c84590599a3a67c648e78e69fba12a0ec58142796949990b591767928c7d59a918bab7393fb87940b2eb96b6db7293bb7e93cb16a97b7c9c891cc63c62c610028bf9fb994a129eba0ea22464,
  0x179a6aebbf8af9d5c4d896c65876c6a88ea5abdc9a3a59bd4a998d1320274a58a6f91090ea6e94894699a9459439368c0af9c69c689b7bf68a2942b1648d4813bc3b095c359c6727d8dd27427221191ca989c710998d9b51ac79948824716b554,
  0x1c6fc0b13c79888e35579b8d1bffc3c947c6e9f39d894b48d481bd8b3b318a52b6cbe3be6bc034d79c9733149489df9a800048d3bcbfe09f06b35579ba9a32f9fa8d159a1de9f98c99f790f9b1b8a898c46c6d000497c6c359a52d3509fbc013f,
  0x1be303c34879f96431406d315bc39a89df3546de34d79c13f79ac71bce799bedb32b31b5f9499368a2b5ad36b30d1bc68a4d971c0848c0a1990d15d07b3bc73c67272211bc5c729b517779e9642f98bfc0cc6f000481a9ba70b85c711fdc702f9,
  0x1c75a23c743487a3798c6aa37d373165901c19f8c76a9d79f876af9c69c68a4dc3cb165299963bc3b0359348321c67a21c75a23c7413e7a274a389a0ca0ba0aa09a08a07a06a05a4fb2598491aa8a1a37a1969771a50afa2aa881c15000551a2e,
  0x1899b2ec77b7f93fb8db16529afd4bda9f91dc73c67a3892e91a10998d9b506d7a40baa8c9fca0391427d1b1bc29fa5893049239f990f9f79479b1a82898a01c6d13e7a2a639bfb4f0a534f86ac77bea4b50dab16529996a9f3b0359c73c67a21,
  0x178ed288ef8f0d19c1ab6daff9c0c7b99e98d3297a5c7a4592c3c798aaa370392e097589491397c9aeaa23883169adaa15901bf9abaa0b0f3803034960b927741648408cb42bbd92d9b0a83b4627b1a627d1a88e48e8bf5c0cc787a39d0c357a1,
  0x17a6c47786b8ac4613e79fa559b027b1a65851a7c711ac799960962aa5c7e8d5c3a961a1da41a1fb43c3995e95fc4ac7d7a417779e3192632af778320274a74a6fc7c8a2a6e8a199a899a72c53c61c33bb6b31b5f9f5c3bbc9b66c32d5393620f,
  0x134c7a829c00871f8b8894876b9dc689d0997b16afd3c9d0c34c92792fc7f99d8eb1ad7a7c47786b8ac46c45876a1da41c4a07132c9249c6a1cb43b4e867940b5691594193bc68b5bb44d20c4193cb5593a93dd4b94a32531c272b57be68eb06b,
  0x1d4e94a31cb57be6a9c00327d7a9886c81a35a3cc1c8aa897c1b6ffc809a3bdcc6458c30ebdb9104890979709481767a19451a29957a7c68c618bad31bcdb7320d13cc41936938c05b30bcc8c1bc8b725252699a7a15d4b94a31cbefbe6a9c003,
  0x18f0d4ec8332531cbc5c720033487ab006c829fd9fc9149fa9f99f7c4da03c6dc45876bce9a2206bc2923bc1a7da829c6bcdd31867c50bccb2fc43c42c77b72c688f0d4e34832b27c91cc63a8a8eb34d7aac473045bdaa7aa6a857a893fc06c55,
  0x12d8af69149fa9f99f7b7977199893c97d97aba88739b39e39a7a2ba3b9f6bb0879000903a2ac83bb11ada27a20bc013d7ac00a990d151767a11a29959816adc4c89434d7aaa7d27d7a9b5c7a6c68c6194093ec298c5c50c49c52c30936d199a7,
  0x19d0b8398c3487ab32427b2af22f8f731d268c5628652c148c68c618f23297a553014d95a96c21091978ec53c33b67c3fc30d22936d5a8c59bfd28d199a7aff8f09c0c7b99e98d7ad006c849619fca7cba08e627d1baa3958d1b79f8247187564,
  0x1261a68c86a66bf8a963240a9c378d2bb9c48bc1d03bf69f39d894b3b4c38a52d35177c8500834d7af33e98a982b54a8f2b3b3aaa80069fd9269fc9238e616f519a0306b77d91427d1b19faa889f990f9f79479b19f3898a01c6dc4513d7ac997,
  0x1aa9bc00080037b4001aad0396a200035186c86b877c8787b2cb0392b3561180a2c00035934c3243198772477b21fdc702fbc6f000a9ba70a8a3497b10a9c57c54aacaabaaaa96bb9000a2f212afb17700306b7b0008a47aab959a46aaa958c56,
  0x1aafa0d89487ec87881bf6d03c8994b87faae248888ab09b53487b67719b3a75afa2b3878aaebe3877aaf260a683197b29dbc5710b3f2c54a6caacaabaaaa172466b0a0dc873497b1b5c7b0c88b72bf694b3b0a2f87faae329a52248a2817786b,
  0x1b097b4bf8a96bc48d1c22a3f94648179dc6fc8c3487b634d7afbe57938bab73915997ba79d0955998b928c0bc8d2fa4dbb5d1bb16a97a6b91dbef177ab0c621ad7b779fa5531425751c13220c008aaba6aaaaa69c56261c8bc86a17c8a8b0a35,
  0x14197b9c8ca3fa1da96bdc4812f9a1c95e95fbe4881bc7d389be8bfb39391c9034c27d177ab08c89b55857ba7b020d132c8fbdf000a2f31421220a17706b8a74197b949d13a87449e94b246144b9910b7b888449d13d49ec76a1e75410ac8ec8d,
  0x1c6448d9679669659647bba5a5857bad1fd3823fa148ed8cd96392134c27d177ab08c800803c7bf272b00a6a20d132a69c8fbdfbdec8b000320c9221220a8a71077be7b6d39a1cbd494bc3886c27d248888ab09b506b7bb7b8c76a1e75410ac8e,
  0x17c013d04814104aa7b03c7bf94193d9f497a86abc7d38a2bb394c53b08cd963921beeb86a92c8500834c7c10028bfa39994a659eb9e5a22ba500038537c27d0709e713f7c07b813f6ae247c81c8788ea1f58c30e48909731d754c937be9a3d2b,
  0x1c56261a68c86a96bf8a66c5bc37c489d834c7c1389a0ca0ba0aa09a08a07a06a05a049957b7b31bea915955939be9c55c91d2c93a954b0ea90902b3bbef177108c621427c2004a491077bea96d2ba7cbadba19fba65a129e5a0ebabba913a870,
  0x1b2fc6e87395493a8724cdd332b3bb3c969e77c40594582c89a3a67c648e79108e69489fb945a12942a0ea91c588b71427c28ba940c95949b7393cbe99369918cfb96b7299398fc94b16a97b7c9c8b57108c621777c3008a6aa47aaba69a46aaa,
  0x191cbd1c8506b9b51ac7c68877bea49c983191af3211c131c1b7c9195fd0327a77594b59058858495c27e9a410806b00827c7c54529dec599e5a0ebabba9bf714378fa7ec97b11c5bbd59108d1b7b9e306d7a1b349e2942a24916c95a91940b4a,
  0x19f39d834c7b6c71a1fa1da4195fa1c95d94b4854813b4ab1a2f2b3248a2886bc8506b9b527d7c77b6a40d3927c7c5a99bc3945a88bc1944a24a5990ec99946a7ec3a943b45c3994295f95eb43b31b3db4ab2fb52b0595493ac68bb4b7ca9b9ff,
  0x113f51913d4fd27a77514153627d7c79d0997c9c7c6c2dc7e8d5c3a961c2bc9b95e915bb8c91b05bb5d34d03c68bb4b7ca9b9ff91cbd1c859b506b7c9009a0d8aea3c8ab8aa87e881c8987a94b44d35d889c9a888ab09b53487c8208947380302,
  0x110787713b7cb868132a6aaabc8fa69aaabdfc8bc863191afc9827a780a8ca889268c5c918c1d2c923c9e584c3831d27cc9d108a9c0083807ca00895920d132aab958c8faaabdfc98a59c0cc787c8418ab28a67b82474f58a999931c1b73241c9,
  0x1a029b1aadca1ba6ca0ab7a2913c8847cbc76a1e260a6c20e868132c8faabaaaa798a497aa35a4586aaafc8bc68d01c9fa2ba4487290338d35daae31d3142b327bab6c9d13ea8a9b51077cc2b2b79ab517124487d47a9ac94baaec9aab420f142,
  0x1b44899d36c60c91b165843c6901ca28892ae27cd35c9daa9c7431d7cf7ccc98b395843c638d35daae31d2b3ab6c9d13e107a8a9b527b7ce7b89eda36c68873318754b3955431d13e9b510b7cd0069fe8e99fc8e79149109fa9489f99a835e2e0,
  0x1bb127c2749a6c9da20a9c87727a7d0c7a4592c4ca3b792d494ca3732928397553114b91397c20c008aa2388316aaba6aaa15901bfaaaa69aa0b0f8a44960b927741600526192dc8aa839b027b7cea681068a67cdc8c9ae9ad9ab3807ca8e4936,
  0x13152568a199a20d13c20f13d525269c5626a8c189fc9f9dcc9ea9f385a2ebb127c274248ab49a6c9d86ba51a9c8770081077d32c4458c7aca3000ab8be30397d241627600a8e3c64bc39a8a029b1aad96dbbd9b092da83b448c5c9e3bc351321,
  0x124318c5672e0d3a9b1aa0aadca5c3ed3896dc9ea9f385a2ebb127c2748a89a6c9dbe3aa9a9c8770082477d7006d3200017aca6ca587d184247c818ada3cafa7d2a37d37316d3aaa04960b992d961a7c58d1b75901c127a7d03207be31925fc7c,
  0x1d3aaa0ca592527d1a88e48e8bf5c0c936ca9af98999be9d4b16a9f91dca2889ca8c6b91aaa9c743497da87d184247c818ada3c000a2e31c248ab40377d92a7551162afa2e056618c00035e3498772437d828d95a8a48a1a18ca7a4ac937d3918,
  0x1b5c7c9899be57c41777c31097ad8c5aa88bac91a3d9c6941bb6b31bcdc05d54936d5ab739bfd28d04bc8d2f9c0c7ba767dc06d14087006cca386e86d00035e34886b13caba7d724687d18b24518d13f06c5672e0ca3b797d931d7cf8ea2437d8,
  0x125f8a3c7cb00a4ba4ac9374fcaba37d376ec2754139b2a83a7831816b8b1b49b4896804a4502af5542b03281879ec8b08ae13f05ea0d8ad8ab45c2caa3ccaad3aaa0ca5bc227d1b1923a88381a87a86a857b687687e3497dab71997b84c357a1,
  0x1abd3507e2274cab458c7ac79b42a7400052942fab8247be30370057e171427d1d495d91590d4c99812d494c0003c5abe2789a49ceabd0373287e075310901cb8e42126f0087dd000a42be1cac7de752abcc18a4910dabba42be1cac0087dd8bb,
  0x17e623390d39132590492b0003c5bfeabd35c7e5004b779c10087e38a094b559ab8329cadb991080371067e48bb25f0057e1c7cb00318754ca7a4aabfd03a17c9194b559ab8cadb991081060370087e321238530a5c035fa654bd0f00003b9bfe,
  0x1b1813952025f3187be31525699aa47cafcae28a42c02a005273affbde94b3c1c0e2b327b9ceabd8771077e7d3c28a42c02a1067deb498b28a98acc8a9999ecaaf87635c7e5a1788ea3caff3507e20009ef3b98ffac02b39cebe3abd87703727d,
  0x11417eba17145a308ed55937cac031827c27bbbfca68fc06bac31067ec54c174ac253717353887227c27bbbfca606b1417eb1b795f9555c035f31d1734bd0f096e0003b92b327b9ceabd0375587ea7b29d04c43715c922838d31c5951c9c57c54,
  0x17ea17741f8bc27d7e63287e08c5b44af9cb2c5fa6bd3d8dd274ac516e8fcac406bac32477ee008a47a6aaaba46a69aaaa4e8a400926f0052619dca681067ec89ea17a4cb3955937cac027c27bbbfca68fc06bac33187ed00586fcb0a553147de,
  0x1392b1235eb1cab4cb30a1ac313d7f006b13c731c794592c3ca1ba6000ab8be3037ac726fa150087521087e41077e73211c1a9948c09fa8c8d596b8d296a91587990d9e49269049b3c3735d7b5a755881af554a1e7ed3502ba8911417eba17558,
  0x187191297216f0b78c1b9690a8af8b2b1655c497902cb6d3dcb3cb52477f231948d0a0982b543883209849839777f17ee2751d82771d92791dacb48d1c360bb0a534f918bf18b0bf0ac7917ba8b058e097216f0b74b50daa299f6869bfa3c5a6b,
  0x12427f52568a499aa189b7cb7c183147dda49c9194b32a329be11060087f4040a509995501619ed2408867f28ac458aa37f0875871ac7911912b0590990a869bfa902cb6d3d2421ada1bcb513e7f31d92767ee2751d82791dacb48d10717f1875,
  0x13211c13287e0a9948c09fa175587ea27aac91d82791daa8ca038d727d1cb8d4cb4a1c8c78d1bda9b80bb916c8a9185c83712466ae4c510624518dbb23592ca917c1ca22c6dc1b7f316f0b7871912d1990a8a0972869bfa902cb6d3d1ada1bcb5,
  0x12778f3abc9c29c39c19415d038ccbb3612e6b939e18b8d32bc7000cba3c93c5acb9218ffac02b39ce8dccb9cb8ac30097f740414087406bc7956618c9b313f049a75873af887235e34c142037aca8b9012b7741925d9c10087f43147de1077e7,
  0x13f0a4a000cba3c53b98cccbdac02b39ff247ab6a1b94fcb8ac300810b7f928d95a8a48a1a18ca7a4aabfa4891896b91796a8a0d389f687994bab8ac0cadcb903700813d7f87e227c4fd8d1cbca19bca8ef96e96d9dda1513c7314592c3bbd320,
  0x100371f1088a67f913d7f8a4d0097f7bda334d32875d40871d56912913d0ed36cc2d5590a90b1acaccd50cbfcb9cb5cbe00a8e48e58e327b7eaa59bfca9927d7e2aa5c2da7f8d196ecbc96dc8231d2688f7c567e195a96cb00d32873affca720b,
  0x1b4896853627d1d495d91590d90494d8d1cbcc82a74314258b0971fb78071334d32d40caad56913cc2d5590b98b95b8f009f7dcabc936ba8b40d3610dabbd5095091cb6210acc79b57fb7e227c5369578d18b4cbc86ec82a50a74a55a6f8f0a72,
  0x17e227c5368d1cbca19bca9415d038ccbb3612e641d019b93d329578b4cb0a5531425c4197539c58a59e19ca0087fb071334875d408718b8d56912913936cc2cbe8c1b47bc7d5590a90b1acaccd5024791cb62106cb510a7fc88616524116196a,
  0x19b78f01088a67fe8a0d3894b32a328cac0087ff28453014dc5628542c02c8a1a4a89fc9fa4b94b32800810b7fe14d5312848a18a4a4b00927720b3f042502200528542c02ca4a10a7fccab9eca37cbe873aff91e1acaccd50cbfcb9cb513c7fd,
  0x18e58e427d7e296e96da99bfca59c2dc998d116e7d6a3ac8232a2929dd87249642e4213b9cb12b39ff9ce8dc8fc0a1bd0009801753b8e8a59ca0087ff9189179f6cbeb4987913c7fd91390b98b9bbd4e9dabe7cb5106800151b18152b238a4a18,
  0x18039ecd19baec60869cba902acb921ab886cacecb3107cc813c8049647e2a58949c08ccac94cc916f8029578b4cb0a55d19b7f869cba3c5a6bd3d9cea1b94fcc831580353627d7e28d1a58a7f8723b937c3502b3ac5141cb816f8027ea8bc8e3,
  0x107dd2b47b2f1d09b6f91192b91590994990da61ccac9490497acc935d6ad41300c86ad1989fc6013c804869cba902acb921ab886cacecb3107cc816e8057e2c7d303949bafccac94cc916f8029578b49b3a75554a1ed3c801cab9dc42f02f315,
  0x191f90a98bb059bbd4ec00cb513e8074fd27d1d495d91590d8d1a58a7f16e8054c99816ad13c804875106800071334d40871914913910a379aeb219129368c0af990c90b90891e91f90790690a98bcc2869cccb6bccbbe7cb5247806d3c25330f,
  0x1a18ab9a4babfa483287ffb72a4ca3f8e820bad0abb8ed4613b992892134c32a318a52247242a28a92106cb806dac3008809d3c25341300c89e00725294b320c9230e1078087338b4bb286fcb0550161acf871912247806cc5913a379ae90b91e,
  0x1aca913d5693690bd55acd98bd049bbd4ec00cb580b8b900d10b00e10d00f41225300880910780830f07da678e747b2f1949a3f991992ccd74a8c78cfc3e8c58e08e8b164613b938db1234c32a318ace242a28a1bcc806d80a8f6152a47b23caf,
  0x19e313b06aa7b9e24622e303c87b80b9139ae9bb90b91f98baf9d4fb740a4ad203814280c00a991c94cc916f51927d1cbd4180a9118c79165c8371c8ac1cbda3349099182466ae9be4c510624518dbb23592ca917a22896460065a00c1b807cc6,
  0x15551708de55717355616f78fc59bd5bd317780d8c5aa89415d038c32a06ecbba0ec584622e38bab0b8b70096e0b0e5354313c93c1d422b31ad983ad214380e00ac94c59bd58d1972b5a971cca86939539236032b27207017780d874048141043,
  0x134c0e53591070086e68b032d721241d185696b7c68d018b8cd2361128bd65354cc4c84c44c14bc4b94b510e0a51ad81004113c7db86d03880c14380eacd90e90690f90791090891490c913cd198bb1f7dcd52cd0bd9d28b72873ccfc7b0a480f,
  0x19be87236035534d34910e10803800903c813005d024552bb88c45d2cd00035835086b03981209592dd0548930c49131eb5c2eeb2400038c3843778dc8c8176811005d0288c4552bb45d2cdb797268a59ca32972535d1123480da3540fb3510f1,
  0x110b0279ca42026e0398124282803290b38b63611e73511ba31d0983591cc3250aa4953270086e632d0c549933959d33a58d30d48930c59531f49131e8738b887253539439038c38938438137d27d17710e06d81472624687dd188aa5696b7bc8,
  0x135534d34986b03d8160329c59c441d266109030cd342f293000c7331910e00981573186f13f04944d2ae4592c94512b703c8133481a75842fc3541c259031748108534c1b058830548d0a032127831525d48508e319266a68bdebf98a510d01e,
  0x111439512a176811cda47338d1093760d13850f31ae9958104ca3854c937d4c036a4b434f1a9d574c53744bd362cd6cd54b83580a480fd5ab73b05b4fb7227fad6cd4c25ad36b79be87256936003c81773186f13f04944d2ae4592c94512b7000,
  0x100831481f03e1428164472a503c8173616e759d33898a9bc8ba00981534219e31808e3481a73200a032a0bb3541c230e07c57e2ef4843005842f848c31249632d59031334c1b047a2ee588301c7d81439211e37c0dc3800e7b694473880fd391,
  0x1c921ab0a182600d1088a600e10d00f41225330f0ce90ab1f3879f4a614cd1250a5471bf09e1ad386a8b87873df8a0c8971f3c6a44000320cac0098254709ba86903d179822008aaba6aa47aaaa69a46bdf41cad7ab27dda4e89ecdba42325be1,
  0x103d27c82970e51c256c88be031520a00382829c00881f89c89dcdec30c238b89378a00a1826000934b2b9853181ab8fa314827152b238a1a4ba47cafa18ab9abfa483287ff10dad8ac182510780830f0ce90aafecddcdca4491e90b94ba9f3aa,
  0x1adc90ece3ce2ce194693dc30d3bb4c34badb9363148271afada3584b90e3d5ace0cdfb0bbc7179822cdbc2503d31882b2d2a1da1cb60b989949ebb9700038d37c27d0709e714182a2109e589188c88aa7d2b04528738725c95c14c531d1ac178,
  0x19bf937adfae19f4bf3bf2ce6a65ae097acdf8c1b96cdc9e531882b179822000c2545527d1761409ea82e6e632d126009471cd50005354313c91abadf7d61770869259fcba1a39a659e589114182a27c829a91d45a74cb79c4be2b09828d25aa8,
  0x1ce8cdf86a8b87873df8a0c8971f3c6a44315828867be032531d21220aae2c8ecd3c8dce700032a314b0310800582f06814288406313f0654612dba41bdb13d0484950af9b2926961a7ca2da7b923a408e6a88a3991589dbb890f936bb5bb7947,
  0x187706b8337cdc8ca41ce995dc9bc7d831d45abf32a82fa40107011881bc7a88899a4da48c8da448729038cda8932931da521ab8dcb5e9b500531483208a16e7d69239fc000392380bcf06d8311398a1959a4752025f958a46318827adfbf4d2a,
  0x1adc90f89d91589bbb8ad989c947b30d349f5937adfce6ae1bc8b1ec18c68ae0b39d16a521abbcf99da26319834001aad87aca08a9ab799987687e9eda5aa36a35a59aafa7f894a7ea41ce98d5c97c1595dc9b8d2cea9cbc90c1e27d8a8bcf86b,
  0x1d349f5b4c34bcec8273198349becee82e9369bfcedd53ce6bf0d179a7d46cb2c2545527d1761400708367d69fc9258e800039237cbcf06d8358b9030cd3b02ce7425273cddafeaa2975aa197c39283138874ab5c833c0ccec832ceba40bf6a88,
  0x191f0009039019001abcef17a2466ae8af9d5c4d896c65c6a8769a3a5aa99a59aa5c7ec4b8d5c9795da1c8d2ceac7d8359149109fa8a29483200f94ca11b8a14c06dca749b7cb7a6a9c4521262be2cebd25adc90e89d91589bbb8ad989c946b30,
  0x1d39319834c4ac0ca6fadbae29b7a72bf68c5c9badcb43a7ad5889c915ae393bd3b9f5c42cf2cefadfd52c27ce0cf1d17c68d46cb2c25388109ae417683a0c7cf092c9bcce387cc0503d8229ba7533e58693c92b31ab09fae334bcec8263190e4,
  0x182b521262d45a74cb79c490ebe2946a6fadbae2a818c531481fd25c9baa8adc95dd58ce3915ae393bd3bc05c42cf2cefadfd52c27ce0cf1ca9af9d46cdbc2531806b83b836ba5c6588ec6a9a3a99aa5876a5aa59a7fc1db45ceab00a6a521262,
  0x183bcebbf6aa8adc89dcdece3ae393bc23c05936cf2cefcedd53ce6bf0b0bd46cdbc25cf57e113f06cc79b428b08aea0d8aba3ccaa35f1de9a3cb4a9997148c0a1c80d39a5aa59cf4c0899117683a3200f98a2389ae6ae56dc8a1899a6a9b7be5,
  0x1cd4c251764b583e1b1a8834c2b691645104a9398b4937d02143409adf88b24475fce6ae103c834a1f873cdcae0cf495fb39d1695c92131dae9ae89a41abbcf0a28c806b83d016b08030ce7cdd4cbae7a9a8351770868e8c0ccec81fa49be2b5c,
  0x1cf6ae1d5aae0ce687397acf1b0bad3cf5cdccb2c2517683f020425273b08030cd3afece7d3774acdd4cbae7a9a831b5c83dcebbf6a788c58c7adca88a7a90e915d5889c90fae3946d549f5947cf7cf6ae1d5aae0867ce0cdfcf589ec1827fad6,
  0x1a44be0b0310a00800531484104a8b4d02143409c15a7b88b24475f000aae31d14403d84096804ad02a7b88b03c834c3da40a1fa1dcf495fd41831d4532a82fa788c7a483150d94b583ecebc91adca888c5915d5889c90fa7aae3d549f5947cf7,
  0x13148419eda3610b7cda35aafa6f894be5840ae2c3da1fc91a1d95fa40bfca41cf4991adca1cbe4aa889c89dcdeae306d30390fcfbbb8947b9ed54cf7cf699398fbafae0cefce617683fcfac18cf5d5acf987c97acf1b0bc89cf8aeac8ea48c8d,
  0x15b81fd37c83334d8439bf93fb31b9c9409edbc9c232473e297fb50c28a41cf987caeab4f95d9bea60a2b9c095c319a521aac0d8c8ae409f8447869d8bc1a820003b4c38beeb868dcb5e34d843001aad87aca08a9ab7999c80a5aa59c0cadbc08,
  0x12ac2a827d2461aa9ee09eae434c8468173611289bccd5cfc87c9f4aebcd2a3b97aaea980a8b7873d21af0d11a9d570a33458e0cd60005b23aa3762ac2aa2a82a61b01aa0a58450098aea0d8aba3cb048a9999894c803490dbb84c350d44b534a,
  0x18179bc361128cfccd2cd5aeb9f40a4003cfdae187c7873dfa8b9f3bd65b23b43aa34d0a209e1ad847171ab7a3cacacaa913c80cd198b0a0aecada8452ab2012a71ff5bd2073813018e1a64a79a63bf1cf987cd285b31f19bea609c0376a2e2b3,
  0x184fada6a01ae453cf82b284e920d571af0f3cd64bd3620a48481ad8475b31f134c8463772eea412ad20d5c0213b242a922c5cc23495d09f844bf2ce8c109c0385351319a52246bd19ee8c8ae43918496f9a79c2895bd28ccf1ac1aa09e0a4848,
  0x1d49a8f2b391ca27b9103d8520c792c17870807085006b84fc0c943cf0b568c1a60b55869569d49929c1ea521a31769789cd03c8518f87a1b0b9a7869901a9b1a399b06a07085032c9ba1788338d2d489be8c1a60869391c90c1e27d9b403c06b,
  0x11760a49778558179bc03d85287c7533e53610c792c9ba1788539f5aedcfe97baeab4f86a869d4992932d2b327a1a3176b9127c8541c7276775d417a18c5b56a7ab55d04869d4992932d2b38cb1a3176b911788537c407198982217bcd48cea97,
  0x1b50a61b0baeab4fcf81ac85785134d843cda855cf003d8529bc87ca6027c854942941b32b87b5fb9eb30d3493791bcfc31826497baed27b3e41773e3cffaebcfec11d232b284ecfdc1017bcd4a801ac0a48560c792c178708000a6ba25361984,
  0x113b06a4622e39e39e2a3791391ecd1b1f387cbb03c817a6497a873a8b0a5858bd65693c93bcccbaee99f0a2360859128cf0cd2a3bcd50005693c91ad0a585881138d1093850f3cda4733760d14c53744bd3621ae920d57cd60a4856aed1773e3,
  0x10003c6901900246b6c97898709e85d2dea00ca12446ae13e85bacacaa9ed9bed48872ab886c24614203c13c85c16196aacf8a9ac799900035e951c9a2428889ee13c03713e85b07199988313f07314107400086b46485a05613c9680434582c8,
  0x135f85f775a8127d849d418359149fa9f935e7d8880a2990ec21c0b99831826493ccffaebc20cfdbc886a9ed9bea3ba2b000c6cca2d00af71b0aeea989e891abbe13d85e7efab7aca9e3b04879a2913c85c9ae91fa3791e913cd19bed48a3b95b,
  0x189a7d835f85f90ebc89469bea3b9d40004624513c691dca2d00af71b0aeea989e891abbe349860849318264cf4a81998a1c9ed93c8d12473e2cffaeb97d06d835cfd91486a9fa9bea2ba3b9f9000462451c6c391c90d001b0aeea989e891abbe,
  0x1d2dce8c10b9bb0b8698631c7276775d41831bc19f327d8430003b4392c38d00d358dcb5e34d86217e8808ab87eb043498609ac46306ab488706ae9ed9be13d85ed48bd6c6cab1a2f87fd00246d35c0dbbe2448612d4afa2e056618b565184240,
  0x16a234d8629109149489fa9a89f9a0235e2e09b1aadca1ba6ca02448618c5cda855941955b5d9159d091693db3db3cd2109e85d03d2ed36085997b0a58589bc46485ad48cfc27b3e41773e32473e2cffa64a3b1ac8572b284eaedaebaea9f4bf3,
  0x10a3345cfeb503abaef39062339130e2526253922af3e8aedaeb3422a36273932b13ea1ad3e971e3de03a3cc3762f42b33ec1af3eb7523df06e3d278686362b3a66213a161f39c61d39661b39500009f8641c7276775d4183590ec2127d73f348,
  0x1af0aef39062339130e252625392aedaeb3422a36273931ad3e971e3de03a3cc3762f41af3eb7523df06e3d278686362b3a66213a161f39c61d39661b39500086642d2a600b2ad20d942b3d2a922c93e2ab2220a538fb3cd219f52b53dd979a8b,
  0x1920d57cd60a490586491b979a8b0a3345a793b5af1
]

def certLeftp4 : ℕ := 0xd53d4cd47d43d3fd3ed3bd23d2dd1cd0cd16d0cd11d10d0cd06b2acf9ce1cdcce4cd9cd7cb1ccecc5cc3cc0b1ccaebccca4bdcc91b4bc18c6bb3cc5aba2b32c11affc29c28affc17c14c12c10c09c03bf6bf3bf1b66b7eb72bc7b2fb2fb8fb3cb80b47b75af9b3bb59b46b2cb3eb35b33b2fb0bb2cb2ab29b28b26b21b1db1ab19b0baffafcaf9a843e197f97a29a91589e881a80937adf83c77589b9bf8cf81783803d9f4314ae295ea1f97a28e8b8ade11b89c91695597aad3ad911b8a00000710cb0ca0c934638fad40314729bb8b89c08f81769a19b99937d6ac38fa7f5acaa3790e9bb91e90692e7fa8ffa3a1274961068c8abc392ac832f8fc000ac6a508a4ac11441068acaba87c91cab916e7d6aa12dfa2a18d171a4e71eab31ac95f246a7f1a696198d93f990887314a4d37c257011258894a4316c3dea467b3a498c89fe3280bca0d87699ea7e8f8139aa406b2de348881a9e91a9b532198d79d37c99493ca003b49d66dea4c8993159ee7983168fa0087978c59ef99389299e8d2a8f1e607627aa8e936147a4e93d8ce29393332b89871fa1d77d9398c9380a0171f94193b93628932493d8a078299893aa81a1ca2f3029b89769c69419f4a6e93b97f8ce08a8d78d4a3d93fa628678a08eda7693c90e9d4a6234c3198d72b113e9bf98889fa3f93a3cd97d3158eca799798eda549b49466ad251275086a4e93b9f512ea7198f99299f90fa70262302a6c4979db0b273ba4e2fba6497ea63a619f292ea5f7629462fa94093ba5c8fc9cda5b8d18fc261318329a450202b8a41329a3e9369022d300033795da3a91091a03791a96f9559542b32659398818a08f3a3295e94892694787717aa2617a9023219618d495595493f93b9ef99c2ada2104808f89f9232db04e0630718c191617805093a0369fd8e64fd12793d8a03628cf93213e05f04387398e9ea1959369cd9459c925c9408dc8c89d89422b29169d68c899870f9329d39d28c59399cf93194794587b0129c22439bd92e86789e44086a8c28e39a79a69537149a295591695493990291c94f8d28bf9408c89979649368c099198e92e91693998593e93b93897d97993e93897497391596a9698819258d58c195d18f8c187c95694393f93c91d8fa8ed42490f94894694494291593e93a9388cf93593493290092e9268d58e891d6f528d88490e90790589e9028fe8fb8eb8d98f63ee8ed8e94208cd8bd8d48d000a8ce8cc2f58c013b8bb8b989040587387a10c0208a48a189e0fa4c588d20a88287316924406445c05186e2b23b13ab6281ad3e71af3c68422b327a5ce5c54c003c8398303540e482d5cf4ca29c0d90a50ee20b41817b06f0008180a106a10d0092477200003887f62750377ef35e17807003717100932900427e06b0040007db03135400917a55923e16e1063911087b534c2b900813e26809f7ae5884b809c1aa13d38023f3303bc24755106d2b33923141a83c50974c45c04bc1427934cd32d0050b80063d806d3807865bd4b834c27278077f1c778608100676e30e2b67083ac1af1aa09f2b128e26a7521421ad00025614c1383b91382600160a108f1b93bf3a039a3943e61b04bc00020f03d1a82f92fa5b94b416532030e27d09f2a80007567552643f23f175475214b28325825b0113291d41b108607174d2b93e974a30a1b00fc16c16935035c10914500038535108a16c3ec35d3fe1ad17603c39570f09f0422ae09f1b93181cb31c14213a73a28e17200d01c0001091e61a22b11ad2ed17138137d5c55bd5b94c04b84b41a251a2c56c806c2720b90ba33033738011d4512df06b3873c30e63db5cc0003c51407337312ad03d1a617a03d2c82c00050422ad29c0361c321026f01b0041b00391b11061a42c50db3280090641063c51ad09f03c3912890f03951a472700401602c02d28a7ba72472219472170b71a1b01773ef0000081420470060014510000e63530472081c37170fc71a1aa2b32721c32b13c632d1420a407017a09f70e0050f01114bd1ad1a841d41e41f41c41b3b007070c6f90c51792b303c3c13aa17a0a470835d0073b73b13a521e4483c53dc0a40711a33650a13883300bc0b21ac2b917213e1652a813a14148548106c06b3851b60961cf30a30932538500315214727a6c617821235b3b91b034823e13c03c6ff18771e32800a36535334a0f50df0d40072490ed10c10238835a37537636d36c0034530003c93c53bc3b423e1b01aa00633e1d445239138832d08c0810b230332937c1a93543663b01ae6f917620f18f2de22823323f11d0d01f221e2081fd37a38238134234336735534c09f1113c63c13b43aa34c2b320c13e1090a20a606d28d21128225e02102602b03001748871e10900308209f2fa3150021ac1a21bf1cb1b02f43541752761782790a50a83230a709c0af31b3143240023163d775238d38027a31c30406e6eb1736e916f0023253d63d52fb39137600a0036e61096e56cb6e04040052c717a18000917817e2d42c32cb00104023e00610b02b0002741430083ca3c93cb10f1251042436cb2ca2b205e0496c804e04f6c72c40586c605005f2c02d235114410724740913b0720393cf0093596af2413d10372a904135d03a6ad6ac13d3d07526ab13f0410402a93481423e078620d69d
def certRightp4 : ℕ := 0x9f4b3789dd44cc4cc1bb5d30d24b90b2cb16d13b37d11d0dd0b93287ccf3ad3ce50cccd8cb6594cc6b37b20cb17beb2f913a1daff975af991cb7eb6ba8dc44c2fbc7c2ac14c26a67bf399c97ac0aa6da49bf4bf2b65b30b47bc8bb593bb89b2f8fab44b76b0bb64993b28000945b36b34b30b2eb2db2b9300068e7910b0eb1b8da8cf8a089387cabe1439f4aea32c941ad38730009369bf31827c9169379f23600a1899adfadba6f8d4a1da6142f867393add94189dad98b89f289b32b89ea4c9a71a71a51a34ae4cdad510b03d90ba619bfad19908ed91d991176ac4106497ac79149aeacd90c91f9da329ac6a7e4cd8ed8fc0a18f09858fa59bac589f8cc86ea4620b2473148b28aa8c12aea4b91a496aa24638cd56655989e86991a998a1c248aa53158d791a93e99210a318a4ea2f51d887419aafa68319753a475589dbaa9a8d32b17717287e92ea7f06a5218ceaa34639d48c11419a6a9c32b8fa3499469d493b8963c69a634c8a09be31814413e591a3298d03d89e8ce98f8938fc95e91d27d46432500293c52d9b79389350099349009b113ca4127c93c8d1208a8213e93e93d93a0093289558c114399793d8d78d43914850711aca4ea3d93ca6f9f5a649c04848d58d29c6941a63a618c0a80a329388bf94697d8ed34ca7e5558958733158a0a669f5753a7931991a97e9f29c034c8dc90e34830f321480a7294093d517a6c99099391c8c92b3318589a6d8eda4332813aa4d5859f497f97da6297aa5f2b33581fd37c93f93898892e99e23f95d14441d31d0008a4424454a1f5982738673c6460a3b59c95f8d18c799c8c817a35c94093c55531893b87c873a1591c8d2910a2d90f8c824798d55c8ed32c8d595e91693991593a87291c03d31c4514848738e735d45446046486a93f55c45493c8c89fe8e816f3609f58810a586a9ef9ee45c44d8c09329cd5699400a49df9de41893e92e9cd94792a34c93e92e09f9d01ac9cf93198d8739388699329489460384189c31921939b98b88a02af9368e69aa8c591c90259927c93e91593893a9a18fd99f8d48d195599b99806c9388cf9929021b095595498691593c93a97e97a93f93b09e5c495596b44c8c08ea9618cf8d25669368c091c9449409549538dc00027b91090e94794594393f91693b93993642d8ce93393192f8e99249233bc47b53314090f9080a08739038ff8fc8fa8f920e20b8698d62738ce8cc8d58d12780008cd47a8c12470041068b024587c8aa10e1072828a289f3214c989220c03688155424646114114186f4513a039a3941ae1ab00300671e31927e38021e36506b1790030a14b80a523f3800094b472431c7550163d73d63d51aa0a231c7562402b31796f93b924300a0a124537c1ad0a103c00675634810a2b30a110875503942e35e2441ad2b92421700113b014255535103720e2115241080713531b148c71e7314cb5ce3923c67331650703b023f5911aa4cd31c37536c35b1771ad71e3950001711747bb09f38558920835377f27a1754b82777ba48016e3584884500713bd27b20f0a445132a31c31452927d0040035305203c120f52141c32131958d3c73b53b13ab75327d37535a27d72234958506d1fd34a5503293152b313e44d0d420b10d00720f20d10b10920d53000500741871e35c34d3156e900955875306d06b2ae3552472431060f01aa3cf3d038d35d16f55478738524123e1aa06e3aa34910944d2b314235016c35859417813e17700531c41342072213e59d45200721036124521e2081fd36535334a0f50df0d417135434c46227e17317549706b5cf4ca27a35e4624cc3c84b80a335a37671e1421414583480701aa1a406e35435113c13f44c32d0705902b131d4201062470095881ad1a855d4b43b003613d3587522470a207000042c1ad3b01a617910c10710b10d42d0001af23f2455683490703aa70820d00d03c17613b17003824671a34d4b94505bc27d5914c01791ad3282763554523c93aa1aa1090a21aa17651d13a35035c4c900758427727927b2752733b909f1771ac49870830e0a20003b92b31781761111ac3c43c03b85c41af6281b11420a20074c100321e06d4964951113515595253155510400053153032fa00238827917527558c4885983910a053220f52c3511aa3845c03bc2b335432813e10935d56500034827c5c55bd5b94c04b84b41a23941a91a51a75d04bc4c85cc5c84c409e2b202b71e3c63c13b932d20c1ae17249959927c39538d34817316f1774854943800074b94c13b41b00a117800832b56738c39039335f34337738938137d5cc5cf4cb4af5b35c55bd5b90034c971e3c53bc3b035434823e14213c0a417100232a00832931942542842d42e41d24675214203c17117548148d06c27727527959558906f35800627817a00a16f17549117316f17149048d49406a06d27f78639138827c06b06d07027700627300607006b17b06f06d75237c27a00032c00443003c14324314003b32132424624524356455d56003644c24800800410900200552821010f00721332832c32400914303703945d45013f13b13d45403945814113f14145545d35923e00400924500513d00103b24235d24100924900103944c00003c13d03d00514500023f00513d13b44d34c1447bb000008534

def expandp4 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 2151 then sym :: acc else
      let shift := 12 * (sym - 2151)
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

def fp3 (x : Fin 5 → Bool) : Bool := (4005617664 : ℕ).testBit (tableIndex x)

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

def fp2 (x : Fin 6 → Bool) : Bool := (18085031139805757440 : ℕ).testBit (tableIndex x)

def permp2 : Fin 6 → Fin 6 := ![0, 5, 1, 2, 3, 4]

def permutedp2 (x : Fin 6 → Bool) : Bool := fp2 (x ∘ permp2)

theorem depp2 : ∃ x : Fin 6 → Bool,
    permutedp2 (Function.update x (Fin.last 5) (!x (Fin.last 5))) ≠ permutedp2 x :=
  ⟨wordInput 13, by decide +kernel⟩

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
    ⟨wordInput 13, wordInput 0, by decide +kernel⟩
  have reduced := gate_elim 5 permutedp2 true 6
    depp2 nonconstant rotated
  rw [eqp2_true] at reduced
  have := lowerp3 6 reduced
  omega

def fp8 (x : Fin 4 → Bool) : Bool := (60544 : ℕ).testBit (tableIndex x)

def rowsp8 : List ℕ := [0, 3, 5, 6, 7, 9, 10, 12, 13, 15]

theorem rowBoundp8 : ∀ r ∈ rowsp8, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp8] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap8 : List (List ℕ) := enc2 4 4 (rowFun 4 fp8) rowsp8

def packedp8 : List ℕ := [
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

def certLeftp8 : ℕ := 0xc7ec7cc75c71c70c68c56c56c39bc6c1cc1bbc7ad4bc4c0ab13bf9bdcbf1beeb9cbeabbfb18bc8bc7bd6bc7bc5b9cb1fb9fae9b91ba1badbacb9cb18b23b99ae6afbb06b45b37ae6b06b89b0ab37ad4b82b73b0ab6ab69b68b16b20b45ae6b29ae3b50b16ae8b25b39b37afbad4b28b27b24ae9b1fb1eb10ad4ae6afbaf6af4ad4aefae8ad9adfad9ad03aa269253266250127111acaa65a73acbac99eda94a9ca8ba8c8788be4bc230ab22b382a897a3f97496e87a928929922ab2a96a8ca6987c4841e620a9e58969d096ca618218fd722a7a0d19f4aaba9ba9d88baa9aa88bb88b0f995caa397988c954aa12e5879145a708e58e0a60a9a7e2a2913a8e5a7aa8498fa87a8ba7ca85995a88a86a6ca692b3a81a79a7ba77a75a613ea86ba6ea6ba667ee3673799379248b090e99d99ba548ef9e79fc99c9f39278ea91c03a3814b2a2ca379761e693e91ba4292285e85d9109112aa8ba92892291f88e8e83548e691138b85d99a1dd0be1d2a298a4a069219990209f098685e2c3a09a20933a138e38e291b91d89a92a92488e8d72008e88e48db8d88f78dc96095a8dc91b8d98dc91da0fa0aa0d8ec8ea8e68dd76d9220989d406e2688e78fe0ad9219fc93f98745e29801c9e78e79e58e48e391c9e29b69129109be9d98de91f90e91489391291d91b85e93992c94398b9208da91e91c8d95a18ea9b299c99b8db98f88b99a8fd8de8d889699d8ef99995388e9848d985d8d497f93d93f9779548e08df8938a497196f90d91990d91492896095a8fd9538758bc94288e94788a8ff9408de9299238fd91e85e9198978d79189149108bb9068ff8fe8cd8a78cf8ed8e98e68e48df8dd8db87e8d888e8bb8d78d088d8ba8c38c18bd8bc8bb8b98b78b68b28ae8a88a487b87388d88387f86e8691b16288528518453c883f5c65c034947b2b327d13a3bd41375323f14324900035181b0ee1ab13081672280c4c14bb4b94b581021213a12480c21020d6281778043ab1716282930f91041302b30ee0e31784bd0a47fa4c85c64c25c04bc17b3b10a33b83b117b3c43c33be3b73b56281787870007f54c21ae6280007f37f20e10e00df0de0713d83c63c43be3bd3b83b53b13ab6287bb17b06f7877f00007eb7ea7e47250ac14527b07135d27d4b55b82b31737d07cf4b54af0007ca0c50074463bf7c845b2ae0921ee00000844c35e3b71061982d45bf5b90a00700a403c27c7b10a10610627a834b7ac4b43481ee2b37a50084aa43409f34d2b309f14e16c09e7963513e73883773d512625207003c73803b75478e78d08d78872b17607003c13a03603c3c317678146e46f5b34af0a009b06b77f35777e3bf03913a3ae4bc09e23d17716377902110716215821377745b71f00845977424874f3b976f1ee1eb17435d06b3653763162fb06845044c13a00606c06b0c82ae06b0c675e09f1761403853db27438236971f17a37c1d435b2b375f75e31c30406a0a03b03571ad75d03975c38e3c21ad7595841701732ae14209f06d3a571723234c5a108e27c1ad03946145213c13c1263e23d03be3b724835e0a11ad14206d75600675474e17a0a27533517513eb1ad10e14474f39e27e2273473aa1780a40711753903c911c0371aa0350040cd0250312bb2cd0000b438237137006d44d7530002cf0ac20a3990da2682893ae3a53db3e33d13ec0f00032f20fb42d41c00132d0c600608e09834c00238537c0bc0ba3763883647457442450080a13be13211000513c0c50cd0ab38148806a0711db2a100401610927e27425e23d2272323e73dd3cb3b039e3a725200b4a74a64a84a94ab00943f0a438900a00248908848548648709248806d3470ac1765240aa0a90a836c48e4bb38535424614209f42813c7171420a403c73c24300446621110e2fa04c11013211c1060fb0f00e53dc3ca3b83af3a639d0033bf42341640f40a4043fe3f844542f45343152400873a1a418e18673900903713d19d00573621300720f20d20b71f19e00546014f17216800843543316216116000035a35134c34200810b0120112981983032f105413c13f05d30a4392cf35434e13a00031530b00106104534800943b75273000644016e2790054bb44943a44871e17627a72b27b08708608508443c3473460037260040002b12bd10e11a52400644132e2f207704603a71714103d4d53a105b05a3122f623e05d00504e04534814270c44744a78670a20f707
def certRightp8 : ℕ := 0xc1dbafc63bafc71893c5cc57b34c1dbc5c1cc1ac0cad4c0bb14bfaae6bf2bc8beb8d817bbd6b20628893bd1bc68bbb34bb8b0a95bbadb699e9adb920920b35ba1ba0b16b23b6a8dab09b918fdae9b06b83b29afeb45b37319b2dae8b0ab37b188bb8e8ae6b4599db3ab29b1fb22b29ad199bb23b20987488afaafc85d91290888e738ae98b98c5ada8854b438b3855c75c1357351a4e85ba72acc86b9f4ac6878a70aa1a9b8c027c2b1929361568a11abf975921a09a9da998e5a9ea94a6ba7cabd35434f35b926a79a7f939ab2326a7a4c08934948bd9eda9ea9ca6092d960879a794b892c2b392ba61a7aa8b00992132ca888e6a7aa7988b1aa88c1ab924919a85943a88a86a8ca8ba4fa81a87a84a83a7b17b8d8a69a78a768594c93aaa6fa6ca6717648948fa5f8e610c91192d95b8d792192c99a9609e892d92891f4305971af87e9f3a4958a8e291f9e78e491e98f91291431aa299e79e591d8ba8ea5899e591026891195a58832227b8bb897a0599c9fc420a2398791d3239214bd06aa149229208da91c8f08eb8e5a118a427d8e98e68dd8da9428df99d99b8de91c8db8dd91b98713aa0e8ee8eb8e88e027a92448406c0705c78e8a0248896095a9f700010d8c141e8ec9258e692292391e9e303691190e9524588df91b91291087590e91f91e91c9d096c94b98f9998db91d91b85e1718ec2b399d8ef8de8d88d799b9999538db8a498999c99a8fd8939578da8d898600095c09e0389208fd95385d88e97297006a87593491692a92d95b9548e085d9198f791994817a1ad9188e08ea8e492091f91b89388e8d68ff9159118bc9079000a08f914089c8ee8ea8e78e58e08de8dc8da8d98bc8a48ba8d18978bb8c40028be88d88c8ba8b871f8b38af44c88d89f89c88e88400413e86a3f84461ab0a409f7f31aa3e33d13553473497594c94237f243973c74478843975237c4b42b34c630f4bd31d3dc3ca3b83af20d35c3283222111637774041ab27c40f00640a00931931b32734831530f1ab2b21ae71f3e33e23d13d03bf3be40f3f841c40a4417f342842340f40a3fe1ad4407f34883e20004457f27877bb1a91a71a51a37544c34bd42d42841c41640f4043fe3f842f44a44043f1af7ea47b51743041317743b0024893b02b30f03a571e0c603d0083a73a644d3504921ac1b100007131c00031558d1100700684875bf4ba5563293b83b93a70a44860702ae1081ad13b45914048132c1d40f035030e31c20c2af10f17758531514251752b3eb1431104c83915925c64c35c10a106b24643a07017906d16f14327a1aa09f06d13c7380a45c01ad58c2432453a639e39d4840a135c00013b5c031c04c4b93d03be5bc1ad52521142000452452000821010b43320e20d20b38303d5bf07127d27917658b07058c38535434c45b06104c0451760a400249232d09f17535a0a400875c5244c75ca38e58c4531ad23258475c35127d13f03703945b4863b635d2b317100114127400027d16f13f08e0062b317613a0704b53485b837c1414802b324732e30407705435c3564c84c24bc4bb5be38248627c17809f1731721791782b30a407135703d4cc2ae1aa1ad0a10a15cd5b23763bf17a1760a20064955c54c00011ad42d10849510710b42542b00217549359148d00871f43145300531c59607149838a3945bd5b95cb5cc5c65d04b409e3484b83c83be03852449217417117348106c00038017316f48e49448806b23f00903c00309f4c64bd13e1421731711754933883640025883182cf41c00439038f38938137737d5cc5cb5c55bd5b35b93842b22a92a72ab2ad2b124406f10e59827c06a27b47b27327527748027900207148908871e17317116f48917927a3883762ae1aa0033c44c935d1ad13a13a24100910623f24614255545035035b35534f34d3493434c74c14bb4b94b54af0a009f3c33bd3b83b73b53b13ab0a362875371f0000a45c024524324103924203c00524513c03d44843543316216116055900010d51752e52821021300720f20d20b43152435434e34810e00410910741931b55755145204600514145403b32635a35114200455d55803645844c35124624900014317017b17400a13a24678714575300017827c17500a17517317116f78747a06f00030f10c72500300531c32152900827f03703946144c03c13d0051422b04ae13d13b45544c24045514013f13b34c1440392b57bb0002b2008534

def expandp8 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 2137 then sym :: acc else
      let shift := 12 * (sym - 2137)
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

def fp7 (x : Fin 5 → Bool) : Bool := (3974135808 : ℕ).testBit (tableIndex x)

def permp7 : Fin 5 → Fin 5 := ![4, 0, 1, 2, 3]

def permutedp7 (x : Fin 5 → Bool) : Bool := fp7 (x ∘ permp7)

theorem depp7 : ∃ x : Fin 5 → Bool,
    permutedp7 (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ permutedp7 x :=
  ⟨wordInput 7, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp7_true : (fun y : Fin 4 → Bool => permutedp7 (Fin.snoc y true)) = fp8 := by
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
  have := lowerp8 4 reduced
  omega

def fp10 (x : Fin 4 → Bool) : Bool := (63616 : ℕ).testBit (tableIndex x)

def rowsp10 : List ℕ := [0, 3, 5, 6, 7, 9, 10, 11, 12, 15]

theorem rowBoundp10 : ∀ r ∈ rowsp10, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp10] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap10 : List (List ℕ) := enc2 4 3 (rowFun 4 fp10) rowsp10

def packedp10 : List ℕ := [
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

def certLeftp10 : ℕ := 0xcd799b00653bdf86af6e18c0193f21e05c857faf1e02c838ff17e2ec5989f19e31c0f8af0d618c4986ef7619bd982301601bf57e2f5df4bcf78ef15ad0044d49c4b93980125726426e1a8011c24e6a6c099b44ea260019a1554a86bd86d19c2cd36a9106eb98040740e603cdc88f0103340a825044708ee8cd188aa5501b310cba966b3f5ae4debda5b934000e69042fa018729982d858c4c2760ceb2161afc5184dc0184309684d0e20e0dc1692322baf4a6c820695e2c8e49c92000c0d06c915f2b5ccc80310820c410815fabfd79000642c8191a685c0b455f2ec601234038015f12287f8355eebcc1c488
def certRightp10 : ℕ := 0xcef99f00b9fc857fb0ce2cc0587c1a62fc5d7bef5de207590318605bdb80f1a632beb802f7619c4a1a2ff61ac3019b03de2bf77e6f6323bd779ef1b000cc0140028c4024081a8983283383426419a000658098b2e40662a48cd19179b0326e9b5c6b99002b581c0ff1fa33594a610d400c678d1196cb59aa724e0e79ce0074b6b7165939000735789b300724500937534660c9aa252ea4d32b91004b256286b000804040ff202d6daf83b20240db5362000a8c830021a7245c3beb0095ec1c86dbbeb440300026a4cc9892f2776b4cdc8838e714e5b865a8b315fcbebbe4e4e603639ed540200120f6b41d323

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

def fp11 (x : Fin 4 → Bool) : Bool := (64640 : ℕ).testBit (tableIndex x)

def rowsp11 : List ℕ := [0, 3, 5, 6, 7, 9, 10, 12, 15]

theorem rowBoundp11 : ∀ r ∈ rowsp11, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp11] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap11 : List (List ℕ) := enc2 4 3 (rowFun 4 fp11) rowsp11

def packedp11 : List ℕ := [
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

def certLeftp11 : ℕ := 0xda3b2f666cad91b1b61ec1d5fafb58eaed4ba7733692d41a7b4a674cd1a6340e6cd23a3b3ce78ceda1341e80ce59ef3be75ce59b72f667cbf8e302602c7790f2165bc8d7cb0860acab9531e5fac4795b08e0bc1382327e4cc6f83f06e08c9d79702e24c718731362ac838f31061fbc189b125fec057ab19e2bc538970ee1bc3385efee12bd57bf0d618c2d80309dfbc057e2f060ec1981efb605c07806fe5f8bef7b2f3de35a2e7a339db00020d21a3a393179aa93945200965c5c4cc994aa0958a22306980900e4cc98ad65a4b3165ac912a274ae2ff56ca201bc56b5a0eed6d7b19a0b0e10d300e96c00452550a90c51898a233ebd8b815ec8e281722d45a0559591389952e24a4921acb10a528c4f09d87e4ac9551da32462a4962abf0da4ee5f25b0db1293206953a1b435cbe001126240005520155a2a3000b5d4ba8c4f377ed680439600557aae55b1061fc3b
def certRightp11 : ℕ := 0xbe5b3b66e69d93b1f626c2d81aff5aeb0d4da934f6a1d23a7f3369cd3399f41680d25a3f44e83cefa16f9681cfd9f33c676ce79bb36668cc194302e03c4791315641c778e2f060cc1782726e05caf91b0860acab95303e4ebc784707609c9f9331e626be57831be43c858f71463ac7189f12e1dbf580483e30c5589b1261cc358630b602bf187b0de19c2f8570a5f60db84af960fc1b822ff2c9c09808335f9bd57b4e65e48922e13483b004985c9b9100e414eda8d89e1a14906712b1454cb924cc9955b2a43151422544953aa5d462884ce9a14d200b5ab2c3390555c00556ab600632d9d2a9548626280031a75ec0480700a00d542724dd1212d9f93f67dc979fd26b19a3145c728ad0fe9353f67e4fb92f8c2e662cc5571ab4541a7e4f311d5a39a5064cdcf0025ac9fa23ab38904c6ef8043364d89dcbe87e715692cc57ea8d5790200e0d8e7907072d5591939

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
    else expandp11 6 (w &&& 2047) (unpackp11 steps (w >>> 11) acc)

def certTokensp11 : List ℕ :=
  List.foldr (unpackp11 64) [] packedp11

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsatp11 : ¬ FormulaSat formulap11 :=
  check_sound formulap11 ((List.range formulap11.length).map Nat.succ) certTokensp11 (by decide +kernel)

theorem lowerp11 : ∀ s, HasCircuitSize 4 fp11 s → 4 ≤ s :=
  size_of_unsat2 4 3 fp11 rowsp11 rowBoundp11 unsatp11

def fp9 (x : Fin 5 → Bool) : Bool := (4292911104 : ℕ).testBit (tableIndex x)

def permp9 : Fin 5 → Fin 5 := ![0, 4, 1, 2, 3]

def permutedp9 (x : Fin 5 → Bool) : Bool := fp9 (x ∘ permp9)

theorem depp9 : ∃ x : Fin 5 → Bool,
    permutedp9 (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ permutedp9 x :=
  ⟨wordInput 10, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp9_false : (fun y : Fin 4 → Bool => permutedp9 (Fin.snoc y false)) = fp10 := by
  funext y
  revert y
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp9_true : (fun y : Fin 4 → Bool => permutedp9 (Fin.snoc y true)) = fp11 := by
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
    · exact ⟨wordInput 7, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 4 permutedp9 s depp9 nonconstant rotated
  cases b
  · rw [eqp9_false] at reduced
    have := lowerp10 k reduced
    omega
  · rw [eqp9_true] at reduced
    have := lowerp11 k reduced
    omega

def fp6 (x : Fin 6 → Bool) : Bool := (18373274710097002496 : ℕ).testBit (tableIndex x)

def permp6 : Fin 6 → Fin 6 := ![5, 0, 1, 2, 3, 4]

def permutedp6 (x : Fin 6 → Bool) : Bool := fp6 (x ∘ permp6)

theorem depp6 : ∃ x : Fin 6 → Bool,
    permutedp6 (Function.update x (Fin.last 5) (!x (Fin.last 5))) ≠ permutedp6 x :=
  ⟨wordInput 13, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp6_false : (fun y : Fin 5 → Bool => permutedp6 (Fin.snoc y false)) = fp7 := by
  funext y
  revert y
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp6_true : (fun y : Fin 5 → Bool => permutedp6 (Fin.snoc y true)) = fp9 := by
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
    · exact ⟨wordInput 13, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 5 permutedp6 s depp6 nonconstant rotated
  cases b
  · rw [eqp6_false] at reduced
    have := lowerp7 k reduced
    omega
  · rw [eqp6_true] at reduced
    have := lowerp9 k reduced
    omega

def fp1 (x : Fin 7 → Bool) : Bool := (340183709239873956649616172094630920192 : ℕ).testBit (tableIndex x)

def permp1 : Fin 7 → Fin 7 := ![6, 0, 1, 2, 3, 4, 5]

def permutedp1 (x : Fin 7 → Bool) : Bool := fp1 (x ∘ permp1)

theorem depp1 : ∃ x : Fin 7 → Bool,
    permutedp1 (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ permutedp1 x :=
  ⟨wordInput 42, by decide +kernel⟩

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
    · exact ⟨wordInput 27, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 27, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 6 permutedp1 s depp1 nonconstant rotated
  cases b
  · rw [eqp1_false] at reduced
    have := lowerp2 k reduced
    omega
  · rw [eqp1_true] at reduced
    have := lowerp6 k reduced
    omega

def witness : Circuit := ⟨[⟨.and, [4, 6]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [7, 9]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [11, 6]⟩, ⟨.and, [5, 12]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [10, 15]⟩], 16⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fp1 10 := by
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [FanInTwo, witness]
  · decide +kernel
  · decide +kernel

end PEqualNP.Outside.V_meta_107242__k10

theorem PEqualNP.Outside.V_meta_107242__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340183709239873956649616172094630920192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340183709239873956649616172094630920192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_107242__k10.upper, PEqualNP.Outside.V_meta_107242__k10.lowerp1⟩
