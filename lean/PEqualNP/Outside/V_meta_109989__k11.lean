import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_109989__k11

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

def fp3 (x : Fin 5 → Bool) : Bool := (4291346432 : ℕ).testBit (tableIndex x)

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

def fp7 (x : Fin 4 → Bool) : Bool := (65216 : ℕ).testBit (tableIndex x)

def rowsp7 : List ℕ := [0, 3, 5, 6, 8, 9, 10, 12, 15]

theorem rowBoundp7 : ∀ r ∈ rowsp7, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp7] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap7 : List (List ℕ) := enc2 4 4 (rowFun 4 fp7) rowsp7

def packedp7 : List ℕ := [
  0x185fc3d4b985a859aec38faebc3c846ae81ab12584e5be32c2ae2acae72a61ac09e4cd6a984d04184cae644d2a98494522bd00055634f8488470396a400b846ae58438422af448841840ae483f0a583e15783d20f15620d15520b15400021283c,
  0x18722cb0392b314340a14140655d17e554169871af886eaf734c342246af62406ad46d2b11f086c86baf53aa1ad0a56ac0d185f86ac4083e1ab46c4ae86586438c4cd6a92ad2442a7241863aebc3fc3eaef5d086032c2ae1ac6aa00b2b344a841,
  0x187903caf913f45d13d45c87303c8762c514340bafb878af886eaf787734224624224003623e6af84d03aaf987303c8762aa5501610372cb14340914140513f40255d17d2406ad23f16e86f86e875af7afa2465576ae87403baf913d45c87303c,
  0x13fe44703988c14340814140413f40113d3ff23e6af24317024116f0372b95576ae24719532d1e588b27d1ba88a889888afe8858844ba35f883882afd87f86f2791e32731e00a56ac2771b52751b487e5c486059c58a56987dafc27e87a1ad6b0,
  0x11e12731e0b023602e7b012df46407345e06cb0024340324140287e59c56935a27e23e03c13f6b53fe89044703913a87940413f40113d3ff86f14340887e34288f42688b17845488e2b11f027d19faff5b257e2782762742721ac3436b12a403c,
  0x103900035434389689535f0a08576ac4bb0f000086089434e87a1ad6bb89340c24140924340a24540b14287907413d07213b0714652e713f6b5b012e9c4187e59c56936035a27e23e03c6b718d5632de24489319532d1e527a8921e32771e2275,
  0x115989e89c8913426b214340887e03c89d2a2b0400054a4468963436c315f24800924515c24315b24115a23f15900024654b6c203f14487903c13f03b13d03aaf900014289c40c24689b40924340a24540b87089a87e03c8992cdb0445805c447,
  0x1ae9846ae8c3eaef5d08601ac31a6dc1ee8a92ae46cb066ac1af0d1c4086a86b83e83f5d05b23c98a70a20a56db0378a643129c8a510b4581098a432d8a38a28a135f8a089fc3d882afd87f856854b05c421af44a84e5be31a2b31ac09e0a46cf,
  0x183f3768b600b2b344a8411ae8b50fa8b48b38a132c6aa2af20f0038b26dc8ad85eb09aed5c38b18b08af859aec6db863856b08c43846ae8c3eaef5d08608ae8a38a20061ac6dd00b2af4488418ad8acae48ab5b98aa6cf0a08576db863aebb07,
  0x145810a8c901e41e26e1078c88a431ab0b8c66e703110a8c502b42b28d4272841070258c452e1528c38c28c18c08bf8be8bd8bc326b0a2110086e603d8bb87300034230e23e8ba6e54130718b907816e8b84191734161714148b717942217741d,
  0x1b13b128d3b11b1089c8408998ceb038d18d00005c24bf0a51ad6fc00821112f20f12e20d12d20b12c51624db0f29832d1268a94cd38f86b855851b0e8ce83c8cdb0d009473b0c5bc4b90a51ab6fa0688bb45b2db87300035734232323e8ba6f6,
  0x18e2b0c4cd4c34c14beb176fe00821112f20f12e20d12d20b12c51624db0f29883cb0d8a900947332d1268e089f1af0fd1ad6fcc404cd38f86b855b108df8404be36a83e83f5c23ba2acae72a61b00a56fd005b168dc8db8da898895897b15b14,
  0x1c468e503d6f683d870c4588f86eb1b361b1aafab0b32370387905813d04184c13b0474572c444d2a98490003528488478eb00b8462b344a2af44884184e2acae72a60a48ea0048e910b02c8e88e7426282b198e58bf83d8a1c4432210f8e48e3,
  0x18ff5ca5c65c4b0b0a47054078f88788f7b218f42471878f38f2b1fb1ec47af888f86e89c87eb1aafa3221427048fe8fd03010702f8e742a28b8bfb198a18fc8fb32618e32c1958fa55b2c38f94560588f88f7b218f48f3b205622dd8f2b1fb1e,
  0x170702410e8fe02210902110702000010c90b24d8c390a909b2a70400528632370388f90788a906905887885888886b296fec3d8838844c6383904b28903b2790236d8568be901c7db24b238eaae886fb0d2ad2232a72202a922c2ab23884e752,
  0x1b3085f34e2bfb2f45305230f24db2e909840b2d1ad474911005286aff5c652b5225164ba4af3771b0b2c1430a500632270900a90e90d17845427d1ba88e2771b52751b4aff34f2b027a1ac58a70845427d1bab2b17990c88d34f31a2b01ac27b,
  0x135231b2b01ac17a92017870b04c31808e4512b791f34c1b017991e91d19a2751992791b6273198b34b3358830157e2ef484300c4991cc4a06d30d83f38238137727a14307003d58b70a00617707cb3417909ab33c49b3130d58a70827b707841,
  0x114370d00a27d42790e90d17870b3532c945605a31e927b360522771b52751b44522bf34f70858b70a909c4a03c92588d8ae3883873823813772b01ac14307000627a70c006b35177098b3392248730c06c92131358f1c227c45487e388387382,
  0x137727b1b01acc4c31b70fc7e9289018bf83d0096e7c448bc30fb0b31a70e1d427c4545921d317942627a70c3800e7841b3085f3572db1ab11045a0683227098d68d4b3886b8d3b058511ad474ae8911b375c652b8ae516388387377b2c0a5006,
  0x1006b35b3392248730c92d177421b2db307873ed0004ba38827b92c06a1af7114492b045485f27d19fb2f57f19c30fb3e70fb12c3f3422a41ad474c4d44637727bb0bc4c03d710006b34b33c49b3130d58a1b8177421b3085fb2d1ab0ef83f4ba,
  0x1b3f89889e8978d1b140004ba4af44631b0a503a1ad7141735572bcb3f89889e897b141ac70f31a70e30e71203d710b12c3f891c4d44692eb0bc4c27b71315db3f89e86c92f1af71106b2ef57f19cb2f0004ba4af44692e27b1b0c4c89630e712,
  0x131b7188799329312bf13d45c13f45d03c8762bc24315b24115a55617354a15e00034e31b31930f84703a03624771709891fb3348730cb3592200038838231b93006d716006b34177098b33c49b3130d00038237731b93092058b7151735572bc,
  0x16c224771789734219e34c1b03481a757e2ef5883015842f834f70893431808e91f91b17307a17107991a484300917b3171658b71591527c4548413800e737c0dc9141ae8a87141ab0ef8d4b384b434f86bb05c42c4e89cb3792e27ab2c9330a5,
  0x10b91729390af4933309231750b192248f32700038e938b4006d71a6e63270bc3230b33210aa48f32749333092292d93647b07c07146593500038e38a92e30e27a21106e0081777192bf45305114084d04144d2ae84c13b0474512b703c6c354b,
  0x15c6b0b5c471d6c386c8d192f1af47507000254b15d93693d47b93c71a1777192af1edb2f0096e730fb3e71827b71386bb23c4f891b415b21f283e44793bb3d38e938387377b0bb2c1420a517871c08017a00691b17307a17107991a00093793a,
  0x1376945b2c944b3e0ef8a9b060fb3530a348b31a1af475b4790eb4694093f17871c14370d38b23438f23f3761f15b26db4be36a38922938621dc405c26fdb1283e0a47052ab2382a922c8568beb45901b08af2b44b43b0d2ad2232a7220c505ca,
  0x100306b722c5132d4c711a4930b8957956955954953952b4a9508e794f8e44c36fe00094e94d2b3b17930b4994b94a003b4894907c00030e17894815d947b3f89f89e1ad0d089c34207e89994603d472b4789188e90eb467533e794093f83f4ae,
  0x1c5589c956b1bb56c54394961b55b4017216e14294a174725721b548a18e68e583dc448e38e20009624c14be94db53930b4994a1ab7240c016e8b80c3173c53b51000394386b4006d723c5295fb4eb48b4d95a00094eb4c3832b3b17b4094b0a1,
  0x100f9684122531078c88a430eb0b8c6727004967b4a4312968e7b0f29883cc448bf8bc32c3212110087260058f78f5b598ef14153913f51cb22b0290588a885888afe907b297244c63838845cb23e96696538f32d9644980c14930b848d0a6b03,
  0x1b5eb5d977b4097694a3547296b0b2b9669139758c3b5c8e632172631f1c132d1e588bb029654980c39748df8ab8b6c5697386a84f97288e8cb971970b20b4596f27741b27541a96e487096b5b96d96c36184896b1adb5a9690370081757288c9,
  0x183d92faf8b66c5597189c8838c0b1bb56b6596c984b5eb5d983b64b6306b00832072a2b898198097388c97297f97e14153848709316e72585697d960af2b628efb6184f95eb223772ee84095d09f36cb03c5793a89c97b97ab1bb56c54394979,
  0x1966b6a96448f0b048d0a714153a17272598c95b98bb698ef94498986ab22b68c55971c5789c88303b2beb5bb56b6596c32d2b3b5d97794cb6396934e72b6bb97334f2b938330a988b2b878987986b678f0354729b2e8ef8c2b2288f8bd93ec57,
  0x10058f513f06513b0638f198ec4790688ac57b296fe14153a904884b0298d966965b6a9644980c248f0b048d0a717272595b8b7b03c5589c95ab5bb56c543943612b327a27220eb5517894c99096938372c98f063b2198e8f190688a90488498d,
  0x1b7134e99799672cb2091c8ef06d723b22b70885b6fb6ec5988886a88ec4ec7f90744793b88d962b4cb6b96c961b5599597699499327a72e6b058b30b9669659649734980c248d0a748609587e5b25693bdb6b96c3822b327e1ad87a06b17372d,
  0x172b27a72e32c72632072a175728c4799d885b5f90788791c92f06d723b70b6fc5cc7f856900b78c5bb23ae8b77b76b6689cb3796299cb751769909930081aa72fc5a99ab7327c4ff45905db7206598e90690498db6a48f0ae16e72517372d84b,
  0x17310f19811ac6dd5bf9967228a0913b198e31aa72fb31723944b6fc5cc7f8568bfb45c80b44b7bc5d5d1249b3796299cb75990993008176730c5a99ab7327c4ff45905db7206598e90690498db6a48f0ae16e99ec5349933859c1e584bb7134e,
  0x1731c55903880b28c5fb08b2483d39524aae88ccb83c5027db7517799000806b7328fec60431b808c23217269a549933859c1e79071ac6dd97339524a9a4b7f9a3b7e9a19038abb7db6c8bfc5f855aeac5e84fc44c5027db0b17714294a008382,
  0x17348fec60431296b199a5b87b519ad06c9217329429acb869a917673039524a9a8948b70b6fc5c90309f388c7f8e58bf855aeac5e009727ae8b85b419a4007252c50b7599030e7331e79659079a792f32c7261ab0fab8431e927b360974869a6,
  0x19af4062414058f91408744b713d4b613b4b5247195b20b8c430037b8b01d41f26fb8a008734c4788fafe88588890792f31a70e1ab0ce30e733c55903b89b88b08b24b23ae8c41b4189cc50b750a1142735c7eb189289018bf8bc31b30f211008,
  0x19448df86a9a4b7f85eb90b09aed8abb8fc62b27902388856b45901c61aeac5e1b19b89b79b69b59b49b39b29b1b3d9b08c70a47378c903710bc604312978b3b1871f3e38bb92887390a888b291250005355164cd4ae23e945b2c8ba00832c736,
  0x1b15b14899b13b128d1b78af2b030a4737b92b42b91738c5295fb4eb4817709795b9bb95a48b314b3131658e9ba4542b11f03829b96cf9133522c88c39a84570598e63426e59488e3947b061273612ed46407632c7369038bf90991189a142735,
  0x194eb4c38331a2b3b1793094b0a100306b73c037b8bc6000010e9c0b3e0ef8a9b06738c404bb9bf8657371af739c3fc659bd71d5cb23e98d96638f11f38b1143891094c7386b13900b7883e84f0a46ff843ae5842c4d9b08c71af739c81895b93,
  0x19488c3b708e686a9c4b9ab578e3b6f971c67b6d98a87f5be6cf9a14af0cd30f70e09f35a8568e58bfb26c66c5e0096e79c0ae8b77b98b03b41b838a0c659c21ab31a73e40324289b40287087e246af603c9c1c5295fb4eb48177097b4d95a000,
  0x12829d4b9e4965931d43572d455f18587110b4a09d39d29c1ae62471728759989d1b9d3491a834e1b934d1b19d089994258a30e03d6e588f9a99cf3436b191f9ce9cd9cc16f0819cb9ca9bb9c99c89c79c6b9c57f2f206c92173c4cc1269a8b9b,
  0x19dd86f9ca9d88999dc87e58e38f9db31fb5eb6413e06d9d916e7422c355a17a8fa87089d8f945605887e9da2422409d91417410ad17ac52000178b499d89d733e9d69a79d500039538632d31f06e06a17773f23394f38b3294c310f48f0b2323,
  0x183f47a06d9e926141c01810a8c50124192583150d94b534aba237c2fa4800813190e44b93535bc20838030348408a0009912b31ab10e9e89e700516f7439399e69e5332ba15971dd5931d4ba045f9e29e1879741b678f58f08f19e09d0942b9f,
  0x18719f59d345905d9d29ea141058ba64572c49f2ba57429e03539ba91d9f19f09ef9ee7439bbba4b77af8ba389989d9ad9e99c5b5b47a9919ed9ec9eb1ab93713e9e809f03c00506d74649f10a8c548a8c18bc2461429e89ea2f357f1983766de,
  0x19bbba416f7439ad9e99c592d9f647b94973f8dfbac95ea03baba00baaba99fd41e26c8b49fc8b39c09fbc4ab00b188bfb4589daffba8ba731b96b1ab1789f706a03c0087480b117499e09e17109d16f09c48f32c48a31900038b386b409f617e,
  0x18df95095ea03a01a00baa9fdb848b48b3b77b768cb9fbc5fb5b48cb4cba731b2b32722111ab176bad17874a3879ff4cd1250a1342b8c4ae0ce9c030e727a063aab1710e9f7009749009ba6b679f29f5ba5a0505e13e7469e09d0942b9f9dd9d8,
  0x1bad27274c1968fa2451942431932411925696b759d1e635b0be3610c7493335baf7533e749933e03d472b4788e940b4693f83f39538f32d27217974b00514306114105f13fc6813b055a08a0703c7489e09d0942b9fba49dd9c592d9f606b31b,
  0x174c8df950a03a01baa9fd8b48b3b2d8cb9fb526a0aa0988dba8ba738331b96b1ab16ebad17674d0029d606b30996e487096174a0b74a9f617974b8dfbaca03babbaa9fd8b49fc9c08b3b2db189fb526a0aa0988dba8ba738331b96b1ab17616e,
  0x19e803c55a7518762c40372b845605845305100035234f896a0c009ba69859f29f59d38989d2899bafb030372ca14105fbb0af79da13e03c45874f061142874c6814105fbb0a07a080008ec3218ba74e00293606d74493a9f63766de179422272,
  0x1c659c21ab75300584ab219988f1b012c555a751a0c143a0f74e9e034e1b99d098b97c97494291c9a99d6071323b85b039ac9aa9d548c0aa9ab935a0eaff395389a0d32d32131f9e817775205d9d245874f9ea9c186f89d899ba6b1b3559da140,
  0x11a30ea1a71021a5101a15a1400096d1b09c21aa09f75674306c9d732306b30948c0a548709316e74d1777528df98a95ea03a13a00baaba99fd41e26c8b4b849fc004a12a117490a53624ba0ef0038b273e856c5fc86a1083d9c084f9a4c5d9bd,
  0x19cc9ad9c89c7000bb1b40a1d005b168dc8db8da898895897b15b14b13b12b78af2b0e89c8ceb038998d08d10005d13c91ad0a5759a1ca1ba1aa19a18865902756a161ab753856c82c659c2758007c3d882afda179911b09c21aaa160ed1a8007,
  0x1bb73869ebb91bb69d91777641cc59131d88a88496600048d3bdbb594a388763c7e9288bf90183d934c44946bb48bc376278272b0b93017707176100a9dc88e97496f96e83f38631fbb327427296917575d740b4d00048d937a1f0069bb9cdbb2,
  0x187a06b9d9389766062144005b21000142a27a2630abbcbbb2b8453a24879741b21b67b1f9e097c38876348c0aab8400492627090b8bfa23bba942bb99a9bb87618858808bd85483d9c084f86a9d6c4ac45970899971a0e9aa9ab9ac9d5b5b96d,
  0x134f2b8bc4453a24a2f741b67b1f88a4c0a2ea2d766bc3bc2177764b9d8879c48869c386ac4eb8f881bc1899b5bb65bb73863529ebb91bb603c767c6aa2a75d97dbbf84abbec698b6a1fb9fb0386a89907132395f97caff5b23b7a299daa28937,
  0x127b1b798c177097b4da34bca952bc90009ed38334e31ab5e06b76a4b5986321281424028b8b01d41f26f31a6e78c1b8a8bc55db0b14213b009769c7e9288bf90190983d8bbc4487390a8bc34223eb0b144a36c83b4dbac95abc698abc5989ba0,
  0x19429cf9aa9ab9ac9a9a3b92d9a894830f24d06b76a90131ba3aa39769bacbc698a93e8b6bc598983d86aba034f2b8c4ab0d9718f0bc498083f71e94d894388bb1355b53a38b6303700413b76b00ab461780068b78ce7533ce03b2bea35a37954,
  0x18eb31f767899a3688f8dfb609c48869c3888bceb8fbcdbcca10b26854c438e588a9bd84f83db0388409f36dbcb8ccb6106f2f48d0966b86a0e9ac83f71e3bd388376321b53a380a106c17776d0aa922a3b000388bb132193006d76c1b958a30e,
  0x153a98cb4dbc9bb88b994976d06d76c98a8fb9898fa34f7508f9140a3e76b899b67a368f08f188f88abd08848b7b98b03bcf966b5bb65a29a1e3528aab91bb603700438876e99630a989a2534f750942a3d9a991c8f113b76ba3c8ef48b0a08e6,
  0x1bb606c037004176771c5132ea335971db9e495745f06b9559d29539879c1b4a2471728e791393eb5483da3fc45899875b1b5573c398423eb91a40a2794a9d9004321770028b8b01d41f26f31a6e74252811078c88a43218a38a2a3f939539173,
  0x1a368ab93e8b688f8d385483d9c0afebd0b43b76b66b18b28bcf970000bd296dbb73893522b3c6cbb600406c772c6aa2abd3a441c932177097dbbf84a9d1bbec69b9fa1fb6289991ca369a88b688fbd0b85b03bcf93a000bd23b7a433522b3c6c,
  0x1af54863b7a46a2087a06d34e77623338b32994f5931d4a3200048e3bfbb50a106d356774c51332a335971dd0004923c3bb50a106d35a77304ea45bbec699cfb2e8f1a239e0bba94297cbb99a991ca3c48b0a0b869ac176771b9d31f7678998df,
  0x17769cf31ba3aa12a1172730f07d47b2f19429a99cb9ce9caa3ca3b9c69c9b9c06c77238876e8e631f767c46a3694488f8b6b45c6dc5988886a9c4885b6f83d882c629a0b6db77b03b41b8387f000bd2bd5bb7a42b55a410a487a77730e98abd4,
  0x157f2f2bd8341bd7000a46bd6a50208a4f380304a4e5881b10003b42b3bd6a4d1fda4c37c2fba4b5841a80003b02b3bd6a4a02f95342a28b8e93260bb8e74927733200a99e4a4910b4a045f06b99a9d29999c1a2624717287584a9d1452a48a47,
  0x1322784009a5a247187c6ebc40008ed322248af603913b78304ea459988f1000a57a56037780750889a3da158f7862b5984f8ef8408908ebb03a5189c97ba50bdab1bbd9a55a54b53a539e727d77e21e386316a0358e1c3a52a172b3bd6a5119f,
  0x10048e8b4a4262828e7b548e6a3f8e58fc8fb83d8fac449f3b678bc55a323bddb0b55d785187a5845b06513e84d06b45e2e156318e957955953b4a8e7b54a3f8fb8fab679f5005286a268be13b78383dbafc451439258eebdc244b0b14003c039,
  0x1a6089832176f0372b8bafba3b8a980b1bbdeb0b03c00913b787a5f02d42227742728a008b361728c28fc3211818faa5ac6e5562bdbc4453a24a5e2cf55d785322784bdfba57808bd93ea0c83d89d899249a5da5ca5b9b18eebdeb0b03c352786,
  0x193f83f38935527217978a75c95f95a91c9f60009dba0d17a176a6117878900a9a98b688e91f7873d49cc27d1c39ca1790a3a3c9bb9ce9cb9cdbb206f2f49c7b9c9c99c69c8000bb137635330f17a06d78828a42602d3227838a68759515562bd,
  0x126554a15e41d019c6f2aaa6431425c4190142469af406241405140a3e78730e25341300f8898a6a15951862a604582cf84f32176f898be3b98ba389d899b8a0372cb24517fb5bbe238b9ecbe1353b53a6203c00955c78b0acbe0b4788e940b46,
  0x106ca6807078d4b6b724b713b9312bdba52b9141407988878986b6755c78b8a6951a6032176faf8ba389989d3527869ae8a5b5bbe29dba0dbdeb53a6203c00978c31b91cbe8071be778906d78817978a8b6bd8341bd73422a1c708aa55416c318,
  0x10a56a22b324939533e9a732cb808c23210aabe007078d9bd176789be920b14020f13d20d13c840b2d8cdc44c5f83f71e38f9dba0d35321117800806c78e0008e69fbb8731a09748b31495a58e1c391c942b85b86a0e9ac9a983f8aea0d353177,
  0x19579559d4953951b2b8e98e7913b1931f1c100058e8ae9ed383321b6494b06da6827b79127d004b361b758a30ea1fa49b5c9879868c08bc55d529522a6d2aea6ca6ba6a32079041ea69a0e9ac88e9a983f27c27807017778f6ff843ae5842ae4,
  0x1a0388eb68a2683d27d77ec44a52b5b9f9beaa6da55a54353984b91a6fa2709f03900806d798415a699e995693a9cdbb29ceb7717778f9c89c983f27c27a278178174a6e3807972823221d259232948f0b017200695b48630ea354923325971db,
  0x190914287906d13fc6813b05545b2db45f2e4a0703c78686f83d213a5b9b18eebdeb0ba7178a90e83f389355a7091d9f19f09ef9ee4ff9d284c8498874b93535bc20838079727b7919e932079047b94978f9ca1790a3a3c9bb9c5beb9f58bfc5f,
  0x1a4bbf13482a945004744c04013a79800978c17778f9caa3c9c5beb898a038b7891037780a76a70bf0c71beea73bde979c6cbed03c79f53a17293953916f53887e27cb64a722ed46407691187e36132dbec270b0f2863230688be90b8bf31e059,
  0x178fa529aba7683f3ba353a281779e77a2c7290932d79bb2a7a0a729bba769ad06c7898dfbe9a03b2db41a70bf08c0c71beea73bde979c6c09f1767a1005b16bb04532c0a0803c79f86fc71beea73bde979c6c1409e71427a075abf2a4fa4ca4e,
  0x1a1309e777b45b77b0383d9a4c44b5ba7abd5bb72aeb5d9779f71aa7a545cb7245dbb0a08a79242240144a5603d7a447107000200878e06b31b06d7a2be81767a18df83da03b7aa70bf0b5b9f9beaa6da55a54a78c6c09f3207a33199adbf4070,
  0x19f19f09ef9ee4ff9d284c13b047849038a7e7a4b6755c1818874b93535bc20838079703778093d27b791a3c9e9a7247b9497a29bb9cabf8a7606c78ebec32c7268bfa3f3207a3bf4bf0a70950906a04905907bf788998abf6a02a7ca7bbf5a15,
  0x1745a3788c592329bfb48f0ae16e74dba941e26c8bf9e9a7293a9dcbfa8b49bb9ca8b3bf8beca709fb8df9509078e2bf731a0ee98aa03a01a76a7bbf5a15a138559ff84f9fe88eb688cb970b45a52b5b94dbf99f896b1ad1ab9f7a6a3537a691d,
  0x15224313b73952b31ab1779f7a610037a8776a7f07133e9cf9a7a3b9ca9449c5b9a85db799c48df882c629a08ab87f8d709f35a8a0913b9bb198e385b4bf0fb3537a6be98b7b41b83526a0aa09bd2bd5bb72111b09771abbad06d7a74f3a69246,
  0x1b5ba7abd52b3b911ab06c00809f7aa0fb9d0974bf4a7f91c9ff07133e9fe9a79fd9d59fc31e9279267a89129ab83f5358ae431992395a281ab9f706ca681777a90f19811ac6cf8a097187f863bbd9cf91391c85107133e84f9a7970b9b000535,
  0x1c5988894786abceb99c620a09027aa06d7a70097491aa7a5b450a575983d99d1ac758c87be9a10ae8b85b039a4c449bd84ebfc99b20c7ab789387a82a816fe1777a9856851b45a7084f83dbe9950bf7a1098abe3c5d0a5759bf6a7bbf5a80a13,
  0x14af0cd00087b31530e87a1ab7aea8592624c000516412a68bfe2578c300725b00525800051d419008a84c6aa2abd3a441c932110597d97abbf84aa0c998c69a1fb9f95f97c38876e8e6bb88b99497a9b01a83a0f6e588fb70bfd8e385b9c4c6d,
  0x19dea88a8727d1d4a37b62952bca95e95095d94f97aa32999bffa26875ae688e86f8999d1998affb4c3523483263152b327223ea38a869699d934f7b02a8a648fa9d344c041b720658f3af8899b1e98e87e348315af6a279d9bff0d988187f9a1,
  0x1c84a8aa16000bd9ae71b09c287a1aa7b6921309071323a1f48c7b3c0198ac00a13a0696d2b3b40a61a8999ec5349933e07092131bb35000395389b40a6148c7b373d13e00524718e13d06b5622dd8f29054c63835cb23e38f32e5971db88b96f,
  0x13772ee90b973b4386fba3b8393ac75a8c97244793bb3d486a8b178a6b06c06b7b90119534197aca903157aea8f9478e38834bfaec7b71aa7b6c3e856c3c90bae88c1c7484e71e8602b3a8b09e1ac7b81ee2ae46c8a986baf53aa1ab0a57b7007,
  0x187a0717ba7b0327290c083201c988b96fa88a8795295094fa32bffa84955418011c0797db9fa8f95f97c31f766b4e97abbf87584a9d1bbe8ef89088f8eb8df8888868878858ab8838818824bfaec3624ba0f19811ac7b88569a88b6b61863c80,
  0x17bb005bfba7297dc09b038d886c8d18d0b296fa5bd2075901c538130827246148408aa949bb48b31a38621d5c26fd2ab1eb2a91ea2ad2232a7220c40b388d54ae8658643438d25b21f284f3762f59668b79a497093a38932383f48dbd9945937,
  0x189603734f7bd004968c779098c18bba9710d02390a873000526a9635234223e144006a958643420a5474bd71ac7b8b613426e5bfe41300cc0790989ab2a7b9bbd3772eebb87baa89aeb8d2c85b7bb768c1b8393ac06c0aa1fc4da8b93706c48d,
  0x1c0f87e528526a9c48c422b4cb6ba46945b4087aa610060a17bfc83bacbc6bc5ba0bc4a45a7298c98bc0e8f134f7bdc46c0d888b03b6c88688788588a000a9b5164c14be96342294d3b7a46930b49b5a06b0061ad7be04ea458f1bbe0008ec142,
  0x1141a8cc0a007a9ea9db3da8b17606c1787c100c953a98a90009473c78c0a8a9b0c4af20d0a51ab7c07ab20d3f320b3f210a8c90231090121070114197ac3157aea8f9478e3b067be884966964bc38c185bc5cb35a9788393a97020f13397bb89,
  0x1af53aa34387a1ad7c3c81b93c09b0386c8d08d9c1092f8d6c12c408d3b1186b84fa8a97003d4720a1343a17991a46c1117987a0715b37c2c81b93c098d9c108d186cb297c0c404c3aa0a9f9bf8658647bf48d7bba89c8790bae8c4ea8ea91527,
  0x13aa20d1ab0a57c909a48731188998ac13a13b11ae809e7c484e71e2b3a8b1790711aa7c5007c84a8aa161ad7c334207e946bd87c2856854c76b9271eaa198317907109e7c4c81b93c098d9c108d18d6c128d3b11a8a84f0a1342b03970bd78d0,
  0x18e2a7ca14a7b09e7ca0a57c91aa7c589c143a0f472856943b8d8d28519c0942b43891b18c759a494190e2778e78c490cb3da8baa371fb7fb589a3b7eb57bceb8fb8ec5686aae8bcf97097b87f000446a461ab1799f707103a09e7ca7c086b000,
  0x100010eaa6aa57aea84418011c07a8f8e39478804afaa49027ccb1090b8c1970c74b0ca7a87d3b020d9f71ab7cd02fc149538b3a90a93a239c032611a8e48e2b18c75a7ca14a7b8bca7a3bd20d1ab09f7cc02fc149538b3a90a93a2332611a8e4,
  0x1bb594ac17c5a591aabaaa7bdc699cf31b26f41e01ca7f91caa99129719abc168a583f3bd8943522b39bc17714210eaa6b5a06c8960370097d1086a84a8fb879c79ad000c1538637c17706d7d07c1a1d8b7aa3c4dbb1a8b1767cf012108aa7011,
  0x186b87e3bf96d8a7983aad30abbcbbb7bdc17a7fbb88b907cbfe41300cc070097d106d7d09ab1767cfb9dc1952714188f8dfb60bf2886bd08abb89b7dc0fbcc1ac757b25c43c18ae8b76ba3b83c74c0ac4daac98309e0a17d3c5a99a97a0003bd,
  0x19c0c01b18c00c75c1b8bc5933c996d9edaa193009fa617d746527b1d23230b348f32c00059338b1770717d67d387faad8563beab2ab1ab0aaf9b8aaeb3daac983c1a2d645a0668f8895b168dbb048d78d986c89c8998d18d48d892fc40b03b13,
  0x1095172006918487311b35be0000a6d272b400717daa3e0638f198e8efa0cb22bdaa50a5106c7d75921d588a889b03a14a1589c87eab4bf9bea357aa11ad930ab306e27d7d8aa702f8e9c14424c1ca23a93bba3200a93260bbbb995fa34bb87d6,
  0x19c38faa4ca5a8f3a4bbdb3482a99f3bc444c04000055ac153b08ed2b327bbdda62ab813b7dd41a274a4454d2469af4062414058f9038ab7ab62d245805f96f17479eb77b0083f86dbb32729370700361417dc051a3d84a8f1998000a57142ab5,
  0x120d1aaa6b3157e105013e0058dd000847a274527e005b144874c6813b055000a56ab934aa4bba23482aa37c2fba645841a6a84a8f8fc8fa8f49859f5459a3e7ddbdf898b0089d87ec153b0b1a2b327b1adbed03603c7de7ac3151a6a8f9c68fc,
  0x1abd74fabc0087ac3157e1a5945f06b9cb9c6c6f2a944c0419d29f5c1886f8c1a26a37c74b1b5933baabb35598427e27c272aacc1da279e703c03913e7e202fc1432618ea92b9eaba27ec088fb93d27b1a600925daa5c78a918bc58456355d2ae,
  0x193d9f227b7de885c1fc1e38631596f96e17493951c9cd9c8c70bf145004916f51b13e7e29f5038a7e2c04527e0459a2f7dc9e9c18b77b03b1893aa37ab5c06a91a8cb5b5933ba991bde98427caaca41937ab3a6e13a7e300aba49c5387a82a81,
  0x1c1f9cc9cbc1e9c79c638675ac6f2a9bb244c0409cd9c8c70bf1038a7e2d245805c45004713a7e31417dca379e9c18b77ba393aab5c74c71bde98427caaca41937ab3a6e5937e42aa886a644b534ac20ba28b337c2fba93a8f5841a28fb8fca69,
  0x1ab5905bac90695e88a9e988999da7ca02bf6a00a1406c7b4c13c8693a850b43b2d8c1b83c1aaa3b37abf99ba6f0701767e77de03d2c8ab987ec15abba542b327b1adbed0363527e641ba88c211c783f38993716e06dabea447de96f885174006,
  0x1395a6d930006c227d8a7f9ab1767e7bac906a02bf6aa2c86c4f9a4c1aaa3b37abf99ba6f0707e8286c083201c99dd9d8a8f9bb31f1c1bf8387a82a81abd7e63231d327a8921d12751cf1417dcabea87ba15937e4c18c0652a14ba91a8c27d7d8,
  0x17cd0a57c91aa7ea20c7ab856b8db25ae9b92bfc1ae20a7ebc7290932d79bb2a7e8c22a1090798a95ea80a7ba13a00aa2c1aaa352213c855b11be9850b7b2139b39b2a9ea9db3daac9837eac729a5009be799ec53b3549933ebe0000535523431,
  0x19ab93583fc1596da2937c2b3a539949930371777ed7c920c73a5d124939512a1ae7eb20f3f720b3f5b8b02c8e88e9426289a6032311032110583eb13b78a8a8ce84f0a134209f3878cd8c19704ae0ce4cd1258e0a063aa32c30f0a20091ab7ec,
  0x1b6ec599c3bd01ac757bceb99bcdbcf87fc4eaad9a483fa9ba9caa8c7931f1b0c2407000609e7ee30a98abd4c23c1791c9d69d5abc0083ef1068c93f51093f020a7eb20f133b7f8ab8542ab4402a943f2a743e84f9a1a7f8c19129708d0ac0bcf,
  0x186f97bbda87ebe2a5730fa28ab3ab827d7f10018ebab5143a0f6f688fa51a50bdaa7fb039abaffbd9357a573232b3a62a6e1777f0c83bacbc6bc5ba0bc4a45a7298cb4dbc9c0e8f1c2388a4c0a2ea2d76691ca1d1777edc46944c0d8dfc269c4,
  0x131f30f984c1dac4ab87f4009a5ac6e45f9e29e1a5e74f9c19f4bdf038ab7ab62c8885c1fc1e386316b00ab958e1c187ec27abba5431fa28bed03627b7f353816e7e52767dc9e993aa70aff38935527c176a6e036ac13ac84f3ba77d840352702,
  0x145b2dbac9b03ab50397f4b5bc27c2935bc2831fac8ac7a4009fa6e1427f5740a4916f4f35911c6a699ce9c9c2a9ca9bba4eb9cbf18df450047a03a45a524582cfac655d18055a17a93d27b7f3ac127d7f19e993a88ea70ab5b5bc27c2935bc28,
  0x100609e7f97f0071be77f790598a88999d95e9068409a4c2babca7ca13c13a00a7db5bc15c7935532332030fc1106d00909f7f87f50717da9e993a8b7a70b5bc27c29c7a31fac8ac7a6f9e71767f747091187e009c2b05c13a7e08dca084532c0,
  0x19a4abcaadaffacba96aca959b6b8a7c2400900609e7fc7f888aaa2a1409e7f98c0abcb5b526a9caa8c7932332030f1b0c2400906d7fa0a19ada3b9448df85b9c485eb579c386abceb99bcdbcf87f8b79a4aad83fa9ba9caa8c7931f1b0c2406d,
  0x1c1ba7088ac01aa2c00a1409e7fc06d7fa1ab7ec32128130e253b8c3222890083ef41300c9d4424025953418acda5f3f510b3f21093f052714051c1319c0b2d8c1b8351712caffab4c799450a2acc9494719460707ee94485bc5c880b28bcf87f,
  0x1c0da50a4aa51a4d86fa7f3237f09ab83fa9ba96bd9bdca78a62a6e0061777ff0048e88e9426287424c1ca23bbabb93200a900328395f3220b2c019529c0c0091cc1b00052a5283c996d38b2b393010eaa609f92000606c7fe33691c4990c4c16,
  0x1a5610709fab803600534c80405c13a7e04532c0a08000a57144a56ace04713a84d4002409af1698499c19f324716c9f25552b3038ab7ab62c8c41ab9af734c321319a56036352801704a4aa50a51a4d87ebd9bdc3222b3a539e727d800908704,
  0x1954a87ba15931d2323287ad0acf9bbacc9889ad8ea878c2d243177241176a0355a2c64beabd801c2c950889a010a5374a15856c61af22ab4402a743e2a943fae898784024716caf8ab94c010797b9d45552b387ebef355321319315984a41b40,
  0x19c69c7c6f2aaa6493d9cd27b1af9c89c9c7034c804898c2cac127d800ab5bec9fc9e99539c093a8e9b77af8ba3ac0a70c2042427e318262b5b528521ac2c29361bde3223212b3ac7a4010c09fa6e0058056a48864b534aba237c2fa480082956,
  0x199510cc2e32180a17e8719d39d29c1ace34e2bb9869f54527e0459a3e78386f8cda978c0000bdcb0abdda5603924480827ec08000528424a68321807457aa98a500020c8a2aa6009806c6a8b8bd300a9ce13b783bdf885c1fc1e9cb9cc38675a,
  0x11d2b5ca03987a52986ac655c17fafb244808898c2cac127d800c2fb0f27c950a018d3b0ec418cbab5a70b5b52a5213bac29c7a984c1daa6c2e42580b8051ab10f3232879d4b9eaba8078b3b18906ac0a93b5b52a5285214c3ac2c29a55a57984,
  0x12754f327b4f62794f524674588c86fbfbb1b9ed38327e27c272178a569e8ab816f80d005bfba94a49b5c98798655c17f9bb9adbf4a76a5284aac64522bd86fafb98887ea7538934f979ac7a6ca6bad1ab824580c7409bba879adba1a498df593,
  0x11408104928719d39d29c19eaaf889dad2b1b24420fa5610910603c00524680f0821708b8bd300a9cb9c79c69c3a4c27b1af9cd4b4a652aa9c99c8c2aa64a4e9e98aab7793a55416c83f9913193152b3bb31ad93716eac4ab824780e4f427600a,
  0x11777ff90b8918cbac0c31ad5c32ab5b5bc30beec7a98420fa41c2e14281180eabe16f80d27d77a8aa55416c24680fc2031826200492628332280824580c898c2caa99e988ec41b1893aab5ac0c31ad3a70b5bc3038f9dbc7a98420fc1d106c2e,
  0x11428111ab10432180a1777ff06c7fe00980620d137907ac0c22a70be998a95ea1090b8b7c5d88988a906c34bf5a80a7bad2c33ad552213dc32b5b4c33c9bf9bea35b98420f20aa62419812750a5103d2e427c7f245e06d14081010702542580b,
  0x1bf5a13856c61b0585199dae8be38c18d097b71f3e4a173b031f3152b327ebb3272a62ab8247815097b69a1391cc1ba0696d31a2b3930ac4a61814779348702a4d898890a50a51854b0eb03ab589c97b87ebe2a5730fad7a539e7813c7232d79b,
  0x190b84fb77b76b66b18ad252213dc4d2b320f20a09f1ad8167f60083f414280d10a7ce107011419812ad2c358ea2ab4402a943f2a743ea94c211c6a72a69bfa9bbba4bf8c2da03a52ac655a17aa70a0490595088a0a537495e98aa02a7ca7da01,
  0x1815abe16f80dc369e9ace93aac11777f027d81306c81431b26f41e01d31425c107011c22ab51ab12530e253322289abcc2bb8c41300e0083f442702c10a7ce419812a04a02950a01a10a8099da70905906bf798a889a7ba7ca7dbf5c34c86be9,
  0x1968c778a98c186bb0c5235168941aba680a581902a9534262878e98b3424807ad8a238e2a9332210f8e41aa7561ad816a7bad2c33acfa7dacca14c879c0ae810f9b2a9ea9db3d1ae09f8171c19c5bf4a52ac6afb24473d13e84d4a09879ea247,
  0x107c9abc37c7b8b606f2f4c33ad5c328e33190e4947b5bad9c54bb13762b320f178bfa1ab81c1053202804250261088fe02c8e8426289323110008819ad2c35b8dc5684f9708c18ce856a971aa7d4b1387e5235169598949450060a581b8c900f,
  0x13436b11ad10735a1dd5963329c69c957f2f23561d45923299e0b9f9d0a049dd9c595892d4c711a4930bb06b32495795e95042b03095d94faa94c1104be848f0b24c310f10701632127ac2f41d2609718c3ad8a7f851a8f9a884f90b00526247b,
  0x181e22895d38932097a99a35570435a7733567744930bbbe848f0b295742b030108aa701632127ac2f41d260b0f26231908fad8a8fb879c8c1990b86fc7b88fc33ad5c329ad87eba8ada352afaad720f1adbfa06d81d1a834870434d1b1899c0d,
  0x19a452213dad49ab935aff4be963b65a29a1e20f94587a177820004c77ad8934bb494607092181ec46c0dad506d81d90bbd0b03c7bbcfad487eba8894ada3528482b320f1ad177b5a06e27d81f30aa25c0ec23c1797100096da46a20b6303706b,
  0x1c2d9c49a3c6db7ec59bd09a1b6dc67bcfc88bcbc4e97b89c87e2b327c99599038982400597f97e86f87e27c933a2716f82300f8a610f010968c38000adc004c77ad8bb493494607078f27d81f885afeb2981c944bd8adbaa485781bc7b912c55,
  0x1b0ec4e97b87e2b327c1ada861428251d2323287bca95094fa32bff9d4c20b9eaba807aa58b3ad8a8fa933201c988b96f1749ee82384abbe8759d190bc69a1fad2c33c358c1a9700727631f766b9fb62bc3a89bc29448ef89d8ea8eb8b6890c26,
  0x1b7f9a3b7e8889a18abb7d883c88c3797badc87ea28a8627c826c8395094fa329e3a04958a339e4bc4a45a72b4d95ac0e8f1c238ef89088a4c0a2ea2d82489cbc3a89bc29448ea8ebc26c2d9c49a3c6db7ec59bd09a1880c3ac39c0fbccc61c85,
  0x19448eac2d885b589c49a3b579c3b7e86a9a1bceb8f881bc1bccb8d8d2c85b0ec4e97b8d0adda861ad8286e589abfead4c35c888cbc370097f691171f3e3adcaffbb13421ae17614382712eacf5167adacc8cb90a71f3e389a9110097f6142825,
  0x1adda8682b1808fa8f98f3b1e8f0a3d8f18f78f2a5a5622ddb01829899b0089d87eb1ab0a03c82a0581408084572c4bdf000b1ab0abdd142039829c5132ea335971dd35b2e445e06d1407dfa07ac98eb03781e143827afe27c826888bc3a89bc2,
  0x111a9deb62950957b4e94f42b0304c11044c310f108aa701632127ac2f41d260bc3a1db0f26293ab70ad2ad8c33ad38e33190e400925394786a85bc358cdb188e01aa757b7f9a385eb7eb571ad828bcf8dfbf20a534fb6dc67c88bcbb2d97badc,
  0x19140a46ff900b7885184484584384284fbcbb2d7873ed0001761af82e71a92d93693a00038e38a92e17a17692017882d0591427df14106da0745f2e403c82a35a1dd9d09e03561d459632e97494296fa0496ea88a8795827b1c99df952bca4c7,
  0x118b240009c6e45f9e29e1a5e74f9c1bdf87089d87ebdc31f246a5603c03935283013d52381bad4acfa8aaccc8709f817850b0e8cd8cb83f1ae0a071e82f423a6990e94090d93f27d42717882d38f11f4c738638b1143760d13891098d686b8d5,
  0x1abd83089d898aceab9ac10717da9e927d81393a06c7b4ab5a7090590695e88a98a889a7ca7da00a14a13c139ffaad31e27627b3e62473e41433e388ec3bb0385630e252c861ab3e90063c8ae871e82f8409121af82e0a182b8ceadd176752831,
  0x1aebb78c85b0e8ce8cd935176832add1ae833a1ca1ba1aa19a188659027561ad3eb7528318568d2af21ab3e9ae871e82f84097b1af82e0a182badd1768321c69dda699d8abe16f82313b9312bd9889ca9bb878b9c243177241176bf455a2c64be,
  0x142628910d01e41e26e008000a773210aa3230b39a59c092248f327b51b1893500039493831a17791683529683c002a392538cca779a5b5192d93630f07d9c0b18935adc00039437717792047a834820acf8dfbf2accb6dc679000a082f09f817,
  0x19ab9a98d5914b384b434fc848d2b24b109121768320a46ffae58428438407873ed1ae833adcadd83873a20f12e20d12d20b12c8408cd83f8ff1af5178377ce10d01e10b01841e26e41925d41d26600031a3193158c68360048e910b02cba9a60,
  0x139500083b6ff8448458428430a56a2ae48402b383883f83983631808e3140854843004802f7b3183531b718c2b00324c0087ad93451783747a8345d124939512a38b1141794274cd38f8d6b18a7f3891093800e737c0dc3760d18558d38cd935,
  0x1007c84a8aa1609f7568509708563bcae3ae2ae1ae0adfade39062339130e2526253921ab3e90063c83422a36273931ad3eb71e3e003a3ce3762f41af3ed7523e106e3d478683962b3a76213a261f39c61d39661b
]

def certLeftp7 : ℕ := 0xc82c80c80c76c73c6bc42c63c43c58c4bc48b26b18c28afcc06c0cc0bc05c04c02bf3befbe6be4bdbb9abd1bc7bc0bbdbaeb8eb05b97b96b94b6cb78b81b45b7cb18b79b24b74b57b6cb5fb24b57b4cb52b4fb4bb42b2db03b3db3cb39b2db32b25b22b1db18b18ae9ae8b03af3ae8af0aedae98709a099fa9986f89dacca15ad6ad4ad0991283a6a8adace7f6a4fa43ac5ac285b87d0a27db7e959125836521ea6b8b37b47d5a9590b7d2471aa8290aa28d49838d797198988fa9885012d899a93a90a8da91a8c86786b95ea007af7ad8859be97f0a187c9c595ea7da00a03a779c32b2a719919db9e779b8df9ed9c00a9176a4ea67a658b787ba543239f2a5723ea54a58a4d87b5b30d09e79929892789faa4188888388099f85688e32595a95495294fa32a309a8a1d971a2ba26a0c972a2534f0c43369d7a2296aa2047127608aa1e05c870056008950a019fe01b9599f89f38729ca8c11fd3299e39de8c58eb9ad2969c38828708c78de8da89889c84e9bc9a29a088190029c8fe9ae8828830a19aa91227d9a41099678c38ad8ac99f83c8b78cc86a8d28b786f99b95d9998749988b68df85e8ab97199132498a86f8f48cc96d94c96a95f1f18878882729781c98ee96a8f185e85c9639458bf8c70c13399600a695d95b95938f8e916e72194290d93e85088e8ff8c19376c231b8ee92c92b9298b335888d8b292391a91830b9169140cd8c391290f1b79088b58818588d385485283d8908f52e68f02d48998cc8ee8ec8e68cb8e18dd8d886c8d586b86284f8cf8408cb8ca8c732085d8548628a88538978911e787689188d88688087b17834203986f86d23e5b286886685120c20b86185d85b85785585385184f2a884a8444553bb3b63b53b13ab6282b38224af3804b83f427d14714212e1383f709f14c7eb8034237fd51d3c30012b31ad2c53200704223ba7f201320d7e535227735b4247df03923f03d7db3c909f3bc3b63ab1b10007d420a4c135500441910710a7ce0a07cb75620d4c14bb2b200051652600d00c7ad3c84227bc74027a1501463f12773f63f31321ae0037b47400ae0a10047ac1435c34be38878f03d37537e3873c33552b329777d3ba38f36179e79a79914206d38317814200800a0065b94b434816535b09f06c28010d45803b21300718b2e12d834f14035b3551420fc77d77c3530e677a34a0db77932014134e2b376527b38920e1aa17676f13b76531975a0020091781d07680b832d11c11106a0631415c538913f16e1753861ad13a7651b913a29c3950a21ad75c37c75a1a91a71a51a34ae3ba75735a36c35b10d00924903d41d38375048c5230002d22c83c945923e36537f37636d0033660fa2972683c33b43950a27472cf17a1782c527559048d16f38b3862b374574410606d1734922dc2d345b13a1cb1c71c63201c138931f0377400713150a102a4000052b91c30971ac08c0821a21bf3043032fa2fb3162081fd1ac73d73b4ae20e73a1ad09f27c5be62817b06f14521310f00700020e24345731541f42041e4212f50c53820c54552011f534635534c1734422b31ae1cb2ca2b85bf3831760a10703b73b00a113b2d32331b930a2126bb17145318017e2ae1aa0a26bb04e51b4ff1cb31c3ee1062b31b01ad14231c3142123093433da41c09f3b739421109e06b00e03422833831b4b44cd20e0a731b2283710960933093bd38328b00602f0b000432402723337a4be3bf17410c06b1777200ce2f51ae71f42700a42342442613e45306d00071b1713881762ee3e507c14213b4521780073770020a510910741224d0040030000a80a531e06b06e00627c27700207b0780950942ee06d0f34752683d76c01a61a24224250007066e547014212711111c37a38c09f12f3c05d010b10917a18000940700506a05e05d17d1852dc2ca2cb00171e3573527026ff02602a2792741431040fa1251ab3e921e05004f0662bb2d61121070f137d3743623b93b24743eb0053e13e03cd3cb00010d10920a00910927b00027d3cc27f3f814d14871e6c103d47b1753d86de1ab27400031a4b95b94b55222181f43672b30cd1ad1b000445600020c10e6d30ee0076c36ca6c12414086c000129d03a6bd3aa2472793d12a46b23d975200500a1060f00d00e60db0fc37134235434b3660037523ba3b43aa09e14100934c03917113f2a40370093d33d22a33550cf3461f20cc0cb0ca0c90a40a135b3a67865b20070e10d50d40f84b54bf0a00a53453c53ac3a039a3943de3c77ba13d04905104e2b23481423df4454444474464493e27866a200869f
def certRightp7 : ℕ := 0xc7caeb855b07869006c66c64c48b6db3b855aebad2a63c25b18a9ab24c06a8ec03926aff9c4be58f3887a42bc884d981057b99b25b37005b95b8eb8db828bdae9b7aaeeb07228886b28b60854b584ae0c2b5023e84eae8b2d000910b3a88e917b268ef8efb1c8ccb05ae9870af4af2af1aeeaea8b78ab882a9a840898acfa13ad0ad3ad2ac2323ac48df89d1439c4991a54ac388594d98334f071a493144bf5c2a4127e17609e899aa535407151d42aa158d51b08d888198aa95a998515178958b3953a8ea92a8d868866a10a8035730f8df88d97e17787d9ad88aa01a148df2969c434ca52a75a74a561439ad87b83c48d471a4f37da668403b4a6348d9f38ed24835ba59a4a9f986a4aea20959a2541c88d8c786a9718ab88188384059298ba35a34958a33a3191c93a99fa2c99999897398a98932c49806a991a212b300927c16f38613b89d13d9f7a04a029ff1079fa9f99f40389dc8915b848e9e49df1068ef9c532c85e9a09129be8dc8dd8db89784f8a39a388299f85532d10c8a588088131f9ab88e3208cb0360352968ea9a29a083d84f91285c8d388e9128a397597a13c84a94485b88788088399238b95a8b798589194d93098297c5b388588627e8a359183f0a28f285b85d94e8c78c396117149900617195e95c3c395895194c4c19439418e583d84f88d8cc17a24670e86190f8fe92a2514b884e92692491b91948706a9151ab9138b791058b03c1ac8824bf9008d28538518eb8f65688f155e8eb86f0008ed8c38c18a38de8d98d78d68d48d285100284f8cc71f20e3228ac8558541aa86289886f27d03687000088788187c55a84813b8700002440008698678622ab2a900085e85c8588568548528502aa84b8451ae3b23ac3a63a039a3940004133433864be10b2b352952751752010d14052b20e03d7ce20b52641903c30f2ae35234f09f51d41914110b71e2770fc31e3b002645706d0016ca03771e1423b93b23a63943c70a520d1cb10610842200410c4183421791ac2b337d3743cb45551d75210910741271f51603d16e00352f52910900910d10b51c20d0a409f17416f17625131470221e3655d027c0014c24c64cc3c900034f00527d71e3aa3831413521791aa0703891aa17606d2740081fd34a0db5503831ad06e4247067653d33d13cd24156255e3551423613571ad4be3533435bd4b834d5b94b434948c2b87503aa13a00a3aa2ae1ad1aa0097651400711762680001ad27703d1714924c74c345f45b7653712284ff51b7403aa2b314045958b04e0093aa17827d48738006d0070cc0cb0ca0c90000a14ba4c05be0003f83946c027338614174014313e4594560002ca38e5c35ca5c65c409e0a14be32c00371e3ba3b00a407155c24724555b1c71c632074038f38931f13b27310c09f0b80b035b35706a06335427727559027b38b35203c48d00206d48a42724113c55635348727717317127527958948548158558f38137d1ae13f43036271e5d020a1751c32123de3c73d83d73d23cd3cc3cb5d000910948b27727927527b07149830932d2b22ab2a90a55bd5b90062af39420a5913554526bb2121ad0a209e3ba3b414200545a5c727d58a3825be55727a2472432b31ae14234e45313f13d27d5907874c132020a1ae17438958f5bf3835b37bb27948a3bd3aa2b30a107010b1075c559d3894b871e2b317348c3885c417516f4863bf5ca32717042b17310648e10b38a5c64cd3c317610e0a171b47b30f47a1b017907027c27527727b52324671b6c147b00638a17806b71f30e17805104e17a1ac38806c17800e00d00c0032740006c017516f48d00207017642700a06a17516f17317147a00238307131b06f03c1a81a427327942642330e0096c036035635a4c24cc0035173c271e00402731f32024624514013b13f13d24124345e45855c03675235b3550391af10910742400552632031f32c20a71f38713f13d14145345b35735534f4c34c14bb3be3bc03d7530007877532130073e900445620c10e00442500200510f00710d52a5280001421442f500617b27300731e00426836735434c5272ad2a75c334c30e0073aa10c10745720e20a0094bb1aa54a23f44700923f14303803703c13b3b700900a03b03d23f27f78613a27a35434e34334d3493534c04af4b94b54bf0a00003bd3b73b00a200524435200124500544600124224914503b7523424ae3771a91a71a51a334600309f3b67ba5be1ae1a71a51a31a935434b3660030a33c83bb3b53b13ab1b162800000513f14113b45134c1442b52a92a72ad2ab2b17bb0002b2210534

def expandp7 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 2108 then sym :: acc else
      let shift := 12 * (sym - 2108)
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

def fp6 (x : Fin 5 → Bool) : Bool := (4293451776 : ℕ).testBit (tableIndex x)

def permp6 : Fin 5 → Fin 5 := ![4, 0, 1, 2, 3]

def permutedp6 (x : Fin 5 → Bool) : Bool := fp6 (x ∘ permp6)

theorem depp6 : ∃ x : Fin 5 → Bool,
    permutedp6 (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ permutedp6 x :=
  ⟨wordInput 6, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp6_false : (fun y : Fin 4 → Bool => permutedp6 (Fin.snoc y false)) = fp4 := by
  funext y
  revert y
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp6_true : (fun y : Fin 4 → Bool => permutedp6 (Fin.snoc y true)) = fp7 := by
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
    · exact ⟨wordInput 7, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 6, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 4 permutedp6 s depp6 nonconstant rotated
  cases b
  · rw [eqp6_false] at reduced
    have := lowerp4 k reduced
    omega
  · rw [eqp6_true] at reduced
    have := lowerp7 k reduced
    omega

def fp2 (x : Fin 6 → Bool) : Bool := (18446736106410999808 : ℕ).testBit (tableIndex x)

def permp2 : Fin 6 → Fin 6 := ![5, 0, 1, 2, 3, 4]

def permutedp2 (x : Fin 6 → Bool) : Bool := fp2 (x ∘ permp2)

theorem depp2 : ∃ x : Fin 6 → Bool,
    permutedp2 (Function.update x (Fin.last 5) (!x (Fin.last 5))) ≠ permutedp2 x :=
  ⟨wordInput 13, by decide +kernel⟩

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
    · exact ⟨wordInput 14, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 13, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 5 permutedp2 s depp2 nonconstant rotated
  cases b
  · rw [eqp2_false] at reduced
    have := lowerp3 k reduced
    omega
  · rw [eqp2_true] at reduced
    have := lowerp6 k reduced
    omega

def fp10 (x : Fin 4 → Bool) : Bool := (63680 : ℕ).testBit (tableIndex x)

def reorderp10 : Fin 4 → Fin 4 := ![1, 0, 3, 2]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem sameTablep10 : (fun x : Fin 4 → Bool => fp10 (x ∘ reorderp10)) = fp5 := by
  funext x
  revert x
  decide +kernel

theorem lowerp10 (s : ℕ) (h : HasCircuitSize 4 fp10 s) : 5 ≤ s := by
  have renamed := Rename.relabel_size reorderp10 fp10 s h
  rw [sameTablep10] at renamed
  exact lowerp5 s renamed

def fp9 (x : Fin 5 → Bool) : Bool := (4293455872 : ℕ).testBit (tableIndex x)

def permp9 : Fin 5 → Fin 5 := ![4, 0, 1, 2, 3]

def permutedp9 (x : Fin 5 → Bool) : Bool := fp9 (x ∘ permp9)

theorem depp9 : ∃ x : Fin 5 → Bool,
    permutedp9 (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ permutedp9 x :=
  ⟨wordInput 9, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp9_false : (fun y : Fin 4 → Bool => permutedp9 (Fin.snoc y false)) = fp10 := by
  funext y
  revert y
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp9_true : (fun y : Fin 4 → Bool => permutedp9 (Fin.snoc y true)) = fp7 := by
  funext y
  revert y
  decide +kernel

theorem lowerp9 (s : ℕ) (h : HasCircuitSize 5 fp9 s) : 7 ≤ s := by
  have rotated : HasCircuitSize 5 permutedp9 s :=
    Rename.relabel_size permp9 fp9 s h
  have nonconstant : ∀ b : Bool, ∃ y y' : Fin 4 → Bool,
      permutedp9 (Fin.snoc y b) ≠ permutedp9 (Fin.snoc y' b) := by
    intro b
    cases b
    · exact ⟨wordInput 6, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 6, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 4 permutedp9 s depp9 nonconstant rotated
  cases b
  · rw [eqp9_false] at reduced
    have := lowerp10 k reduced
    omega
  · rw [eqp9_true] at reduced
    have := lowerp7 k reduced
    omega

def fp8 (x : Fin 6 → Bool) : Bool := (18446736106444554240 : ℕ).testBit (tableIndex x)

def permp8 : Fin 6 → Fin 6 := ![5, 0, 1, 2, 3, 4]

def permutedp8 (x : Fin 6 → Bool) : Bool := fp8 (x ∘ permp8)

theorem depp8 : ∃ x : Fin 6 → Bool,
    permutedp8 (Function.update x (Fin.last 5) (!x (Fin.last 5))) ≠ permutedp8 x :=
  ⟨wordInput 12, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp8_false : (fun y : Fin 5 → Bool => permutedp8 (Fin.snoc y false)) = fp3 := by
  funext y
  revert y
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp8_true : (fun y : Fin 5 → Bool => permutedp8 (Fin.snoc y true)) = fp9 := by
  funext y
  revert y
  decide +kernel

theorem lowerp8 (s : ℕ) (h : HasCircuitSize 6 fp8 s) : 9 ≤ s := by
  have rotated : HasCircuitSize 6 permutedp8 s :=
    Rename.relabel_size permp8 fp8 s h
  have nonconstant : ∀ b : Bool, ∃ y y' : Fin 5 → Bool,
      permutedp8 (Fin.snoc y b) ≠ permutedp8 (Fin.snoc y' b) := by
    intro b
    cases b
    · exact ⟨wordInput 14, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 12, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 5 permutedp8 s depp8 nonconstant rotated
  cases b
  · rw [eqp8_false] at reduced
    have := lowerp3 k reduced
    omega
  · rw [eqp8_true] at reduced
    have := lowerp9 k reduced
    omega

def fp1 (x : Fin 7 → Bool) : Bool := (340282366920862225597306141354452058112 : ℕ).testBit (tableIndex x)

def permp1 : Fin 7 → Fin 7 := ![6, 0, 1, 2, 3, 4, 5]

def permutedp1 (x : Fin 7 → Bool) : Bool := fp1 (x ∘ permp1)

theorem depp1 : ∃ x : Fin 7 → Bool,
    permutedp1 (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ permutedp1 x :=
  ⟨wordInput 25, by decide +kernel⟩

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

theorem lowerp1 (s : ℕ) (h : HasCircuitSize 7 fp1 s) : 11 ≤ s := by
  have rotated : HasCircuitSize 7 permutedp1 s :=
    Rename.relabel_size permp1 fp1 s h
  have nonconstant : ∀ b : Bool, ∃ y y' : Fin 6 → Bool,
      permutedp1 (Fin.snoc y b) ≠ permutedp1 (Fin.snoc y' b) := by
    intro b
    cases b
    · exact ⟨wordInput 27, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 25, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 6 permutedp1 s depp1 nonconstant rotated
  cases b
  · rw [eqp1_false] at reduced
    have := lowerp2 k reduced
    omega
  · rw [eqp1_true] at reduced
    have := lowerp8 k reduced
    omega

def witness : Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [9, 3]⟩, ⟨.and, [4, 10]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [12, 5]⟩, ⟨.and, [6, 13]⟩, ⟨.or, [11, 14]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [15, 16]⟩], 17⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fp1 11 := by
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [FanInTwo, witness]
  · decide +kernel
  · decide +kernel

end PEqualNP.Outside.V_meta_109989__k11

theorem PEqualNP.Outside.V_meta_109989__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920862225597306141354452058112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920862225597306141354452058112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_109989__k11.upper, PEqualNP.Outside.V_meta_109989__k11.lowerp1⟩
