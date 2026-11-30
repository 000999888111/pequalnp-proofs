import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_75444__k7

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

/- Circuit restriction and renaming helpers adapted from PEqualNP.MetaComplexity.Helpers.Shannon, Support, Elim and PermInputs in open-goat/pequalnp-proofs. -/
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


variable {n : ℕ}

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

/-- The support of a gate: the union of the supports of the wires it reads. -/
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

/-- The supports of all wires, starting from the supports `L` of the wires present. -/
def suppsFrom (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

/-- The supports of the input wires: input `i` has support `{i}`. -/
def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

/-- Wire lists `w`, `w'` (for the inputs `x`, `y`) agree on every wire whose support `x` and
`y` agree on. -/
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


def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

theorem normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]

/-- An allowed gate whose NOT gates read at most one wire. -/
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

/-- The status of an old wire: a constant, or the wire `j` of the new circuit. -/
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

/-- What a gate becomes, given the statuses of the wires it reads; `m` is the number of the
next new wire. The result is the gate to emit, if any, and the status of the gate's wire. -/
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

/-- One step of the pass: `acc.1` holds the statuses of the old wires, `acc.2` the new gates. -/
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

/-- If the status of old wire `k` is a constant and some gate reads wire `k`, one gate is
saved. -/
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

/-- The invariant of the pass, for one input `y` of the new circuit: `w` are the old wires,
and every old wire has a valid status whose value on the new wires is the old value. -/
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

/-- The statuses at the start: the first `n` old wires are the new input wires, and the last
input is the constant `b`. -/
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

/-- If no gate reads wire `n`, no other wire has the last input in its support. -/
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

/-- Gate elimination: fix the last input of `f` to `b`. If `f` depends on that input and the
restriction is not constant, a circuit of size `s + 1` for `f` gives one of size `s` for the
restriction. -/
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


def wmap (n m : ℕ) (π : Fin n → Fin m) (w : ℕ) : ℕ :=
  if h : w < n then (π ⟨w, h⟩ : ℕ) else w - n + m

/-- A gate with its wires renamed. -/
def relGate (n m : ℕ) (π : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wmap n m π)⟩

/-- A circuit with its wires renamed. -/
def relabel (n m : ℕ) (π : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (relGate n m π), wmap n m π C.output⟩

/-- One gate evaluated on a wire list. -/
def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

/-- The invariant: the wire lists match along the renaming. -/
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

/-- Renaming inputs along any map keeps the circuit size. -/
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
def target (x : Fin 6 → Bool) : Bool :=
  (4278749499490303 : ℕ).testBit (tableIndex x)

def pathTarget (x : Fin 4 → Bool) : Bool :=
  (863 : ℕ).testBit (tableIndex x)

def permute : Fin 6 → Fin 6 := ![4, 0, 1, 2, 3, 5]

def reordered (x : Fin 6 → Bool) : Bool := target (x ∘ permute)

def fixedLast (x : Fin 5 → Bool) : Bool := reordered (Fin.snoc x true)

def fixedBoth (x : Fin 4 → Bool) : Bool := fixedLast (Fin.snoc x false)

def witnessCircuit : Circuit :=
  ⟨[⟨.or, [0, 4]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.not, [11]⟩], 12⟩

theorem witness : HasCircuitSize 6 target 7 := by
  refine ⟨witnessCircuit, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [witnessCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem pathRestriction (h : HasCircuitSize 6 target 6) : HasCircuitSize 4 pathTarget 4 := by
  have h6 : HasCircuitSize 6 reordered 6 := relabel_size permute target 6 h
  have h5 : HasCircuitSize 5 fixedLast 5 := by
    apply gate_elim 5 reordered true 5 _ _ h6
    · exact ⟨![true, false, true, false, false, false], by decide +kernel⟩
    · exact ⟨![false, false, false, false, false], ![true, false, true, false, false], by decide +kernel⟩
  have h4 : HasCircuitSize 4 fixedBoth 4 := by
    apply gate_elim 4 fixedLast false 4 _ _ h5
    · exact ⟨![true, true, false, false, false], by decide +kernel⟩
    · exact ⟨![false, false, false, false], ![true, false, true, false], by decide +kernel⟩
  have hagree : ∀ x : Fin 4 → Bool, fixedBoth x = pathTarget x := by decide +kernel
  rwa [funext hagree] at h4

theorem liftLower
    (lowerPath : ∀ t : ℕ, HasCircuitSize 4 pathTarget t → 5 ≤ t) :
    ∀ t : ℕ, HasCircuitSize 6 target t → 7 ≤ t := by
  intro t ht
  by_contra hl
  obtain ⟨C, hfan, hsize, hval⟩ := ht
  have hsix : HasCircuitSize 6 target 6 := ⟨C, hfan, by omega, hval⟩
  have hbad := lowerPath 4 (pathRestriction hsix)
  omega

/- Four-input circuit lower bound generated by the project LRAT link. -/
namespace P4Lower
open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

/-- The function. -/
def fn (x : Fin 4 → Bool) : Bool := !((x 2 || (x 1 && x 3)) && (x 0 || x 3))

/-- The rows. -/
def rows : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]

/-- The formula: `enc2` itself. -/
def F : List (List ℕ) := enc2 4 4 (rowFun 4 fn) rows

def c_Kw_0 : List Nat := [
36116792321511425,
36204796222388230,
36292800123265035,
36345456439066640,
36380803948609536,
36028797107044352,
36415825111941120,
36028994587459584,
36486408604483608,
36028797018963968,
36556811825840155,
36028797153181727,
36644815726706688,
36679707902607396,
36732819627573248,
36028797018964009,
36028797018963968,
36803222748266496,
36873625868959789,
36943590907285553,
37013959668248629,
37084835231156224,
37137637315831808,
36029346774777856,
36029381415669825,
37296044593119301,
36028797019115593,
37365803158493184,
36028797341925376,
37419249731371008,
36029501393766480,
36029518573469779,
37577657075892309,
37647278516916313,
36028797409034240,
37736064097644544,
36028797018964066,
36028797018963968,
36028797018963968,
37806467218145280,
37858384799596646,
37947273459748969,
36029759091865710,
36029776745463808,
38070478442594304,
36028797514131456,
38122267158249472,
36028797019209728,
38228885942554745,
38263004646604926,
38352091403782272,
36028797018964101,
36029957222170624,
36029965250068480,
36028797018963968,
38492897645185024,
36028797018964109,
36028797018963968,
38544479623315598,
38633703886588048,
36030076919218176,
36028797018963968,
38685217740816384,
36028797019277464,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
38792110907850906,
38827311809691648,
38896324024010912,
38949100594397348,
36030231538040832,
36030257308190888,
39054653018953728,
39107430306899968,
36028797018963968,
36028797757161472,
39160206134870193,
39232130412550144,
36030377567303680,
39355335873777849,
36028797019355326,
39406496739491840,
36030463466275009,
36028797019363328,
36028797841047552,
36028797018963968,
36030507246420165,
36028797018964168,
36030533028806656,
36028797019379712,
39672149916934144,
36028797019392208,
36028797018963968,
36028797019394048,
36028797018963968,
36030618970095616,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36030626675032064,
36028797019404502,
36028797933766872,
36028797018963968,
36028797018963968,
36028797018963968,
36028797019412480,
36028797941710848,
36028797018963968,
36028797018963968,
36028797945905152,
36028797018963968,
36028797019418624,
36028797018963968,
36028797018964191,
36028797018963968,
39969446692913152,
40039816389660897,
40129770201493733,
36028797018963968,
40162960739401962,
36030833823318016,
36028797018963968,
40215737297534976,
40250921670113280,
40340979563598065,
36028797018964214,
36028797019469824,
36030935912677624,
40446583199760384,
36028797018964220,
40514805525643517,
36031014300549120,
36028797018963968,
36028797019494400,
36031040082411520,
36028797018963968,
36028797018963968,
40637949762600960,
40708319618810119,
40763398287261696,
36031134617829646,
36028797018963968,
36028798164008960,
36031167841474834,
36028797019531264,
36028797019533312,
40974606479130903,
41027408807067930,
41080212330381312,
36031289312739328,
36028797018963968,
36028798239506432,
36028797018963968,
41165715343933440,
41218491902669093,
36028797018964264,
41253676274155520,
41291420446752768,
36031383847567360,
36028797018963968,
36028797018963968,
36028797018963968,
36028797019584814,
36028797018963968,
36028797018963968,
36028797018963968,
41394415037579264,
36031435412340736,
41520231835347252,
41573032863057920,
36028797018963968,
41587927808999424,
36028797018963968,
36028797018963968,
36028797018964285,
36028797018963968,
36028797019615232,
36028797018963968,
36028798356946944,
41658296553177088,
41675888739221504,
36028797018963968,
41693480925265920,
36028797018963968,
36028797018963968,
36028797019625472,
36028797018963968,
36028797019627520,
36028797018963968,
36028797018963968,
36028797018963968,
41746257483399168,
36028797018963968,
36028797018963968,
36028797018964294,
36028797018963968,
36028797019633664,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36031641672108360,
41925049778700620,
36028797019652096,
36031710425155584,
36031717596725248,
36031736206852096,
36028798457610240,
36028798466703360,
36028797019672576,
36028797018963968,
36028797019677019,
36028797019681117,
36031830742988800,
36031837855809536,
36031846445744128,
36028797018963968,
36028797019693056,
36028798516330496,
36028797019699558,
36028797018964328,
36028797019703296,
42453073184641024,
36028797018963968,
42485130832379904,
42502721483309056,
36028798571612160,
36028797018963968,
36028797018963968,
36028797018963968,
36031983884697600,
42590682413531508,
42643458972432758,
36032062784524665,
42749013685960704,
42784198066438144,
36032122943440896,
36028797019758592,
36028797018964357,
42942527779387782,
42995302693362058,
43086701270954381,
36032277637798290,
36032294825230336,
36028798730240000,
36028797018964377,
36032329201745920,
36028798756252060,
43347146413441439,
43382330785530273,
43473918434812323,
36032466708679080,
36028797019840512,
43597122100002816,
36028797018964399,
36028797018964400,
36028797018963968,
36028797018963968,
36028797018963968,
43685127796031488,
43720327531855872,
43808333258144182,
36032621403035648,
36028798894731264,
43966740279721984,
36028797019892164,
36032724532607430,
36028797018964426,
44160346932273611,
44195548483289088,
44265953541751249,
36032842879119829,
36028799008033240,
36028797018963968,
36028797018964443,
44437863949852672,
44473046320284127,
36032939384897536,
44525822878416896,
44600368365044196,
36028797019963392,
36028797019965440,
36028799074172928,
44719338993705451,
36028797018963968,
36028797018963968,
36028797018963968,
44736929110949888,
36033085486107120,
44864380067643392,
36033117756063744,
36033145645023232,
36028799145476096,
36028799159101948,
45035996274751488,
36028797018963968,
45093188058219009,
45123957203927556,
36028799191613440,
45211920320446983,
36033308932440587,
36028797018963968,
45299879064371726,
36028797018964496,
36028797020049937,
45410002025841171,
36028797018963968,
36028799258722304,
36028799272403479,
36028797018964506,
36028797020070427,
45568409009651712,
36033469943382559,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028799314367009,
45726818296136228,
36028797020097064,
36028797020101162,
36033573022597120,
36028797018963968,
36028797020104704,
36033590202466304,
36028797018963968,
36028797020108800,
36033635510487600,
45950789948014592,
36028797018963968,
36028799388745728,
45985974320103424,
36028797018963968,
36028797020125184,
36033676101812224,
36028797018963968,
36028797018964537,
36028797020131328,
36028797018963968,
36028797018963968,
36028797018963968,
46096432289021952,
46166835394114109,
46237238498038337,
36028799465435717,
36033841769630280,
46430849504272384,
46518853405149776,
46589256524628565,
46677260426728025,
46765264327604830,
36034073811165795,
46847991436279808,
46941272129358440,
47029276030235245,
36034202723129970,
36028797018963968,
47187683051813494,
36034280070308475,
47287796087390847,
47381291633742465,
36028797018964614,
47410941389701120,
47463720671264768,
36028797020299915,
36028797018963968,
47539695919300608,
47627702556197519,
36028797018964628,
36028797018963968,
36028797020320405,
36034503516356608,
36028797020325888,
36028797018963968,
47821311138126490,
47874110662902431,
36034615241415330,
36028797018963968,
36028797018963968,
36028797018963968,
47956299157078016,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797020357287,
36028797018963968,
36028797018963968,
36028797018963968,
36028799875284992,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797020360704,
36028797018963968,
36028797018963968,
36034663944290304,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
4194304]

def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 11 c_Kw

def c_P_0 : List Nat := [
63811617610914475,
45717962085173800,
38883771416653341,
46275594743984720,
63776509815584878,
46408687423324628,
50880061801336606,
42217168636490300,
48066660632961816,
46090937595594280,
70849600126524077,
48044261904839243,
36034752726329275,
52536179878124203,
48154570049019904,
45806000879436716,
63759957742154418,
48061856234183212,
36036926000688680,
52729736743436972,
48242608288653312,
45946738367792054,
63759957742176951,
48061856276136500,
36037011921022504,
52905701587108524,
48330612168548352,
46034699298014145,
63759957742197436,
48061856339061305,
69941724294796840,
69001633225603072,
46607604632842830,
47976703151233713,
41840086720268616,
69934775040760493,
70849604191905792,
48083166780281520,
62212003931195555,
46424286801758754,
43581000584967966,
47405883206761050,
43511052730907045,
36085164199442933,
48418056124573860,
53081646844099241,
48087504707771051,
43652110223773859,
45646915367680703,
68086835914635425,
46622980617099862,
43475864113488303,
36082941478914698,
43405640324872356,
48050316021409962,
48052586674128775,
38902211385067451,
48417418315141812,
62212002836511401,
46424286801758754,
43581000584967966,
47493844145371738,
38913941967972777,
47748794898823685,
48448942270417317,
48122955418306439,
38902211385066165,
46429501292128949,
48190179115194194,
46605388433912398,
48119775994491569,
48397489080795838,
48050318848950951,
44855016243421195,
57284642394347679,
47766404267317913,
48466534464866727,
46301597247996015,
69935004021152452,
48448883047934536,
36034727052988295,
48131631180692162,
47979502375316149,
47575140738091662,
48155468263361197,
36032501920446475,
48536251457696434,
37987606735465138,
39381691198153363,
51704934479952768,
41037090808629924,
37915147113473417,
36032501928837122,
48536251457704628,
37987606777418418,
39698436509213331,
51775371960396682,
41265823616305828,
37915310322249107,
36032501937227778,
48536251457710773,
37987606756442802,
39540081039843987,
51793032870122375,
41195480667097764,
37950451736282510,
36029761722929154,
47110837806815940,
42560928429093231,
47291019989592699,
43616495401447801,
48536251455767216,
69935006701988530,
48590591352971923,
47135585102875251,
36208406772820679,
42666590723023482,
42491282462513742,
48052337515692463,
52905702105429947,
45477212438362819,
57161371355612354,
37982503169673385,
37950172713743484,
42526472661064162,
48052354699755951,
52729737295312827,
45213329647696579,
57196590045459640,
38035279727810734,
37950224211377278,
42561665623087567,
48052389067882927,
52905702105429947,
45477212438362819,
57267010371224770,
38176017216174262,
37950301562766466,
42596858585111010,
48052414841881007,
52817723995338683,
45371659322096323,
57284645494340799,
38299162518487230,
37915142939499653,
60382567265954269,
46146545968628525,
40678108811102470,
48712842912221765,
46232272786559551,
41646005687630149,
36119535115962988,
37089606994323770,
38011458811236730,
48050190120125823,
53081650775820219,
44879078112852675,
51634479941360815,
44737867261190358,
48063272645038187,
48138047846707882,
47731323057471918,
43476022969291171,
47801657375672988,
38917517749533099,
52729738335453184,
39258467055508141,
38865597816087736,
36030207535523843,
48087633584018096,
57352197981401251,
36082958763096564,
48132221706255062,
38902211431213994,
44835267456366751,
48818342719404191,
52536177403961769,
38844949820471994,
38830254676401327,
56213287897205271,
42702317205090680,
37879146676451431,
42626787473314163,
49969059627190278,
47011348659308370,
46220052459129407,
36196618878462579,
48876487566989894,
36031581510599751,
36840743696463943,
48888729313575229,
37049663796958019,
37034781670354944,
48139025794916353,
48173504243404211,
48087599215899314,
48046917250822307,
38040140082661684,
43617193040280702,
41595626359347653,
38830333034628535,
48749332690991423,
45364100489812133,
45266621031708672,
36174079531710689,
45218645164442334,
41931138700150558,
36156875172085763,
41939805890701918,
45336929663108374,
50704344522618888,
48173508178837504,
38794492550961835,
43471659281478051,
38880150607972512,
48976707886291373,
36032027309093025,
48527489787341493,
61876186675290802,
41736371813890584,
56545474094476171,
38530092024694911,
48994291229688175,
50707930559087018,
38902211385065472,
48210684376081073,
43652110253140914,
36082941476305631,
57196591325370532,
47931493617875461,
43436569390295471,
39339779494328497,
40778767655778733,
36035543420156703,
42036727566637414,
40761357171876885,
36400492146346002,
42632853502042379,
48360920103868525,
57633825443165129,
44784906179756188,
38000490760008596,
52536177405333880,
48210684376081073,
48173508245963698,
42664309712714435,
57108538732972091,
44975937567953397,
57390251421734066,
41538813646694562,
68104491849335670,
39166958542291110,
47223100047500054,
46164226464561726,
59467891154121235,
43787878786095541,
42521208562072698,
36137554626189417,
50337592273998198,
42537923035277683,
40691088201174065,
36101476640643115,
36750077781443301,
40726281171587335,
38867512720910380,
48316297632547243,
68104493024537535,
46171107698965055,
36156878532045331,
45627011789867527,
50157086675688653,
42537950362822868,
54538800428220419,
36435693725102443,
40726203853766925,
38832682097391620,
48157873447895874,
52676953204167596,
48489994773189304,
51899729563388283,
44990900453888515,
61717730294359478,
41547677478666555,
56210840224211830,
44166275888572863,
42626799377513603,
38178213881149551,
49117436540377459,
46144311636542252,
45375200108685583,
42555560581243613,
49134975635394565,
68088485944240391,
54377552370860032,
39822302523710044,
45336929663107597,
36169578578399240,
45375195614606095,
46729341217839118,
58936711678462477,
40767512657297416,
45375195614605320,
46799727157598818,
49187823119706639,
36044451163947273,
40661978889345629,
46126719452084232,
36123161825140743,
38832397050976591,
48157873447895467,
52676953204167596,
46159965955412664,
57108530898006287,
45081507880337912,
49787274578134198,
39166958542291110,
36193469412549398,
49207623836789483,
54377568438067463,
36028824193870570,
48202591553215215,
52905699894979506,
36082942522755814,
50139487683004580,
47892725804415493,
36156880591171593,
42124824635559957,
49258120937684997,
52747335176640517,
49241931772715705,
38867520351023371,
47887339175082734,
57443066999953417,
39399309167888584,
54697191336442651,
36453268769012065,
36032468079354121,
48316297632881325,
36156880591172543,
49224322644474431,
57284642394347679,
39301023762092569,
40767515110302488,
36028843123301103,
54714795387709442,
36101425050699798,
36030217856994034,
48210684376081073,
47276298146786226,
49279435433327298,
57284644601999787,
39152984169203897,
43436572679338407,
37949945174919675,
47099790820115579,
47363604958395010,
38004665031348859,
36159554858089124,
48137982389637548,
50710524720552248,
48175482818003109,
52729738369016750,
48522920171768494,
43507070293529266,
45022038374857221,
57161369321297075,
43808248348612773,
61680903306361718,
51639561340945054,
36035519372929858,
38926440973308614,
48011724263627183,
41523444471650613,
49352295259421361,
36035725531360067,
48175482819975868,
52729738369016750,
48047931148569262,
42702325287360443,
39293730267822787,
43471817197758889,
44951652421442047,
57531114457476273,
47608149138303139,
42491282359474865,
48680768662899405,
51634475264975221,
47387835604168915,
42608326597263737,
44641435445841922,
50989413880204022,
69001487796810570,
41751242100320256,
37298157717150275,
37013968284066113,
42936609286539644,
60151228856552527,
37194838672267315,
46251998433470783,
47081689235197957,
49793052918803191,
42681351949779268,
41641109423748166,
36119532704237616,
36035781997044472,
37790739048552546,
41711950631217471,
46309356682594309,
46181449283868672,
40097583713097957,
37104646573017671,
48052320331629743,
43547131576203195,
48228276561087150,
43506851162450869,
38794387253967007,
43616690664094115,
37269682030206983,
50880067303906385,
44976004965701804,
49451661417003167,
48132226046617919,
48173512545098666,
48206312081545969,
38902211473167282,
38811996624079008,
38935830211127717,
37193557820144275,
50862407555398734,
39680748337934761,
38865735255069890,
57122353420165123,
70849604061855744,
48100707707228870,
52817725081627057,
38829605993650861,
43401273357431207,
36155647347468791,
55556815357886892,
39361031953867155,
38865602244652216,
56196013538736656,
49793234621976688,
47276294631987200,
36064902344055498,
61137018520717420,
40748924248762634,
47237599173569145,
51640848992432138,
69935004021977943,
49492208227973829,
47099789767525498,
47363604958395010,
49522092287470203,
36820446751519815,
41641109423747387,
36119532704237616,
36030157815096064,
48096446806069958,
43547130498216099,
48769244742941370,
43476529775552931,
36153316724263639,
49558971317533100,
55820522379970724,
48173504243291497,
48098439681923755,
52729736192297393,
48769244742961853,
43476529775552931,
36153316724263639,
57654280253880748,
43055510439225533,
49574789094670393,
36044898180381485,
48697965133580869,
49596088026908008,
36029295488598829,
48700198523411009,
37035279887373672,
36031120677543937,
36277364011317260,
49627592319334667,
36035695412494445,
48351585110981306,
42702320099013571,
45518812097698334,
62052248196885961,
44623810294208836,
42521546942534801,
38635662396336273,
49645202113343855,
51710671263596920,
37987602755295393,
48452138922408645,
37952987948537735,
44113525119078402,
60837641046590854,
38195806096554104,
47167067195488629,
40852243344517402,
42608328798392951,
50849106131171967,
48448883734678395,
47065233563725703,
47328386217657094,
47205369731357303,
38867804804606597,
49788163094879011,
52729734403625389,
48527378093011634,
68104265650571954,
41983918442314303,
45234709433872393,
46170881329784854,
50895822796110355,
36028824254202585,
59112754883768324,
42841518014353468,
57193676505367367,
42145846202527962,
55415973889041174,
45116733825636747,
38005782805607866,
44001273020402337,
52038660241206399,
61703487772767104,
42702317204897853,
44704917495728801,
56369397611000978,
38178265580140693,
49715570865867123,
51640448611222650,
48502613372568334,
37914908768490111,
44678639664717826,
47131762564289943,
41347092942407948,
40691253574128253,
49275716692681486,
70849601943728555,
48175465634273965,
52729738369016750,
48454810401118908,
54799988627484551,
41966348865169430,
40801226296778759,
43487962631019268,
41751247510964283,
48804377860913919,
43406143851506087,
47502578842172051,
55630146493469361,
37562023393194147,
41682452780405055,
49687222890926085,
61682508491659425,
41547746257506812,
51758946457052022,
42052085178587523,
49982398447747077,
37742492029368686,
51126599973989471,
41668794337061382,
52058085045363585,
49720906645474057,
47099789767525498,
47363604958395010,
49750790706047611,
36029295924637756,
48102966682311339,
52536179196135857,
41958766750354109,
40801226296778759,
49117462165232388,
41751247510965036,
49421478149634815,
43476529792335179,
47625649842367189,
50724553403414959,
39786235062584067,
38865821154387148,
36029760674490371,
48595109800590018,
47134983790529139,
47381214328507011,
51915506369712765,
36035698268375935,
48489556680604355,
47065238965981563,
36064920936893197,
60908095706910826,
38152076230152667,
42591740523432303,
40995232091973911,
47131976230261373,
47273416563347466,
37104698285120271,
48044260775178248,
43652108063838139,
48203992796082870,
48173508245963698,
48822879948175932,
43441336821920169,
36155647347989204,
54571180262205868,
46729341217880098,
45317542181538317,
36028824301416668,
49929599442421764,
37234566453850468,
50932879357807694,
39413808511998347,
57405000342938811,
45107739420326411,
51758949125363130,
47869303581323587,
56351742020223353,
38868775899529341,
42666832183814929,
38026585752449760,
36036133512573713,
48100707709868715,
38902211460581809,
48157925002058428,
48173508245963692,
48504915479460547,
43511729054159487,
48769159119321814,
43558314584611235,
46248373472319912,
55298829247482181,
46164226468280892,
36190034467496467,
42679162011937515,
40697422553107266,
37562023393194147,
41682452780405055,
49810368193236997,
54395177787203851,
36600852435222548,
45234703116086311,
42344426168654184,
49823986171431712,
37146657102057833,
45301782036986956,
42756237856254369,
57228889545919301,
36082941610526887,
61788160565242016,
41612899632652794,
55700567003618172,
39945654115053665,
59217190225723917,
43321497210122596,
61964237010250579,
48590591807467843,
37952986900097651,
44412661072613378,
60872876966688142,
38459688954329224,
47131977312704883,
40905037095102758,
47182330439152249,
37111499501113983,
68104446009484047,
46126791933890649,
40732637749442567,
49207623836789483,
40710641090044167,
46109120729727238,
49897857427187487,
36873223748577601,
50703932205818951,
51053932907636899,
48173512545097728,
49842385383676657,
43476529792334606,
47625649842367189,
37070379923028399,
43508270253120065,
41641453012823130,
36119518623963922,
57128378209235260,
47206621890875770,
38006821735680891,
60941798236100608,
43928626813212947,
47222850909638763,
68997517069662582,
42702325287358464,
47185398334212877,
42526173570525555,
51974939503804422,
40744459326980208,
37914920708822399,
47224239169956325,
41610530587394422,
47276294168809584,
49771552878377666,
42490981674013049,
47134860935150359,
42596147169315185,
47187673380081670,
38001848365070919,
48485021186525010,
47224240744196475,
36064902349846798,
42486018868103276,
37896756046563432,
38001848199688565,
70849600127938724,
48083115520658094,
52817725069041827,
48316332002618037,
52536181469342655,
48472402587120306,
37108699408918639,
48786768489433815,
43616691729899941,
46179996951994375,
55292638329450323,
37410505498982465,
46149591476909143,
36046880598264424,
60221664105572406,
48966365513144710,
46252056802436271,
36092011176376500,
61964238063673504,
45468630538643976,
61682521574804935,
41666046030770494,
51987696461421441,
49793498502334677,
50337872855483171,
46096502044506474,
40801221090496287,
42421607771161320,
40655821256465446,
36101476565145634,
54553562289574152,
40169765445605720,
57193677818953039,
49934270364234238,
42615097664258683,
43920026883061876,
50032194748319851,
51798210881796471,
38334329838895216,
37950344495654020,
37953191484283355,
42651159329796470,
56633457536016384,
38677599830157777,
42486213193808243,
41682743532947591,
48044263669571696,
43547130498217915,
48263521074748077,
52976089166109625,
48281018752191165,
37987605649175482,
49912273489877700,
43476529792333885,
47625649842367189,
37070379923028399,
36878249501563457,
55662471591150663,
46958486367694944,
46255211069796929,
36051388584806821,
50721484059086902,
49057317106776639,
61876185755293855,
45556660238682639,
57654281403167943,
41701187441758710,
51142292312329093,
41542582439541062,
60292121022520182,
40609681371654915,
54750018331427623,
36682001568321904,
40743538350174471,
42230334785382423,
60149834921489176,
45363093221054874,
42632708157480386,
43699900676008733,
42521208562072698,
36137554626189417,
38914432250516255,
48536251455766586,
38902209266938546,
49283773356681909,
55292631915309483,
48786768489433815,
43616691729899941,
36082941478920199,
57108553119316128,
43055246340679869,
50102554675882041,
48484066316235899,
42521208562071931,
36137554626189417,
37087559321250593,
48044260330906383,
43547131576203195,
48221584981068462,
55292631915310005,
48786768489433815,
43616691729899941,
36082958738481159,
57302203032352926,
36053648492575093,
42548010983127096,
48484066316235118,
42592006811470203,
42646171048024070,
36029295924639804,
49281643147287211,
38902209266938283,
36830100890471101,
43476529792334919,
47625649842367189,
38865830871579055,
45606113349267459,
51247867834903757,
37953253421465601,
36029762851611469,
49784850086099653,
60960930184712569,
44799818109037009,
47237504667544989,
41362416793778302,
47182331526087285,
50725189944324898,
55824940663571348,
55284084924124246,
36029295923159152,
48100707709868715,
38902211515115953,
48210684376081073,
48173508245963698,
48518212689820355,
47065232464964223,
48786768489433815,
43616691729899941,
46265965659119623,
59854896396741193,
40062364971810817,
51232167640379971,
39780932027834767,
38865828133901516,
44914208194198079,
57249393657505204,
39062282204213776,
50983850905805638,
43306071001559426,
49928671695691098,
36064921067778298,
60767169206394986,
40711534500110780,
47166955534703221,
36211453859191423,
61293804737991292,
38783290476946152,
49803994558225190,
70849600126308516,
48083166779235057,
52940896153741475,
48527446829273780,
43511722553141938,
48769159119321814,
43558314584611235,
36825472943430209,
55433532591424583,
37639229691560005,
46149582928942172,
50127750038393631,
62230463519524285,
49054190665509198,
60400581021276319,
40648440331749895,
46252127282543169,
39712823191366352,
37034981448502105,
46144767858899538,
60045549798637839,
43547972211464582,
57264115089384801,
42228162488563909,
61964238063674396,
36435693725106541,
51899727130259725,
36106066761111588,
50225970489809158,
38914431396739127,
49292715455676474,
38902209266938283,
48351482006590136,
48173508212401091,
46905744166656577,
55803275539335745,
37287385979088991,
42667764489485392,
48786768489433815,
43616691729899941,
42595709963034631,
38832314721815363,
49558562491726021,
57302214306207081,
48700162832742941,
50895821508057901,
43035486446082258,
68104460383909205,
46151237163862260,
54538800429744399,
36435693725110640,
40708353969694989,
42160009007648789,
60008994366511895,
49796255313451399,
50246021091959679,
51798142115969940,
51253304085953407,
48449836814434416,
40801221331005319,
50178303483169549,
56193187881947245,
50112460562887093,
47131762564288886,
38215685378394380,
36193468732691222,
44761499447386418,
38001865438586009,
70849600127938724,
48083166779235057,
52571374301315235,
48281087488389810,
53081650821966778,
48818843569984198,
43441336821920169,
36155647347989204,
69019102492836268,
37058567191284293,
55574398949801035,
46905709796991076,
37003301758392897,
43460123049443329,
57633834678386015,
45626915848071424,
38808390624888993,
44907785015065170,
61823370618987696,
41547772039918096,
50772529899715446,
41665598825689406,
59922307070290817,
40169696228200861,
52150183450366738,
41718032362277408,
46325216610783292,
47046464497646192,
46290438399957571,
37087027842865161,
46235042870986578,
41681224427852101,
46221647787190888,
48044263669571898,
43652109166852027,
48087504704592625,
37070382126446755,
50278995014097473,
43476529792334147,
47625649842367189,
41751241440639407,
46982888807880933,
41587972097923393,
37551242987321390,
37035171489700954,
44825353904290527,
38843576113479839,
46256842936279235,
49275716692681018,
37070382063518123,
50278995014097473,
59868186158440771,
47000618504220928,
36978783895236929,
37548899185121700,
41623160161237309,
37797499209316852,
46270149952015460,
37070378129600676,
50278995014097473,
41751242100320579,
50336221252160299,
41610805212367429,
36119517919312489,
38914432248711983,
48135892077903930,
55451167832085418,
40649590082517037,
38814971577425256,
46221684224916191,
36029295923159355,
37760891496520433,
55292631915310180,
48900574592784613,
57128142352419651,
51053935092926964,
52536179196135424,
46179996951243541,
41559738098528083,
37762314830755885,
46186491576267876,
40079982010178352,
50724557413696843,
44835192455885569,
38026559676021554,
52571374301315072,
48281087488389810,
48173506035682234,
44923143810964164,
61823371709509044,
41577502714237457,
51758946675450744,
43895743049380163,
56351745278618749,
38037459201972703,
42591877970776433,
49803995410700294,
70849600126308516,
48083166779235057,
48173508224985251,
48786768489433815,
43616691729899941,
50220626447523847,
56210843469727856,
36082942808406124,
61876190156175520,
41665555841401568,
50458423107789697,
36030183538444401,
45182663796828853,
56369396528580029,
48979884907412128,
36036133511201589,
49915752429509032,
69019103567386685,
50017379086375722,
41647654972223805,
68082731331465221,
48220182191892540,
57302212188433333,
39783191936395809,
50337867152073569,
36036133512657640,
49279435433433771,
52536178088700331,
47622556208173766,
43441336805138863,
36155596093602518,
37108701107620268,
50487643704800049,
38808388860751984,
43829747434492405,
50531786459145339,
48448883950539856,
37987604344743815,
49283953787228848,
52606567271729579,
48105191401951924,
41676652955392433,
46179996951767126,
57284642396028755,
39152984169203897,
43436572679338407,
45479400801929723,
43593498947384514,
44883132798044818,
38022524558451887,
44538081971032272,
60784782807666795,
47378551180761359,
42561667155255673,
36137557197294285,
49804411216443766,
50278993288641279,
41641315573836099,
36036133944674309,
48052320331856579,
52905707293775803,
48175482818878193,
52729738369016750,
50510424689183406,
43507070293528740,
45022038374857221,
57161369321297075,
39663252137646245,
38022522641332653,
47381223216351890,
42561667155255673,
36137557197294285,
51634479819635062,
44538081971032272,
56210805846184043,
46159965942478956,
36190034467496207,
39237464621347302,
49945294767285119,
36635950863891006,
36084665975231527,
36036133927899136,
48052320331856579,
52905707293775803,
48175482818878193,
52729738369016750,
50510424689183406,
43507070293528740,
45022038374857221,
57161369321297075,
39663252137646245,
38022522641332653,
47381223216351890,
42561667155255673,
36137557197294285,
51634479819635062,
44538081971032272,
56210805846184043,
46159965942478956,
36190034467496207,
39008766202769894,
49839638546606969,
36600714931223102,
36084665975217191,
36036133055485952,
48500620505469616,
52976085600967035,
48153484265913018,
52676953204167596,
48047982408215221,
57284642396028859,
39152984169203897,
43436572679338407,
45479400801929723,
43593498947384514,
45586820239821458,
38022524655017158,
44538081971032272,
42666592118509675,
48645584290806476,
42608327705131377,
38924216972106553,
49804411216444279,
49612294932986451,
40662637273060371,
46135877428593427,
56281280954068999,
42054309794846837,
50228835081256965,
41336330690795672,
54553561660781402,
44254287002913117,
37070381668435336,
40808367324305985,
55298830581769027,
48715541103372666,
55453974480955967,
37269855386902925,
46181551297413437,
37669879273367794,
41623157555087675,
48132224601154155,
52606567271730090,
48281113262396084,
43652110295094202,
48465882712464113,
37987604344743815,
46248373472319912,
57126149512870213,
45134293040990715,
57407869385987255,
39023068523663897,
43507067000293797,
47608149138303182,
42491282359474865,
48680768662899405,
51634475264975221,
39537330798446761,
51704933191644039,
47388016110227664,
37915311432806777,
46127639533517395,
56210806531028999,
44150899876821432,
56281283186062727,
37937715654433220,
50755796703148815,
38094394059544859,
36190033610842899,
42683585582480127,
40662638356187197,
36424810259563283,
36063981412725789,
44254287002913117,
37003474667898248,
43444602400784385,
60044891817362523,
46202106691977798,
46181552388282195,
36192102875527788,
36033804221684542,
40697867953891992,
36035608863870984,
42054369941696530,
50665495821215749,
36029263318779221,
48157152482513584,
52641760242144172,
48316297634484916,
43652110337043391,
48501067084552945,
41641314719504763,
40291063441250373,
69019113288608325,
50615513411344963,
55298512746312001,
37128944541622277,
37107617907293260,
40057888664850441,
50809569706509643,
44835192457271672,
57161368244584607,
45134310229252607,
57460697483728055,
38934749286654499,
43577332656853411,
36155593820289201,
47223572037669294,
48663159292787404,
38022522403715443,
39132676126146750,
52145081482118013,
36146480291778836,
37893586377646454,
44066495803957711,
56721456126432385,
46133515584272834,
40731744396244999,
38762475597375607,
54893988901268268,
49876127254071668,
54729570057756934,
36028824298727769,
41623594571830081,
51059636366848314,
36049183366568515,
41606263406940220,
38921079557326936,
49279435429381971,
47240150611315115,
48769227314526923,
43476529775552931,
69021318477859543,
52606567271729152,
48105191401951924,
47240149512718769,
48613131027311192,
57161368244720047,
45222288356121087,
43436569390296248,
36155593820289201,
69021318447749956,
50718273730914883,
36033825646716755,
55457779807853379,
50718272593736525,
41570929684903763,
43094992373807175,
40673163429414969,
36031119670982664,
36688831925277038,
50830586880790791,
50162257845305608,
50806233321992986,
54697190215385091,
36470860955056481,
37034252396173579,
36033797686951996,
50787158554454853,
52536177652802121,
48175482819752764,
52729738369016750,
48316357780812470,
53081650880701375,
48047931148569262,
37987604344743867,
50298791521819454,
55415957568453185,
46923301982998602,
50844787355437635,
40473668229951893,
51020916445338972,
49540963800283871,
57196591325370532,
45275073525168645,
57460697521499323,
49303856032920095,
43436569390295417,
39287037279156401,
48155467184093609,
48645549923230411,
42596860134060401,
39379087105690276,
51969108052675456,
41138400251375827,
42608332112479626,
36079643337648601,
40801218679926890,
44518188404449743,
56721456143223950,
38324992724986336,
50138987691782936,
38516270929883288,
40680358308193057,
42177523842344982,
50859009876101123,
50831160339085320,
50771049178084165,
52536177652802121,
48193092190036657,
52729738369016752,
48105277322289849,
70849601918699953,
36592703421274820,
36156877389757479,
49762344688450285,
57126152327059620,
45063924296813051,
57284646770060469,
49303770091620885,
43401344032678265,
39146231025199272,
56213289667250599,
47608149137656250,
42491282359474865,
48680768662899405,
51740134781374837,
41248214243627216,
37950272466597264,
44483064205889538,
50121352585450637,
36028841474398568,
50760684454605644,
50718274807259451,
52571370614826835,
48210701560148658,
53081650821966770,
48047931148569262,
42702325287360443,
50639717603179203,
40696542844287299,
49066920422955686,
40637988498580528,
41981941079098187,
57161368244689678,
45134310229252607,
57636705243518135,
39023154433956005,
43507067000293797,
48613131266387975,
42526474193232508,
47924321847057102,
52145081427525745,
36146480289663621,
56736131891218806,
51042192281784322,
37087037522850633,
69935005611466752,
48100707709868715,
52676953233533361,
50743941982417586,
36139271221567547,
50443516132440659,
57196591325370532,
38941886549178885,
43436569432244643,
36155593820289201,
47223572037669294,
48663159292787404,
38022522403715443,
37038818734099077,
36031512781664316,
37111335150539594,
50739133391475788,
50901514593124740,
36029263318248271,
37269736849005380,
37105392047767869,
37091615994658817,
41753447258763846,
50751974182898502,
51059640302403643,
48193092190036657,
52729738369016752,
48047931148569262,
50901470368112571,
43048560291879742,
41570934054487121,
40273454072740570,
46232344655911491,
48891445002262758,
57128143015277379,
44834339231518777,
50809569706508447,
45028722725954304,
57267011625946291,
39023068523643402,
43471813933885861,
36153327478458553,
48155465855994286,
39132719142396619,
60959404467991421,
36064902460434889,
48132221274028881,
52571373949281194,
48228310930256562,
43547130498216885,
37797421802969771,
50703932205816932,
38897691242727859,
57161368244584877,
45222288356121087,
43436569390296248,
36155593820289201,
47223572037669294,
40808624452504228,
51229866667185534,
52571370365774659,
48228310930256562,
43547130498216885,
45028722729671339,
57284646770060467,
39023068522048163,
43507067000293797,
48613131266387975,
61311388770181756,
46274762362319119,
48535358740103222,
51059644668664498,
48153484264835758,
50901471257555884,
43057564228903760,
41559900192147513,
37762246035781677,
50756741591979108,
47623468528372147,
43441336805138863,
49543249673403094,
57143751394474142,
36029321694584999,
48135943340546731,
43547132624735146,
50759386772929210,
55647747354255685,
50967286341306456,
43406143893313855,
48821952861514453,
43558313439789481,
44907785013785076,
50706998891019440,
45430206254264633,
55330711058243015,
36119463994349892,
49803911556682050,
44606046135878398,
51036187415647374,
52536177403751235,
48465882713574077,
43547132633126791,
48228310930252465,
42702319021028277,
51018295977585477,
43507070293528740,
44951669630679557,
43581644795620529,
36155559399234047,
48155465855869358,
48680819896869579,
42491281239599477,
45654935446723278,
57126152665740492,
40803704707463332,
37950129588510078,
38756496398969592,
68082287560848537,
69021322031259648,
49612294929918789,
55647743801160723,
37579632761502545,
46150500841335105,
36123478462159510,
36192890552744258,
49190014474526720,
51076877486870793,
47242734863604507,
51000257655341110,
37109263819248198,
38397884831481857,
60996158424396934,
36985940418937122,
52817725085822976,
48351567926911673,
52606567271730115,
50744019308614324,
51059640302403643,
48047931148569262,
37987604344743867,
49540963800283871,
68104457041909924,
42626347826277206,
42667531253007691,
45212891965807320,
57267008353717432,
39029804481984689,
43401345349179813,
45415896975815199,
57337449131580609,
41983918442314303,
55556810753568777,
43336857397936211,
43593498947367764,
48630268425505426,
42561667163646319,
39590176146303695,
51845833888756617,
41226309629399248,
42608332112479630,
44174889699207646,
56615860060492932,
38604059957291488,
50121352602239778,
36418096383712087,
36084575885116445,
50796002684184929,
52747335175877442,
48351567926911673,
52606567271730115,
50744019308614324,
51059640302403643,
48047931148569262,
37987604344743867,
49540963800283871,
68104457041909924,
42626347826277206,
42667531253007691,
45212891965807320,
57267008353717432,
39029804481984689,
43401345349179813,
45415896975815199,
40801223729769665,
46126790537681668,
43593498947315719,
48630268425505426,
42561667163646319,
39379087106222799,
51845833867752320,
40892058094555344,
37950229516924290,
44518162598940674,
50021934226689166,
38604059957262786,
49874855839187746,
40486495563828031,
51020917824056668,
41648075775445472,
52747335175877442,
48158088248550073,
52676953204167596,
50743924798368437,
43652109854957627,
48501067084552945,
46274759798167931,
36046916776688210,
59939888498919480,
44835192457173228,
59869431024058527,
48839150028749032,
57284642181979259,
39152984169203897,
43436572679338407,
45584953918196219,
57337449139973318,
41983918442314303,
55415953006129161,
42934512092614730,
60204097735535434,
36158832527632565,
47223572037669294,
48663159292787404,
51951462121896307,
39748471436869822,
42608332087301006,
44174889699207641,
50021934226689156,
50654827748311170,
60167452882520329,
44480366691770509,
36985942674326929,
37073925046933504,
48175482819924656,
52729738369016750,
48351542152901302,
51059637731601347,
48047931148569262,
37987604344743867,
51068185844265811,
41718031193212989,
46135674348796479,
59869435365095431,
49546322793265652,
57161367593586852,
45222288356121087,
57443070950534328,
38934749286642207,
43471813900325283,
49320753191798969,
50796004032299121,
37043226961664384,
41648077832413501,
37480771057471493,
50739133404064856,
38996088620491167,
43593500511963565,
48630268425505426,
42561667163646319,
39590055761390287,
51845833888756617,
41248179858731219,
37950177977316752,
44641307901251586,
56527820265536658,
38516219377664130,
51165302265346849,
46327424220246798,
51140995144362821,
68104457041910594,
49533646268394326,
36978847397633095,
68104457041909760,
51167039557499455,
36156872957000462,
49152602168376045,
51200022780797195,
48132224521416869,
51217361185782698,
49986259109282167,
50033150591500297,
51799265663746912,
37987602755382135,
50103485530360589,
51249783603467387,
69021318447739149,
50612129409129284,
43547130498216790,
48228379666502320,
53081648205015989,
51140557163303622,
68104457041910594,
50278948755598166,
54641591968643395,
42230403546820643,
50158452500804376,
40438561225914737,
50880043781983579,
37562023393022375,
43616690664829247,
48804343491402452,
38814961267816871,
45329997477273607,
57281787441745086,
41718375383806265,
55559677333746566,
36119481287444800,
51232169917622592,
41917379854622933,
38006545134058389,
40733353009469883,
48060369716903990,
37073920764536763,
48135892078791342,
41753451227882410,
48527575699270325,
49793273884764850,
46483558442341211,
37013968284989215,
36372025107421994,
54659175552166935,
42069652769165351,
50070431407465234,
51204970469996913,
43406143893313701,
48821952861514453,
41577371443659177,
45083706872651783,
51618168653749430,
42967799057502388,
41676465594567758,
37797499209641989,
51232168743828580,
45152098725511357,
51811742926308797,
47851711504361806,
51288253697743223,
48132222586423455,
61682510724477866,
43829747433853746,
36035971183250276,
48157873449644860,
52676953204167596,
49279435431324341,
38920513268685227,
45028722728073719,
57284646770060467,
38935193482787492,
43471813900325283,
43618493887498425,
42702317204255096,
48663159292787404,
51334051983161715,
38939585144684963,
51355946849838256,
39027563258970533,
51373573395623090,
39150742929408423,
51391217121277110,
39291506191761833,
51408852256996537,
50718272595321261,
51059640302405459,
50761534166653764,
50708062215528773,
51068185844265811,
41718031193212989,
49541015352471715,
57143750922180766,
36953006861328551,
41676353933781309,
36029261980325893,
51372905568787268,
43407397982255527,
48522920171752297,
52536185705552562,
48500620505502392,
36176930908019067,
51006914952721244,
37109263819248198,
36512754001100801,
50070431382285347,
43288546935204073,
43593498948752210,
48608621555452562,
42526474193232508,
44880873661373134,
38022525934935215,
41230570487532165,
51634476358317454,
37929691421358279,
51439569623430266,
37073917181014447,
48149223364203206,
69935008023167914,
51000703791651524,
37109263819248198,
51246110278270977,
40801219771044109,
36523645988256619,
60132251321183267,
51147205768810908,
38919579188368194,
48645549923230411,
42596860134060401,
47931553785149943,
60765740052260977,
38917128193863975,
37950455074405239,
36064902353506412,
48237774360511341,
52606567309487030,
50738659795311427,
43547132746393659,
51355193896160105,
43652108047303077,
48526588389446320,
50708059400837810,
38899999866452844,
38814960176839854,
51068185844265811,
41718031193212989,
51265944453923677,
40663059279247627,
42441475388620804,
55630131582470947,
36348162554329175,
59938599789577238,
42826579921179132,
41587972105165898,
39783356168347747,
52163706906281164,
40328095120549910,
57281784799069524,
45254809022753286,
61682511596096958,
42265484772225337,
37953253175657243,
44298035003668613,
43652106271437678,
51337618894175080,
43547130465044899,
51147824110064304,
43618554022128450,
44887958025494535,
38006655892848805,
55634046462180000,
51059636595027968,
51474742130737570,
51531115690319926,
37533705706668347,
55634042825603954,
51492328809666647,
51583952377996378,
40509018535363135,
60208019787619189,
51527515346022655,
69021318705289531,
51562698652760875,
51657623939455037,
51059636366969206,
49540965338848100,
56195929209278628,
36029768375454496,
50718739906532038,
68104464759506771,
49581758420634272,
52165122931876704,
41857730460158285,
48047089049555631,
47926948723509576,
36029771415984559,
51563207610512188,
48173508178837565,
49541016969786232,
61682511110496414,
43829747433853036,
38024359084542843,
50753461332730637,
41648282046019909,
36875945151945585,
36035973359872321,
42591149954841468,
50725943180098430,
38833645675174641,
42668708293502976,
38921615215659898,
51059637035464704,
51791400753957632,
51830939127744676,
48168817896981683,
36039177431677870,
45220072889066368,
38921612114123652,
57446229170041526,
52852914751537152,
51791400842048021,
51919209392103588,
51635861279736913,
41577904695120195,
36119515620829254,
55475919310711688,
43583620383880046,
57287883657854976,
51949727194566844,
43512976893249965,
51372803266255718,
51984971708330407,
48047957559214769,
36034264027142075,
48613132310770570,
43601219499570061,
51640886526462843,
57129509293150208,
51967321305807012,
52074327429613998,
51830277558764411,
36036497430115507,
39381692779950986,
43601219500645266,
51957585991293828,
57446228771491840,
51967321393897674,
52162649225179566,
51937600209945993,
36044460320686925,
37919057571984269,
51799244270249984,
52178423838982608,
36031128755369759,
37936675446913942,
37987603204323328,
54385375581539194,
52290609492051968,
52038617899467899,
36038670734441335,
43864960081814426,
37936673033841566,
56285368044768147,
51711269259759616,
52248797415014851,
52375996075905132,
52091394457601156,
52393547484932992,
52029950663852815,
36035544022737270,
38019930492496797,
56531648041782180,
49881862437057421,
42616087679662080,
52354349004566645,
52478643592260743,
52030027994235672,
36028878254510454,
41983919076703138,
49969839955528617,
52442370586725288,
46291968906099475,
37936675700891648,
52020561674269588,
56630558331509110,
41336330690156973,
60208019787627435,
52462230519692184,
36195170233688859,
50830715688340393,
36033783125594919,
51620502482074539,
46222277244330561,
52565453249013769,
37109513145948740,
52583045414089327,
41648282012453185,
36119553189223287,
41596019529677743,
52600637394616414,
41718700031390012,
51148605168434091,
36986321723291648,
52635821745738156,
36195168010684683,
61211353218042793,
47225230608664576,
52671009397776685,
36037966459601158,
56619815284519858,
37936679035443200,
36124929042445204,
49846664673730560,
52741377143718227,
52795457559882898,
52495130094993410,
52811742536581129,
50216276598835200,
10127236021]

def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 11 c_P (by decide +kernel)

/-- Every circuit of AND, OR and NOT gates of fan-in at most two computing the function on 4
inputs has at least 5 gates. -/
theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 4 (fun x : Fin 4 → Bool => !((x 2 || (x 1 && x 3)) && (x 0 || x 3))) t →
    5 ≤ t :=
  size_of_unsat2 4 4 fn rows (by decide) unsat

end P4Lower

theorem p4_agrees : ∀ x : Fin 4 → Bool, pathTarget x = P4Lower.fn x := by decide +kernel

theorem lower : ∀ t : ℕ, HasCircuitSize 6 target t → 7 ≤ t := by
  apply liftLower
  intro t h
  rw [funext p4_agrees] at h
  unfold P4Lower.fn at h
  exact P4Lower.lower t h

end PEqualNP.Outside.V_meta_75444__k7

theorem PEqualNP.Outside.V_meta_75444__k7 :
  (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4278749499490303 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4278749499490303 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_75444__k7.witness, PEqualNP.Outside.V_meta_75444__k7.lower⟩
