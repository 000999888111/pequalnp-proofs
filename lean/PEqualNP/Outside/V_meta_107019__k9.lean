import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_107019__k9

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

def fp3 (x : Fin 5 → Bool) : Bool := (4291348480 : ℕ).testBit (tableIndex x)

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

theorem lowerp3 (s : ℕ) (h : HasCircuitSize 5 fp3 s) : 6 ≤ s := by
  by_contra hsmall
  have enlarged : HasCircuitSize 5 fp3 5 :=
    widen h (by omega)
  have rotated : HasCircuitSize 5 permutedp3 5 :=
    Rename.relabel_size permp3 fp3 5 enlarged
  have nonconstant : ∃ y y' : Fin 4 → Bool,
      permutedp3 (Fin.snoc y false) ≠ permutedp3 (Fin.snoc y' false) :=
    ⟨wordInput 7, wordInput 0, by decide +kernel⟩
  have reduced := gate_elim 4 permutedp3 false 4
    depp3 nonconstant rotated
  rw [eqp3_false] at reduced
  have := lowerp4 4 reduced
  omega

def fp6 (x : Fin 4 → Bool) : Bool := (65248 : ℕ).testBit (tableIndex x)

def rowsp6 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

theorem rowBoundp6 : ∀ r ∈ rowsp6, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp6] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap6 : List (List ℕ) := enc2 4 4 (rowFun 4 fp6) rowsp6

def packedp6 : List ℕ := [
  0x19a4005b3213d06bb31b3044b4b1b2fb2eb2db2c13eb2bb2a4c3037b2909db28b2734a03c03ab260cab25b24b2336132d24714399c363b222b0751b210005b23aa1ad0a59907521ae739b200a52b2986b1f25820f25921125a20b257000212b1e,
  0x172db46dc4b441af9a6b4305810b05910d05a107057431b42b4149732d206b1ef59b3d71fb3cb3b9a41af1bcb3a2b29861a715e1a915f1a515d1a315cb39b21b38dc2b354be60bb205c23badc11b00a59a51ba3533bb2b07510005c24bf0a51ad,
  0x1430058b4a005458b56b55dc6b54b53b523201c371fb514cd4c34c14bedc51ab9a9b4f03eb4e426466b4d10d6dc002b4c9a7dc3b4b32d323321211b47004b4ab4905ab4810b73c43149b00032db4710e1080099a700b2b56c32b372e2af72c2b1,
  0x1b6adccdcbb6755e4f7dcab64dc9b63b62b61b609adb56b55dc8dc603b4a2b2371e361b5eb5ddc7dc532d9b0062144b5b05f13f05e13d05d13b05c000142b5a009b5924799c2436ee2456ef2416ed23f6ecb2336132d1439adb5845db5742503a,
  0x14464a3b72b241429b12452c82412c623f2c5037524b5fdcd03b4a2b23516361352dc732c13e0060042479b2001b71b2bb5ab2edc7244b7014413e03a0361429b1b5845db5742503a430058b4a005458b6f32029f31f299b6e55b4e6b6db6cb6b,
  0x1dd7b88b87dd60a0dd5b8351720fb38f5bf5ab55b1edd0b7adc6b4675271e5d05c65c4dc50a49b5009b6db6cb6adccdcbb67dcab64b79dcfdce249b78b774a2b75b23b5eb5ddc72469b46ee242b766ef2416ed23f6ecb59b23246b75b74060b73,
  0x1ba473f13ab5b74213d74013f741143754000244ddf144009dde058108ba305910d05a10705700010eba2b6274113e9b22432c7005497dcd32d9b02469b4ba1dddddcb9cb9bb9a1acb999a61ab9a9ddbddadd9b92b914cc648b90b8fb8eb8ddd8,
  0x181e16f81cba4177704b20bac2471412799c670527aba7702277703273701ba6000ba52780701779c4bab755175748000278baa172ba90090719c39a62ab72a2ad72b2a97292a7728b460a4ba8708276ba770727970927b70a273706ba6000ba5,
  0x170b27c9c0b2038134dbc2bc181d17381e16f81cb2317ade714127c9d0007ddbb8eb7eb36b951ad163de6b92b35b8cde5de43aebbebbdbaf0a19cf007f5cde2de1b36bb61ad199bb5b35bb4de0bb1bb034c320baf09f9cc830baebad17181d173,
  0x157438957dbcadd049915748b11848d121bc9b46bc371e32c32232031edc1dc506b1779db752bc81ae739000bc7dc12b29dadea831bc6de9174bab9c40719c32799c617181d17381e16f81cde8000bc324717814103900927c9d9561484100070,
  0x1bd5deddecbb13b5bd0baa16e06b09f9e3752bc81ae739000bc7bcf70b27c9c0178bab9db1750cf1730ce1710cd16f0cc47a52cbcedebb46bc371e37732c32232031edc1dc506c0709dc9a50a49b55c33bcbccbcb5d14092b29dab803955b3387,
  0x11096d410d6d9b4b008bde42251a217df143a521226000319312df020d9e7b4145800343ab56bdd00031e319df0bdc6dcb55b4020f6db20d6da20b6d9b4b008bdbb4900f10f01010700cb4ebda41241342446400032030edefbab121bd9deebd6,
  0x1bedbecbebbea487105dfdbab121bd917111ebd6bdbbdebd4defbe8be7dfc3131774c11c3be5b95ddb1ad16eb92dfbdfade5df99e3be4b83df847d537f5edf5df4df3bcef5dbe006d539b46581345bd0dc1baabdf06e3789ea6d610ab4f6d3b3f,
  0x1b20389381320bf8bf71719ef10216e9e3e01bb13b5383bd0baa09f06b9ec007f5cbb61ad16ebb5de2bb44b15c7bb209ebf65c9b83de1e00b7cdc2df2b46bf50a45b59eb004bf4bf341c43941e442dff434bf251e22220eb1f9e7bdcdfebefbee,
  0x1c03c029f1e03345b2cbfa1409f4005f5fc00345e0213c0379f34a5036bff740449064000345240bfa13d9f20b213ebfe0a345f51013b09be0445b4fe03cbfd4eee03e02bfa55c9f1dea32127531e27731f2792fc590582bf9ba648d11e4850fa,
  0x1c16be1c15be045909db27320244c1403913f9f79d01770dac13c12c11c10b3ac0fc0eb7c310267c0db36246b762663524e7e07b5954c4aac0bf60b6b449066000bc33ba345c08c07ba9c06c051419f674113ec0409be0403cbfd9f313d9f2243,
  0x1e15b6ffaac2cc2bf64c28c2734c4ccf63c24c23c2213ac1ae0ddc8de8c19f6252a51fc1ffa9bc0ba914010a09fe091429f929fb6ec1523f6e345909c13cc1a9f724526624326524126454c4aadc8c17e08b32b27bf5bfb039c19009c18b59c17,
  0x122120b220b203b2c3cb5ec3bbd0bf8c3aba9bfb10a09fe0951f9fe3703789eabcfdeb5b59eb17970be1a000bc7bf5b34e1927d9fd084c39b242469b3b2334d3191439fa2f5c38c37baec362772f2c35c34e18c31e17c30316434c2fe16003467,
  0x19febf251e22220ec3d9ffbdeb40e0820da00b20c1ff67319e0ac46c45c44e09a0122652043adff460424039c43c42c41bdb10fc40c3fc3e320319b1fa0046152823cdf143abe0bdd000320319c3d9ff9f952b24020e008ba421322421122320d,
  0x1c4931e45b5b35be423034e1dc433424a0b4ebda10d041e1c42446442746e30e9e4008a01e16e15b6ffaac2bc2cf64c48c28f6345809bc24c22e1bc47b3fb3613fe0ddc8be1ba4c0cde8c19f623b2c3cb5ec3bbd0bf8c3aba9bfbc06c05319a02,
  0x16f0e22e1ddde1419d9b36c433424a0c52e21ba4e07c2db3fb5fb4ebda10d041e1c7876d255e2a755d29fc4fc2042446442746e30e9e4de43aa323bd027e27c2742722471ad09fc05009a036fc27600ac4ec4de20e1fe1e27b2d1c4b57f530c4a,
  0x1a0543c41c025df144241f02a00031b318df0107a046fc27600ac4ec4de2048bc5bf68c57c5645b423034be447dc55c549eb3444a8448063c471719ef13f09ddcb1770d1c5327b2d14584f2e2457f530bd4b9fbd30a5990c49e23bd15b35be143,
  0x1c05a066fc27600ac4e27b319c4de20e1fe1ee27c5edf1443b56c5de266d5108b4fa04319a02c5c51f9fee16e1531a28afaac2bc2cf64c48c28f6345809bc24c22b80c47bdef69b3613fe0ddc8be1c0cde8c19ba4f62c1ffa9c46c45c44e0910a,
  0x1e29c0ec32c0dc31c4be17c4ac30c5ec62df1443b56c5d210c616d820d6d741ac60a05bde009a03e16e15b6f31a28afaac2cc2bf64c28c27f63c24c23c2213ac1ae0dc191419f6c5fbb3be2b40b36dc8be1e28ba4f623bac1f3aafa9c46c45c06,
  0x19fdb83c17facdf5b7cdf3e30debbe0fabc67c6683c17583d142a07badba4c20b203bac1f3aafa9ba9e2a176a08e2ee2de2c9f4039a06c5fbb3be2b36e2bc0cc20b203bac1f3aa35bb5ec3bbd0bf8c3aba9e2a142a07dea319c4d2772f2c4cc34,
  0x1c0409bc214484ace04b27344e0203da0bf6b32d99cb72b242469b3e33c17df8c71000361006c707042789c4176a081719efbe4c12e329ecc6e5819eae31bd4b9fc6cc6bbd3de2e23c6abb45bcc69bf65c8c0b1ac7382b136e379c549ebba427d,
  0x106d09fa11009c82c16dccc81c80c15c7fc7ec7de36c7403da0bdc8e35e08e0335234f34dc7cbfba103bdc0e386578c0dc7bc7a2b3c79c78c770a1144c1a09ddcb000bfb13ac76066b6ac21f5fb5fb79c750394a8c0034414203c03ac7406513e,
  0x1b59b6cb6db23246c1403c141a13b3b1c5bb5b8fbcc38958259132300048c3bd320e371a81a61a41a20a106d354a12e2e0394e7e2db6be2ca10c70c6dc6bba0ba1b9fc77c89b7abbae3ae39be0c8834c9ccbb8e38bb9c87c86c85c84bb0c7ce37,
  0x106da150071ab1ce1ad1d0b905c7c8f58bbc9323466dff41842703e414c8eb4376e10b78313aa0ec8d141a13f6cdccdcae3bb82b26bdbb3fb36b5fb71c8cb35c8803b4a2be0b5a0003b7355b5ddc7320310e371a81a61a41a2c8bc8a142a14009,
  0x1c862b3c79c98e434a3b244470602469b3142a14354a12defc97e423472e53110da30f0d13432d3ddbc4cc34583542c12e2457f530b8eb3ab92c33b95e41c49b7ef6ddd7c95b36c94c88c9348d12109fa11c863c3c92e3e3aebbec7ce37e3d0a2,
  0x1b66b79dcfdcec70e43b9cb9db9eb9bb9fc89bb5f6fb8ff6eb8bb87bccc9438957d09f9e3e46a15b7eb5fe4516f11d17970bc17debbe0c9348d121c9bc8cc9ab203c93c3c92e3e3aebbe344bd0baf0a40a2070e445b4c995d064859d3594cd207,
  0x152a46720d24952e479bdeb57ca2b1eb4071f6adba200032732331b10e10cca1102e0116e9e3e46a11c6cc6ac86c85c84bb0c7ce37baa07006e09fa1c006c36c131710dfbe4c35c1147f541c1200038637e37a378e48ca03d2c9fc9ec8dc9df6c,
  0x1bd5e4cca6319439be5f6ff6eb3fc94be1b83be0de1f70e4932145d10d037f5d42503a423035ca5b462b3dc11ace481721700a409e06b003109a20421416017108b4f039425460b3fbe1ca4be0ca300032031631210c005a1f443c5d210c61240,
  0x1df3f5dbe0b46bd0dc1e480a409e06be4fa1ee4ebf14c662db90bef5cb3e8bcbbed38f598bcabeb493138e4d487102000c853b72b31ab10e10cc9800316fa21a1ee4ebf14c662db90bef5cb3e8bcbbed38f598bcabeb493138e4d487102ca8bd8,
  0x157ebd4591323be83551c6bb12b3c79c98e5044241f02a106b43a20bf220e008bdc20da00dfebefbeebedbecbebbea487105dfdcaaa21dffa1fbdebdbdef313177bd917111ebd6bd4be8dfcbe74c11c3be5f6ff6eb8bb87c94b83df8bb7f72f71,
  0x1dd8b87de1e4be53b37b5fe45e57ba4b5a753cabbc7355c7c27cc3ac98142a253d2c9fc9ec8dc9df6cb66b79dcfdcec70b9fe43e50ddcb9cb9be4fe56e29e41b85e55b8bdd7de5df9a1ce44f74fadb5fe45e52debba8c67be017970bc88fabe51,
  0x1e51c67be0ba8e5adc116ebdf06ba2783b170cb183d16f83a17383c000bace48cb0bc1139175105492598e01cafc6c5ca62d5be5f74c71e64bb1a4e5934f4d2c26c2413aa0e141a13173128caecadcacc9ec9df6cdccdcae3be58b9bddcb9cb86,
  0x1b6be2ca1003bcb5cb4c3fc3ee5b34dc7c142352a29a19c33b3ae41b8db85dd7de43ae3ac2b3e4806dcb300ac37bc5174bc111e27b32127531e27731fbd9bd659057ebd4be8cb2355a25e4fdf99e3cb0e44b83c17b38de1fadba4be1b36e52de8,
  0x1cbacb94504ce555282cb8c16dccc81c15c7fc7ec7de36c7403da0bcb7c1348bc5bf68a29e5dba0c6dc89f5ce3abb934c9ccbb8e38cb6cb0cb3e44e32a27b59e2bb83c17e5cf72f75df3ba4b36e52debbe0ba8c67e51fab16ea2ae2e0394e7e2d,
  0x17e313f7ffb5fe35e08c67ba4e51175129e4d48c11d16ea2ab83dd4f70f76debf5dfaba2cb3b1d0e39357a0cbb9b7abb7c17b36be1c27bbae3ab35be034c9ccbb8e38000451449c92bb0c7cbaf14209fa2b553c334820f2c32c4ec31e5e34a99e,
  0x1070a2cdc6c0cc8ce60376dc1e3d320a3000f10c00410f01010b00e10900d10700c000cbd4c3b28cbab3113d06bb32b2f44b4b1b30000b5db2db2ccbc4a303ca0cb9cba0e4fb90bcbbcabcecbbb87df9a2bc23448063b5ac47cb0cb717712113d,
  0x1a3521c51d42b20cc3d23752745800031e314212b47cc4434c2fcc3cc251e222cc1316df0cc01c5c89b8fde6bcccbf389585cbe0004ae48d3bd3763542b3baf1a81a61a41a2c8b071a31b1f20d20f20e21120f516411df140cbdecbf009755cbe,
  0x1e69bdecc0ccce683170f53150ec30f0d132212ac11c3548154ae2448e58be32a23c8dc9b071a31ccbba8320a30cacb3ae47c33ddbc2e0a5990c49c9eb85e67e665b95dbf78f77ccacc9e64dd0e33e63e62f59cc6c8cc9dcb2c20e61354c8b1ad,
  0x1f7af79e6fe6eccfcd2e61354bc0e6de6c039106b436d410b73c42546510d6d90089e910fc406ae213215518211c5c51f220cc1cd1c3d228cce52043accdcc1319212b47cd00d417acb10cf1730ce1710cd16f0cc000bc0ccfc3d9a8e6bca2e6a,
  0x1ccfb28e75cd9000cd827ce78cd713f10ee77175a40ba3036109035b3f42245b71f6ca31f319c38e76c37de9e75174c66128277328cadcd6e5e16f7ffcac10d03cb4827da23c9e425465cd1cb2c9dbcecd5c89ba8e74b3afafde6faee71f78f7b,
  0x1cdd246b762825544ca5534c2c5fb9e1ac7382b13c55c43c838857f59032248c120bee31f319becc38e76beac37cd5bcee74b3ab96b94e7ee7de3fb8af80bb7e7cf73bdbbdeb36e6cbc5bc6bc4f79e7b2416e6c18e7ac76dc6c75e7971f6adcd3,
  0x1a40b1e213ce0cdf6ade82bceba8e74faffaee71f78f7bf7ae6cbcfe07e7b16f7ffe5efb0ccfb28ba2000cd827ce78cd713fe7710ea41599caf5ca62d4c71e635b50959733c5632b432747d42b048c43c2fc42c4152f249cd0cdecc0bdc31727d,
  0x1c66128277328cadcd6e5e16f7ffcac27da23c9ecb2c9dbcec89e85f6fe73f6ecbbf78f7bf7af79e7bfb0b28ccf1abb51cd8e78cd713fe7771fa42c3d9a8e6be6aca2b73e84b53dfcce1e831c5b90b8fbcbbccbca38957d48f12848d11f172cb1,
  0x1cd81781420a103c03713fa44c3d9a8e6be6aca2b73e84b53dfcce1e831d0b90bcbc9fc8d27ca41e6ce33213ce3ce2cdfa42e82bceba8e74faffaef80e86df5df4dc2e52e07e7bfb0b28ccf000cd8e7814213fe77176a436cac38bc4bc5c37174,
  0x1cdfb51ceab47c8b0081aba45c8f58bc9ece94c31cebc9ce8ce7bd3b55ca7e6bca6ce6e6ace5ca2b73e84cccdfcce1be7e83a35c8dc9b071a31e33ccbcd1f59320a30c8cc9a176a43ba8b91faffaee89e88df7e4af5af82e7b2436e7fb0b28e87,
  0x1cc6df8c75c8ccd3000592356cedcecc8b005a48241e2623f000212b4752aa47c8f58bc9ece94c31cebc9ce8ce7bd3b55ca7e6bca6ce6c8de6ace5ca2c9bb73c53cc447b0d0b52ce1be7c49b86e8ae88e7cb7edc2c9ae70e6fe33753cebce3ce2,
  0x1dd0e6aca2e63e62e33b73cc6f59c75c8ccd3000ceab47c8b004008a49a34e683150ecc1148154a06ccee58e48e12b32246a52aa4706b587cacc9ec9dc89ba8b92b3ab95ddbc2ecd4dd6dfb5b95dbb871aba45b82f77b57dd032c496bcfe62ba2,
  0x13d2c9ec9fc9dbcec8906d52fde647a0d1071755cd2008a49005a48ba8f6fe73e67e8ae88f77f82e6fe6ee61cedcecc8b592a4ac9c58b06b587cacc9ec9dc891aba45c8dc9b071cef0d0ba830f40dbc9f6fe7351720fce7f6ee65b55b82f77e6b,
  0x113f8004931394850fae8fcb7170006bcfe07e8eb23cf1bc017216ec98037174a4d20d20cc6120e21120f21321020b20c000cf0b1f20d21120f516411004a49cbf009755cbe0709c427d32c592a4ae8ddc2e63e8ce8bc8ce61cedcec0a1177a4b,
  0x1bedbecbebbea487105dfda4d13fa44e91cbce90173128cae27d32ccadcd6cacb9bddcb9abceb9cc9ee67dfacbbb87b82e4bf75dc2f83e8ecd3c20c9dcc5c3a0a1070178a4e62d4c71e6e59c26c47cb9cf2c5fbee5cb3e8bec38f598beabb7be2,
  0x115517115448d5804995b6e3252c39520a3891c8e97b39e96cf6b21f84dc2ccfbc8b462b3baacf406ecf5007ba8b92e95e94e67e8af771ada4eb36e93e8ce6ecc51aacf40a1a5070b27c9c0b20070cf3c04086141082cb94524d2cf2e92befbee,
  0x10a4b84616c9dcf8b83e9af86ccfe98e93bcff85e6e0a1a500001aacf4cfc007f5cbb6de2bb409ecfbcfaa52de1b36b35bb1bb03aabaf1aacf9cf815e1a60071a915f1b11661a515d1a315c000cf71aa4afa521d338a58948e129174caa11d173,
  0x1e30e8ce2bc20cfec07bfbc78036cfd4da03cb2a4b145208744a06b00034f34603a03613da553c838858048c11d16ec661551711544995b639540a17512948f589e3252c3763645c53c53551c638b3d35c73d05d14072b07515b2990e9bcf6b39,
  0x1039d064a3d05d0403d039446a59f89b3e30e260c4fb6e249262fb1f87008d00a0b3459f4cffe03e0203a036038a574ba349184c224b55d9c7ec27c2313abfea55b9d4b35d05b637b37a54113f8005b838637c54a4800e847e0dfe92e9cdf6dd2,
  0x1ca4d12ca3d11ea2cddd1032029fea1dc3d0fc15c4fd0ec76000d0d316310ea0b2c13e13ac1b140a68a2eb9bddcb86dd8b80e53628d0cd0bd0ad09cab3441add080a1a659c4c9a000ba5070177a5e9b32476f0b2303cd0749f3434a4446a59d04,
  0x114213a039b1fa6ba0020cc3d22852043a321a3bdffa69cddd10e2ca68b26dc6d0631727dc4fd005534c4000d0d310ea0b2c13a03ac1b34aa6a228b55ea320d6d5ca5d13ca4d12f69ca3d11b4b319316310b47d14a69228b55ea320d6d5ca5d13,
  0x129fb6fc29c1545b0a4c7613eb5b082cb94504ce55528331943aca2e33b73f59c4fbddc00d0d247211b47b2c13ac1b004a6c4c555327c44f07b140a0e4584f255d29f31743132145edff418ea4c41c42bdbdc3c4f52923a51f221b2734b310247,
  0x1d1627da72bab0f5c36483552deebd500058738b38137e317baa16e06ba71745070c6f562487102000383272d1616fa70128c4ebd8cadbd506aceea6eea5381278276baac46d1616ea6f748174c66747000278276e48ba9071a6e03ab4db4a320,
  0x1389baad1aa74d191c41ad1d11af759cf6e960a4b846445d14090a15c03955bbd18498154ea7170a6fccf177122d17070c6fa7116fa702773282732f02792fc58830059232db83e9af86f825862f77876b8ea538938338137e35734d34bea6baa,
  0x1c34c5ec33004a6cb56c32b55c3120da6b34aa6aba0eaebb8eadeacb83d1bdd4e7ceabd05b360a1a65eaae07d07f8ab40d06b32c20ea9c4fd00c7fb30000344ea0c0703903600806da76155172bc115416f11d17512948f58eea8d1700039538b,
  0x1eb5eb4f8be4aeb3eb2cc7cc8b36d07f83ba2d06f8adf8d00c20ea9c4fc7f000ea0c07039036008eb1006caebd9deecadbd6bd506aceea7400039538b389381baad16176a77bfe7e313f7ffca8cfdcb7177119c13c11eb0eafc3627d2f7c4ac35,
  0x13ac2b3cf117ade7172bfbc78345a7d223e2622120b220213224d21eb80fd319a69bd5317a72bcecd5d200715bb49815832c496004a6ce26a6be18c3134aa6a176a77eb7dddbd4c6cbd3c5fd1fd1eeb6bd2c6a5bcd1dd1cbf6a6506da76b32b30,
  0x1345a7dcb7c13c36c11c35e29ba0c0ec32bb8cb6eb5d05b82eb3b36d06cb0b7ac93d00c31c0d753cab54c3bdbbf3ac35535334bc08ea017aeb906dc1b1ada7ea0eb67b65b64036a56ddd170006eb6be4dd4c12b36c10c0cc0f7876d2c0b00054c,
  0x1b846060a5615d254be1b9d24ebad231ada7e54d26731141a519214e27c5eb56e266d741501310ab4302110702041a435df1431e173544f1bdbe8bdc3eb8c3055c2a0c4fbb1e3ebbeea6c08b471b0d22eb906dc1b247a7fa0eb65b32036a78c74,
  0x1d296e72416e6c18cbaebdebc3533bbc0ed2813b78313d78420d6d710ab4302110702041a435ea2bf0c87bb8ebbebad07dc8b38e860a5615bdbe8bdc3b36d24d27b35d06d00c5ccd1d230005c551ed26c903aaea627c2461b0d22eb9c1b1aca80,
  0x1c36c35e18dcccfdc31c15c7d34a99ec76ebfe79cb0c20b28de4355c082461ade48c78d2c13fa836e72420092416e6245791c1813ec0478313d784e266d710ab4302110702041a435df8be1d2bdc8d2aeb8ebeb23317246b47bfb10c03c005a82,
  0x1d06247a7fd000005c53c3c92e3ebbeea6c08b471b0d22eb9c8a039a872b1240009c2dc2cc2be10c28b59e0ec24b23c1e34f246d2c13ba86282cb823f6e3d10d0fdccd0ec15dc8c76b23d0d246bfb13ed2c13aa857ffca8c13c11eb0eafec0c18,
  0x1dd55c53c5cdcc76b83b67b82f86b64dd0b79c0cb7ad07f87bc33572b1dc4d30ec20a0d2fa8b6cdd23d2eec1bb1bb03aabafcf9753a8a009b6cb6dc09c0a140a8513fa8313ba86c6db9fe92ba0bb9bb2e9cbb8cb6eb5d05e90b59c201aca80eb8,
  0x13543c5bf0c87bb9ec7bb3cb3f74fadcb0ebfd33d32dd0bdbe8bdc3e072b2739d27d24b203573212b12aad30b471ae1abbc0c7803c008140a8dec6ec5b21dc2e8cc17ec4b3df875c73bf1ab0a5a8cf89b3eec3d27d231af72d1ad1d1b21e960a4,
  0x1b6dc09c0ae2ca8d34c399bd1be2b59e45cf5c17fb2d27b203573212b12aad30b471abbc0c06c8a03ca8e048c4342a47dc4252f24920c9a94bf606d25c4bec0f8cc76247268c81b32c7fc7434536e5b5d3416c310a69ca4ca3ec8038a8bea2ca9,
  0x1cf0e605c7b47d3cd3bbfa0081aba90f90d381410a5c39b2545b4fe03ca8e36040734c3993563d0d1fbd1ecdd33d320a5a8ccb0ebab5fd23753a8aeccf8ff8ef7acf5f83ecbd37b205c7d36ceccf4c8a1aca8fdea831c7ede9ecab6ec65d35b6c,
  0x1b64b65036a57d3fc6deaebb9eaded3d42ed2a90ed1f91ed0b205c7b47c3ab2cd3b03a008038a92e2ee2dd40000d0dbfad3fa0e141082b67cf2b64b65e91b9cd3ed2aea2dddbf0c5fbb8ead320d3dcfba8cb83f91ecfb36dc6c0cb5ad37ecbd27,
  0x1a9604842a47dc43c4252f249b3f10d6dab4b32710ad1420da95228b55ea320d6d5ca5d13d12f69d11be13182fd3112dad2bca4c38bf9ba6d2aca3bc5ecacd9cf0e6058038131627c274b47bf7d14175a944edc76e05000b5ebfbd440a213aa0e,
  0x1c11c4cb3ae1ee27c5eb56e26a95ca4ca3ed731a28ac28c24ed6ed5ed4ea1dc33262b4b6fc0bc4fe10344a0c246a86e31c6bde2bb4cb6ecc0a55f1bb7e86df6f73c274b819ae8fb7a34c4ccf79c20e0ec23448063b2031627cb47c07c46e0913b,
  0x10f2c4ec6eedbedaed9eb1cfdc4dd44c4cc6ddddec8c5fb3abb9eb6bd2bb3c0ef93ed8eb40a1607f92f70b7ceb3c0dcf5ecfccacc7dd0ea1dc3cb0e2bc4bfb2c4fc20d00c4ab2031fd36d47de714013ae09247a9731927aba76fbd46c4ec13c4d,
  0x1e2bf83c20d00b20321d36d47ec2e09174a99a8313ea85b75b23bbfd0d2b3cf117aec213ac78d2c246a98228ea3b55ca520da95d13ca4d12ca3d11ea23262b4cddc2ad1045f0b1d0fd0eb26b9e4b75e23112da5ba391c3837e5532756fbd46482,
  0x1b20321d36d47bc0e09140a9a2b4327a95c41cdec2fbdccd0cddc2ad1045f0b1d0fd0eb2631fa97b9e4b75e25ba39137e5534820f2c4ebe4edaed9dc6eb171fd48a9813ba96cfdd44e31ec8eaebb9ec7eadeaced8cb3eb4bb7f72f75eb3e98edc,
  0x1e90249b78b77cb5a8aeccfadd37ecbcf5dd05c63d3fb2d00ea5d36ceccf4c8a786a9b2fdce5dffa94d45c10ed9dc6eb171fd48a9813ba96ec8c38bf9de9ecadfda99cfdd44dddedebb8e23eddeaced8cb3eb4bb7f72f75eb3e98edcfb2c20d00,
  0x132ccf91aba9e01510eb4901410b013109012000106415a9d9cf0a0a8af96eeceebeeaee964cee8ee7d4cee6ee5376532ee406e6b87526c51af6d1fb600047a06d787a9c831c38b6ede9ecab6cd35f60140a9acd5cd4ed8d05038a92ecf1aca8f,
  0x1cd5ed3cc8cc9d42cf8ed2a9eecbecce9afaddcde98edcdded59fb2fb154c268e2bba2787a9ce1c31041cc17b3fccfd37cd2415a9dc4fe875c727cbc010a106bf7009247a9f000b3de34d58e3309f643213ce3ce24994cd20571fb515c73c93bf,
  0x11abaa2a9813ba86c7ed44c6dddde92bb9eb6e9cf92f70e30e07eefd07000bac2461adec206d03c09faa0ba76fbd46c4ec13c4dc1158fd5af68c57c5645b423035108b4903c42546527b2daed6ed5ed4cfdc0b1419d93444a9038bfd524ba1c87,
  0x1ef4ef3ef2d60d5fd5ed57d5def1a9cccfea527cb47176bf7178aa4f90d38c39b25c5fba103caa0bb3c87ed3b83cb3e9ae7cf73ef0e07e8eb75d42c20c0027c2461adbc0bf7009140aa3205d59c87ba2cb6b3f0a575771fb515c73c93bfcf9009,
  0x13574feebeb2345b45727ccf403daa7616cb6c9d0a57580a1a4e0003bf356178d6907003d1adaa69c0787d686cbcfed676ebcb8c48f60c64140aa3b9fbb2ed3d42cf8ed2aa2247a9f10b73c249d66a8a5c63d3b48008a9b0a1d65d64d63d62ef5,
  0x1eb3c37e75ef0edcd35f8dd67cc6ebff60b6bd40b23d36cf4141aa8f89ec3ef6dd55c53c50a16085c23bd386577e32d6bd6a39aeba34c4d03554f5c641adaa6e75cd9d35e2cbfe095b83dd4e1bb3ebcfe8fd27c0cdeb1aaa54e8eb67d6713f096,
  0x1d6feb7dedd1fefcefbb83cd1b38f91cd5bcfed0debcf3b20dc4d30efa0a4aa9a531ad1621ab7574aeef99cc0089e9321a3e20aaa438a5890a16085c23bd386577e32832d6d34349cdc9831c38bc5ef848e129c4fb6eb6c03daa745a0a5ef7f5e,
  0x1bb03212b320ee480a1d1606b1abaacf89ec3ef6aa9b3eeffefed27d231adaaaef7b81df6f98f97cf0e60d36cf40a0aab4a1d00c7eb3dd701aaa54b223571d103d758b21e960a4aa9b82eb3eb2cc7cc8e8fb7ae07d67753cabba5efa1adaaaaa4,
  0x1e55e72dfae89cf5facdf5df4f980a0aabc0cdebcf3f8a000d36cf4752aada6f2792fcd46c4ecaecadcacdeec9ebd5d734c31cebd3ce7ca7b55ca6e6bca2ce5e6ac53b73e3337752ccc4cccf59ccf7876b8cd1ce1b52be7d27e874be4b44aec85,
  0x1aaf9cfb80e53f7acf57bbd5def16d2000bbdbc00a10702b3aae006deebd5e4cbd9d74bd6d6dbd416f7e3d0fbe8d0ecb2c01b32355a93b64c74e91cbce90141aa8b9ab9df00b9cc89ed2aace56cd5b92b91b3ab95b96c33ddbc96dd9c10cd4dd6,
  0x164cee637653206e6b81af6d1786aab0a1ab0ee8ee7d4cee51ab6cdee4ec1752aadd67fb6d21cf4d77d76d0b6d11aeaaf2b3aae000bbd178cf40a1ab06c2c931b09cf0a3f01eeaee964cee637653206e6b8786739ee7ee8fb6000bbd2b20a11ae,
  0x1c8857e2d3d7b1aa176d3bf046434cd205cb6d590a5757ba2d7ab3fec4c863bfcf90040021abab35bed18376530d6feb7dedd1fd1edeced3d42e1dcf8cfc00057f3c9c92bb03aa3432b3bafbaad69d3b06e1aaab26c2c931b0a530a3d55f03f02,
  0x1c87cb6eb5cf8f04ed2ab3b83f05facdd1ef0e93f85ebfc88e9febed7b176d3bd7da93d3fb79c00d0d14203c03ad7c524dcddc94a0e1c246737b71d59b5aba2c70d7ae9fdc3f8736134230f2ae27a1aa17603a71eab5ab2ef7e9af86ef0e93f85,
  0x15b4370b7cef0b35cc63785391b1171c20e1ac0b000c79c78345ab9370378539c0fe1ac0b3444a954c26323e009f8c459d7ea86ebdebcd7c03db61b606c72476c871eab527b2d1c6d57f2d22af726c77d6fc99f06e5dedeba1d1fbb9efce38edd,
  0x100055f55331f31730e27dbc0bfb0a006d0371abac013816ebc113949259d59733ee5945f0b1badd0ee8eb67c88b6400038f38927dde7172bfb13e06d037357abf009b6cf60140a82b59b23317b4714210c03c005d80a95c41b4b327d14d7f5c7,
  0x1cfccbdd21cd70a0bf71aaac133ee5959659dc26493139c47cb9cf2d81bf94850fa170006cae48e58bc8d357abf13f07a44f4c2c36e42c13c35c34c11c33b3abd3caff09c32c0ebd1f08f07eaced1dd4e7ceabef0e07e8ec88d3e4be1b94b618d,
  0x1d2ad77ebed21d83bf7005142ac4096cbacdb13d079cda145d09d824c64564eb44e4c7000b5d14203dac3009dcc247a78c15d44c76c81ebdc7febcb32d7cc74f0bcd1345ab9c77de0ecdeb5f99cf8ef7f5ef98f97b71ccccc6ebff04d7df0ab5a,
  0x1cc6be1c88f0cd77d2af87efa00506dac5ac055e2a7b314574e6dc94e8c30c4ad8003dac3e42c34e184b618df10c97d87c4cf0fb3af0ec0ed84f0dd28b55d7fdfee4ecd1e9cbb9c87eb6f93d3eefeeff1aaac1fb4eabef0f69efdbe1eeff0cc88,
  0x1f0ae87efa1aaac958bc8d3574fee4d45a0a7ca8c36c35e184b618dc62f13f0fdeef0e48455ef0df12b5534d9fad7fbf1bd3bf0ca9cacb53cd1bb4f11bb9d1ebb8f93d3eefeeff1aaab4342b6106003ca5b142ac4b83de1df6eabef0cf3e07f69,
  0x1efeeff1aaac9e54f91b40ef0be1f97f0ccc6d7df0acbdd21cf40a0aca009f8c247a78c76d44c81ebdc7febcb32d7cc74b71345ab9c77b5ad6fc70b9fbd3c5ff9bba1cd1bb2f11f9ac87ecdeb5f04cfcf99cf8ef7e9af5ef98f97f0ccc6ebfd7d,
  0x1c70007cdfd489b4e43b9fb9ab9ce50356a4eb9db9eb9bc891abaaccd5b91b96dd9e56b92b3ab95c33ddbe41cd4dd6e55e72dfae89cf5e5cdd4f70f5aef0e93f85e2bf0a0a0acad21cf4acbac5c2fd6fcd0cacdedbf0c99cd1efcf11d1ff93d3e,
  0x1b83d18f84b37ef0e07ea7cc6ccfb2355d321d1a178acdb5b0c8d38ece4655264514ccc7ed70b5af17758b2234d19ae9b1acd191c4b39cf6f16b21e54f86dd0e8ce2b1af759b2355d3210a00710a5acc39b38155aca7f12d7434dab6cbc03dac3,
  0x1d38465525dc94f15542845682ca35512436115abf0b54e83199ea8d1734d9d4c99f5cbd4bb6bd3c87d1fbb9ec7bb4bd1ebbba80a5accf74f86ef0f19d07f8ac8855c2a027caa5f18cc12471790710a0acea74f06c99efc5d0d89cfbacc0a15c0,
  0x1d70d00b5acccd07f1bf183420d2178a39cbeba8c49cd4c95b87f9cf98e8ce35c4fe87247d1a0a1ad04a1d00c7ecccd70f1b3420d2cbeba8c49cd4c95b870a0acef1af18178acd55c2a0f9cf98e8ce35c4fe87247d1a321acff904514cb1410c8,
  0x1f861afad4b36f19e8ee35c4f000d1a247ad5759bc8b460711afad4650b363aa5c3c0cd3ecc6d8ac17d00d27b3d0002470a51abad29d4c5f178a74c89c99f5cf06e3abd3d1fde2efce38f11e5cdd4df6bcfdd0e07000c681aed1a09fad1b2a4a1,
  0x1ef4ef3f9dd8d64cee6ee8ee7ea7ccfd6727d6cc070acbc5cd4c51f224ee52126ae1776c9ee47526c57866c67ba6abfb6000d8cb5b0c8d38ece4655264514ccc7ed70f1ae9b34d19a342d8b7581acd19ad2b39f164aeef9ad10a1ad0321acfe54,
  0x10d0d00cbecccc49f1bc9503bf20d93d92f1ef01eeaee9d91f1f0710a1adba530a19cf1afad4070acbc5cd4c51f224ee52126aed491ab6cd1776c9d2eec11b1f1ef1def4ef3f9dd8f9cfd4c0a0a53ee51ab6cdee4ec17526c51af6d11b1f1ef1d,
  0x1b3eb3dd31d27d23f261ad758b21f96d79f24f9e2ae1ae03d0a5aded191601ad7584aeef9adc179756f96d79f24f1c30e1ae0a007103d176adda74f9bf9a2b2d99d98f23f22d61d95f1c178d1a09fadc4a1b5ac7eb75f18247ad5f21178a39177,
  0x1f2af1fd9cad5177755b6e008a58fb1b59d8f00007154bae14a1b5ac7ef17adff21d00cccf29413f1f07130eae0f6b32d158ea8c995d0d89cfbade2af360d18e33ea7f5947b0d0c8c176add0a1adbcccbcff9fb37f27d9b30e1ae07103dadff89,
  0x1d3fecec39e04ba1f0bde0c87cb6cd50a5758f26e1dcfff99fa0f9fb81e99f2b0700380361adae3f90d38d3fc39b25f0bba1de04ccd9ecfb75803cb2a4a1b5ab751acd19ab3247261005d9db74ae00a1adbf2154bae1fa01b1f1ef22d61f03f02,
  0x1be5bb6e822ad3a1bbad37e392a73e02a93e1f59bdbbd3c71b72bb3f30c6abb2f2fbb9f08c87753d94f2ed92d57f2dda3da2d61eecf24f1ccf7143bdf03d09fae546b42703e52b240f2cda1b3fbf2da0cc2b4b323321d14d9f0a0142005d38b25,
  0x1143ae739bbeaca7bcece6ca606d530ce557e2d3b73d20cc4da5cc0e82be6b52ce1fa1d33be5c49f6fc95f6edf9ae5dc6c71b72d9cbcff35f34f33e4ae49f2bcf714303d0a4ae69fad81d73e46577b3af32c0ed20d84d28da5b55f31ed7e4edfe,
  0x1d20b73da5e84b40ec4cccbe6c49b52ce1da6d9ccd1f1bb8cc95b86b8ebcff35f34f33e4af5af27d9b321cf70a1ae9007b95b92ddbb8cb86b8e0a0a53f96eeceebda8da7f1ccf7da6d19160f26ef6ae6d8a246743d00b72b7bf37f86f2bcf703d,
  0x1b3af32f0ec0ed84f0dd20d28b55da5f31004ab3ca1bdbb57bf0bd3bf1c6cbd4b53cacca9b54bb3f30c6abd2f2f4c6da9d9ebf6ae9ba20a5615f59d24d27cf3da6d9ccd1bcffa2fb4eabf2bcf703d038321aea53057e2d3ce9ce8e4cce6ca6ce5,
  0x1c711429af4464a1038aebf21d8ff38f1f54aaecab3d03ec5f26ef6a2c321aeafa1d33da61adae3d9ccfff29787f23f22daad4df2af1f036038aeb18d4b75e25ba39137ea7234aac3143ae7c97d8135632cc62e76d73cd6d88bced8706d577f0f,
  0x1f37f8fe4afa3ebedad343aef1574985b3d59bceba2c99d7a06dab9dc3d1fe9fd20c8c2b2da4f39f2ddacf9e345bbd1adc06177aee0c8b6ad38ece4655264514cce9b34d19ab39f16b5fd8fb38be2d8cdabd080a5aedf89b72b3e30e06003ca5b,
  0x145b423036cfd1419d910aa9f27b2daed6ed527dab7d6f177aeec10ed93444a954c26831041c415a9db48bd3f9bbd1f9acd1cb6cd50a5aedc7ed70f991acae81abab30a19cff1addee9fcd2008a58b6efb154aaeccf3d9cb59e2bf3bde8f35b7b,
  0x1f3bfa2fb43add4ef1c345d3cf3c06caf4f6b32d158ea8e33f59c8c009755000395177071af35e3c3134aa2eb9db8bb9ab9bb88b86b5fd8ff9cd8cdabd08dae6ebcb8f60b59d8f00024603c141af06fb27400ad46c4dc4ee2048bc5bf68c57c56,
  0x1d80c62f13bf4f32d85d84bddb55d12f31d11ed731a106e013110dac6c47d537c6abdbb5732613c32212a3180fd32c157492598cadbd54985b3e1acd1ba2bced20cd5f59071af3c8c176a77bc2c10edef09cafc99c0feddf07f08d1ff3dc0bf99,
  0x12a6bda323ae4da1bf2c2f316a33cc3cccfa5cc2d8ac4f20eacb246aa0177a5ecd507153cbe4c6ec12cfdd45ed4c6b27dab9c0bbc2d44edeb9fba0bb3f30f42f3d06caf4f99e2bf3bde8f28f41e00f75fa41adbfbf3cf3f3bd386576c0ef3ee27,
  0x171fd48aa0cc3cc220eacbcd5d6f071a74bd3f9bbd1f9ac7fcb6f3fdaef99d67d8ffb5e9ae22fa4c3abfbf3c27caf600ac372752df2772f2baec36583542c965b75d0c34c35e184b2179c31346a55e1727b2da13cc1adb0daf4fbc30f43ea455f,
  0x1da1c2fbf2fa5ea9c4fb6ec82c80c77cccd7dd6f27caf6cc3cc220eacbcd5071a74f8ce36bc2c74edeb9fbd4ba0f15eddbb2f44f14c7fcb6f3fdaef99ebff3bdebf9fdd4e7cfa423e1adbfbf3c176af7004d12bdad11da1bf2c2fcccfa5ea9d8a,
  0x1cd2b59d8ff47f9fb80fa4ddf1ad17709f039009af9586bc9e46578b3af46eafec0247268310f45f2c323ae4da1c2fd20bf2fa5071585f09cc3c8cccbf07cc2249d66d94f2ef23db2ef5db1f1c54c321ddf20f1ad17709fc1baf8004d12bdad11,
  0x1af7cafc15c81f08e36c74c7ff3fbc2d44edeb9fba0c99eddf42d1fcb6b71cd4daeb5af9954b4a0d1b249db5cb5f48f39f2dda3da2ef5db4d78f1cdb3d08140afa5b3499157e46578b3af46eafd59d2dba2cb8b3fc99d20247261c8cd1f071755,
  0x1cc3bf2cc220ea78c7fbc2bdbdc3c4f345af4edeeddf3dcd1fa7be2f3acc1247ddfd3cf3c03600806cafb13c492598327abbc2fcdecd0bdc3180fde68bd548b576e46578b3af46eafec0247a7820faf8009af9dcccd1d20cd5dc6071af3c8c176,
  0x1d8ac99d1ff3df4c140afa54b4a0cd4b71d1bf99eaaf9fb37f27db8d3cdb7117d35177a5ed6707157b27d31bc11c4c06cafb387f684e7f60c65c5fbb3f3df4cb6bd40753d94d99d98d97f4bdb4f02f4a141db6c1b321afc268310f45f2cda1c2f,
  0x1c98356b02499006f6b00053543100832cb00755d7ae9fcbfcbee8d0a0dd5b3ebccc8c3895852b2d93d97eedd95f9e48de3d071aff409d1f395af309ebf65c0d18376a30070a2c2b2d93d97f2ddacf1cdc1e3ddb9ad5177af3070a2c321afcccc,
  0x1ce9e33c49e2906bb03f59c95b85b8dcf3b79cd1d20c8cfa0f47f28f33e4ae49f27cc11ad177142070d2f0a1b0439b38155aca7f12d7434dab6356b02b9fe50f29fa7e22f3ad7bd3c0a1d2f06bb0361bbcbc9fc8dc9d2b2d93f23db2daaf1cc79,
  0x1d8f00014213e13af4d1d0357ab6f0bbb3f42f29b82e22628f4ad2fdba39b38155eca7f12d74d6dd0f13cb5baf02472a6ce7b55e6bb4d55e4f7ce6ce5ccde693150ecf5f356a4bcc048154a3170f532cb00ccc30f0d1c2ec35e245b95dbe68c11,
  0x1d300a4177b09122db9176a391790d2cbed17070b0706bb03e8dc94dbacd4b71f99db7d1bb5afa73abf1c389342d3c27db08a19c10f51c33177b04b89f50b8dcd5c94f99dbace9cf32b2d99d5cf39f4bf4ff9df4e06ad2f070b07082b6acb9b5f,
  0x111fc4ebd7bd616f7e3bd8bd5bcec53ccfca0177b09d6727db08bd4be8cb2355a93d0ee4cd74d6df4dc10c49f51c33f52b89c95f50b8db64c94b79dbacd4b71d1bb5af99db7fa0fb5df7e4afa3c00db3bfbb0a585ccb070a5edb9d8d000389dc4,
  0x1b67140b0ab3add6c01c94b64dbae91cd4f99db7b5ad1bb7af3bf28f33e99f53d3c357b0c9d0bd827d2ffbd5d73e56d6df4df5f356a4ec10f51c33cf3b89f50b8d071ad5c94f4cdbab7903bf20d99d5cf39f4bf4ff9d381d3c1410a4d2f176b0b,
  0x1ebedb8f54a4ecf3071cefb0e177b0de8dc94eb5357b0cdbadb7dcefa7b37f53d3cb0fa391790d2db817647bb0eaff070b04ccbdb9c94f99dbaf373abf1cf4ed2f177b0d57b070b0448b118db9176b0b31f29955b4e6e4cd74f4cb6bb9bd6df4d,
  0x11abdbbb41ae4b57b53b54bb84ccd9ebf6b11cc3cd5cc2ba2dc3fa1d27d33787f23f22daaf1c20f1ab0700a4b1216c310f45f2cda1bf2b88c2fcccfa5cc3be7d27cc2b87dd1f27cc120f1ab0a1b11b41d9db74060b724464a303ca5bb3ec71d8f,
  0x1cd1d27dbbf3bf28f74f86f533211ab071b16cefb0ec4917711848a57bc95b52b3add6fa7e1bf531ab0710a1b15dbcb12071cefb0e177afee8ddf960dfa1d334c11c3dbbda61adb0ff54343aefbcff28f55f3adad320b14f89ec3ec4b213abf9e,
  0x1bb3bd3f30bd2f2fbb9c87d24cb6d20ba2da5f5920fb12d27dbbcd1f29f47f28fb4f3acc11ab14207003c0a0b17ad5d80c62f13f0ff0ef0db55f31ed7177122d17b53bdbb57bf0bf1bd4ca9b54bb3bb4f444c6da9d9ebf6b15b71ba2b5af59f54,
  0x1dbbb71da6b5a1adb0fcd1f54320b14343aef145b77cb5f48f39f4bdb4d51da8dbed4fee9d91ce4dbd4e8d7cc4a35432335632cd80d81d7359057ecd6c62c97e76e46577f13f0ff32f0eeb0d84f0dd28b55d7fbdbbf1f09ca9c2fb57b54cd0bf0,
  0x1cf3fa8bcffa2f55dd3fa3ebecc1b190a413eb06b64cf2b79b32cbcc74e42d813472e5c973452dcc34bf9583542c4cd45ce9ce8e4cca6ce6ce5e69ccc356a4bd20c33ce1c96b52b3ac10be7da5b8de72dd6e8920fb120a0b17b40ec4cf3071b16,
  0x1107b1ac60b4301741b43841742610d03742345c31e1183160f43120e248a57448255047e53ed1241541dd7ae9f3100d9cbf47c53547a52ce46580ccbdc3c8c3891c83861bc37e19037a17a37816fe97f58cf64be60b4b65e74b25d54b05ccb21,
  0x1109dc0464d59107b1a321b19ba2b3fc8c38119ce97f58f16b21cf32a77282a97292ab72a2ad72bfa8d8ffb5be2f3ab4cb1b535e465ad47d0d949614f31141d32a491d1542f0523931ff37816ff584cb6424b05cccf3fa8fb53c66a4b7cf3ab4c,
  0x1f89cbf47a52ce465b649815832cb00009b1be33f59c8c39520ae97f58b39b21cf3fa82b2d99d5cf39f2ddacf9eb1d55c4840fe06c9dc32346e31f45c31844020f6db20d6da20b6d942604142203741d02810c004b4e
]

def certLeftp6 : ℕ := 0xfb3fa6f5ef94f8df88f81f7ef7cf73f5ef6af65f61f56f37f37dc3f40f3af28f36f29e54e9df1cdf4f15f14eb2dd0debeedee1edfeacdd4e99ecedf7e53debec9e00e2be9fe21e9de99e6fdd4debe70e7fe65ddadd9e40e72dd2dd0de8dd4e49e5fdf4de1dd1e4bdd2e4addbdfbe3fe3ce34e19df8e25e0be14e12e10e0ee0ce0ae06e05df6df2de3dd3dd1dc3a51dbfdbdb81b10db8b67c96b8ad500a4b06af0d25d3cd8dda4bcdc7bd15bb8418bb8b82d04af5c0ddaed2cbcfd8cd97d01b83d71d8dc93b80119d7fbb4d1ed5bd96bdad9bd01d8fc93cbd5bfd9ad78d56d6249dd94d90d56d54d8e9cfd07c0c75603d5f1c99d1fd872ffbb3d88bf4d85bddcccb9fd77cac629d1ebd4b38ab4d52d4dd75b9ed72d71c0cbd2cb6d3bb84bc6cf5d6cd54d52d50d4ed5bb36b7ad57d55d53d51d4fd4d64d64e64fd4ad2e66c667661656651bd3bd1cb0d45c10c0bb71ca1be4c12c0fd43d41bb7c0ccc8d39cb6b833cac37c15a87bd2d03d31d27b3d1406cfcb8b7acbdb31b2fcb6738cf9a7ccacbb2d1bd05b5accaa78c0ec4bc5fbb3cd4b37bcf2685bb53331738bc4343ecd0b40b47d0225ece4bb3208b82b37b3616461eb98cd4cf3c5fb71cb0cb0b5fc95cc6b40b87b87b82ce4b80c53cc0b3bcd5c76cdbcd3cd4b85be2cdcb59cda178037576117b91c49b8ab89c0ccc6cd30a1a3fbdab4dcc4119b8cb8ec95cc7bcfbcdcc5b20bcf800c6bbb7c1dc68508b71badca0b8db38b7dbcfa24a23a22b53126ca7be3b7fb37bc0b95c9cb36a17a162f7c10b86b8cc900a4c16b2bbb6bbbbb4bafb32c17c72ba2c6fba0bcfb34c48c64c63b7abf7c33ba6c4ab1fc5852fbb2be2c50c4cb3ac0d163261b372dcbdfc324c42e854b5b9241c2d184c294bac25c21b20bf5c1cc1bbe0badb6db644f5b5ebfb562be3b41bf0be9be6b8eb88b84b3fb80be2b7eb7cbe1ba8b580069e4bd7bd3bd1bcd27bbc4bad174161b86bbfbbabb8b82bb2b709bdb9fb9db97b95b93b8bb89b8560eb81b7fb7db37b7bb26b5a2c9b6809cb65b2ab5fb5cb3eb50b45b3eb36b334240713afb1820fb13b05afe342afd03c03b3b41ad3be3ab13b45aaf21ae3ab1ad3ab4cc3b13abae8acb06f3c23be4626dbae409e003ae234351717b7877bb3c83ab2b27871b14131aeada000ad9ad803d26109e02200444743e9e60a003b2ffabdabb13bab7ab627d0003b63abab17bb3b319955a71f71d49ca771764c90a43805bc0a2753aa57530a31af3c83be3bc2b26281b117b06f78738749b0037bb0a33bc3bb3b63b43b33af3ad3ab6284124a26ac6b22461ad6fc539a9361e1d11ab082a9116009e14207008107f0c63cc20e9d04b072071e16027c0386c42970394124112439a96cd3b73bb1c4a5317a20ea5e6446174b809e1620711ab36558506c0110050040114184ce08000534d7bb787145753039a5ba5a4a154a41140d413a5800127ca56a540a54af0a0a531ac615a51070a4f4c91ada4c47b07120e1782133210025599a80fda3b00010f00718200771f0082834ed07b0780fc344142587a2c5c34fc413a3ea3ba3923a45e4131227227237257246c5356a3445e23b321a330d0533a2fa2ea280050800099d000375371fa281c5175a263e81265863d200016f1e40065ee197026022433495a1ea1958761b1d006d9c470440906b31b37b5c00036be3bd3b73b238b10632c6c90a10080076cc6433c93bf3ba27d2972634e84a90014ed32031b3ba1ad06da0fa0e6b2a0c4964956c7a0a06b2d51e63a61a45f309e320a091734c909e14043320f10a19945822d2223875c34be35255a31e3795b553325f25d25c6c80063175784e82993654f500517014209f0046d56d771f00700021135b3451764d100a7000f25535543915e218f27d0003862a42896e250d4fb4d74d10b00a208607f0710646cf3b035734f1ad00813f9f86e56c429f4f22401175385773705c76061bb6c616e6ea6e927c17807003913b24155c0a435703d13d03735b14003855e27206d0a132002602a6d81a21975f75ee3a639b56255917461216118d0070d567266b6ac4630709e92289e69e503a11f0fc0fa57d5593c739b60e5ea2b39e10026bb3c73d258612a9c17866ff6fd6fe7529d41711763b23aa30f1e11e01cc6286166981a11c35f25e960d3bd3b51ae0066bc27c17717816e9c12756bd27c9c010b9bc2071d01c518f1791631bb16e1af17e17d38a18a3733671b73b761b6125da5e45e35d15d25c95c85bf60760809f5c268b68467e66566065a6556c26b500114503b2459b330e0007544a323e2a60096e86eb09700529d29c0a24ee4ed4f613f03d4471436b635534a3421419af6b700349b2370082051ce1b900020a10703b45d00971e9a810d73a20a7ba2a80a41090020056b16b06af7571aa1ad3bd64b6a96506ab6bf2aa2a60630974a84e735234414299f03945907a35599e52b6f07521625c378620d983
def certRightp6 : ℕ := 0xee3e57f74f95bcfc52e81f7ff7df5ede1b46f66c1ef57f49f35da0f3adf4debd72b5ff28f25ef2dd3bd4bd2e64e5fefdeeeee2ee0cd5bb7dd4005e9adf6e28b69e9acc6000e9e517e00e07b38e70dd0e80e71b92ddbe73e3fdd3dd1e70e65dd3df4e4ae54e53dd4e4ae4be47b86e40357000e2fbdbc5ac1ec2ee13e11e0fc20e0bc0ac01df7b36bbcdd4dd2b401760a4ad4b83143d8cc01b3ab85d75d3c451246d56d8ebcfd94bcfc0e418bd2310bb2b83cbd345c7bcb60a4d8fb37d5b517c93d32bcdb7bb8348ad9fbd1bb8da4d56c43d8cd9ab7ad8dd8c0a1d4dd52d97d96037cb5ce4d57d55d4d30fb5ab7b03dd074b9cacd1ed88589bd1c62bf3d86c5dd2bc5fc88bd45cabd2caccf5343d79d78d25b9bd32d33cf3d1ebd1d6ed6cbc4b834aed61d53d51d4fd5cbcfcc61b1d56d54d52d50d4e623625627d4bd4962b62161f61d61bc5fbb3b7bbe4c12c0fd1bc2fc6ed45c10cb6356b83b36cc9d3acd5cb32a7bc6b68317bb8000d02b3ed31bc01add2db59cf0c82c80bb32b0bc051fc99bb8cd4b83b37cc9344b3ac0db9fbb2cb6b7fb5a311499376321000d15520c2fbdb247d03243d01bb4361b38be2cf53764c3b95b97b7bc6bb79b5ab36cc6c49c0cc17b8eb89c95413b82ba8cc41aacd1cc6c75cdab93c49b80bcdcc6cdb2420a158f48ac53cd4b8ecbbbcfbcdc7513f009cceccdb7331fb86b8db87cc8c9ac0ccbdcbdb37171b9fb38c1eb4635bb26bcfbceb8cb83b7fb7b27d4c01acca948fbd3b80be2b7e17ab9206ab7a17736034bc96b85b8dc911779b4b79bb5bbcbb2c83c76b7ac73b1e06cc6db36c68001c65451b5f09fb3ac0cc4b210c5947bbd2b81c51c13c11c0e4ae54ab80580b33c3334a275585b6e5d92b14b4c2a348c26065be0c1dc08bf7be1c0cc09b67459bfc144486b81002bf1485b52b8cb8b0a0b40b81be3b7fb7db37b7b004008009bd8bd4bd2bad00abc5ba6bc01abb87000bbbbb9bb7bb324203dba0b9eb98b96b94b8cb8ab86b84b82b80b7eb7cb36b2bb71569b6913db66036b59346b4020e2acb3fb37b3403a9c16601aeacb0a509f3200000390a46b767e3425c267e0a40a20a10006a900068b6286656601aa1769e16a969842410d20f643411071000ad89e16bcad95c2684ada9e1ad9ad8343753ad878762816230f64441a10a41e41c31e1766b234c24620da0e30f03800000868466b27c9e167e4b95882ab2a703706c20e34d5c355939b1766c51796b7a285c2a516a968b6509e16ab6c66bc6bb57832d0a46c26be5c268467e67266b66565a65565030e34200603a6c820a2775810370a54c2a544511414afa2c1ad0a013f13b13d2ab27c1745c72ad2a930e2a603c71e55a03c00730f0094be71f3bd5c24c01aa1ae00027c5d05c65ea5e94af176a535b248d06e41400810810741555445113c3556ab6c66c56b614214303d343000005003a4c54b03c0001713560035c30a21ac1ae4c11af17617945027c51753300232120a6c435606c06b323485319a2f6b16b03156b16af20c31835514113b4853561765923200a503b30e20b00347b20d52800948c2a72a92ad2ab78700000500352900020f30e47a41303906d13e13d24414109e6b56c40a14c100614338e16f48e38a6cf00632616e5bc4b941d10b41b32c00306d38b5c64c300227c2793940a135337b5b30a07bb3bf3ba3b53d201159371f17706d1ac7534cc0003c33bd2b324523f55b54d03803734458e00027d09f35345975344900500371f14300227335a38234e5be5ea78634500603745808231600802234c31e52320f5773bd6061bb4e829953837007124524123f71f17227958f35255a37703d13a17616e14010610910b6b06ac4630083b034f1ad45127a27917348358737f5bb4b655200437d24324523f56255e55603d45f45b45345044c13d7533b235b35527203900544823f75324755c24217547d48b3795b55c34be7bb4b02432412b31ad09f06d00529d29c13f00000100500100014203a58827c07000334510910710b31a3184ba4b85bf5bd3833810fc5c430f3171aa16f3b63b471f0070a420b52121110d10917317517148c4843883805c45bc3202b206a06f5c55c738b48f0a47ba2772732757861790061783ba3ac3431a51a31a74c64c23c21a91ab4ba4b84c00003b71b017417b75200617a1701af00a27f78617900443036035635434b3473433533450071a51a32ab1a72a92a71a92ad4c24c04b55bb4b74b35b75b54b14af4bf5c30030a33be3bc3bb3b33b13af3ad1b103b0366b76b600914340d00200903d24032224623f24545614024324113b55c45845a99f99e4a39af14535735234400544724900000952621032c32231f6cd20c00410b42400000010800410720e0002aa2a600449500021310f0070096cd0073874cd3c83ab6287bb2ac2a813b1414494570003461440390014ed44e00013f46503c0003424ae000008534

def expandp6 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 2846 then sym :: acc else
      let shift := 12 * (sym - 2846)
      let a := (certLeftp6 >>> shift) &&& 4095
      let b := (certRightp6 >>> shift) &&& 4095
      expandp6 steps a (expandp6 steps b acc)

def unpackp6 : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | steps + 1, w, acc =>
    if w = 1 then acc
    else expandp6 5 (w &&& 4095) (unpackp6 steps (w >>> 12) acc)

def certTokensp6 : List ℕ :=
  List.foldr (unpackp6 64) [] packedp6

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsatp6 : ¬ FormulaSat formulap6 :=
  check_sound formulap6 ((List.range formulap6.length).map Nat.succ) certTokensp6 (by decide +kernel)

theorem lowerp6 : ∀ s, HasCircuitSize 4 fp6 s → 5 ≤ s :=
  size_of_unsat2 4 4 fp6 rowsp6 rowBoundp6 unsatp6

def fp5 (x : Fin 5 → Bool) : Bool := (4294506496 : ℕ).testBit (tableIndex x)

def permp5 : Fin 5 → Fin 5 := ![4, 0, 1, 2, 3]

def permutedp5 (x : Fin 5 → Bool) : Bool := fp5 (x ∘ permp5)

theorem depp5 : ∃ x : Fin 5 → Bool,
    permutedp5 (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ permutedp5 x :=
  ⟨wordInput 5, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp5_true : (fun y : Fin 4 → Bool => permutedp5 (Fin.snoc y true)) = fp6 := by
  funext y
  revert y
  decide +kernel

theorem lowerp5 (s : ℕ) (h : HasCircuitSize 5 fp5 s) : 6 ≤ s := by
  by_contra hsmall
  have enlarged : HasCircuitSize 5 fp5 5 :=
    widen h (by omega)
  have rotated : HasCircuitSize 5 permutedp5 5 :=
    Rename.relabel_size permp5 fp5 5 enlarged
  have nonconstant : ∃ y y' : Fin 4 → Bool,
      permutedp5 (Fin.snoc y true) ≠ permutedp5 (Fin.snoc y' true) :=
    ⟨wordInput 5, wordInput 0, by decide +kernel⟩
  have reduced := gate_elim 4 permutedp5 true 4
    depp5 nonconstant rotated
  rw [eqp5_true] at reduced
  have := lowerp6 4 reduced
  omega

def fp2 (x : Fin 6 → Bool) : Bool := (18446738305480392704 : ℕ).testBit (tableIndex x)

def permp2 : Fin 6 → Fin 6 := ![5, 0, 1, 2, 3, 4]

def permutedp2 (x : Fin 6 → Bool) : Bool := fp2 (x ∘ permp2)

theorem depp2 : ∃ x : Fin 6 → Bool,
    permutedp2 (Function.update x (Fin.last 5) (!x (Fin.last 5))) ≠ permutedp2 x :=
  ⟨wordInput 12, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp2_false : (fun y : Fin 5 → Bool => permutedp2 (Fin.snoc y false)) = fp3 := by
  funext y
  revert y
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp2_true : (fun y : Fin 5 → Bool => permutedp2 (Fin.snoc y true)) = fp5 := by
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
    · exact ⟨wordInput 11, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 5 permutedp2 s depp2 nonconstant rotated
  cases b
  · rw [eqp2_false] at reduced
    have := lowerp3 k reduced
    omega
  · rw [eqp2_true] at reduced
    have := lowerp5 k reduced
    omega

def fp1 (x : Fin 7 → Bool) : Bool := (340282366920938438689397310667404345344 : ℕ).testBit (tableIndex x)

def permp1 : Fin 7 → Fin 7 := ![0, 1, 2, 3, 6, 4, 5]

def permutedp1 (x : Fin 7 → Bool) : Bool := fp1 (x ∘ permp1)

theorem depp1 : ∃ x : Fin 7 → Bool,
    permutedp1 (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ permutedp1 x :=
  ⟨wordInput 16, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp1_false : (fun y : Fin 6 → Bool => permutedp1 (Fin.snoc y false)) = fp2 := by
  funext y
  revert y
  decide +kernel

theorem lowerp1 (s : ℕ) (h : HasCircuitSize 7 fp1 s) : 9 ≤ s := by
  by_contra hsmall
  have enlarged : HasCircuitSize 7 fp1 8 :=
    widen h (by omega)
  have rotated : HasCircuitSize 7 permutedp1 8 :=
    Rename.relabel_size permp1 fp1 8 enlarged
  have nonconstant : ∃ y y' : Fin 6 → Bool,
      permutedp1 (Fin.snoc y false) ≠ permutedp1 (Fin.snoc y' false) :=
    ⟨wordInput 22, wordInput 0, by decide +kernel⟩
  have reduced := gate_elim 6 permutedp1 false 7
    depp1 nonconstant rotated
  rw [eqp1_false] at reduced
  have := lowerp2 7 reduced
  omega

def witness : Circuit := ⟨[⟨.and, [5, 6]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [10, 4]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [7, 14]⟩], 15⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fp1 9 := by
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [FanInTwo, witness]
  · decide +kernel
  · decide +kernel

end PEqualNP.Outside.V_meta_107019__k9

theorem PEqualNP.Outside.V_meta_107019__k9 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938438689397310667404345344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938438689397310667404345344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_107019__k9.upper, PEqualNP.Outside.V_meta_107019__k9.lowerp1⟩
