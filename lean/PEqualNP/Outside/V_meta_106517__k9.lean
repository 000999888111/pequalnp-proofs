import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_106517__k9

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

def fp5 (x : Fin 4 → Bool) : Bool := (60608 : ℕ).testBit (tableIndex x)

def rowsp5 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

theorem rowBoundp5 : ∀ r ∈ rowsp5, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp5] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap5 : List (List ℕ) := enc2 4 4 (rowFun 4 fp5) rowsp5

def packedp5 : List ℕ := [
  0x1ad300fad210f01010b00e10900d10700c000ad11b931e458004ad0443acf0005275224be4bbace1ab99a6df03dacd05cd566e213d6e0acb1436e91416e5aca342ac9363ac8ac7ac60005b23aa1ad0a598d25ad5525920d25820b257000212ac4,
  0x19a920d20cac520e21120f21321020b20c000ae115a178006177158d5ad5900036132d17aadcadb0cd16f0cc47a533000376272e8a0719a36f407153347b0ccad8ad71797031776fe1756fa1736f71716f5ad6376ad5ad040c005411d57516ace,
  0x1177aee40c30e4120066a9aed10eae504010d02dd5e426466d5dd5732932331b212ae8495d5c496007499000535431008ae605ad5b05910905810705700010eae4756ae32b200b2b56c02a77252a97262ab7272ad7282b172aae20007ba0711af,
  0x137ab135c73d05c23bbb125ba38f5b6379b113571d13521bab1034a18e346178ac7b0f1a3172e8f1ab206b0b4c361e4be60bb0a4b65e7d69b07b06d68d67b01b0049815847b0d0ae6ad30097522b2736affe8ee8dd621af9a9e8ce8baf0aefd5f,
  0x13763645d14075b298dac73612080004cc49947ab2a0a5b291ad9ae240b2852a46bb27b26106b25037423457b24b23b22b21b20b1fb1ed6cd6b48e58db1a48b57cb19483558b1847f546b17b164945a8486569b1538b3d33863bcb1437e39037a,
  0x1d7117b15bd701aa178ad90a5070b2f00b2a77252a97262ab7272ad7282b172a2b56c0ae21ae736af0ad6b2e5b6d6d52c39520a3761641ae0071ad9ae1a3172e8fd69d6f628d6e6b5ac60004cc49947ab2a1b01aab290a59af40a3945b6d6d52c,
  0x1d74b38037ad2b2441b43842345c10701141541d109b374263160f431e1183100d93120e248255048a57447c53547e53e10fb36b3538737f37b37917700906b9b349bae400899ed6030e0d032c15771fb34adb0cd16f0ccb33b07affaf7d73d72,
  0x144941f02dd5b04010703e42646d32312b48f58938b1d3aeb42c4883291464955a4d6d9b337a17a37e1903861bc3911f437816f0089abe9232d158aefb3fd59b2fb0b4be60bb0a4b65e7d694c361e1ab74de91e90ae3ae2b3e628d76d756ce000,
  0x148f58942704038b3d3d7d02daec41e4495c73d0aeb42c48831b1073571d13291464955a44875654c361eb15b14b13b12b11b10ac7b0f1a3172e8fb0bb0ad69afed7cd6fb3fd73d59d72b2fd7bb44b43d7a070b400a59b51a738256548610731a,
  0x12615692c900036134232c30fb522479bd751142b5605f13f05e13d05d13b73cb5500034223e144009b54b534f60394c345b0a444e07a00035734ab52b511c5b50b4fb4eb4d0003bcd7eb46b4c59cb4bb4a35a1e6b49b48d7eb46b4512b32246d,
  0x11ab2054af5bed89b72b71b70b045b2b6f52f47a0d1ed0d86d85d84e94e93b69b68b67d81b64ad1ad675232c1ae0a4070b401779bf005b631436eab62b6124529eb60d80d7fac9b5c55d4f1b5bb5aacab5934230f246b589beb574a003752454a,
  0x1b045b2b6f53057e2d127a734d66d86acbb82d612af723b814af1620007ba71e34230f2b32461761420a406d0371ad9c5009b802412b8b7fb7eb7d5564d3d8b9be2479bdd8ab54ac9b7ab79b78b77b45b4cb761acb751cc1a31ca1a51ec1a91a1,
  0x1e9706db9e007e96b82b994b9b98b97b96b959c6d8eaf4b93b92b91b90b8fb8e32c30fb8db88b8cb751cc1a31ca1a51ec1a91a11ab205d89b72b71000b8bb8a3ae3aa32c30fd8db8809f9c6acc0a4b87b86b8545a4f6b84b83b7ab79b78d89d8c,
  0x1e98acbb31aca27c1add92bb1b46039bb0accbaf071bae44d4babad349184bacbabb94b9faf4baaba9af0ba8ba7ba6acb13d7e0ba54800e7aca3ac2b327c1ad178ba4b4603916f9c9ba30e71710df48154aba237d386ba15b95dbba0d91e98b31,
  0x1b764af5be5b2b6f53057e2d159d35727a7341ab205b772af723b71b8cb70e9ae90e99d7fd95d94b31b9eb38b69ad1bba32c246e8a0a4b401429cb4ba44c071349184bb9bb8bb7bb6bab4b35d0ba9bb5ba7bb413f7fd4800e8bb3d939c9b9fd6f,
  0x1140acc73e13b73c13d73d000244242bbfbbe03d9ce4a43429bc446061acbb6903c6ed23f6e9ad1aca2470091439cd0092416ea2456ec2436eb23f6e91429cbb5dbbbbba32ce8a0a4b402469ccbbd6e82436e72416e6140d989c527d35ab54ac9,
  0x1006bc616f819140d9852427d2d357f530bc55b35be5692c94aebc49bd03d9ce24525f24325e24125d23f25c54a2611439cd2469ccb77b71b70b9e1779bfb8c0a59b5affe8ee8dd82d85d99d72bc3d7bbc2bc1b69ad1b43b42bc0b404319cf73f,
  0x14d3b78b72d9bb6ed86d614af162d72bcdd9abcbb9ebd1bd054b25facabcfd58ba406d03c2459d3b574a1bce00054a446b52bcd062144b5605f13f05e13d05d13b05cbccbcb6e8bca23f6e52436e72416e6249bc96b014509a456097bc803cbc7,
  0x1b751cc1a31ca1a51ecb72d89bd5b8ad8d1aa09f9d51c6b4c3544f027cd984d2b78b72d9b45809bbd44af162bb9bcdb6313f6e354b25d240bbd9d3b6dd86d61b5db6ad72b81b31bcbb9ebc824223ee8a144ba406d03c1ad9d41e7b45bd327cd98,
  0x1be4d9fd9ed9dbe0bdfd74bdebdd0a4bdcb87b85b8445a4f6b83bd9bdb144ba4bda08e4554e313cb560ba13f0b913b0b7461519bd9351bbebd8006d5ad59d9cbd71721a2007e8fd690a4b959d5d6faf4b93bd5b8a3aab8d1aa0a20a0bd61a11a8,
  0x15b3da4da3bf2da2befd973b6beeb3dd9dbedd7406b00909f9dc4a134299354b25c23e9d4b61b5cb7cb45becbebbdabc7bd8447bea6c4d82be9b78b7ab79b81da1be8b72bd609ebe79b2b9ebd7be61776c62476c5aed10e9aa4319cfe9b3b8be5,
  0x13bcbfbbfab2a1770a209e06bb580091ad9de9b337836f37a37a37e3903863bc5b436e5b63795ba38f5c23bb34416d34617834a18e3521ba4be60b4b65e7b09ac7b08000bfbbfa2b3bf906b0090a59dd9aa43149baf232c157aefb3fbf8bf7498,
  0x1178ad9bde0a59e09d60a15c8b44b080a49c71ad9debebbc2b6aae4bbbaf2b69aefd57b8b3c23bf3bc3bac03bfab2ab8d0a209ec020360091779df009c012472612452b3b61c0054b4a0ac9b5cda6b7cda5bfdbfcb5db690a59ddb81ad1b923c2,
  0x138838027c27a272e8a06b3919e2009247261c0e245297c0154b4a0c0d55b4e8c00bebac9b5db6adacda6dabe96b824c1c0ac09c08c07b97b96be79e0bd71779dfe9ee9de8d09f9dce8cc06b2eda8d7bbdd30ee9cc040090369e19b2b44000499,
  0x1bf45d06484cd207b7bc0bad5b8cb4ec1bbc5bd23619bdc1ab99c19c18c17bfec16e9fe9de8dbcbbc2e8cc15d82ae4b2ed94af2d7bb69c14ad1e97140c13c120092479e32fb27600a275342279320c11c1048c11dba5ad8b6bbf8b31bf6c0f000,
  0x1c2945e0b2aca35a246bbfc12c28bbd29ec2755d4efc2645809bc2500035434cc24bbf03713b9e4005b6013f07a4594ef44f4c255c2a055227d32046431643742503a41b021c23ea0c1fb87c1eb84b7db79c1dc1c3919e227b35727d35959c5b4,
  0x1db3c3735d9e62479e3ac9e93b7bdb2b76b7cdabe96b82db1db0da53c4c35dafc32c31ea1be3c2db3dd9dbe0c2ce9c140c13c120091769e7bbd6ec2436eb142c2b9e4c282412b8b87d7fb7db84acab5934cc2a140c1235d9e62b3bca56350ab5d,
  0x10369e1ac9b6ab7bbadb76b7cdabad5e96bc5b82db1c36bffc17bfeea3d8edb5d73c06ea2d7bbdd30ee9c140c040090a19e86eab62142005b80b85b7fb7eb51b835564d3b7ab78c3fc3ec3dc3cc3bc3a48f12648710213d7e0ad8c39bf8c0fbf6,
  0x1c31c43c2ebe3c2db3ddb8db7be0c2ce9c0090709ea9dd1769d7bd6b2fb440a4b959dce91e90e99c06b2eda8d7bbdd000d74bde0a09e93f33915a2c38c40c3735d9e62479bdb774cc648b033955b3499157bc2ae4b6caf2b64db6b6871fb349e7,
  0x1b31e970713769ef00adb6b68b3fbc6bf727930527d311bf5c4b58c56cbf23843b1c4a5c0600c494bd1afc483514dbd8b4e74560974550904530891409e8b54ac9d82b76c0cdabad5e96bc5b82b99db9bff5b3c46b969e9c06bdd3bdc45c44be5,
  0x1da8dbaac7d701add74c4e569487102ad8bf84945a80709b2bd70003903821aad740a51769f1006bf8bf74945a8486569b15b14b13b12b11b10ac7bd6b0bb0ab44b06d68d67b013769efbd7c4d0709ead97d7cd96ea4b38787bedd74c4c9a3ad5,
  0x11436ea5652b8aca35d3420382419f6009c0e245297c01c0d55b4e8c00000352c53248c2ac52158ae6e92aefb3fd59d5a000b39008c510d047ac50158ea5dbcd60071c4fb349f1b14b12b101ab74d2af723b0ab15b13b11b07b0bd97afbd96dbb,
  0x130ebf90a4070c5806313ab560974494a813f07a44f4c34574e7bb8bb7bebd82c15aca352c53344247036c579e6bc7c5603d9f7c52d7fac903b4a2aca35db5935234cc53342c559d1b55143740000342c2a14403d9f74a303c001bcbc5403b4a2,
  0x1b88c60643ea7acd0604cd20736152b4640cab923aa32d30e1adb8803d1439fb0601429d1b55c57c54c5d3291464955a3dc25a5598348c55b79d8ac0cdb2dc1b76c1dbfddc0db0dbfdbec59d88daab94e8dc1caf5d84ea2ea6b68ad675249932d,
  0x11add74bbec04c644d7bd0bd4bcabb9c0ec01bb8d7fac9c0dc00bb7aca35dbdb34ac63ba413e0393469fe25f244c6225e24125db5dbbb71f6a924726000741223f25c00030ec619d9b79be9b73be8ea7acdbea9fb000b8b3b93aa32d30e1ad144,
  0x10a564bb49c6fb4daffea9dc6c6e179708c6dae44cc208c6cb4b590324c6bd84af2360527bd3c6ab2eea8ac4ad3c69b81c68ea6b68aef5682c8bd1c67d5f353347212bf9c66039ace245a01006bf8bf7da4dc29d4b32bc7b31c6538324624223e,
  0x1bcbbc7ad371f6a9c68c69d5f752347246242212bf914213e09fc04ace353a02b256d610b6d3c7fc7ec7db23b22b21c7cc7bb1fb1eb1ddc9c7ab1ab18dc8b16c79c78c77c76dc7bf548d57fc74c73bf2ba1c58b4ac06b4ec72c71befc70c51ae6,
  0x1c8203cc81240b2852a46bb27b26106b2579610b780bb9b63240bbda01b23b22b21b1fb1eb1ddc9b1ab18dc8b16c77c76dc7bf5bebc06bdac80b79bf3dccc73b78bf2ba1dcbdcac71b72befc70ac9e91dc6c6ec6dbcdd84c61af2ea2e93b68ea6,
  0x179610b780c25bb9b63240bbd29755b4e8353a02b22b1edc9b18dc8b16c76dc7bf5c06c80c6ddd6ea6c64c0edd54b2c849fec0deabb51bf4b79bf3dccb78bf2ac9bf1dcbdcab72befbcdd97d7cdd3c61dd2ed1e93bc7dd0c4cdcfb81dcedcdbb1,
  0x134c4cd55f2a4554281c8c241a04b7ab74afddd8ba6d7fbc7b8171fb353b434b347c8b24624423ebf9c8a10a108c89b5800513ea052795524c544f078bb9acbb63aca34bba413eb58241a0455bdd7c1bc88c87c865883004b819ac8534c4cc10d,
  0x1c70c61d66eac5862f7c6dad3af4d82b6cdd1ea2bcbbc7c68ddbb81ddadd9b65aefd5f34b3472462441adc8ac66c8f177a07009b5dc29c8eaca24624423e03c13fa0643cc863190fec8548555b10d797c1bc8dc8713b0a25883004b819a45a4fb,
  0x1d77de0d95da8ddbc81b81dd0bc7c4c000347246dcdbb1c8203c244a09006bf7bf8bf5bf6c65383e8ac92a05b24b22b20b1eb1cd6bb19b18b16b17c75483552c76bf5bf6bebc0613fa06bdac80ac9ddfc74b7addec91ba1bcddddc72b74ddcc90,
  0x14e8c27bd1c67de3555282244a09eabbf4ddfc74b7addec91ba1ac9bf1dddc72b74ddcc90c70bcded0eadc61dd2d82ed1ddbc81b81dd0bc7c4cdcfc68dcedcdbb1c8203c347a0a2f7de2becc93c92177a07eabda3de1ddec91da2da1ddcc90e9f,
  0x1c24bbf03913ba0b6d6c7fad2b21b22b24c7dc7eb23b1db1eb20c7bc7cb1fb1cd6bb17b16b1ac7ab18b19c79c75da4c77c78c7648355248d57fc06c6eb4bc6d5862f7590324c6fb4ab4ec73b6cb49b4dc71ddadd9b65c6cc6bc69c64bd3c6a352,
  0x150bc29244a0645e0b213ec2ba0bc01bb8c00bb7347a0ac91c90ddbc81eabbf4b79bf3dccddeac9bf1dcbdcaddcbcdd97ea9d77c61dd2ed1e93dd0c4cbc7dcf753c95b30c94d74c8a03c09fa0c4fb55f2a4de527b5524c5de444f07800035734b,
  0x1316312212c9600820d6d220b6d1c23b24c7dc7eb23b20c7bc7cb1fb1cd6bb17b16b1ac7ab19c79c75da4c77c7848355248d57fc06c6eb4b5862f7590324c6fb6cddadd9b65c6410d798b4ec73b4dc71b4ac6bc69b49c6a3524e8c6cc67de335a,
  0x1a0f004d5ed5ddeec79b19b16deddecdebdeaba2de9de8c98c40dd6dd1db4eaeaefad639138838337e37a35c34e27210e10c10a008177a0ec976d920f6d820b6d6ad210fb366a900741230f411b21b24c7db22009437b1db20c7bb1eae1d57320,
  0x1bf2c4ab5ec49bf345f50a34f4d3c38c56c370394e835d9f8ad5b7cb4eb7bc0cdb2c91bb6ba1bc5bfdc1ab99db9df2bffba0c17bcdbfcafedf1eafdb5c61d61defda8af1d82bcbb3109fa0cbc3c4ec4cb81bc7bd1de3bd0d70c94d74c8a03c245,
  0x10003b7d7e0a106d382a117e0c8db85b83b78ad8c3ebf8c39c3cbf6c0f383a08c060719efbf3bc5c38c17afed86dbbda8acbb3106d9c8c37aca35c1add74ba413e0a1037176a10002c920719ef06d9c8177a0e10b78110d797c8db604594efc67,
  0x1ed1e93bc7b31dcfc4cdf5dced74c8a03c1ada13ac56d520b6d3d7d02d21122dd5edf4522443d5ddf3deeb18c79b19b16b17ba2decdebdeade9de8c98c40dd6dd1db4eaebc3ad639138838337e37a35c272c9c00834ea1230958b566b78c3ec3c,
  0x1382a11df4aebdf3ae9deeb17c793190feb18b19de9dec48555cba2debde8c40dd6eae176a1013fa06db3c37c5635d9f8ad5c52d8ab4ebadc1bbc5ba1bb6dacc91db1c1ac36c19c17df7c47df2df6a0c245a0fac9bcdafedf1eafdb5c61af5dd2,
  0x1b955d0bd2ca64afca59d60a15d2bb5bb4ca4bd5b8a3ae3aa30e2b3d8d1770a206d313a1c780d7d79610976bdf8ca2ca1ca0781d7d797bc3bc8c8a10810613da19c9723c20f22752945f52143bb27c9f41cc9eae578110d797c8db85452c9da12,
  0x19d6d8eaf4b93000b91b90b8fb8ed8d0a2cae46b52bcadc9722d522447b2151bcacad0442cabacfb74b7200042641eb8a31221220a1abace09fa209f5caa35331bca9ca858f578de2ba1c73c91ba0ca7c9b0003bab8fc8b248c2a06d0390a1a1e,
  0x132620cc7f003cb2c9723c20f22752945f52143bcb1319198dfbd7cdfadd8ba6df9c36b99b27c9fc86bba3bc3ba3b43b2bfa20cd8d0a1008003cb042951c21c41801b106b256d710b6d41096d2df831410e008003caf007d8fd90c36bffb990a0,
  0x1cb84c31cec2332346710d6d852bcadc9722dcb2dff522443c9ac06c96dfccb7cb1cb6dfebc5db1dfdbffc17caeed8eb0da8dd106d9c8c4cb31bc31afbdf20a1acd92b410a131ba289efc4d787bed376d74dfc47a52e24bd556d542a04aaf3bba,
  0x16d11076d0df810e008cbfb256d610b6d31096d120aa28dffdeecb1cb6dfeb99dfdbffdfbeb4eb3eb2dd8af3e01bc3b38c4ccbed92b410a131ba2a308c4bcbdbf2e00aca34e2b31ac17806b5bfa29142bf6cbcbf316f126c38c75cbbc74cbacb9,
  0x148a1194be99a31e45852623752322d00058f4bb3ba2b3cc2c89ace005211a38089b831409dad8b4b254e26fbd8d82143a36aca361e0334f34632d313e0252b4640ca03c6edaca36132d247143a366d9d556d8af3bba20cc7fcc06d6d5b6d3109,
  0x159acc649213dcc552e24a20ec97a38c6e3524e8de3b4bbca35a50bc29c8e45e0b2bdcbb8bb7bebbdacc4c0fbf3bf0d88af4ac9af0bcdc61ba6d7fe04eb5cbfcc3ca0bcbbc7d704bbbfbbdb346c8b24620ccc2ca1c89c8f005142a39576c73c71,
  0x120ca3d005b51bc713da19ca0e05d82bbbdf8e0334a10e10b108106246a3ca39e05e02347cc8540acbba1bbbc70cc3ca4ca60004bb3bab8f361e0334f32dc8b20ccc2ca1c89008005313a3b6ebde56ec2416ea23f6e9b5daca246cc73e9b4938e,
  0x1022ccfc10c1bc87ccedd7e0a027cccb22b1e313a3b360359cc4b1c35632c35031159c5b4c0fae8ccb58c56cda3e09c743843b1bf1ddddca5c05fce9fe08b94d64b6cd82af4b68df9e07d83cc0cbfacfea6aeeaefe0634f32d1accc2ca1c89008,
  0x1aefcd2ae1e0632d1aecd4cd3c82008106a40a3d34ea29befafbd99d72aefcd2e0632dcd4cd3ca109f00806ba3f6d7d5b6d41096d2df8ca1008cd2089b831409dac5603dcd1a360394cd554284246a3cca9cd0c91c904b618d4820f531643341a,
  0x1c9ea40dc9bf4ccabf3c74cabbf1dcbc72e0fb6cd97d87e0edd3d82b68d99dd1aeeeb7b2eeb6aefacfe0632d1ae1abcd3c820081aca4139cc87ba8ccedd7e0a027cccb22b1e313a1cd6da3fdc9e09da1d66da9db5ad3e8cdd1cc0e0bda8acfcbf,
  0x124bcdac7e00021220c20acd9005bb8cd8cd7bb7baebebbdabc7e05e0236035935031159c5b458c56cccfc10dd73843b15c05fccc435632ccaac0fccb34ea29583540e13ba1b4ec1bc70b4dc87ca4ca6e1248c122cce312a20e11c88b26e1041c,
  0x1217106a3e20ca43c7c327a44b7abe9b78b79c601aca41dc9cabccab74be8e17d9bb6ced0e0edb5ce1b68d61e16aeeeb7b2eeb6eb5d7bc4cce0cc3ae1e15cd3174b410a01aba451e6cdde14b4a06d9b7b49cc649213db48d7e1abcdbb29327a44,
  0x1cdbb29039ace141a4a9dab86b83bd9bdbbbece3b2b540c80ba1e184b2c84a37ca4aca3ae361e0334f32dc8bce2cdbb29313a47a3ab81142a13000bcfd7a03c246a46a3a142a13e02b77347cc8540c06ba1c6fc70e12ca6ca4e11312422c9f51a,
  0x13e938e59ab49b4bc6cbd35622b549213dcc5cd9b21d6cd6bb17c75bf6b4839138b31b312c8b24721220a1adcdb039ace06ba4ba43b21c7cb1ddc9c7adc8c78dc7c06b4a06d9b7b49b4bc6c35a50b45e0b3b483bc39138b31b312c8b21220a1ad,
  0x1a4dce6542e18eb8b5eb60b5ab5bd8ab45b4cd6da4b141a4a313a47360527e1ab79dccbe9b785682cab73dcabe8b72c15246a46b70c58c60e19a221aba45d97ea9e0ee8ddd6d85de0e04eb7e0beb6eb5d7bc51c4cbc3ae1e15cd3174b410a0a4c,
  0x1af1acbdbaaef0a0a4cc4ee1fe15cd3174b411ada503a6383563c4ac98c490003b7d7ec1334ea4f347ce835d512495145c5dcbae1ecb2c7ae1daecaeadeeb18b19c79dd1cbfc1449359bba2debdecc6538e38837e37c37a31b27d247c9cce706d,
  0x1c1a0a0a4ccae1ada50ed8dd6e8ceb7e0beb6eb5d7bc4caefe15d7aceeced587cb9cece20a49cc4c0f34ea4fdc2a4d37d3865b95dbc15cea246a46c58b4ab4edacc91ba1dc1c60ce9c1ac47df2ba0dbfed0e08d77eb1dd6af5dd2b65eaeea2c51,
  0x1c57c54c5dc55cc4cdd35331bccf3452dc3432d3caaca9b50ce8e2358f578e2258153957f530ca8de2b4fd6d5a1db3495145e21e1ecc0cb2dffdeeb4acb7c73c1b379370bc5cb5ba1cb4cb6c91cb1b4ece9bfdca7c195b55c9c17cb3df7df2b99,
  0x1ba7ba54800e7ad8bf8de9c40cbde2935d5194600bc1429ce2412b823f2865642bcb8055e2a7b7f55628bc93b1cc83ae8da3e09da2da1d9be28e9ada9ebae99e16d72e0cc510a1a2aeb5dbaceeb38c14e26eb906a03d1aca520b41429d1e24b55,
  0x1eb8b60b5bb7bb4cd80b5ae1ab7cde1b78b45da1d8ce95dc6ea4b31b9ec4e00027dbcfd58bbeb5206da549fce19a52affe2caf7d61e16d94af1dbac14e26eb906a03da53a33ad2cd210b02710901ce2b41d43ce2a319198cb5bacbabbaaba9ba8,
  0x13b03ac2b31ab10eb4600516fa5a819ad8bc6aca27ce8a141a57006bc616f819bb027da54e1ade1b78da1d8cafed7cb9ed61c93da8cf0acbd9ac4eacad92bb106a03c1ada56003d68affaf7d67d61b01d72c51dba376a27e970a4cf0ce6542e18,
  0x1cf00a564bce00a1a2acae1ada56c1503da53e9ee9debae99d82ea2df9e01cbfceec4cb38c14cdfeb906aa5b01cc23e1dcbf009464c7bcb1e2fe2ee2d48c11d10b02741d43c319198bacbaaba8ba5e2be2acb5babba9ba74800e7cc30003bc3b4,
  0x14514cbd8b4cdcddcc4ccfb6ce2227b33dcf127733ac1be23c87b4a554284cceb49c885622b5cc641c027cc5ccccd9cc0e2bb21b22e2ab1db1edfebab4b35d0ba9bb5ce8ba7bb4e302736f54951424800e8bb3d93a5adc9bf3e09bf0da1c93b70,
  0x1e08d77eb1ce1d61d82defd94e0106aa5bc4cceecc3e26eb91aba5d004d5ecc0cb2d5de31cb7c96bfddfecb6cb1ccab6ecb3bffc18b99c1daf4dd1bfccbfb93cc3c59bd53bc3b23b03ae31b1ab10eb880085cca5c50a45e0b3cf2b87cd8cd7b84,
  0x1c3b48f126b86b83b78c3ec3cc3a487102c0bc18afdd77e98acbd9aaca1add92bb1c13c1216fa5ea10b5135da49b7ab86c3fb83ceac15c3db78dacdc1c60c3bc3ec47ebb1aca2a48f126bfcad809f5f3bf8c3cbf6383a08390cf3a5cbd2d97d87,
  0x1416017c23e1d10b02710702541d43c004ad0cf532acf4277328279305ccbc4bc74bf2cb9c4acebc4927da4f319284dd13574f6c48c26cbfc14de4bd4c25000582b8a35434c34432931b2b327ee33ce210ec13ce713ba5fa10b5135da49e32c3d,
  0x1c1dc1c3915a1583540141a60e30495142bb3d93a5eceaad5b7bc0cdb2ba1dc1bc5dc0db0ba0dbfc17d66e9de8debccf0c15acbd9adf5c4c00031bce2d92b41c020a1a6181a27da4fc48453089aca3b72b31ad178171c13037141a602e3312421,
  0x1affe2caf7ad3d61af1af0acbbc3dbacc7df5e2624617ad7a1ada63a08bf3bf2bf0befdc4a61c60e19a221aba5d06aa5be9aebdeb2de0defd94e01ceec4cb38c14ae1e15d7a247a62ced587cb9cece209b927c7fd13ec2ba5fc1eb87b7db84b79,
  0x1bb5bb42736f5ce84951424800e8bb3e30d93a5ab1cc93ae8c92bf3e09bf2ddde0fdc4a2acf0bd2e28bcb1ada63cc7247a62ceeed8c61d85de0e04ea2df9e01cbfbc3c4cb38e2617ad7a31ba650ba140c2b0b713f0b9000bbe13c460a64a13c60,
  0x1d7baca32832331a30e1acd7406da66b539e50394ccc8e450081bdcac9bc7bcd03d519460a64ccfe22c1bc87ccee0a02713da19cccca0e2be2acddcc4b6c27733acb5bab27b33dcf1e23b4ab49cc6cc5cd9cc0b21b22ba9b1db1eba7cb44b35d0,
  0x131b3432d3caaca8ba1ba05b55c9cddb50ccf34e308ca9b6ce34de7487106b681769c8de258f57857f530e22cf1dfcad5b4fe23bf3cb7bc5c1bb4ec73c91b4abf2c38bfdc17c19c1aca7c9bce9c4abfccf6bd24bb1a2cbbce1dfbea9eaceb2ebc,
  0x1db3cbbe3941e02bc23cb2cb0cc0cafdeebf2cb7bc5e38cb6cb4c4abfdc17e37e36df65f2bd24bb1a2e28ed8ad3d85d99dd1d72e0cbc3b38dbad7031a17ad7a1aca67bea0b4b55e24c573452dc5815390374d3e35c55cc4ce8379370495145353,
  0x1cf027b306c4bbf2c4ab87c4927da4fb8434f4d3ad5ceabc5c0cb79ebec17c47c1debbbfcc593c4cfee3de3ce3be3acf7a56e94acbc15b31e35c4eaca31a247bcfd5803c5cca69106176a08bf5dc2a6632246852a241d5522c42603f523444dfc,
  0x1ebbdf65f3aca5563bac03bface2b8803c5bea6b4d3ceac0cb78ebec47c3eebbdf65f3c3c383a08390cf3a69afce90ea406aa56b31e35c4ec15aca31ace2d7403c176a6a328ccbc74cb9e204f6de4d567fd27600ae30cbc27930516fa5e141a57,
  0x1e35246a63e19a6731ba65ad3ae6c4cea3afce0ee8dd82ac4af5d99dd1ea2bc3b31bc1d70d74431a6d19a34c4ccc36450081b94bdcaf4bb8af0bb7ba6b86b85bb6b814524d7bff0005563b2bfa34f1adbbe0390a1a6c4d3ceac0cb78ebec47c3e,
  0x1bf21aca22dddbe8befbe61776c62476c5e91e0ee8daede8c10e9aad72431a6db38787bedd7409fa6ece6542e18eb8b5eb5ab7cb45b86b854524d7dc4a6c038b534d334e308b6cb65de7e34c93d00487106b64b68aee176a6a382cffa6bc15c60,
  0x1000d049e5c8e13ea10c56bc735d9f8c5203d4a3ac9b7cdb2b7bbb6c0cb76bfddb0e3ec47dbec4e1776c609fa6ebcbcc7249d03d02d01a22afeea9eaceb2dd8b31be62476c5aed10e9aa431a6d1afbdf178ad917aa6fa56c92e05acbb81ddfbe9,
  0x16cc1796c8be671e6c103a6af3c8d0ae45ed9d066bb7ba6bf1b0a220a35c23c4cfee3de3ce3bd0564c62769562364d62564e38e59e30e4123424a206e6b5be60066a91ad6cc71e6c103a6af7526c21af6ce62b67262166d61f66161d65661b651,
  0x1d1003cd132bb2460095645162416e14610b8c8db5fcd8cd72452b3c27b5abaeb5c5554cde49e48d0f34c34a32823e142b58a76003d68d67b01b003c8d0ee3ad76e4749947ad0da74a6fe46b33adc32c4990066a9360529b07ae3b3e1aea221ad,
  0x1451395388d0f35234ec5334232dd16d1503734ca7b324b4fcbdc93e0006ba29d06b2e06fe3f5bf38835534e1ac070178a7aa2320ca24deeec3ec2bfccf6dd1cbbbc3caebc1d14430057afed87ed2eb0e4acbe1070a4008328a796ed246a3a753,
  0x142541d415d0f35234ec53c63bbfd1a037005a7d70327200a27570427770527970627b70727d708b6b787d07070d1900a27370327570427770527970627b70727d708178a7ac83adc3605255682c8bcac27c263549f8b5dd0627fd18e4d5bf465,
  0x1cecc93cbd06ba29d19c83adc3605255682c7de52825544ca3574f634ca7bde4ae6009489b4ebf2e00bf4ccac74b4dbefe51c7242c04db70d62106a1b0a1610d79bb9e12cc3c28bc7cae03d519b87cc7d14b84e11249e50d1be4fe4eed9465451,
  0x1df44bb1a2df331b442d5ca7d328a794140113534e4457094e10c86c483474ae106a1b4640c5bd4c2544b06abb9c28d60c16cc3b87bcbcaeb84bc7d13d14acbe53d87eafec4ea4e5234a246bbfd1a03cce735aa7ed1c105173128dea48e58bc98,
  0x1b2b587c74cb94c31ce32346752bcadc9722d52244306d59ccafcecb4bc9acbfcbdc96e8bacf2b13e7b4aec3cc3c3ece9ec2caebfcc51d1409f5f3753d20e54e4ee44d1fd1ecfae42ed335b356d1d2461ac178ba40a40085bea7fc5fa2409f5f2,
  0x1e00382cffa7faf2e57d14753d1bd0ae45ed949935b35635235034e34a2461acba40a4008178a81d1cd22d21a74070c5c59cc5100941330f161caed14b4abd2ce9bfee9bedae55d575972782762461ac178ba410e06a0a1a80d1cd22d21a74070,
  0x15682c8bd0bca3579b9c294640c713ec2b0b045e50835aa7eae6e92c16cc3b87bcbcaeb84bc7d13d14d7fe58d66edae52246bbfd1a03cce734aa82d1c105173128dea48e58bc93c83bf4bf1c74c72dc4a80277304279329c9806ba29b4bceccbd,
  0x1c59b02c1cb003915a9d24494148d23afeaf7ea4e523420a4179a84078d566e4de527b44e4c05524c134aa822419f6c16b87bcbb84bc7d13c56d7fe58bd9c2ad1ac8f038a83a74d24d23178a813514dc3534e4559290457096adc36052534f4d3,
  0x1beeed6d2b07000809fa88198e0ac9ea3e20ca43c7ccb7bacd2abaad29ba8d28b1cc93cbfae806b586e8bacfe09c74cc3e17dcad27e5be9bda9e5ae59e3f1abc66008173a87a6fe46ec6ada47ba86d1cd22d21a74ec64cd499178d0da85003b04,
  0x1d1ee3bd9fd9ee60e5fe5ec2ad1ac8f35da8a2b3bcab612416e1c8db5ebc7cc7b5ab5ce49e48c2a13ab5835aa89a3ec7d20ca43c7bc7ccb1cb7e2fd2ae2ed29e2dd28c93d00d2fe5de5ca87b1ccbfae8e8bbf2acfe09cc3ddcda13c4c35dafc32,
  0x1a88e57d14d19ec8e9de27ec4ea4ec7d1a008070a8bd1c13b17313a493d31c5ca1eb4be613e735aa89038a83ca0dffdeeb4aec3ce9ec2df6a88071a85c51179a84ce0bcdae6c61d62dbcd60e57bcbd14d13249d03d02d20e54e4ecfcc31c30d1f,
  0x1ec5e62c2a1ab17909f07103cce7106a8fb560c813f0c713d0c613b0c5465526145e4836035c142039a8ea85c51ec64cdd0d008178a8cd1c13b17313a49359bde8c40cbde29db3e21e1ecb0cc0cb2cafdeecb7b4aec3bfdce9ec2cbfbfce8b09f,
  0x1bcbcaecc7d14d82e53d87edad04dced15c8f0a4a902c8bcac29c8e5695254640c713ed340b145e50835a13e49259fb4ab49cc6cc5dc9acfca03619a6499a74ae6cd9d24ac4cd2cbfae4c16e8bbcbccad33cabbc7cc3cc7b72da1b5de63d88d7c,
  0x10081aba9106ad5609d13d09c44a4ae4584ed3460e435412347e54548c584dd5ca6312a20b4eb4de12e11004ad0466cabb26e10106a8fb74b70b04b02b00d8ba8e3619a6499a74d24178a8cbc7070a8b35da8ace0bcdae6c61ac4cbfe65d79e64,
  0x1e99e4aad1cbed35a6fd5a4999af1ab74dae2b07d19ae3b3e47ba933c8d0ebe3c2ded630f1ac1afa94a7c178a6fb3ee467bbd09e4d1af47ba93a6fe46b33c51d19b3e1aea221aba91b07ac60a4a90e9fedae55bc8d15c8fa92160ad3e64d704af,
  0x1b5ab5bbebc54d13145d36d02d1056435db5903ca98993bcd23ea9203da96bcbcc7d3503bd02d1054ad0f1ac246a970b913eb560904544e213d0b113b0b04615193519d9e24145e48d0f14203da969c7bc20a5754ae4af2e571afa94b69e9ae90,
  0x1ecadaab94e27ec4ea4e68e55ae1cbed2ba9b50f45f0b403ca7800035a326143a9a0b4142a96e2403ca98b50c5d246a97cdd27cd3a345c0fc11cdce13ec9e6627fc41e3f54a39138e38838635d3283262721ac070175a995164610b8c8dd80b60,
  0x1beaa9aca9ccfcdd27cd3a345e6fcd0c10ecbe6dd27e6ce6ba99db3e21e1ecb0cb2cc0cafdeecb5cb7cb6e4bcb3ad5c1be6ac73b4ebc5bfdc19ce9e69ca7e3ec1ac17df6a8835ca8b071a85ce0d14ae6c61bd2ac4cbfe654afa91c51e8bd35cc3,
  0x1d3f0c8140acc0c713d0c613b0c54655255682cad8ba8e3619a6246a92499a74d2435da84ac9bcdc61bcbd1303d753e70e65d79e64bd24afa91d23178a9bd35acbe583abd05b2dd09d17e5ecd4a9c99323ea76bcdbeb03da96c54c5d246a97447,
  0x147b0cee74d3de73e72e71d88afad61ea2e62bde173aa0001bce039a8ebcb361208d13b11ac8b0703d755b0bac6eccd973abd05b2de4747a0700a5a9f156d40adfec6178498a9e9afc51b07ae3d19b3e47ba931aea22d351aba9c3c8d0ae45ed9,
  0x1d4303a424464c23ea0c1faf2321322d4171f6c7cf4c39c0fc11e13bf3b4ec38c1a0a0be7a9f47b0cfec9e79d2ee5caa0e74d19e78b6daf5ebcec7070d42004e77ea0e76c1faf23172f5d4171f6c7cf4c39e6fcd0ecbbf3e6ac38e750a0be7a9f,
  0x1d2fe5dd3fecaeb4e8ded7bba35cca20a1c04175aa59f52479f9beb249d03d02d10352c5334423e03cd446e1b62b7fc8db86b805564d3b852472a6b83b7ee49e48bdb32223e14213ec12aa304ec23cb2ae9d5c47ccd9e1dcbfe8bbba329326008,
  0x1bfeaf1d3fecad78da9e8debcec7ca20a1c0471eaa6aa3b51e325c7ced58759332a323466d5c460b26c9fd43d45321322d41b78cf4c3ec39c3cc0fc3ac11e14d44cd6ac9bf3b4ae7ab4ec5bc0cb76c38ce9e36c1ac5ac47bfed42c37af1ec9e79,
  0x1c41e3f34e27ad46173aa7563bf2c4ac4934faa358b30632346631b442d5c43cb26cd5c86d43b513192fed45d41b7acf4c3fc39c3de6fc10c3becbe6decee6baa5bf3d44ad5ac9c38c1bb4ae7bdc1c0cbc5b76d19d42c37c19ce9e69dbfc47c17,
  0x13e9d28ce9c93bfcc990a574ec40e29cf6b6c5cc3f4c37ec9d2fd3fd88af5ed7c6538635c27a272070175aa9002cd6d00e5de5caa7bf2b4ec4ad19c1ac49d3f3bdc32beeed627ad4634eaa8a4fb6ccf1ecbe6ae75d3de73e72e71b6ed77e5adb8,
  0x1c3dc0fc10c3becbc1be6abf3af1d42c19e75c38c37c14e6de7decee78da0df0af4ea2e62247d46037173aab00ac39e6fecbe6dd27d3be6baa9ad527b6c7bc571eaa6c17db3e6ac73d19c37e75ca7d3fd88afcafaaf7ebcec71420a1c04246aaa,
  0x1aa9c7331a28a556a6bc3cc3acdce13e79d2fe5de5caabca7b4ec1adb3af1e7faaad42d44ac9c0cb4aebeb76c47e7edbfdbee74d19d3fe53df1d65e8dea4ec7142c040a4aacad046600543cb26c86d433192fed45d41cf4c39cf13222a6b7ee32,
  0x1aadbcbecc3abd05d76e47d47d485574830f6e7be690a0be774ee295cc3f43905a8495147e74d23e78afaea4e62179aae208b07360a8ebebbceac8ac60a4aacbcbeccaffaf7dd8e62d47070aadae7460003442e10d43d41321322c0fc11d4527a,
  0x1bebd00ce3ddeb7addcb74b70d48d4cd19d13d4be80e583c3dafc32d4ac2ecf8d9edb8d18e5fe5e486446278276e330a4c04343ab2d49a86498a9ec4d787d07178d0dab0a8ebebbce361408ac8b03ac7ac6b010a4d49a86498a9e179aaec4d070,
  0x1d48bcbb72da1e80e58e95dc6ed7d5749348d486278276e33142c0409fab302b41f44ac23ea0c1f00899e30e260d60c1ec14e8123f25c31a30627ad4d2e5ca8dd5eb8d80b60b5ab5b564a98d8ad2ae2fd29e2ed28e2de66e5c10454a4a1e34c93,
  0x1006002107ab4442d5c460cd5c9fd4300941331a30630f26127ad4d2e5ca8dd5e1caf1ce43212a0c1e3272b5c14c8de81b60b5bb5e55d4f1564a98b7be2fe2ee2de3454b4a023fd4eab2b5fb5ab5cb7cd2ad29d28c93d00bf2befe1ab78d33b7a,
  0x15c13b1c5bc3a38556bc1e564a98ac9c5acdce8bc06c1406d59bc55c0cb7be84b4ac0bda6c47b99e835cbd50c07b97b96b95ab3ec9e79e6648910ed2dd33e82e80e53ea9e0edf0d6fdfaed7bccc04175ab543cb1c00943741b020c86000318316,
  0x1617ecfd66af5dd8e5227a173d510375c6ab8004e85e77c1fe76008aa2107ab4319284c2631727d5534c2ae845008144e07a32232ad4527ad4d32cbdcb85141090b8731a28accbb834544dbb84556a6bc74cb9e20a49b78c3ebe94bc600d44c3c,
  0x127aab8c3dc3bcd0af2c06c14d3ec55c0cb7be84e7bda6c47b99e83c9be36dbed3309fab9e82e7ce71753e87d53c45d52ea1cf8d9ee59e3f173142106070c12aba1a434fa49b72b7ab74ecfd7cdd8e5214203709fab9aa834fa49e32bfce8609f,
  0x1106abc002d3e06b586d26d3bc74d54cb9175ab5ceb071ab03579b9179a84bdcd33b5fcd7bb8d4fb5abaebb7d48e84e7bda6d13bebe83e69da5d3fd82ec83b5ea1d05ed603c0360a1abb004e85e77c1fe76008aa2d45cdcc1eb4ace9b7d3172f5,
  0x109fabd004e77e85e76c1f008aa23272b5b5caf231727dc14e81328a76cd723f27fbae5554cdc0dbadb7cc0bbacd2a4b75e2baad295ba391ba8d2837e553d6d586c74c72b70beb0a1abb037abad33e82ecee88ec8df00a3d9ee59e3f173142c04,
  0x1b5acd723f27fb7cd2ac0dbae5554cdbadbacd29b51bebc0b4b75e259258bbaaba8d2842c04dc9fc86b7ab74037ab95ba39137e553d6d586c74c72dd1bc3bc1d48b26430057e80e58da0d8ed64e5adb8c41e3f49348e485483276e33142107c04,
  0x1ab5071ab0d33e82d3f753d20e54e4ed52ea1e3aed6d47178abe581b4e590320b4d27800ac6bc6a27d2e555c2a0ca832045fba152823cc70cdae1cdf420f227ce427b32adf352143bcbfc8d323466002ab431928431727d009489b5fe81328a76,
  0x1d23d48178abed13e783abe3ad76e47e894663222a6002ab4b7e3192fe3172f5b7a27aab8c3fc3dc3bcd0c10e6ec55af1bc3c0cb7bb7cc1bbadc91e7abc1c47b99bfdc19c36c9be36036abbb26430057b764afb96b95abd106abce6de7decee6b,
  0x132d9fb30f0614474a4d621429d9be9b79be8b73ea7ac0e8bc140a5755e89ecfaffe2c3abe3ab2de47247ac199e30e9fbae6e920099cde7f7401429d1b550a5755e89d3f753d1bd0ee3ad6ee5e006342ac0632ea7a84c1cd333915a9d4f494148,
  0x19d9be9b79be8b73ea7acdbea740247ac10a5755e89ecfe2c3abe3ab2de47ac39ab0099cd
]

def certLeftp5 : ℕ := 0xed5ed3ed2ecdebfec5ec1ebfeb1eaae95e63e6ce55e58e6ed88e67da0e62e4de56d96e4be3ee42d76e3fdc1d64d83dbfd6fd7ae1bdd9e0cdd1d65d91d85d63dbbdf0de6d64d64dd4dd1daadc5dc3d81d62d72d88db4daedadd66da0da9d74da0d78d61d72d58d8fd87d83d82d79d78d6fd6ad65d63d61d60d58abfb6ac35d4fc21badc36d48a89acb246c186f7d26c0bbb66faafe021437c9bc37273d27d3fac4c0fd3ed3cd3bd1cc91c18ad7d37d2ead3cc3d06d322b1d09b3ab30d2dd2cd25b3db3bd06caead7d04c34afebd9b73d11cfec45d07cb5cb4d04d12d10d07d0bcfdcfbcfabe3be1d08d07bffcfcc2fcf9be1cb8cb1b99bff28a567272c3fc9a6f660f3c8580cc901b42a3f1caeb9fcdf17a50f59c55dcba357ae1c23cd2ce5c8dce31acc6db73ad3cdec06cd61c4460cd5befafbb66cbfb2eccdcabcc9b2e4bbcc7ad3351a37b313a4cafcb4cb3a27afeaf5af3ca3bffb95b8124e482c9bb6dafab2ec96b175805535675a6c99b67aeebbd0a2297554b7aacbb79b78b73b7218fb66b64af00feb68c70bdaaf9ad3af1c51bc3bc8b42c74bf0c72ae8b1bc75af9b32c5fbc4c5cc5bc47c5abfcb67af3b2ec4cc36c42b3ab66af7b32c38c0bb99c18c33c2ec20c0bb0fafcb94b32ad4b76bfebf5bf3bf0b74afdbe2b3db2cadabd2b31bbbb53afeaf6b2ebbbba3bb2af9b9cb9ab94b89b70b57b7bb73b6eb6daf7af5b6cb6bb6ab65b5eacbb47b25afbb38b41af2afcafab3cb3aad9af4af0b31b30af8b2cb2bb1cb1bb0cb08b04b02afdafbaf9af7ae4af4af1ad6aebae9ae7ae5adfaddad9ad4accac5a6f3bd3b50704b71f234327d5bf1633af47baaf03c07033daa4aa2aa1345a6fa9d5536f96f80f227b6fd6fc6fb03ba9513d63935c06a51713b12010517317862a3e959b13a1280fb0d2a7c17347a3c43b13af34a1753c80a4a7c17b7872401ac72ba7814575300035a3ab0710cf0ce3c417b06f000a71628a7003b7531ac5625be3be3bb3b63b33ad3ab0a306a63132200a5cc00533ba55247a5138b32c1d09f962c5a600837a4b106ba491ad16020632d17a33f59a09f008a4308107f58002a1ab177a3e14355230019841c0045871ef677583a3a1e547c3476ca177357a33a321ac7350061ef48161b04e1e518d1821775daa251c4a24a23a2220e0041ce2e52f75426081771aa0e3000142106a1b03910634e10e5e40005a2308211a0d5171ad002a083915e20086e300500927d10e06b43c5eb0250043465bb09fa0354200824a03947c46013d12259a5765405863d23bd6176065d09b831b2e51e71c64f11bb17929e070391a002462439fd9fc0a14ae2bb06d16e5c86329fa9f90019f85123469f59f349871f9f29ad9f05635f71a44d26074af3bb3b83af27f06f34761b5f73d23a65865623476361f15ec3c33be3bd3b63b53b33af3ab62830e13b23e6e49e52814cb07f24600405004f04d4892bb6363f339c6115ed5e35c049c6ed6c506b03757f55b5a227a4c41bb18f4bf4b94b74b300241303c3b203c26b4b25d15bf62b0033b23ac1771421025a15624093f33a66446325f36280009ca0011431af5fb0a56ca3b63ab1b10a36281af0000099db00534f9da35d9d99d79d63c508650c5c32b328917a49c9d21429d10097532469d081a3653426aa49b05b07023e1422450386c171e00506b4b117937b5410df1741429ca13b4cc19a5eb5d939c38655c54a6c20f914016f54137b5d26609c81c21bf1951736104b34af0a009f66b6bb3c93bf3b73ae3aa1ae9c73c53b71ac0a20b80890865114d21616cc2a42894f75121e71c61d01f11a42071631a76166315f264300337669668300a6ba6b24137027006ff6fe7016e10092b209b0b30b26b450c4f050b3540390391414a39bc03703a9b93245813c860f9b833f3e962a3c21ad06d9b775417a17410e0090069a92b27bb06f7871789b441771f0001769af6b86b60009b29b17bb78706b2b306e0086d003e10d02223701721743345842142200012a1190f50e31451063f43a73f13a41f21a500716a1691686395fa5d55cc64b0036445c04093655bb5336a669b68967d67166565a6556506bf6be6a86ae6ad6ac6c36c69ad6ad02a04e4424819ac0059ab10b9aa72b7299a71561551541539a61711761720066b97869a000099e00499d0031a200644713f6b375299316274e5c320f980
def certRightp5 : ℕ := 0xeaded4e95dbbd76eb2e44ec0eafd72affd3fe7cd83d3fcdce58d39e53dc517bdbbd6fe4cdfde43e41e40c0be0edbbc18e27e25e1ce0dd83bbbd87df0d63d91d85d65de7d65da9bebdb4da0d83dc4dbdae6d61affd72c30c22affd97daada7afed97d96af4b43d90d88b2eb5dd62afed77b0ed66d64af6af317a03cd3fd20d33c22b7cbfdd4f246d3fc14ce9273d27c91c0b273d3f10941ace9cf6d3c6f7d3bae6cf1c06d3dd25172b4ac9bb6bd38d2fae4af1acbd04cbdb3cd08d30d2e174d26628b3cb6acc3af0b32c35d06d04bf1d12d0ac33d17cb6cb1af0249d11b2cd0ccfecfcc2fcf9be2d09b3ab99cfdcfbcfacf8cbacb5cb3c1855758a274b7acaf2754c15c4388afe1074192b1ce1afaae1cef45e597589cbbcebb81cb8cc0c68ce4bebc4ec70b72acbcdfcdcc064c0320c9fb74cc9b65b32aee318ccaafcaf1ad6bd8b6acc1247af12b1cb0cb5c18071caeaf7bbb71fba00a0c4e20d530c18b6eb94ad3c9ab1848d483486494c93b66b6424245b55a587b79af4bf3bf2bf0bef4b6b68b67af4484b6cba1c83b94af4af3b31bcbae1bcfb7ab73b74b1cb17bf6afbad709ec5e06abb6b99bffbfeb64ad3af4b31c47b3cc41b67af9b6bbf3badbfdc36c34c2fc21c0cb81b6dafbaf0c05bb6bffbf6bf4bf1b73b6ebe3be1b3cb43b70b6aaf4bbcaffaf7b6aaf0170b39b9fb9db9bb6d1b0b72036b7cb74afeafdafbaf6af4af0acbb66b5fb5d2b310aafdb31b42af3afdafbb3db3bb39af6b2eb32517af9b2d06cb1dae8b0db09b05b03afeafcafaaf8ac4af5af2ae1aecaea00210cae0adeada41313a21017269667d14262c4c899300a0a14ae671a7435c1420a13270361060093281741ac06d27727548200a2792772756b30090050a500059aa7049248c487a6f1ab4c75ca38e49248f48447b0700cf0cea71665660352a6fa711ac1796ba6b924623e1af1436b46b3a7135d6a60a41751736a66c36b9a707536507876b46b26cc06b3a669b68967d67165a6556506a809f9ac27a3f314027907131b1773d25934c30365cb59803737b34644a0372474af4cc00031b35b59717721052e13f13b06d41f1ac17820d9d958734d4b843c10a5923283b82e51434c632635c71f1ab35d10d20b00027c1704c93295c642d3273173153134b510b32110720d1aa24042232234734b5835c34b216047e6aa24610e13b4240254d21775bb00206b58b0080056cc24606c06b37f5bb03c24113c2422b314209f3185bd41c10617907110e34a06d20a20f10752f42532732149348b47f48e38a3875c65c35b706d58e5824c64c03544be4b255c09f00017634200954b03d0035bf5650023454b109f39003c03624603734a0394989af9ad0a517700958a5be4bb34f4bf5c068367d66b6c36ba5994c24ba5c75bf38b38327d5cc4c94b969b69668968367166b66565a6bf9b400524624313f24355545024810810d10b10742d3284c85cd3815c55bd4b75b334314371f0a103c59158959824355335334b6106075ec5e306a4130703b706b24154f4b34af4c70a03ba3ae1ad17116f4944863943903825d05cc5be6716b627c0389d13504bc0031ab6776716506bf6be6b69b407006d13e35703700003d4981ac00045335a0a55625571ad0373430004472446b400014117137716371f32d10f1722401440099ca75300013a13d44b3475b637a47e17617214008145134d4b94b55bc5b838037c78748414200647f37b5b73b10a11a91a31a71a54c15ec5d15bf0033b57bb0003c53ba3b23ac1b01ac3c93bf1ae0a413d14113b4604521ab75324324555e56435b35535635c34e3603430074c24c84ba4cc09e3653c33bd27c27f03b30e27b27727527327913d24024313b14113f24956345945f35a03c00100544603d00103c13f3555913895c54c159638f5cb00027d09f4c71ab00017817206d1760716a89b16c36b817a1af0176ad6c66c647a06f7879a74992b26a86c30023aa07020e20b42700410b21110920d41b52741751b00432231f31731332831a3913835cd5bf35d34f1ac1a91a71a54c94bb4b24b04cd0a409f0a15d15b23953763c83c43be3bb3b63b33af3ad3ab1b10a362821310f0077bb71f07171e10710941e42c00300032c0044300a42af51717517317116f49800617817416e17b00027399d30f10c41300031a0084a300514500023f3422b04ae008534

def expandp5 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 2756 then sym :: acc else
      let shift := 12 * (sym - 2756)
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

def fp3 (x : Fin 5 → Bool) : Bool := (3974160384 : ℕ).testBit (tableIndex x)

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

def fp2 (x : Fin 6 → Bool) : Bool := (17068888878338801664 : ℕ).testBit (tableIndex x)

def permp2 : Fin 6 → Fin 6 := ![0, 1, 2, 3, 4, 5]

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

def fp1 (x : Fin 7 → Bool) : Bool := (338927096389212681320625409419481448448 : ℕ).testBit (tableIndex x)

def permp1 : Fin 7 → Fin 7 := ![6, 0, 1, 2, 3, 4, 5]

def permutedp1 (x : Fin 7 → Bool) : Bool := fp1 (x ∘ permp1)

theorem depp1 : ∃ x : Fin 7 → Bool,
    permutedp1 (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ permutedp1 x :=
  ⟨wordInput 56, by decide +kernel⟩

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
    ⟨wordInput 45, wordInput 0, by decide +kernel⟩
  have reduced := gate_elim 6 permutedp1 false 7
    depp1 nonconstant rotated
  rw [eqp1_false] at reduced
  have := lowerp2 7 reduced
  omega

def witness : Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [10, 13]⟩, ⟨.and, [6, 14]⟩], 15⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fp1 9 := by
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [FanInTwo, witness]
  · decide +kernel
  · decide +kernel

end PEqualNP.Outside.V_meta_106517__k9

theorem PEqualNP.Outside.V_meta_106517__k9 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (338927096389212681320625409419481448448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (338927096389212681320625409419481448448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_106517__k9.upper, PEqualNP.Outside.V_meta_106517__k9.lowerp1⟩
