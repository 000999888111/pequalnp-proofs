import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_106609__k9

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

def fp4 (x : Fin 4 → Bool) : Bool := (57472 : ℕ).testBit (tableIndex x)

def rowsp4 : List ℕ := [0, 5, 6, 7, 11, 12, 13, 14, 15]

theorem rowBoundp4 : ∀ r ∈ rowsp4, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp4] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap4 : List (List ℕ) := enc2 4 4 (rowFun 4 fp4) rowsp4

def packedp4 : List ℕ := [
  0x105685d45d2c30368612c556017800035c35814485faf02456b645986013d45a13f45b00024224023e14485f03d6b400585e14105885d85c85b85a34c8598586ae00b857da48501ae45384f0a52b26a015721084e15620d15520b15400021284d,
  0x1af224540986e86d34230e1436c525100486c24caf151686a86900f86810f01010b00e10900d10700c00086786603710b03610703443129c86500032d20e20c20a10e0096bc07414086407313b07113d0720008598632d556418646006586213d,
  0x186faf6af585aaf424421185f13e87610a03c13c6d54110712f547b07887587417942017541717341417141284f3761768732bd45505187213d048af34532b285c0388702b900055834e34c859af03516c603d4462a403c40a24600986f241407,
  0x12461ad17310e8860a16d800924340124140023f3ff13e6d513d6d68855586c686faf6af585a35134eaf421185f87610a03c6d716988487b24200988386f879af9af888286d34e24624403c13d6d600988188087f87e23f3fcaf787b8600396ae,
  0x186f0008ae24403c8ad86403bb0513d0414462a48ac03c6d714153827d1bab0435f8aa8a98a88a731d2688a6b0327db028a41436c58a38a28a18a03430d089fb0189c89b869b00d1eafd51712f892891afc85087ad1d17942487788b88a889afa,
  0x141d258b0b8bcd1f34c6db03d2ed8b88b78b68b5b09b08b07863892af68508898b088b0004858872461ad85f13c87609f06b00534e6dc8702dc0392a98afb068ad8855586c6af686d35f35134e24685f13c03c34c6db40124200924140023f3ff,
  0x1b1210901741f261b118c5b108c234e6dc03d2ed8b88b58b2897b0fb0eaf688b889000b0d8872462111ad85f87609f06b00513c6de16a5562b00368612a9879b0c8c186d34faf48c06dd2b987b559171883b0c8bf13e8be4881088bd013107011,
  0x155614153827d1cb35b107b1b8da8d9b1a8d68d58d48d38b88d28d18b55c0b196d88ceafd8b2b18d1eb17afc17942485086faf687788bd1d88988a48608c8ccd211738cb8862466df8702af0392a94530474508ca8646dd8a0d205881a6b14b13,
  0x1375b1fb00895b1e88f8e388b8b08e2b1d52d49346045db1c8760a48860376e12588e0b0b8df8bc1090178bb41f2618bab118b98c534c2aa8c45541628c32420098c224517f8de5632ce0388702d310b49eaf9af88dd88213c6de03d2ed863143,
  0x16e38ee1078db8ed8da8ec8d9b1a8d68d58d48d25c0b193668eb8ea0388706e18ce894b23b00b22b17879afc850d1d8898b088b8dd8e8888493b0db1c10e8e703c00813d6e20048e61070208a78e58a6b0327db21b0287f8a48a28a389e89fb20,
  0x18d28b48f28b1b24b1eaf688a17942488b14340a86d52f524b1c17313c06b03c86a09f6e436e8db4c61078da8ed8ec8d98f38d80372a78d75551648d6b0b8d58bc8d48bb8d28ba8f28f18f08b9b1d5244934853c23b93b4b1c8ef06baf086a34d,
  0x187bb020396ae8a48a28a389e89fb206e413d6e234d6e314340a2466df8ce89389ad22b17afcaf685087788988bd1d88a48608c8ccd211738cb88603c6e506a8f486087b13f52e1415380392ce27d1cb35b107b1b8da8ec8d9b1a8d68d58d48b7,
  0x16e86b8143076b294652ed8fa8b88f9b2809e8cf3424ae0d08f603c6e58698ce51712f8b2895b17afc87a85087788988bd1dd218cb8861736e76c51428f78c003b13d03ab0587a4462a486d30e03d8f635fb278aab268a98f58a831d268b0327d,
  0x10058ad90c88590b87a90a9098f486d35f35124690803c0376ea0048e61070208a78e58a6b03274afdb30d1d3251c1b02b2f8a49078a3b2e89fb2035b5c1906309b2d9031749026e70a39019008ffb2c8fc424b2bafc88b8b0d21b2a8cb00806b,
  0x11096fd3ed8df1093ee91210d3f310b3f091100891000390f0a13424cd1274ae0d00a54720003c93aa3603430a203d1ad6f312d20c84e12e21112f21313020b12c00090e0761426b800032d14490d8702d30392c48dd8e800035d358af013d6ec,
  0x152213891131a91d00391c00891bb3252125752d27291a41c91932431821220c20a0031077020208df8e59121093efb3391852c14191132400800391784e147b3220d14152f27d52d27400032632421220a916000915005261b3100032931a86a,
  0x11b092e1aa17714492db3809f70b02c92a92b86500870991210d4b5b3631a24624320e14213f10620c70a4aa92a1096fd891d2310d4b5910b3631a24624320e20c14213f91d709470070425928927926b35b3484f03d92126091392091291f91e,
  0x153114b52213720c70a94a49432994935d2db10d4b546006594848830e9473512c024245b454050862b41b4094394294194093f93e93db3f93cb3e93bb3d938937863936935934b3c933b37932b3bb3ab399113c93c73c53c23b993092f24620e,
  0x11ab95117410e09f06d00620a7110d71a80071a51011a3100b4589ab440a400394fb438f000094d92e1aa94c4b970e0cb94e0a40038f093900094d94cb4301c421b423ef920912b3391891131d10694b26f42001c008000920003283005262918,
  0x1b4809f714d2492b95e0004c94bd10e1081060091ab7133f3b463f086520d1325201319120086fc91110695d09c87595c1770aa95b95a9599078a39589579569553242743269549536bc8d6b2352513e8919520004bd3c23c032d2b321220e20c,
  0x11a50e089d89e0a097034f1a30d44b970eb43000d2b1b092e94cb5833b4990c432d29c43003692a91e20e70b17696f08bb5793f96cd2a4ba96bb5671393db55968967b54d29d28b4fd27d26b4c965b2bd2591214346e962b4924692e13c108106,
  0x1892869d2dd2396288b91090eb493602b320c1ac17891d1ab718b63b62b61b23b60b5fb5e973972d2395db5d89d89e9113c2d2b1ab91d0a17173429714ae0ce0a5471b5809f7148ceb5cd2cb5b865b5a867b4924620c92e92db487160f81a8007,
  0x1718009716d30d2fd2cb4c965b2bd2588f932962b4924692e92d03d20c719006b571770a195c96c95a8bb9078ba95897b95631825997a8d7b69428021d2eb67b6693db55968967979b5495e8d2b284c8978977b197178ce976b65b00d1e4af0cd,
  0x1463968937176451b71b702af20e8d2b51d318ced32d1e938950b6e921965b6d93297e84f71e31c27a24620e92e14492d03d1aa71a8a5259003703520b6c70b94297d17696f08bb5793f96c93db3f93cb3e93bb3d968937967b54d29b51d311ab,
  0x11ab0060a571c0038f009f35a97b4bd9814711aa71ab7313231825c0083ef41d012920918b3331d70c20c7198ce898afeb1eb4a912b4927a24692e98010671b005b4113f050b404552c0943941b7294093e58c30eb3f93db3e97fb3d489097071,
  0x1967b5498b95238498a989988b7797071c0a171d8ceb08d22d3388f96288bb76b7598586d4893602b31ac1781071ab71e702917975910b749849723190d99838e0afc89e89c89b8679113c094d1ab1070a171d4710086c130e0cd94e5179823aa,
  0x194196c94093f93e93db3f93cb3e93bb3d968937b7eb7d991b70b7cb7bd311ab71e98798fb1371bb6ad35d34b79b78b2bd2596288f932b4927a98e9801ac71f006b571770a195c96c95a8bb9078ba95893d97b95693cb1497a93b8d796898d98c,
  0x10701767222f89979645891a596327a45187806d30c17709791138438131c3182ae99614207048972100514503f1418c003b13d03ab0500014299506c4632e499459a3324970bb32b28b002953265b7486294297db41993b4096d94399217108b,
  0x1b8639311f9a19a0b854cb38699f0a44482b200bda4b846f3b4cd25b08d36878b83b8287794f99532a292b8131925d99c8ce93298742099b9193aa99609eb481077232fcb802f74850845891a5999b64b7f27a4519113813182ae9969988fb142,
  0x17270a0325278490312428023b4601341d25d9123180859a64842f700038d38117710810600906b7260b332828949532793d96406b30096348708e87831b2669a607146fb31000390383177009b899a533006b2f74960bc485085176722d37721,
  0x102792a9af42026eb8f48930cb80726b8938c0fdb8eb86b8d38e1084c436ab8cb85b8bb450a44482b200bda4b846f31077239289388b2da59ac9ab9aab8a927b4b857b44b4a99d94f8789129958ce9a614346e07146f0003aa2469a709eb48177,
  0x19b59a7b913aa72c9b407b17307a17107916f07847a2eeb9372a00039038437795192c9b30b1495327999d3730c000390384b9206d72a3429718ce4ae0d00a54720003aa343b911ad729005b9045f2d235a1cb5963204930a932728113b49d42a,
  0x16213a161d39b61f39661b3950006249bb86603710b036109035107034431296b03298b94339b802ee47b07c86900972784dd239a69b39b99b8b8d9a094e9b7b8b0a44482b200b921b64da47873eb9b6b65d361ad729b83b8294f9958ce93290e,
  0x11a69be3e9b97857b442b33ec1af3eb7523df0007ba2ae2ac2a82a61aa1a81a41a20a478772f3c900671c9851aa72c09f35a99f898d389959329b59809bc3936263903762f462339106e3d230e2520063c671e3de7523df7863e07ba3c562b3a6,
  0x19cb8fa9ca8d484f9c99c827a9c714207003d06b73399a32406d3034950af48608bb9b38292c9c641ab9a27741927541827341792784f27c27a0709c5006b999c29c19c0000395382380b92b984322aa00b2b122795797c8ce9bf35a2d089ad39,
  0x1ba499db4a99588900014203d9d70069d696eba3d3b7339c6b988a3b3f957b3e9bfb3d937b7d991ba1b52b51ba0b9fb4fd27d26d3a96584f27a1ac1aa176142b9d1ae7346b84652ed87a3601e69d49289d39d29629d19d09cf9ce921b9c9cd9cc,
  0x1d3db07b7ab79b78b2bba7b4aba686d98e17617417098006d7381e527a71f97998593b9df9689deb71b708c95d09dd9dc9dbba88cf34cb6ad3cb7ab798c8965b9eba79d9b4aba6488093ba50008ae9d806d03d16f73772990f8b28954cd127b79,
  0x133793bbac1f05b31f1b6a89ad391af448950b7999d921ba4bab3772eebaa88b93248809547b07a86786d2b39e306b03d1737391e527a71f97998593b9df9689e2b71b708dc5d09dd9dc9dbba88cf34c8db8c89e19d988a488095ba99e07378ce,
  0x19e74914883c53c23c0bb12b31ab1060a492c00873bbae717983bad98589bb58b2037f5cf23e39332d4970b748809316e902739b93738bb0d3ed2cbafd3aba7b4aba686786d98e9c79e503d17473abae717983bad98589bb58b203885d1249395,
  0x1d2486592b94bbb34c8ba88cf3424ae0ce30ebae73b8ced40d3f9129bd9858679e74914883432b31ac1060a492c1ab73c3f29f092a9af9ef9ee9ed9ec9ebbb49729749ea8dc9e98db9e89e193d94b97fbb38d24c8978977b19717bb2b378ce985,
  0x19569e997a9e88d793d98d98c97f98b9528d24ca988977b1971db7698610673cbb51aa73dbb0d22b82850bab9bc88b932b2d9039f12469d8b3817573e2299579e19bf93d93797fd298b4d31bb0da5d419d788b9329e74882b32469d8b381aa73d,
  0x192848971fd429a69ab17673a17573ebb0da699db44babbbcbbbba6b4a00098e1709e503d752740004bbabb9afdb30bb8bb498495dbb797398310771db5db0189bb2035a8ce89ab25d3fbb69bd00726d4bd0ee985af134331c1ac0a41ab73f365,
  0x17ba0a49f472f9362a72369342a922c9332ad20d7867348b4ba0b9fb6b2af3e81abd4471e3de752740950d43d36d38babba69b51709e503d1ae7410504552c0862b41b4094394194093eb3fb72b3e58c30eb3d93d93797fd298b4d311ab73fb8f,
  0x1bab1b110aba69bfb3d90e9b59f503d1a77457419f49c6850bc49bc86d39138224698007074473478772fbc32a72369342a922c9332ad20d94fb7bbc2bc1d45d38bab9322af3e81abd442473e20000a4b9d71f74300b857855d1c2b3448856000,
  0x1bcd93b9f7968b54938b78874d25d4698bbb3979985bcb745bca936b7094fb28bc9bc8da7d38babba68679b598009f7466c130e19c9f827a4631767300707449f7968966b3f9358f9938b78874bc7bc6bc57438f8931b3eb65b4d9f4b827bb3d9,
  0x19849fd10771d985bb7973983b58b5db0189bbca971bbeb00b4dd3809f746bab9329bcaf1980246747d489ee9af9ef9fc9eb9ed9ecbd0bb49109849729749839ea8dc4af3419e98db5b21f29e89e13762f2bcf462d47177098d3771f27b1e593c,
  0x19b39b8b8d9b99a0bd5bd4968bd3856b84729b6ad49d2cd3a8f6963bc6a01bd2247b9130e749b63b62b61b23b60b5f98498391695d10771d89bbb7973b5db010a097071c8ce89ad39b1eb7fbb6bb58679ff9fe004bbabb9afdb30bb8bb495dbb6,
  0x1749bd6a019d70002471aa03d14274b45c1406b414346e24515c24315b24115a23f15987a0086c187888fa0154a15e51798224703dbd60754642ec1426b414145c24519424319324119223f1915691959ba3611e749933959d33ab802ee47b07c,
  0x114303d06b74d0448ac97d94196c93e00038027d17714303d06d74c45b86294594694488013d0415551648ac94397d94194096c589a039fa463176734d2a93c27b19cb3d8f993b9f79379659689f4b71bdabd9d4bd4abd7b79b9ed258f687809e,
  0x1a060d04af341be49de4b9a05a0474c5b21f23762f2b8074dda9b3abe1d4d9f7b44928850bbbd429ab84f3431aa177143b9d07074e2ed90d3601e6be08fabdfda8bdc09e749bd6892246009850245409af224140786e963bdb9d400038527d177,
  0x194bbad962488098328beb74ebeaa08d50be8a02b28b5093bb65d2f938928892be790d9a99aa9ac9a8921be6b64a07b4abe5910d469a600034327a143b9d00817775129700486c29600729a000535431008a07037b4603610903510703400010e,
  0x108f99296c93f9c68bb8c48ba8c397bbed31825931a261becb31d2eb67b6694bbad93db559689678f996695ebf0befbeebd8da5a07892be5d2d910d46a0d88b96291136031d2b31ac1ab178008489752a0c3038c3a0bbed31a261becb31d2eb66,
  0x192e1a81a41a29510a409f06e06a03d008143754d489fcd52bd0d51bb4bb7bf4bf3bf2bcf462d47d37752be898bbb3bf1b50bafda790d9f4892a07d3abe5bcdb4a910d239f79d471fa0ea0038534327d1761430a406a03d0081ab75300696d177,
  0x174b14375427b19cb55bcd9f7968966bfed50be81a3a1fbfda1c9dd9dcbfcbfb9da7498f693890da07910984bd6da7d26d3ab4abe5d46a01246747867a17a1600696d9d695b96c95993d9c6b98db17531777510003c29303959c834392f27a1b0,
  0x142099b9191ab9b206d107757d489fcd52bd0d51bb4bb7bf4bf3bf293dc090c3d47c0897fb3c910c07177098c06c05c04c03bc9d56d40d33c01d46c009a4bff178a21d489fcd52bd0d51bb4bb7bf4bf3bf2bcf462d47177098d3775232aa20beb,
  0x13182598d7b69d2e522138b67b66c0e757935910c07c06bb3c0dc0cbd8da5d33c01967d4638430c962c00a21bff9b206d75800695cb5795a96c9078bb9588ba95697b97ab148d796598d98c9f498bc04b09c0bb07b1ec0a96287888fa21c00b76,
  0x11a39d0c19d58bf0c1794b9f4952c16beed57c15be6b4a95dbccc009e74871ab92da2300558875a00924540524140387214304523f160af3c1488085cc13941928927c12c11c1086d588278276c0f858319759006b579c696cd2abed97b31a262,
  0x1a241ca8a4c1c9558d8afdd5941d2583190d9d2058875a9d0c19d58935c1fc0794bc06c04c1ebeebd8d27b0fbe6b4ac1d878bb6c009e7b0d2761ab92da2300575b005871143061b9085ca26941a2527ca241ca8a4c1c9558d8893d59319759277,
  0x1bf0c17c22c21a02c1eb3bc02d5ab0fb2bbc4c20b37962c00a2106d758bff17885817675dd48d52d51b0375ba2294b979bb38b5b50b65c15b5bc1dd46c009e7b0d2761ab13ca2310675c8be4881430611088bd013247181b905632cea26a2527c,
  0x198db7498741c91932b31886ac2599a2f9a2a8bb965bdd8b38bab07c238929a89acc24b6db7fc0097ba29bff17713ca2831975e1fd8c78bac2397bb148d798d987b1375c9d388a48608c8cc9d29d01710af9ce9d19cf9cba278d49cc9ca997967,
  0x1958955c284900a19568d8324274b23d598d7c27928c259ab31975ea088f9c26be7a22c06c05a02c03bc9d5bb00c15d42be6bc4bdba06d46948c00a2117675da2c1ab85817876102b9eb9209af9ed91f9f09efbb694b95d9ecb3631d91da2b000,
  0x190d8f9c26c22c21bb3c0dd28d32c15be6c29963af6a06d46a16c00a17036a2f0c7499a2e42592892792292392492592684f395361a2d009af286e1420059b014105885d24717a245178881a2685b5612c5a253591c38a4b2fb933158a3907957,
  0x140786e24540924740a86f86d03ca31009af286e1428f70588ad24717a2451788815612c585dbdb85bc2b32585835876699a31406d3155941c39073580fb9584900a19563242748e9d598d7c27c2531975e1ac7619289aba08be7d4217675dc2a,
  0x1963bb2c2e9d49a645e05ea36246a35177c2da2386477240524400924340424140386f0008ae23e03c1417714881088664b310b49d91291124614210613b76f4021408be3fcc2cc2b13e13ca3314821084e14700021220c20aa3240623e009241,
  0x196f0af9629d1a279cd9ccbdfa2d935c1fd50d5db51c34b3abd8d27c33b6eb2bd5e9d4c3117292da3999a774771872a3313f77213b76fc2c9a6a169d4c31177c2da230052467739be1079e2b1bdab8dad5cc288b1b18c2f8d89bb850a32a38a37,
  0x1d5fc38d4bd27b44a38be5d2d8edbb69638eca019d48d8b1d27d2471aa99809f06a03900577671509f35ac37d1e4bd0ed9bb1a8007a371ad1079e2c36c351a41a2a3b9be1079e2b1b8daa388ed8ec246773c28b1aa22a32a06bb2b37be071fa3a,
  0x10717792fba408bba3f8ba87c939860937b901ad106a26a25597c3fbe9c309578b3b24b0f963c3e7bb3d9c3d1b110a1a51011a31000004c727d9a7a3906d77845f16e96f460175462000278c0fb92172071777750c3cc3bd609a531fc1c8f9a3b,
  0x14c677bc433802fb8b9a40a3fb06b90a26be4c429e24c7778bcf779bcd2751992731989f73422a154a15e30ebae8a5776c41dabd28d5ac40d62b64a32d6195dafca169d406b774a01867c31172c2da4124777a77717746f000278c0f17a998009,
  0x19a57784c677b06b77424777ac41be9c38bd8c15c44b64bc7c3ec3dc3117292da4109f77c0069c4d609a52fbd1fa409f2a3f71e76fb06b90a2da268f9c42965be4b539f4d630a53738b3d3db07b44c44b64bc7c3ec3d9e2a36996172c2d06a039,
  0x109e77e31b4930a932728142a02810cb1241f266865008c4ac49c4831a08e9a6c474863009b3997c4606d33a9b99a0b8d9b8b8e38e108b84128bd5b4599fb8c94e8ceb65d2fd2cb2bbc4c459d400036127da3510609e0a577ddacc3c9a6c3bd60,
  0x1c1ca3bdad950d5cb6dd279639bb9d4a38a379e727d1aac4d35b781a468660239f08e6b3242927352d2748d7984bb2b37c4c9a6c4baf149047a20c10600217777f6ae8a28a089e89ca459711afa4477d8ceb5cd2cc44bc7c3ec3d9fea36a43a42,
  0x1a40a3fb06b90a2635b781c090c288aba977cbded65bd9d4bd3cb4409e77e850c29d68c3da2f00020cd67c4e002a2a06b2f9381a48a4796a9be106dadd66a40d3ca3fb4487cb6d860d61b90c3da2600048535a27d1aac4d4c77829a531e06b31d,
  0x19aa176902784c2a927c549d01710af9d1962c19d5e8fa9cbc539cdc18c52c51c50a43a4ba2899a785181b1aa22a32c1d24676fd23b298b0a4a9d3927c32c2b59d56238027c278c0fa4313ba4906ba41173784002a2a06b2f9d1fbe49e24c7782,
  0x19ba993b99d60786a2dc56bf09078bbc55bee9588ba8b2d35c408eb8b9b6e8eaa3fb2bc2caf7a1688bc522b327ca4313ba34a411ad78700a9ab9a9bbd9a81769b409f95cb5795ad3b785c2ab9cb4bd5ec52c5138cc50a43a4ba4107078600a9ab,
  0x18b9a4509f788a3f8ce87c8b2d39860950c57b90ba4a265632ced618f37533cc03b2d0a16c4ea2f00020c1aed6735a7891fb8baa4f939a2d9378f9b53bd9d4bd3c1ad787950c57965ba4a3fd6187ca16c52a4e1ae9a7a4ba4109f788dac9a69f8,
  0x138c92cc5a4f416e96f0af9d695ba2749331db9331f596a53180a52b6424676f9638b086d563391c59c58142a4ba2827b78c41fa4a9279a89a9bbd84f27c070a52dac9a69f89ba993b999c29c19c00005679c9951142a4b07178a003a518f0a50,
  0x1a52c5a07178a5662e1562787a2d907a308bb9588638ba8ebc2cb648b98eaa1688988ba3f8afaf70003c03b4c51c5935f2b3a4e1adc2da4113b790a551b6997b9aa2abbbc5b2734148cc84fc5027a07017378f99a32406d3154950af49009db9b,
  0x139538e27b92c00249379431d5961c8997b9a06d31ec5b27341488a9d2927b64a529c584fc59c588fb07027a79351a862a31c1114153786dc58a56a5776b142005a1687a14153613f51986dc58a56c5d99a32da2a4970b7ba516e90278fc5c78c,
  0x18f8c5e8f293109e8cf36f4c6107a51a508cea30d3dd228639658749bbd5ea37889c36a4e1ae92da411ad7960069d695b493794a32bb28b0b6427a793a5284f395c59a4e1788fb1060020707951cab1aa22b29a068fa8a4b379978b006d31eb1d,
  0x1a4fc2a8f9863965143a5ac60797957a3bb538f8bc909e99e796c5fd30b00d3fa16a37c36a4ea3c92d00203979815f54a2a22483ce44703f3422a31443cdb97000039753797dacc3c9a6993b99499a2e795c5da5713b790a2d8a3c568b7bfe957,
  0x10b7ba516e7939c6b98b3f8a3991bfebde17bc6272f2a72362ad20d2a922c2af3e8b3e957b3da3b9379369330a537d9348f8c5ec02bc209e99e3e9950bbeda7d3fbbf1793e571e3de7523cf03a861798a3735a789a2fc4ec6120cd671ae799227,
  0x1b5cd2cbd27ba36134d07109e79c715b5cb0f94f1ad12890f8ce9b71af4730003c93aa3611b01aa1a60710a579b00a92292392492592617872bb8d9b9a529adbd49a08cdb22bd3628a60a5fa5ec623eb1ae799c4e000d6720c79a99a32da2a497,
  0x10710391ae79f0c39999c29c19c39c08f98f88b2b1e88b0003c53b92b3b9207109f79e4539f42b32490a537dbef09e79c39576234c1a7070425b65a30c23928b6e925c64c63be6d5e7533e500031985817979d0db89ca459711afa4479bb43b6a,
  0x18efa6272b1777259a1b8e9b99aeb8412890fb8bb8c94e9b70003c9d693611b01aa9511090a292c0090a57a1a444731ae79f85017746f84fa618598580090717a03669718eba51c66a5034d79ca4509f79eb6ad49d2cc44c5496584f1aa9b2c65,
  0x106d2fb878a40911a4d38034d3272ae1aa9b2c4d27d7a49be0db9de4b9a05a042fb93d97fb538d2933d6aa6234c1a7c23c69b4ed36c68b44b8aa649aa9ac850bc448909786d32731c31930f1aa92d0a4a281777a334b8b9971a45bd2d2b34da63,
  0x134d32c3273192aea3cd6b3807a84161727a5276a241e49629d0c19b9c8fa9cdd5884fc51a4c32c27c9b207006b7a70af1700069d1c53000a4db9217417206b7a52129653853099f4903a02999c0296e1710af9d18984852f9c53892997b2bbc4,
  0x1c1386d31985834c7aa9be0db9de4b9a05a047a8b53d66d3cb44bbcb7f91132c3273192aea3cd6b34d7a90fc9ea8ea9e987d38c78e13a792170c6bc1096ec6ad3b7a71ac45227d7a42b11fb5bd1fcc56bf0c55beed32c15bbcb64b7f17979d911,
  0x1a667a92af20e1777a38f2a621afa447a10717a017979d34c7aa31825c32628032d29c30ebae3ef42b02641d012920918b33b6ada6c33b6eb2bc29d68a0631d70c87810fa653c821313aa16a2f522137af1c6d20d7ab771c6caf3c14a31c1185c,
  0x11727b20059b185d13f049a2685b4532b2c428a28a1bf4a6bbf3a6ad5fa51bc9a50382304d3db5ca3058a1af950b6ec6e850bf2d5eb2d86d31b27c1ad9a7a6906d0391757b17a59629cda689c8b92172a679be0db9de1a30d400034dc351a81a4,
  0x199806b7b4414272a241d29cec71c728bc997a2abbbc5b8cc84f391a4c34d3280701737b30fc8ea9ea87d9e913a79238c78e1709b47b1c71c6a96cc70a2d8bbc6fb3cbe9a51c55bee8baa508b2d35c40892b0eb64d5e8b986d34d31b1ad1aad6b,
  0x117216e07006d38c7b67b21ac452a52c71589a0399a7b41737b3a2d2b11fb8bbc6fb3c8ba965a66d6dc55d6cd5ac40d62b6431a703d619f0329760bcc910a6c9849fd9efa16c749ecaf134d20c9a7a34a2800331d7b50b2a27c73a689c832817a,
  0x1a288e47b81b758c30ec6e903999a5785d85b8a29ea9e938c7b61ac452a52c7196ec6a96ca2d2b11fb8bb935b3c8ba965a66d6dbefbeebd8b6fb07c33b6eb2ba31d6e00726da1631d7b500034d20c9a7a34a2800306d7b79b409f95c95ab9bb92,
  0x11af447d39a4f1b1a6d8fc7bbb5bc7c1aa09ec7b00a927925c64c6384f27c1797bb1a89288bc9d38ccc7a27b1b717709731d7b59cfc79c789cd8d4b937b7a2d8bbc6fb3c8ba965a66d6dc55d6cd5ac40d62b9cc77d6e9fda16c74af134da3592d,
  0x134d7bdd27b44b2bc77d6e9849fdc74a16af120c9a7a420030707bf54bc6e174902538a57c5d1797bba52c0a86d247141a56a2827c7be7a29f4a51a50c7b27d77e09f7b88cec7eb4dc7dd62a31d6e9fda16c74af1a3592da2800334d7bd7158ce,
  0x19fd984c7400279a20d7aba16a2f867a170361067c10c517679e9c0a2dda8b65c15c44c5484f32d1aac6507103909f7c076094894ac7395b9cda2749331db9331fc1cd6fa3bdadc5ec0cc02c46a3809e77e27c7bec2e24677145e05fc6caf385c,
  0x113ca2834c7c4750c3c9c017679eda8b65c15b2b84f535431a61c65a390717c30fc89ec66971a6e8ced39d70d5ec7b9fec7c13cc7f09e7c28cf366a518eba50c7b27d77ec6634d79c09f7c00707bf8cec7ec7d892b0e8f3a07d6884dc20bb6a6c,
  0x19cf9ce8bc9ca8d4997a549d3bbbb7fd71a2a8e08cca68c501070700081737c79b409f96d95a96cc70c5a000a4d38ca4cb9292c1727c67b21737b396331a26532928a86d42d41e391a4c34d1ad1aad6b0097c57be246771c6ca31af3c1185cc7c,
  0x1c6bc10318702917b032733257668a29ea9e938c7c6c6ad3ba717c79100097c51ac9e41fbc86a6634c7c4991a52b52ba19900717c3bc1bc209e7c2c85b6fb07bcad33c32c84878afcc83c8291a98f8e0c611aaa6f107c7f27c7c875fb0bc81a4a,
  0x192f1aaa6f10706c03909f7cb775b538dcbc909e8cf3708db38e31fa38c2e45e05f87289aaf389285c94f34d7c90003c7d6992fc35c658ef03906d7ca34aa668c89339343802fb8b38d1a40a62000d6992fc358ef06d34d7c92c487d13a792170,
  0x105f06d7caa74246771c6caf385cc668cec85da6d70c32bc6c8027c7c88e0a16c130001aaa6f107c7f34c7cca73c8794ac7395b49331dc1c9cca3ba279f4991b53bf0a02c5ed6cd27b44997d2d0717c3c32c84878afcc83c828e0a16a38c36318,
  0x1c7dbcab6ebe6d61af5c8ac619a71070390a47cea73c8797d94ac7396ec534852f906a9fa7c3a4006d7c927c7c8c86a66c89bf0c88d6ca6234c7cc8cec85da6bcad33c32c84878afcc83c828e0c619a7107c7f1787cd0fc89ea45b207cbc2e45e,
  0x19a19b8b869a09b99ae27c7bcb8412890f9adbd49b7b850a47ce8ceb65b25d34c57863b2bc29d6887884d890a0671fa77a768c67c1a2fc61036a75a042fe5bd34c485087971a6e09f3880704255d1249928395762925c64c631787cdc69c7eb4d,
  0x19af42026eb8f48930b58c1ba3502bbb89c8b9bac47997b8e9aebe506d33a9b6bb690fc451ad128b8c9a69ad9b7a300004654553c9d6939438d38438127d1b01aa9511770a50a292c0397d075000925d9ba318085c474842f7b9333a9b3c45c46,
  0x13581c2594313b933285981d535c2da03c8617d09b3c4627c7bc38c0fdb861ad46b4c436ab859b8b8d9b9bd5bd48ce9a08b2da6856bd3950d33d72c8c8dd8e845404f882a759fe9ff0361af7d108531925db13b1241f26631a08e4863004842f7,
  0x1431395278276c0f9510717d677f47b07c869c2788f9a651798249032931d1770081067d42b28a18f389d03d2ad971a6e0a57d2a451af7d1c37b4dd41d72882c90a75bd2036a79128a30c8f4729b78b2b1ed72c8c882a750001ad0360a57d22c9,
  0x1b761067d4a22be0a7294894ac4bbdf9cc9cda27491314b933045941c3a7aa640717d6b8abbda2d8c4c56bfe907be98b8a02b28c34958c028c3b08d49be5c91b37d2d8c28eb9a684f35934f1ad09f1777d77771770c5a070097799c39c0000535,
  0x11067609fbb032625227d99ef5246e8910a22b298fad23c818d53281d2b118b0965a4a9f4c19be6d73d5884f58a4319c99c827c1ad9b28fb8e77da84e13820d13700021221020a5227d908cc92c7ab93304a689c8382b9292ca7b00098d005273,
  0x11b1d73a7bc5a07179e1777d78c49078c39588c2a2d8eb8de935c1f8f93586ec8f3965c940372d39f48b88b78d3a02c03c5ebc2bc1b08d49892be6b64d72a7e8dd88200013d09fa7d00699217509f95c93f95ab9b38c382b9216e07006d7db02f,
  0x139592fa639b28efb387de001c94883994943928c19c18997a7ba2ad2a9d3b3dd6f07179e937dabc5ebc2bc18b1bc0d26a54850b9cbc4c97c96a7e882c958cc1abd44a7f17303671f7dd3e471e3caa4a10e74fc194317dac18b937db16f4fd27d,
  0x1d34d33af8c12879c8da06a7dc8c882c90d23c959114934859b2c9a27d7e03f610cb1210901741f26121084e138c998d7d2394ba2b95db3631d31a0081067df7581aa7c906cc98991990a808b135f2e4892a7ea6294f34c2ad13ca5b465450d69,
  0x17dd88a484a851761730361787e11cc8ed8a456217f8a3244009957c14880955c138d8941a328bc20d1378bbc998ba8d797b98da849879101067df997a2297306d75832ca83a20bebd757d8a7a8deaf9c8f7dec56d74d5d8b5c55b3bb3abc8da7,
  0x1b5bc8d882c9547b07aaf1036c9e42227600ac6427d425c6392784f0701797e234a8c897b3807c7a841067dfa2297332ca83a20beb9f9c9d2068de8f3c9435e23ca4f27d7e007179e9918d2dabc1ed6ad5ad26b2bd72a06a7da7e882b37c9571f,
  0x1965da60372d39f4b4487735c2da85099c8dd963b7593834c2ad13c75586d46545545038527d1ac178c9f06d03d7e500098d005273b761067d4984a7294ac4b948c4c1767e1bc57dd1797e2c090c24960b94940b049109e488095d50c38bd8c15,
  0x1c96a7e882afcc95987a7091a9a6a7f107c9a1777e7c439d997ba29a8498c17675898b31ca09d75304a7a8dec8f7e5da9b3abe1bc0d26b5bc9788fa78877a7dc8c45404f882c9099cc95b75a3617810703606d7e6b42752952a211aa7c9bc8a79,
  0x12cea258a4c288d8a3220d13756217f244009c14880c13c99942941c928bcdb10fa9ea9e938c3145941c3af93586ec4900a1a7a97a8de8d7a298f391098da84c94009c87d7694a9ccc78a27b937e6af8c6fdabb7bbc2be1d40d26a64b6dc12c97,
  0x1cab9578c3caa1a6ca3c70936c89bf0be2ba0beebe1d77965b441af447a52d2da4f16f4fd963c8dca900099813da6927c7e90a8999ba39c696cca8ca7ca6ca5ca4ca3c701777e7c6fda9ba0beebe1d77bd7d33ca2c96ca1c9ea75a7fc9a1077e8,
  0x194358b7ead78bfe9918f9937dadbd9c5ec0cc02b6ad35d34d33d7227c7e9ca91077e8a79c9ea75a7fc9a1aa7eb3244950b23297dfa22942be0948a06c92bdf9cd9129979a606d3041767d80009c99c838217a99810692c58b7ea0a89999599c6,
  0x17ec882a75a790000361787ed2ed03c001883360752a2194358b7ea27c7e9c8c383a87a860e431a7dfa22a06912985979328beb7ebc9e1077e8d6fd7ab28c34b3abd8d4ad33d72ca9c95a7f0360707ec2ad34d7c9d7935f2e4a7ec9003c001883,
  0x11915692e7be8361762863d50d5dc03bc9d5bd7ba31b4403d7080707e27bba8ba8fa8ea583e5cae17909f7ef2e88f3361762da8a79863bdca3189203da8ca8ba59a8aa893e51787ed000a88dacc3c9a69c017679ed50c38bd8bc0b1ec0ac8d070,
  0x19fe0a1343000d2b3421b094c0715b37f001792010701141d25d41f26631a16b3181645562b05542a710d0288a742b2813261805622cb35a0ab34e09034c0874923224863074842fedb1125c8b32d196d64a0124600924519424319324119223f,
  0x1a976c19f830e07cbc5a3a9b407b17307a17107916f07847a2f5874a9090e84f0713767f2a446a01ae4532b31f23762f547b07e5b37f034329d995a3103d7080707e20a3a96a95cafa92a6da60a8ba913e509f7efcaea90473b840cf94e0a4003,
  0x133ebe7a07be5984bb6c4c71fa3a79e47b2f6d7a3767f2b39d7cbbeb65b22cb1af107109f7f703c14086403ba31a1613d03ab0544629dcb0caea9903f44629d3422a31443cdb97caea9829d44703f3422a31443cdb977523df7863e07ba3c5cae,
  0x1599328497330b802efa06bb69a69b39ae39311f9b838e108b8e57f19e9b99ad4cb3869b7b45b8c9a19688561ad0cfbd4bd3cb9874bc4af6cb8b6ad27cb7cb1cb6a9f6a0bd31ae4532b31f25b37f03767f209f7f7a99787d7da96a95cafcb3a9a,
  0x16b63592c1b0c45d05713e8f777124718023f17c13d05d9464522afa3103d2d25622cb45e2ca34e1b035a1cb58a30559632048708e4930a931b26632728141e01842a02792a9af42026eb899fc42e292c8b35d1d532b0bcb94339b8f48930c84d,
  0x1cbfa80cbe8b1628a9bcbaaa0cc023e39332ecbfa80cbe35f6ea13d6d62471959bac47885909b047fab9333ac455682e68b84cc38c8a1a6489da315d1249d7fb083b7aa4cbcd7e177aa23947fb0f1b728d48d25c035f3b8aa1a9bcbaaa04bc7fa,
  0x1a97cc1351d7e177aa206b7ff233cc5aa79498e3cc4cc33297dfc25aa6cc2aa5884a74cc08a187e88fa6489d8bf8c1a9acb28cd897a97cc138534c31d2b38e11770a188613f7fe6d688513c6ea909a31a98cae35f35134e03c2467fd23e39332e,
  0x1c4b910984c4c3270aa95a47b2f194297dd2395993f96c86791138e38c38238037617706d800233cc5aa79498e38e2cc78647fea22be038430bbdf4880983947fb58c1baaa890b2467fd8f4a06cc08a190c912a31a6489dcc6a9a963cb08cd897,
  0x18659120087df94b91132b32931d31a106803233cc5aa79498e38cd628a9bcbaaa035c8027ffb047fab938008a3907b3faab89fb2eaaa5bd34caa99a6a64d7f3c3900a95cafcb3d7eaa2cc80218e51088660288a7b3091c8a6107702a32917bb4,
  0x1ba58759d699217108b95993fcab89faaad7c89ab4dcb19f11760a1aaf26500875f98f106803cc2a7488487e8bfccbaa8aa6cca90baaeaa58f4cc0aadcc9aac35c80290ccc68a18b689d88fa314bc7facb0897a97cc134ccbaaa206b804d2492b,
  0x100988188087f87eaf7a338608ada31a16aad247172cd4aaccc68d38b64c837a4bc35f5cd2338aacc58a99978a2aaf89ed80cd1cd05991d28a8cb906fa5ca8fa8ea58ccfcceab18ffccdccccbc32c32832731c31b30f17609e27b80634c8c89d9,
  0x113d0488e3b264532b1cc48f5ab4cc3246451c5c806326280cd903d7362af20442b025b5a8739978c48a1aabaafaaa89daa9a6ecd832d29cab3c83cd132928ab8131a26599ccd0a7098698f8e0cb9b9cdaed36cd6cd5af117614209e009107807,
  0x1a98a8885aaf403c13b80e17887f2446d68e8a98a8885a34e24603c13d80d1c88a4b9ac5b88aa9a927cb200038e27c27a27206b17380b2dc8b78af4ca38313a7915cf23e8753937d817341658a1ac27600a9ce9d08d49cb9c6bfe5c035faa7b27,
  0x17fa27c80f13d80d13b80e8739978a38a28a1aabaaf89fb01aa9a31bbf2473e2a9abc4cb03c3900a95d82d7eaa2cdbc6b17380bc5da57cdacb2179ab538e27a272176a5606b27c80f009245178881880a3313d04845304787f13f05787eaf786f,
  0x18cd628cbcb1caa0cde80700875f00032b31817614209e0061078149b454c17353817153716f536d7ca90ab8ab7176a5606b141813cdd140864811a31cb000035aa5603c2468122cc56217f45e05eb0ca98cae35a2468c08116da862cd4cc6b04,
  0x10d4b5d27a80fc5da57cd9997873aafd238a39078a1aabcc8cdb89fb2e89d89caa9d80cd1a31cd0a16cb917ba5dce2ce1cb49019008ffab0cafd8313a09e13c817d2486592b9120087df94bb3632431d31a3181068161d29cb935aa78e3cc4cc3,
  0x11389f0b3220d141c9952d27400032431a21220a00581900891b20d14b9ef5212575302835246e8910002953265b7498fb138163251c1b2f904aa8909b04abb90630990317490252ecc2a7488487e8bf8c113e8f7813cde246812c421a50e01a3,
  0x15cf23ecbe39332e35f2dd59b1db56718e8b1628cbcb1caa032a81c80b9d29c5cdacb2179ab538e27c272b2a06bce3c6b17380b27b6e8873cd99768a38a0aab997a6cab389f89caa9aaf52513ecb9b64cb289ad849f18e1b2a10eaa286a21181a,
  0x189f89ecdbaaad808e3cd18e2a31cd08ddcb9bc4af6d85b18b5cd84cb603c13d81e35f8aab278a9b268a88f531d7dfcdece3cd99fc9fbb038198a089c8739978a3aabafcaaf89faa9910d7f89ab07cd6cc132b32431a2b38e1b2aaa200881d383,
  0x117082003092096042f29395f92b00032b32932410e10600981fd2410702a10903092b42f29300881d32a81ccdece3873aabcc2b218842466d68a189daa92456b616f4fd87f8e890c45404f88227d1d49cb9979c6aaf9358a38a29128c4cc8aa7,
  0x1992c9258a1af31a81d00981fcde95d107814c81ce39d19cc27d1dd9cf9ca997aafcc88a389fa74b2124680e87f9918a2d238c487ecbf89ecdbaaaa6ecd8cbeab335f2dca459658afaf79fea9f13a81713d81ea31cb9b64cb2d86d2fd84cb603c,
  0x110fabc9f6810a7c8c59975cd23306d3033917328c4aaa87ed8027541327341249009d48608bcbea45af71708209fe965a9f35f2dc8af13a81713d81ea31cb9927daed36cd6cb603c821259b679f021181a8d7c27aa8909b04abb906309903999,
  0x1824172aae9098b7d8a9690eeac29f4d5dbc9d89753ccfd88d8731cce42da8e2cc7755caeabd35f8aa8a98a8b27b268f531d7df00981f107814c81b11a4a2791bfb21b2fccaa7424680e87f9078a2a5227d1dd9ca991cbfcc98d34c837ab2e89e,
  0x1824ce4cf6bdd5ccad1ad0cf5cf4ce2cf3cceabecf2d83106cf109748830e9939d6ba396c8a38bb9578ba9bf4b8b560ee99293f93d9c606b30a8c49478c3968ce42b12101ad0f0390d8dd8cac8bfcbfbceed8bd7dceccebab0cafce0ab531c350,
  0x10094551088664b410b49eb80325949bac2318e2a7dcc70058ad94bcf113b76f912cf6bc3d4ec0cce8d8fb4acd7d43d8ecd59b5244cf771e8269a530406b325a7a949bac2318e234e6d6a7dcc78be76fa6c00726d8ad247172cd48c4cc68c3350,
  0x141e2650087df91294bcf191131a106cfa0a8959999b5796c8a38bb9578ba9bf4b896aca3d92d4ed91d7cd86b18b07d9017006d1768280069d696eba39c696cdb13e79f2935dabb3bd91cdadaed7bd9006dcf87df97395e1aad75304a7a34e6d6,
  0x1978d96d95d88d94ab52441accf706d82c9690e41a7a82c9b303a0bcfe32882a9a6d92d4ed91cfbccfd88cf2cb32471ac10606d17782b1d4598329cc4a644950b2cc3cf6bdd931d93cfbacdcceabed8724717706d32882a00495f10d01986592b,
  0x138e382247cf706b17682e86404990baad4532b18f4aac943d76928c19d738d4c78ab427b1afd6fd97beed89927787a59cf3d88d8758a38e24717614006b31b82d35393aa6a9373827321ab75817082817782b246826cf8390ad2acad8cac8bfc,
  0x12b18c58bfa0bab4862cfe90bccaaad8f4cc9aacd76a6417682ecab9578c3c78caac6fd97b9fd00cfcb4acb8bb0b18d8ecc1247cf706b1a782f45227d1d42b12311ad111cc4cc3cfa31b82d9cba7bc6fbe3bddc34b3ad93b64cb2d43b22cb1cc1,
  0x14532b190baad9438f4aac8c5d76a0ba6417682ec1c9558d8d01a22a3297994bb10ab4bedcfe95ebcb82fcf124682695dc78997a0606d82cd23c6fdab8b55cead5bfc978ad0cf5cf4ce2ce1cb4ad4ad3abfcebab0d822441accf771e8301b134e,
  0x1d6ad8fd98d45d901064ba8338289c6d781a6ca3cf6bc3d4ec0cd93bc4d85d4ad9006dad67fd994943928a7ca7bd78d02d449cf9ce9d02473e271e8309ca8d49cbb9382ccd4cc6c6fbe3d65c88b3bb3ad93b9cdaed8ecd5a2c106351831049862,
  0x1812a2559731fc1c9bfd020e3aadaacca05983294950b2cfacf824782b94293f383a87a86833d9930a947bac210351831390d8dd8cac8bfcbfbd05d04d03d7dceccebcf2d831061ac83410fcfa973cf8b8030a947bac2109df351831ac28d2dab,
  0x1834177835394adbadad8da44ad9ad8ad5a1bd0adb2d07ad4ad3ce5cf2d83ad7302b93303b10a7a8c234e2b18bfab4a0b862cfe90bccaa0190c8f4cc9aae90a8b78d3d8a834a64965bdd4cad08d05d04d03c60d07cecd06d8210617783576f13a,
  0x183235e23c35c231350210a52a4fbc5a77ae199bd0dadad8dadfa1ed0caddd0adb2db0d835be27c2762741ac83808c93fb807da1729e0519c5c1af27d1b1a7b9c6b108c234e2b1ab4cfea06cca912cc98bfa018d386290b90c8f4aae90a8b7d8a,
  0x1ae28c1a8486298caa690baa890caa5aae8f4cc68b7d8a838d73a7b9c65bf207a52d71d9fbf0d97b3bc02d00cfcb64b4acb8bb0d4dd9e3828397ae1ab0d98c9ae38c8ae23807c7a8498c8c1aa6aa8862aaec7a90baad90c997aa58f4aaccc606d,
  0x1c5ec0cc02ce7cdadaed1ed9e13c24783b1a6c6e93e999a5796dd3ba717c7d1fae3ae28c1a8486298caa690baa890caa58f4cc6a528b78b6d71d9fbf0d97b3bc02d00cfcb64b4acb8bb0d4dd9e24713c1ad83a731999c10c6ad3ba717c7d1fae3,
  0x18cd628abacdfae56ea8b7ce99e483c24783b8b4d89a988b1898d9e13c83d23c35f6ea3502109908f2a31ce7a983c6ae4aa1cbc9e32b183c7c7c7ab93832a52c8697b1aad75839a8498caa6aa8aa590935e23c350210a4f1ad83ad71d9fd74d5d,
  0x1c86939937ae600928a94a494329d993259498e2d13ae5890d12c8241cd0dadaad2da1da0bfc978d96d95d88ccdccccbcae7c439d997ba29a8498bd71d10965bddb09ce7cfbacdce6ae4d0bcb317706d008ae6231a4f8e2a7dcc783d931ce7a98,
  0x193d32b75f06b30a98c94731c824ae7d14c80d9f384cf0cefda09dbbfb9dad04d03d7dceccebd873182461ac17735084113e9ec89131c8243517fd91b20d14b943521257530283940b03258d7891024718eaa599459a3324970bb32b75f97d96c,
  0x1da9b3ad89d7fd86d4dd179b535f844a0c3038c3a0bce431a26531db4275fa72496332d7935f6ea350841d16d12d1598f8e0d0fd974bcad0cf5da2acdce6ae4ab0d823182461ac177842c3fa3895735a8129bf90b8f499493759a332ae64970bb,
  0x1d791ad11cae8ae5d12c8241cd0dae9da1da0d08ceeda2db0cb3d199690d99ded189d9a29318842ad6d791ad11c35f844ae5392ae9da1da0d08ceeda2db0cb3ae8c439d9939a29937318842ae6d9930a98c94731c8241ad0f03516ead16986ad7,
  0x1b93847a29ae2a8490baa68f4da3ae7d14c80d10be3d6db3ace8d8fb4ad85d4dd17a2c0081778480d6937d189d9ae6a29a84aa6da3d71d10d92d4ed91cb2d86d4dd17a2c17700806d84734a8c89399d9937a29ae6318a73c8732882a496332ad6,
  0x1db2ccfcceab18ffab0cafd8300884a0d91aa7aed20a40ae3ccb90c90ab728d48ccc7ab93832177848ae2a8490baa68f4da313daebaea9f6a77a76d0dadad8dadfa1ed0caddd0adb2db0d830081ac8490d91aa7aed20a40ae3ccb90c90ab728d4,
  0x18f535082431db4284aae8986ad7cae84c96f78e962177086b5738d3139cd4852f9b937c98bb1ab0fa8ba4c50fb5951c2a408b93592c1ae345d057ccb90c90aae297a8b6a84004a2c84998d90baa68f4da3ae7d14c80b76d10935be3bdd5ccaec,
  0x12b9
]

def certLeftp4 : ℕ := 0xdafdaad9cd9ad43d65d64d5dd53d4ed4cd40d1ed36d1cd1acffcefd11d0fd0ece6d0bcedc60b80c5fc16cf4ccfce0cfcbc3ce7cf9cbdcd6cf0bfdc62ce9ce7ce5cbcbb0bbecb1cdfcbccd7cd2cb2cbbcb4cb2b4dbddcadcacaffca0c9bbe9c93c8dc80b1ebf0c76c30c02c4dc02bb1af6c4fb50bdabb6bc9b0eb4ac39b53c11c30b50b4ebc0c1ac18b18b08bfabf8b56bf6bf5be9bc3be2afeb39bd8affaffbd1bceb37bc0bbfb4eb8ab1eb25b96b5cb18b07ba2b64afeb95b87b4db25b7ab64b6fb6bb4eaffb68b64b44b59b3eb52b50b24b44b4ab47b37afeb16b15b0aafeafbaed35eae88468c8a88ae598688f8dd877ad5ad7991ab8ae0adea93a19ad0978a9cab0acfac6a5c969a2bac1a91829ac1a9aa91829a2c827106965ac7aceacdab6825acaa1fac7ac5abfac37dc1aca31abdac0abe82381ba59a9eabaa8d815a338fd810874804976950a97a8890c971ab3a459fea9dab2a948fd8621872d480113c90a3252d418716c9117fc38311c964a8d1ad1ada9994f8959ffa9ea9ca9ba98a90a98a93a8da8093a8c493a882a15a13a11a0f96a75897ea791d40a47e3a81a82a0c03626232e97ea7da752e41ab30289004103d879a780727508e0934990a728ba8b184d877a701db99c039899a3027c7bc7b09ce9cba31a6c93424c7b08d41a8a679357310368729c593e9659f43c06ae908923926a5ca5ba5894f8b479127ba5478e385178a309919908639cc562a4d27c002783a2807d0a184d8909ba3384251e78508ba7758f9a308a3a31a169f89c4a3ea2e8f889935ba3c931950963a359339502cda3487a86da308f30aa94b96575f9a97599f498b87899199095d95791b2599cf9ca9659908921652aa86fa161a62721078b58d18999634989a2a2297995ea028b58b3a06a0d1ab935a1da1aa18a14a12a1096b9af9ed9ea9e99e88b48d28d18f20e4915a0993c9f41270c5927a060079658b48b10c4336965a0289887aa028f88b295074a9ad94e742a009f09fb9fa99919b8909f99508d18ce9638789f69639369318f28989f28ce9aa8509648e68e591c97291298591695289094d8b196500871e9e49959bc1729da9d793208186395999a9358d18b385003d87439100a9c37303cc9bb99d4999a59b203d9b00980e79a135899f9a87259a34890dc34f99e95099d26f99a8789669368f89909509389218d091a8e02585211b993693389986396420e97c8b291491f1337118cd9648a78a689491797597436f89796325394d71596d96993b8f99348d28b48b38b28cd89692186387a96100995f8bd37389270d0089458ac8bb8ba9398f99318f28b303d88f9299249223f41439138913143679048fd8748fb1e48f80f02b98988988e989517a8e48cd85052f8e18db8d78cf89a8921ad8c72588c60181af8c38928504856da1a68b98b38b18968600398ab8a51ca89d89989789589388f88c8873fe3fd87c87987724687140686b03a8558538515c027c0072b284584083f83e3b82a81654203921a55ce5cc3b53923905d05ce8368324ca3c83c62b24bc14309e06f7bb3842b21af1a34ca03d07117b3c33b80e18213c63c43b88220075c117903627c2473ab00016c0cf3c43c13b78056ea0642d31f235534317237a18e2dd62803603c62806b7f91b17bb0a30007f87f67f57f43c13b73b53ab1b17537f12491450007bb78703b7537ee5bf4ba00075f32a4bb5be1dd17806b7dc1ac7d81b17d304d10f41c7cf1650090bb17302a13c7a26283c63532080703937b07ae71f78b1ae7a21787bb27f17b06f78700078714575379213a58d41532678b38f12845220c39138010600a0705bd4b810a7150a513c0390021a82a916f4991aa7751760391cc3b127d1aa09f76e76d76b2e87630707621ac7602fa0860393242cd1cc27b03929c7563281a50a51a95d05cc4c85c04bc13c7553833815cb5bf5bd4c64ba09e74838208f31c1aa33e75074f5bc38006c3623e200009e74825202f28b0711a746f19f71f09f7423e43e32b300813e02b26726828236521e3154933b60702b113c10231e16f0070d64cc4ca4c809e2fa13c7360a806c3e64160060b71cf1d71b630932d32532e3933851707327310c30c20c10c033e1021ad39272e72d0c50d112a38f71524617572b17605f05e01e11437d41e41f41d41b41c13c3e306d0950940930f34733621ad2a401541c06b0061720021aa7201dd00608c23e37f0161ae28b26f11a5d04ca4bc02f01b3e72530ce0000a503d3093cd0867150d92731254bc5c03460001050e40fa0030a51710830812fa4b81a61ab4523112474533d53df09648902d02c10f71209d0a731531e36536e0fa1050040090ee1783dc3d83463aa09e70c0b21d40971b90470432b61b108f1a83043032fb0023371e60e10d62ed00711623310c0ed45d3763b427d1ac10606e28a00432900a3d74244224214204237080043f23f50087031330200003f170170028202b0173ca71e6fc3876f26f105106a2b82b913c21e3850a809f0961733c33c13b83ab62817916e3372493881416e61722dc00135b00334b0a24c62ce1810fc2c414305606b02127209f1112d31ad0110042b206436e22931d1ca27d0002681b730a11121237509e0a13453b80830a413a34a1fd2f91063022083530e604213f04913b10b2f91fd34a0db12711c0f038737e35a3c33be3e406a2466da2ad4bc21230a1b702727b00531d2290fc0e60db37036635434b3423b33ad3a53a039a3943f61483c50083cb3c913d13c13b3ec0a73e952427b0081712b12b20481761622c32a80550400013d03cf3de3c710c0063d66c90050400373d14087520030000066c10046c010d45513f6b80050390051400420552a92c43581420393dd4474424434444454463e078620f69d
def certRightp4 : ℕ := 0xd09d55d9dd9bd81965750be9d54d4fbdeb08b6fb18aefd1bcf4acabfdb75cb1ccfce5cf5c62ad6cb2be9ceecffcf2cfd965b50cd6ce7affacccefcedceace8ce6b2cc5fcd7afece0cdcbc4cd3cbd34ccb5874b24bdeb808c4b18994c9cbf0a7cc8e88fbca991b4ac75bc2176bc9c67c3292dbe2bc3be5bd9b44a31c3abe9c32b538b4bd8b08c1b9cbbe1c0238fbf9bf79ee9eb8f9be3bdabc0bddbc9b4eb6f3f2905bccbb03e7bbebbdb7ab18b4d89ab08b4e485b9eb5cb96b88b25b4eb4db1eb08b50b6ab00920850afe3c0b3fb53b51b4eb4db4b004890b258888c98bbaff88eaeeaa584635e8c9a97ae799cae5a7d88fade8e0ad7a888c6a1dadca1aa189dbacdabead0ac7ace1a68d7a31a5c31a8b3abd787329a9071f140935acfac6a58ab031cacbac99daac6ac0ac413d8b68b3ac1a9cabf4ba27aa5ca588fdab9328771ab671fa9a27d971a98895a90885a6e976965a9fa9ea9cab0a938c13285641778dd90939135d56531ba8835e5ce4cba9aaa32b392fa9aa98897a88a91a9d8fd963a9787aa9403632e8c38a39bfa7d38fa14a12a1096b96996388235c107173a829f9a8107052399a879a78a7903d2754878924518f396397e46400899c99193328a8bb96587aa0699c32a8770a48b289586d1ac1729d09ca9648789f430f1769cb27d93d99127a92da3300696d8ce8953c5358144924922a5d03da5995099016f9c59d317138e27c8928f98f8874a2786d395a4c03627d9f530f325750a0691249917959ca301fd35ba2d89631f87a9d49ba993171a3da028ce0001b0990a30a31a36a0289835a13ca31a16a2d964492a2b9101079aa588a22979a068d28b5a068a38915219ce8d4991a0289824755596387a27b27494ba029318b1874a089a39659f498b9528f88f29639850008d2a1ea1ba19a15a13a11a0f9ef9ec8dc8db9e18b59358f89314ba8d7a0a93d9651ad49885084d1ac8d29338b332c4988f99f48b286f9349338b389630f9b799f0a41ab92a91706c9042798781aa9f48b48b386387a0079649f48d18b38cd9f394f9ac9659278a78a691797489088f97595e95d9e68ce93825310727c9d787a8cc9788639bc48485096d9d593499093192109f9270002789c407103a8959bd9ba06a17a09e9b131d3829ae4ba9ad9a91099a49a23804b81ae85789231d06c9639678f98d28b489589296597798798600591b3509669348cd8928501338f28ce91591e52020e8b28740048e68e589191c9164c789985030e3b61aa96e96a93c9669369338f88d18f28b189793896496386d03d96010c4c69501a726f9469448c48c393a8d28b48d18f892c91200092592310d2119148e95955c99058fe85017632c8b54bd35189989a8938983250a08ce8920008878dc8d88d08cd8918878c831841c8bd31b8c48968634872443198ba8b48b289887c13b35000232789e89a89889689489088d88824123f87d87a87834c85e23f41303c85685485237684083e23e24613d1ab27c3be34c5540158367420ed37f3a524923e36238810617637f3453c323337635a76b7f87f52332124537420ed8218227f83b83b31a709e3453be3b803d3ca35f7f47f100027b3a07f15564af3453b83a506d24613d4603775bf5b331c5cc32a5663a07f40a13a50a11af7f53dc3d87f40713437536283453ad3a039a3943df1793df3d17ee7083e03d03cf0362083530833181250e135359b0004621ad27758b58a09e1453c701513c31975f32a7b042c17834d3dc71f4bb5be09f00006b4b83ca27c1b009e1aa3c53e03d73d63d575576b3df3d017113c30a2751ca1770a54cc2b027c39338513b27a1061fd34a3f21ac74220c10603958834c0c10c01ae4c63e309f59662500020c10623f52e1433601ab33e17900000306d48407049445f35b00a06b00948811a11610c3620ed37e37637535b00003d2292081fd36e35334a1023e709e20848610f0ee07132c43034a1fd2fb0a571f7480001ab00710742e00200700957e3c913c1af27b17700020e21110942052442c4c55c838c0003b913c4522461a738e0061aa1a738838737e35a3801ae1ad1752fa75327717216f27527327948849659859a39539117617117517517317116f4994c60076250a562832d3763954cd1ae00000617617814113f10d3914c927927b2772732751aa71f00217317116f3850714bd71534210f01b00217417806a24644735e1761733925ce41f24600300932a21238837e42f42071f00930f6f20ee13c06b75331909e4b832432c37535a0a500232731b3250a000300617316f4850e10d600727c0712b12b206f78717571e10d10b32820b1711734914935c95cb4c44c627d00031c17a1b17bb4ae3b40a220d32859931c58d13b14145234f31b34d58b48758906c06b59d4ba4b83611a61a33901a51a91435cc3b62b31ae13c07042d10a71e27c27f27b27727527327917910810b10d10620f20f42801110b20d00500342d41e10f00020b09f51746414113b45455814238d2124924904890063453b33ad3a53943c517059c3945d00053425594620385c009e0a10a436e35a5624c435852c45c0a41094290034c935d24741c10634e4614c75ca38e59632600400331c58c35c3844c835b0030a33c448410e0404b95bc38001158b3835bf4ba45003c4520050045893815bd4b836035e3504cc4ca4bc3c83c671f46375213f4500f05c138558d10b42b00059738f35934f34d5cb4c54bb4b94af3c33c13b83b73b53ab10d52e62821021300720f20d20b7874927530002b306b24555703945224124356155545c45003614503b75371f10e16e17b27314013b0012492430000006c000830f10c41300410900546413e00113a14213f13b45145d00014413c2b52b12a72a92ab2ad2af7bb000008534

def expandp4 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 2125 then sym :: acc else
      let shift := 12 * (sym - 2125)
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

def fp5 (x : Fin 4 → Bool) : Bool := (60544 : ℕ).testBit (tableIndex x)

def rowsp5 : List ℕ := [0, 3, 5, 6, 7, 9, 10, 12, 13, 15]

theorem rowBoundp5 : ∀ r ∈ rowsp5, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp5] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap5 : List (List ℕ) := enc2 4 4 (rowFun 4 fp5) rowsp5

def packedp5 : List ℕ := [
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

def certLeftp5 : ℕ := 0xc7ec7cc75c71c70c68c56c56c39bc6c1cc1bbc7ad4bc4c0ab13bf9bdcbf1beeb9cbeabbfb18bc8bc7bd6bc7bc5b9cb1fb9fae9b91ba1badbacb9cb18b23b99ae6afbb06b45b37ae6b06b89b0ab37ad4b82b73b0ab6ab69b68b16b20b45ae6b29ae3b50b16ae8b25b39b37afbad4b28b27b24ae9b1fb1eb10ad4ae6afbaf6af4ad4aefae8ad9adfad9ad03aa269253266250127111acaa65a73acbac99eda94a9ca8ba8c8788be4bc230ab22b382a897a3f97496e87a928929922ab2a96a8ca6987c4841e620a9e58969d096ca618218fd722a7a0d19f4aaba9ba9d88baa9aa88bb88b0f995caa397988c954aa12e5879145a708e58e0a60a9a7e2a2913a8e5a7aa8498fa87a8ba7ca85995a88a86a6ca692b3a81a79a7ba77a75a613ea86ba6ea6ba667ee3673799379248b090e99d99ba548ef9e79fc99c9f39278ea91c03a3814b2a2ca379761e693e91ba4292285e85d9109112aa8ba92892291f88e8e83548e691138b85d99a1dd0be1d2a298a4a069219990209f098685e2c3a09a20933a138e38e291b91d89a92a92488e8d72008e88e48db8d88f78dc96095a8dc91b8d98dc91da0fa0aa0d8ec8ea8e68dd76d9220989d406e2688e78fe0ad9219fc93f98745e29801c9e78e79e58e48e391c9e29b69129109be9d98de91f90e91489391291d91b85e93992c94398b9208da91e91c8d95a18ea9b299c99b8db98f88b99a8fd8de8d889699d8ef99995388e9848d985d8d497f93d93f9779548e08df8938a497196f90d91990d91492896095a8fd9538758bc94288e94788a8ff9408de9299238fd91e85e9198978d79189149108bb9068ff8fe8cd8a78cf8ed8e98e68e48df8dd8db87e8d888e8bb8d78d088d8ba8c38c18bd8bc8bb8b98b78b68b28ae8a88a487b87388d88387f86e8691b16288528518453c883f5c65c034947b2b327d13a3bd41375323f14324900035181b0ee1ab13081672280c4c14bb4b94b581021213a12480c21020d6281778043ab1716282930f91041302b30ee0e31784bd0a47fa4c85c64c25c04bc17b3b10a33b83b117b3c43c33be3b73b56281787870007f54c21ae6280007f37f20e10e00df0de0713d83c63c43be3bd3b83b53b13ab6287bb17b06f7877f00007eb7ea7e47250ac14527b07135d27d4b55b82b31737d07cf4b54af0007ca0c50074463bf7c845b2ae0921ee00000844c35e3b71061982d45bf5b90a00700a403c27c7b10a10610627a834b7ac4b43481ee2b37a50084aa43409f34d2b309f14e16c09e7963513e73883773d512625207003c73803b75478e78d08d78872b17607003c13a03603c3c317678146e46f5b34af0a009b06b77f35777e3bf03913a3ae4bc09e23d17716377902110716215821377745b71f00845977424874f3b976f1ee1eb17435d06b3653763162fb06845044c13a00606c06b0c82ae06b0c675e09f1761403853db27438236971f17a37c1d435b2b375f75e31c30406a0a03b03571ad75d03975c38e3c21ad7595841701732ae14209f06d3a571723234c5a108e27c1ad03946145213c13c1263e23d03be3b724835e0a11ad14206d75600675474e17a0a27533517513eb1ad10e14474f39e27e2273473aa1780a40711753903c911c0371aa0350040cd0250312bb2cd0000b438237137006d44d7530002cf0ac20a3990da2682893ae3a53db3e33d13ec0f00032f20fb42d41c00132d0c600608e09834c00238537c0bc0ba3763883647457442450080a13be13211000513c0c50cd0ab38148806a0711db2a100401610927e27425e23d2272323e73dd3cb3b039e3a725200b4a74a64a84a94ab00943f0a438900a00248908848548648709248806d3470ac1765240aa0a90a836c48e4bb38535424614209f42813c7171420a403c73c24300446621110e2fa04c11013211c1060fb0f00e53dc3ca3b83af3a639d0033bf42341640f40a4043fe3f844542f45343152400873a1a418e18673900903713d19d00573621300720f20d20b71f19e00546014f17216800843543316216116000035a35134c34200810b0120112981983032f105413c13f05d30a4392cf35434e13a00031530b00106104534800943b75273000644016e2790054bb44943a44871e17627a72b27b08708608508443c3473460037260040002b12bd10e11a52400644132e2f207704603a71714103d4d53a105b05a3122f623e05d00504e04534814270c44744a78670a20f707
def certRightp5 : ℕ := 0xc1dbafc63bafc71893c5cc57b34c1dbc5c1cc1ac0cad4c0bb14bfaae6bf2bc8beb8d817bbd6b20628893bd1bc68bbb34bb8b0a95bbadb699e9adb920920b35ba1ba0b16b23b6a8dab09b918fdae9b06b83b29afeb45b37319b2dae8b0ab37b188bb8e8ae6b4599db3ab29b1fb22b29ad199bb23b20987488afaafc85d91290888e738ae98b98c5ada8854b438b3855c75c1357351a4e85ba72acc86b9f4ac6878a70aa1a9b8c027c2b1929361568a11abf975921a09a9da998e5a9ea94a6ba7cabd35434f35b926a79a7f939ab2326a7a4c08934948bd9eda9ea9ca6092d960879a794b892c2b392ba61a7aa8b00992132ca888e6a7aa7988b1aa88c1ab924919a85943a88a86a8ca8ba4fa81a87a84a83a7b17b8d8a69a78a768594c93aaa6fa6ca6717648948fa5f8e610c91192d95b8d792192c99a9609e892d92891f4305971af87e9f3a4958a8e291f9e78e491e98f91291431aa299e79e591d8ba8ea5899e591026891195a58832227b8bb897a0599c9fc420a2398791d3239214bd06aa149229208da91c8f08eb8e5a118a427d8e98e68dd8da9428df99d99b8de91c8db8dd91b98713aa0e8ee8eb8e88e027a92448406c0705c78e8a0248896095a9f700010d8c141e8ec9258e692292391e9e303691190e9524588df91b91291087590e91f91e91c9d096c94b98f9998db91d91b85e1718ec2b399d8ef8de8d88d799b9999538db8a498999c99a8fd8939578da8d898600095c09e0389208fd95385d88e97297006a87593491692a92d95b9548e085d9198f791994817a1ad9188e08ea8e492091f91b89388e8d68ff9159118bc9079000a08f914089c8ee8ea8e78e58e08de8dc8da8d98bc8a48ba8d18978bb8c40028be88d88c8ba8b871f8b38af44c88d89f89c88e88400413e86a3f84461ab0a409f7f31aa3e33d13553473497594c94237f243973c74478843975237c4b42b34c630f4bd31d3dc3ca3b83af20d35c3283222111637774041ab27c40f00640a00931931b32734831530f1ab2b21ae71f3e33e23d13d03bf3be40f3f841c40a4417f342842340f40a3fe1ad4407f34883e20004457f27877bb1a91a71a51a37544c34bd42d42841c41640f4043fe3f842f44a44043f1af7ea47b51743041317743b0024893b02b30f03a571e0c603d0083a73a644d3504921ac1b100007131c00031558d1100700684875bf4ba5563293b83b93a70a44860702ae1081ad13b45914048132c1d40f035030e31c20c2af10f17758531514251752b3eb1431104c83915925c64c35c10a106b24643a07017906d16f14327a1aa09f06d13c7380a45c01ad58c2432453a639e39d4840a135c00013b5c031c04c4b93d03be5bc1ad52521142000452452000821010b43320e20d20b38303d5bf07127d27917658b07058c38535434c45b06104c0451760a400249232d09f17535a0a400875c5244c75ca38e58c4531ad23258475c35127d13f03703945b4863b635d2b317100114127400027d16f13f08e0062b317613a0704b53485b837c1414802b324732e30407705435c3564c84c24bc4bb5be38248627c17809f1731721791782b30a407135703d4cc2ae1aa1ad0a10a15cd5b23763bf17a1760a20064955c54c00011ad42d10849510710b42542b00217549359148d00871f43145300531c59607149838a3945bd5b95cb5cc5c65d04b409e3484b83c83be03852449217417117348106c00038017316f48e49448806b23f00903c00309f4c64bd13e1421731711754933883640025883182cf41c00439038f38938137737d5cc5cb5c55bd5b35b93842b22a92a72ab2ad2b124406f10e59827c06a27b47b27327527748027900207148908871e17317116f48917927a3883762ae1aa0033c44c935d1ad13a13a24100910623f24614255545035035b35534f34d3493434c74c14bb4b94b54af0a009f3c33bd3b83b73b53b13ab0a362875371f0000a45c024524324103924203c00524513c03d44843543316216116055900010d51752e52821021300720f20d20b43152435434e34810e00410910741931b55755145204600514145403b32635a35114200455d55803645844c35124624900014317017b17400a13a24678714575300017827c17500a17517317116f78747a06f00030f10c72500300531c32152900827f03703946144c03c13d0051422b04ae13d13b45544c24045514013f13b34c1440392b57bb0002b2008534

def expandp5 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 2137 then sym :: acc else
      let shift := 12 * (sym - 2137)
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

def fp3 (x : Fin 5 → Bool) : Bool := (4005595136 : ℕ).testBit (tableIndex x)

def permp3 : Fin 5 → Fin 5 := ![0, 1, 4, 2, 3]

def permutedp3 (x : Fin 5 → Bool) : Bool := fp3 (x ∘ permp3)

theorem depp3 : ∃ x : Fin 5 → Bool,
    permutedp3 (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ permutedp3 x :=
  ⟨wordInput 10, by decide +kernel⟩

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

def fp2 (x : Fin 6 → Bool) : Bool := (18374398410858954752 : ℕ).testBit (tableIndex x)

def permp2 : Fin 6 → Fin 6 := ![5, 0, 1, 2, 3, 4]

def permutedp2 (x : Fin 6 → Bool) : Bool := fp2 (x ∘ permp2)

theorem depp2 : ∃ x : Fin 6 → Bool,
    permutedp2 (Function.update x (Fin.last 5) (!x (Fin.last 5))) ≠ permutedp2 x :=
  ⟨wordInput 20, by decide +kernel⟩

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
    ⟨wordInput 11, wordInput 0, by decide +kernel⟩
  have reduced := gate_elim 5 permutedp2 false 6
    depp2 nonconstant rotated
  rw [eqp2_false] at reduced
  have := lowerp3 6 reduced
  omega

def fp1 (x : Fin 7 → Bool) : Bool := (340266688063654838996960658786525118464 : ℕ).testBit (tableIndex x)

def permp1 : Fin 7 → Fin 7 := ![6, 0, 1, 2, 3, 4, 5]

def permutedp1 (x : Fin 7 → Bool) : Bool := fp1 (x ∘ permp1)

theorem depp1 : ∃ x : Fin 7 → Bool,
    permutedp1 (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ permutedp1 x :=
  ⟨wordInput 49, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp1_true : (fun y : Fin 6 → Bool => permutedp1 (Fin.snoc y true)) = fp2 := by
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
      permutedp1 (Fin.snoc y true) ≠ permutedp1 (Fin.snoc y' true) :=
    ⟨wordInput 22, wordInput 0, by decide +kernel⟩
  have reduced := gate_elim 6 permutedp1 true 7
    depp1 nonconstant rotated
  rw [eqp1_true] at reduced
  have := lowerp2 7 reduced
  omega

def witness : Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [10, 4]⟩, ⟨.and, [6, 11]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [9, 14]⟩], 15⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fp1 9 := by
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [FanInTwo, witness]
  · decide +kernel
  · decide +kernel

end PEqualNP.Outside.V_meta_106609__k9

theorem PEqualNP.Outside.V_meta_106609__k9 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340266688063654838996960658786525118464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340266688063654838996960658786525118464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_106609__k9.upper, PEqualNP.Outside.V_meta_106609__k9.lowerp1⟩
