import Mathlib
import PEqualNP.Defs

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.V_meta_70832__k7_aux

open PEqualNP.CircuitLowerBounds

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

end PEqualNP.Outside.V_meta_70832__k7_aux

namespace PEqualNP.Outside.V_meta_70832__k7_aux

open PEqualNP.CircuitLowerBounds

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

end PEqualNP.Outside.V_meta_70832__k7_aux

namespace PEqualNP.Outside.V_meta_70832__k7_aux

open PEqualNP.CircuitLowerBounds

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

end PEqualNP.Outside.V_meta_70832__k7_aux

namespace PEqualNP.Outside.V_meta_70832__k7_aux.PermInputs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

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

end PEqualNP.Outside.V_meta_70832__k7_aux.PermInputs



namespace PEqualNP.Outside.V_meta_70832__k7_aux.LRAT

noncomputable section

def neg (l : Nat) : Nat :=
  match Nat.beq (Nat.mod l (nat_lit 2)) (nat_lit 0) with
  | true => Nat.add l (nat_lit 1)
  | false => Nat.sub l (nat_lit 1)

def bit (T l : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight T l) (nat_lit 1)) (nat_lit 1)

def setBit (T u : Nat) : Nat := Nat.lor T (Nat.shiftLeft (nat_lit 1) u)

theorem bit_eq_testBit (T l : Nat) : bit T l = T.testBit l := by
  have h : Nat.land (Nat.shiftRight T l) 1 = (T >>> l) % 2 := Nat.and_one_is_mod _
  unfold bit
  rw [h, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, Bool.eq_iff_iff,
    decide_eq_true_eq]
  exact ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl _⟩

theorem bit_setBit (T u l : Nat) : bit (setBit T u) l = (bit T l || decide (u = l)) := by
  have h : setBit T u = T ||| (1 <<< u) := rfl
  rw [h, bit_eq_testBit, bit_eq_testBit, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]

def litVal (a : Nat → Bool) (l : Nat) : Bool := a (l / 2) == (l % 2 == 0)

def ClauseSat (a : Nat → Bool) (c : List Nat) : Prop := ∃ l ∈ c, litVal a l = true

def FormulaSat (F : List (List Nat)) : Prop := ∃ a : Nat → Bool, ∀ c ∈ F, ClauseSat a c

theorem litVal_neg (a : Nat → Bool) (l : Nat) : litVal a (neg l) = !litVal a l := by
  have hn : neg l = if l % 2 = 0 then l + 1 else l - 1 := by
    unfold neg
    cases hb : Nat.beq (Nat.mod l 2) 0 with
    | false =>
      have h1 : ¬ (l % 2 = 0) := Nat.ne_of_beq_eq_false hb
      rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]; rfl
    | true =>
      have h1 : l % 2 = 0 := Nat.eq_of_beq_eq_true hb
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
  rw [hn]
  unfold litVal
  by_cases h : l % 2 = 0
  · have h1 : (l + 1) / 2 = l / 2 := by omega
    have h2 : (l + 1) % 2 = 1 := by omega
    rw [ite_eq_left_of_eq_true _ _ (eq_true h), h1, h2, h]
    cases a (l / 2) <;> rfl
  · have h1 : (l - 1) / 2 = l / 2 := by omega
    have h2 : (l - 1) % 2 = 0 := by omega
    have h3 : l % 2 = 1 := by omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false h), h1, h2, h3]
    cases a (l / 2) <;> rfl

inductive Trie where
  | nil : Trie
  | node (v : Option Nat) (l r : Trie) : Trie

namespace Trie

def get (t : Trie) : Nat → Option Nat :=
  Trie.rec (motive := fun _ => Nat → Option Nat) (fun _ => none)
    (fun v _ _ ihl ihr k =>
      Bool.rec
        (Bool.rec (ihr (Nat.sub (Nat.div k (nat_lit 2)) (nat_lit 1))) (ihl (Nat.div k (nat_lit 2)))
          (Nat.beq (Nat.mod k (nat_lit 2)) (nat_lit 1)))
        v (Nat.beq k (nat_lit 0))) t

def root (t : Trie) : Option Nat := Trie.rec (motive := fun _ => Option Nat) none (fun v _ _ _ _ => v) t
def left (t : Trie) : Trie := Trie.rec (motive := fun _ => Trie) .nil (fun _ l _ _ _ => l) t
def right (t : Trie) : Trie := Trie.rec (motive := fun _ => Trie) .nil (fun _ _ r _ _ => r) t

def set (fuel : Nat) : Trie → Nat → Option Nat → Trie :=
  Nat.rec (motive := fun _ => Trie → Nat → Option Nat → Trie) (fun t _ _ => t)
    (fun _ ih t k o =>
      Bool.rec
        (Bool.rec (.node t.root t.left (ih t.right (Nat.sub (Nat.div k (nat_lit 2)) (nat_lit 1)) o))
          (.node t.root (ih t.left (Nat.div k (nat_lit 2)) o) t.right)
          (Nat.beq (Nat.mod k (nat_lit 2)) (nat_lit 1)))
        (.node o t.left t.right) (Nat.beq k (nat_lit 0))) fuel

def All (P : Nat → Prop) : Trie → Prop
  | .nil => True
  | .node v l r => (∀ c, v = some c → P c) ∧ All P l ∧ All P r

theorem All.get {P : Nat → Prop} :
    ∀ {t : Trie} {k : Nat} {c : Nat}, All P t → t.get k = some c → P c
  | .nil, _, _, _, h => by simp [Trie.get] at h
  | .node v l r, k, c, ⟨hv, hl, hr⟩, h => by
    change Bool.rec (Bool.rec (r.get _) (l.get _) _) v _ = some c at h
    cases h0 : Nat.beq k 0
    · rw [h0] at h
      cases h1 : Nat.beq (Nat.mod k 2) 1
      · rw [h1] at h; exact All.get hr h
      · rw [h1] at h; exact All.get hl h
    · rw [h0] at h; exact hv c h

theorem All.root {P : Nat → Prop} {t : Trie} (h : All P t) :
    ∀ c, t.root = some c → P c := by
  cases t with
  | nil => intro c hc; cases hc
  | node v l r => exact h.1

theorem All.left {P : Nat → Prop} {t : Trie} (h : All P t) : All P t.left := by
  cases t with
  | nil => trivial
  | node v l r => exact h.2.1

theorem All.right {P : Nat → Prop} {t : Trie} (h : All P t) : All P t.right := by
  cases t with
  | nil => trivial
  | node v l r => exact h.2.2

theorem All.set {P : Nat → Prop} :
    ∀ (fuel : Nat) {t : Trie} (k : Nat) {o : Option Nat},
      All P t → (∀ c, o = some c → P c) → All P (Trie.set fuel t k o)
  | 0, _, _, _, ht, _ => ht
  | fuel + 1, t, k, o, ht, ho => by
    change All P (Bool.rec (Bool.rec (.node t.root t.left (Trie.set fuel t.right _ o))
      (.node t.root (Trie.set fuel t.left _ o) t.right) _) (.node o t.left t.right) _)
    cases h0 : Nat.beq k 0
    · cases h1 : Nat.beq (Nat.mod k 2) 1
      · exact ⟨ht.root, ht.left, All.set fuel _ ht.right ho⟩
      · exact ⟨ht.root, All.set fuel _ ht.left ho, ht.right⟩
    · exact ⟨ho, ht.left, ht.right⟩

end Trie

theorem bit_land (x y l : Nat) : bit (Nat.land x y) l = (bit x l && bit y l) := by
  rw [bit_eq_testBit, bit_eq_testBit, bit_eq_testBit]
  exact Nat.testBit_and x y l

theorem bit_xor (x y l : Nat) : bit (Nat.xor x y) l = (bit x l ^^ bit y l) := by
  rw [bit_eq_testBit, bit_eq_testBit, bit_eq_testBit]
  exact Nat.testBit_xor x y l

theorem bit_zero (l : Nat) : bit 0 l = false := by
  rw [bit_eq_testBit]; exact Nat.zero_testBit l

theorem bit_pow (u l : Nat) : bit (Nat.shiftLeft 1 u) l = decide (u = l) := by
  have h : Nat.shiftLeft 1 u = 1 <<< u := rfl
  rw [bit_eq_testBit, h, Nat.one_shiftLeft, Nat.testBit_two_pow]

def mask : List Nat → Nat
  | [] => 0
  | l :: ls => setBit (mask ls) l

theorem bit_mask : ∀ (c : List Nat) (l : Nat), bit (mask c) l = true ↔ l ∈ c
  | [], l => by simp [mask, bit_zero]
  | x :: xs, l => by
    rw [mask, bit_setBit, Bool.or_eq_true, bit_mask xs l, decide_eq_true_eq, List.mem_cons]
    exact ⟨fun h => h.elim Or.inr (fun h => Or.inl h.symm),
      fun h => h.elim (fun h => Or.inr h.symm) Or.inl⟩

abbrev Cont := Trie → Nat → Bool → Nat → Nat → Nat → Bool

def stepRead (k : Cont) (db : Trie) (id C F P x : Nat) : Bool :=
  Bool.rec
    (Bool.rec (k db id false (setBit C x) F P) (k db id true C C 0) (Nat.beq x (nat_lit 0)))
    (k db (Nat.succ x) false C F P)
    (Nat.beq id (nat_lit 0))

def stepUnit (k : Cont) (db : Trie) (id C F P x : Nat) : Bool :=
  Bool.rec false (k db id true C (setBit F (neg x)) 0) (Nat.beq P (Nat.shiftLeft (nat_lit 1) x))

def stepClause (k : Cont) (db : Trie) (id C F D : Nat) : Bool :=
  Bool.rec (k db id true C F (Nat.xor D (Nat.land D F)))
    (Bool.rec (k (db.set 64 (Nat.sub id (nat_lit 1)) (some C)) 0 false 0 0 0) true
      (Nat.beq C (nat_lit 0)))
    (Nat.beq (Nat.xor D (Nat.land D F)) (nat_lit 0))

def stepHint (k : Cont) (db : Trie) (id C F x : Nat) : Bool :=
  Option.rec false (stepClause k db id C F) (db.get x)

def tokenStep (k : Cont) (x : Nat) : Cont := fun db id mode C F P =>
  Bool.rec (stepRead k db id C F P x)
    (Bool.rec (stepUnit k db id C F P x) (stepHint k db id C F x) (Nat.beq P (nat_lit 0)))
    mode

def stop : Cont := fun _ _ _ _ _ _ => false

def runS (e : Cont) (toks : List Nat) : Cont :=
  List.rec (motive := fun _ => Cont) e (fun x _ k => tokenStep k x) toks

def runWord (W M fuel w : Nat) (k : Cont) : Cont :=
  Nat.rec (motive := fun _ => Nat → Cont) (fun _ => k)
    (fun _ ih w =>
      Bool.rec (tokenStep (ih (Nat.shiftRight w W)) (Nat.land w M)) k (Nat.beq w (nat_lit 1)))
    fuel w

def fuelW : Nat := 1024

def runW (e : Cont) (W : Nat) (words : List Nat) : Cont :=
  List.rec (motive := fun _ => Cont) e
    (fun w _ k => runWord W (Nat.sub (Nat.shiftLeft (nat_lit 1) W) (nat_lit 1)) fuelW w k) words

def entryIn (db : Trie) (e : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun q lits _ =>
      Option.rec false (fun D => Nat.beq D (mask lits)) (db.get (Nat.sub q (nat_lit 1)))) e

def verify (B : List (List Nat)) : Cont := fun db _ _ _ _ _ =>
  List.rec (motive := fun _ => Bool) true (fun e _ ih => Bool.rec false ih (entryIn db e)) B

def loadF : List (List Nat) → List Nat → Trie → Trie
  | [], _, t => t
  | _ :: _, [], t => t
  | c :: cs, q :: qs, t =>
    loadF cs qs (Bool.rec (t.set 64 (Nat.sub q 1) (some (mask c))) t (Nat.beq q 0))

def loadB : List (List Nat) → Trie → Trie
  | [], t => t
  | [] :: es, t => loadB es t
  | (q :: lits) :: es, t => loadB es (t.set 64 (Nat.sub q 1) (some (mask lits)))

def check (F : List (List Nat)) (fk : List Nat) (toks : List Nat) : Bool :=
  runS stop toks (loadF F fk .nil) 0 false 0 0 0

def checkW (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat) : Bool :=
  runW stop W words (loadF F fk .nil) 0 false 0 0 0

def checkFirst (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat)
    (B : List (List Nat)) : Bool :=
  runW (verify B) W words (loadF F fk .nil) 0 false 0 0 0

def checkSeg (B : List (List Nat)) (W : Nat) (words : List Nat) (B' : List (List Nat)) : Bool :=
  runW (verify B') W words (loadB B .nil) 0 false 0 0 0

def checkLast (B : List (List Nat)) (W : Nat) (words : List Nat) : Bool :=
  runW stop W words (loadB B .nil) 0 false 0 0 0

section Soundness

variable (a : Nat → Bool)

def MaskSat (m : Nat) : Prop := ∃ l, bit m l = true ∧ litVal a l = true

def BitsFalse (F : Nat) : Prop := ∀ l, bit F l = true → litVal a l = false

def EntriesSat (B : List (List Nat)) : Prop := ∀ e ∈ B, ClauseSat a e.tail

def HintInv (C F P : Nat) : Prop :=
  (∀ x, bit C x = true → litVal a x = false) →
    BitsFalse a F ∧ (P = 0 ∨ ∃ w, bit P w = true ∧ litVal a w = true)

theorem witness_U {F D : Nat} (hF : BitsFalse a F) (hD : MaskSat a D) :
    ∃ w, bit (Nat.xor D (Nat.land D F)) w = true ∧ litVal a w = true := by
  obtain ⟨w, hwD, hwv⟩ := hD
  have hwF : bit F w = false := by
    cases hb : bit F w
    · rfl
    · rw [hF w hb] at hwv; exact absurd hwv (by simp)
  exact ⟨w, by rw [bit_xor, bit_land, hwD, hwF]; rfl, hwv⟩

def Good (Q : Prop) (k : Cont) : Prop :=
  ∀ db id mode C F P, db.All (MaskSat a) → (mode = true → HintInv a C F P) →
    k db id mode C F P = true → Q

theorem stop_good (Q : Prop) : Good a Q stop := by
  intro _ _ _ _ _ _ _ _ h
  exact absurd h (by simp [stop])

theorem tokenStep_good {Q : Prop} {k : Cont} (hk : Good a Q k) (x : Nat) :
    Good a Q (tokenStep k x) := by
  intro db id mode C F P hdb hinv h
  change Bool.rec (stepRead k db id C F P x)
    (Bool.rec (stepUnit k db id C F P x) (stepHint k db id C F x) (Nat.beq P 0)) mode = true at h
  cases mode with
  | false =>
    change Bool.rec
      (Bool.rec (k db id false (setBit C x) F P) (k db id true C C 0) (Nat.beq x 0))
      (k db (Nat.succ x) false C F P) (Nat.beq id 0) = true at h
    cases hi : Nat.beq id 0
    · rw [hi] at h
      cases hx : Nat.beq x 0
      · rw [hx] at h
        exact hk db id false _ F P hdb (by simp) h
      · rw [hx] at h
        exact hk db id true C C 0 hdb (fun _ hC => ⟨hC, Or.inl rfl⟩) h
    · rw [hi] at h
      exact hk db _ false C F P hdb (by simp) h
  | true =>
    have hinv := hinv rfl
    cases hP : Nat.beq P 0
    · 
      rw [hP] at h
      change Bool.rec false (k db id true C (setBit F (neg x)) 0)
        (Nat.beq P (Nat.shiftLeft 1 x)) = true at h
      cases hu : Nat.beq P (Nat.shiftLeft 1 x)
      · rw [hu] at h; exact absurd h (by simp)
      · rw [hu] at h
        refine hk db id true C _ 0 hdb (fun _ hC => ⟨?_, Or.inl rfl⟩) h
        obtain ⟨hF, hPw⟩ := hinv hC
        rcases hPw with hP0 | ⟨w, hw, hwv⟩
        · rw [hP0] at hP; exact absurd hP (by simp)
        · rw [Nat.eq_of_beq_eq_true hu, bit_pow, decide_eq_true_eq] at hw
          subst hw
          intro l hl
          rw [bit_setBit, Bool.or_eq_true, decide_eq_true_eq] at hl
          rcases hl with hl | rfl
          · exact hF l hl
          · rw [litVal_neg, hwv]; rfl
    · 
      rw [hP] at h
      change Option.rec false (stepClause k db id C F) (db.get x) = true at h
      cases hg : db.get x with
      | none => rw [hg] at h; exact absurd h (by simp)
      | some D =>
        rw [hg] at h
        have hD : MaskSat a D := Trie.All.get hdb hg
        change Bool.rec (k db id true C F (Nat.xor D (Nat.land D F)))
          (Bool.rec (k (db.set 64 (Nat.sub id 1) (some C)) 0 false 0 0 0) true
            (Nat.beq C 0))
          (Nat.beq (Nat.xor D (Nat.land D F)) 0) = true at h
        cases hU : Nat.beq (Nat.xor D (Nat.land D F)) 0
        · rw [hU] at h
          refine hk db id true C F _ hdb (fun _ hC => ⟨(hinv hC).1, Or.inr ?_⟩) h
          exact witness_U a (hinv hC).1 hD
        · rw [hU] at h
          
          have hCsat : MaskSat a C := by
            apply Classical.byContradiction
            intro hn
            have hC : ∀ y, bit C y = true → litVal a y = false := by
              intro y hy
              cases hv : litVal a y
              · rfl
              · exact absurd ⟨y, hy, hv⟩ hn
            obtain ⟨w, hw, _⟩ := witness_U a (hinv hC).1 hD
            rw [Nat.eq_of_beq_eq_true hU, bit_zero] at hw
            exact absurd hw (by simp)
          cases hC0 : Nat.beq C 0
          · rw [hC0] at h
            exact hk _ _ false 0 0 0
              (Trie.All.set 64 _ hdb (fun c hc => by cases hc; exact hCsat)) (by simp) h
          · obtain ⟨w, hw, _⟩ := hCsat
            rw [Nat.eq_of_beq_eq_true hC0, bit_zero] at hw
            exact absurd hw (by simp)

theorem runS_good {Q : Prop} {e : Cont} (he : Good a Q e) :
    ∀ toks : List Nat, Good a Q (runS e toks)
  | [] => he
  | x :: xs => tokenStep_good a (runS_good he xs) x

theorem runWord_good {Q : Prop} (W M : Nat) {k : Cont} (hk : Good a Q k) :
    ∀ fuel w, Good a Q (runWord W M fuel w k)
  | 0, _ => hk
  | fuel + 1, w => by
    change Good a Q (Bool.rec (tokenStep (runWord W M fuel (Nat.shiftRight w W) k)
      (Nat.land w M)) k (Nat.beq w 1))
    cases Nat.beq w 1
    · exact tokenStep_good a (runWord_good W M hk fuel _) _
    · exact hk

theorem runW_good {Q : Prop} {e : Cont} (he : Good a Q e) (W : Nat) :
    ∀ words : List Nat, Good a Q (runW e W words)
  | [] => he
  | w :: ws => by
    have h := runWord_good a W (Nat.sub (Nat.shiftLeft 1 W) 1) (runW_good he W ws) fuelW w
    exact h

theorem clauseSat_of_maskSat {c : List Nat} (h : MaskSat a (mask c)) : ClauseSat a c := by
  obtain ⟨l, hl, hv⟩ := h
  exact ⟨l, (bit_mask c l).mp hl, hv⟩

theorem maskSat_of_clauseSat {c : List Nat} (h : ClauseSat a c) : MaskSat a (mask c) := by
  obtain ⟨l, hl, hv⟩ := h
  exact ⟨l, (bit_mask c l).mpr hl, hv⟩

theorem verify_good (B : List (List Nat)) : Good a (EntriesSat a B) (verify B) := by
  intro db _ _ _ _ _ hdb _ h
  induction B with
  | nil => intro e he; simp at he
  | cons e es ih =>
    change Bool.rec false (List.rec (motive := fun _ => Bool) true
      (fun e _ ih => Bool.rec false ih (entryIn db e)) es) (entryIn db e) = true at h
    cases he : entryIn db e
    · rw [he] at h; exact absurd h (by simp)
    · rw [he] at h
      intro e' he'
      rcases List.mem_cons.mp he' with rfl | he'
      · cases e' with
        | nil => simp [entryIn] at he
        | cons q lits =>
          change Option.rec false (fun D => Nat.beq D (mask lits)) (db.get (Nat.sub q 1)) = true
            at he
          cases hg : db.get (Nat.sub q 1) with
          | none => rw [hg] at he; exact absurd he (by simp)
          | some D =>
            rw [hg] at he
            have hD := Trie.All.get hdb hg
            rw [Nat.eq_of_beq_eq_true he] at hD
            exact clauseSat_of_maskSat a hD
      · exact ih h e' he'

theorem loadF_all : ∀ (F : List (List Nat)) (fk : List Nat) {t : Trie}, t.All (MaskSat a) →
    (∀ c ∈ F, ClauseSat a c) → (loadF F fk t).All (MaskSat a)
  | [], _, _, ht, _ => ht
  | _ :: _, [], _, ht, _ => ht
  | c :: cs, q :: qs, t, ht, hF => by
    unfold loadF
    apply loadF_all cs qs _ (fun c' hc' => hF c' (List.mem_cons_of_mem _ hc'))
    cases Nat.beq q 0
    · exact Trie.All.set 64 _ ht (fun c' hc' => by
        cases hc'; exact maskSat_of_clauseSat a (hF c List.mem_cons_self))
    · exact ht

theorem loadB_all : ∀ (B : List (List Nat)) {t : Trie}, t.All (MaskSat a) →
    EntriesSat a B → (loadB B t).All (MaskSat a)
  | [], _, ht, _ => ht
  | [] :: es, _, ht, hB => loadB_all es ht (fun e he => hB e (List.mem_cons_of_mem _ he))
  | (q :: lits) :: es, t, ht, hB => by
    unfold loadB
    apply loadB_all es _ (fun e he => hB e (List.mem_cons_of_mem _ he))
    exact Trie.All.set 64 _ ht (fun c' hc' => by
      cases hc'; exact maskSat_of_clauseSat a (hB _ List.mem_cons_self))

end Soundness

theorem check_sound (F : List (List Nat)) (fk toks : List Nat) (h : check F fk toks = true) :
    ¬ FormulaSat F := by
  rintro ⟨a, ha⟩
  exact runS_good a (stop_good a False) toks _ _ false 0 0 0
    (loadF_all a F fk (t := .nil) trivial ha) (by simp) h

theorem checkW_sound (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat)
    (h : checkW F fk W words = true) : ¬ FormulaSat F := by
  rintro ⟨a, ha⟩
  exact runW_good a (stop_good a False) W words _ _ false 0 0 0
    (loadF_all a F fk (t := .nil) trivial ha) (by simp) h

theorem checkFirst_sound (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat)
    (B : List (List Nat)) (h : checkFirst F fk W words B = true) :
    ∀ a, (∀ c ∈ F, ClauseSat a c) → EntriesSat a B := fun a ha =>
  runW_good a (verify_good a B) W words _ _ false 0 0 0
    (loadF_all a F fk (t := .nil) trivial ha) (by simp) h

theorem checkSeg_sound (B : List (List Nat)) (W : Nat) (words : List Nat) (B' : List (List Nat))
    (h : checkSeg B W words B' = true) : ∀ a, EntriesSat a B → EntriesSat a B' := fun a hB =>
  runW_good a (verify_good a B') W words _ _ false 0 0 0
    (loadB_all a B (t := .nil) trivial hB) (by simp) h

theorem checkLast_sound (B : List (List Nat)) (W : Nat) (words : List Nat)
    (h : checkLast B W words = true) : ∀ a, EntriesSat a B → False := fun a hB =>
  runW_good a (stop_good a False) W words _ _ false 0 0 0
    (loadB_all a B (t := .nil) trivial hB) (by simp) h

def unpackWord (W M fuel w : Nat) (rest : List Nat) : List Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => rest)
    (fun _ ih w => Bool.rec (Nat.land w M :: ih (Nat.shiftRight w W)) rest (Nat.beq w (nat_lit 1)))
    fuel w

def unpack (W : Nat) (words : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) []
    (fun w _ ih => unpackWord W (Nat.sub (Nat.shiftLeft (nat_lit 1) W) (nat_lit 1)) 1024 w ih)
    words

def decodeF (toks : List Nat) : List (List Nat) :=
  List.rec (motive := fun _ => List (List Nat)) []
    (fun x _ acc =>
      Bool.rec (List.rec (motive := fun _ => List (List Nat)) [[x]] (fun c cs _ => (x :: c) :: cs) acc)
        ([] :: acc) (Nat.beq x (nat_lit 0)))
    toks

end

end PEqualNP.Outside.V_meta_70832__k7_aux.LRAT



namespace PEqualNP.Outside.V_meta_70832__k7_aux.LRAT.LinkN

open PEqualNP.Outside.V_meta_70832__k7_aux.LRAT

structure Model where
  op : ℕ → ℕ
  s1 : ℕ → ℕ
  s2 : ℕ → ℕ
  so : ℕ
  w : ℕ → ℕ → Bool

def Model.sv (n : ℕ) (M : Model) (j k r : ℕ) : Bool :=
  if k < n then r.testBit k else if k < n + j then M.w (k - n) r else false

def gfun (t : ℕ) (a b : Bool) : Bool :=
  if t = 0 then a && b else if t = 1 then a || b else if t = 3 then !a else true

structure Valid (n s : ℕ) (g : ℕ → Bool) (R : ℕ → Prop) (M : Model) : Prop where
  op_lt : ∀ j < s, M.op j < 4
  not_eq : ∀ j < s, M.op j = 3 → M.s1 j = M.s2 j
  s1_le : ∀ j < s, M.s1 j ≤ n + j
  s2_le : ∀ j < s, M.s2 j ≤ n + j
  so_le : M.so ≤ n + s
  w_eq : ∀ j < s, ∀ r, R r →
    M.w j r = gfun (M.op j) (M.sv n j (M.s1 j) r) (M.sv n j (M.s2 j) r)
  out_eq : ∀ r, R r → M.sv n s M.so r = g r

def Model.pad (n : ℕ) (M : Model) (j : ℕ) : Prop :=
  M.op j = 2 ∧ M.s1 j = n + j ∧ M.s2 j = n + j

instance (n : ℕ) (M : Model) (j : ℕ) : Decidable (M.pad n j) := by
  unfold Model.pad; infer_instance

structure NF (n s : ℕ) (M : Model) : Prop where
  pre : ∀ j, j + 1 < s → M.pad n (j + 1) → M.pad n j
  padOp : ∀ j < s, M.op j = 2 → M.pad n j
  noF : ∀ j < s, ¬ M.pad n j → M.s1 j ≠ n + j ∧ M.s2 j ≠ n + j
  noPadRd : ∀ j < s, ∀ i < j, M.pad n i → M.s1 j ≠ n + i ∧ M.s2 j ≠ n + i
  ord : ∀ j < s, ¬ M.pad n j → M.s1 j < M.s2 j ∨ (M.op j = 3 ∧ M.s1 j = M.s2 j)
  notNot : ∀ j < s, ∀ i < j, M.op j = 3 → M.op i = 3 → M.s1 j ≠ n + i
  used : ∀ j, j + 1 < s → ¬ M.pad n j → ∃ i, j < i ∧ i < s ∧ (M.s1 i = n + j ∨ M.s2 i = n + j)
  out : 0 < s → M.so = n + s - 1 ∨ M.pad n (s - 1)

section formula
variable (n s : ℕ)

def wd : ℕ := 2 ^ n + n + s + 2

def ix (kd j a : ℕ) : ℕ := (kd * (s + 1) + j) * wd n s + a

def P (v : ℕ) : ℕ := 2 * v + 2

def Q (v : ℕ) : ℕ := 2 * v + 3

def L (v : ℕ) (b : Bool) : ℕ := if b then P v else Q v

def pairs (m : ℕ) : List (ℕ × ℕ) :=
  (List.range m).flatMap fun b => (List.range b).map fun a => (a, b)

def fOp : List (List ℕ) :=
  (List.range s).map fun j => [P (ix n s 0 j 0), P (ix n s 0 j 1), P (ix n s 0 j 2),
    P (ix n s 0 j 3)]

def fSrcAlo : List (List ℕ) :=
  [1, 2].flatMap fun e => (List.range s).map fun j =>
    (List.range (n + j + 1)).map fun k => P (ix n s e j k)

def srcEq (e j k r : ℕ) : List (List ℕ) :=
  if k < n then [[Q (ix n s e j k), L (ix n s (e + 3) j r) (r.testBit k)]]
  else if k < n + j then
    [[Q (ix n s e j k), Q (ix n s (e + 3) j r), P (ix n s 3 (k - n) r)],
     [Q (ix n s e j k), P (ix n s (e + 3) j r), Q (ix n s 3 (k - n) r)]]
  else [[Q (ix n s e j k), Q (ix n s (e + 3) j r)]]

def fSrcEq (rows : List ℕ) : List (List ℕ) :=
  [1, 2].flatMap fun e => (List.range s).flatMap fun j => rows.flatMap fun r =>
    (List.range (n + j + 1)).flatMap fun k => srcEq n s e j k r

def gateCl (j r : ℕ) : List (List ℕ) :=
  [[Q (ix n s 0 j 0), Q (ix n s 3 j r), P (ix n s 4 j r)],
   [Q (ix n s 0 j 0), Q (ix n s 3 j r), P (ix n s 5 j r)],
   [Q (ix n s 0 j 0), P (ix n s 3 j r), Q (ix n s 4 j r), Q (ix n s 5 j r)],
   [Q (ix n s 0 j 1), P (ix n s 3 j r), Q (ix n s 4 j r)],
   [Q (ix n s 0 j 1), P (ix n s 3 j r), Q (ix n s 5 j r)],
   [Q (ix n s 0 j 1), Q (ix n s 3 j r), P (ix n s 4 j r), P (ix n s 5 j r)],
   [Q (ix n s 0 j 2), P (ix n s 3 j r)],
   [Q (ix n s 0 j 3), P (ix n s 3 j r), P (ix n s 4 j r)],
   [Q (ix n s 0 j 3), Q (ix n s 3 j r), Q (ix n s 4 j r)]]

def fGate (rows : List ℕ) : List (List ℕ) :=
  (List.range s).flatMap fun j => rows.flatMap fun r => gateCl n s j r

def fOutAlo : List (List ℕ) := [(List.range (n + s + 1)).map fun k => P (ix n s 6 0 k)]

def outEq (g : ℕ → Bool) (k r : ℕ) : List (List ℕ) :=
  if k < n then (if r.testBit k = g r then [] else [[Q (ix n s 6 0 k)]])
  else if k < n + s then [[Q (ix n s 6 0 k), L (ix n s 3 (k - n) r) (g r)]]
  else if g r = true then [[Q (ix n s 6 0 k)]] else []

def fOutEq (g : ℕ → Bool) (rows : List ℕ) : List (List ℕ) :=
  rows.flatMap fun r => (List.range (n + s + 1)).flatMap fun k => outEq n s g k r

def fOut : List (List ℕ) :=
  if s = 0 then [] else [[P (ix n s 6 0 (n + s - 1)), P (ix n s 7 (s - 1) 0)]]

def fPad : List (List ℕ) :=
  (List.range s).flatMap fun j =>
    [[Q (ix n s 7 j 0), P (ix n s 0 j 2)], [Q (ix n s 7 j 0), P (ix n s 1 j (n + j))],
     [Q (ix n s 7 j 0), P (ix n s 2 j (n + j))], [P (ix n s 7 j 0), Q (ix n s 0 j 2)],
     [P (ix n s 7 j 0), Q (ix n s 1 j (n + j))], [P (ix n s 7 j 0), Q (ix n s 2 j (n + j))]]

def fPre : List (List ℕ) :=
  (List.range (s - 1)).map fun j => [Q (ix n s 7 (j + 1) 0), P (ix n s 7 j 0)]

def fPadRd : List (List ℕ) :=
  (List.range s).flatMap fun j => (List.range j).flatMap fun i =>
    [[Q (ix n s 7 i 0), Q (ix n s 1 j (n + i))], [Q (ix n s 7 i 0), Q (ix n s 2 j (n + i))]]

def fNot : List (List ℕ) :=
  (List.range s).flatMap fun j => (List.range (n + j + 1)).map fun k =>
    [Q (ix n s 0 j 3), Q (ix n s 1 j k), P (ix n s 2 j k)]

def fNotNot : List (List ℕ) :=
  (List.range s).flatMap fun j => (List.range j).map fun i =>
    [Q (ix n s 0 j 3), Q (ix n s 0 i 3), Q (ix n s 1 j (n + i))]

def fOrd : List (List ℕ) :=
  (List.range s).flatMap fun j => (List.range (n + j + 1)).flatMap fun k =>
    (List.range (k + 1)).map fun l =>
      [Q (ix n s 1 j k), Q (ix n s 2 j l), P (ix n s 7 j 0)] ++
        if l = k then [P (ix n s 0 j 3)] else []

def fUsed : List (List ℕ) :=
  (List.range (s - 1)).map fun j =>
    ((List.range (s - 1 - j)).map fun t => P (ix n s 1 (j + 1 + t) (n + j))) ++
    ((List.range (s - 1 - j)).map fun t => P (ix n s 2 (j + 1 + t) (n + j))) ++
      [P (ix n s 7 j 0)]

def enc (g : ℕ → Bool) (rows : List ℕ) : List (List ℕ) :=
  fOp n s ++ fSrcAlo n s ++ fSrcEq n s rows ++ fGate n s rows ++ fOutAlo n s ++
    fOutEq n s g rows ++ fOut n s ++ fPad n s ++ fPre n s ++ fPadRd n s ++ fOrd n s ++
    fUsed n s ++ fNot n s ++ fNotNot n s

end formula

def rowFun (n : ℕ) (f : (Fin n → Bool) → Bool) (r : ℕ) : Bool := f fun i => r.testBit i

def meaning (n : ℕ) (M : Model) (kd j a : ℕ) : Bool :=
  if kd = 0 then M.op j == a else if kd = 1 then M.s1 j == a else if kd = 2 then M.s2 j == a
  else if kd = 3 then M.w j a else if kd = 4 then M.sv n j (M.s1 j) a
  else if kd = 5 then M.sv n j (M.s2 j) a else if kd = 6 then M.so == a
  else if kd = 7 then decide (M.pad n j) else false

def val (n s : ℕ) (M : Model) (x : ℕ) : Bool :=
  meaning n M ((x - 1) / wd n s / (s + 1)) ((x - 1) / wd n s % (s + 1)) ((x - 1) % wd n s)

theorem val_ix (n s : ℕ) (M : Model) {kd j a : ℕ} (hj : j ≤ s) (ha : a < wd n s) :
    val n s M (ix n s kd j a + 1) = meaning n M kd j a := by
  have hw : 0 < wd n s := Nat.succ_pos _
  unfold val ix
  rw [Nat.add_sub_cancel]
  have h1 : ((kd * (s + 1) + j) * wd n s + a) / wd n s = kd * (s + 1) + j := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt ha, Nat.zero_add]
  have h2 : ((kd * (s + 1) + j) * wd n s + a) % wd n s = a := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
  have h3 : (kd * (s + 1) + j) / (s + 1) = kd := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega),
      Nat.zero_add]
  have h4 : (kd * (s + 1) + j) % (s + 1) = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2, h3, h4]

theorem litVal_P (a : ℕ → Bool) (v : ℕ) : litVal a (P v) = a (v + 1) := by
  unfold litVal P
  rw [show (2 * v + 2) / 2 = v + 1 by omega, show (2 * v + 2) % 2 = 0 by omega]
  cases a (v + 1) <;> rfl

theorem litVal_Q (a : ℕ → Bool) (v : ℕ) : litVal a (Q v) = !a (v + 1) := by
  unfold litVal Q
  rw [show (2 * v + 3) / 2 = v + 1 by omega, show (2 * v + 3) % 2 = 1 by omega]
  cases a (v + 1) <;> rfl

theorem litVal_L (a : ℕ → Bool) (v : ℕ) (b : Bool) : litVal a (L v b) = (a (v + 1) == b) := by
  cases b <;> simp [L, litVal_P, litVal_Q]

theorem cs_cons (a : ℕ → Bool) (l : ℕ) (c : List ℕ) :
    ClauseSat a (l :: c) ↔ litVal a l = true ∨ ClauseSat a c := by
  simp [ClauseSat]

theorem cs_nil (a : ℕ → Bool) : ClauseSat a [] ↔ False := by simp [ClauseSat]

theorem cs_of_mem {a : ℕ → Bool} {c : List ℕ} {l : ℕ} (h : l ∈ c) (hl : litVal a l = true) :
    ClauseSat a c := ⟨l, h, hl⟩

section vlemmas
variable {n s : ℕ} (M : Model) {j a : ℕ}

theorem wd_lt1 (h : a ≤ n + s + 2) : a < wd n s := by
  have := Nat.one_le_two_pow (n := n); unfold wd; omega
theorem wd_lt2 (h : a < 2 ^ n) : a < wd n s := by unfold wd; omega

theorem v_op (hj : j ≤ s) (ha : a < wd n s) : val n s M (ix n s 0 j a + 1) = (M.op j == a) := by
  rw [val_ix n s M hj ha]; simp [meaning]
theorem v_s1 (hj : j ≤ s) (ha : a < wd n s) : val n s M (ix n s 1 j a + 1) = (M.s1 j == a) := by
  rw [val_ix n s M hj ha]; simp [meaning]
theorem v_s2 (hj : j ≤ s) (ha : a < wd n s) : val n s M (ix n s 2 j a + 1) = (M.s2 j == a) := by
  rw [val_ix n s M hj ha]; simp [meaning]
theorem v_w (hj : j ≤ s) (ha : a < wd n s) : val n s M (ix n s 3 j a + 1) = M.w j a := by
  rw [val_ix n s M hj ha]; simp [meaning]
theorem v_u1 (hj : j ≤ s) (ha : a < wd n s) :
    val n s M (ix n s 4 j a + 1) = M.sv n j (M.s1 j) a := by
  rw [val_ix n s M hj ha]; simp [meaning]
theorem v_u2 (hj : j ≤ s) (ha : a < wd n s) :
    val n s M (ix n s 5 j a + 1) = M.sv n j (M.s2 j) a := by
  rw [val_ix n s M hj ha]; simp [meaning]
theorem v_so (ha : a < wd n s) : val n s M (ix n s 6 0 a + 1) = (M.so == a) := by
  rw [val_ix n s M (Nat.zero_le _) ha]; simp [meaning]
theorem v_pad (hj : j ≤ s) : val n s M (ix n s 7 j 0 + 1) = decide (M.pad n j) := by
  rw [val_ix n s M hj (wd_lt1 (by omega))]; simp [meaning]

end vlemmas

def Model.src (M : Model) (e j : ℕ) : ℕ := if e = 1 then M.s1 j else M.s2 j

theorem v_src {n s : ℕ} (M : Model) {e j a : ℕ} (he : e = 1 ∨ e = 2) (hj : j ≤ s)
    (ha : a < wd n s) : val n s M (ix n s e j a + 1) = (M.src e j == a) := by
  rcases he with rfl | rfl
  · exact v_s1 M hj ha
  · exact v_s2 M hj ha

theorem v_u {n s : ℕ} (M : Model) {e j a : ℕ} (he : e = 1 ∨ e = 2) (hj : j ≤ s)
    (ha : a < wd n s) : val n s M (ix n s (e + 3) j a + 1) = M.sv n j (M.src e j) a := by
  rcases he with rfl | rfl
  · exact v_u1 M hj ha
  · exact v_u2 M hj ha

section sound
variable {n s : ℕ} {g : ℕ → Bool} {rows : List ℕ} {M : Model}
  (hrows : ∀ r ∈ rows, r < 2 ^ n) (hv : Valid n s g (· ∈ rows) M) (hn : NF n s M)
include hv

theorem src_le {e j : ℕ} (he : e = 1 ∨ e = 2) (hj : j < s) : M.src e j ≤ n + j := by
  rcases he with rfl | rfl
  · simpa [Model.src] using hv.s1_le j hj
  · simpa [Model.src] using hv.s2_le j hj

theorem s_fOp : ∀ c ∈ fOp n s, ClauseSat (val n s M) c := by
  intro c hc
  simp only [fOp, List.mem_map, List.mem_range] at hc
  obtain ⟨j, hj, rfl⟩ := hc
  have := hv.op_lt j hj
  simp (disch := (first | omega | (apply wd_lt1; omega) | (apply wd_lt2; assumption))) only [cs_cons, cs_nil, litVal_P, v_op, beq_iff_eq, or_false]
  omega

theorem s_fSrcAlo : ∀ c ∈ fSrcAlo n s, ClauseSat (val n s M) c := by
  intro c hc
  simp only [fSrcAlo, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at hc
  obtain ⟨e, he, j, hj, rfl⟩ := hc
  have hle := src_le hv he hj
  apply cs_of_mem (List.mem_map.2 ⟨M.src e j, List.mem_range.2 (by omega), rfl⟩)
  rw [litVal_P, v_src M he (by omega) (wd_lt1 (by omega))]
  simp

include hrows in
theorem s_fSrcEq : ∀ c ∈ fSrcEq n s rows, ClauseSat (val n s M) c := by
  intro c hc
  simp only [fSrcEq, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hc
  obtain ⟨e, he, j, hj, r, hr, k, hk, hc⟩ := hc
  have hr' := hrows r hr
  unfold srcEq at hc
  split_ifs at hc with h1 h2
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc
    simp (disch := (first | omega | (apply wd_lt1; omega) | (apply wd_lt2; assumption))) only [cs_cons, cs_nil, litVal_Q, litVal_L, v_src M he, v_u M he,
      or_false]
    by_cases hs : M.src e j = k
    · right; rw [hs]; simp [Model.sv, h1]
    · left; simp [hs]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;>
    · simp (disch := (first | omega | (apply wd_lt1; omega) | (apply wd_lt2; assumption))) only [cs_cons, cs_nil, litVal_Q, litVal_P, v_src M he, v_u M he, v_w,
        or_false]
      by_cases hs : M.src e j = k
      · rw [hs]
        have : M.sv n j k r = M.w (k - n) r := by simp [Model.sv, h1, h2]
        rw [this]
        cases M.w (k - n) r <;> simp
      · simp [hs]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc
    simp (disch := (first | omega | (apply wd_lt1; omega) | (apply wd_lt2; assumption))) only [cs_cons, cs_nil, litVal_Q, v_src M he, v_u M he, or_false]
    by_cases hs : M.src e j = k
    · right; rw [hs]; simp [Model.sv, h1, h2]
    · left; simp [hs]

omit hv in
theorem gate_fact (t : ℕ) (ht : t < 4) (x a b : Bool) (hw : x = gfun t a b) :
    ((!(t == 0) || !x || a) = true) ∧ ((!(t == 0) || !x || b) = true) ∧
    ((!(t == 0) || x || !a || !b) = true) ∧ ((!(t == 1) || x || !a) = true) ∧
    ((!(t == 1) || x || !b) = true) ∧ ((!(t == 1) || !x || a || b) = true) ∧
    ((!(t == 2) || x) = true) ∧ ((!(t == 3) || x || a) = true) ∧
    ((!(t == 3) || !x || !a) = true) := by
  interval_cases t <;> cases x <;> cases a <;> cases b <;> simp_all [gfun]

include hrows in
theorem s_fGate : ∀ c ∈ fGate n s rows, ClauseSat (val n s M) c := by
  intro c hc
  simp only [fGate, List.mem_flatMap, List.mem_range] at hc
  obtain ⟨j, hj, r, hr, hc⟩ := hc
  have hr' := hrows r hr
  have G := gate_fact _ (hv.op_lt j hj) _ _ _ (hv.w_eq j hj r hr)
  simp only [gateCl, List.mem_cons, List.not_mem_nil, or_false] at hc
  obtain ⟨G1, G2, G3, G4, G5, G6, G7, G8, G9⟩ := G
  simp only [Bool.or_eq_true, or_assoc] at G1 G2 G3 G4 G5 G6 G7 G8 G9
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (disch := (first | omega | (apply wd_lt1; omega) | (apply wd_lt2; assumption))) only [cs_cons, cs_nil, litVal_Q, litVal_P, v_op, v_w, v_u1, v_u2,
      or_false, or_assoc] <;> assumption

theorem s_fOutAlo : ∀ c ∈ fOutAlo n s, ClauseSat (val n s M) c := by
  intro c hc
  simp only [fOutAlo, List.mem_cons, List.not_mem_nil, or_false] at hc
  subst hc
  have := hv.so_le
  apply cs_of_mem (List.mem_map.2 ⟨M.so, List.mem_range.2 (by omega), rfl⟩)
  rw [litVal_P, v_so M (wd_lt1 (by omega))]
  simp

include hrows in
theorem s_fOutEq : ∀ c ∈ fOutEq n s g rows, ClauseSat (val n s M) c := by
  intro c hc
  simp only [fOutEq, List.mem_flatMap, List.mem_range] at hc
  obtain ⟨r, hr, k, hk, hc⟩ := hc
  have hr' := hrows r hr
  have ho := hv.out_eq r hr
  unfold outEq at hc
  by_cases h1 : k < n
  · rw [if_pos h1] at hc
    by_cases h2 : r.testBit k = g r
    · rw [if_pos h2] at hc; simp at hc
    · rw [if_neg h2] at hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      simp (disch := (first | omega | (apply wd_lt1; omega) | (apply wd_lt2; assumption))) only [cs_cons, cs_nil, litVal_Q, v_so, or_false]
      by_cases e : M.so = k
      · rw [e] at ho
        simp only [Model.sv, if_pos h1] at ho
        exact absurd ho h2
      · simp [e]
  · rw [if_neg h1] at hc
    by_cases h3 : k < n + s
    · rw [if_pos h3] at hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      simp (disch := (first | omega | (apply wd_lt1; omega) | (apply wd_lt2; assumption))) only [cs_cons, cs_nil, litVal_Q, litVal_L, v_so, v_w, or_false]
      by_cases e : M.so = k
      · rw [e] at ho
        simp only [Model.sv, if_neg h1, if_pos h3] at ho
        right; rw [ho]; simp
      · simp [e]
    · rw [if_neg h3] at hc
      by_cases h4 : g r = true
      · rw [if_pos h4] at hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        subst hc
        simp (disch := (first | omega | (apply wd_lt1; omega) | (apply wd_lt2; assumption))) only [cs_cons, cs_nil, litVal_Q, v_so, or_false]
        by_cases e : M.so = k
        · rw [e] at ho
          simp only [Model.sv, if_neg h1, if_neg h3] at ho
          rw [h4] at ho
          exact absurd ho Bool.false_ne_true
        · simp [e]
      · rw [if_neg h4] at hc; simp at hc

include hn

theorem s_fOut : ∀ c ∈ fOut n s, ClauseSat (val n s M) c := by
  intro c hc
  unfold fOut at hc
  split_ifs at hc with hs
  · simp at hc
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc
    simp (disch := (first | omega | (apply wd_lt1; omega) | (apply wd_lt2; assumption))) only [cs_cons, cs_nil, litVal_P, v_so, v_pad, or_false, beq_iff_eq,
      decide_eq_true_eq]
    exact hn.out (by omega)

theorem s_fPad : ∀ c ∈ fPad n s, ClauseSat (val n s M) c := by
  intro c hc
  simp only [fPad, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hc
  obtain ⟨j, hj, hc⟩ := hc
  have h1 := hn.padOp j hj
  have h2 := hn.noF j hj
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp (disch := (first | omega | (apply wd_lt1; omega) | (apply wd_lt2; assumption))) only [cs_cons, cs_nil, litVal_Q, litVal_P, v_op, v_s1, v_s2, v_pad,
      or_false, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
      beq_eq_false_iff_ne, ne_eq]
    unfold Model.pad at *
    tauto

theorem s_fPre : ∀ c ∈ fPre n s, ClauseSat (val n s M) c := by
  intro c hc
  simp only [fPre, List.mem_map, List.mem_range] at hc
  obtain ⟨j, hj, rfl⟩ := hc
  simp (disch := (first | omega | (apply wd_lt1; omega) | (apply wd_lt2; assumption))) only [cs_cons, cs_nil, litVal_Q, litVal_P, v_pad, or_false,
    decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  by_cases h : M.pad n (j + 1)
  · exact Or.inr (hn.pre j (by omega) h)
  · exact Or.inl h

theorem s_fPadRd : ∀ c ∈ fPadRd n s, ClauseSat (val n s M) c := by
  intro c hc
  simp only [fPadRd, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hc
  obtain ⟨j, hj, i, hi, hc⟩ := hc
  have h1 := hn.noPadRd j hj i hi
  rcases hc with rfl | rfl <;>
  · simp (disch := (first | omega | (apply wd_lt1; omega) | (apply wd_lt2; assumption))) only [cs_cons, cs_nil, litVal_Q, v_s1, v_s2, v_pad, or_false,
      Bool.not_eq_true', decide_eq_false_iff_not, beq_eq_false_iff_ne, ne_eq]
    tauto

theorem s_fOrd : ∀ c ∈ fOrd n s, ClauseSat (val n s M) c := by
  intro c hc
  simp only [fOrd, List.mem_flatMap, List.mem_map, List.mem_range] at hc
  obtain ⟨j, hj, k, hk, l, hl, rfl⟩ := hc
  by_cases hlk : l = k
  · rw [if_pos hlk]
    simp (disch := (first | omega | (apply wd_lt1; omega) | (apply wd_lt2; assumption))) only [List.cons_append, List.nil_append, cs_cons, cs_nil, litVal_Q,
      litVal_P, v_s1, v_s2, v_op, v_pad, or_false, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq,
      decide_eq_true_eq, beq_iff_eq]
    by_cases hp : M.pad n j
    · exact Or.inr (Or.inr (Or.inl hp))
    · have := hn.ord j hj hp
      omega
  · rw [if_neg hlk]
    simp (disch := (first | omega | (apply wd_lt1; omega) | (apply wd_lt2; assumption))) only [List.append_nil, cs_cons, cs_nil, litVal_Q, litVal_P, v_s1, v_s2,
      v_pad, or_false, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, decide_eq_true_eq]
    by_cases hp : M.pad n j
    · exact Or.inr (Or.inr hp)
    · have := hn.ord j hj hp
      omega

theorem s_fNot : ∀ c ∈ fNot n s, ClauseSat (val n s M) c := by
  intro c hc
  simp only [fNot, List.mem_flatMap, List.mem_map, List.mem_range] at hc
  obtain ⟨j, hj, k, hk, rfl⟩ := hc
  have := hv.not_eq j hj
  simp (disch := (first | omega | (apply wd_lt1; omega) | (apply wd_lt2; assumption))) only [cs_cons, cs_nil, litVal_Q, litVal_P, v_op, v_s1, v_s2, or_false,
    Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, beq_iff_eq]
  omega

theorem s_fNotNot : ∀ c ∈ fNotNot n s, ClauseSat (val n s M) c := by
  intro c hc
  simp only [fNotNot, List.mem_flatMap, List.mem_map, List.mem_range] at hc
  obtain ⟨j, hj, i, hi, rfl⟩ := hc
  have := hn.notNot j hj i hi
  simp (disch := (first | omega | (apply wd_lt1; omega) | (apply wd_lt2; assumption))) only [cs_cons, cs_nil, litVal_Q, v_op, v_s1, or_false,
    Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
  tauto

theorem s_fUsed : ∀ c ∈ fUsed n s, ClauseSat (val n s M) c := by
  intro c hc
  simp only [fUsed, List.mem_map, List.mem_range] at hc
  obtain ⟨j, hj, rfl⟩ := hc
  by_cases hp : M.pad n j
  · apply cs_of_mem (l := P (ix n s 7 j 0)) (by simp)
    rw [litVal_P, v_pad M (by omega)]
    simpa using hp
  · obtain ⟨i, hji, hi, h | h⟩ := hn.used j (by omega) hp
    · apply cs_of_mem (l := P (ix n s 1 (j + 1 + (i - j - 1)) (n + j)))
      · apply List.mem_append_left; apply List.mem_append_left
        exact List.mem_map.2 ⟨i - j - 1, List.mem_range.2 (by omega), rfl⟩
      · rw [litVal_P, v_s1 M (by omega) (wd_lt1 (by omega)),
          show j + 1 + (i - j - 1) = i by omega]
        simpa using h
    · apply cs_of_mem (l := P (ix n s 2 (j + 1 + (i - j - 1)) (n + j)))
      · apply List.mem_append_left; apply List.mem_append_right
        exact List.mem_map.2 ⟨i - j - 1, List.mem_range.2 (by omega), rfl⟩
      · rw [litVal_P, v_s2 M (by omega) (wd_lt1 (by omega)),
          show j + 1 + (i - j - 1) = i by omega]
        simpa using h

include hrows in

theorem enc_sat : ∀ c ∈ enc n s g rows, ClauseSat (val n s M) c := by
  intro c hc
  simp only [enc, List.append_assoc, List.mem_append] at hc
  rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact s_fOp hv c h
  · exact s_fSrcAlo hv c h
  · exact s_fSrcEq hrows hv c h
  · exact s_fGate hrows hv c h
  · exact s_fOutAlo hv c h
  · exact s_fOutEq hrows hv c h
  · exact s_fOut hv hn c h
  · exact s_fPad hv hn c h
  · exact s_fPre hv hn c h
  · exact s_fPadRd hv hn c h
  · exact s_fOrd hv hn c h
  · exact s_fUsed hv hn c h
  · exact s_fNot hv hn c h
  · exact s_fNotNot hv hn c h

end sound

section circuit
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.V_meta_70832__k7_aux

def xr (n r : ℕ) : List Bool := List.ofFn fun i : Fin n => r.testBit i

def nm (n j a : ℕ) : ℕ := if a < n + j then a else n + j

def code (n : ℕ) (g : Gate) (j : ℕ) : ℕ × ℕ × ℕ :=
  match g.op, g.inputs with
  | .and, [] => (2, n + j, n + j)
  | .and, [a] => (0, nm n j a, nm n j a)
  | .and, a :: b :: _ => (0, nm n j a, nm n j b)
  | .or, [] => (1, n + j, n + j)
  | .or, [a] => (1, nm n j a, nm n j a)
  | .or, a :: b :: _ => (1, nm n j a, nm n j b)
  | .not, a :: _ => (3, nm n j a, nm n j a)
  | _, _ => (2, n + j, n + j)

def gateAt (C : Circuit) (j : ℕ) : Gate := C.gates.getD j ⟨.and, []⟩

def ofCirc (n s : ℕ) (C : Circuit) : Model where
  op j := (code n (gateAt C j) j).1
  s1 j := (code n (gateAt C j) j).2.1
  s2 j := (code n (gateAt C j) j).2.2
  so := if C.output < n + C.gates.length then C.output else n + s
  w j r := if j < C.gates.length then (C.wires (xr n r)).getD (n + j) false else true

theorem xr_length (n r : ℕ) : (xr n r).length = n := by simp [xr]

theorem xr_getD (n r a : ℕ) (ha : a < n) : (xr n r).getD a false = r.testBit a := by
  simp [xr, List.getD_eq_getElem?_getD, ha]

theorem code_le (n : ℕ) (g : Gate) (j : ℕ) :
    (code n g j).1 < 4 ∧ (code n g j).2.1 ≤ n + j ∧ (code n g j).2.2 ≤ n + j := by
  have h : ∀ a, nm n j a ≤ n + j := fun a => by unfold nm; split_ifs <;> omega
  rcases g with ⟨op, ins⟩
  cases op <;> rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> simp [code, h]

theorem code_not (n : ℕ) (g : Gate) (j : ℕ) (h : (code n g j).1 = 3) :
    (code n g j).2.1 = (code n g j).2.2 := by
  rcases g with ⟨op, ins⟩
  cases op <;> rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> simp_all [code]

theorem code_eval (n : ℕ) (g : Gate) (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hlen : g.inputs.length ≤ 2) (j : ℕ) (S : ℕ → Bool) (hS : S (n + j) = false) :
    g.op.eval (g.inputs.map fun i => S (nm n j i)) =
      gfun (code n g j).1 (S (code n g j).2.1) (S (code n g j).2.2) := by
  rcases g with ⟨op, ins⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  dsimp only at hlen
  rcases hop with rfl | rfl | rfl <;>
    rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;>
    simp_all [code, GateOp.eval, gfun]

theorem wire_gate (C : Circuit) (x : List Bool) (j : ℕ) (hj : j < C.gates.length) :
    (C.wires x).getD (x.length + j) false =
      (gateAt C j).op.eval ((gateAt C j).inputs.map fun i =>
        (wiresFrom (C.gates.take j) x).getD i false) ∧
    ∀ i, (wiresFrom (C.gates.take j) x).getD i false =
      if i < x.length + j then (C.wires x).getD i false else false := by
  have hsplit : C.gates = C.gates.take j ++ (gateAt C j :: C.gates.drop (j + 1)) := by
    rw [gateAt, List.getD_eq_getElem _ _ hj, List.cons_getElem_drop_succ, List.take_append_drop]
  set V := wiresFrom (C.gates.take j) x with hV
  have hVl : V.length = x.length + j := by
    rw [hV, length_wiresFrom, List.length_take]; omega
  set e := (gateAt C j).op.eval ((gateAt C j).inputs.map fun i => V.getD i false)
  have hw : C.wires x = wiresFrom (C.gates.drop (j + 1)) (V ++ [e]) := by
    rw [wires_eq]
    conv_lhs => rw [hsplit]
    rw [wiresFrom_append]; rfl
  have hpre : ∀ i < x.length + j + 1, (C.wires x).getD i false = (V ++ [e]).getD i false := by
    intro i hi
    rw [hw, getD_wiresFrom _ _ _ (by simp [hVl]; omega)]
  refine ⟨?_, ?_⟩
  · rw [hpre _ (by omega), ← hVl, getD_snoc_eq]
  · intro i
    split_ifs with hi
    · rw [hpre i (by omega), List.getD_append _ _ _ _ (by omega)]
    · exact List.getD_eq_default _ _ (by omega)
  where
    getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by simp

theorem wires_length (C : Circuit) (x : List Bool) :
    (C.wires x).length = x.length + C.gates.length := by
  rw [wires_eq, length_wiresFrom]

theorem ofCirc_sv (n s : ℕ) (C : Circuit) (j r k : ℕ) (hj : k < n + C.gates.length)
    (hk : k < n + j) : (ofCirc n s C).sv n j k r = (C.wires (xr n r)).getD k false := by
  unfold Model.sv
  by_cases h6 : k < n
  · rw [if_pos h6, wires_eq, getD_wiresFrom _ _ _ (by rw [xr_length]; exact h6),
      xr_getD n r k h6]
  · rw [if_neg h6, if_pos hk]
    simp only [ofCirc, show k - n < C.gates.length by omega, if_true]
    congr 1
    omega

theorem valid_ofCirc (n s : ℕ) (g : ℕ → Bool) (R : ℕ → Prop) (C : Circuit) (hC : FanInTwo C)
    (hsz : C.gates.length ≤ s) (hev : ∀ r, R r → C.eval (xr n r) = g r) :
    Valid n s g R (ofCirc n s C) where
  op_lt j _ := (code_le n _ j).1
  not_eq j _ h := code_not n _ j h
  s1_le j _ := (code_le n _ j).2.1
  s2_le j _ := (code_le n _ j).2.2
  so_le := by simp only [ofCirc]; split_ifs <;> omega
  w_eq j hj r _ := by
    by_cases hjl : j < C.gates.length
    · have hmem : gateAt C j ∈ C.gates := by
        rw [gateAt, List.getD_eq_getElem _ _ hjl]; exact List.getElem_mem hjl
      have hg := hC (gateAt C j) hmem
      obtain ⟨h1, h2⟩ := wire_gate C (xr n r) j hjl
      rw [xr_length] at h1 h2
      have hS : ∀ i, (wiresFrom (C.gates.take j) (xr n r)).getD i false =
          (ofCirc n s C).sv n j (nm n j i) r := by
        intro i
        rw [h2 i]
        unfold nm
        split_ifs with hi
        · rw [ofCirc_sv n s C j r i (by omega) hi]
        · simp [Model.sv]
      simp only [hS] at h1
      have hw : (ofCirc n s C).w j r = if j < C.gates.length then
          (C.wires (xr n r)).getD (n + j) false else true := rfl
      rw [hw, if_pos hjl, h1, code_eval n _ hg.1 hg.2 j (fun k => (ofCirc n s C).sv n j k r)
        (by simp [Model.sv])]
      rfl
    · have hga : gateAt C j = ⟨.and, []⟩ := by
        rw [gateAt, List.getD_eq_default _ _ (by omega)]
      simp [ofCirc, hjl, hga, code, gfun]
  out_eq r hr := by
    rw [← hev r hr, Circuit.eval]
    have hso : (ofCirc n s C).so =
        if C.output < n + C.gates.length then C.output else n + s := rfl
    rw [hso]
    split_ifs with ho
    · by_cases h6 : C.output < n
      · simp only [Model.sv, if_pos h6]
        rw [wires_eq, getD_wiresFrom _ _ _ (by rw [xr_length]; exact h6), xr_getD n r _ h6]
      · rw [ofCirc_sv n s C s r _ ho (by omega)]
    · rw [List.getD_eq_default _ _ (by rw [wires_length, xr_length]; omega)]
      simp [Model.sv]

end circuit

def phi (n d k : ℕ) : ℕ := if k < n then k else if k < n + d then k + 1 else k

def rd (n d t j k : ℕ) : ℕ :=
  if k = n + d then (if t = 0 then n + j else if t = 1 then n else phi n d (t - 2)) else phi n d k

def tval (n : ℕ) (M : Model) (d t r : ℕ) : Bool :=
  if t = 0 then false else if t = 1 then true else M.sv n d (t - 2) r

def mv (n s : ℕ) (M : Model) (d t : ℕ) : Model where
  op j := if j = 0 then 2 else if j ≤ d then M.op (j - 1) else M.op j
  s1 j := if j = 0 then n else if j ≤ d then phi n d (M.s1 (j - 1)) else rd n d t j (M.s1 j)
  s2 j := if j = 0 then n else if j ≤ d then phi n d (M.s2 (j - 1)) else rd n d t j (M.s2 j)
  so := rd n d t s M.so
  w j r := if j = 0 then true else if j ≤ d then M.w (j - 1) r else M.w j r

def Model.Read (n s : ℕ) (M : Model) (d : ℕ) : Prop :=
  (∃ j, d < j ∧ j < s ∧ (M.s1 j = n + d ∨ M.s2 j = n + d)) ∨ M.so = n + d

def TgtOk (n d t : ℕ) : Prop := t = 0 ∨ t = 1 ∨ (2 ≤ t ∧ t - 2 < n + d)

section move
variable {n s : ℕ} {g : ℕ → Bool} {R : ℕ → Prop} {M : Model} {d t : ℕ}

theorem sv_shift (hd : d < s) {i k r : ℕ} (hi : i < d) (hk : k ≤ n + i) :
    (mv n s M d t).sv n (i + 1) (phi n d k) r = M.sv n i k r := by
  unfold Model.sv phi
  by_cases h6 : k < n
  · simp [h6]
  · by_cases h7 : k < n + i
    · simp only [if_neg h6, if_pos (show k < n + d by omega), if_neg (show ¬ k + 1 < n by omega),
        if_pos (show k + 1 < n + (i + 1) by omega), if_pos h7, mv,
        if_neg (show ¬ k + 1 - n = 0 by omega), if_pos (show k + 1 - n ≤ d by omega)]
      congr 1 <;> omega
    · simp only [if_neg h6, if_pos (show k < n + d by omega), if_neg (show ¬ k + 1 < n by omega),
        if_neg (show ¬ k + 1 < n + (i + 1) by omega), if_neg h7]

theorem sv_later {j k r : ℕ} (hj : d < j) (hkd : k ≠ n + d) :
    (mv n s M d t).sv n j (phi n d k) r = M.sv n j k r := by
  unfold Model.sv phi
  by_cases h6 : k < n
  · simp [h6]
  · by_cases h7 : k < n + d
    · simp only [if_neg h6, if_pos h7, if_neg (show ¬ k + 1 < n by omega),
        if_pos (show k + 1 < n + j by omega), if_pos (show k < n + j by omega), mv,
        if_neg (show ¬ k + 1 - n = 0 by omega), if_pos (show k + 1 - n ≤ d by omega)]
      congr 1 <;> omega
    · simp only [if_neg h6, if_neg h7]
      by_cases h8 : k < n + j
      · simp only [if_pos h8, mv, if_neg (show ¬ k - n = 0 by omega),
          if_neg (show ¬ k - n ≤ d by omega)]
      · simp only [if_neg h8]

theorem sv_rd (ht : TgtOk n d t) {j k r : ℕ} (hj : d < j)
    (htr : k = n + d → M.w d r = tval n M d t r) :
    (mv n s M d t).sv n j (rd n d t j k) r = M.sv n j k r := by
  unfold rd
  by_cases hkd : k = n + d
  · rw [if_pos hkd]
    have hw := htr hkd
    have hold : M.sv n j k r = M.w d r := by
      unfold Model.sv
      simp only [if_neg (show ¬ k < n by omega), if_pos (show k < n + j by omega)]
      congr 1; omega
    rw [hold, hw]
    unfold tval
    rcases ht with rfl | rfl | ⟨h2, hc⟩
    · simp [Model.sv]
    · simp [Model.sv, mv, show 0 < j by omega]
    · simp only [if_neg (show ¬ t = 0 by omega), if_neg (show ¬ t = 1 by omega)]
      rw [sv_later hj (by omega)]
      unfold Model.sv
      by_cases h6 : t - 2 < n
      · simp [h6]
      · simp only [if_neg h6, if_pos (show t - 2 < n + j by omega), if_pos hc]
  · rw [if_neg hkd]
    exact sv_later hj hkd

theorem valid_mv (hv : Valid n s g R M) (hd : d < s) (ht : TgtOk n d t)
    (htr : M.Read n s d → ∀ r, R r → M.w d r = tval n M d t r) :
    Valid n s g R (mv n s M d t) where
  op_lt j hj := by
    simp only [mv]; split_ifs
    · omega
    · exact hv.op_lt _ (by omega)
    · exact hv.op_lt _ hj
  not_eq j hj h3 := by
    simp only [mv] at h3 ⊢
    by_cases h0 : j = 0
    · rw [if_pos h0] at h3; omega
    · by_cases h1 : j ≤ d
      · simp only [if_neg h0, if_pos h1] at h3 ⊢
        rw [hv.not_eq (j - 1) (by omega) h3]
      · simp only [if_neg h0, if_neg h1] at h3 ⊢
        rw [hv.not_eq j hj h3]
  s1_le j hj := by
    simp only [mv]; split_ifs with h0 h1
    · omega
    · have := hv.s1_le (j - 1) (by omega); unfold phi; split_ifs <;> omega
    · have := hv.s1_le j hj
      unfold rd phi; rcases ht with rfl | rfl | ⟨_, _⟩ <;> split_ifs <;> omega
  s2_le j hj := by
    simp only [mv]; split_ifs with h0 h1
    · omega
    · have := hv.s2_le (j - 1) (by omega); unfold phi; split_ifs <;> omega
    · have := hv.s2_le j hj
      unfold rd phi; rcases ht with rfl | rfl | ⟨_, _⟩ <;> split_ifs <;> omega
  so_le := by
    have := hv.so_le
    simp only [mv]; unfold rd phi; rcases ht with rfl | rfl | ⟨_, _⟩ <;> split_ifs <;> omega
  w_eq j hj r hr := by
    by_cases h0 : j = 0
    · subst h0; simp [mv, gfun]
    · by_cases h1 : j ≤ d
      · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        have e1 := sv_shift (M := M) (t := t) hd (i := i) (r := r) (by omega)
          (hv.s1_le i (by omega))
        have e2 := sv_shift (M := M) (t := t) hd (i := i) (r := r) (by omega)
          (hv.s2_le i (by omega))
        simp only [mv, if_neg h0, if_pos h1, Nat.add_sub_cancel] at e1 e2 ⊢
        rw [e1, e2]
        exact hv.w_eq i (by omega) r hr
      · have e1 := sv_rd (s := s) (M := M) ht (j := j) (k := M.s1 j) (r := r) (by omega)
          (fun h => htr (Or.inl ⟨j, by omega, hj, Or.inl h⟩) r hr)
        have e2 := sv_rd (s := s) (M := M) ht (j := j) (k := M.s2 j) (r := r) (by omega)
          (fun h => htr (Or.inl ⟨j, by omega, hj, Or.inr h⟩) r hr)
        simp only [mv, if_neg h0, if_neg h1] at e1 e2 ⊢
        rw [e1, e2]
        exact hv.w_eq j hj r hr
  out_eq r hr := by
    have e := sv_rd (s := s) (M := M) ht (j := s) (k := M.so) (r := r) hd
      (fun h => htr (Or.inr h) r hr)
    simp only [mv] at e ⊢
    rw [e]
    exact hv.out_eq r hr

theorem pad_mv0 : (mv n s M d t).pad n 0 := by simp [Model.pad, mv]

theorem pad_mv_shift (hv : Valid n s g R M) {i : ℕ} (hi : i < d) (hd : d < s) :
    (mv n s M d t).pad n (i + 1) ↔ M.pad n i := by
  have h1 := hv.s1_le i (by omega)
  have h2 := hv.s2_le i (by omega)
  simp only [Model.pad, mv, if_neg (show ¬ i + 1 = 0 by omega), if_pos (show i + 1 ≤ d by omega),
    Nat.add_sub_cancel]
  unfold phi
  constructor
  · rintro ⟨a, b, c⟩; refine ⟨a, ?_, ?_⟩ <;> split_ifs at b c <;> omega
  · rintro ⟨a, b, c⟩; refine ⟨a, ?_, ?_⟩ <;> split_ifs <;> omega

theorem pad_mv_later {j : ℕ} (hj : d < j) (h : M.pad n j) : (mv n s M d t).pad n j := by
  obtain ⟨a, b, c⟩ := h
  simp only [Model.pad, mv, if_neg (show ¬ j = 0 by omega), if_neg (show ¬ j ≤ d by omega)]
  refine ⟨a, ?_, ?_⟩ <;> unfold rd phi <;> split_ifs <;> omega

end move

def ind (n : ℕ) (M : Model) (j : ℕ) : ℕ := if M.pad n j then 0 else 1

def muf (s : ℕ) (a : ℕ → ℕ) : ℕ := ∑ j ∈ Finset.range s, (s - j) * a j

def ssum (s : ℕ) (M : Model) : ℕ := ∑ j ∈ Finset.range s, M.s1 j

def meas (n s : ℕ) (M : Model) : ℕ := (s * (n + s) + 1) * muf s (ind n M) + ssum s M

theorem muf_lt (s : ℕ) (a b : ℕ → ℕ) (d : ℕ) (hd : d < s) (hb0 : b 0 = 0)
    (hsh : ∀ i < d, b (i + 1) = a i) (hle : ∀ j, d < j → j < s → b j ≤ a j)
    (hpos : 0 < a d ∨ ∃ i < d, 0 < a i) : muf s b < muf s a := by
  have base : ∑ j ∈ Finset.range (d + 1), (s - j) * b j <
      ∑ j ∈ Finset.range (d + 1), (s - j) * a j := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ, hb0, Nat.mul_zero, Nat.add_zero]
    have e1 : ∑ i ∈ Finset.range d, (s - (i + 1)) * b (i + 1) =
        ∑ i ∈ Finset.range d, (s - (i + 1)) * a i :=
      Finset.sum_congr rfl fun i hi => by rw [hsh i (Finset.mem_range.1 hi)]
    have e2 : ∑ i ∈ Finset.range d, (s - i) * a i =
        ∑ i ∈ Finset.range d, (s - (i + 1)) * a i + ∑ i ∈ Finset.range d, a i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have := Finset.mem_range.1 hi
      rw [show s - i = (s - (i + 1)) + 1 by omega, Nat.add_mul, Nat.one_mul]
    rw [e1, e2]
    have : 0 < ∑ i ∈ Finset.range d, a i + (s - d) * a d := by
      rcases hpos with h | ⟨i, hi, h⟩
      · have : 0 < (s - d) * a d := Nat.mul_pos (by omega) h
        omega
      · have := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.2 hi)
        omega
    omega
  have step : ∀ m, d + 1 ≤ m → m ≤ s → ∑ j ∈ Finset.range m, (s - j) * b j <
      ∑ j ∈ Finset.range m, (s - j) * a j := by
    intro m hm hms
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases h : m + 1 = d + 1
      · rw [h]; exact base
      · rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have := ih (by omega) (by omega)
        have : (s - m) * b m ≤ (s - m) * a m :=
          Nat.mul_le_mul_left _ (hle m (by omega) (by omega))
        omega
  exact step s (by omega) le_rfl

theorem ssum_le {n s : ℕ} {g : ℕ → Bool} {R : ℕ → Prop} {M : Model} (hv : Valid n s g R M) :
    ssum s M ≤ s * (n + s) := by
  calc ssum s M ≤ ∑ j ∈ Finset.range s, (n + s) :=
        Finset.sum_le_sum fun j hj => by
          have := hv.s1_le j (Finset.mem_range.1 hj); have := Finset.mem_range.1 hj; omega
    _ = s * (n + s) := by simp

theorem meas_mv {n s : ℕ} {g : ℕ → Bool} {R : ℕ → Prop} {M : Model} {d t : ℕ}
    (hv : Valid n s g R M) (hv' : Valid n s g R (mv n s M d t)) (hd : d < s)
    (hpos : ¬ M.pad n d ∨ ∃ i < d, ¬ M.pad n i) : meas n s (mv n s M d t) < meas n s M := by
  have hlt : muf s (ind n (mv n s M d t)) < muf s (ind n M) := by
    apply muf_lt s (ind n M) (ind n (mv n s M d t)) d hd
    · simp [ind, pad_mv0]
    · intro i hi; simp only [ind, pad_mv_shift hv hi hd]
    · intro j hj _
      unfold ind
      by_cases h1 : (mv n s M d t).pad n j
      · simp [h1]
      · have h2 : ¬ M.pad n j := fun h => h1 (pad_mv_later hj h)
        simp [h1, h2]
    · rcases hpos with h | ⟨i, hi, h⟩
      · left; simp [ind, h]
      · right; exact ⟨i, hi, by simp [ind, h]⟩
  have b1 := ssum_le hv'
  unfold meas
  have : (s * (n + s) + 1) * muf s (ind n (mv n s M d t)) + (s * (n + s) + 1) ≤
      (s * (n + s) + 1) * muf s (ind n M) := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hlt
  omega

def sw (M : Model) (j : ℕ) : Model :=
  { M with s1 := fun i => if i = j then M.s2 j else M.s1 i,
           s2 := fun i => if i = j then M.s1 j else M.s2 i }

theorem valid_sw {n s : ℕ} {g : ℕ → Bool} {R : ℕ → Prop} {M : Model} (hv : Valid n s g R M)
    (j : ℕ) : Valid n s g R (sw M j) where
  op_lt := hv.op_lt
  not_eq i hi h3 := by
    have := hv.not_eq i hi h3
    simp only [sw]; split_ifs with h
    · subst h; exact this.symm
    · exact this
  s1_le i hi := by
    simp only [sw]; split_ifs with h
    · subst h; exact hv.s2_le i hi
    · exact hv.s1_le i hi
  s2_le i hi := by
    simp only [sw]; split_ifs with h
    · subst h; exact hv.s1_le i hi
    · exact hv.s2_le i hi
  so_le := hv.so_le
  w_eq i hi r hr := by
    have := hv.w_eq i hi r hr
    have hsv : ∀ k, (sw M j).sv n i k r = M.sv n i k r := fun k => rfl
    simp only [hsv]
    simp only [sw]
    split_ifs with h1
    · subst h1
      by_cases h3 : M.op i = 3
      · rw [this, hv.not_eq i hi h3]
      · rw [this]; unfold gfun
        simp only [if_neg h3]
        split_ifs <;> simp [Bool.and_comm, Bool.or_comm]
    · exact this
  out_eq r hr := hv.out_eq r hr

theorem pad_sw {n : ℕ} {M : Model} {j : ℕ} (i : ℕ) : (sw M j).pad n i ↔ M.pad n i := by
  simp only [Model.pad, sw]
  split_ifs with h
  · subst h; constructor <;> rintro ⟨a, b, c⟩ <;> exact ⟨a, c, b⟩
  · rfl

theorem meas_sw {n s : ℕ} {M : Model} {j : ℕ} (hj : j < s) (hlt : M.s2 j < M.s1 j) :
    meas n s (sw M j) < meas n s M := by
  have hind : ind n (sw M j) = ind n M := by funext i; simp [ind, pad_sw]
  unfold meas
  rw [hind]
  have : ssum s (sw M j) < ssum s M := by
    apply Finset.sum_lt_sum
    · intro i _
      simp only [sw]; split_ifs with h
      · subst h; omega
      · exact le_rfl
    · exact ⟨j, Finset.mem_range.2 hj, by simp [sw, hlt]⟩
  omega

section triv
variable {n s : ℕ} {g : ℕ → Bool} {R : ℕ → Prop} {M : Model} (hv : Valid n s g R M) {j : ℕ}
  (hj : j < s)
include hv hj

theorem copy_tgt {k : ℕ} (hk : k ≤ n + j) (hw : ∀ r, R r → M.w j r = M.sv n j k r) :
    ∃ t, TgtOk n j t ∧ ∀ r, R r → M.w j r = tval n M j t r := by
  by_cases hk' : k < n + j
  · refine ⟨k + 2, Or.inr (Or.inr ⟨by omega, by omega⟩), fun r hr => ?_⟩
    rw [hw r hr]; simp [tval]
  · refine ⟨0, Or.inl rfl, fun r hr => ?_⟩
    rw [hw r hr]; simp [tval, Model.sv, show ¬ k < n by omega, hk']

omit hv hj in
theorem const_tgt (c : Bool) (hw : ∀ r, R r → M.w j r = c) :
    ∃ t, TgtOk n j t ∧ ∀ r, R r → M.w j r = tval n M j t r := by
  cases c
  · exact ⟨0, Or.inl rfl, fun r hr => by rw [hw r hr]; simp [tval]⟩
  · exact ⟨1, Or.inr (Or.inl rfl), fun r hr => by rw [hw r hr]; simp [tval]⟩

theorem op2_triv (h2 : M.op j = 2) :
    ∃ t, TgtOk n j t ∧ ∀ r, R r → M.w j r = tval n M j t r :=
  const_tgt true fun r hr => by rw [hv.w_eq j hj r hr, h2]; simp [gfun]

theorem false_src
    (h : (∀ r, R r → M.sv n j (M.s1 j) r = false) ∨ (∀ r, R r → M.sv n j (M.s2 j) r = false)) :
    ∃ t, TgtOk n j t ∧ ∀ r, R r → M.w j r = tval n M j t r := by
  have hop := hv.op_lt j hj
  have hw := hv.w_eq j hj
  by_cases h0 : M.op j = 0
  · refine const_tgt false fun r hr => ?_
    rw [hw r hr, h0]
    rcases h with h | h <;> simp [gfun, h r hr]
  · by_cases h1 : M.op j = 1
    · rcases h with h | h
      · exact copy_tgt hv hj (hv.s2_le j hj) fun r hr => by rw [hw r hr, h1]; simp [gfun, h r hr]
      · exact copy_tgt hv hj (hv.s1_le j hj) fun r hr => by rw [hw r hr, h1]; simp [gfun, h r hr]
    · by_cases h3 : M.op j = 3
      · have he := hv.not_eq j hj h3
        refine const_tgt true fun r hr => ?_
        rw [hw r hr, h3]
        rcases h with h | h
        · simp [gfun, h r hr]
        · rw [he]; simp [gfun, h r hr]
      · exact op2_triv hv hj (by omega)

theorem true_src
    (h : (∀ r, R r → M.sv n j (M.s1 j) r = true) ∨ (∀ r, R r → M.sv n j (M.s2 j) r = true)) :
    ∃ t, TgtOk n j t ∧ ∀ r, R r → M.w j r = tval n M j t r := by
  have hop := hv.op_lt j hj
  have hw := hv.w_eq j hj
  by_cases h0 : M.op j = 0
  · rcases h with h | h
    · exact copy_tgt hv hj (hv.s2_le j hj) fun r hr => by rw [hw r hr, h0]; simp [gfun, h r hr]
    · exact copy_tgt hv hj (hv.s1_le j hj) fun r hr => by rw [hw r hr, h0]; simp [gfun, h r hr]
  · by_cases h1 : M.op j = 1
    · refine const_tgt true fun r hr => ?_
      rw [hw r hr, h1]
      rcases h with h | h <;> simp [gfun, h r hr]
    · by_cases h3 : M.op j = 3
      · have he := hv.not_eq j hj h3
        refine const_tgt false fun r hr => ?_
        rw [hw r hr, h3]
        rcases h with h | h
        · simp [gfun, h r hr]
        · rw [he]; simp [gfun, h r hr]
      · exact op2_triv hv hj (by omega)

theorem notnot_triv {i : ℕ} (hi : i < j) (h3 : M.op j = 3) (hi3 : M.op i = 3)
    (he : M.s1 j = n + i) : ∃ t, TgtOk n j t ∧ ∀ r, R r → M.w j r = tval n M j t r := by
  have hle := hv.s1_le i (by omega)
  refine copy_tgt hv hj (k := if M.s1 i < n + i then M.s1 i else n + j) (by split_ifs <;> omega)
    fun r hr => ?_
  have e1 : M.sv n j (n + i) r = M.w i r := by
    unfold Model.sv
    simp only [if_neg (show ¬ n + i < n by omega), if_pos (show n + i < n + j by omega),
      show n + i - n = i by omega]
  rw [hv.w_eq j hj r hr, h3, he, e1, hv.w_eq i (by omega) r hr, hi3]
  simp only [gfun, show ¬ (3 : ℕ) = 0 by omega, show ¬ (3 : ℕ) = 1 by omega, if_true, if_false,
    Bool.not_not]
  unfold Model.sv
  by_cases h6 : M.s1 i < n + i
  · simp only [if_pos h6]
    by_cases h7 : M.s1 i < n
    · simp [h7]
    · simp only [if_neg h7, if_pos (show M.s1 i < n + j by omega)]
  · simp only [if_neg h6, if_neg (show ¬ M.s1 i < n by omega), if_neg (show ¬ n + j < n by omega),
      if_neg (show ¬ n + j < n + j by omega)]

theorem same_src (h3 : M.op j ≠ 3) (he : M.s1 j = M.s2 j) :
    ∃ t, TgtOk n j t ∧ ∀ r, R r → M.w j r = tval n M j t r := by
  have := hv.op_lt j hj
  by_cases h2 : M.op j = 2
  · exact op2_triv hv hj h2
  refine copy_tgt hv hj (hv.s1_le j hj) fun r hr => ?_
  rw [hv.w_eq j hj r hr, ← he]
  unfold gfun
  simp only [if_neg h3]
  split_ifs <;> first | omega | cases M.sv n j (M.s1 j) r <;> rfl

end triv

theorem pad_w {n s : ℕ} {g : ℕ → Bool} {R : ℕ → Prop} {M : Model} (hv : Valid n s g R M)
    {i : ℕ} (hi : i < s) (hp : M.pad n i) {r : ℕ} (hr : R r) : M.w i r = true := by
  rw [hv.w_eq i hi r hr, hp.1]
  simp [gfun]

theorem exists_nf {n s : ℕ} {g : ℕ → Bool} {R : ℕ → Prop} (h : ∃ M, Valid n s g R M) :
    ∃ M, Valid n s g R M ∧ NF n s M := by
  classical
  have hex : ∃ m, ∃ M, Valid n s g R M ∧ meas n s M = m := by
    obtain ⟨M, h1⟩ := h
    exact ⟨_, M, h1, rfl⟩
  obtain ⟨M, hv, hm⟩ := Nat.find_spec hex
  have hmin : ∀ M', Valid n s g R M' → meas n s M' < meas n s M → False := by
    intro M' h1 h3
    exact Nat.find_min hex (hm ▸ h3) ⟨M', h1, rfl⟩
  have hmv : ∀ d t, d < s → TgtOk n d t →
      (M.Read n s d → ∀ r, R r → M.w d r = tval n M d t r) →
      (¬ M.pad n d ∨ ∃ i < d, ¬ M.pad n i) → False := by
    intro d t hd ht htr hpos
    have hv' := valid_mv hv hd ht htr
    exact hmin _ hv' (meas_mv hv hv' hd hpos)
  have htriv : ∀ d < s, ¬ M.pad n d →
      (∃ t, TgtOk n d t ∧ ∀ r, R r → M.w d r = tval n M d t r) → False := by
    intro d hd hnp ⟨t, ht, hw⟩
    exact hmv d t hd ht (fun _ => hw) (Or.inl hnp)
  have padOp : ∀ j < s, M.op j = 2 → M.pad n j := by
    intro j hj h2
    by_contra hnp
    exact htriv j hj hnp (op2_triv hv hj h2)
  have noF : ∀ j < s, ¬ M.pad n j → M.s1 j ≠ n + j ∧ M.s2 j ≠ n + j := by
    intro j hj hnp
    by_contra hc
    have hF : M.s1 j = n + j ∨ M.s2 j = n + j := by tauto
    refine htriv j hj hnp (false_src hv hj ?_)
    rcases hF with h | h
    · exact Or.inl fun r _ => by rw [h]; simp [Model.sv]
    · exact Or.inr fun r _ => by rw [h]; simp [Model.sv]
  have padRd : ∀ j < s, ∀ i < j, M.pad n i → M.s1 j ≠ n + i ∧ M.s2 j ≠ n + i := by
    intro j hj i hi hpi
    by_contra hc
    have hT : M.s1 j = n + i ∨ M.s2 j = n + i := by tauto
    have hnp : ¬ M.pad n j := fun hp' => by
      rcases hT with h | h
      · have := hp'.2.1; omega
      · have := hp'.2.2; omega
    have e : ∀ r, R r → M.sv n j (n + i) r = true := by
      intro r hr
      unfold Model.sv
      simp only [if_neg (show ¬ n + i < n by omega), if_pos (show n + i < n + j by omega),
        show n + i - n = i by omega]
      exact pad_w hv (by omega) hpi hr
    refine htriv j hj hnp (true_src hv hj ?_)
    rcases hT with h | h
    · exact Or.inl fun r hr => by rw [h]; exact e r hr
    · exact Or.inr fun r hr => by rw [h]; exact e r hr
  have notNot : ∀ j < s, ∀ i < j, M.op j = 3 → M.op i = 3 → M.s1 j ≠ n + i := by
    intro j hj i hi h3 hi3 he
    exact htriv j hj (fun hp => by have := hp.1; omega) (notnot_triv hv hj hi h3 hi3 he)
  have ord : ∀ j < s, ¬ M.pad n j → M.s1 j < M.s2 j ∨ (M.op j = 3 ∧ M.s1 j = M.s2 j) := by
    intro j hj hnp
    by_contra hc
    by_cases he : M.s1 j = M.s2 j
    · exact htriv j hj hnp (same_src hv hj (fun h3 => hc (Or.inr ⟨h3, he⟩)) he)
    · exact hmin _ (valid_sw hv j) (meas_sw hj (by omega))
  have pre : ∀ j, j + 1 < s → M.pad n (j + 1) → M.pad n j := by
    intro j hj hp1
    by_contra hnp
    exact hmv (j + 1) 1 hj (Or.inr (Or.inl rfl))
      (fun _ r hr => by rw [pad_w hv hj hp1 hr]; simp [tval]) (Or.inr ⟨j, by omega, hnp⟩)
  have rd : ∀ j < s, ¬ M.pad n j → M.Read n s j := by
    intro j hj hnp
    by_contra hc
    exact hmv j 0 hj (Or.inl rfl) (fun h => absurd h hc) (Or.inl hnp)
  refine ⟨M, hv, {
    pre := pre
    padOp := padOp
    noF := noF
    noPadRd := padRd
    ord := ord
    notNot := notNot
    used := ?_
    out := ?_ }⟩
  · intro j hj hnp
    rcases rd j (by omega) hnp with h | h
    · exact h
    · exfalso
      by_cases hl : M.pad n (s - 1)
      · have hall : ∀ m, m < s → M.pad n (s - 1 - m) := by
          intro m
          induction m with
          | zero => intro _; simpa using hl
          | succ m ih =>
            intro hm
            have := pre (s - 1 - (m + 1)) (by omega)
              (by rw [show s - 1 - (m + 1) + 1 = s - 1 - m by omega]; exact ih (by omega))
            exact this
        exact hnp (by have := hall (s - 1 - j) (by omega); rwa [show s - 1 - (s - 1 - j) = j by omega] at this)
      · rcases rd (s - 1) (by omega) hl with ⟨i, hi1, hi2, _⟩ | h'
        · omega
        · omega
  · intro hs
    by_cases h6 : M.pad n (s - 1)
    · exact Or.inr h6
    · rcases rd (s - 1) (by omega) h6 with ⟨j, hj1, hj2, _⟩ | h
      · omega
      · left; omega

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in

theorem link (n s : ℕ) (f : (Fin n → Bool) → Bool) (rows : List ℕ)
    (hrows : ∀ r ∈ rows, r < 2 ^ n) (C : Circuit) (hC : FanInTwo C) (hsz : C.size ≤ s)
    (hev : ∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x) :
    FormulaSat (enc n s (rowFun n f) rows) := by
  have hv := valid_ofCirc n s (rowFun n f) (· ∈ rows) C hC hsz (fun r _ => hev _)
  obtain ⟨M, hM, hnf⟩ := exists_nf ⟨_, hv⟩
  exact ⟨val n s M, enc_sat hrows hM hnf⟩

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in

theorem lower_of_unsat (n s : ℕ) (f : (Fin n → Bool) → Bool) (rows : List ℕ)
    (hrows : ∀ r ∈ rows, r < 2 ^ n) (hU : ¬ FormulaSat (enc n s (rowFun n f) rows)) :
    ∀ C : Circuit, FanInTwo C → (∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x) →
      s + 1 ≤ C.size := by
  intro C hC hev
  by_contra h
  exact hU (link n s f rows hrows C hC (by omega) hev)

theorem sat_of_check (a : ℕ → Bool) (F : List (List ℕ))
    (h : F.all (fun c => c.any fun l => litVal a l) = true) : FormulaSat F := by
  refine ⟨a, fun c hc => ?_⟩
  have := List.all_eq_true.1 h c hc
  obtain ⟨l, hl, hv⟩ := List.any_eq_true.1 this
  exact ⟨l, hl, hv⟩

end PEqualNP.Outside.V_meta_70832__k7_aux.LRAT.LinkN



namespace PEqualNP.Outside.V_meta_70832__k7_aux.LRAT.LinkN

open PEqualNP.Outside.V_meta_70832__k7_aux.LRAT

def lexWord (B : ℕ) (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => lexWord B a m * B + a m

theorem lexWord_lt {B : ℕ} {a : ℕ → ℕ} : ∀ m, (∀ i < m, a i < B) → lexWord B a m < B ^ m
  | 0, _ => by simp [lexWord]
  | m + 1, h => by
    have ih := lexWord_lt m (fun i hi => h i (by omega))
    have hm := h m (by omega)
    have h2 : (lexWord B a m + 1) * B ≤ B ^ m * B := Nat.mul_le_mul_right _ ih
    rw [Nat.add_mul, Nat.one_mul] at h2
    simp only [lexWord, pow_succ]
    omega

theorem lexWord_congr {B : ℕ} {a b : ℕ → ℕ} :
    ∀ m, (∀ i < m, a i = b i) → lexWord B a m = lexWord B b m
  | 0, _ => rfl
  | m + 1, h => by
    simp only [lexWord, lexWord_congr m (fun i hi => h i (by omega)), h m (by omega)]

theorem lexWord_lt_of {B : ℕ} {a b : ℕ → ℕ} {j : ℕ} (hab : ∀ i < j, a i = b i) (hj : b j < a j) :
    ∀ m, j < m → (∀ i < m, b i < B) → lexWord B b m < lexWord B a m
  | 0, h, _ => by omega
  | m + 1, hjm, hb => by
    by_cases h : m = j
    · subst h
      simp only [lexWord, lexWord_congr m hab]
      omega
    · have ih := lexWord_lt_of hab hj m (by omega) (fun i hi => hb i (by omega))
      have hm := hb m (by omega)
      have h2 : (lexWord B b m + 1) * B ≤ lexWord B a m * B := Nat.mul_le_mul_right _ ih
      rw [Nat.add_mul, Nat.one_mul] at h2
      simp only [lexWord]
      omega

def lexKey (n s : ℕ) (M : Model) (j : ℕ) : ℕ := M.s1 j * (4 * (n + s + 1)) + M.s2 j * 4 + M.op j

def lexB (n s : ℕ) : ℕ := 4 * (n + s + 1) * (n + s + 1)

theorem lex3 (K x1 y1 z1 x2 y2 z2 : ℕ) (hy : y1 * 4 + z1 < K) (hz : z1 < 4)
    (h : x1 < x2 ∨ (x1 = x2 ∧ (y1 < y2 ∨ (y1 = y2 ∧ z1 < z2)))) :
    x1 * K + y1 * 4 + z1 < x2 * K + y2 * 4 + z2 := by
  rcases h with h | ⟨rfl, h | ⟨rfl, h⟩⟩
  · have : (x1 + 1) * K ≤ x2 * K := Nat.mul_le_mul_right _ h
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  · omega
  · omega

section keys
variable {n s : ℕ} {g : ℕ → Bool} {R : ℕ → Prop} {M : Model}

theorem lexKey_lt (hv : Valid n s g R M) {j : ℕ} (hj : j < s) : lexKey n s M j < lexB n s := by
  have h1 := hv.s1_le j hj
  have h2 := hv.s2_le j hj
  have h3 := hv.op_lt j hj
  have : M.s1 j * (4 * (n + s + 1)) ≤ (n + s) * (4 * (n + s + 1)) :=
    Nat.mul_le_mul_right _ (by omega)
  have e : (n + s) * (4 * (n + s + 1)) + 4 * (n + s + 1) = 4 * (n + s + 1) * (n + s + 1) := by
    ring
  unfold lexKey lexB
  omega

def meas2 (n s : ℕ) (M : Model) : ℕ :=
  lexB n s ^ s * muf s (ind n M) + lexWord (lexB n s) (lexKey n s M) s

theorem lexWord_lt_pow (hv : Valid n s g R M) :
    lexWord (lexB n s) (lexKey n s M) s < lexB n s ^ s :=
  lexWord_lt s fun _ hi => lexKey_lt hv hi

end keys

theorem meas2_mv {n s : ℕ} {g : ℕ → Bool} {R : ℕ → Prop} {M : Model} {d t : ℕ}
    (hv : Valid n s g R M) (hv' : Valid n s g R (mv n s M d t)) (hd : d < s)
    (hpos : ¬ M.pad n d ∨ ∃ i < d, ¬ M.pad n i) : meas2 n s (mv n s M d t) < meas2 n s M := by
  have hlt : muf s (ind n (mv n s M d t)) < muf s (ind n M) := by
    apply muf_lt s (ind n M) (ind n (mv n s M d t)) d hd
    · simp [ind, pad_mv0]
    · intro i hi; simp only [ind, pad_mv_shift hv hi hd]
    · intro j hj _
      unfold ind
      by_cases h1 : (mv n s M d t).pad n j
      · simp [h1]
      · have h2 : ¬ M.pad n j := fun h => h1 (pad_mv_later hj h)
        simp [h1, h2]
    · rcases hpos with h | ⟨i, hi, h⟩
      · left; simp [ind, h]
      · right; exact ⟨i, hi, by simp [ind, h]⟩
  have b1 := lexWord_lt_pow hv'
  have : lexB n s ^ s * muf s (ind n (mv n s M d t)) + lexB n s ^ s ≤
      lexB n s ^ s * muf s (ind n M) := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hlt
  unfold meas2
  omega

theorem meas2_sw {n s : ℕ} {g : ℕ → Bool} {R : ℕ → Prop} {M : Model} {j : ℕ}
    (hv : Valid n s g R M) (hj : j < s) (hlt : M.s2 j < M.s1 j) :
    meas2 n s (sw M j) < meas2 n s M := by
  have hind : ind n (sw M j) = ind n M := by funext i; simp [ind, pad_sw]
  unfold meas2
  rw [hind]
  have hk : lexKey n s (sw M j) j < lexKey n s M j := by
    have h1 := hv.s1_le j hj
    have : (M.s2 j + 1) * (4 * (n + s + 1)) ≤ M.s1 j * (4 * (n + s + 1)) :=
      Nat.mul_le_mul_right _ hlt
    rw [Nat.add_mul, Nat.one_mul] at this
    simp only [lexKey, sw, if_pos rfl, ↓reduceIte]
    omega
  have := lexWord_lt_of (B := lexB n s) (a := lexKey n s M) (b := lexKey n s (sw M j)) (j := j)
    (fun i hi => by simp [lexKey, sw, show i ≠ j by omega]) hk s hj
    (fun i hi => lexKey_lt (valid_sw hv j) hi)
  omega

def tsw (n j k : ℕ) : ℕ := if k = n + j then n + j + 1 else if k = n + j + 1 then n + j else k

def xsw (n : ℕ) (M : Model) (j : ℕ) : Model where
  op i := if i = j then M.op (j + 1) else if i = j + 1 then M.op j else M.op i
  s1 i := if i = j then M.s1 (j + 1) else if i = j + 1 then M.s1 j
    else if j + 1 < i then tsw n j (M.s1 i) else M.s1 i
  s2 i := if i = j then M.s2 (j + 1) else if i = j + 1 then M.s2 j
    else if j + 1 < i then tsw n j (M.s2 i) else M.s2 i
  so := tsw n j M.so
  w i r := if i = j then M.w (j + 1) r else if i = j + 1 then M.w j r else M.w i r

section xsw
variable {n s : ℕ} {g : ℕ → Bool} {R : ℕ → Prop} {M : Model} {j : ℕ}

theorem sv_xsw_low {i i' k r : ℕ} (hk : k < n + j) (hi : j ≤ i) (hi' : j ≤ i') :
    (xsw n M j).sv n i k r = M.sv n i' k r := by
  unfold Model.sv
  by_cases h6 : k < n
  · simp [h6]
  · simp only [if_neg h6, if_pos (show k < n + i by omega), if_pos (show k < n + i' by omega),
      xsw, if_neg (show k - n ≠ j by omega), if_neg (show k - n ≠ j + 1 by omega)]

theorem sv_xsw_early {i k r : ℕ} (hi : i < j) : (xsw n M j).sv n i k r = M.sv n i k r := by
  unfold Model.sv
  by_cases h6 : k < n
  · simp [h6]
  · by_cases h7 : k < n + i
    · simp only [if_neg h6, if_pos h7, xsw, if_neg (show k - n ≠ j by omega),
        if_neg (show k - n ≠ j + 1 by omega)]
    · simp only [if_neg h6, if_neg h7]

theorem sv_xsw_late {i k r : ℕ} (hi : j + 1 < i) :
    (xsw n M j).sv n i (tsw n j k) r = M.sv n i k r := by
  unfold tsw
  by_cases h1 : k = n + j
  · subst h1
    simp only [if_pos rfl, ↓reduceIte]
    unfold Model.sv
    simp only [if_neg (show ¬ n + j + 1 < n by omega), if_pos (show n + j + 1 < n + i by omega),
      if_neg (show ¬ n + j < n by omega), if_pos (show n + j < n + i by omega), xsw,
      show n + j + 1 - n = j + 1 by omega, show n + j - n = j by omega,
      if_neg (show j + 1 ≠ j by omega), if_pos rfl, ↓reduceIte]
  · by_cases h2 : k = n + j + 1
    · subst h2
      simp only [if_neg h1, if_pos rfl, ↓reduceIte]
      unfold Model.sv
      simp only [if_neg (show ¬ n + j + 1 < n by omega), if_pos (show n + j + 1 < n + i by omega),
        if_neg (show ¬ n + j < n by omega), if_pos (show n + j < n + i by omega), xsw,
        show n + j + 1 - n = j + 1 by omega, show n + j - n = j by omega, if_pos rfl, ↓reduceIte]
    · simp only [if_neg h1, if_neg h2]
      unfold Model.sv
      by_cases h6 : k < n
      · simp [h6]
      · by_cases h7 : k < n + i
        · simp only [if_neg h6, if_pos h7, xsw, if_neg (show k - n ≠ j by omega),
            if_neg (show k - n ≠ j + 1 by omega)]
        · simp only [if_neg h6, if_neg h7]

theorem tsw_le {i k : ℕ} (hi : j + 1 ≤ i) (hk : k ≤ n + i) : tsw n j k ≤ n + i := by
  unfold tsw; split_ifs <;> omega

theorem tsw_eq_iff {i k : ℕ} (hi : j + 1 < i) : tsw n j k = n + i ↔ k = n + i := by
  unfold tsw; split_ifs <;> omega

variable (hv : Valid n s g R M) (hj : j + 1 < s) (h1 : M.s1 j < n + j) (h2 : M.s2 j < n + j)
  (h3 : M.s1 (j + 1) < n + j) (h4 : M.s2 (j + 1) < n + j)
include hv hj h1 h2 h3 h4

theorem valid_xsw : Valid n s g R (xsw n M j) where
  op_lt i hi := by
    simp only [xsw]; split_ifs
    · exact hv.op_lt _ hj
    · exact hv.op_lt _ (by omega)
    · exact hv.op_lt _ hi
  not_eq i hi h := by
    simp only [xsw] at h ⊢
    split_ifs at h ⊢ with a b c
    · exact hv.not_eq _ hj h
    · exact hv.not_eq _ (by omega) h
    · rw [hv.not_eq i hi h]
    · exact hv.not_eq i hi h
  s1_le i hi := by
    simp only [xsw]; split_ifs with a b c
    · omega
    · omega
    · exact tsw_le (by omega) (hv.s1_le i hi)
    · exact hv.s1_le i hi
  s2_le i hi := by
    simp only [xsw]; split_ifs with a b c
    · omega
    · omega
    · exact tsw_le (by omega) (hv.s2_le i hi)
    · exact hv.s2_le i hi
  so_le := tsw_le (by omega) hv.so_le
  w_eq i hi r hr := by
    by_cases a : i = j
    · subst a
      have e1 : (xsw n M i).s1 i = M.s1 (i + 1) := by simp [xsw]
      have e2 : (xsw n M i).s2 i = M.s2 (i + 1) := by simp [xsw]
      have e3 : (xsw n M i).op i = M.op (i + 1) := by simp [xsw]
      have e4 : (xsw n M i).w i r = M.w (i + 1) r := by simp [xsw]
      rw [e1, e2, e3, e4, sv_xsw_low h3 le_rfl (Nat.le_succ i),
        sv_xsw_low h4 le_rfl (Nat.le_succ i)]
      exact hv.w_eq (i + 1) hj r hr
    · by_cases b : i = j + 1
      · subst b
        have e1 : (xsw n M j).s1 (j + 1) = M.s1 j := by simp [xsw]
        have e2 : (xsw n M j).s2 (j + 1) = M.s2 j := by simp [xsw]
        have e3 : (xsw n M j).op (j + 1) = M.op j := by simp [xsw]
        have e4 : (xsw n M j).w (j + 1) r = M.w j r := by simp [xsw]
        rw [e1, e2, e3, e4, sv_xsw_low h1 (Nat.le_succ j) le_rfl,
          sv_xsw_low h2 (Nat.le_succ j) le_rfl]
        exact hv.w_eq j (by omega) r hr
      · by_cases c : j + 1 < i
        · have e1 : (xsw n M j).s1 i = tsw n j (M.s1 i) := by simp [xsw, a, b, c]
          have e2 : (xsw n M j).s2 i = tsw n j (M.s2 i) := by simp [xsw, a, b, c]
          have e3 : (xsw n M j).op i = M.op i := by simp [xsw, a, b]
          have e4 : (xsw n M j).w i r = M.w i r := by simp [xsw, a, b]
          rw [e1, e2, e3, e4, sv_xsw_late c, sv_xsw_late c]
          exact hv.w_eq i hi r hr
        · have e1 : (xsw n M j).s1 i = M.s1 i := by simp [xsw, a, b, c]
          have e2 : (xsw n M j).s2 i = M.s2 i := by simp [xsw, a, b, c]
          have e3 : (xsw n M j).op i = M.op i := by simp [xsw, a, b]
          have e4 : (xsw n M j).w i r = M.w i r := by simp [xsw, a, b]
          rw [e1, e2, e3, e4, sv_xsw_early (by omega), sv_xsw_early (by omega)]
          exact hv.w_eq i hi r hr
  out_eq r hr := by
    have e : (xsw n M j).so = tsw n j M.so := rfl
    rw [e, sv_xsw_late hj]
    exact hv.out_eq r hr

omit hv hj in
theorem ind_xsw : ind n (xsw n M j) = ind n M := by
  funext i
  unfold ind
  have hp : (xsw n M j).pad n i ↔ M.pad n i := by
    by_cases a : i = j
    · subst a
      simp only [Model.pad, xsw, if_pos rfl, ↓reduceIte]
      omega
    · by_cases b : i = j + 1
      · subst b
        simp only [Model.pad, xsw, if_neg a, if_pos rfl, ↓reduceIte]
        omega
      · by_cases c : j + 1 < i
        · simp only [Model.pad, xsw, if_neg a, if_neg b, if_pos c, tsw_eq_iff c]
        · simp only [Model.pad, xsw, if_neg a, if_neg b, if_neg c]
  by_cases h : M.pad n i
  · simp [h, hp.2 h]
  · have h' : ¬ (xsw n M j).pad n i := fun h' => h (hp.1 h')
    simp [h, h']

theorem meas2_xsw (hlt : lexKey n s M (j + 1) < lexKey n s M j) :
    meas2 n s (xsw n M j) < meas2 n s M := by
  unfold meas2
  rw [ind_xsw h1 h2 h3 h4]
  have hk : lexKey n s (xsw n M j) j = lexKey n s M (j + 1) := by simp [lexKey, xsw]
  have := lexWord_lt_of (B := lexB n s) (a := lexKey n s M) (b := lexKey n s (xsw n M j))
    (j := j)
    (fun i hi => by
      simp [lexKey, xsw, show i ≠ j by omega, show i ≠ j + 1 by omega,
        show ¬ j + 1 < i by omega])
    (by rw [hk]; exact hlt) s (by omega)
    (fun i hi => lexKey_lt (valid_xsw hv hj h1 h2 h3 h4) hi)
  omega

end xsw

def LexNF (n s : ℕ) (M : Model) : Prop :=
  ∀ j, j + 1 < s → ¬ M.pad n j → M.s1 (j + 1) ≠ n + j → M.s2 (j + 1) ≠ n + j →
    M.s1 j < M.s1 (j + 1) ∨ (M.s1 j = M.s1 (j + 1) ∧ (M.s2 j < M.s2 (j + 1) ∨
      (M.s2 j = M.s2 (j + 1) ∧ M.op j = 0 ∧ M.op (j + 1) = 1)))

theorem nf_of_min2 {n s : ℕ} {g : ℕ → Bool} {R : ℕ → Prop} {M : Model} (hv : Valid n s g R M)
    (hmin : ∀ M', Valid n s g R M' → meas2 n s M' < meas2 n s M → False) : NF n s M := by
  classical
  have hmv : ∀ d t, d < s → TgtOk n d t →
      (M.Read n s d → ∀ r, R r → M.w d r = tval n M d t r) →
      (¬ M.pad n d ∨ ∃ i < d, ¬ M.pad n i) → False := by
    intro d t hd ht htr hpos
    have hv' := valid_mv hv hd ht htr
    exact hmin _ hv' (meas2_mv hv hv' hd hpos)
  have htriv : ∀ d < s, ¬ M.pad n d →
      (∃ t, TgtOk n d t ∧ ∀ r, R r → M.w d r = tval n M d t r) → False := by
    intro d hd hnp ⟨t, ht, hw⟩
    exact hmv d t hd ht (fun _ => hw) (Or.inl hnp)
  have padOp : ∀ j < s, M.op j = 2 → M.pad n j := by
    intro j hj h2
    by_contra hnp
    exact htriv j hj hnp (op2_triv hv hj h2)
  have noF : ∀ j < s, ¬ M.pad n j → M.s1 j ≠ n + j ∧ M.s2 j ≠ n + j := by
    intro j hj hnp
    by_contra hc
    have hF : M.s1 j = n + j ∨ M.s2 j = n + j := by tauto
    refine htriv j hj hnp (false_src hv hj ?_)
    rcases hF with h | h
    · exact Or.inl fun r _ => by rw [h]; simp [Model.sv]
    · exact Or.inr fun r _ => by rw [h]; simp [Model.sv]
  have padRd : ∀ j < s, ∀ i < j, M.pad n i → M.s1 j ≠ n + i ∧ M.s2 j ≠ n + i := by
    intro j hj i hi hpi
    by_contra hc
    have hT : M.s1 j = n + i ∨ M.s2 j = n + i := by tauto
    have hnp : ¬ M.pad n j := fun hp' => by
      rcases hT with h | h
      · have := hp'.2.1; omega
      · have := hp'.2.2; omega
    have e : ∀ r, R r → M.sv n j (n + i) r = true := by
      intro r hr
      unfold Model.sv
      simp only [if_neg (show ¬ n + i < n by omega), if_pos (show n + i < n + j by omega),
        show n + i - n = i by omega]
      exact pad_w hv (by omega) hpi hr
    refine htriv j hj hnp (true_src hv hj ?_)
    rcases hT with h | h
    · exact Or.inl fun r hr => by rw [h]; exact e r hr
    · exact Or.inr fun r hr => by rw [h]; exact e r hr
  have notNot : ∀ j < s, ∀ i < j, M.op j = 3 → M.op i = 3 → M.s1 j ≠ n + i := by
    intro j hj i hi h3 hi3 he
    exact htriv j hj (fun hp => by have := hp.1; omega) (notnot_triv hv hj hi h3 hi3 he)
  have ord : ∀ j < s, ¬ M.pad n j → M.s1 j < M.s2 j ∨ (M.op j = 3 ∧ M.s1 j = M.s2 j) := by
    intro j hj hnp
    by_contra hc
    by_cases he : M.s1 j = M.s2 j
    · exact htriv j hj hnp (same_src hv hj (fun h3 => hc (Or.inr ⟨h3, he⟩)) he)
    · exact hmin _ (valid_sw hv j) (meas2_sw hv hj (by omega))
  have pre : ∀ j, j + 1 < s → M.pad n (j + 1) → M.pad n j := by
    intro j hj hp1
    by_contra hnp
    exact hmv (j + 1) 1 hj (Or.inr (Or.inl rfl))
      (fun _ r hr => by rw [pad_w hv hj hp1 hr]; simp [tval]) (Or.inr ⟨j, by omega, hnp⟩)
  have rd : ∀ j < s, ¬ M.pad n j → M.Read n s j := by
    intro j hj hnp
    by_contra hc
    exact hmv j 0 hj (Or.inl rfl) (fun h => absurd h hc) (Or.inl hnp)
  refine {
    pre := pre
    padOp := padOp
    noF := noF
    noPadRd := padRd
    ord := ord
    notNot := notNot
    used := ?_
    out := ?_ }
  · intro j hj hnp
    rcases rd j (by omega) hnp with h | h
    · exact h
    · exfalso
      by_cases hl : M.pad n (s - 1)
      · have hall : ∀ m, m < s → M.pad n (s - 1 - m) := by
          intro m
          induction m with
          | zero => intro _; simpa using hl
          | succ m ih =>
            intro hm
            have := pre (s - 1 - (m + 1)) (by omega)
              (by rw [show s - 1 - (m + 1) + 1 = s - 1 - m by omega]; exact ih (by omega))
            exact this
        exact hnp (by
          have := hall (s - 1 - j) (by omega)
          rwa [show s - 1 - (s - 1 - j) = j by omega] at this)
      · rcases rd (s - 1) (by omega) hl with ⟨i, hi1, hi2, _⟩ | h'
        · omega
        · omega
  · intro hs
    by_cases h6 : M.pad n (s - 1)
    · exact Or.inr h6
    · rcases rd (s - 1) (by omega) h6 with ⟨j, hj1, hj2, _⟩ | h
      · omega
      · left; omega

theorem lex_of_min2 {n s : ℕ} {g : ℕ → Bool} {R : ℕ → Prop} {M : Model} (hv : Valid n s g R M)
    (hmin : ∀ M', Valid n s g R M' → meas2 n s M' < meas2 n s M → False) : LexNF n s M := by
  have hnf := nf_of_min2 hv hmin
  intro j hj hnp ha hb
  have hnp1 : ¬ M.pad n (j + 1) := fun h => hnp (hnf.pre j hj h)
  have f0 := hnf.noF j (by omega) hnp
  have f1 := hnf.noF (j + 1) hj hnp1
  have l1 := hv.s1_le j (by omega)
  have l2 := hv.s2_le j (by omega)
  have l3 := hv.s1_le (j + 1) hj
  have l4 := hv.s2_le (j + 1) hj
  have h1 : M.s1 j < n + j := by omega
  have h2 : M.s2 j < n + j := by omega
  have h3 : M.s1 (j + 1) < n + j := by omega
  have h4 : M.s2 (j + 1) < n + j := by omega
  have o0 := hv.op_lt j (by omega)
  have o1 := hv.op_lt (j + 1) hj
  have o0' : M.op j ≠ 2 := fun h => hnp (hnf.padOp j (by omega) h)
  have o1' : M.op (j + 1) ≠ 2 := fun h => hnp1 (hnf.padOp (j + 1) hj h)
  
  have hx : lexKey n s M (j + 1) < lexKey n s M j → False := fun hlt =>
    hmin _ (valid_xsw hv hj h1 h2 h3 h4) (meas2_xsw hv hj h1 h2 h3 h4 hlt)
  have hK : ∀ y z : ℕ, y < n + j → z < 4 → y * 4 + z < 4 * (n + s + 1) := by
    intro y z hy hz; omega
  by_contra hc
  rcases lt_trichotomy (M.s1 j) (M.s1 (j + 1)) with e1 | e1 | e1
  · exact hc (Or.inl e1)
  · rcases lt_trichotomy (M.s2 j) (M.s2 (j + 1)) with e2 | e2 | e2
    · exact hc (Or.inr ⟨e1, Or.inl e2⟩)
    · by_cases e3 : M.op j = M.op (j + 1)
      · 
        have hw : ∀ r, R r → M.w (j + 1) r = M.sv n (j + 1) (n + j) r := by
          intro r hr
          have hs : ∀ k, k < n + j → M.sv n (j + 1) k r = M.sv n j k r := by
            intro k hk
            unfold Model.sv
            by_cases h6 : k < n
            · simp [h6]
            · simp only [if_neg h6, if_pos hk, if_pos (show k < n + (j + 1) by omega)]
          rw [hv.w_eq (j + 1) hj r hr, hs _ h3, hs _ h4, ← e1, ← e2, ← e3,
            ← hv.w_eq j (by omega) r hr]
          unfold Model.sv
          simp only [if_neg (show ¬ n + j < n by omega), if_pos (show n + j < n + (j + 1) by omega),
            show n + j - n = j by omega]
        obtain ⟨t, ht, htw⟩ := copy_tgt hv hj (k := n + j) (by omega) hw
        have hv' := valid_mv hv hj ht (fun _ => htw)
        exact hmin _ hv' (meas2_mv hv hv' hj (Or.inl hnp1))
      · have q0 := hnf.ord j (by omega) hnp
        have q1 := hnf.ord (j + 1) hj hnp1
        have n0 := hv.not_eq j (by omega)
        have n1 := hv.not_eq (j + 1) hj
        have : M.op j = 0 ∧ M.op (j + 1) = 1 ∨ M.op (j + 1) < M.op j := by omega
        rcases this with h | h
        · exact hc (Or.inr ⟨e1, Or.inr ⟨e2, h⟩⟩)
        · apply hx
          unfold lexKey
          exact lex3 _ _ _ _ _ _ _ (hK _ _ h4 o1) o1 (Or.inr ⟨e1.symm, Or.inr ⟨e2.symm, h⟩⟩)
    · apply hx
      unfold lexKey
      exact lex3 _ _ _ _ _ _ _ (hK _ _ h4 o1) o1 (Or.inr ⟨e1.symm, Or.inl e2⟩)
  · apply hx
    unfold lexKey
    exact lex3 _ _ _ _ _ _ _ (hK _ _ h4 o1) o1 (Or.inl e1)

theorem exists_nf2 {n s : ℕ} {g : ℕ → Bool} {R : ℕ → Prop} (h : ∃ M, Valid n s g R M) :
    ∃ M, Valid n s g R M ∧ NF n s M ∧ LexNF n s M := by
  classical
  have hex : ∃ m, ∃ M, Valid n s g R M ∧ meas2 n s M = m := by
    obtain ⟨M, h1⟩ := h
    exact ⟨_, M, h1, rfl⟩
  obtain ⟨M, hv, hm⟩ := Nat.find_spec hex
  have hmin : ∀ M', Valid n s g R M' → meas2 n s M' < meas2 n s M → False := by
    intro M' h1 h3
    exact Nat.find_min hex (hm ▸ h3) ⟨M', h1, rfl⟩
  exact ⟨M, hv, nf_of_min2 hv hmin, lex_of_min2 hv hmin⟩

section formula
variable (n s : ℕ)

def lexBase (j : ℕ) : List ℕ :=
  [P (ix n s 7 j 0), P (ix n s 1 (j + 1) (n + j)), P (ix n s 2 (j + 1) (n + j))]

def fLex : List (List ℕ) :=
  (List.range (s - 1)).flatMap fun j =>
    (List.range (n + j + 1)).flatMap fun a =>
      ((List.range a).map fun b => [Q (ix n s 1 j a), Q (ix n s 1 (j + 1) b)] ++ lexBase n s j) ++
      (List.range (n + j + 1)).flatMap fun c =>
        ((List.range c).map fun d =>
          [Q (ix n s 1 j a), Q (ix n s 1 (j + 1) a), Q (ix n s 2 j c), Q (ix n s 2 (j + 1) d)] ++
            lexBase n s j) ++
        [[Q (ix n s 1 j a), Q (ix n s 1 (j + 1) a), Q (ix n s 2 j c), Q (ix n s 2 (j + 1) c),
            Q (ix n s 0 j 1)] ++ lexBase n s j,
         [Q (ix n s 1 j a), Q (ix n s 1 (j + 1) a), Q (ix n s 2 j c), Q (ix n s 2 (j + 1) c),
            Q (ix n s 0 (j + 1) 0)] ++ lexBase n s j]

def enc2 (g : ℕ → Bool) (rows : List ℕ) : List (List ℕ) := enc n s g rows ++ fLex n s

end formula

theorem s_fLex {n s : ℕ} {g : ℕ → Bool} {R : ℕ → Prop} {M : Model} (hv : Valid n s g R M)
    (hn : NF n s M) (hl : LexNF n s M) : ∀ c ∈ fLex n s, ClauseSat (val n s M) c := by
  intro c hc
  simp only [fLex, List.mem_flatMap, List.mem_append, List.mem_map, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at hc
  obtain ⟨j, hj, a, ha, hc⟩ := hc
  have hj1 : j + 1 < s := Nat.add_lt_of_lt_sub hj
  have hj0 : j < s := Nat.lt_of_succ_lt hj1
  have hb1 : ClauseSat (val n s M) (lexBase n s j) ↔
      M.pad n j ∨ M.s1 (j + 1) = n + j ∨ M.s2 (j + 1) = n + j := by
    simp (disch := (first | omega | (apply wd_lt1; omega) | (apply wd_lt2; assumption))) only [lexBase, cs_cons, cs_nil, litVal_P, v_pad, v_s1, v_s2, or_false,
      beq_iff_eq, decide_eq_true_eq]
  have happ : ∀ c', ClauseSat (val n s M) (lexBase n s j) →
      ClauseSat (val n s M) (c' ++ lexBase n s j) := fun c' ⟨l, hl', hv'⟩ =>
    ⟨l, List.mem_append_right _ hl', hv'⟩
  have hfront : ∀ c', (∃ l ∈ c', litVal (val n s M) l = true) →
      ClauseSat (val n s M) (c' ++ lexBase n s j) := fun c' ⟨l, hl', hv'⟩ =>
    ⟨l, List.mem_append_left _ hl', hv'⟩
  by_cases hesc : M.pad n j ∨ M.s1 (j + 1) = n + j ∨ M.s2 (j + 1) = n + j
  · rcases hc with ⟨b, hb, rfl⟩ | ⟨c', hc', ⟨d, hd, rfl⟩ | rfl | rfl⟩ <;>
      exact happ _ (hb1.2 hesc)
  have hnp : ¬ M.pad n j := fun h => hesc (Or.inl h)
  have L := hl j hj1 hnp (fun h => hesc (Or.inr (Or.inl h)))
    (fun h => hesc (Or.inr (Or.inr h)))
  have hop0 := hn.padOp j hj0
  rcases hc with ⟨b, hb, rfl⟩ | ⟨c', hc', ⟨d, hd, rfl⟩ | rfl | rfl⟩ <;> apply hfront <;>
    simp (disch := (first | omega | (apply wd_lt1; omega) | (apply wd_lt2; assumption))) only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left, litVal_Q, v_s1, v_s2, v_op, Bool.not_eq_true', beq_eq_false_iff_ne,
      ne_eq] <;> omega

theorem enc2_sat {n s : ℕ} {g : ℕ → Bool} {rows : List ℕ} {M : Model}
    (hrows : ∀ r ∈ rows, r < 2 ^ n) (hv : Valid n s g (· ∈ rows) M) (hn : NF n s M)
    (hl : LexNF n s M) : ∀ c ∈ enc2 n s g rows, ClauseSat (val n s M) c := by
  intro c hc
  rcases List.mem_append.1 hc with h | h
  · exact enc_sat hrows hv hn c h
  · exact s_fLex hv hn hl c h

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in

theorem link2 (n s : ℕ) (f : (Fin n → Bool) → Bool) (rows : List ℕ)
    (hrows : ∀ r ∈ rows, r < 2 ^ n) (C : Circuit) (hC : FanInTwo C) (hsz : C.size ≤ s)
    (hev : ∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x) :
    FormulaSat (enc2 n s (rowFun n f) rows) := by
  have hv := valid_ofCirc n s (rowFun n f) (· ∈ rows) C hC hsz (fun r _ => hev _)
  obtain ⟨M, hM, hnf, hlx⟩ := exists_nf2 ⟨_, hv⟩
  exact ⟨val n s M, enc2_sat hrows hM hnf hlx⟩

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in

theorem lower_of_unsat2 (n s : ℕ) (f : (Fin n → Bool) → Bool) (rows : List ℕ)
    (hrows : ∀ r ∈ rows, r < 2 ^ n) (hU : ¬ FormulaSat (enc2 n s (rowFun n f) rows)) :
    ∀ C : Circuit, FanInTwo C → (∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x) →
      s + 1 ≤ C.size := by
  intro C hC hev
  by_contra h
  exact hU (link2 n s f rows hrows C hC (by omega) hev)

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in

theorem size_of_unsat2 (n s : ℕ) (f : (Fin n → Bool) → Bool) (rows : List ℕ)
    (hrows : ∀ r ∈ rows, r < 2 ^ n) (hU : ¬ FormulaSat (enc2 n s (rowFun n f) rows)) :
    ∀ t : ℕ, HasCircuitSize n f t → s + 1 ≤ t := by
  rintro t ⟨C, hC, hs, hev⟩
  exact (lower_of_unsat2 n s f rows hrows hU C hC hev).trans hs

end PEqualNP.Outside.V_meta_70832__k7_aux.LRAT.LinkN

namespace PEqualNP.Outside.V_meta_70832__k7_aux.Core
open PEqualNP.Outside.V_meta_70832__k7_aux.LRAT PEqualNP.Outside.V_meta_70832__k7_aux.LRAT.LinkN

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 8]⟩], 9⟩

def rows : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

def fn (x : Fin 4 → Bool) : Bool := (60072 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def gg (r : ℕ) : Bool := (60072 : ℕ).testBit r

def F : List (List ℕ) := enc2 4 5 gg rows

def kw : List Nat := [
0x100000000000000000004404304204100000004000003f03e03d03c03b03a00003903803703600003503403303200003100000000003002f02e02d02c00002b02a02902800002702602502402302202102001f01e01d01c01b01a01901801701601501401301201101000f00e00d00c00b00a009008007006005004003002001,
0x108708608508408300000008208108007f07e00000007d07c07b07a07900000000007807707600000000007507407307207100007006f06e06d06c06b00000006a06906806706600006506406306206106000005f05e05d05c05b05a00005905805705605505405305205105004f04e04d00004c04b04a049000048047046045,
0x10c50c40c30000000c20c10c00bf0be0bd0bc0000bb0000ba0b90b80b70b60b50000b40b30b20b10b00af0ae0ad0000ac0ab0aa0a90a80a70a60a50000a40a30a20a10a009f09e09d00009c09b09a09909809700009609509409309209100000000000000009000000008f08e08d08c08b08a000000000000000089000000088,
0x10f20f10f00ef0ee0ed0ec0000000000000000000000000000000000eb0ea0e90e80e70e60e50000000000000000000000000000000000e40e30e20e10e00df0de0000dd0000dc0db0da0d90d80d70000000000d60d50d40d30d20d10000000000000000000000000000000000d00cf0ce0cd0cc0cb0ca0000c90000c80c70c6,
0x113413313213100013012f00000012e00012d12c12b12a12912812712600000012512412312212100012000000000011f11e11d11c11b11a11911811711600000011511411311211100000011000000010f10e10d10c10b10a1091081071060001051041031021011000ff0fe0fd0fc0000fb0fa0f90f80f70f60f50f40000f3,
0x115a00015915815700000000000000000000000000000000000000015615515415300015215100000000000000015000000000000014f00000000000014e14d14c14b00014a14914800000014700014614514414314214114013f00013e13d13c13b13a139138000000137000000000136000000000000000000000000000135,
0x100019600000000019519419319200019119000018f00000000018e00018d18c18b18a18918818718600000000000018518418318218118000000000017f00000000017e17d17c17b17a17917817717617517400017317217117016f16e16d16c16b16a16916800016700016616516416316216116015f00015e00015d15c15b,
0x10000000000000000000000000000000000001bb1ba0001b90001b80000000000000000001b70001b61b50001b41b31b20000000000000000001b11b01af1ae1ad1ac1ab1aa1a91a81a70001a60000000000000000000000000000000000000001a51a41a31a20001a11a000019f19e00000019d00019c19b19a199198197000,
0x10001e91e81e70000001e61e51e40000001e31e21e10000001e01df1de0000001dd1dc1db1da1d91d81d71d61d50001d40001d31d21d11d01cf1ce1cd0000000000001cc0001cb1ca0001c91c81c71c61c51c41c30001c20000000000000000000000000000000000000001c11c00001bf0001be1bd1bc000000000000000000,
0x100021521400021300000000021221121020f20e20d00020c20b00000020a0000002092082070000002060002052042032022012000001ff1fe1fd1fc0001fb1fa1f90000000000000000000001f81f71f60000000000000000000001f51f41f30000001f21f11f00000001ef1ee1ed0000000000000000000001ec1eb1ea000,
0x124824724624524424324224100024023f23e23d23c23b00023a23923823723623500000000000000000000000023423323223100000000023000000000000000000022f22e22d22c22b00000022a22900022822700000022622522422322200000022100000000000000000022021f21e21d21c00000021b21a219218217216,
0x100027c00000027b27a27927827727627527400027327227127026f00000000000026e00000000000000000000000026d26c26b26a00026926800000026726626526426300026200000026126000000000025f00000000025e25d25c25b25a25925800025725625525425325200025100000025024f24e24d24c24b24a249000,
0x12b10002b02af2ae0002ad0000002ac2ab0000002aa2a92a82a72a60002a52a42a32a20002a12a029f29e29d29c29b29a29929800029729629529429329229129000028f28e28d28c28b00000028a00028900000000000000000000000028828728628528428328200000000000000000000000000000000028128027f27e27d,
0x12e72e62e52e40002e32e22e12e00002df2de2dd2dc0002db2da2d92d80000002d72d62d52d42d30002d22d10002d00002cf0000000000000000000000000000002ce2cd2cc2cb2ca0000002c92c80000002c72c62c52c40002c32c20002c10000002c02bf2be2bd2bc0002bb2ba0000000002b92b82b72b60002b52b42b32b2,
0x131331200031131030f30e00000000000000030d00030c00030b30a3090003080000000003073063053040003033023013000002ff2fe2fd2fc2fb0002fa2f92f82f70002f62f52f42f32f20002f10000000000000000000000000000002f02ef2ee2ed2ec0002eb2ea0000000000000000000000002e90000000000000002e8,
0x100000000000000032800000000000000032700000000000000000000000000000000032600032500000000000000000000000000000032432300000000000000000032232132000000031f00000000000000000000000031e00000000031d31c00031b00031a000000319318317316000315000000000000000000000000314,
0x133b33a33900000033800033700000000000000000000033600000000000000000000000000000000000000000033500033400033300000000000000000000000000033200000000000000000000000000000000033133032f00000000000000032e00032d00000000032c00032b00000000000032a000000000000329000000,
0x137b37a37900037800000000000000000000037737637537437337237100037036f36e36d36c36b36a36936836736636500036436336200036136035f35e35d35c35b35a35935835735635535435335235100035034f34e34d34c34b34a34900034800000034734634500000000034434300034234100034033f33e00033d33c,
0x13b33b23b13b03af3ae3ad3ac3ab3aa3a93a80000003a73a63a50003a40003a33a23a10000003a039f39e00039d00039c00039b00000000000000000000000000039a39900039839739639500039439339200000000000000000000039139038f38e38d38c38b00038a38938838738638538438338238138037f00037e37d37c,
0x10000003f43f30003f23f13f03ef0003ee3ed3ec0003eb3ea3e93e83e73e63e53e40003e33e23e13e03df3de0003dd0000000000003dc0000003db3da0003d93d83d73d63d50003d43d30003d23d13d03cf3ce3cd3cc3cb0000003ca3c93c83c73c63c53c43c33c23c13c03bf3be3bd3bc3bb0000003ba3b93b83b73b63b53b4,
0x143143042f42e00042d42c42b00042a42942842742642542442300042242142041f00041e41d41c00041b41a41941841741641541441341241141040f40e40d40c40b40a0004094084074060004054040004030004024014003ff0003fe0000000000000000000003fd3fc0003fb3fa3f93f83f73f60000000000000000003f5,
0x146500000000000046400000000000046346200046146045f45e45d45c00000000000000000000000000045b45a00045945845745645500045445300045245145044f44e44d44c44b00044a44944844744644500000000000044400000000000044344200044144043f43e43d43c43b43a000439438437436435434433432000,
0x14a80000000000000004a70004a64a54a44a34a24a14a000000049f49e49d49c49b49a00049900049849749649549449349249100049048f48e48d48c48b00048a00048948848748648548400048300048248148047f47e47d47c47b47a47947847747647547447347200000047147046f46e46d46c46b00046a469468467466,
0x10004da4d90004d84d74d60000004d50000004d44d34d24d14d04cf4ce0000004cd4cc4cb4ca4c94c80000000000004c70000000000000004c60004c54c44c34c24c14c04bf0000004be0000000000000000004bd0000004bc4bb4ba4b94b84b70000004b64b54b44b34b24b10004b00004af4ae4ad4ac4ab4aa4a9000000000,
0x14fe4fd0000004fc0000004fb0000000004fa4f90004f80000004f74f64f50000004f40000000000000000004f30000004f20000004f14f04ef0000004ee0000004ed0000000004ec4eb0004ea0000004e94e84e70000004e60000004e50000000004e44e30004e20000004e14e04df0000000004de0000004dd4dc4db000000,
0x100000000051d00000000000000051c51b00000000000051a51951800000000000051751600000000000051551451351251151050f50e00000050d00000000050c50b50a0000005090000000005085075060000000000000000000000000005050000005045035020000000000000000000000000005010000005000000004ff,
0x153100000053052f52e52d52c52b52a52900052800000000000000052700000000000000000052600000000000000052500000000000000000000052400000000000000052300000000000000000000052200000000000000000052100000000000000000052000000000000000051f00000000000000000000051e000000000,
0x157657557457357200000000000000000057157056f56e56d56c56b56a56956856756656556456300000000000000056256156055f55e55d55c55b55a55955855755655555455355255155054f54e54d54c54b54a54954854754654554454354254154053f53e00000053d53c53b53a000000539538537536535000534533532,
0x15ad0005ac0000000005ab0005aa0000000000005a90000000005a85a75a60005a55a40005a30000000000000000000000000005a25a15a059f59e59d59c59b59a59959859759659559459359259159058f58e58d58c58b58a58958858700000000000000000000058658558458358258158057f57e57d57c57b57a579578577,
0x10000000005e90005e85e75e60005e55e45e35e25e15e00000005df5de5dd5dc5db5da5d95d85d75d60000005d55d40005d35d25d15d00005cf5ce5cd5cc5cb5ca5c90005c85c75c65c55c45c30005c25c15c05bf5be0000005bd5bc5bb5ba5b95b85b70000000000000000000000000005b65b55b45b35b25b15b05af0005ae,
0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005f20000000000000000000005f10000000000000000000000000000000000005f05ef0000000000000000005ee5ed5ec0000000005eb0000000000000000000005ea000000000,
0x10000000000000000000000000000000000000000000000000000000000006026010000000000000000000000000006000000000005ff0000000000000000000000000000000000000005fe0000000000000000000005fd5fc5fb5fa5f90000005f85f75f60005f50005f40005f3000000000000000000000000000000000000,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060c60b60a609000000000000000000000608607606000000000000000000000000000000000000000000000000000605604603000000000000000000000,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061300000000000000000000000000061261161060f60e60d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x100000000000000061f61e61d61c00000000000000000000000000061b00000000000000000000000000000000000000000000000000000000000000000000000000061a619618000000000000000000000000000617616000000000000000000000000000000000000000000000000000000000000000000000000615614000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000627626625624623000000000000000000000000622621620000000000000000000000000000000000000000000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def kk : List Nat := unpack 12 kw

def pw : List Nat := [
0x10004a962d5137aa6280004a762c53f9b762700037362b53e9b762700022f62a53d9b76270000df6295289b76270007aa62850f7a250e3ce3457a55100065294043a97a75118de54003c52f43a4127a95129145410725334704797ab51394a5420a85384a64d89805430de53c79b51479d51679f5187a15197ad51b0009b7627,
0x16280004c463b5267aa6280004c263a5257aa6280004c06395247aa6280004bf6385237aa6280004bc6375227aa6280004bb6365217aa6280004b86355207aa6280004b763451f7aa6280004b463351e7aa6280004b363251d7aa6280004b063151c7aa6280004af63051a7aa6280004ac62f5177aa6280004ab62e5157aa628,
0x122d55622b5542295522275508de54091454194a54236363c22f62a4a762c0df6294b06314ab62e9b762700098136563d4d95eb1670e000421e0090db5070dd4dc2255a52235a32215a274b33573030b22d55622b5542295522275508de54091454194a5424a762c0df62922f62a4c263a4a962d9b762700098136363c5277aa,
0x14b76344ac62f37362b00098163f0092231692215d021f5cf5ea4d90e00040dd4e80db4e32255a773631d73531722d55622b5542295522275508de54091454194a54236363c36563d22f62a4a762c0df6294af6304ac62f9b762700098136763e00922116821f5cf5ea4d90e00040db4eb0dd4e02255a62235a473931f732312,
0x15b937362b9b762798163f00037064353b98163f00033b64253a98163f0001f764153998163f0000a964000922516a2235d12215d021f5cf5ea4d90e00040dd4f60db4e373e32773531836800e36763e36563d36363c36b55122755036d5532295528de54036f55522b55491454137155722d55694a54222f62a4a762c0df629,
0x11ee32c32e3303329156460081ef0fe1ed0fd1eb0fc1e90fb5b44730a40030a74d27166441f154a1f354c8de5401f554e9145411f76410a96400004710aa48e94b64500d3332fd3312fc32f2fb32d2fa33954f33754d33554b8de54091454133b64200094b71664400e36f5b436d5b336b5b23695b13675b03655af3635ae22c,
0x10393a618356818156517f56368d1ff03d53018753100091418440540703a2c164900b2c723d2c523c2c323b2c123a0002ca2c86aa64800d3395a13375a032d29732f29833129933329a33b64298163f0000aa6f93341f56475a133800d1f400833554b1f154a33754d1f354c8de54098163f33b6421f76410000aa1e81ea1ec,
0x11eb0fc1e90fb1f76410000aa5b56f95b75b95bd5c55d28df64c0671800065513cb17f5be17d5bd03e0010393a618356a68d20103d53018753100091418440540d03a2c02c22c564b05a17e00654d3bb17d5bd03e0010393a618356918156668d20003d53018753100091418440540903a2c02c364a3b454a05303e00117c006,
0x153700036c22894a9141f24223363ec6e164d07b1820065593e41815bf17f5be17d5bd03e0010393a668d2022c600b2c564b2c364a2c164903b4086aa64842316541413a40c12240811240610b4041011f20081f564733554b1f154a2c954518554403d5301875312cb53291564633329a33129932f29832d2971ef0fe1ed0fd,
0x13d300428a28d65134d51401400800014600500334314d55e14b55b1495596571d400752c14f52d0008de3cf3d100428b65000a2911fe28f1fd28d1fc28b1fb00029267464f0071bb5c61b95c51b75c41b55c31b35c21bd5d70001be03f2f62f82fa2fc2fe07564e00c2fd5832fb5822f95812f75801bc5b73012952ff293303,
0x13a23ed1633de1383d61203d21103d01093ce0ff00752c14f52d67464f29352e0005b55b75b95bd5c55d28de1f165300514b0251475ba1495bb51b36500800000334314d5606571d600752c14f52d0008de3cf3d700428a28c28f65200514901a1475ba51735500800000334314d55f14b55c6571d500752c14f52d0008de3cf,
0x117d0535593e45513cb54d3bb54b3b41855c100018640740940d4152c803f65700618505018304f18104e17f04d17d04c0001863ce54965600514b04a14904914704800014e14c53065564733559f98163f0000aa6f91f565400514d0341475ba1495bb14b5bc52337f0080000033436571d729000a28f65228d65128b650005,
0x152d0008de00828b65b00a28b1d928d1f22911f728f1f665934966b38c66f3960002923d03e23e600565a00618509b18304f18104e17f04d17d04c5674065483a50001864054226ab3ed03965900b2c72022c52012c32002c11ff68c3a603800103f65700003c1862ca40540740940d41503a2c865800618307b18106717f05a,
0x11bd5811bb57c1b95781b75751bf53600094a9141853002f965e6081b20071bd5801bb57b1b95771b75741b55721bf53600094a9141853002f765d4370700026cc26607564e30000c2ff29406f46d2fd2922fb2912f92902f728f0735351bf53630353700094a4593ed03f40f4446e065c00514755814d55e14b55b14955914f,
0x12f965e2f765d3012956e065c4452c670349b5be12c40e3d255306e1bf53630353700047a94a0a59143391f34594223ed03f1853d86610071b960b1b760a1b56091b36081bd5831bb57e1bf53600094a9141853002fd6600071b760a1b56091b36081bd5821bb57d1b95791bf53600094a9141853002fb65f0071b56091b3608,
0x15351bf5363cf0515493ab00047648294a0a59143391f345940542203f18500328f66342a07457f5850b81ba0071b960b1b760a1b56091b36081bd5842fe00c2fd6602fb65f2f965e2f765d1bf53630353700094a9141853d444030066243907457f5890c61ba0071b960b1b760a1b56091b36081bd5842fe00c2fd6602fb65f,
0x103d5301875312cb53200752c29352e00047647a48294a0a59148de3391f345940540740940d41541941d4226ab66400207564e07145006f46d2ff2442fd2432fb2422f92412f72406d427a6e12956c224730066244d2de4412b870b4b26ff48c5c61455ba11c4163eb40a3c355b08154f0633e13813d53576691f065d1e1073,
0x15c01815bf17f5be17d5bd0001862c02c22c42c618403f66640a03e57056709a0009144222c93ec18566500a2911e828f66328d1e66603673d866128b65b00200000565a0095d53e708e3e30873d105818400618307b18106717f05a17d0535613fc55d3f35593e45513cb54d3bb54b3b403e0010396593ec23e2c865803b408,
0x15b84835b647c6f84745b44730a40030a74d294b6451f76410a964000036e4710aa22a47347547647947a48148248548948e71766a00103b4070393a556609854904e00003c40542203e18166900103b4070393a556609754904d00003c40542203e17f66800103b4070393a556609654904c00003c40542203e17d667006183,
0x166917f66817d66703f6661856653ed23f2c86482c723d2c523c2c323b2c123a6ab66442316541c15341814b41413a40c12240811240610b4041014583011f20083385b81f56541f16538df64c2cb53218753103d53091564633329a33129932f29832d2971ef0fe1ed0fd1eb0fc1e90fb5d34d05cc4bf5c84b75c44a95bc492,
0x166c6d32716c324630000c1bf5363035372f728f2f92902fb2912fd29200094a40443b4204563de41444b6e02fe66d0071bb0d41b909f1b709e1b509d1b309c58e44957e4111bd5850700020735351bf53606f40d00094a43b3de44b3016c26d207466c65514d04b00014e53066b00103b4070393a556609954904f182006181,
0x109e1b509d1b309c58e44457e40c0001be40443b3de44b06f66f0071bb5d61b95c50740021b76041b56031b360206f4450714283012461bd5846d326f6c825b6c22452fe66d2fd2920735351bf53600094a91418340400943b4404204563cf3d53de41444b6e066e0071bd0f11bb5c659a46a1b95c51b75c41b55c31b35c2074,
0x132d2fa32f2fb3312fc3332fd55a0805640934053a554904f4073ac54b0564093b554d05c40d3c55510680080000033a053066b14f52d0053a23ed23f6ab40656609967464f29352e00752c8df5450a964033b64298163f0004710aa47347547647948148248c94a7169144221832c90391f36700071bb0d41bd0a21b909f1b7,
0x135d3ce34652203451902151301214c00514704414b03714903652e39e5243873eb2393e12296a940069f3e74572f942115c4171454412b84422be43e2ae43c2a843a29f7154cb5d14ca5c74b36ff48e7004976fc4886fa4816f84784593020a600333800d0a547333759a3355995bd1225b91125b710b5b51010735351bf536,
0x15c400091418340c0751bc1b76732546c62503006032f85c30009141834080751bc1b567228f6e12952f65c23006020009144221830751bc1b36710071b90d31b70bd1b50ad1b30a41bb5c61bd5c758f44b58743258342358141c07400206f66f0714703012952ff2936e066e44a2d57084ae5c513a4153de69d2243df37f3d4,
0x136d51835d3eb15a3d912a3d511a5d14ca5bf49c5bb48d47718d5f14e547b19c5f54ed48d1cb6075090e05b54c263a3706439b76274b06314ac62f00022d14e0091f10a76752953006056e02922fc5c51b80071b76731b56721b36711bd0f91bb5d659c4710001be9144221832c940840c00945807567425f6ca25e3006042fa,
0x133559f33b64298163f0000aa32c32e3303321f56776535c44a95bc4925b84835b647c5b44730a40030a76750ab5de47217d5ec4dd4741845ee4e14781945f24e94801b05fa4f70e05b514f52d0a96404b76343706439b76274af6304ab62e4a962d00022d4718de0095d21f167600514704414902814d02114b02052e39e51c,
0x14821ef67c0030a749c0a54735be1275b50fd0a96400004710aa47a1ed67b0030a748d0a54735ba1165b50fc0a96400004710aa4761eb67a0030a748d0a54735ba1155b50fb0a96400004710aa4761e96796765d31620080000033a053066b14f52d0053a267464f29352e00752c00022d4718de3ec1f167800d3395a13375a0,
0x143b4563d03eb43d0741b86800071bb0a81bd0a258041557e40c0001be40443b3d043d1b81b21b41b606f67f0071b709e1b509d1b309c57e40c06e00207146f1bd0f91bb0f70000721be4584223ec43b0741b859d67e00618309918109817f09717d09600018418656667d0030a74b30a54735c61415b50fe0a96400004710aa,
0x133945803c42203e0392c93ec1f317d68200207144f06f40c5900d957f09f1b868007353500094a4584223ec40443b44c4563d03eb43d0746815851bc00730000c1bb0f02ff28c2fd2922fb2912f92902f728f59b4676df4686e147007000206f67f1b70f51b50f41b30f359d67e0735351bf53630353700094a4584223ec404,
0x112c40b11c43a29f7084ae7004976fc4887154cb70b4b45bf49c5bb48d6f84780a60030a54735c513a5bd1225b91125b51014153dd40d3c54093b540566755907855206a55106554e05f54d0591bf5360080000053a10033a053066b14f52d67464f29352e8df5450073a30a96400004710aa47347547647947a48148248c94a,
0x10001be45842200944344b43d43f0756830071b90d31b70bd1b50ad1b30a41bd0f958f44b58743258342358141c1bb5d659c47107468143c2a86fa4815b710b4073ad68f2073ea39e3d134d52f04451401414600514902814d02114b02051c36d51835d3d921a3d52116973ce6933be44a2d54422be43e2ae4572f944d2de40f,
0x11f317f6870071b70f51b50f41b30f359d67e0000721be4584223ec43b0741ba1bc1b868600c3015852ff5842fd5832fb5822f95812f758030353700094a0741bd68500207143606f41d5880c75830b00000724443d23d943f0741bb6840071b90d31b70bd1b50ad1b30a41bd0f958f44b58743258342358141c1bb5d659c471,
0x14975d14ca70b4b470349d5bb48d6f84780a60030a54735c513a5bd1225b710b5b51014153dd40d3c54073ac40566856409155907955106654e06054b0540735351bf5360080000053a10033a053066b14f52d67464f29352e8df5450073a30a96400004710aa47347547647947a48148248c94a33945803c42203e0392c93ec,
0x157f09f00007243b44c0741b968800207144f06f40c5900d957f09f1b86861bd6851bb68407568343e2ae6fc4885b91124093b669120a3d836d3d335551d02851601a14800514704414d02114b02052e39e51835d3eb2393d52116a94006933be43c2a844a2d54422be42115c44d2de4452c640b11c43a29f6fa4817084ae700,
0x13312fc32f2fb32d2fa4593021e96791eb67a47718d5f14e51ed67b47b19c5f54ed1ef67c4831b65fd4fb0ab5de0e05b503d5302cb53203b40756667d1875310a96401f76413706439b76274b86354b06314ac62f4c463b4c263a4b76344af6304ab62e4a962d00022d47171633918491442203e68900207144f06f40c5900d9,
0x13ac40566956409255907a55206c54d05b54b05518000617f68717d6820080000053a10033a018367067464f53066b1f200829352e14f52d1f16780073a38df5453ed23f2c86486ab40603800147217d5ec4dd4741845ee4e14781945f24e94801b05fa4f748d1cb6075090735351bf53694b64548f1d360950d1f56773332fd,
0x17004975bd12240d3c66952133d73653d435d51a02551902014a00514704414d02a14902852e39e51c36d3eb2393d921a6a94006973ce43e2ae43c2a844a2d542115c44d2de40f12c4412b843a29f6fc4886fa4817084ae5d14ca70b4b45bf49c6ff48e6f84780a60030a54735c513a5b91125b710b5b51014153dd4093b5407,
0x19143ec3d04074226aa68b00514d03414b02514901a14701414f52d52337f51b36551735551534d8df5463de0d43d60bf3d20b03d00a81ba0071b709e1b509d1b309c58e44458642c58241d58041557e40c0001be1bc1b800943d44343f44b43b06f68a00206f42c0714275870bf5840b91ba6861b96881bd6850756834422be,
0x147022d68d00921f1c222119522518622318522916e22716c22b1706065065f44ea5f04e25eb4d522d5b50da0040dd4d722f62a4c263a4b06314ac62f4a762c9b76273706430df62900043b3cf40572f0e068c00103b4070393ad03f66656667d68f2071856652c86482c723d2c523c2c323b2c123a03d5301875312cb532000,
0x143a16f22a00948e3402291cf2271cd48c33747a32247631b74c50b60850a74a5077384eb7344e30da0040dd4d622516a22316922116821f16722d68d1f55a11f76410a964022f62a3706434c463b4c263a4b06314ac62f0df6294a762c98163f0003ec4223394700e00aa5eb68e4d95eb1710e05b54a762c9b7627370643000,
0x11b95796d52756ca25e1bf53694b5544b86350df6294af6300000e022b0711bc0741b21ba2fb6910030a74760a54ce5b41005d31620a96400004700aa48f3ec3cf1f169000514d01214b01114901014700f00014e51368f0081f31641f11621e91561eb1261ef1181ed1175d24ce5d04c75be4995ba48a0a40030a74776f82a0,
0x142248f4841f36940071b50c31b70b658843858442944419a44018b5f44ea5f04e20da0040dd4f55fa1af44a4481b957a1bb57e6d226e6cd2626c92591bf5364b06314ac62f0df6294b763400094a0e022b0711bc0741b22fd69368f14f0130005136924f85fd1b40da00444d4510dd4e75910d75f21931b400744242f1b7576,
0x11601eb15f1e915e1bf5361bd58494b5419155408df5471f76410000711b42ff1b21f20ab5d26960000033a00053a13ed1630095d800752c53066b14f52d67464f29352e0008de0ab5d21f16952e733800d70d4bb33759a0a60030a54ce0ab5d933559933359833159732f59632d5955d316433b64298163f0a964000044f03f,
0x128d1d565634400400028b65b00752c29352e0033425136920008de3cf00869800a2911d728f1d628d1d565634428b65b0040000095d50033421840063ce65618304f18104e17f04d17d04c00752c29352e1875319155405136920008de03f5496970071b90f61b70f51bb57f59d46f0755da4591661f40081f16951ef1611ed,
0x114f52d67464f29352e1875319155400008de03f56669a09b18467d3ec1cd56740b22600942233d21f1c222119522518622318574c50b60850a6065065f44ea5f04e20da0040dd4d772e30722b5ad22d5b522f62a4c463b4c263a4b06314ac62f0df6294a762c9b762737064300018603f4050e022836d69900a2911d728f1d6,
0x10000db2270a71f13d369e3284804ac73f4f45c41395fa1ab3706434b76340000db2270a71f13df69d31e4784957374e65bc1215f21903706434af6300000db2270a71f13d769c0081f15cc1ef5cb1ed5ca1eb5c91e95c81f76410001f21f432c32e3303323340ab69b0000033a00053a13ed09b0095d518467d00752c53066b,
0x157f00094a3ed4592ff1bb6a200b2c92032c72022c52012c32002c11ff0002ca3ce68d6a140b56669a0008de42303f6a000a28d1dd2911ee28f1e465b35166737c65f3623d369e3df69d3d769c29352e28b65b0093a43ec3a153066b14f52d8df54a0001f10050db2270a769f3144744867334de5b81115ee17f3706434ab62e,
0x14af6304c463b00045944373722b6a60030a54940a74960a96400005bd7010aa4786a500d33762033561f32d59032f59133159233359333b64298163f00094a1bb3011f10711f43386a400c2fd57a2fb5792f95782f75771b80071b76041b56031b36021bf53630353794b5410009141831bc2fe1ba0743006a347259c0f8074,
0x14733106fa2a97314da43c4195ec17a6c424f3706434a962d0000710db3392290a73014076a900103b3c80393bc55006754f06100003c40c40b03e1816a83c969421403a0012c800b0393bc2c756b2c556a2c35692c156854f06203d5302cb5320009143d740c40b03e1836a70040db4e60e150d5f21936081d20dd4e80df629,
0x15f21916ca2603706434af6300002290710db3390a730140d6ad4ad4813287082d673f4f444a4485fa1ad6d22723706434b76340002290710db3390a73014156ac00b2c95702c756f2cb53200091403e2c02c22c41856ab4874753146fc2af7334de43e4205ee1816c62553706434ab62e0002290710db3390a73014096aa480,
0x10710db3390a717f6b06ab2c356d00091403e2c42c01856af6ab1840062c52121816a86953c940d6ad18307b2c320917f05a2c120503f3b317d0535593e06913b954d3b868f3b054b3af4156ac4096aa4076a903d53018753191555240a1895f04e24ac62f00003b2290710db3390a73016ae49647931e7002bf7374e644242f,
0x12fb2680754221bd0b31b50ad2f92506d745759345658b43e6cf43f58341f6c742044f2e74472cd43f2af70d4bb7054a46fd48748533047d3254753147434fc73b4ee7334de5fe1b85f61a15ee1814183ef4103d64083b855c08355407154c05a1bf53630353794b5419155523016ae3706434bb6364b36324ab62e00003b229,
0x140d1916035015f34e674633473631e4884c24784955cc1505bc11f4bf6384af6303706430002ca2c02c82290db03b0a72c21ed6b300000339a0093543ea1593d311100000651652e0045d15b81f16b20071b75761bb57d1b95791bf53600094a1b21bc0741b42fb6b100c2ff57f2f757b1ba0071b35fd2fd27c1b90e01b70cb,
0x14ac62f4a762c00047774d3623663688de2280e16b66980095db3ce16b5ea4d94a762c0008de0e12276b500b2c52302c72236a53f969d3e141d1be4151ad6035015fb4f474633473e3284884c24804ac5cc1515c41374bf6384b76343706430002ca2c02c82290db03b0a72c21ef6b400b2c72312c52126a53f96953c941d1be,
0x132f2aa1ed11f3312b91e910532d2a10ab47a1f51041f110033529c3392a05c54ac7094ad5b94866fd4875bd4957014965b747f6fb4805b54766f947798163f1f764133b64200043b4703cf4724784744800a76b733f36e5d44591d222a0092276b522d18d2211682255d22235d121f5cf60950d5f14e55ea4d922f62a4c463b,
0x143d4720a61f36b93af40710c03a0015b747e0393fe03f3c46fa2a942015b40a11b33800d5d04c75ba48a33759a0a400347631b7344e348c33774a50732d59532f59633159733359833559933b64298163f0a96403706434c263a4ac62f00003c0db54b54f56443d4720a61f30aa6b859a1f200833600d1ef1373332d11eb10f,
0x12276bd0f459d46f1b46bb0000ab5d24583021f24230716bc00c2ff6963012962fd2922fb2912f92902f728f1b30f36e147059d46f0001f20ab5d24583024231b40716bb6958df54a0000ab5d21f16ba6674231654041015d34d45b447a03f5d90aa6b848e34074c50b54a05354e05f5650903706434c463b00003c0db47017d,
0x140c41440b42140f03e6c200103b3e00393bc55807b54f06200041403c40b03e1836c10010393fe03b3af56509054a05300040603c42103e17d6c00010393cc03b3b855306b54c05a00040803c40f03e17f6bf09f1b868a57e40c0001be43d43b43f44344b1bc00906f6be3a453066b00869814f52d3ec1cd8df5500003cf609,
0x13bc2c55672c35662c156554f06103d5302cb5320002c891403e40b4141816c500b2c720f2c520e6923bd03800103b3b82c35642c156354c05a03d5302cb5320002c891403e40b40817f6c467d18554456740b8de6a000042318603f6c36af2c556e2c156c1840061836c117d6c017f6bf1816a803d530187531000914406408,
0x17344e347a3227384eb48c33774a5073706434c263a4b06314ac62f0001ba1be1bc06f3390db0a56c800c2f927b2fd2832fb28230124f2f72486d74576db45f6c54190002fe30240743c45244e0716c70071b30eb1b50c31b90b71b70b659a4645884335844240001ba1be4414454571bc06f6c63e169c22303a0012c600b039,
0x10df6294b86354ab62e4b06310002c82295f503b03e17f6cb00b2c52272c721869e3ea6963d12c356455b07e55306b2cb5320002c891403b03e2c040f41717f6ca6c64561c944419a44018b5f04e25f44ea6065064c263a4b06314ac62f0001ba1be1bc06f0db22b6c96c64562f84442c54402b77144c870249a6fe48b47631b,
0x14e25f11890da00440b3c10dd4e769320f5f21912c600b40c3c82c55672c35662c156555006754f0612cb5329155524ac62f0df6294af6300002c82290e003b03e1816cd00b2c756b2c556a2c35692c15682cb5320002c891403e1836cc0040db4f80dd4df5fd1b35ee1814176ca4086bf2c156303d5309155520e14ed40e198,
0x11ed1175d04c75be4995ba48a48c33747a32247631b74a5077384eb7344e31f76413706434c263a4b06314ac62f0001f00a51f21f40db6d169b1f35cd0003341f432c32e3303323360ab6d00071bd0fa1b90f61b70f51b50f41b30f30001ba1be42359c6cf6c806e0021bd6850735351bf5360001ba94a0db0a53390700746ce,
0x117c03940840b6d52092c26d36913b903a0010393fe2c156256509003d5302cb5320002c891403e42140841041817d6d400b2c722c2c521c6a13f06993d70002c82ca4104182c02c203b6d36c606e0021bd6850754724562f84402b74583010735351bf5360001ba94a59d7176ff7154450703396d20081e91561eb1261ef118,
0x11952291892251862231855f44ea5f04e20da00422d5b50e14dd21f17322f62a4b06314ac62f0df6299b76273706434a962d00022640a22a0dc5ec6d70040dd5020e14dd6021bf0db6c95ed17b0df6294bf6384a962d0001ba1be45343c1bc06f22b6d606118000654e3bc17f6c41855441875311836cc2c95450008df91403e,
0x162f4b76344af6304ab62e0df6290001f022b40a0da4400a71f41e86fc3396db00c2f95732f75723035370002fe94a0742fa2fc3001b56da10b1f269b5b64820003344724061f432c32e3323300ab6d900922d5b521f1c20e14e56065065f04e222f62a9b76273706434ac62f4c263a00022622a2202222242280db6d8009221,
0x15fd4fb5ea4d90735351bf53694b5544b86354a762c0001ba22b1bc06f0e16dd30e43c17b36e5d45ec4dd4a962d00022b7300e16dc0081f311b1ef1371ed11f1eb10f5ba48f5c54ac5bd4955b948647631b48132847931e4753147344e473f4f67374e87334e00dc0040e14e15ef18243f2af6ff2b75f118b1f76413706434ac,
0x11b35c20740020716df0735351bf5360001ba94a43c44e1bc2f62f806e1b81b66e00071b50de1b30a45934565814180001ba1be43c44e1bc1b81b60716df0081e91361f510d1ef1081ed1071eb1065c44af5b64821f35cd1f76410001f043c4724803360ab6de0071b709e1b509d1b309c57e40c1b968844d1b543a16f0755dd,
0x10070dc0041b90b71b70b60db4e258442a5f118b1bf53694b5540e15dd1b36e24a762c0df6294ac62f0001ba22b1bc0754406e30040db4e20dd4d65f118b5ea17044142b43a4135840b457f09c0e15dd0df6294ac62f4a762c00022b0751b36e20020714290754135850b657f09e06f42500007243a4416c81b76e10071b55c3,
0x10b40001be1bc1ba1b81b65846e60071b90d91b70c459145358943a44c1b444419a5fc4f85f44ea0da0040dd4d65ea17043a41357f6e41b50b558542b4406e31b36e20e15dd1bf53694b5544b86354b06310df6294a762c0001ba22b1bc0756e50071b909f1b709e0001ba1be1bc1b21b457f6e441343b17057f09d5eb4d61b4,
0x140a4058df03e6eb00618104e17f04d17d04c0001861841825496ea00103940603b40756667d1855441875316aa6482c95452cb53291552f00003c8df03e4226e90081ef58d1ed58a1f764198163f0001f01f21e81ea1f432f6e80030a74760a548a5b41025bb11b0ab5cd0a964000047747040540a3361f36e70071b50b51b3,
0x164c5b84835b647c5bc4925c44a90008df0aa4794734754815d25b56f90a56ed0071b50d71b90b71b70b659045258442a44d2de4412b870b4b46ff48e0000751bc1ba4764821be3391b20a76ec00b2c72022c52012c320d2c120c68c3a86933c003a0010393a55496ea1836cc1875312cb53291552f03d3c21855442c9545000,
0x14ed5fa4f75fd4fb5fe4ff60250460750960950d2295dc22b5dd21f16722116822316922516a5ea4d90a96401f76419b762722f62a4a762c4c463b4c263a4bf6384bb6364b86354b76344b06314af6304ac62f4ab62e4a962d00003f0750e18df6ef46a59b0eb4572f91b26ec7154cb0000751bc1ba47648248c1be3390a76ee,
0x10a76ee5d31644236c31f20083385b81875311f56779156463332fd3312fc32f2fb32d2fa1bf53671766a1e967994b6451ed67b1ef67c1eb67a48d1cb4841ba4831b64801b047b19c47418447718d47217d4881c047819448f1d30ab5de47017136f5b422c0092275501f154a1bb5461bd5d75ec4dd5ee4e15f14e55f24e95f5,
0x14b36324bb6364ac62f4b06314b86354c463b4c263a98163f0008de33922d0a503f0756f248c5ba11c6fe2b840a3c344066254f06394b5410009143394760a503f1f33001853d46f155a28c00a1480052911e228f1e114d02114b02065c35751835614f52d29352e28b65b0008de0080031463d56f04735b56ed6f84740a4003,
0x14925b647c5b848344e2e670c4b84841ba5fe4ff4462cc7044a147c1a45f64f143e2ae6fc4844741845ee4e143c2a86fa47d47217d5ec4dd44a2d57084aa4801b05fa4f74422be7004934781945f24e94522ee7104c04881c06025040e05b54236a04043aa5496971f76414bf6383706439b76274af6304b76344a962d4ab62e,
0x11f10ff1ba0073cf6981b30a41b70cb1b90e01b50de00968359746258141c58b44259345a1bd5d700752c29352e1875311bf53694b5419155401f55a148d1cb6075091e96791eb67a1ed67b1ef67c45930271766a48f1d360950d4831b65fd4fb47b19c5f54ed47718d5f14e522b5d40ab5de36f5b45b447347068d5c44a95bc,
0x142222a2260db6f469b1f55da1f35d900003f07532c32e3303323340ab6f34c97142f95d015c45646a42040359b0ef5650943eb39a52f0441466f03d46f118400617f05a17d05318106718307b54d3bb54b3b45513cb5593e400200030124740811240610b40c12241413a00565a6c32441f20083e70e93d10a93e30e22fe5c6,
0x16294a762c4c463b5136924c263a0008de03f6075642276f60092251a922318e22117e22916e5fb4f55f34e75ef4df5eb4d60dc0040db6f421f1c20e150922f62a4b76344af6304ab62e4a762c0df6294c263a00042240522c60722a2266f56d82291cf22119522518622318560850a5f44ea5f04e24c463b4b06314ac62f000,
0x14236a01bd5d732d2f159b46b4562f83706434a762c4c463b0df6290008de03f0753397150e022b6f70040dd4d60db50a5ea16c6096bd3ce34600855828a00a28f5e228d5df2915e514600514b5ee1495e914d5f12c92396a92342c05bd17c0061850953ea1c614f52d29352e1875319155400e150917f0911810921830930df,
0x15091875311bf53694b5419155404236a04043aa5496971bd5d71b50ec1b70ed1b90ee59b46b4562f84c263a0008de03f07533922c7156076f868e3ed6a247130a4581d172f4d560850a0da0040ab6f30dd4d633329a33129932f2985ea1706f82a043a41357f0a03352f53cf6983eb0f00095d62fe5c61ba6e594b541915540,
0x143e42243a41344142b58f0d05870bb5830ac57f09c5846e61b20071bd5d732d2f13352f51b50ec1b70ed1b90ee59b46b4562f81f764198163f0a96400001be03f4053ea47047447848048d0753397151ba6f900618560818160017f5fd3012476c32401836712f65c21b200717d0901bb0f05646f63ea1c62266f522b6f70e1,
0x15c61ba6f93352f532d2f11bf5361f764198163f0a964000094a03f4053ea3ce4703d24743d64783de48048d3ed0753397156fa0081eb10f1ef1371f31021f11591e91561ed11f5b94855c54ab5b54755d04c75bd6a51f55a10a40030ab6f30a747733329a33129932f2b17082d67002bf6fc2af6f82a06ff2b744a44a442431,
0x14c81f76410a964098163f0004053ea47047447848048d3397140aa6fb0081eb10f1ef1371f31021f11591e91561ed11f5b94855c54ab5b54755d04c75bd6a51f55a10a40030ab6f30a74773332fd3312fc32f2fb7082d67002bf6fc2af6f82a071730144a44a44243143e42243a4134596a258f0d45870bf5830b057f0a02fe,
0x11f764100003f3ce4700757140ab6fd0081f10ff1e90fb5b447a1ef5cb1eb5c91ed5ca1f55da1f35d90aa6fb3332f43312f332f2f27156fa1f764100003f4053ea3ce4703d24743d64783de48048d3ed94a0753396fc0081ef1371ed11f1eb10f1f31021f11591e91565c54ac5bd4955b94865b54765d04cc0a60031f55a10a5,
0x10aa1f56ff6771f40081ef1371ed11f1eb10f1f310232d2a11f11591e91565c54ac5bd4955b94865b54766fb4805d04cc0a60030ab6fd0a54c83332f43312f332f2f21f76410a964000003f4053ea3ce47047247447848048d0757146fe0081f10ff1e90fb5b447a1ef5cb1eb5c91ed5ca1f55da1f35d932f2f23312f33332f4,
0x15025ff4fd73f4f65fb4f57374e85f34e77334e05ef4df5ed4db5eb4d60dc0043eb1c70e16b50db50694b54f00752c53066b14f52d67464f29352e4043aa5496975136923706434c263a4bf6384bb6364b76344af6304ab62e4a962d4a762c0df62900003f0754706063398de22770067733359e33159d32f59c98163f00032c,
0x16ef2275501bb5461855441bd5d70db5060df6294c263a00003f07522c6068df70200921f17322916e5ed4db5eb4d62211c32231c42251c522f62a4a962d4a762c00022c60622a4052260dd7013a00020003ed6fc00565a00934648c3373e71bd3e31b74813283df1ab47931e3d71904753143d317f3d11783cf16c74a508603,
0x100032c3381f570500921f1672295d322b5dd5ea4d90e00040dd7032211c32231c42251c50db50622f62a4a762c0df6294c263a0000751bc22c6068de40536c2267040a03cf69857e4130095d643b1701ba6e522a7015eb4d64a762c0000751bc22c6068de4052260dd7036ea18705218304f5483aa4057010dc00422b6e50e1,
0x13144733103cf16c74a50873f4f67374e87334e07314dc5eb4d60dc0043eb1c70e16b522670436d3071bf5364043aa94b5415496979155408df7020db5061bd5d772f30922d68d3706434c263a4b76344af6304ab62e4a962d4a762c0df62900003f0754706067076e41bb0a01b509d1b309c0001bc1be3ce57f7066ff0ab5ce,
0x16fb47e5b61051e80081eb10f5b94856fc2af43e4225837091f76410000751bc1be3391f40a51f24724741ec1ee1f05841ba70a6e61b90af1b70ae0001bc1be5841ba5837096ff0ab5ce32d59b1f45b898163f00022a94a36e3387085b836f30822b17043a41357f7061f570533970032d2f17146fe48c33748132847931e475,
0x12a07156f83387083ea1c636f30860670772f30900752c29352e22d5b50e16b54043aa54969700934622b17043a41357f7063cf16c1bf53694b5419155408df5501bd5d71f76413706434ac62f4bf6384bb6364ab62e4a962d0df6294c263a0a96405136929b762700003f0752275ea47070b6e61b90a71b70a658041b43d2a9,
0x143c41b5830b05810a81ba70a58542b1f11191ef1181ed1174402b75ba48a6fe48b47631b7344e45f11873d56f014704452e39a00200000565a3e71bd3e31b74753143d317f4733103d11786035025ff4fd7334e05ef4df7314dc5ed4db0dc0040db5071f310274b3375b547548d4c80a40031f56ff0a747732d2970ab6fd6f8,
0x15316753ec70f1872266f45f04e24ac62f0004223d422a0db70e00921f5cf2255d22235d12215d02295dc2276b522f62a00003f8de22a36422c3663683620e170d70b5eb16b2266f56067074236a03cf6980095d64043aa5496978df54600003f0751bb22a22c47070c0081eb10f1e91055b94855b747e6fc2af6fa2a943e422,
0x15844596a23ec70f0095d653066b14f52d00752c67464f29352e2fe5c694b5419155404236a08df5461f76410a96403706434c463b4c263a4b06314ac62f0df6294a762c9b76270001bb07500503f0e07110040db50a0dd4d66091d15ea1700e15dd0df6294c463b4a762c00007545843b22b7100000053a10033a0000008006,
0x10a60030ab6f30a54c833529b33329a33129932f29832d2977032c56ff2b77156f86f82a044543a44142b4214043387085880c75840b95646f636f33f48c33747a3223d819647631b3d470e2266f474c50b74a5076065067384eb5f44ea7344e30da0040dd4d772e30a47070c22d5b522b71043a41357f7063cf6981bf5361bd,
0x164098163f9b762722f62a4c463b4c263a4bf6384b86354b06314ac62f4ab62e4a762c0001bb07500503f7144c45cd1537112ee41d3fc45346256008e5960e90001bb07503f4893390a71f31853e771300514d04314b04200014e14814652a7120081eb1261ef1181ed1171f315b1e91565be49e1f169f5ba48f5d04cc1f56ff,
0x147718d4741840ab5de36f5b422c00947070722516a22316922116821f1672295dc2276b560950d6075096025045fd4fb5f54ed5f14e55ee4e15ea4d90e071118753128b65b22b71043a41357f7063cf6981bf5361bd5844596a23ec70f0095d653066b14f52d00752c67464f29352e2fe5c694b5419155408df5461f76410a9,
0x12ae5b911243f4234093bb5820b154c05e3d235165a1dd28c00a2911f728f1f666f3963e771318400618107f17d09018306d17f06b55a3eb5644035523d241714542115c40f12c1f20081f11635c74b35d34d15d14ca5bf49c0a60030a56f21ef67c1ed67b1eb67a1e96791f55a133870848f1d348d1cb4881c04831b647b19c,
0x173571e31437064300073247571d31037064300073047371c30f37064300047273171b30a37064300072e47171a00d33b64200032e33233433832c33033671900922f62a00022422222021e22622a22c2287180081f76410001ee1ea1e81f41ec1f01f27170040df6290000e00da0dc7160030a96400000aa0a40a67154886fd,
0x174648972a33137064300048674572933037064300074248572832f37064300048474372732b37064300048274172632837064300073e48172532637064300047e73d72432537064300073a47d72332337064300073847b72232237064300047a73972131e37064300073647972031c37064300073447771f31b370643000476,
0x17364da4a962d0005ed0db7317354d94a762c0005ea0e17344d74a762c0000dd72f7334d64a762c0000dd5eb7324d54a762c0005eb72f0db7313465136920000093ce7303445136920003cf00565672f3425136920003cf00372e34137064300074c48f72d34037064300048e74d72c33737064300048c74b72b334370643000,
0x14af6300000db7375f37414e54ac62f0005f10e17404e44ac62f0007340dd5f073f4e34ac62f0007340db73e4e24ac62f0005f00db73d4e14ab62e0005ee0e173c4e04ab62e0000dd73373b4df4ab62e0000dd5ef73a4de4ab62e0005ef0db7337394dd4a962d0005ec0e17384dc4a962d0000dd7317374db4a962d0000dd5ed,
0x163300073c0db74d4f14b36320005f60e174c4f04b36320000dd73b74b4ef4b36320000dd5f774a4ee4b36320000db73b5f77494ed4b06310005f50e17484ec4b06310007380dd5f47474eb4b06310007380db7464ea4b06310005f40db7454e94af6300005f20e17444e84af6300000dd7377434e74af6300000dd5f37424e6,
0x10dd7437594fd4bb6360000dd5ff7584fc4bb6360000db7435ff7574fb4b86350005fd0e17564fa4b86350000dd5fc7407554f94b86350007400db7544f84b86350005fc0db7534f74b76340005fa0e17524f64b76340000dd73f7514f54b76340000dd5fb7504f44b76340000db73f5fb74f4f34b46330005f90e174e4f24b4,
0x10db7655094c263a0006070e17645084c263a00060674a0dd7635074c263a00074a0db7625064c263a0006060db7615054c06390006050e17605044bf6380006020e175f5034bf6380000dd74775e5024bf6380000dd60375d5014bf6380000db74760375c5004bc6370007440db75b4ff4bb6360005fe0e175a4fe4bb636000,
0x198163f00032f1ef77058c98163f00032d1ef76f58b98163f0000aa1ed33176e58a98163f00032f1ed76d58998163f00032d1ed76c58898163f0000aa1eb32f76b58798163f00032d1eb76a58698163f0000aa32d1e976950d4c463b0006090e176850c4c463b00074c0dd60876750b4c463b00074c0db76650a4c463b000608,
0x163f0003351f377c59898163f0003331f377b59798163f0003311f377a59698163f00032f1f377959598163f00032d1f377859498163f0000aa1f133577759398163f0003331f177659298163f0003311f177559198163f00032f1f177459098163f00032d1f177358f98163f0000aa3331ef77258e98163f0003311ef77158d,
0x100036d22b7885ac9b762700036b22b7875ab9b762700036722b7865aa9b762700036b2297855a99b76270003672297845a89b76270003672277835a79b76270003672257825a198163f0003390aa1f57815a098163f0003371f578059f98163f0003351f577f59b98163f00032d1f577e59a98163f0000aa3371f377d599981,
0x11ed67b1eb67a1e96790a547d48f1d34831b647b19c47718d47217d1f57814226896097685fd7565f57485f17405ec7380ab5de47068d0e078b18578c00091403e3d93397166fa22d78d6af2c556e2c156c00091403e18578c5b53706439b76270000e022d78b5b49b762700036f22d78a5b39b762700036d22d7895ad9b7627,
0x171d22871847247f47448622769f5b610a5b81112231852251865f073d2211955f474521f1c260676100091422a00503e3d33d122c0db0a75f25fa1f178f7182291d02255d22235d12215d021f5cf2276b56097683633033653043673053693060008de22a22c72f4230e178e7171f31651f112a5d34d15bf49c0a67151ef67c,
0x155c08554f06200003c03e40b41818379271d7337394744865ee1815b81134086c240710c5b747f4737904151ad40d19100091403e6fa0db0a75f25fa1f340b40f42122979117a40610b5ed7355b648173071c0006fa0db0a71f32294737906c240717a4091815ed7355ef7394151ad40d1914201c840e19840a18973071c732,
0x14111334091135b747f5c94ba5c14a35b948647371c48572847d72347571d73173574375773b7497337395ec1785fe1b75f61a05ee17f2266d822979142015b40e12b40a11b03d53018753118578c2231852251865f073d2211955f474500091422a03e3d33db3e33d16fa0db0a75f25fa5bb5bf5d11f379300103b3ef0393bc,
0x17931e91561f178f1eb1261ef1185d04cc5be49e5ba48f5fb74f5f374173e7257367204804ad4784960a67151f578147671e73473e47a72173874648c72b74a76200091422a00503e3d33db3e33d13396fe7146fa70170270922c0db0a40aa79400103b3d60393bc55407254f06118000618379217d6c017f6bf40710c41914c,
0x10dd79900103940603b40700003c6ab03e56742279823f2c86480002ca3ed6aa7977940a548b0ab79547671e73473e0da7160e178e3373009155400dd7330008de07522a00503e3d33db3e33d13397166fe7146fa70170270932c32e33033233422c72f4237966d01f55da00007532c32e3303323343360ab7957171ed1171f3,
0x17152f86ff2b77173016f82a091554022b7100008de0753ce45843b00503e4233d33db3e34404563d13d943c44344444b44c33979b7182295d32255d22235d12215d021f5cf2276b50008de22a22c36236436636836c0e179a7182251a922318e22117e22917a22717821f1735fb7505f37425ef73a5ed73600022a3d122c407,
0x17995f47475f073f6067635fb7505f37425ef73a5ed7360dc7160e179a36d33e3693293673200db73e36531636331574d72c74b72b74172673972173571e48f4cf48d4c84834b147b49a47748b0a47150a747747171a0ab79572f79633730022d78d33529b33329a33129932f29832d29770b2dd7082d67032c57002bf6fb2a8,
0x165b22b71043a41357f7063cf6981bf5361bd5844596a22fe5c694b54142279856667d18578c18753103f7146aa7973ec70f0095d653066b14f52d00752c67464f29352e2cb53203d5309155408df5460001bb0750053e679c6c24091814151ad40d1914201c840e19840a1892287182251a922318e22117e22717821f173407,
0x144a44a44543a44243143d41c5900db58f0d45880c75870bf5800a93e03833df37d3d83693d73633d034845746b44142b52403552303151c02751b02351401459a0f05840b91467123ea39c3e238c3da3723d435a3d235114955a6721f866a1f26671ec6621e965f1e365c1e065a1dd28c00a2911f728f1f666f39652b39528b,
0x100514904114704000014e14c14a52b7a004014600552a39714955a14d55f14b55c66f1f514f52d0008de0080053e728d79f00a2911fa28f1f928d1f800029228a67279e7160db7660e178e0dd73374d33f72e30822d78a0008de45843b22a42336f79d7160db73e0e178e0dd73373531a72e30822d78a36e70833979b44d453,
0x103e4236f90aa7147023d36fe0da22c7a26c240a18940e1984201c85f073f5f474760676373571e73972174b72b47748b47b49a48d4c840717a4091814151ad40d1910a47152287180a74772251a922318e22717f22117e21f17347171a5fb7505f37425ef73a5ed73672f73300091422a03e6f90aa7147023d36fe22c0dd7a1,
0x194b5419155408df5460001bb07500528f1497a57171f31131f11115b948647571d4081807337390001f43d30db2290a71ec1ee1ea1e85ef7a47150a74b40a54844831b64741845fd7565ee73c0e078b0000aa6fc70b22d7a37182291d022516a22316922116821f1672276b56097685ea7340e07160dd7a19155400008de22a,
0x129932f29832d2976f82a07152f845746b59a0f03ea39c67279e28b65b6591db6671ed6691f07032c544543a5880c73d836a6601e733870836f79d42279856667d18578c18753103f7146aa7972cb53203d53022b71043a41357f7063cf6981bf5361bd5844596a23ec70f0095d653066b14f52d00752c67464f29352e2fe5c6,
0x122518622318574a7626067615fc7537387465f474573473e5f073d0da7a222d7a370a2de7082d66ff2b76fd2ae6fa2a944c45244a44a44142b43f42343c41b5910da58f0d45840b95820b15810a83e13853df37d3d43593d23503d134a52503652303251801f51601a5150151f57810ab79533730071730133529b33329a331,
0x103e3d140b42141417e4067a63b903a00169020b0393bc2c86c554f06118000617f6bf4091815ef7a417d6c01836c140717a4151ad5ed7355fb74f73071c1e91561eb1261ef1181ed11773e7254724805d04cc5be49e5ba48f4804ad4201c840e19840a1890a67152287180a548b48c72b21f1c22271b147a72122119547671e,
0x17143d73db7023d16fd6fe7090db7a87171f110a1f310c5b747f47371c7317355ec17a4067a617f6bf4091814151ad4201c840e19840a18903d5305f073d5f474560676100091403e1f43d10db0a71ec1ee1ea1e85fa5ee2297a73b003a00168e2080393bc2c86c554f06118000617d6c018753118578c1836c103d530000914,
0x17377411f271773173573b7495f21901f169f5ec1785f61a02266d82297a75ef7395fb74f73271d1e91561eb1261ef1181ed11773e7254744875d04cc5be49e5ba48f4804ad0a67150a548b48c72b47a72122119547671e22518622318574a7627387465f474573473e5f073d03d53018753118578c00091422a00503e0aa1f4,
0x11a82211a721f1a65fa7a900022a3d13de22c0da2287aa71822318e22117e22717821f1735f37425ef73a5ed7360dc7160e17522251a900022a3d122c0da2285fa7a900103b3d60393cc55407155306b17e0061836a71816a817d6c040d12340710c4111335bd4955b747f5c14a347972040e12b40a11b42015b47371c47d723,
0x12f845746b59a0f03ea39c67279e28b65b33870836f79d42279856667d18578c18753103f7146aa7972cb53203d53022b71043a41357f7063cf6981bf5361bd5844596a23ec70f0095d653066b14f52d00752c67464f29352e2fe5c694b5419155408df5460001bb07500528f7ab1cc6097682247180e07162271aa0dd750223,
0x144a44a44142b43e42243d41c58f0d45840b95830b05800a93df37d3d43593d33523d034852303151801e5170195140141467121497a552b7a07032c544543a5880c73da3723d836a3d636214b55d14d5606671ed6621ea6601e765e1e465b1de1f57810ab79533730071730133529b33329a33129932f29832d2976f82a0715,
0x173a72f73303d53000091422a03e6f90aa71422922c4143d16fe7020dd7ac6bf17e7a640a18940e1984201c85f073f5f474760676373571e73972174b72b47748b47b49a48d4c80a47150a74774151ad40918147171a4077995fb7505ef73a72f7330dc7160e17686081d02287aa0db7a822d78d7082d66ff2b76fc2af6fb2a8,
0x17686081d042279856667d18578c18753103f7146aa7973ec70f0095d653066b14f52d00752c67464f29352e2cb53203d5309155408df5464151ad0001bb0750052295fa3d17ad6bf17e7a640a18940e1984201c85f073f5f474760676373571e73972174b72b47748b47b49a48d4c80a47150a747740918147171a4077995ef,
0x151c02751801e51701914600514b01614901551434a1f57810ab79533730071730133529b33329a33129932f29832d2976f82a07152f845746b59a0f03ea39c67279e33870836f79d22b71043a41357f7063cf6981bf5361bd5844596a22fe5c694b5416591dc65b1df14d56129000a28f7ab28b65b28d79f3e679c22d78b0e1,
0x164f29352e2fe5c694b5419155408df5460001bb0750052295fa0db6fe7ae7395ee7a773271d1e91561eb1261ef1181ed1174744875d04cc5be49e5ba48f0a67150a548b48c72b47a72147671e74a76273874673473e0da7160dd7ac7032c56ff2b76fc2af44543a44142b43e4225880c75840b95830b03d83693d43593d3352,
0x13e03846681f129000a28f7ab28b65b28d79f3e679c0ab79533730071730133529b33329a33129932f29832d2976f82a06fa2a943c41b5810a83d17ad33870836f79d42279856667d18578c18753103f7146aa7972cb53203d53022b71043a41357f7063cf6981bf5361bd5844596a23ec70f0095d653066b14f52d00752c674,
0x10b81ef11858442a5ba48f4412b81f578165d1e265f1e514d5614151ad14701451534840a1895f073d47671e73473e40e1985f47454201c86067611eb13f1ed1405c64b51e91565d04cc48c72b74a7627152f845746b59a0f03ea39c67279e40717a5ed73573071c4724800a67150a54b148272674075470b2dd44d4535900db,
0x17146aa7972cb53203d53022b71043a41357f7063cf6981bf5361bd5844596a23ec70f0095d653066b14f52d00752c67464f29352e2fe5c694b5419155408df5460001bb0750052295fa0db7af7207377414784965f21917002bf40c6c24424314091815870bf5ef7a43d73633d235051b02451601a14800514b02051835b3d4,
0x14201c848272640e19840a1896067617407545f47455f073d0ab79533730071730133529b33329a33129932f29832d2976f82a065b1df14d56170b2dd44d4535900db3e03846681f129000a28f7ab28b65b28d79f3e679c4151ad1470145153486fa2a943c41b5810a83d17ad33870836f79d42279856667d18578c18753103f,
0x100752c67464f29352e2cb53203d5309155408df5460001bb0750052295fa3d47b03c103a0016932100393bc2c86c554f06118000617f6bf4091815ef73973271d4744876fc2af43e4225830b03d335251701b14a00514901f5193593d50b958542b4402b76fe7ae17d6c040717a5ed73573071c4724800a67150a54b11836c1,
0x147747171a72f7330ab79533730071730133529b33329a33129932f29832d2976f82a07152f845746b59a0f03ea39c67279e28b65b33870836f79d22b71043a41357f7063cf6981bf5361bd5844596a22fe5c694b5410dc7160db7af0e17686081d042279856667d18578c18753103f7146aa7973ec70f0095d653066b14f52d,
0x144543a43e4225880c75830b03d83693d335251c02951701b14a00514901f5193591f578165b1df14d56129000a28f7ab28d79f3e679c4151ad14701451534840717a5ed7364091815ef73a47571d73373b40d1915f37421e91055b747e47371c7317376fa2a943c41b5810a83d17ad4201c860676374b72b48d4c80a47150a7,
0x16a22fe5c694b5410e17686081d042279856667d18578c18753103f7146aa7973ec70f0095d653066b14f52d00752c67464f29352e2cb53203d5309155408df5460001bb0750052295fa7b17171f311b1f11191ef1181ed1175ba48a47671e73473f5f118940b6c240e1985f47477397211eb10f47b49a5b94857032c56fc2af,
0x140918140717a47171a5f37425ef73a5ed73672f7330dc7160db7af4151ad0ab79533730071730133529b33329a33129932f29832d2976f82a07152f845746b59a0f03ea39c67279e70b2dd44d4535900db3e03846681f129000a28f7ab28b65b28d79f3e679c33870836f79d22b71043a41357f7063cf6981bf5361bd584459,
0x14596a23ec70f0095d653066b14f52d00752c67464f29352e2fe5c694b5419155408df5460001bb0750052297b20010393e503b3b855b07e54c05a17e0061816a81836c140a1895f073f73571e47748b6ff2b744142b5840b93d47b017d6c04161b34201c85fc75560676374172674b72b4834b148d4c80a47150a747740d191,
0x17810ab79533730071730133529b33329a33129932f29832d2976f82a07152f845746b59a0f03ea39c67279e3de37c6661ee70b2dd44d4535900db3e03846681f129000a28f7ab28b65b28d79f3e679c33870836f79d42279856667d18578c18753103f7146aa7972cb53203d53022b71043a41357f7063cf6981bf5361bd584,
0x148c72b4827262251865eb73173f74f74a7627407545f073d21f1a62211a72231a872e71a00022a0051f471470a2285fb4150a74710db7b37171f313b1f11391ef1371e91561ed1401eb13f5c54ac5d04cc5c64b50a67150a54b148172548c72b48272673f74f74a7627407540da7164141ac0dd7505fa7b10e17686081d01f5,
0x11f31651f11435d34d15c74b31ef67c1ed67b1eb67a1e967948f1d34831b647b19c47718d22c78e6097685fd7565f57485f17400e07160db7b372e71a4704770dd7500008de22a0054236f90aa1f47143e170a2285fb4150a77b47171f313b1ef1371e91561ed1401eb13f1f169f5c54ac5d04cc5c64b522671822d172481725,
0x152d00752c67464f29352e2fe5c694b5419155408df5462297b20001bb0750055fb7b71651f25b75d34d136d78948f1d322c78e6097689155400008de1bc22a4233362280a772f3000e17b679a0e071636d33e0db76636933b36733a36533936333822d1b074d72c4814aa48f4cf0dd7500008de22a4237167085fb0a57b5717,
0x167279e65d1e26611e814d5613e238c66a1f46d22707092d544b44b58e0d53de37c6661ee70b2dd44d4535900db3e03846681f129000a28f7ab28b65b28d79f3e679c33870836f79d42279856667d18578c18753103f7146aa7972cb53203d53022b71043a41357f7063cf6981bf5361bd5844596a23ec70f0095d653066b14f,
0x14cc5c64b522671848172548c72b48272647a72147671e22518673f74f74a7627407547387465f474573473e5f073d0da71622d78b0e17b630127172e71a4157b44704770a67150a57b50dd7502231a82211a721f1a61f57810ab79533730071730133529b33329a33129932f29832d2976f82a07152f845746b59a0f03ea39c,
0x103b3ef0393cc55c08355306b17e7a640710c5b747f47371c7317355ec1783d034840e12b40a11b5140145be49e41914c5ba48f1460057032c55c94ba6ff2b714902844543a42015b48572814b02044142b51c36b5880c71f271774375751835b5840b91ef1371e91561ed1401eb13f3d81961f169f5fe1b73d41875c54ac5d0,
0x17b822d78b2271ab0e17522251a95fb7b72297b23de37c6661ee29000a28f7ab28d79f3e679c28b65b22b71043a41357f7063cf6981bf5361bd5844596a23ec70f0095d653066b14f52d00752c67464f29352e2fe5c694b5419155408df5460001bb0750057b96d82211952231855f47455f073d00022a2282242260db7b8001,
0x103a5f51965f118752b39452738a3d93673d535766e1f766a1f46611e865d1e214d03429000a52337a28f1ed28d1ec14f52d29352e9155403e31b75ff7583e71bd60375d3df1ab5fb7501e91050008de28a0030dd03e1f40a52275b65c45b85bc1ea1ee1ec6677ba71822318e22117e21f1735f37425ef73a5ed7360dc7160db,
0x11050008de0080030dd03e1f40a52275b65c45b85bc1ea1ee1ec28d7bc00618107f18306d55a3e55523cc00018618440f41717e17c0397bb15b5d04c74216c248c72b40e12b40a11b40d12340911340710c41513b74a7631f27176071c61f11193eb39a5be4995ba48a52f04447a72147671e14600573874773473f14b042149,
0x15593e05513c803a0010397bb17d6c017f6bf42015b41614440e12b40d12340911340710c41513b5d04c71f271748c72b1f112974a7635c64b05be4996071c648272647a7213eb39a74075573874752f0445fd1b15f51961460053e13813d936714955a14d55f14b55c6691ef6611e614f52d03d53018753118578c9155401e9,
0x170c22d78b0e17345eb7326aa7972cb53203d53071730133529b33329a33129932f29832d2970a74776f82a033870836f30822b7104596a23ec70f53066b14f52d00752c67464f29352e43a41357f7063cf6980095d61bf5361bd5842fe5c694b5419155408df54647171a72f7330001bb0750da0dd2287bd00618307b181067,
0x13db1a03d71903d317f3df1ab3e71bd3e31b73d17a922671828b65b0020000057b95f774a5ff75860375d21f1735ed73647371c73173722117e5ef73a47571d73373b22318e5f37424797207377432251a95fb75048172573f75148572874375948972a74775e1f57810a47150ab79533730042279856667d18578c18753103f,
0x11b114902c5f11873e138151f3703d535714b55d14d5606691f06621ea65d1e128e00a28d7bc2911ee6677ba1ed1501ef1491eb1471e91055bd6a55b94855c54ab5cd4c15c94b95b747e7002bf6fc2af7082d67102ef70c2e76fa2a944243143e42244a44a45246144e45943c41b5870bf5830b058f0d45970e85930e15810a8,
0x10000dd0a52291f340e7bf0010393e503b3b855b07e54c05a00003c03e40841717f7be0010393e503b3b855b07e54c05a17e00617d6c042015b5d04c71816a81836c148c72b40a11b41614440d12340911340710c41513b74a7631f27176071c61f11195c64b03eb39a5ba48a48272652f04447671e74075514600573473f5fd,
0x10020000057b90095d600752c8df5460001bb0754744883391f40a51f248d7c272b48d4c774a7635d115b6071c84216c240a7c040e7bf40717a5ed7364091815ef73a40d1915f37424151ad5fb7500009140dd03e0a52291f37c171e47748a73473f5bb11b5f11890000dd0a52291f340a7c072147b4997387475bf12b5f5198,
0x13d50b958542b4402b76fe48b5ba48a0001bb0754743391f40a51f248c4775d17c37171eb10f1ef1511ed1505b94855cd4c16fc2af7102ef43e4224524615830b05970e83d334e3e739351701952b7a014600514d04714b0461490451f115952f39b3eb0f059b46b1e91564562f85d04c77144c814f52d67279e28b65b29352e,
0x19140dd03e0a52294211ef7c500a2911dc28f1db28d1da00029228a6597c455a28c00a1480052911df28f1de14d01c14b01b65a34f51634e3d20b014704458242252e39a43f2af3ea0ef6fd48559a46a5b810f4572f91ea7177154c91e915614f52d29352e28b65b0020000057b90095d600752c8df5461ed1171ef1181f1119,
0x122b7104596a23ec70f53066b14f52d00752c67464f29352e43a41357f7063cf6980095d61bf5361bd5842fe5c694b5419155408df54647171a72f7330001bb0750dd1f147b7c66c240e19840a1895f47475f073f73972173571e47b49947748a5bf1285bb11840717a5ed7364091815ef73a40d1915f37424151ad5fb750000,
0x164f29352e2fe5c694b5419155408df54648972a74775e47571d73373b0001bb0750dd2291f17c70c758943a3d81294442c55be49970249a0a47150ab79533730042279856667d18578c18753103f70c22d78b0e17345eb7326aa7972cb53203d53071730133529b33329a33129932f29832d2970a74776f82a033870836f308,
0x174b72b48d7c21f37c10a47150a74771f57810ab79533730042279856667d18578c18753103f70c22d78b0e17345eb73247171a6aa7972cb53203d53071730133529b33329a33129932f29832d2976f82a033870836f30872f73322b71043a41357f7063cf6981bf5361bd5844596a23ec70f0095d653066b14f52d00752c674,
0x16a23ec70f0095d653066b14f52d00752c67464f29352e2fe5c694b5419155408df54648972a74775e47571d73373b0001bb0750dd2291eb7c80b958542b3d41194402b75ba48a6fe48b47671e73473f5f118940b6c240e1985f474773972147b7c640717a5ed7364091815ef73a40d1915f37424151ad5fb7504201c8606763,
0x140d1915f37424151ad5fb7504201c860676374b72b48d7c21f37c10a47150a74771f57810ab79533730042279856667d18578c18753103f70c22d78b0e17345eb73247171a6aa7972cb53203d53071730133529b33329a33129932f29832d2976f82a033870836f30872f73322b71043a41357f7063cf6981bf5361bd584459,
0x157f7063cf6981bf5361bd5844596a22fe5c694b5416aa7973ec70f53066b14f52d67464f2cb53291554043c41b5810a83d13476597c428b65b29352e0020000057b90095d600752c8df5460001bb0750da0dd7c96c240a18940e1985f073f5f474773571e7397214777c347b4995d01575bf12640717a5ed7364091815ef73a,
0x17c14151ad40d19140918140717a2287bd0a47151f57810ab79533730042279856667d0a747733529b33329a33129932f29832d29718578c7173016f82a003f70c33870822d78b48972a47571d47371c36f30847171a0e173474775e5fb7505f374273373b5ef73a7317375ed73672f7335eb73203d53018753122b71043a413,
0x10a57cb79856667d4231d018578c22871803f70722d68d03d53018753100091407522a6ab60660822621e2202222244707ca00617f7be1816a81836c14161b340a1895fc7555f073f74172673571e4834b047748a5c71405bb1171ec7171eb7c81f17c71ef7c51e91055b747e6fa2a917d6c04201c860676374b72b48d7c21f3,
0x13043673053693060008de22a6ab0e172f22c7ce33d36c79a42378e22d1d374c72d6097683633033653043673053693060008de22a0e172f48f7cd6ff32d77e1f47171f10ff0ab47b1ef0fe1ed0fd1eb0fc1e90fb0003ce4711f25b57cc6541f47171f10ff0ab47b1ef0fe1ed0fd1eb0fc1e90fb6f84745b44730003ce4711f2,
0x171043a41357f7063cf6981bf5361bd5844596a23ec70f0095d653066b14f52d00752c67464f29352e2fe5c694b5419155408df5460001bb0750e10a77d01631f07175d34d10a67151f51045b57cc0a57cb0003ce3ed43b47148e0aa1e81ea1ec1ee1f27cf67d18578c56779803f70d42378e03d530187531915540363303365,
0x10095d653066b14f52d00752c67464f29352e2cb5329155408df5460001bb0750e17d104452e39a1466f03ea0ef3d40b859a46a58442a4572f94412b87154cb6ff48e0020000057b947718d5f174048d1cb33870836f78a22c7ce72e71a4707ca22516a22316922116821f1675ea7342276b56097686077646aa7972cb53222b,
0x17150a77d01f27cf1ef67c1ed67b1eb67a1e96793387084831b647b19c47718d0ab5de36f78a22c7ce48f7cd72e71a4707ca22516a22316922116821f1672276b56097686077645fd7565f57485f17405ea73403d53054965618753168d6a122b71043a41357f7063cf6981bf5361bd5844596a22fe5c694b5416aa7973ec70f,
0x170f0095d653066b14f52d00752c67464f29352e2fe5c694b5419155408df5466067610da7d20001bb07503e2261477d479856667d42316518578c1f269b5d34d403f6f31f55da03d5301875310009140756ab48f32c32e3303323340ab7d37160dd7c90e17d10001bb0750da7d200103b3a80393a540410103f6f25b44730a4,
0x147047740717a5ed73573071c4724800a67150ab7d333529b33329a33129932f29832d2976f82a06aa7972cb5320a54cf71730148e72c6fa2a933870836f33f74c76643c41b5810a83d13476597c428b65b0020000057b940e1985f47454201c82287b82251865f073d22b71043a41357f7063cf6981bf5361bd5844596a23ec,
0x12c86c554f0611800061836c103d53018753118578c00091403e40b17c3d403b17e4147d56c24151ad40d1914091815fb74f5f37415ef73973e72573672073271d4804ad4784964744877082d67002bf6fc2af44a44a44243143e42258f0d45870bf5830b03df3783d735f3d334e52303151b02351701940a6d70dd73372e71a,
0x13de5237da56129000a14c00528f1ed28d1ec14b03314903266637952237814f52d29352e28b65b0008de0080031463df7d90441466f052e39a3d41873ea1c60008de0080035f16072277d871d4744867337395b81135ee1810000db0a71f32294097d77254804ac73f74f5c413b5fa1ad0000db0a71f32294157d62106923c1,
0x12251865f073d0da7d222b71043a41357f7063cf6981bf5361bd5844596a23ec70f0095d653066b14f52d00752c67464f29352e2fe5c694b5419155408df5460001bb0752917dc00514955a14b55c14f52d0008de00814614c28d7db00a28f56028d55f2911ee14c00566737a14b03314903214f52d29352e0008de28a003146,
0x14806fa2a943c41b5810a83d13476597c428b65b40e1985f47454201c84151ad5fb74f73e7254804ad7082d644a44a58f0d43df7d91477d403f6c34226f41875310a67150ab7d333529b33329a33129932f29832d2976f82a06aa7972cb5320a54cf71730133870836f33f48e72c74c7662287b82277d86067610020000057b9,
0x16981bd5840095d62fe5c600752c53066b14f52d67464f29352e1875312cb5321bf53694b5419155408df5460001bb0757dd6c240d1914091815f37415ef73973672073271d4784964744877002bf6fc2af44243143e4225870bf5830b03d73603d334f65f1e565b1df40a6d70dd73372e71a47047740717a5ed73573071c472,
0x12287b84226f42277d85ed7350dd73373071c72e71a4724804704770a67150ab7d30a54cf33529b33329a33129932f29832d2976fa2a97173016f82a033870836f33f48e72c22518674c7666067615f47455f073d0da7d243c41b5810a83d13476597c40020000057b96aa79722b71043a4134596a257f7063ec70f28b65b3cf,
0x140f41717e41417c7de1915f374140c6c27367204091814784965ef7397002bf73271d4424314744875870bf6fc2af3d735f43e42251b0245830b01480053d334f14b55d65b1de28e00a2917dc28d7db14d0345237da4151ad5fb74f73e7254804ad7082d644a44a58f0d43df7d91477d44201c840e19840717a03f6c340a6d7,
0x142406e0020716a907353530000c2ff57f0757dd2f757b2fb57d2fd57e2f957c30353794b5419155408df5465850b847671e73473e4827267407541e91051f310c1f56ff0ab4825b747f32d2a16fb48047371c7317355ec17a0001bb3d45900db0a72294073397df00103b7d50397bb03d53018753118578c00091403e3d440b,
0x132d7730003323360aa3381f17e171933577733377633177532f7741f07171eb61c1ed61d1ef61e3397df1f56ff0ab4821f310c1e91053372a732d2a15b747f6fb48047371c7317355ec17a94b5419155408df5460001bb3d45900db0a72294077e07171eb13f1f11191ef1181ed1175c64b55ba48f70b2dd6ff2b744d44c441,
0x13c12c86cc54f0621820061817e403a0014147de0397bb03d53018753118578c00091403e3d43de0e022940b40f41717c17e7e522469c3e22c86cd55907a00003e3de0e022941503b1817e46ff32d77e0000aa1f57e37171eb61c1e961b1ed61d94b5419155408df5460001bb1f21ee3381f01f47e271933577733177532f774,
0x10714157e822869e3ea2c86ca03a0010393cc2c156355b07e55306b03d53000091403e3e041740f17f7e722869e3ea2c86cb03a0010393cc55b07e55306b17e7e517d6c04077e04201c84161b340e19840a18903d5309155408df5465910da5f47455fc7536067610e17405f073d0001bb03e3d43de3e00db0a72297e6210692,
0x16c103d53000091403e3d440b41741417c17e7ea7de17f7e700091403e3d43e040b41741417c40f7e97e21f17e11f513d0ab4af1f313b1ef1373392d63372d43332d15c54ac7094ad48172573f74f5fa1af44a4486d227230000c2ff57f0757dd2f757b2fb57d2fd57e2f957c30353794b5419155408df5460001bb0db0a722b,
0x14077ec00b2c72232c921a2c521769d3e16973d003a0010393e52c35642c156355b07e17e7ea3d80c65884386cd26540f7e903d5302cb53230000c2ff57f0757dd2f757b2fb57d2fd57e2f957c30353794b5419155408df5460001bb03e3d43e044507140b41741417c7eb3e555b07f03800118000603b7d518753118578c183,
0x10da5fc7532231852251862271872211955f474521f1c260676122d78b0e17405f073d0001bb03e3d43de3e00db0a77ed6a41f07e21ef61e1f510e1f310c3392a95b747f6fb48047371c7317355ec17c43c4196c424f30000c2ff57f0757dd2f757b2fb57d2fd57e2f957c30353794b5419155408df5460001bb0db0a722b071,
0x13e040b4170397ee00b2c720f2c92282c52272c32266923bd69e3e603800103b3af4077ec2c156254a05317c7eb4157e841627940a25c6d44516c842907000206f42444c1b444419a44018b22a7182297e603d5302cb53207353530000c2ff57f0757dd2f757b2fb57d2fd57e2f957c30353794b5419155408df5465850b8591,
0x154f56443d4721f37f16ff0ab5ce32d77e0003381f57f07e21ef61e1f16a430000c2ff57f0757dd2f757b2fb57d2fd57e2f957c30353794b5419155408df5460001bb0713381f21f47ef5622c000b17c0062c720f1830622c92282c52272c322618107f17f07e6923bd54e3bc69e3e655a3e51875312cb53218578c00091403e,
0x148c72b74a76244018b5f073d44419a5f47454561c96067610001bb3d40db0a607122b1f27f54cd5d015d0aa78100048d4573391f57f41191f06d15ba48a0a47150ab69b47671e73473e0003d40db0a61f233232c32e3303341f47f37ef1f57f00001bb0711f23387f24d40aa6b85d216548e72c74c76600003c4230db0a654b,
0x117c00618306218106103d53018753130000c2ff57f0757dd2f757b2fb57d2fd57e2f957c30353794b54118578c9155408df54642015b5d04c70a47150ab4d45d216548e72c74c76648c72b74a7620001bb03e4230db0a607122b1f317e54f7f67f332d2f132f2c03352b43312b21f57f43332b37142f97022c66fe2b83387f2,
0x127940a25c6d44516c842944c1b444018b03d5301875312cb53230000c2ff57f0757dd2f757b2fb57d2fd57e2f957c30353794b54118578c9155408df5465850b85910da5f073d5fc75347a72173874648e72c74c7660001bb03e3d43e04230db0a607122b7f771c7317354727f15ec17c43c4196c424f4066c056509054a053,
0x157b2fb57d2fd57e2f957c30353794b5419155408df5465f47455fc7536067612251860e17402271875f073d48c72b74a7620a77ed0001bb03e3d43de3e04230db0717f800b2c35662c15651800061836cc2c92102c720f2c520e6923c117d05f54f7f617f7e740e12b5be4990a47150ab4d45d21651f27f503a0010397ee416,
0x159d4235960db7f97f332d2f132f2c03352b43332b33312b21f57f47142f97022c66fe2b81f37f133870847371c36f30e73173543c4195ec17a6c424f4066c056509054e05f54a05345646817c7e54444374404286de28e17f7e76cc2666c825d4201c84161b340e19840a1892287b822b7f703d53030000c2ff57f0757dd2f7,
0x148b32f2b132d2b07112ee70b2dd6ff2b740a1893387082287b836f31a22b18b45846e45345b44d44c44142406e0020717f80a77ed48e72c47671e22718722518674c76673473e5f073d0735355850b85910da6e029630000c2ff57f0757dd2f757b2fb57d2fd57e2f957c30353794b5419155408df5460001bb03e3d43de3e0,
0x100094a3ce0a644043c22a40b5f00dd7fc05354b3af17c7ea03a00117f7be0397ee03d53000091403e3d43e040b4064084144177fb0ff1f06de5b447a47171a72f73347371c73173748172573f7510003ce43c0dd3360ab7fa7171f51661f16ba1f35cd5d34d41e95c81ef5cb1eb5c91ed5ca0aa7153312e93332d93372b60a5,
0x130353794b5419155408df5465850b85910da5ed7365ef73a5fb7505ff75860375d0001bb03e3d43e00713390a50dd22b7ff71e73473f47748b5f118b6ff2b70003390a50dd22b4407fe7171f10ff1f51031ef0fe1ed0fd1eb0fc1e90fb0003ce1f243a5b57fd7150ab7fa0a548b3372b66ff2b733870836f31a47671e73473f,
0x12dd6d545021f1735ed73622117e5ef73a22318e5f37422251a95fb7500003013e00713390a522c0dd22a44c8007267407554834b15fd1b470b2dd44d4516d52794177fb40a25c6c84294407fe4152724092554076c76d34486c74204531bf44f1b944b1af43f18343d17c30000c2ff57f0757dd2f757b2fb57d2fd57e2f957c,
0x14175f180372b74a76348d4c76071c65d11563eb39a1e871752f0441ed1401eb13f1467125c64b014902c48272651f3707407553db1a05fd1b15f774a00014e6630033e052a1f20a51f41f01ee0dd2278027fb4151ad40918100091403e3d43e05ee5fa41740b4062298017182291b32271b15fc7557417264834b141727a70b,
0x122d78b0e17345eb7325810a83d13476597c428b65b00973029352e8df5290073455850b800003e3013ce03922a0dd0031bb0713e02900a43d441780500103b3a80393a500003c03e54868c40580480140a18940717a22871822718721f1735ed73622117e5ef73a22318e5f37422251a95fb75000091403e3d43e00dd22c22a,
0x13ad51c02751801e69721868f2066ff2b71460052c600b33870814b5ee1495e914d5f12c156236f31a17c0064414291836cc47671e6c925c2c92282c52272c322618107f17f07e73473f40b7ee69e3e655a3e55f18031875312cb53294b54118578c91554914f52d47371c73173747571d73373b47972073774348172573f751,
0x12271b121f1735ed73622117e5ef73a22318e5f37422251a95fb75022d78b0e17345eb73200022a0dd3e04165fd8067171f11191f311b1ef1371ed11f1eb10f1e91055ba48f5c54ac5bd4955b94865b747f1f57e30a67150ab7fa3372c37022c64444365880c73d83686601e728e00a43d41a28d1e06c524e65d35840f3cd407,
0x10ab47a5c71445b51011f280747171a72f7330003ce4040dd43a3e00a441648370a8087171f11421ef1371ed11f1eb10f1e91055c64b55c54ac5bd4955b94865b747f1f57e30a67150ab47a5b57fd47171a72f73347371c73173747571d73373b47972073774348172573f7510003ce0dd43a3e00a448370a1f28077182291b3,
0x103d5309155403d13476597c428b65b00973029352e8df5290073450003ce0dd0713e00a433943a03e30103922a0031bb80b7171f11591f315b0004203ea1f41e81ea1ec1ee5d180a2dd33870870a80836f32a4827267407555fd80644d4516d527994b5419155490003013ce40422a0dd07143a3e05900a44168097150a74b5,
0x15e914d5f12c156256509017c0061836cc2c92282c52272c322618107f17f07e40b7ee69e3e655a3e54168095910da5810a814f52d21f1735ed73647371c73173722117e5ef73a47571d73373b22318e5f37424797207377432251a95fb75048172573f75122d78b0e17345eb73218578c40580454965618753168d6a12cb532,
0x10001be0dd0713391bc1ba0a780c7182271c62291c860676374b72b48d4cc5d180a1ef1371ed11f1eb10f1e91055c54ac5bd4955b94865b747f1f57e30a67150ab7fa3372b56fe2b87152f844042745746943d41a5840b959b0ef6c524e3d48053eb39a4073ad2915e852f04468f2066df28d1460052c600b4213fe14b5ee149,
0x172f73347571d73373b03d5309155408df5290073450003ce0dd0713e00a433943a03e30141703980e7fd1f31010003ce43a4045b580d0071b90d31b70bd1b50ad1b30a458f44758742e58341f58141844b2d64432bf43f2af43d2a97094ad7014966fd4876fb48047371c73173747571d73373b47972073774348172573f751,
0x153700200000565a3e70e959745e4532ef7114c348972a74775e3e30e259345644f2e770d4bb4857287437593d10a958141843d2a96fb48047371c7317371ba80c1bd68507541357f40f1bf53694b54129352e00973017f7be4092556c742043f2af6fd4870a67150ab47a5b580d40580454965618753168d6a12cb53247171a,
0x143a03e6d530180f72b48d4cc74a7637152f86071c94574695d180a59b0ef3eb39a52f0446df28d1460054216c014b5ee1495e914d5f117c0061836cc2c922818107f22a80b69e3e655a3e514f52d18578c1f57e31e91055b747f1eb10f5b94861ed11f5bd4954797207377431ef1375c54ac48172573f7514076c72ff57f303,
0x144b2d67094ad48172573f7514076c72ff57f1ba80c1bd6851bf53607541357f40f4532ef7114c348972a74775e44f2e770d4bb48572874375930353794b54143d2a96fb4800a67150ab47a5b580d40580454965618753168d6a12cb53203d5309155408df52900734547171a72f73347371c7317370003ce0dd0713e00a4339,
0x15321bf53630353747171a72f7331bd68507541357f40f94b5419155408df5290073450003ce0dd0713e00a433944d43a03e81000618307b18106717d0535593e05513c854b3af03a00103980e17f7be41627941527240d26040925518578c6c742043f2af6fd48747571d73373b6cb42f4432bf7014964797207377436d3448,
0x136d69922916e3012474043aa03e8101bd6850754136f929f57f40f94b5415496561875319155408df5290073450e17345eb73247171a72f7330003ce0dd0713e00a43396c244d43a81100c30180f6d44512ff57f5910da2fd57e2fb57d2f957c2f757b1ba80c0a67150ab47a5b580d40580403d53054965618753168d6a12cb,
0x13e00a443a3398144760a67155b41020ab5cd1f25b733729e36d69922916e3012474043aa5496561875319155408df5290073450e17345eb73247171a72f7330003ce0dd0a46c21bc6f803f8136851bc70607541457e4111bf53694b5419155408df5290073450003ce0716c243b8124760a67155b41020ab5d91f25b733729e,
0x122b8157557417265fd1b448380822a80941727a30000c2ff57f2fb57d2f957c1ba80c0a67150ab47a5b580d40580403f8132fd2762f727370b2dd59144f6d545044d8116f929f03d53054965618753168d6a12cb5321bf53630353747171a72f7336c34101bd68507541357f40f94b5419155408df5290073450003ce0dd071,
0x174775e0001be0dd0711bc1b81ba36f81871933777d33577c0003380aa32c32e3303321f38170e71b86df59745e44f32e43d30e45333336e70822b8151bb0da1b70d81bf53673173774375974775e00094a0dd0713e01bc3385918160d31b86df58f44744f1b944b1af43d17c5ed7365fb7505ff7580001be0dd0711bc1b61ba,
0x12fd57e2fb57d2f957c2f757b1ba8191b90d95918163398141bd68507541357f40f6c341030353794b5419155408df52900734547171a72f7330003ce0dd0713e00a443a81a0e659745e1b68154531bf22a70836f8181bf53660375d00094a0dd0711bc3381b81ba8190e61b66df59745e44f32e43d30e453333731737743759,
0x11f46d05c84bc5c04a65b848947571d73373b47d72373b74b48572874375918753130000c2ff57f0757dd2f757b2fb57d2fd57e2f957c30353794b5419155408df5460000dd0711bb3e03ce32c32e33033233403f33658058a5825924830ab81b80d5b447a4052470aa81733377b33177a32f77932d77830000c1f27f22ff57f,
0x136765c3573d81963d41875f47475f073f73972173571e47b49947748a5bf1285bb1180000dd29228a2270030a51ef81c00618508118308518107217f05a55a3eb17d05355d3f35553da54d3bb41727a54b3b441827f41026b4082546d545040624e6d64586ce4406c642144d1466c441a44e14d44613443e1145c74b643c7fa,
0x15f37422251a95fb75022d78b0e17345eb73203d53030000c2ff57f0757dd2f757b2fb57d2fd57e2f957c30353794b5413e10db54965618753168d6a12cb53291554028b65b71630245846f59c0f83ec70f00973053066b14f52d00752c67464f29352e8df5460000dd0711bb3395903ce43b81d00a28d1e62911e228f1e1660,
0x17150ab81b00200048272600565a5930e15830b058b0cd7407555810a83372ff3e71bd3e31b73d317f3db1a05fd1b13d11784236a022671803e80422916e0a747733529b33329a33129932f29832d2974042466f82a06c281222b1705f774a5ff75860375d47171a72f73321f1735ed73647371c73173722117e5ef73a22318e,
0x16cc54f0620009143d440b03e03b18381f00b2c92102c720f6923c12c55672c356654f0612cb5320009143d440b03e03b2c018181e00618505718105517f05454a3b340724f6c541943d2a96fb47e5b61051e87171ef81c18308017d07d55b3ec4162791f11421ed1401eb13f6d44511f31025c64b044c8005b54751f57e30a4,
0x16ff2b31e913e1ef14147671e73473e47a7217387460001f01f40a75c61f20db3338247150a74a30a54b05c01315c71420003e047c3db4830aa1f18238070a54b170b2da1f377c0003ce3e00dd48343a33582243d06e00258a0ce0757dd0000723db6cf4460701bb82100514b03714903600014e14614c5258202106923c12c8,
0x178c00091440b03e17c03b2c017e2c88280441466f052e39a0008de3eb3d50080038277171f16ba1f31455d34d45c74b61ef5cb1e95c81ed5ca1eb5c948272674075448e72c74c7660000db1f433033232e41732c0ab82673573071c5ec17c47248043c2a80000db33922b0a76fb8257171eb1261ed1175be49e5ba48f7032c1,
0x10071bd6851b30a41b90e70754411b70cb1b50ca58141859745e58b43e1bf53600094a43c4524461ba07182a00103f3c40393e540a2b54162db6fe48b70a4b103d53091554d54e06055b07e47671e73473e48272674075400033703a17f0db0a582920f2c600b6923c12c55672c356654f0611800061836cc1875312cb532185,
0x155e08856108a56409156609747671e73473e47a72173874647e72473c74d48272674075448672974475b48c72b74a76248e72c74c76644018b5f073d00033703a17f0db22b0ab82d0a21bc6e557e41307482b07182a00094a0db22b40443c43a4524461ba82c6c906e0021bd6850735351bf53600094a0db22b1ba07007482b,
0x13f54073ac6a94006a33f469b3db6933be4056686ab7988df6e903800142115c41b14f41313540b11c42316503f5d933577c33377b33177a32f77932d7781f27171f16ba1ed1271eb1161ef1411e913e5d34d45d14cd5cb4be5c34a85bf49f5bb4915c74b61f578003d5302cb53207353594b54191554d54b05454e060556075,
0x173a72347c4a65c11324113d469921e3db3763d034c4531bf51e02c51501543b17060375c43d17c1480055eb73114704474672a5ed73514b03f14d03072e71a52e39e4884c573071c52839152037747047a00870f3d521167464f53066b5cd1534726d93eb2393e522f3dd2205b51013ed23f2c864829352e14f52d00752c41d,
0x12c941182f2876db45d41c3f95960e96a42333e639666e1f729000a28f1ea28d1e96633723db8216ce26c4103d62c86ca03a0010393cc2c156355407155306b29352e03d5309155408df54606e0020757dd0000724464521bb30107040f41703e28a00517f82e00207141806f4245800a95850b80757dd1ba82c4471a35f7749,
0x16993d741182f29352e8df54606e0020757dd0000724464521bb30107018428a00517e03b2c983045d6da2875960e941c3f83e639656008b66e1f718000629000a18307317d07028f1ea28d1e95543d866337269921e3db8216ce26c29352e1875319155408df54606e0020757dd0000724464521bb30107018428a00517e03b,
0x136532c36932d7437271eb1471ef1495c94ba0008de1f41f01f222c0a748436c43c6fa0da3668326dc22a79a0e07160dd74336330b73672073171b4784954734815bc11f5b710736532c36932d0008de22c0a774236c6fa0da3661ed8312876db45d41c3f95960e96a42333e639666e1f729000a28f1ea28d1e96633723db21f,
0x141041c03e18003b83471822316921f5cf2215d05ea7340e07160dd74336330b22b78622978422778322578273631d73130c36683236532c7437270008de1f41f01f222c0a748436c43c6fa0da83371821f1672295d322b5d42255d22235d12215d02276b55ea7340e071636f30d0dd73773071c47247f5b61051e87171ed831,
0x12911f728f1f666337266f3960040000037d828b65b0093a43e71bd3db1a03ec1cd00752c29352e53066b14f52d5f073d6067616087650008de5f66020db22783522d2c800b6a03f12c156255d08217c0062c723118308c17f0712c321b2c52126a53f95613f85553d66993d76953c91875312cb53218578c0009144193e240c,
0x165b0038270093a43e314a3ea1593ec1625d24ce1f06d15c94b95d04c70a471500752c29352e53066b14f52d8df54648e72c74c7664581d16087653d47f51f57f43387f24561c960676148c72b74a7620001bb0db22b1f20a607170d4840aa83700a28d1e92911f728f1f666337266f3960002923da3e628a00583600a28d1e9,
0x11e95c85bb4910aa8374857283332c132f2c03312e132d2df7437577022c670c2e71f57f45fe1b93d47f53387f244e45747671e73473e48c72b74a7624561c960676144419a5f47450001bb6d70db22b1f20a60718386a54797207002bf7376a644242e5860c05bc1213d636265e1e428e00a2911f428d1f266b38c00400028b,
0x128f83b6213367e130000c2f757b2f957c2fb57d2fd57e2ff57f0757dd30353794b5419155408df5461f57e33337760001bb0aa1f10a533883a7171ed1271eb1161f11431f51461ef1411e913e5bf49f5bb4915c74b647671e73473e47a7217387464827267407540000db44d1f23e10ab8397171f111a1ef5cb1eb5c91ed5ca,
0x173e0093a43ec1625d24ce48e72c74c76653066b14f52d00752c8df54a0001f10a50db2271ba3390711bc1b228d83e72573f74f4804ab5fa1ab5c41390001f10a50db2277093df83d71c73173547247e5ec17a6fa2a70000db0a53375b722940783c03914682052638d52438514d56066b1f36691f014f52d0008de3e10053e3,
0x11b90e01b70cb1b50ad59345658b43e58341f44f2e74472cd43f2af70d4b97054a26fd48548572847d72347571d74375773b7497337395fe1b75c814a5f61a05c01315ee17f5b81113e238c3da3723d235166a1f26621e965a1dd1bf53694b5419155400040000038273ea1595d04c748c72b74a7623d41195ba48a47671e734,
0x138c3de37c66a1f46661ee40a2b56fe48b4202f67144c803f6c34222ff7164cf1875319155400040000038273ea1595d04c748c72b74a7623d41195ba48a47671e73473e0093a43ec1625d24ce48e72c74c76653066b14f52d00752c8df54a4072a76fb47e47371c7317355ec1783d01090001f10a53370db2275b729183f007,
0x174075418578c03f6c34222ff7164cf1875319155400040000038273ea1595d04c748c72b74a7623d41195ba48a47671e73473e0093a43ec1625d24ce48e72c74c76653066b14f52d00752c8df54a0001f10a53370db22717c28d8402e54183ef70d4b903a82955c08348572817e7a67437574152d45fe1b75c814a70983d3e2,
0x10db2275b78413d655407203a0011800060397bb18379217f7be4192e54112cb4092ad70d4b97054a26fd48548572847d72347571d74375773b7497337395fe1b75c814a5f61a05c01315ee17f5b81113e238c3da3723d235166a1f26621e965a1dd03d53040a2b56fe48b40e2c370249a47a7217387464162db70a4b1482726,
0x16c04072a76fb47e47371c7317355ec17829183f3d010929352e03d53040a2b56fe48b0ab4914202f67144c818578c03f6c34222ff7164cf18753191554028b65b0040000038273ea1595d04c748c72b74a7623d41195ba48a47671e73473e0093a43ec1625d24ce48e72c74c76653066b14f52d00752c8df54a0001f10a5337,
0x13d40dd33722b44142084473f0dc7165f11870e16b50008de0da3d473422784382052438514d5606691f014f52d0008de3e100514628f8423d603a82955407117e0061816a81836a74112cb40d2bd7054a27016a547d72347972073b7497377415f61a05c01315f21905bc1213da3723d63626621ea65e1e428e00a28d84017d,
0x10235140140000063d03d63eb1478456da1b400730128d2ff25a2fd2592fb2581b90b71b70b61b30eb6de4656c842558442459a46406e0020756e507182a1bd6261bb83a3392f94561c960676374b72b48d4c87152f60735351bf53694b5419155408df54a1f57e34531bf60375d43d17c5ed7364471a35f774a0001f10a50aa,
0x16c384900a2911f428d1e928b1d928f84266b38c66337265934929352e0008de3da3e23e13d01460058485f82f800c30124f6c54172f75715800a430353794b54100091417d4071bc0742fe2fc2fa43c06f2c91b38472806d74553006da5920de00094a0742fe2fc2fa44e06f4191b584600000339a00936400534852f04451b,
0x145907584b6cf59d4721bb7b907400206f40d0718126c384940580400400068d6a15496560038273cf6980093a43ec1623ea1593d41191875312cb5320735351bf53630353794b54191552f00752c53066b14f52d00003c03e4234595bb5d15d38de43b1f184a00c3012462ff2442fd2432fb2422f92412f72400003023ce404,
0x130353794b55447671e73473e33377b33177a32d77832f77900007122b1bb06f28a0db0051f30a584d4c15cc15448972a41c28674775c6da45c7102ef6021bf3388170ab4915ba11c40a25c6c842544018b5f073d47671e73473e33377b33177a32d77832f77900022b30106f0db1f30a545384c6cf59d4721bb7dd0001be423,
0x142444018b5f073d3ea0ef59a4644561c960676100752c8df54600007122b1bb06f0080db1f384e4a25c013347d72341026b73b7497042cd6ce43c5f61a344643e58a0ce3da8363e70e959745e45384c29352e8df5463388170ab4915ba11c40a25c6c842544018b5f073d30000c2f957c2fd57e2fb57d2f757b2ff57f0757dd,
0x11470143df0d551534858f4473d10a944b4455814186d327143d2a94157e86fb8250a67150a584d3388170ab4915ba11c33377b33177a32f77932d77829352e28b65b47671e73473e40a25c6c842530000c2f957c2fd57e2fb57d2f757b2ff57f0757dd30353794b5543e00da59044c44c1b45fc7530040000038273d40b8584,
0x11f384e0040000038273d40b83ea0ef0093a453066b14f52d3ec0f759c46c4581d160876500752c8df5461ba0071b30eb59a4644561c96067611b90b71bd68507542b1b50c358843344419a5f47451b70b658442444018b5f073d1bf53694b55400007122b06f3010db0a784f00a28d7db2911ee14d03428f84266737c52337b,
0x144c5884335844244581d14561c944c1b444419a44018b6087656067615fc7535f47455f073d1bf53694b55400007122b06f3010db85000a28d7db2911ee14d03428f84266737c52337b1470143df0d551534858f4473d10a944b4455814186d327143d2a94157e86fb8253e00da59044c44c1b45fc75329352e28b65b3387f2,
0x144242e5860c05bc1213d636265e1e428e00a2911f428d1f266b38c3e30e259345644f4541f06d16d78380a47150a784f1f57e30040003387f20ab8390038271f384e28b65b0093a453066b29352e14f52d00752c3ec0f73ea0ef3e00da3d40b88df5461ba0071bd6851b30eb1b50c307542b1b90b71b70b659c46c59a464590,
0x185372b48d4c874a7637152f86071c945746459b0ef3eb8273d40b85844244407fe8df54600022b06f0dd1bb0080030a53398526988df5463ce0a01ba6dd0096be57e40c1bd68544a1ae44219243e18243c17b43a16f0755dd5fa7525f27445ee73c5ec7385ea7341bf53694b55400022b06f0e18516a54797207002bf7376a6,
0x152e5b580d0097300073453e70e93db0ce8df5463cf0a140524759745e58b43e1ba82a57f40f6c34104531bf4471a343f18347371c43d17c47171a43b17060375d5f774a5ef73a7317375ed73672f7335eb7320dc7160db85094b5540e185100007122b06f30185481733377b33177a32f77932d7781f27f20000711bb0aa338,
0x171a72f7335496563cf6981875319155408df54600022b06f1bb0080dd3390031f40a71f340b3e185548f5bb11947671e1f06db73473f40b25d6ff2b75f118b6c94284414245850b83d535765d1e229000a28f1f028d1ef1e91056683815b747f3e081a0a67150a58526fd2ae3388531f57e30020000ab47a00583628b65b293,
0x13eb8455890c61468203d93673d736014d5616611e865f1e529000a28f1f028d1ef66838152438000752c14f52d3d13476597c428b65b29352e1e91051eb10f1ed11f1ef13740710c5b747f47371c7317374091135b948647571d73373b40d1235bd49547972073774341513b5c54ac48172573f75103f3aa4051025b5476471,
0x11835ef73a5b547647171a72f7331e91055b747f47371c7317371eb10f5b948647571d73373b1ed11f5bd4954797207377431ef1375c54ac48172573f75100022b06f1bb0080dd3390031f40a70da3d485680a4216c25d04cc40e12b48c72b5be49e74a76347a7217152f86071c97387474574647032c55f519a59b0ef445433,
0x17207377431ef1375c54ac48172573f75100022b06f1bb0080dd3390030aa0a70da8577264834b574075570b2dd5fd1b45c714444d44c4177fb5910da3e185503f3aa41513b40911340710c40510240a6db1f27171f11195ba48f47671e73473f6ff2b75f118b4414245850b85496563cf6981875319155408df5466fd2ae43f,
0x17152f86071c928c00a4574642911e228f1e159b0ef65c3573eb8273d485629352e30000c2f957c2fd57e2fb57d2f757b2ff57f0757dd30353794b55428b65b5496563cf6981875319155408df54647171a72f7336fd2ae43f1835ef73a1f57e31e91055b747f47371c7317371eb10f5b948647571d73373b1ed11f5bd495479,
0x11bb0080dd3390030aa8598273ea0ef3d40b859a4645844244561c944018b6067615f073d8df54600022b06f1bb0080030db8584256c925c4406db40b6c240e12b5be49e47a72141513b40d12340911340710c7387471f27177032c55f519a03f3aa42080a1f11594454334056fb5d04cc5890c648c72b3d936774a7636611e6,
0x173347d72373b74b48572874375948972a74775e6fb2a81f57e30040000038590ab85a6f929f43d17c5ed73643b40c57f7061bf5361bd6850757dd94b5543cf69800752c8df54600022b06f1bb0080dd33940585b29e40480d3367fa5b447a47171a72f7330003ce43a0dd43c6f80ab85a8570a67150db8580a585200022b06f,
0x113100029228a0055c05cc1f185c8363e71523db1311f08331f31025cd4c25c14a35b54760a67150a54cf48e72c74c7670db7657173016091d145946d6e12954236a003e80436d78822d78b0e185129352e30000c2f957c2fd57e2fb57d2f757b2ff57f30353703d53028b65b54965618753168d6a12cb53291554047171a72f,
0x173b91554c3388170ab49147648d5ba11c33177a32d77832f77933377b0001f303e30140b4144064210a722b06f0dd85f72b48d4cc74a7637152f86071c94574655d115b6df28d00022b06f3010dd3390a71f342085e3d503800169821f03b3b82c86c455407154c05a03d53000091403e4084103db40b17f85d8363e71523db,
0x15501b30a45814180001be0a73390db22743c1bc0711ba1b81b68620a91ba80c5814180700021bd6850735351bf53600094a3d10a733906e0dd43c07486131a44118c36e5d45f174000073522b0e186072147b49e7387477032c55f519a4454345bf12b6cd26540f6c240d1234091135bd4955b948647972047571d737743733,
0x12ef7042cd45245e44643e5960e658a0cb8df5500000a73390db2270711b78631ea66337228e00a3db1a02911f428d1f25f774966b38c73a7233e31b747c4a45ff7577042cd74272844643e4844bb58a0ca70c2e71b400744e6df29352e28b65b0040000038273ea1c66067613d41875f073d0097303cf6bd60876500752c8df,
0x173e7254884c34844bb4804ad7102ef70c2e77082d645245e44e45644a4475960e75920e058e0d31b88621b78631bb0a958141829352e28b65b0040000038273ea1c66067613d41875f073d0097303cf6bd60876500752c8df5500001be3d10a73390db22743c1bc07186483560375c5f774974672a73a7234884c347c4a4710,
0x152c8df55040a11b40e12b0003396fa5932f62f82fa2fc22a0db1f30a722706f5bb5bf60286600618307318106c18506417f06017d0905543d95533d354f3c45646f68df5500006071862273d540b40f41003f86500a28f1f628d1f22911ee66f39666b38c66737c3e71bd3e31b73df1ab60375c5ff7575fb74f74672a742728,
0x13d03485fe1b752303151b0235140143e238c3d23511467db66a1f26671ec65f1e365a1dd41113328c00a5c14a314d0432911f728f1f647d72352b39566f3963da19f73b7493e71bd5f683530353794b54f48c72b74a76218753191554c29352e28b65b0040000038273ea1c66067613d41875f073d0097303cf6bd608765007,
0x172c74c76600033922a1f30a70db06f3d130003f8694344442c56cd26570249e40f12c0003391f30a747b06f3015be8684654562f86df28d7144cc42115c0003391f30a748d06f3015d08674654562f86df28d7144cc42115c5d179303f86530000c2ff27e6d745544f2e770d4bb4857285fb1aa5f318f7437573df37d3d7363,
0x11b760a1b56092fd6602fb65f2f965e1840062f72891b30eb18305618105517f0546de46559a46454a3b34562f840710c0754721bd0f97144cc5b747f59c46c5d115b47371c45830142140417d0907317357164d35646f65ec1788df5505d31642266f44236c31bf53630353794b54f18753191554c60676148c72b74a76248e,
0x158b43d1b46b16ce26800094a06f1b20741bc4462fb86c0071bb57c1b95781b75752f800c1b56da1bf53630353700094a3001b20741bc2f62fe2fc2fa86b0071b90e01b70cb1b50ad59345558b43d58341e6d627e6ce26a6c62531bb57f1bf53600094a06f3e33db1b20741bc44e4463d343e2ff86a57f1ba0072fe00c1b960b,
0x145245d44d44c5960e65910d803d5301875312cb53291554c48272674075429352e28b65b0040000038273ea1c66067613d41875f073d0097303cf6bd60876500752c8df5500003391f30a70db06f2276db18418240b40f1b786e3d603a0015540720397bb18000603d53018753100091418418240f41741003e17e17c86d0ca,
0x13bd03800103b3af2c156254a05317c86d40710c17f85d5b747f40911347371c5b948673173547571d5ec1787337393d03485ee17f5140143d235103f8651467db65a1dd41113328c00a5c14a314d0432911f728f1f647d72352b39566f3963da19f73b7493e71bd5f683560375c74672a4161444884c35c64b57102ef70b2dd,
0x18df5502267182291c82231852251862211955f474522d78b0e17405f073d21f1c260676100033922a1f30a70db06f3004202fd87000b2c32162c92082c720f2c520e6963cd68f3ae6923bd03800103b3af2c156254a05303d5302cb53200091440b40f3d103e40617d86f00b2c32162c92082c720f2c520e6963cd68f3ae692,
0x12c56ff2b71836a34454342ff25b4414251b957a1856601bb57e6da2836d627c6cd2626c92591bf53694b54f03d53018753191554c47671e73473e47a7217387463e01b15fc75329352e1b30eb07546b1bd0f159a4644562f87144cc5d115b48c72b74a76228b65b0040000038273ea1c63d41870097303cf6bd60876500752c,
0x173b0db87100103b3d60393cc55407155306b17e00617d86f40710c5b747f41113347371c5c14a373173547d7235ec17803f86973b7493d03485f61a05140143da3721468426621ea28e00a2911f428d1f266b38c3e31b75ff7577427284844bb70c2e744e4551816015920de1b40071b786e40e12b40a11b5be49e5ba48f703,
0x14ba47448647a49c5b81135ba11c0001f35bf40940b5c95c15d300522a0a787200a28b65b28f1ea2911f428d1dd00973029352e66337266b38c65b3513cf6bd8df5503db1a03e31b73d317f2266d82211952251862231855f77495ff7575ef7392297d76087655f47455f073d73271d4744865b81130001f340900522a0a7743,
0x194a4464410744453001b206f87465a3e71bd3e31b73d117860375d5ff7585ed7360dc7160e16b529352e8df5500000050da2278735502267188de6b622d18d22918a2215d021f5cf2235d12255d25f17400e07160db8710dd73b36731336331136932136531f74c72d73a72374272873271d73872247648d48e4d147c4a3484,
0x14061f38784c848c72b7152f874a7636071c90000dd33922b0a545687726c30000c6cf8212ff57f2f757b07353530353700094a3db4114460740702fa2fc2f81bb8760a91ba82a58141800094a3d143c44645207187586b2ff57f2f757b1ba0071b50c32fd2591b90b71b70b62fb86c5884336c84255844241bf5361bd685000,
0x144e6f832c32e3303321f20ab8795441840068de69718304f18107a17f07917d0785483aa5583e303e6c241513b40d12340510240911342085e5c54ac5bd4955b54765b94860a67150ab4825b710b47171a72f73347371c73173747571d73373b47972073774348172573f75118753191554900022b06f0dd3390a430140b40f,
0x112f5c14a347d72373b74b5b54760a67150ab8793332d17092d544b1af5fb7503312b97012be4431935f374232f2aa6fd2ae43f1835ef73a32d2a16fb2a86f929f44f1b95ff75843d17c5ed73643b1705eb73247171a72f73300022b0dd3390a41f23e044c87a69b33529c1f514d3ce85a5c84bc4857287437590000dd43a43c,
0x140640f17e87d00618505718305618106c17d05f54a3b35533d354f3c40001863d040b40640f17e03f87c71e47748f73473f6ff2b75f118b00022b0dd3390a75ba44087b72648380774075570b2dd5fd1b43cf1001f07171e91055b747f47371c7317371eb10f5b948647571d73373b1f57e31ef1495c94ba4857287437591ed,
0x122b0dd3390a75be44488055d28e00a14a0052911e814902866036751c36614f52d29352e28b65b28d7db0008de00800314614c3d987f3b303e7e754b05417e87d0003d03d43e040b41791440640f87e81e1800062c120517d05368f3b018381f54b3af03a0010397ee18578c03f87c03d5301875310009143d03d43e040b417,
0x15c94ba4857287437591ed12f5c14a347d72373b74b5b54760a67150ab8793332d17092d544b1af5fb7503312b97012be4431935f374232f2aa6fd2ae43f1835ef73a32d2a16fb2a86f929f44f1b95ff75843d17c5ed73643b1705eb73247171a72f73300022b06f0dd3390a41f23eb88172147b49e7387477032c55f519a000,
0x11195237da3d58271478451bf53630353794b5549156463d71215bd4954797207377433df1395c54ac48172573f75114f52d28b65b1bb85900200000565a3d110a29352e3e71525cd4c248972a74775e3e314a00752c8df54a0097303cf1001f07171e91055b747f47371c7317371eb10f5b948647571d73373b1f57e31ef149,
0x10a74453ea88372b48d4cc74a7637152f86071c900022b0dd3390a75d04568822656cc43440f87e40a25c44488040724f41627930000c2fd2595bf1296c84252ff2772fb2753d987f2f92746c54172f75715800a41b20071b90b71bd68558442407545344087b1b70d81b50d76d444d59044c44c87a3e138052582014d0345bb,
0x152d1bf5364471a35f774a2fd2622ff2636cc4341b50c31b90c51bb0c600200000565a3d110a5b747f47371c7317373e71525cd4c248972a74775e3e314a5c94ba48572874375900752c1bd68507543a58843394b54191554067279e28b65b0097303cf1005b547647171a72f73329352e8df54a0001f13d822b0dd3390a406f,
0x17374471a35f774a48572874375948972a74775e0001f15be22b0dd3390a406f0a78843813e087a1f386730086b2fb86c2f72896691ef28c00a2911e244d44c65c3575910d83d41191b60075ba87b48c4cb1b30eb4416c67142f96de46559a46445688228f1e766136851c02714600514d04714b0461490455d115952f39b14f,
0x11836021856081b287444087b40710c4051023018685bb11942015b1f28813d58275d015a3ea8831bd68500200007543a47a49d00565a5496560097305884337022c63e71523d110a3cf1003e314a4448805cd4c25b747f5b54765c94ba00752c29352e03d53018753194b5419155408df54a3d912a47171a72f73347371c731,
0x173000752c1bd68507588668d6a12cb5325496563cf1005b547647171a72f73318753143b1705eb73203d53094b5419155408df54a0001f122b0dd3390a70a40718878044040a203f5d757e4131bc6e51bb7dd00003c22b43a54868c07588629c3345cc3ce85a0001f10dd43a43c6f80ab8856c017c00617f5fd03f3aa181600,
0x16c74206c34101ba80c14f52d1bf53630353743d17c5ed73643f1835ef73a4431935f374244b1af5fb75044f1b95ff7584531bf60375d6f929f5b948647571d73373b3d71215bd49547972073774328b65b00200000565a3d110a5b747f47371c73173729352e3e71525cd4c248972a74775e3e314a5c94ba485728743759009,
0x14694216c245688240e26540a25c59b0ef5d16b26cc4384448806c842944087b3eb84552f0445170195890c65bf1295850b85bb1191468203d93673d535714d5616611e865d1e229000a41527240d26040925528f1f028d1ef4076c730000c52438066838103f8132ff57f2fd57e2fb57d2f957c2f757b3e081a6d34486cb42f,
0x11215bd49547972073774328b65b00200000565a3d110a5b747f47371c73173729352e3e71525cd4c248972a74775e3e314a5c94ba48572874375900973000752c1bd68507588668d6a12cb5325496563cf1005b547647171a72f73318753143b1705eb73203d53094b5419155408df54a0001f122b0dd3390a70a488828d6de,
0x158442448c4cb2ff28b2f72891b30eb44087b7142f96de46559a4645bb1194568823e13813d53575d16b26691f065d1e13eb84552f04451701928e00a14687f2911e828d1e614d02a66036751c3663d81291bb8595be88406e0020718870735351bf5364471a35f774a0ab8856f929f43d17c5ed7365b948647571d73373b3d7,
0x14cb47648e7142f96fe2b84568774407fe0a488800200000565a0097303e71523d110a3cf1003e314a5cd4c25b747f5b54765c94ba00752c29352e8df54a47171a72f73347371c73173748572874375948972a74775e0001f122b0dd3390a788987a44d44c1f38675910d730086b1b40072fd2591b90b71b70b62fb86c6c8425,
0x183b6621ea8df54a0e18510001f122b0055b406f1bb3e328f88c55d28e00a14a0052911f428d1f214d03c14903a66b38c52738b14f52d29352e28b65b0008de0080051463e288b65a3e70e93e30e23d18751ba82a59745e59345629352e94b5419155400008de43c44644e45200507188a8273ea1593d41195d04c75ba48a48c,
0x143347b4995890c65bf1293d936b51d02814800514b02051835b3d40b85844244407fe33883a0a47150a74ac0ab47a48172547171a73f75172f73314f52d8df54a0001f122b0055b406f1bb14614c65c6605c50dd88d8230ab47a48272647d72347171a74075573b74b72f7330dc7160db7535fd1b444d44c5910da3da3723e1,
0x11f122b00800506f1bb14688f00514902814b02051c36b51835b3d80c63d40b858843358442444419a44018b5f47455f073d0da7160dd88d5c41393de37c6661ee6611e865d1e229000a28d7db14f52d29352e28b65b0e185128f88c3e288b5b50ff3cf6988df54a0001f122b00800506f1bb14614c88e7475f519a739721445,
0x100118286d0397bb03d53018753118578c17f82e30000c2f957c2ff57f0757dd2fd57e2fb57d2f757b30353707353594b54100091428a0051bb07045240f41703e44641017c8911a34462cc5f77497044a173a72300022b0db3390a547d89000a29156128d55f14c88e28f88c3e288b29352e28b65b5b50ff3cf6988df54a000,
0x11bb41045203e4064210dd8947264834b174075570b2dd5fd1b444d44d6d527941789140e2656cc43444489207185430000c2f957c2ff57f0757dd2fd57e2fb57d2f757b30353794b55400022b33944600591428a06f1bb41045203e17c0dd0a589372147b49a7387477032c55f519a00022b3390dd0a54448928302c86cc03a,
0x155400022b3394460059143ce28a3eb06f1bb41045203e40642189587b4414256c925c5bb11b40b85f41513b5c54ac0a67151f28810a58934817250ab85a73f7516f929f43b40c57f0a043d4166c524e30000c2f957c2ff57f0757dd2fd57e2fb57d2f757b30353794b55417d6c003d53000022b3394460059143ce28a3eb06f,
0x157c2ff57f0757dd2fd57e2fb57d2f757b30353794b5546f929f43b40c57f0a000022b3394460059143ce28a3eb06f1bb41045203e40689689141627940e2656d444d6cc43444c1b444419a5fc7535f47450da7160dd89417d6c00e174c5f71a203d53007185430000c2f957c2ff57f0757dd2fd57e2fb57d2f757b30353794b,
0x100022b33906f0dd0088de0051bb41089947f5b610c0a67151f288147371c73173700022b33906f0dd0aa3eb4070a489885e0a67151f28810a58774574656df28d00022b33906f0dd0aa3eb30142089785e0a67151f28810a58770ab85a0dc7160db7616071c94574656df28d42189543d4166c524e0e174c5f71a230000c2f9,
0x13483d10a95814176c424f40689607353507188a4531bf60375d44f1b95ff7584471a35f774a18578c03f3aa40585b42089730000c2f957c2ff57f07588668d6a12cb53254965618753103d5309155402fd57e2fb57d2f757b30353794b5543ea39c67279e28b65b29352e0ab85a3cf6986f929f43b1705eb73243d17c5ed736,
0x15f774a43d17c5ed7363ea39c67279e28b65b00973029352e1bd68507588668d6a12cb53254965618753143b1705eb73203d5309155408df52900734594b55400022b33906f0dd0053ce0a589a21b2c26d36993d72c983003a0010393fe17f0542c156256509054a05317c8930a48984192806d74555920e23e288b147014515,
0x138c3de37c14d56166a1f46661ee29000a14b02d14902c28f1ea28d1e951f37166337240e26540a25c4208973db87603f3aa30087441089940585b2f957c1b30eb2fd2592fb2586cc4341ba6c659a4646c84254448924568774407fe1bf53644b1af5fb7500ab85a6f929f14f52d07188a4531bf60375d44f1b95ff7584471a3,
0x12f83d16c489c4254406db6c925c40b85f4208976fd2ae43f1835ef73a1f57e31f18891e91055b710b41513b5c54ac48172573f75100022b33906f0dd0aa3eb1f30a740603e0da30189b00103b3ef0393cc55c08355306b17e7a640724f6c54175800a94192804152723d03486d74556d34465140145920e258e0d51460053e2,
0x10071b30a45814176c489c3d03485140141460053e238c14d56166a1f429000a14b02d14902c28f1ea28d1e951f3716633721bf53630353714f52d29352e28b65b1bd6851b70b61b90b75844242fb2582fd2596c842500094a06f43c44e0050088de0741ba3004412f83da89d00c2ff24d2f72482fb2582fd2590003023006c9,
0x13001bc0a71f31b38a000c2ff57f2f757b30353700094a3000742fa2fc2f81bb89f35400889d5173503db26a3d32538df5476cf43d6c741e2fe6da58a0ca5820ad1b40071bf5361b70b61b90b72fb2582fd2596c84251bd68507542b58442400094a06f43c43e44644e0053004412f81b21ba89e27e6d74552fe6da5920de1b4,
0x10a41b289e44f1b94471a343f18343d17c5ff7585f774a5ef73a5ed7360dc7160db6c91bb89f1bf5363035370e18512fb2582fd2596c84251bd68507542b58442494b55400022b06f0053004412f88a115b4216c05d088217c00645746418160018360217f5fd59b0eb18753118578c91552f03d3b200022b33906f0dd03e406,
0x100514b5ee1495e914d5f114f52d00018417d2c88de28a2c18a37a052a71214b5ee14d5f11495e914f52d1470148df52951534800734b00000518417d2c83d08a27a052a71214b5ee14d5f11495e92c95fc17c00618560818160018360217f5fd18753114701491554014f52d5153488df5473d189c2fe00c6c54172f7571580,
0x15312cb5329155408df8a51bd58194b5343032566c62500000053002f91b38a672f6571d83ce34529252b0065290000058df8a500a2915e628f5e328d5e02c200b2c18a328b65b0093a43ec3a114600553066b14b5ee14d5f11495e929352e14f52d0000052ca18417d2c62c82c48de8a400a28f5e228d5df2915e529352e146,
0x154100091407522a0dc5ed0aa6fb2298a93017164cf3387080a471536f33f0a748045984b47371c48e72c4221cf73173574c7666087651bf53600094a07522a5ed0aa6fb2290db8a87340e07165eb1670db6d821e71800022a22c0dc2202222242262288a78a42c55f32c95f82c75f517c00618560818160018360217f5fd187,
0x11752251765ee73c5f17405f27445f57485fa7525fd7565fe75a60275f60976818578c00091422a0dc5ed0aa2280e103e4228ab00618305618105517f05400018617c18454b8aa3a503800154904f03b40718200656667d17f66817d66718166918578c4231d040416d03f5dc6097685ea7340e07160db8a803d53018753194b,
0x12ae70c4b87044a16fc4840a47150a76ec4841ba4831b647c1a447718d4741841bb7dd5ee73c5f17405f674c5fd7565fe75a0001be1bc0750aa0e13391b222d8ac68971766a33870848f1d34881c04841ba4831b647b19c47819447718d47418447217d4801b047068d36f78a22c8a72276b58df6e903d53094b541221174223,
0x16e51bb7dd2211742231752251760dd7361f57e30009141bc0755ed0aa6fb8af0a458141c1b28ac43c2a833870836f78a22c8a72278ad1bf53622b6e51bb7dd2211742231752251760dd73600094a1bc0755ed0aa6fb2280e18ae6b58df5500000e12278ad0071b90e01b70cb1b50ad59345a58b44258342344e2e64462cc43e,
0x10750aa3395818b084b4583014221643388171f27171eb12632d2f11ef1181ed1171f110a1e91055d24ce7164cf5be4997144c85ba48a5b747e0a47150a748047371c48e72c48c72b47a72147671e3d017773173574c76674a76273874673473e2268a70da71622d78b0e18ae2298a93332a43312a332f2a21bf53694b54122b,
0x13a43ec3a153066b14f52d0008de0053d53d93e11468b27db14d55f0008de00814628d8b183560375c5f774974672a73a7234884c347c4a40a67157102ef7042cd0a548b4524614464416ff2b75970e458b0c944142b1b20075846e61b90a71b70a61b50a547671e73473e1bf53694b5419155408df5501bb7dd0000db2271bc,
0x15419155403cf6980093a43ec3a153066b14f52d8df55000022700522a1bc0758b56e61b90a71b70a658542b58041b44031a43d30e1bb7dd0001be7357301bc07536f8b441b43d2a95818b00002270db1bc0750aa6fa3398b300514902814b02051c36b51835b14d5616611e865d1e229000a28d8b128f84229352e28b65b009,
0x10093a43ec3a153066b14f52d8df5501f57e30002270052911bc0743390aa43c43b8b68b36fb8af0ab7d333529b33329a33129932f29832d2976f82a033870836f8b443a4136aa7972cb53273473e48e72c74c7667317355ec1783d03485140141468b23e01b15fc7533d81965f47453d41875f073d0da87357f7061bf53694b,
0x140c03d53007353530353747671e73473e47a72173874648c72b74a76248e72c74c76654965618753168d6a12cb5323d03485140141468b23e01b15fc7533d81965f47453d41875f073d3de37c6661ee4857287437575fe1b73e238c66a1f448972a74775c6021bd3e639666e1f70da87357f7061bf53694b5419155403cf698,
0x13d13e348447c1bc0743391f443c43a5801b81b60a58b70071b50de1b70e61b90d359345659745e58f44744f2e74532ef44b2d670d4b97114c170983d5c814a5cc1521f07171f31641eb1261e91561ef1181ed1174236c35d24ce5be4995d04c75ba48a03e8040a47154048491bb0a91b30a40a78646c281258141807000206f,
0x124f4052471f114a5c14a230086b5c94b92fb2757042cd2fd2622ff24d70c2e76d445144643e6cc4386c54196c341044e6e044c2dd4442c50706ce06f6c870a4b170249a5ba48a03d53047671e73473e47a7217387464827267407545890c358a0ca5910d72f75722f95731b40071b30a41bb0a91bf53694b5410009140db548,
0x13d141840640f41740b03e8ba82817f0832c92082c120555d3ef68f3b00009143d141840640b03e17c03b8b900103b3d60393cc55407155306b17e86d03d53018578c00091440f41703e17c1824108b800103b3d60393cc55407155306b17e86d18379217d86f18578c41113341914c40a11b03f3aa1f26d141627940e265407,
0x15419155408df5500002270052911bc07433922a1f443c1ba1b50a78bc15b4214045d08675646f630086960676148c72b74a7623d03485140141468b23e01b15fc7533d81965f47453d41875f073d0da8738df55000022700533922a0a706f1f303f8bb06b17e7bb5523cc03800103b8b917d86f18578c03d530187531000914,
0x170d4bb0735351bf5360093a43ec3a153066b14f52d47671e73473e47a72173874648272674075447371c7317355ec1783d03485140143db3736631eb51f02b1468b23e01b15fc7533d81965f47453d41875f073d4857287437575fe1b73e238c66a1f448972a74775c6021bd3e639666e1f70da8735890c35910d72f957394b,
0x13d81965f47453d41875f073d0da8738df5500002270052911bc07433922a0aa43c5801b81b68bd25c30089d6c84254402b76fe48f5bb11b40b8ba03f8bb41614440e12b5c64b55be49e40710c41914c70b2dd7032c51f271744d44c4454331ed1501e91051ef1491eb14706e00244f2e75cd4c25b747f5c94ba0718641f169f,
0x148a0a47150a78bc2f95732f75725910d75890c31b40071bf53694b54147671e73473e47a72173874648272674075448e72c74c7665496563cf6980093a43ec3a153066b14f52d1875319155403db3736631eb51f02b4857287437575fe1b73e238c66a1f41f57e343b8b61b30a41bb0a93d03485140141468b23e01b15fc753,
0x129352e14f52d00752c3d50640095d58df5441848aa17d05f0003d118603f54b54e8be6c303e8ba40724f42216441614440e12b40a11b41914c30086b1f26d15c94b92fb2751f11302fd2622ff24d70c2e76d44515c04a06cc4386c541944e6e044c2dd4442c547c8b70706ce5d24ce06f6c85c64b070a4b15be49970249a5ba,
0x143a43c0718c04806fa2a947371c43c8647317350700025ec17806f8bb2266d80735351bf5363388170ab5d933177a32d77832f77933377b2231852251865f073d2211955f47451bd68594b54191554c0003d11f303f0050db2280a707422a8bf00514d01714b01614901f14701e51434a5193590040000033476597c428b65b,
0x15319155498df54600022b0da0713011bb03f8c37150a787b0a57fe4414256c925c5bb11b33881733177a32d77832f77933377b0001f30aa22b06f3010dd40a8c289f2fd57e2fb57d2f957c00094a0743001bb8c186b2fb65f2fd6602ff24d2f72481b30a43012476c54195814186c34101bd68594b5410003d1914405185074,
0x152c53066b14f52d67464f29352e8df54600022b0711bb0e18c400617d09017f06b18306218106118509a5644035523d254e3c33ed0f842128e40f26640b25d59d46f6df4686cd4376c94284591d24571ca44519b44118c6097686077645f57485f17400e07160dd7325ea17043a4106c22474043aa54969756640a4236c3187,
0x12ae3388530ab47a5b580d4052476c34103cf0a157f40f43b1705eb73247171a72f73343f1835ef73a0dc7160e18c400022b0da0713011bb4408c504414682014d02152e39e52438751835d00870f3ed0f83eb0f03e10db3d50b959d46f59b46759144f5854274591d24571ca44d1b544118c6097686077645fd7565f1740007,
0x11a35f774a43d17c5ed73644f1b95ff75800752c8df5463388530ab47a5b580d4052476c34103cf0a157f40f43b1705eb73247171a72f73300022b0713011bb03e0dd4063d58c77264834b174075570b2dd5fd1b400022b0dd3390a544c8c61051e86db5b747f1f18890a671540b25d0a57fe6c942847371c7317371f57e36fd,
0x117f6bf17d6c040e26542028d6cc4386de4694448924568775910da0a481a5890c63e13813d93676691ef6611e628c00a2911e228f1e159b0ef65c3573eb82703d53018753129352e18578c9155494092556c742043f1835ef73a41126c6cf43f4152726d344844b1af5fb75028b65b00200000973000588a4531bf60375d447,
0x15463388530ab47a5b580d4052476c34103cf0a157f40f43b1705eb73247171a72f73340a25c6c84295850b83d58c74076c743d17c5ed7364531bf60375d2ff57f30353744f1b95ff7580dc7160e18c403f8c34408c53008c10757dd94b55400022b1bb0710da0a58c83e003a00155807b0397bb18286d4162796d445144c8c6,
0x140e26559b0ef6cc4383eb8455890c61468203d936714d5616611e829000a28f1f028d1ef6683815243803e07ff44489245687714f52d29352e9155403d18754092556c742043f1835ef73a40d2606cb42f3d70c058742e4431935f37424152726d344844b1af5fb75028b65b00200000973000588a4471a35f774a00752c8df,
0x147171a43b17060375d7437595ff7585fb7505f774a5f37425ef73a5ed73672f7335eb7320dc7164408c503f8c336d7883035372ff57f3008c10757dd94b55400752c14f52d29352e9155408df54622d78b0e18c400022b1bb0710da8ca8804454385bf12b6cd26500022b3010710dd3390a71f358840e8c928d4216c26de469,
0x11ef1f28336683815243801f18893e081a0a67150a58c86fb2a840a25c3388531f57e36c84290ab47a00200028b65b5850b85b580d0097304152723d70c040d2604092553d58c74052473cf0a100588a3d18756d344858742e6cb42f6c74204076c76c341057f40f4531bf48572844f1b944b1af4471a344319343f18343d17c,
0x173a5ed7365eb7323035372ff57f3008c10757dd94b55400752c53066b14f52d67464f29352e03d5301875312cb5329155408df54644018b5f073d44419a5f47454561c96067610da8ca00022b1bb0710dd8cb8824574695d115b6df28d4216c240e8c959b0ef3eb8455890c61468203d936714d5616611e829000a28f1f028d,
0x156667d3d58c718578c59c0f86aa79703f3aa0020003ec70f28b65b5496560097304152723df0d53d70c040d2604092554052473cf0a159745e00588a3d18756d344858f44758742e6cb42f6c74204076c76c341057f40f4531bf44f1b944b1af4471a344319343f18343d17c43b17060375d5ff7585fb7505f774a5f37425ef,
0x142040f4063d841417e40b8cd00b2c92192c32162c720f2c520e6963cd6923bd03800103b3af2c156254a05303d5302cb53200091403e40f4063d840b17d8cc28d4216c26de46940e26559b0ef6cc4383eb8455890c61468203d936714d5616611e829000a28f1f028d1ef66838152438040a25c3e07f96c84294227985850b8,
0x148f5b747f5c94ba1ed8310a67150a548b6ff2b76fb2a833870836f31a36d31947671e94b5419155404857281f57e30008de43c3d444022a40a22c0da7424723660aa7358cf7a014d02114b02052a39851835d00014e3d43e60098ce00103b4010393bc56409254f06118000617d8cc1836c103d53018753118578c00091403e,
0x18355f073d0da8d02251bb22119d22319e0008de5b443c3d444022a40a5f66028d11892287185f073f2278437358cf0ab47a36731d47371c21f17347171a7437597377437317375ed73672f7330dc71622119d22319e22d78b0e174c0008de5b443c3d444022a40a5f62240da8d07171f311b1f11191e91051ef1491eb1475ba,
0x11735ed73621e7180dc71622d78b00022a0da2282262242222200e08d471822d78b21f1c22211952271872291890e17402251862231856067615f47455f073d0003d422a40a0db8d36d82291792251765ec6d70da7162271bc0dd75d6028d10e174c22319e22119d0008de5b443c3d44403e622a40a4065f68d26d8229189227,
0x152c53066b14f52d67464f29352e1875310735353008c194b5419155408df5460757dd5ec7380dd7325ea7341f57e31ef67c0001bb22a2280e14710aa47e48248a48c3391ea1e81ec4585b48d67171f31021f11004042463ce0a06c240d57e40c3008c194b5419155408df5460757dd0001bb1f41ea1e81ec1ee5b443b06f8d5,
0x118647647a48c03f1841f30a78d700618107f17d09018307717f08f1855d555a3eb00870f5644035563dc5623fd03e8ab41727a3ed0f842128e41326d41f2884232966d545059d46f6df4686d14436dd4636e147007000206f8d54572f94552f044d2de4492ce43a29f7154cb7134c670b4b47074a76f84780a67150a5473007,
0x148f7cd22b8ca8df5465ec7385ee73c5f27445f674c5fa7525fe75a60275f6077642255d23693062235d13673052215d03653042278ad0e07160db73e73571e0dd73372e71a0001bb5b50710aa47147648247a2288d800617d09017f06b1830621810615644035523d254e3c342115c40f12c40b11c5d14ca5bf49c5bb48d000,
0x110b5c04a05c84b75b647c0a47150a78d71f27171855d51f167800870f03e8ab3ed0f842329659d46f6e147045930271766a48d1cb4881c04841ba47c1a447819447418447217d4801b036f78a22c8a700752c53066b14f52d67464f29352e1875313008c194b5419155400757dd1e90fb1eb0fc1ed0fd1ef0fe1f57e3338853,
0x171622b8ca0db73e73571e9155408df5463653043673053693060dd73372e71a0001bb5b50710aa4714768da0010393ac03b40754b8aa56667d17d66718578c40416d4231d003f5dc40617903d5301875315ea7345ec7386097680009140e12298d900618107218308517f08317d0535553da55d3f354b3b441013241814b406,
0x16f94756fe48b1f27170a47151f10ff0a74761ef0fe1ed0fd1eb0fc1e90fb1f57e30000aa4774703ce0720743015845b58dc8a722d18d0dd7322211682278ad22b8602235d12255d25f17405ea73436731736931873471f0004772280e18db8d84831b647b19c22c8a72298d92278ad2215d02235d12255d25fd7565f57480e0,
0x14414241f57e35f774a60375d47171a72f73347371c73173747571d73373b47972073774348172573f75148572874375994b5415496561875319155400000aa73547a0dd22a8de3ce3d93ea3d43e05f048d48358059a5845905b406f8dd00206f4240714104402b743b2a06c224733881740410133377b33177a32f77932d778,
0x10020000097303cf16c5eb73200587300734b0dc7160db7467397210000aa47747a0e022a3d02271bb8de7fb40911341513b40710c03f3aa4161441f27174056fb5c64b51f112a1ed11f1e91051ef1491eb1477152f870b2dd5bf49c5b94865c54ac5bd4955b747f5c94ba3387080a67fc40a8d136f31a44d44c45746443d415,
0x18c15880c75810a80757dd1f57e373471f22d78b47171a72f73348172573f75103d53054965618753107353594b5419155405f11873d535765d1e148c72b74a7636071c63eb84514687f14d02a51c3663d71905f37424827267407555fd1b13e13816691f028e00a2911e828b65b28d1e66603673d81965f474729352e8df550,
0x10000711f33393014740a54098df2d67094ab44a4485c413b6d22724147eb17d06a5533cf03a0010397ee40a11b40f12c4162791f27176d44511eb13f03f3aa1f112a1ed1271e912544c8001ef81c5c64b05ba48a4052475bf49b0a481a6c34107022c643b81d44443633885307000206f8dd5b58dc5910da5850b859b0ef300,
0x15f11870e18ad0003d40dc2278e481e2c156500003e9143d440b03b1818e381e1800062c120517d05368f3b054b3af18753118578c18381f00003e91417e3d440b03b4068e22a96fb47e43c4195b610c6c424f0000711f33393010a54724078e100618106c17d06a00018618418217e5528e02af6fd48543e4205b81136c6255,
0x10000db94a3393ec0a50740708e86d10a47151f57e30ab4911f111947671e73473e0003d40db0a61f25bb8e771822d17d22516a22316922116821f5cf22b6dc2298d95ec7385ea73436330b47371c0009147302260e18e66d822b17c22917a2211952251862231855ed7355f47455f073d00040743d7312260db8e573d0da716,
0x10a507444644e0718ec0061816cd17f6cb03a0010398ea5f47450e17405f073d03d53018753118578c1836cc0000db91403e40f4172292c817c8eb06b17e7bb5523cc00018618440f41717c0398ea00617f56418156618753118578c00091403e18217c2c38e946c59d0f706e0021ba6ce0735354583017164cf48e72c74c766,
0x12fd57a5850b71b80071b70cb1b50ca2fb26858b43e6cf43f1bf5361bd6851bb8c100094a18417d4410742c83cf0713001b22f64468ee3a453066b00869814f52d8df5463ec8e81ba6ce0000db94a3390a50743cf0708ed6df1b90e01b70cb1bb8c159345658b43e3018e11bf5361bd68594b54191554c0001f347243c407339,
0x15814180001be0711bc4414451ba43c00914e1b82ff8f000514701e14d01714b01614901551935e51434c3d425a3d189c2fe86b6c84292fd57a2fb5792f95785850b73035371bd6852f724800094a0710744413006c41b200914e1b98ef01e14600551935e14b5ee1495e914d5f100869814f52d3d425a8df5472fe86b6c8429,
0x11ba30043c22641000914e8f21a12287185f774922b89073a72347c4a25c01332231852251862211955f474521f1c260676122d78b0e17405f073d0000db1f33390a57052264118f10071b50c31b70b65884385844296cd2636c925a3d936e3d535e51c02751801e14600514d01714b01614901551434c3d124d6c54191b30a4,
0x114b04614904552f39f14d02e14702b3ea23851e3756a84023db21f5650906993d717c8b803a0010394056ab23e1836a32c85b62ff8f01b98ef1f116236b33c3ed3a453066b8df52a33577c03d5301bf5365d216518578c03f6c31875311bd68594b54191554c6c54191b30a458141800074d1f342307107444140f445417421,
0x142015b5d04c748c72b74a7625c814c5cc1540000db1f33390a50710a62fe17d41941d4702298f586b2fb6912fd6931bd6851bb5462ff5470000e094a0740718df3002f61b222b8f46c744f2e74532ef70d4b97114c148572848972a74375774775c5fe1b86021be0000db3023390a50712fe4074195c941d5cd43c2298f3005,
0x13cf03b7058df8f85771b80071b35711b75741b55721bf5361bd68500094a0741ba2f78f700c2fb5f62fd5f72f95f51b28f43035371bd68594b5412ff5470000e091407407103b8df17d2c722b3002f68f671c4726b973173543c8f35ec17a30353794b5414066c003f6c34221645d24ce48e72c74c76618753103d53091554c,
0x12251860e17405f073d03d5302cb53240e12b5be49947a7217387464161445c64b048272674075442015b5d04c748c72b74a76218578c03f6c31875310708ed07584b4583017164cf4221645d24ce48e72c74c7661bf53694b54191554c2c321b2c521c6993d70a74a447d4a05c11324118f12276bd6087650000db1f33390a5,
0x11f21f05d28fa7171f16ba1e915e1ef5cb1ed5ca5d34d41eb5c90aa7150a748032f2a23312b23332b300048f4721f40a41f26ff6fb8f98e573071c43c4194728e16c424f3008f62f78f722a7b82298f54714735b510141c3f94058046a423168d2022c600b4186d34066c02c156217c8b85496ea1836cc2ff5471bb5462c9545,
0x17300e18fe00000583600382728b65b00752c29352e0008de3d53eb3da3e60088fd00c2ff5fb2fd5fa1b20071b70cb1b50ca2fb2682f926758b43e6cf43f1bf53630353700094a9141ba1b81bc03b07130017d2f62c94468fc5b72291a130126c0009141f21bc36c3365f66ce4118fb7171ef1611ed1601eb15f1e915e0001f4,
0x100000382700752c0000088de3d03eb3d53d290155d28e00a14a7a02911f114d0386693845253833e18b252a71228d1dd14901a14701465b35151735051534800400000382700752c14f52d29352e28b65b0000088de3d03eb3d23d93d59006c644018b4561c944419a0001be5f56071ba1bc06f5f122b8ff8e62278ad000914,
0x178c9155400008de0052911490e003e22903b2c017c2c89035672c400b1800062c92192c72182c32162c123418306d6963cd6a83ff5523cc1875312cb53218578c0009143d840f03e17e42117c03990256129000a14c00528d1dd14901a28f1e714b02914702765b35151735066136a51d3693d990014f52d29352e28b65b004,
0x107217f05a5593df5553d554d3b74151ad4111a14091815fb7505f774a5ef73a0dc7160db7455f519840f3cd69821f69721969020b3da3713d936b3d235051e02c51d02851601a6611e869c2253de37c6661ee0001861842290e003917c2c900529114990400b2c75ec2c55eb17e0062c38e91816cd1836cc1875312cb532185,
0x15593df5553d55513c74151ad4111a140d1915fb7505f774a5f37420dc7160db73d69821f6942145f11893da3713d636140b3bd51e02d51a02569321014a0053d58b21875310e18d99155403d836951c90514f52d0008de18422903917c2c900514c3e169d14814690600514b02914702700014e14c14851c90500618307b181,
0x114990414d56166e1f766a1f46681f16661ee65b1df03d53018753118578c0e18d99155400093a43ec3a153066b14f52d0008de03e22903917c2c900529190800618108b17f08318307b5613f755d3ee5593df41d1be4191b84151ad60375d5ff7585fb75000018618422903917c69d6a16a50dd90700618307b17f071181067,
0x137552a3980003da3e63d914e00990b65b0093a428a8363ec3a129352e53066b14f52d0003da3e68de00590a8ea4161b340e1985fc7535f474500018618422903917c0db9097bb17f6bf4161b340e1985fc7535f47450da7160dd9074093b669120a3d33525170191469066a42336a022e69c2253e63963e238c3e03843de37c,
0x145744107490f7171e90fb1f310b1ed1071f15cc1ef5cb5b447a5b64821eb5c900040647047233432e1f43320ab90e7171ef1081f15cc1e95c81ed5ca1f35cd5b64821eb5c90aa7150a74ad3372d33312d032d2cf0004724144803340a432e1f470990d0315223781467d90000088de3df00390c90514d02e14904151d36e51e,
0x106f9137160db7650dd7326091cf5ea16e0e18d90009144054222299128044040a203f5d757e41307468503d53094b54154965618753168d6a12cb5320009143ce43a1bd9110a21bc7060001be4043ce57f91086b2f72891b30eb2ff25a30125c2fd2592fb2586de46559a4646c842506e0021bd68507353500094a40a3d4070,
0x11bf53694b5412299124236c303e80454965668d6a12cb53203d5301875319155400008de3ce43a4055eb9156e61b90f61b70f51bb8da58542759d46f0001be1bc4710aa4764585b54400719140071bb89f1b30e430124e2fd24b2fb24a2f92491b90a71b70a61b50a559645b6c44165804151bf53600094a1bc07440643d453,
0x147471766a6f929f48f1d348d1cb4881c04841ba4831b64801b047b19c47819447418447217d3387084778db60976860776460275f5fe75a5fd7565fa7525f57485f27445ee73c5ec7380ab5de47068d36f78a0e08d40db6f422c8a722716b22b16f0dd73222516a22316922116800752c07353500973007541357f7061bd911,
0x12fb24a2f92491b90a71b70a61b50a56c441658041506e00207191443c2a86fa4815b710b4073b454a0583d03485140141468b20040000038273ea0943e00813d806e3d406356440355a3eb5523d254e3c31848d742115c41714540f12c40b11c1f27cc4412b85bf49c5b44785d14ca5c74b35bb48d6ff48e0a67154593020a5,
0x10033d465d9193813e08026691ef6621e928c00a52b0402911e228f1e11466f065c35714f52d1ef81c28b65b29352e8df5500001f40a50dd2270080031f21f03d59188fa1f11630001f43ed1f25d291772c74c76648f4d30da7160a67150dd7330a547472e71a0000e06f80aa7165d24719160071b36081bb89f30124e2fd24b,
0x175d5f774a00752c8df5500001f22271f41f00dd0a591b80252b3943e138166e1f66691f06621ea14f52d3e71bd1ef81c0020000058730db83560375d5f774a00752c28b65b0097303cf16c5eb73229352e8df5500001f22271f41f00dd0a528f91a7db14d55f14701e28c00a5193582911e228f1e129352e28b65b0008de008,
0x11eb12674a7635be4996071c647a7213eb84573874714671214903a5f519652b39452738a3d936766e1f766a1f46611e829000a28f91a1ed1175ba48a28d1e047671e65d9197348433d59181ef81c14f52d29352e3d11785ed7363d71905f37423e31b75ff7583e71bd28b65b0020000097303cf16c5eb7320058730db835603,
0x11e81ee0a79207150a74ac0ab47a5c41375b50fe0004704800a41ef91f7171ed1581eb1575d191c0001f21f41f04744780a41e848d1ee91e7150a747f0ab47a5b61055b50fb0004704720a41e991d7171ed11f1eb10f5bd4955b94860a67150ab4cd1e91560001f21f41f04744780a448d1ee5d191c1565d04c71e871748c72b,
0x192383560375c5f774974672a73a7234884c247c4a35cc1505c012f8df5500002270db0a71ed9227171ed1071eb1065b64820aa7150a79201ef91f1e991d0a591b48172547972047571d47371c47171a73f75173774373373b73173772f7330001f22271f41f00dd9217171ed11f1eb10f5bd4955b94860001f21f41f0474478,
0x18fa0e18ad00752c29352e8df5500001f22271f41f092400a2911f428f1ea28d1dd66b38c66337265b3513e31b73db1a03d317f5ff7575f77495ef73974272873a72373271d4844ba47c4a34744865c81475c012e5b810f29352e28b65b0040000037d86067615f073d0097303cf6bd60876500752c8df5500002270db0a71eb,
0x15ff7575fb74f74672a74272873e7254884c24844ba4804ac5cc1515c81495c41371ee7171eb9231ed9221e91055b747f47371c7317355ec1783d03485140141468b20040000a67150037d828b65b0ab4d400973048e72c3cf6bd3e01b13d81960a56d174c7666087656067615fc7535f47455f073d3d48e40da7160dd9215d2,
0x157f70607181a1bd9110735351bf53694b5410009140a40dd3ce3d43e044144d45743a9273aa03e7fb4152d440529e4072a74092ad4162db40a2b50009145486f86fa6fc7083d46ff3e070b33792670836f3083392a000094a72e6f822a43b92500a28f1f628d1f22911ee66f39666b38c66737c3e71bd3e31b73df1ab60375c,
0x100973000752c3357776f94776fb48047371c7317376fd48747571d73373b7094ad48172573f7516fe48f47671e7348430db83560375d5f774a8df5500a67150ab47a5b50ff3cf16c5eb73247171a72f7335bb1190002271f10a40dd3d428f9280071b30eb1b50d71bb0b81b90b71b70b659a46459044c58442406e002075413,
0x12dd4402b73387193379267144cc48c72b74a76370a4b56071c65d16b24827263eb84552f0445170197407551460055c71425fd1b114902c3e138151f37014b55d14d5606691f06621ea14f52d32d77332f7743317753337763d11785ed7363d71905f37423db1a05496561875319155405b91103d317f5ef73a002000005873,
0x14206c54196c34101ba82a6cb42f07000206f92907541357f7061bd9114442c54562f84532ef44b2d64472cd4432bf43f2af43d2a943b2a04402b70735351bf53694b5410009140a40dd3ce6f86fa6fc7007047087103d46ff3d83ea70371533992a0b81ba6c65844240001be3d44414574451bc06f9292a043a9274562f844c,
0x16fd48747571d73373b7014964797207377437054a447d72373b74b7094ad48172573f7517114c30a67150ab47a5b50ff3cf16c5eb73247171a72f73348972a74775e0002271f10a40dd3d492b6c240a25c42028d40e2656c84296de4696cc43840d26041527240925540724f03f8135850b859b0ef5890c63008c16d34486c7,
0x11f46611e829000a28f9286fe48f28d1e047671e65d9197348435bb11914f52d29352e32d77332f7743317753337763d11785ed7363d71905f37423e31b75ff7583e71bd5496561875319155405b91103d317f5ef73a28b65b0020000058730db83560375d5f774a00973000752c8df5503357776f94776fb48047371c731737,
0x12a74092ad03d5300009145486f86fa6fc7047087153d870370b33792c6c203f3aa40e2c34202f64152d440d2bd40529e4072a74092ad40a2b533671933992a7144cc48c72b74a7636071c65d16b270249e3eb84552f04451701947a72114600573874714b04214903a5bf1295f519652b39452738a3d936714d56166e1f766a,
0x171c3d117847171a3cf16c60375d73f75173b74b5f774a73373b5ef73a7317375ed73672f7335eb73200752c29352e1875310735351bf53694b5419155408df55032d77332f7743317753337760002271f10a40dd92d3e003a00155807b0399021828b817f6bf17d6c003f3aa4162db40e2c34202f64152d44112cb40529e407,
0x147a7217407557387475c71425fd1b15bf1295f51963e13813d93677144cc6691ef6611e648c72b28c00a74a7632911e228f1e15d11596077d865c3573eb9015f01883d492b7094ad7054a46fd4876fb4806f94773357770a67150020000ab47a28b65b0058735b50ff5496560097300db83548172547d72347571d3d317f473,
0x169f0037d80a67150097300ab4913cf6bd47671e5ba11a60876560676173473e5f073d3d48e40da7160dd92d0e18ad00752c8df5500002271f10a492e0071b70d81b90c51b50c31bb0ef1b30eb59044c58843359a46406e00207541357f70607181a1bd91144c2dd4442c54562f843b2a033871933792c70a4b570249e482726,
0x140a25c4222954118765970e85800a93008c12fd57e2fb57d2f957c6e046d6c84256d444d6cc4341ba6ce06e00218753107353594b5414442c570249a47a72173874644c2dd70a4b14827267407544402b76fe48b47671e73473e4583017164cf48e72c74c7660009140a528a0050db3d133943c0744463e63db07092f000005,
0x19310d31b88b71b70cb58f44758141858b43e07092f4857287437575fe1b73e238c3da3723e779f66a1f26621e954965618753128b65b0097300da8730758b51bd9119155408df55022b17b5ec17847d4a14472cd0002271f40a53ce0053d133943c43a44a70428d93089117d86f40724f03f6c345345b6c541741627940e265,
0x153594b54128b65b0097304562f87144c848c72b74a7624442c570249a47a72173874644c2dd70a4b14827267407544402b76fe48b47671e73473e4583017164cf48e72c74c7660758b51bd9119155408df55022b17b43d2a96fb47e47371c7317350da8735b610a0a492e5ec1780002271f41f13ce0053d133943a44a28e704,
0x194a0a50db3390744473da0709327a617f82e41527240724f03f6c36d34466c541741627940e26542028d40a25c42229558e0d55800a93008c16e046d6c84256d444d6cc4346de4651ba6ce06e0020718754532ef7114c148972a74775c5cc1526021bd3e63963de37c66e1f76661ee29000a28d9304472cd29352e187531073,
0x19324532ef7114c148972a48572874775c74375747d4a05cc1526021bd5fe1b75c11303e63963e238c3db37366e1f766a1f46631eb94b5419155408df5500758b522b17b43d2a96fb47e47371c7317350da8735b610a0a492e5ec1780002271f41f154800551e3d133943a1bc4472919330cd58a43b1ba6ce06e002073535000,
0x13017164cf48e72c74c7660da8730a492e0002271f128a0053d133907428f93572347c4a273b7495c01315f61a03da3726621e928c00a2919334462cc70493129352e0a492e54965618753128b65b0097300da8731bd9119155408df5500002271f41f13ce00551e3d133943a44a28e9348b71b90e71b70e658141859745e070,
0x11ba6ce06e0020718754532ef4472cd7114c17054a248972a47d72374775c73b7495cc1526021bd5c01315f61a03e63963da37266e1f66621ea18753107353594b5419155408df55043d2a96fb47e47371c7317355ec1785b610a4442c570249a47a72173874644c2dd70a4b14827267407544402b76fe48b47671e73473e458,
0x19350758b51bd91129352e54965618753191554028b65b0097308df55022b17b43d2a96fb47e47371c7317350da8735b610a0a492e5ec1780002271f41f13ce00551e3d133943a93689117d86f40724f03f6c36c541741627940e26540a25c4222954118765800a93008c12fd57e2fb57d2f957c6e046d6c84256d444d6cc434,
0x17766fb47e47371c7317350da8735b610a0a492e5ec1780002271f13ce0aa0053d143b1bc9370e01b88b71b70cb59345658141858b43e07092f44f2e74472cd70d4b97054a248572847d72374375773b7495c814a5fe1b75c01315f61a03e238c3da3723e779f66a1f26621e928c00a2911ee66737c3df83d7082d644a93428f,
0x100752c67464f29352e2cb5329155408df5503357770ab47a5b50ff4717cb0a492e1f09240001f22271f43ce00593883e1bb0a91b30a458141828c00a07000228f9352918b606f40c0758b557f70629352e0735351bf53694b54191554028b65b0097308df55022b17b43d2a933871933784132f77432d773335777331775333,
0x18df5500002270080030db93967d56779818578c42384b03f5d70746851bc93743a9364583013387193378415b610a3d034851f02b5140147164cf1468b248e72c3e01b13d81963d47f374c7665fc7535f47450a769f0da87303d5301875311bf53694b54132d77332f7743317753337766aa7973ec70f00973053066b14f52d,
0x17320db7655ea16c6096bd0e18ad0002273cf93c4c75d115948c72b3eb1c774a76360793a0dc7160db9390020000059380097300e18ad00752c8df5500a492e1f09240001f22271f43ce93b48a47671e5bb11973473f3d58275f17d83ea1c68df5500a492e0dc7160db9390e18ad0002271f100800360793a7d86067615f073d,
0x148c72b74a7623387053d81965f47451bd6851bf53607353594b5419155408df5500755da0aa6ff32d77e0002271f50db1b393f6e61b90ee1bb0c71b70c458542759b4675894360001be1bc3d945644044407193e6e61bb0c71b70c45854275894360700021b968806f40c0000721be0741bc57e3d944c44044443b93d7160dd,
0x167d56779818578c03d5301875316aa7973ec70f0097303cf93c53066b14f52d00752c67464f29352e2cb5329155408df55000022742203e94083560375c5f774974672a73a7234884c547c4a65cd1555c113445345b44743b5970e458b0c906e00207193e44512d5bf49f47a72173874644111e5bb49147671e73473e4577f4,
0x15bf49f5bb49100400048e72c48c72b3e01b147a7213d819647671e00393974c76674a7626067615fc7537387465f474573473e3d48e40da7160e18ad1875310735351bf5363ec70f00973053066b14f52d00752c67464f29352e3387051bd6850755da0aa6ff32d77e1f493b3cf93c94b5419155408df5500001f22270dc941,
0x107f18306d17f06b17d09054b3b455a3eb5523d25646f603e94040f26641727a4232966cd4356d544e6e146e40624e5880c75900db59c0f83008c11ba0071b393f1b90a71b70a61b50a56c441658041506e00207193e43c10d5b648247371c7317355ec1783d034845916651401444512d44111e5d34d44577f444d8391468b2,
0x17303cf93c00752c8df5500002271f50dd07130103f1ba1b218194300618307b18106717f5be17d0535593e45513cb2c364a2c164954b3b441427140c25f40825440624e6d24496ca4306c64216c441a58f0d45870bf5830b05810a818753100091443d3d03d23d63de43f44344b07140530103f03a1841bb942006185058181,
0x11f50dd07130103f1ba1b218394472b74a76348d7f46077d84564675f073f59a0ed73571e1b60074774911b90be1b50bc5ba11e5864304404286cb25f6c825d40d3cb40a3c355006754f0611bf5363387051bd6850755da94b5419155404421245bc4984797207377430aa6ff32d77e0020000058730db83560375d5f774a009,
0x172b74a76348d7f46077d84564675f073f59a0ee73571e1b80074774911b70d21b50d15ba11e58e4494404286d32716c825d4153e440a3c355807b54f0621bf5363387051bd6850755da94b54191554044a13c5c44af48172573f7510aa6ff32d77e0020000058730db83560375d5f774a0097303cf93c00752c8df550000227,
0x11b70ae5824216c72544093bb54c05a17e00618394418194317d05354b3b440624e6c441a1b30a41875311bf5363387051bd6850755da94b54191554043c7fa33778043e1145b848947571d73373b0aa6ff32d77e0020000058730db83560375d5f774a0097303cf93c00752c8df5500002271f50dd07130103f1841ba580945,
0x172073774344a13c5c44af48172573f7510aa6ff32d77e0020000058730db83560375d5f774a00973000752c03e80403d53003b3a868d6a12cb5325496563cf93c1875319155408df5500002271f50dd0714053011849467d86067635f073f74b72b73571e48d7f44774914564675ba11e59a0ec4404271b40075847091b90af,
0x13d819665c3575f47473d484373972173571e47b49f4774915be12d5ba11e4444364404275880c25846e61b20071b90a71b70a61b50a55809451bb94229352e1bf53628b65b1bd6850755da94b54143c7fa3377803d11785ed7363d317f5ef73a3d71905f37423df1ab5fb75043e1145b848947571d73373b4421245bc498479,
0x15f47473d484373972173571e47b49f4774915be12d5ba11e4444364404275880c25846e61b20071b90a71b70a61b50a529352e1bf53628b65b1bd6850755da0aa6ff32d77e94b5419155400020000058730db83560375d5f774a0097303cf93c00752c8df5500002271f50dd0711ba5819471e628c00a6603672911e228f1e1,
0x17d85f073f60676373571e74b72b47749148d7f45ba11e45646744042759a0ec5846e61b40071bf5363387051bd6850755da0aa6ff32d77e94b5419155400020000058730db83560375d5f774a0097303cf93c00752c8df5501b30a45819470002271f50dd0711ba1b81b69481e628c00a6603672911e228f1e13d819665c357,
0x10755da0aa6ff32d77e0002271f50dd43b1b994a02a14c87f51c3661478453d81963ea1c65f474760676373972174b72b47b49f48d7f45be12d45646744443659a0ed5880c40aa6ff33870532d77e3d11785ed7363d71905f37420020000058730db83560375d5f774a0097303cf93c00752c8df5500002271f50dd0711b7949,
0x103414c8205237da5243801478453e01b13ea1c65fc75560676374172674b72b4834b648d7f45c614645646744c68859a0ee14f52d28b65b3387053d11785ed7363d71905f37423df1ab5fb7500020000058730db83560375d5f774a00973000752c07000206f40c57f7061bd6851bf5363cf93c07353594b5419155408df550,
0x12442fd2432fb2422f92412f72406c281207000206f40c00200043a7fd0058735b447a0db83547171a60375d5f774a72f7330dc94157f7061bd6850755da3387050aa6ff32d77e28b65b1f493b68d6a15496560097303cf93c3035371bf53607353594b5412cb53218753103d53091554029352e00752c8df5500001f222794b,
0x173b5ef73a7317375ed73672f7335eb7323377800735351f15cc33577f1bd6853008c10755da0aa7e394b54e14f52d8df5460002261f51bb0dd94c42844111e6c825d5bb49140a3c347671e54f0637348433d535765d1e229000a28f1f028d1ef6683813e00da59081d1ba9481b994a1b794918494603e80430000c4048492ff,
0x10086983e60e83d20b058041a3ce8125964605824210700026db2866c725406f9136c524e6c324641d1be40918140717a40516e22871845215522b17c43e11443a1035cc4c543c6de5b84895b447a22d78b48972a4817252251a922318e47571d22117e47371c21f17347171a0e173474775e60375d73f7515fb7505f3742733,
0x171822516a22316922116821f1672298d95ea73422b8ca0e07160db94d0aa7e39155408df5460dd94c22794b0001f21f51bb07194e6bc4226f445916622b1c95d34d44577f448e72c48c72b74c76674a76260676122794b0aa7e33387f030353794b54e0001f21f50710db94d01414671214901a51534d52b3995173553d00a8,
0x171e22518674c76674a7626067617407545fc75373473e5f073d0da7160e194f06e00207194e0dd94c67464f53066b91554029352e14f52d00752c3008c18df54622794b3387f007353594b54e0755da0aa7e30001f21f51bb9508a722516a22316922116822d5de22b8512298d95ea7340002260ab9140dc06f0e194f5de22c,
0x152d8df5470001f51ba06f0db22903e2ff0091463e095182014704414d02152e39e52438751835d00870f3eb0f03e10db3d50b93ed0f859b46659144e58542659d46e6de28e6d427a6c825d6e02964201c84161b340a1894226f42287b845916622b1c944d14644111e5d34d44577f45c74b65bb49148e72c48c72b482726476,
0x11b70c41b50b51b30b444b4455894355854266d326f6cc2646c825b3df37f3d836d3d435d3d034c52203451d02a51902151501714c82017f7e75243871bf5361bd6850755da94b54e91555240a1895f073d40e1985f47454161b35fc7534201c860676144111e5bb49147671e73473e44512d5bf49f47a7217387460aa7e314f,
0x140e1985f47454201c860676144111e5bb49147671e73473e03d53091555214f52d8df54714d0385253881b90d959144e6d42783e095144d1465c74b64827267407540aa7e30001f51ba06f0db22903e2ff0091463d59527355ec17a73071c4067a64724824151ad5b710d5fb74f43d41573e7255810a74804af1b80075c513c,
0x15470001f51ba06f0db22903e2ff0091469537a64151ad40717a17f6bf5fb74f5ed73540918173e72573071c5ef7394804af47248273271d5c513c5b710d47448944b44443d4155b91143d034c58f0d25810a643f41d5150161b66e658370914a00558542614901f6c825b51935e1bf5361bd6850755da94b54e40a1895f073d,
0x144f4545894356d727d6cc2643e33903d836d3d034c52603a51d02851501514800514b02051835d3d59521b90d91b30d659144e14d0386d42785253883e09511bf5361bd6850755da94b54e91555240a1895f073d40e1985f47454161b35fc75344512d5bf49f47a72173874644d1465c74b64827267407540aa7e314f52d8df,
0x146e18753145916659c6cf4161b340e19840a1899155525d34d44226f42287b848e72c22518622b6c974c7665fc7535f47455f073d1bf5363035371bd6852f78f70755da0aa7e394b54e0002261f51ba06f0db9547355ec17a73071c4068ba4724824191b85b710d5ff75743d4157427285810a54844bc1b40075c914d1b70c4,
0x122316922116821f16791494f22d5de22b8515ea7340e07160db9540aa7e30002261f51ba0dc06f95548247371c5b710d73173543d4165ec17a6c524c40687e3e13883d535e3d134d52403551801e51401414695300870f67464f53066b29352e14f52d00752c3ed2948df5472fe00c3012962fd2922fb2912f929003f6c36e1,
0x12575854276c94281bf5363035371bd6852f78f700094a0741ba43d43b43f40440807144095811d5ba49044118c4778db22a8a722995622516a22316922116822d5de5f17405ea7340e07160db94d07000206f95522794b07353594b54e0755da0aa7e31bb9500001f21f50dc9578d99155520000e122995655222871822516a,
0x11be1bc1ba57f95a41157f09c6c32411b286b2f800c3035371bd68500094a0742f643b0713002fe2fc2fa9596e61b90a71b70a658041a6c524c3d134d51401414671214901a52b3995173553e68ce00869814f52d3d22523d525b8df5472fe00c3ce8493012542fd2516c24116c642157f6e42fb6b15837091b50b51b30b42f9,
0x16de48172573f7513377801f15cc33577f47371c7317374521555cc4c548972a74775e1bd68507353594b54e0755da0aa7e30001f50dd22940b03e1b795d0071b90a71b70a60001be1bc1ba1b21b458195c0071b70a61b98ef58041a1bf5361bd68500094a0741ba43d07144100930014e1b21b46c495b6e41b509d1b309c000,
0x171c7317374521555cc4c548972a74775e0dc9571bd6850735350755da0aa7e330353794b54e0001f21f50093001b21b495e6c240e1984201c85f474760676373972174b72b47b49f48d7f45be12d45646744443659a0ed5880c43387f09155524091815ef73a40d1915f37424151ad5fb75007000206f91340717a5ed73643c,
0x143e1145b848947571d73373b14f52d8df5472fe00c2fd2432f92412f78f72fb2426c241157f95a1bb9501bf53643a1035b447a47171a72f73307000206f91340717a22871822b17c22318e5f374221f1732251a95fb75022794b22d78b0e17345eb73222117e5ef73a5ed73643c6de48172573f7513377801f15cc33577f473,
0x10dd22940b0093002ff1b595f1c86067634217a674b72b17f85d48d7f43da2694564676ce44059a0ee58b0cc1b80071b795d3d024c6c495b03f6c34221cf60876774d72c48f4d45d26963387f04461345c04a647d72373b74b4111a15f774a4151ad18753191555240a1895f073f73571e4774915ba11e44095840918140516e,
0x14606c441a18560918360359a0ec5970e55810a53387f040516e5eb7324091815ef73a4151ad5fb7504191b85ff75803d53018753191555207000206f91340717a5ed73643c6de48172573f7513377801f15cc33577f47371c7317374521555cc4c548972a74775e1bd68507353594b54e0755da0aa7e314f52d8df5470001f5,
0x16de48172573f7513377801f15cc33577f47371c7317374521555cc4c548972a74775e0dc9571bd68507353594b54e0755da0aa7e30001f21f50093009603bd6932100380012c86c403b8b917e7a617d6c03d535e4201c851801f60676314871214701474b72b52b39951534d03f3aa48d7f43e62843d024c5496ea4564676da,
0x118753191555240a1895f073f73571e4774915ba11e44095840918140516e43e1145b848947571d73373b2f92412fb2422fd2436c241157f95a1bb9501bf53643a1035b447a47171a72f73307000206f91340717a22871822b17c22318e5f374221f1732251a95fb75022794b22d78b0e17345eb73222117e5ef73a5ed73643c,
0x10aa7e333778033577f94b54e22794b0001f21f59618cc3d936e40e19851c9055f474714d03473972114901a52337f47b49f51735503f3aa3de26f5be12d3d22525496ea17c0066d24494444366c642118560818160017f5fd18360258f0d05880c25830ac1b295e1b595f14f52d8df5472fe00c3035372f78f744a13c5c44af,
0x12432fb2426c241157f95a07000206f91340717a40516e22871845215522b17c43a1035cc4c543c6de5b447a22d78b48972a4817252251a922318e22117e47371c21f17347171a0e173474775e73f7515fb7505f37425ef73a7317375ed73672f7335eb7320dc9572f78f71bb9501bd6850755da1f15cc3035371bf536073535,
0x11a15f774a47d72373b74b48572874375903f3aa5496563cf69818753140516e5eb7321bb6a24584706e02943ec70f53066b14f52d00752c67464f29352e8df54794b5419155520001bc0712290dd3002ff0083390a54531eb9630141468485153480008de3da3e23d03e10059626988df5470099602fe9593ce8493012462fd,
0x13e628417c8b86da4601836025970e41b20073e327e1b90e04161b31b70cb3db26a40e1981b50ad6d74575934565fc75558b43e6cf43f5f474758341f44f2e77417264472cd73972143f2af70d4b94834b07054a247b4996fd4855c81475c713f5c012e5bf1265b810f03d5302cb5321bf53640717a5ed73647571d73373b411,
0x140516e5eb7323035373cf6988df54747171a72f73347371c6fa2a933870822b17c5ed73694b54191555236f30e7317370001f21bc0712290dd3002ff00843d45396402a14c87f51c36614704052a3930020000059623e02283d82193d12082c800b2c52272c72182c321669e3e66963cd68f3ae03800103b3af2c156254a053,
0x148a6932105bb1190002290dd0a50391f12c93d49650e41b295c1b50a559646058041a6db2846c524c3e71523d110a1f07171eb9631ef1511ed1505cd4c17102ef1f596148972a74775e1e91055b747e0a47150a780c1bb6a24584706e02943ec70f53066b14f52d00752c67464f29352e1bf5360ab47a5b57fd43b8126c3849,
0x18de0083e63d00059699013d49653d396647571d73373b8df5470000712290dd2ff0083390a53d00393eb2c91f196839a52f0440020001460050058a214b5ee1495e914d5f100752c14f52d0008de0081843d017d3eb2c89672af43e4206fd4856c62535b81110000714742ff3390a51f13d396673f5f118973571e40b3bd477,
0x152d00752c67464f29352e1bf5360ab47a5b57fd43b8126c384940516e5eb7323035373cf6988df54747171a72f73347371c6fa2a933870822b17c5ed73694b54191555236f30e7317373e72856db45f4539640001f21bc0712290dd3002ff00843d3d096a00a28d8b12911f728f1f614701466f39651534829352e28b65b000,
0x13df90c0020000059691f19682c89673ea28b6de4694562f87144c848c72b74a7630380016071c803b3af4216c054a05317c00618160017f5fd18360259b0eb1b295c1b50a558041a6c524c1f596103d53040717a28b65b18578c03f3aa5496561875311e91055b747e0a47150a780c1bb6a24584706e02943ec70f53066b14f,
0x152c67464f29352e0ab47a5b57fd43b8126c384940516e5eb73230353794b5419155523cf6988df54747171a72f7330001f21bc0712290dd3002ff00843d96b49947a7215bf1267387471ea7175f51981ef1181ed11740f3cd5ba48a69721947671e3d987f73473f14d0345f11895237da40b3bd14704469321052e39a3d5827,
0x15c14a266a1f27042cd28c00a44643f2911f728f1f66ce26a66f3963da8360040001f110a0033473d096a3e72856db45f4539641e91055b747e0a47156fa2a90a780c33870822b17c36f30e1f59611bf5365ed73647371c73173747d72373b74b4857287437596597c428b65b1bb6a24584706e02943ec70f53066b14f52d007,
0x15ed7369155520002290dd8de03e0054212912c814996f00b2c72312c52300002ca2c82c22c06a496e2052c090368f3b00e19560002294068de03e00517c2912c814903b96d00103b3f90399086a423303d53091555200022941c8de03e0053e717c2912c996c4b970c2e75c814944e4571ee7176d627e1ed12f1eb12e3e238c,
0x15612cb53241d1be60375d14f52d18578c17d6c003f3aa5496563cf69818753140516e5eb73203d53091555240717a5ed7360002290dd8de0080053e714642129197000b2c75ed2c55eb17e00618108b5613f76a496e2c12346a83ff03800103b96d1875312cb53241d1be60375d18578c2c38e91836cc17d6c003d53040717a,
0x153118578c00091441041841c8de03e00517c28f1492c897222c2c600b6a13ee2c55ea55c08317e00618108b5613f70380016a496e03b6d303d5301875312cb53218578c2c38e91836cc00091441041841c8de03e00517c28f1492c82c097100b2c75f02c55672c156518000617f5ef14a00514996f2c38e91836cc2c996c14d,
0x148972a74775e28b65b18578c03f3aa5496561875311bb6a24584706e02943ec70f53066b14f52d00752c67464f29352e0ab47a5b57fd43b8126c384940516e5eb73230353794b5419155523cf6988df54747171a72f7333d124d6c541943d96b0001f21bc0712290dd3002ff00800597300618156517f5632c09711836cc187,
0x19721480053da37214b55d14d5606621ea28e00a29197017d6c04201c860676374b72b48d4c75d11561e87171f11521ef1511ed1501eb9635cd4c10a47157102ef0a780c33870836f33322b1bf45245f28d79f6da2851470143e69695153481f596103d5301bf53640717a5ed7364111a15f774a4191b85ff75841d1be60375d,
0x11e11f596114f52d43b8126c384930353794b5413db21f6993d503800103b3d603d53003f3aa5496563cf69818753191555240516e5eb7324111a15f774a0001f20712290dd8de0080032c955528f97500618107217f07100018618417c18255497400617f07118308c18108b5553d55613f703800103b3f969821f6a42332c8,
0x16980001f20712290dd8de0080032902c955597676374b72b6071c848d4c74213ff5d11566a92381e87173eb39a1ef1181ed1401eb13f52f0445ba48a5c64b014600547671e48272614902c73473f74075551f3705f11895fd1b340b3bd1f19654173e669f2280a481a6932103e13813d535714b55d14d5606691f06621ea65d,
0x148272647a72174a7637407557387476071c85fd1b35f51984213ff4173e640f3cd6a923869f2280a481a6972193eb8273e13813d93673d49196691ef6611e665c1e028c00a28f97503800103b3d61f596103d5304111a15f774a29352e28b65b03f3aa54965618753143b8126c384940516e5eb73230353794b5419155523cf,
0x17557387475fd1b31f11591e91565f51984173e65d04c740f3cd69f2280a481a6972193eb8273e13813d93673d49196691ef6611e665c1e01f596143b8126c384940516e5eb73230353794b5419155523cf6980001f20712290dd8de0080032c903948d28d97780a1e91561ed1401ef1281eb1265d04c75c64b05be49948c72b,
0x172b74a7630380016071c803b3af4216c054a05317c00618107217f0715559761f596103d53040717a5ed73629352e28b65b43b8126c384930353794b54118578c03f3aa5496563cf69818753140516e5eb7329155520001f20712290dd8de0080032901822c99787171ed1401ef1281eb1265c64b05be49948272647a721740,
0x17ee4161b340a1895fc7555f073f74172673571e4834b047748a5c71425bb1199155520002290dd03e0393d43e00a51f19797171eb13f1ef1181ed1175c64b05ba48a48272647671e74075573473f5fd1b31e91565f11894173e61f19655d04c740b3bd69f2280a481a6932103e13813d53576691f065d1e128e00a28d97748c,
0x197c7ee4161b340a1895fc7555f073f74172673571e4834b047748a5c71405bb1179155520002290dd03e0393e00a51ed97b00b2c15622c52272c72182c321617c8ea69e3e66963cd4161b340e1985fc7555f47477417267397214834b047b4995c713f5bf1261875312cb53218578c9155520002290dd03e2c80390a51eb97a,
0x194b54118578c48c72b74a7636071c842197c03f3aa54965618753191555240516e5eb7320001f20712290dd3ce0031822c803928f97d9076a022c69c2232c600b2c521c6a496e6993d52c12342c38e95549746a83ff17d6c003d5301875312cb53240717a5ed7364111a15f774a18578c9155520002290dd03e1822c8039421,
0x129018203997e5622c000b2c321617c0062c720f2c520e6963cd17f6c46923bd1816a840e19840a1895f47475f073f73972173571e47b49947748a5bf1285bb1181ee7171e91565d04c71ed97b1eb97a1f19790a481a3e13813d53576691f065d1e11f596103d5302cb5324091815ef73a40d1915f374243b8126c3849303537,
0x11565d04c71ed97b1eb97a0a481a3eb8273e13813d93673d49196691ef6611e665c1e028c00a28f97d48c72b74a7636071c842197c1f596140717a5ed7364091815ef73a4151ad5fb75029352e28b65b03f3aa54965618753143b8126c384940516e5eb73230353794b5419155523cf6982c99780001f20712290dd8de008003,
0x15f47475f073f73972173571e47b49947748a5bf1285bb11891555240717a5ed7364091815ef73a4151ad5fb7500002290dd03e3d82c84200a51ef98097418307b17d0535593e05553d654b3af00018640641041418403b97f8cd17f6c440e19840a1895f47475f073f73972173571e47b49947748a5bf1285bb1181ee80a1e9,
0x128b65b0097303cf72e29352e8df54547171a72f73347371c73173747571d73373b47972073774347d72373b74b48172573f75148572874375948972a74775e0009142c90390030dd0a44775ba48d3d847b28e1f198200617f6c41816a803d53018753118578c00091440840c03e18217c2c840b9818cd17f6c440e19840a189,
0x104451701914671214903a3387e152b39452738a66e1f766a1f43372b53e71523e314a00585c3d712129000a70249e6fe48f5cd4c25c94ba5c14a35bd4955b94867114c37054a47014966fd4877094ad6fb4806f947740b3bd28d1e00a671569321065d9190ab47a5bf1293d511a5b50ff33377600752c14f52d3d13476597c4,
0x165d91994b54114f52d29352e28b65b0097303cf72e4402b743b2a04562f80009148de0030dd0a43d828e40a3397086f86fa6fc7007047106ff7037150743d498491e1f596147571d73373b4797207377431e991d47371c7317371ef91f48172573f75147171a72f7330000dd0a448d1f01f29834cc71592a5d16b23eb84552f,
0x11bf53694b54128b65b4153de69d2243df90c0097303cf72e8df54547171a72f73347371c73173747571d73373b47972073774347d72373b74b48172573f75148972a74775e40f3cd6972190009142c94040390030dd0a44775ba42048d3d847b28e98582014d56152438014704429000a3e081a52e39a28d1e007090f3ea92a,
0x100207181a3e13816691ef28c00a2911e265c3573eb8273d49840754131bd9114562f84442c543b2a04402b77144cc70249e6fe48f7114c37054a47014966fd4876fb4806f947770990d3388170a67151f57e30ab47a5bf12b5d115b40b11c5b510133577c33377b33177a32f77932d7781f29831f198207353529352e57f910,
0x12f800c1b20072f78f71b56da1836a31bb0b81b90b71b70b630125c2ff25a2fd2592fb2585844246c84251875312cb5321bf53630353794b54118578c00091440a44103e1bc0743d406f9871014058045b447a03f5d903d53054965618753168d6a12cb5329155408df5290073450003ce4701f30ab9860ef1ba6c659a46406e,
0x100618160017f5fd2f800c1b286b1875312cb53230353718578c2f78f71bb8c194b5411836cc00091403e1bc07406f2fa2fc3002c82fe9894296c925c5850b83008c11ba80c07000206f9870735351bf53694b5410009140dd40a0a733944103e1bc0743d498800b2c75f52c55f32c35f22c95f82c156217c00618160017f5fd,
0x141718160017f5fd22b8a059b0eb5800a403d5301875310097308df52900734518578c21f1735ed73622117e5ef73a22318e5f37422251a95fb75022d78b0e17345eb73243d2a96fb48040710c5b747f47371c7317371836cc91554c0001f33ce03e1bc06f3393000dd0a72c82ff1b398a00b2c75f52c55f32c35f22c156217c,
0x13d51bc07406f3394413000dd0a72c898c7182291c82271c660676374b72b22b88248d4cc5d115b21f1735ed73622117e5ef73a22318e5f37422251a95fb75022d78b0e17345eb7327152f80001f33390dd0a73ea45642098b7182291c82271c660676374b72b48d4cc5d115b3eb9674216c07152f83d124d17c0064574646c5,
0x13452fb2582fd2596c84251b70b61b90b75844241bb8c194b54143d2a96fb48043f2af6fd48747571d73373b4472cd7054a444f2e770d4bb41914c5c94ba48572874375903800103b97f4111335c14a347d72373b74b18578c41513b5c54ac48172573f75140710c5b747f47371c73173718753103d53091554c0001f33ce03e,
0x16993d52c38e95549741836cc2c92382c12341875312cb53218578c00091403e17c41041841c0393ea6a998d22c2c600b6a13ee2c521c55c0836993d52c123417e0062c38e95549746a83ff17d6c042098b4574656df28b3eb82700200000589e1816012f95731b40071b398a2fe9891836cc2cb5321bf5360097308df529007,
0x140710c5b747f47371c73173718753103d53091554c0001f303e06f17c3390dd0a73ea98f0071b70e61b50de59745d5934551b957a6da2836d627c2fc86b2fb86c07541357f9101bd9111bf53694b54100091406f43a44644e4524041b21ba2f62fe3003ce98e08355d3ee17e0066a022c18108b2c600b5613f72c521c6a496e,
0x12836d627c2fc86b2fb86c07546b1bd0f130128d2ff28b2f72891bb0ef1b30eb6de46559a46445698b4213ff6a998d1bf53694b5414472cd7054a444f2e770d4bb4532ef7114c341914c5c94ba48572874375941d1545cd4c248972a74775e03800103b97f4111335c14a347d72373b74b18578c41513b5c54ac48172573f751,
0x137e52538800869814f52d3e72333df2253e02288df5456a53f769d3df2c86cc56008c55807b18200618107f55a3e569e3e603800103b97f17f7be17d6c018578c03d53018753100091440640841041441c4214173cf03e99100618156517f56318753100091418218417c2c19900071b70e61b50de59745d5934551b957a6da,
0x16a13ee55c0854191b85ff7583e72336a53f756008c41d1be60375d0dc7160db90918578c1875310e19562c86cc9155520002293ce03e03917c18300599400000588b0033801470350097308df5290073450003ce3e13e25249935441848aa8de69717d04c54a3b35483aa00018640440603f9927a014b03314d03852a398522,
0x16a13ee69d3df2c86cc55c08555807b18200618107f55a3e569e3e617f7be03d53028b65b00973014f52d8df5290073454091815ef73a4191b85ff7580dc7160db90918578c1875319155520e19560002293ce03e41403917c3eb41799500a28f1f628d1f266f39666b38c29190828b65b00973029352e8df5290073453e322e,
0x142b1bb7dd47371c73173747571d73373b1f59610001be4060dd1f21f00a51ee1ec33943c44107599898706e0021bd68507353594b54100091403e3d440a44107007499771214903a52b39452738a66e1f766a1f400014e0033e21463e629199603414c8205237da14704452e39a0020000059945249933e322e3df2253e0228,
0x11eb13f44c2dd5c64b070a4b11875311bf53622794b1f59611bd6853352b46fe2b82f78f794b5419155408df5290073860003e01841f24723d433907107403940a4410a517c36a1ba1ee1f01ec48399a86b30125c2ff25a2fd2592fb6b16c84291b50b51bd68500094a3d407107440a4412f61b25849990aa1bc70a58041b585,
0x178c5ef73a47371c73173717d6c003d5309155408df52900738600003e3e01f20dd3d433907107403940a4410a540642141041441c3eb36a1ba22999b5ff17e0062fc86b1816011836a33012794173e669f2282c85b62ff2772fb2756d44515910d71b40071b90b71b70b65849991b30a458141843d2a96fb47e5b61051e8717,
0x11a34531bf22a71822999b94b5419155408df52900738622794b5f774a60375d21f1735ed73622117e5ef73a22318e5f37422251a95fb75022d78b0e17345eb73200003e3e01f20dd3d433907107403940a4410a540642141041441c3eb36a1ba99c9913ce9954161b35fc75574172648399a1ed97b1f19791ef7c5409181185,
0x174775e21f1735ed73622117e5ef73a22318e5f37422251a95fb75022d78b0e17345eb7320009140711bc1f20dd33641d99f71822b78722978521f1735ed73622117e5ef73a22318e5f37422251a95fb75022d78b0e17345eb7320002260dd36b99e4296c925c5850b83008c100094a3d407107440a4411bb99d82a43d17c447,
0x107440a44103e3e01f20dd3390394219a20fc1ea7175b447a1ed5ca1f15cc0aa7151ef91f1e991d1f596147171a72f73347371c73173748172573f7510001f20dd0a63303340a49a182a43d17c4471a34531bf5ed7365f774a60375d00094a0711ba0dd22b9a045f6da2874531bf3005b722a71836d3322291be22794b60375d,
0x11f20dd3390399a398d3eb99c6a83ff17d6c003d53036b99e4111a15f774a4151ad4191b85ff75840717a22871822b9a01bb99d22318e5f374221f1732251a95fb75022117e5ef73a22794b22d78b0e17345eb7325ed73641d99f3372b50a49a13352b43312b26fe2b80a79881bd68594b5419155408df52900735c0003d4071,
0x11565d04c748c72b74a7636071c84219a21ed97b1f19791f59611ef1185ba48a47671e73473f5f118922871822b9a01bb99d22318e5f374221f1735ed7362251a95fb75022117e5ef73a22794b22d78b0e17345eb7320a49a13352b43312b26fe2b80a79881bd68594b5419155408df52900735c0003d407107440a44103e3e0,
0x103b97f40717a4151ad4111a122871822b9a022d78b2251a922318e22117e21f1730e17345fb7505f774a5f37425ef73a5ed7365eb73203d5301875311bd6851bb99d94b54118578c9155408df52900735c22794b0003d407107440a44103e3e01f20dd9a41b35fc7554173e674172669f2284834b02c897a5c713f1ea7171e9,
0x127940e26530086b2ff2776d44516cc4385910d75890c31b40071b90b71b70b62fb6915849992fd6931875312cb5321bf5361bd6852f78f71bb99d94b54118578c9155408df52900735c0003d407107440a44103e3e00390e022b44544d1b29a673d0da7165f11890e195600040a0dc2299a50d95918161b88193399a3038001,
0x12c600b30128d2c15624216c017c0061836cc18107f17f07e2c92282c52272c322655a3e569e3e603d5301875312cb53218578c9155408df52900735c1f596147671e36d31973473e47a7217387460003d41bc40a03e3e01f22280390db6df4724064179a700b2c15622c92282c52272c72182c321617c8ea69e3e66963cd416,
0x10a56d15d28fa48272674075448e72c74c7661f59610003e00db43d47241d4881f21f09a900618160017f5fd1875310009141bc1841b318217c3009a87171f11191ed1171e91051ef1281eb1265ba48f5b747f5be49e0a67f37032c332d2a13352da3332f43312f332f2f240f3cd6ff2b56fb2a670a2dc7152f66972183365b7,
0x114f52d1875313ed23f2c86482cb5329155400008de03918440a4226aa0095254079ab7e10ab4823372ed3392a95b747f7114c36fb48033377600043d47241d4881f10a79aa2da33471970a4b532f76b5c713f1ea7171ef1511ed1501e91053372ed3332ea3312e93392a932d2a15cd4c25b747f7114c36fb4800a67150ab4d4,
0x17405f073d47671e73473e47a7217387462271b15fc75348e72c74c76632d77832f77933177a33377b33577c0000713e00390db1f30ab9ad0071b50c31b90b71b70b65884385844296cd2656c925c0000711be40a40e4454411b21bc1ba3019ac35d3d52115190216933be14c82054e05f14701417c8aa51534d54a3ac3d068b,
0x11b30a42f72485814186c541943d17c5ed73573071c4726d94079ab52438700870f3ed23f2c864844018b44c1b444419a6ab79822a6f456667d42316540f12c40b11c1f578018578c5d34d45bf49f5bb4913365cd03f5d953066b14f52d67464f29352e03d5301875312cb5321bf53694b5419155408df5290073865f47450e1,
0x18ad60976860776460576060275f5fe75a5fd7565fa7525f974e5f57485f27445ee73c5ea7341bf53694b54100091407122a0e19af2a96fb8253388170a671532d77832f77933177a33377b0001f322b0db0a443d0aa9ae86b3019ac2fb6911bb0a92ff24d3d034c51501714c82014701e51935e2fd6933d49a61bd68507541b,
0x11f30dd5f40aa4762299b08d65b58da1ba0071bd6850754711b90f61b70f51b50f41b30f359d46f4593021ed67b71766a1e96791eb67a33870848f1d348d1cb48b1c14831b647f1a547b19c4781944741844841ba4801b04881c00ab5de47068d36f78a22c71847271b22516a22316922116821f1674778db7308e6229956227,
0x171e03d5301875312cb5325f774a60375d47371c73173722117e5ef73a47571d73373b22318e5f37422251a95fb75048972a74775e8df54647a7217387470dc7160e19af91554c33881732d77833177a32f77933377b0001f307122a0da1bb3015fc5f40aa4769b17150a748d0a57bf5ba11c40f19940a1895f073f73571e000,
0x12c92112c32092c12056933c06913b968f3b003a00103990217d6c017f6bf40b11c42015b40e12b03f3aa4078e14098df5bb48c5d04c75be49940524748c72b0a481a6c341074a7636fe2b843b81d6071c64404275910da3eb8fd5840b95496560097303e11b23d91973e71bd3db1a03d41873cf93c2268d42299b05f073f735,
0x111c03d5300735351bf53694b54147171a72f73347371c73173747d72373b74b48172573f75133777d33881732d77833177a32f77933377b3db1a05f774a3e71bd60375d29352e54965618753191554c28b65b0097303cf93c8df5500001f30dd47b0aa4772273d80035ba9b22ef7114c145245f5cc1546da28741c3f96a496e,
0x13ea48d3e00a49b398c2c998530125c4216c06c842517c98f06e00207181a3e13816691ef48c72b28c00a74a7632911e228f1e16077d865c3573eb8fd5f01880380013d498803b97f0754131bd91141113343b2a041513b40710c4402b718578c5c14a36f94775c54ac5b747f6fe48f57f91003f3aa0a67154056e70a548a40b,
0x117c98f06e00207181a07541357f91003f9924472cd43b2a04051024532ef44f2e740710c7054a46f94775b54767114c370d4bb5b747f0a671503d5301875310735351bf53694b54191554c47171a72f73347371c73173747d72373b74b48572874375948972a74775e33881732d77833177a32f77933377b0001f30dd0aa3ce,
0x11ba1b21859b70071b90ee1b70ed1b50ec0001be1bc1ba1b259a9b60071b90ee1b70ed1bd0ba1b50b51b30b459b46b58542b1bb7dd0001be40b4414570759b50c65884331ba6c606e0021bd6850735351bf53600094a3d84414454570700749b498e2ff28b2f72891b30eb1bb8c16de46559a46430186745698b5d115b4216c0,
0x12251a922318e22117e21f17347171a5fb7505f37425ef73a5ed73672f7330dc7160db76674d72c5b410222991248f4ce17f0604043aa5d316454f3c45496974236c31bf53694b54f18753122d78b0e18fe73171b9155408df52900736c0000713393d81f340b0a547230003f9b80071b760a1b960b1b56090001be9143001bc,
0x147203b40f2c922600914814c3d19ba79922b9a000094a1ba07122c3d14070dd9b90c55884381b80076cd2631b76041b56032fe6a31828e01859b71b30a458141843d2a96fb47e5b610c40687c5533d340e12b4442c55be49970249a47a7217387475f51962267183d17a922b9a01bb8c10754131bd0a357f40f43b2a06f9475,
0x173e0da7160dd9b91b30a46a92384163e95814186c54193eb39f69e22943d2a952e0463e03876fb47e14a0055258205b610c1470144063b051534d68e20822d78b0e18fe73171b1bd68507584b74c72d48e4d071630245846f59c6cf1bf53694b5415d216542240756667d1875310003009141821ba14e17e0713391841f30a5,
0x18ef4402b71b88fc6fe48b4472cd47671e7058f173473e1bd6852f78f794b5410003009141ba14e0713391f30a503b2c922600907417d4116c41b20db9bb0071b70cb1b560158b43e1800064472cd17d0907058f15644024108f21b98ef42015b4442c54402b75d04c770249a6fe48b48c72b47a72147671e74a762738746734,
0x134c3d19ba07584b14d02a14902845846f51c36d59c6cf00869822793c2c800b40e3cf4224073ce6a12c72022c52012c32002c11ff22d78b03a00168c8040e18fe03f9b873171b03d5302cb5321bf53694b54114f52d17f06b56667d0393a55496ea18506e1875310003009144051821ba8de5530713393d81f340b0a54729bc,
0x174a7633eb1c700003b1f30a50dd2272c95646069be1d222a9af6097680009140714590e19bd7182251a922318e22117e21f17322b9a02297c15fb7505f37425ef73a5ed7360dc7160db9bb1b30a45814186c541943d2a96fb47e4103d717c0065b610c69821f1818e34068e23da3753d535e51f02b51801e14600514b016514,
0x19bf00200000587300752c0097303cf93c3e71bd60375d3e31b75ff7583df1ab5fb7503db1a05f774a8df5500009140da03b1f30a50dd2272c940628f9c002c14800551f37014b55d6621ea28e00a14d0342919965237da28d8b114f52d29352e28b65b0008de3da3de3e23e60080031469bf15b5d04c742140248c72b6a9238,
0x194b5410ab98647171a72f7333cf93c1f294b0009141ba07103b2270dd6063d82c99c200a2911e828d1e629352e28b65b0097303cf93c8df55000022728e6619c114441787e5c64b040a11b4827265ba48a74075540e3d047671e5fd1b169621a7348433e13813d83683d53576691f06601e765d1e13d11785ed73651c027146,
0x14c17054a25cc1545c013341c3f84103d656008b55497418000618306d17f06b5523d169721917d0905649be47d72373b74b48972a74775e18578c03f3aa40e12b5be49947a7217387475f51960a47150a780c1bd91143b8126c38494053a868d6a12cb53254965618753130353733881732d77833177a32f77933377b1bf536,
0x10e71b70cb1b50ca30126c59745e58b43e6cf43f4532ef4472cd7114c17054a25cc1545c013341c3f94103d66a496e5549742c38e91875312cb5321bf53694b54118578c1836cc0009141ba07103b1f347c48803e3391bc0a52c82c017c9c30071b39a81b90e71b70cb1b50ca30126c59745e58b43e6cf43f4532ef4472cd711,
0x107017c9c32c52172c121503d5302cb5321bf53694b5410009141ba0711f347247c4844883390a542103b2c803e0741bc6969c514c5c94b94183f070c2e76a022a44e8ec2c200b4472cd2c721d7054a26983d85c013343d2a96fb47e5b610c0002ca0711f347247c4843390a503b2c80742c02c45544074119c40071b39a81b9,
0x13d743d2a941c3f969821c6fb47e6a496e2c400b5b610c2c15624066c003d5302cb53294b5410009141ba0711f347247c4883390a542103b2c803e2c22c617d9c66df1b70e61b90e059745e5934564532ef44f2e77114c170d4b95cc1545c814c41c3f94186d36a496e2c321b6993d74119c443d2a96fb47e5b610c4066c0555,
0x142015b5d04c748c72b74a7636071c63eb8451469bf3e71bd60375d3e31b75ff7583df90c3db1a05f774a3d71905f37423d13470020000058736597c428b65b0097303cf93c29352e00752c8df5500dc7160db7455f51960e18ad1f294b0009141ba0712273d80a503b9c782a4472cd4532ef7054a27114c15c01335cc154410,
0x19143d840f42103a17c03e9c89c32c199017d9c62c72182c32166969c51bd91107541343b81218578c1836cc57f9106c384903f3aa2c99c24053a81bf53630353794b54154965618753168d6a12cb53247371c73173747d72373b74b48572874375948972a74775e3388170ab98647171a72f73332d77833177a32f77933377b,
0x13eb8451469bf3e71bd60375d3e31b75ff7583df90c3db1a05f774a3d71905f37423d13470020000058736597c428b65b0097303cf93c29352e00752c8df5500dc7160db7455f51960e18ad0009141ba0712273d80a59ca0905643fe17c9c803800103d5300009143d840f42103a03e9c906b17e9025523cc03800103d530000,
0x19141ba0712273d89cb9b71b36083018e14063b354b05718400618309317f0911bd68518106c17d06a56540407570b5533d303e9c903b9c742015b40e12b5d04c75be4991875311bf53694b5415eb16b47371c73173747a7217387473388170ab98647171a72f73332d77833177a32f77933377b1f294b48c72b74a7636071c6,
0x194b5419155408df5500002270dc4044719cd76674d72c0da71648f4d40dd7335d216572e71a42294047098603f5d90e18ad3cf93c1f294b0002270ab9cc91143b2a01bc80c6f94770a67150a59ca3388170ab98647171a72f7330dc7160db7455f51961bf53694b5410e18ad3cf93c32d77832f77933177a33377b1f294b000,
0x140c22b17007181240710c43d2a943a29f5b747f6fb4806f84780a67150a54735eb16b3388170ab9cc32d77833177a32f77933377b07353547371c7317355ec1783d03485140141468b23e01b15fc7533d81965f47453d48e400400000393900973000752c0da7160e18ad5b51011f294b6c384930353757f9103cf93c1bf536,
0x12dd44d44d70a4b56d52795c71443388170ab9cc32d77833177a32f77933377b1f294b0002274830a706f3014169cf7150a54cf0a74777173016f82a045984b43a9110746853cf93c3388170ab9cc32d77833177a32f77933377b1f294b1bf53694b5419155408df55000022748f4234701bd9ce0aa58041b1bc8b507400206f,
0x19cc32d77833177a32f77933377b03d53018753147671e73473e47a72173874648272674075448c72b74a76218578c91554040710c5b747f47371c7317355ec1783d03485140141468b23e01b15fc7533d81965f47453d48e40040000039390097303cf93c00752c8df5500da7160e18ad1f294b0002270dc03e0a706f3019d0,
0x10a706f1822fb9d38a42c55f42c95f92c75f617c9a82cb5329155400008de0051841bc06f3001822fb1b39d28a61b286b2f800c30353700094a0051bc0743002f62fe2fc2fa9d14254402b76fe48f6c925c5bb11b40b82817f6ca2c92082c120568f3b003a0010398ea4169cf17d6c042015b40e12b5d08675be8683388170ab,
0x18b36fb48047371c7317355ec1783d03485140141468b23e01b15fc7533d81965f47453d48e400400000393900973000752c1bd9ce4719cd40580403f6c354965618753168d6a12cb5323cf93c03d53048e72c74c7660da7160e18ad3388170ab9cc32d77833177a32f77933377b1f294b94b5419155408df5500002270dc423,
0x14086bf5c01335c814c17e0064108b84188ba17d86f40e12b5be49e7032c54454331816015890c31b40071b39d241614440a11b5c64b55ba48f70b2dd6ff2b744d44d4414251b75761b95796d52756c92581bf53647671e73473e47a7217387464827267407545d216518578c40710c5b747f22b17b43d2a91bb8c13019d0075,
0x17355ec1783d03485140141468b23e01b15fc7533d81965f47453d48e400400000393900973000752c1bd9ce4719cd40580403f6c354965618753168d6a12cb5323cf93c03d53048e72c74c7660da7160e18ad3388170ab9cc32d77833177a32f77933377b1f294b94b5419155408df5500002270dc4230a706f2f62fe9d4872,
0x144d44c1816015910d71b40071b786e40e12b40a11b5be49e5ba48f2c38e91b39a82c19907032c56ff2b717d6c04454344414254208701b957a6da2836cd2626c92592fc9d12fb9d31836a31bf53647671e73473e47a72173874648272674075418578c40710c5b747f22b17b43d2a91bb8c13019d00758b36fb48047371c731,
0x15b747f47371c7317355ec1783d03485140141468b23e01b15fc7533d81965f47453d48e40040000039390097303cf93c00752c0da7160e18ad1f294b2c199018578c2c38e99155408df5500002270dc03e0a717c18240f4179d53ea69f22703a0014161442c400b0393cc5c64b52c75fe2c95ff55b07e55306b70b2dd17e006,
0x11965f47453d48e40040000039390097303cf93c00752c8df5500da7160e18ad3388170ab9cc32d77833177a32f77933377b1f294b0002270dc4230a706f2f617c18240f9d672a4884c274775c5cc15460283541c3f95f77496a496e73a7232c920847c4a368f3b05c013303a0014108b80398ea03d5301875312cb53240710c,
0x15c71444179d55be12c1bf53647671e73473e48272674075422b17b1bb8c13019d00758b31bd9ce4719cd40580403f6c354965618753168d6a12cb53203d53048e72c74c76694b5419155402f92492fb24a2fd24b1b30a45814176c424d2fe9d443d2a96fb48047371c7317355ec1783d03485140141468b23e01b15fc7533d8,
0x126a5f68353da8fd6031bc8df5500097303cf93c3388170ab9cc32d77833177a32f77933377b1f294b3d48e43ea1c66067610da7160e18ad0002270dc0a706f2ff58b3e69d72ef45245d7114c36da28548972a3e61bc74775c6028665ba48f6ff2b74414245960e75920e05850b71b80071b70d81b50d759044c44c2dd70a4b5,
0x10e18ad3388170ab9cc32d77833177a32f77933377b1f294b94b5419155408df5500002270dc4230a717c1b59d94c37102ef48972a45245d74775c6da2856021bd3e69d75960e658a0cb3388170ab9cc32d77833177a32f77933377b1f294b0da7160e18ad0002270dc0a706f2ff1b79d84a47042cd47d72344643d73b7496ce,
0x14331836035890c347a7217387462f78f71bb8c13019d006e00207353507186443d2a91bf5360758b36fb48047371c7317355ec1783d03485140141468b23e01b15fc7533d81965f47453d48e400400000393900973000752c1bd9ce4719cd40580403f6c354965618753168d6a12cb5323cf93c03d53048e72c74c7660da716,
0x140580403f6c354965618753168d6a12cb53203d53048e72c74c7663388170ab9cc32d77833177a32f77933377b1f294b3d03485140141468b23e01b15fc7533d81965f47453d48e40040000039390da7160e18ad0097303cf93c00752c1bf53694b5419155408df5500002270dc4230a717c9da49e5bf12b7032c540f9d6445,
0x19390097303cf93c00752c8df5500da7160e18ad1f294b0002270dc03e0a706f17d1b99db6072c86cc1829d640e12b5be49e7032c54454335890c51b80071b59d947a7217387461b30a45814176c424d1b79d82fe9d42f78f71bb8c13019d006e0020758b307353507186443d2a96fb48047371c7317355ec1781bd9ce4719cd,
0x172c74c7660da7160e18ad0002270dc4230a79dc86f40e12b40a11b5be49e5ba48f7032c56ff2b74454334414245890c55850b79155403388170ab9cc32d77833177a32f77933377b47671e73473e47a72173874640710c5b747f47371c7317355ec1783d03485140141468b23e01b15fc7533d81965f47453d48e4004000003,
0x129352e3388170ab9cc32d77833177a32f77933377b1f294b28b65b0735351bf53694b54147a72173874647371c7317355ec1783d03485140141468b23e01b15fc7533d81965f47453d48e400400000393900973000752c18578c1bd9ce4719cd40580403f6c354965618753168d6a12cb5323cf93c03d5309155408df55048e,
0x12270dc42306f17d9dd2182c600b6963cd2c55e42c35e340e12b28e00a5be49e28d79f7032c53e69d744543358a0ca5890c32918bd1b40071b99db2c920868f3ae03800103b3af2c156254a05317c9da1b79d81b30a45814176c424d2fe9d42f78f71bb8c13019d006e00222b17b07186440710c0758b343d2a95b747f6fb480,
0x173473e5800a91ba6c80a47150a79dc3388170ab9cc32d77833177a32f77933377b1f294b1bd9ce4719cd40580403f6c354965618753168d6a12cb53203d53048e72c74c7661bf53694b5419155403d03485140141468b23e01b15fc7533d81965f47453d48e40040000039390da7160e18ad0097303cf93c00752c8df550000,
0x11bf53694b5419155408df5500002270dc42306f9df2a943c4176fb47e6c424f5b610c3388170ab9cc32d77833177a32f77933377b1f294b0002274720a506f3015814079de4176c424f43d6b94066c047371c7317355ec17842015b5d04c73008c10759b54562f87144c848c72b74a7624402b76fe48b40a11b5ba48a47671e,
0x178c1bd9ce4719cd40580403f6c354965618753168d6a12cb5323cf93c03d53048e72c74c76640e12b5be49947a7217387464161445c64b04827267407540759b54562f87144c848c72b74a7624402b76fe48b33881732d77833177a32f77933377b40a11b5ba48a0a47150a79dc0ab9cc47671e73473e0da7160e18ad1f294b,
0x19e182817f6ca2c92082c120568f3b003a0010398ea17d86f03d53018753118578c0009143d103e40b40f4174069e082817f6ca2c92082c120568f3b04079de03a0010398ea17d9dd5800a93008c11ba6c847371c7317355ec1783d03485140141468b23e01b15fc7533d81965f47453d48e400400000393900973000752c185,
0x148272674075448c72b74a76248e72c74c76647371c7317355ec1783d03485140141468b23e01b15fc7533d81965f47453d48e40040000039390097303cf93c00752c8df5500da7160e18ad0002270dc4239e20071b76e11b957a6c92592fc9d12fb6b10735351bf5362f78f71bb8c100094a0051bc44107443a3001b22fe1b4,
0x19b54562f841614444c2dd40e12b4442c540a11b4402b77144c85c64b070a4b15be49970249a5ba48a6fe48b0a47150a79dc1bd9ce4719cd6c384940580403f6c33388170ab9cc32d77833177a32f77933377b1f294b03d53054965618753168d6a12cb5320735351bf53630353794b54191554047671e73473e47a721738746,
0x178b0e18ad3388170ab9cc32d77833177a32f77933377b1f294b6081ce3ec70f0097303cf93c53066b14f52d00752c67464f29352e8df5500002270dc9e39d12fb2752fd2626d44516cc4385910d75890c31b49e12ff24d1b30a46c54195814182f78f743d2a91bb8c16fb47e3018e15b610c4069e043b81207000206f9df075,
0x11785ed73600752c8df5500dc9e31f294b00022703f43c65d9e48bf22b17b0756f843d2a97144cc6fb4805d115b0a67154214040a54ce5646f62291cf5d316403e9404239e247371c7317355ec1783d03485140141468b200400048e72c48c72b3e01b13d819600393974c76674a7626067615fc7535f47453d48e40da71622d,
0x148172573f75133881732d77833177a32f77933377b17f09118309356540442015b5d04c70a47150a74765b41024043aa54965618753191554047171a72f7330ab9cc48c72b74a7636071c63eb8451469bf0020000058730db8350097303cf93c3e71bd60375d3e31b75ff7583df1ab5fb7503db1a05f774a3d71905f37423d1,
0x107454b0571848e044c2dd5533d370a4b140e12b4442c54827265be49970249a74075547a7215fd1b17387473e13815f51966691ef3d936728c00a6619c12911e228f1e129352e28b65b0735351bf53647371c73173747d72373b74b4857287437591bd68507570b5eb16b94b5414562f87146fb47571d73373b479720737743,
0x10db8350097303cf93c3e71bd60375d3e31b75ff7583df1ab5fb7503db1a05f774a3d71905f37423d11785ed73600752c8df5500dc9e31f294b00022703f43c9e50071b30eb1b70d81bb0c61b90c51b50c359a46459044c58843306e0020718ec44f2e74472cd70d4b97054a25c814c5c01334183f24103d94063b355d086555,
0x17287437591bd68507570b5eb16b94b54122b1ca4562f87146fb47571d73373b47972073774348172573f75133881732d77833177a32f77933377b17f09118109218309356540442015b5d04c70a47150a74765b41024043aa54965618753191554047171a72f7330ab9cc48c72b74a7636071c63eb8451469bf002000005873,
0x11b58461b30eb1bb0b81b90b71b70b62ff25a2fd2592fb25859a4645844246c842506e0020718ec44f2e74472cd70d4b97054a25c814c5c01334183f24103d94063b355d08655507454b05718400617d05f4407fc54f3c440a6e747671e7348435f11873d535765d9e433777d0735351bf53647371c73173747d72373b74b485,
0x19e60002270a52c003b1813d49e72072c88a368e2052c05bd17c8aa18505754a3b340710c5b747e6fa2a943c9e50a47150a74765b41024043aa3388170ab9cc32d77833177a32f77933377b1f294b28b65b0097305496561875319155408df5503cf93c47171a72f7333d11785ed73647371c7317370dc9e300022703f9e6007,
0x115b5d04c748c72b74a7636071c63eb8451469bf0020000058730db8350097303cf93c3e71bd60375d3e31b75ff7583df1ab5fb7503db1a05f774a3d71905f37423d11785ed73600752c8df5500dc9e31f294b0002270a54062c99e848a5bb11b47671e40b81e7348431f294b9155400db83560375d8df5505f774a0dc9e303f,
0x13d84450741ba9e94b05c71444827264173ea74075569f2285fd1b13e13816691ef28c00a2911e265c3573d49e755b07f18000618306d17f06b5523d140e12b5be49947a7217387476972195f51963d93676619c128f9c003a0010393ff2c12056a923868f20729352e18753128b65b18578c17d6c003f9e603d530915540420,
0x11469bf0020000058730db8350097303cf93c3e71bd60375d3e31b75ff7583df1ab5fb7503db1a05f774a3d71905f37423d11785ed7360dc9e300752c8df5505f519600022745743d3d85fc4454760749ea95c1b30eb1b50c358041559a46458843306e0020719cb0735351bf5361bd68594b5419155408df55000022745743d,
0x13eb8451469bf0020000058730db8350097303cf93c3e71bd60375d3e31b75ff7583df1ab5fb7503db1a05f774a3d71905f37423d11785ed73600752c0dc9e31f294b18578c03f9e69155408df5500002270a543d65d9eb00206f4150719b15810a83008c11ba9e91f294b0ab9cc07353594b54191554022b1ca6071c63eb845,
0x12c54827265be49970249a74075547a7215fd1b17387473e13815f51966691ef3d936728c00a6619c12911e228f1e129352e28b65b1bf53694b5414562f87144c82c19901836cc2c99e817d6c040710c5b747e6fa2a93388170ab9cc32d77833177a32f77933377b47371c73173703d53042015b5d04c748c72b74a7636071c6,
0x19cc32d77833177a32f77933377b40a11b5ba48a47671e7348433d535765d9eb0020000058730097303cf93c00752c0db83560375d5f774a0dc9e31f294b1bf53694b5419155408df5500002270a543d3d89ec9b61bd0c81b30c259b46b58943a1bb7dd0749ea47748a5bb11b40b82817f6ca41614403a9c95c64b040e12b444,
0x10dc9e300752c8df5500002270a543d9ed41a6c524e5810a83008c11ba9e90709b44442c570249a47a7217387475f519640710c5b747e6fa2a947371c7317370759b54402b76fe48b4562f87144c848c72b74a7636071c63eb8451469bf3e71bd3e31b75ff7583df1ab5fb7503db1a03d71905f37423d11785ed7363388170ab,
0x171c73173747d72373b74b48972a74775e18578c03f9e691554042015b5d04c722b1ca4562f87144c848c72b74a7633388170ab9cc32d77833177a32f77933377b1f294b6071c63eb8451469bf0020000058730db8350097303cf93c3e71bd60375d3e31b75ff7583df1ab5fb7503db1a05f774a3d71905f37423d11785ed736,
0x158041559a46406e0020719c31bb8de47b49903a0015bf12b0397ee40f87e4161445c64b04827267407555fd1b13e13816691f028e9c16603673d89ec1bd6850759b540a11b4402b75ba48a6fe48b47671e7348433d535765d9eb2c19901836cc2c99e817d6c040710c5b747e6fa2a90e18ad03d5300735351bf53694b541473,
0x14292fd57a2f95785850b71b80071b79ef2fb6b11bf5363035371bd6852f78f700094a3d44410741ba07143a1b23001b49f000c2ff25a2fd2596c86e12f957507353530353700094a3d44412f643a3002fa1b79ef0071b50d71b30eb1b90b71b70b659044c59a4645844240001be45744144d1bc1ba06f9ee95c1b50a51b30eb,
0x11469bf3e71bd3e31b75ff7583df1ab5fb7503db1a03d71905f37423d11785ed7363388170ab9cc32d77833177a32f77933377b40a11b5ba48a47671e7348433d535765d1e10020000058730097303cf93c00752c0db83560375d5f774a0dc9e31f294b1bf53694b5419155408df5500002270a528f1ba1b59f125a2fe00c6c8,
0x10ad18753147371c73173747571d73373b47d72373b74b48572874375948972a74775e18578c42015b5d04c71818e318381f03a0010397ee4161445c64b003d53003f9e607000206f9ee1bd68544c2dd70a4b14827267407555fd1b13e13816691f00735350759b54402b76fe48b4562f87144c848c72b74a7636071c63eb845,
0x111b5ba48a47671e7348433d535765d1e11f294b3e13816691f00020000058730db83560375d5f774a0dc9e30097303cf93c00752c03d5309155408df55003f9e60002270a528f1ba9f29be2c89c65650902c722c17c0062c32096a13f017f7be6913b941914c4091135c94b95b948570c2e76fc2af44e45643e41f5920de582,
0x168d6a12cb53230353743d9ed44c2dd70a4b11bd6850759b54402b76fe48b4562f87144c848c72b74a7636071c63eb8451469bf3e71bd3e31b75ff7583df1ab5fb7503db1a03d71905f37423d11785ed7363388170ab9cc32d77833177a32f77933377b1bf53694b54103a0010397ee4161445c64b04827267407555fd1b140a,
0x19bf0020000058730db8350097303cf93c3e71bd60375d3e31b75ff7583df1ab5fb7503db1a05f774a3d71905f37423d11785ed7360dc9e300752c8df5500002270a528f9f38e217f7be4078e14098df3009f01b59f11b30a458141843b81207000206f9ee07353547371c73173747571d73373b6c3849405804549656187531,
0x106f46447a8de59b0ef3008c11ba9f24161440759b55c64b040a11b4402b74827265ba48a6fe48b74075547671e5fd1b17348433e13813d53576691f065d1e10e18ad0735351bf53694b54191554047371c73173722b1ca4562f87144c848c72b74a7633388170ab9cc32d77833177a32f77933377b1f294b6071c63eb845146,
0x17387475f519603f9e642015b5d04c748c72b74a7636071c63eb8451469bf3e71bd3e31b75ff7583df1ab5fb7503db1a03d71905f37423d11785ed7361f294b3d93676619c128f9f30020000058730db83560375d5f774a0dc9e30097303cf93c00752c9155408df5500002270a50741bb9f487e4078e140e12b0700025be499,
0x177833177a32f77933377b1f294b0002270a50749f52cd44643f7054a26ce26c5c01334103d65549741836cc2c99e817d6c04078e107000206f4335890c63008c103d53018753107353594b54147371c73173747d72373b74b18578c4442c570249a3388170ab9cc32d77833177a32f77933377b03a9c940e12b5be49947a721,
0x128b65b0735351bf53694b5419155404562f87144c848c72b74a7636071c63eb8451469bf3e71bd3e31b75ff7583df1ab5fb7503db1a03d71905f37423d11785ed7364442c570249a47a7217387475f51963d93676619c128f9f30020000058730db83560375d5f774a0097303cf93c00752c8df5500dc9e33388170ab9cc32d,
0x13e31b75ff7583df1ab5fb7503db1a05f774a3d71905f37423d11785ed73600752c8df5500dc9e30002270a59f61b13e13815fc7556691ef74172628c00a4834b12911e270b2dd65c35744d44c3d48435910d873571e1b600747748b1b30eb1b90c51b50c36ff2b759a4645884334419b406e0020719cb1bb9f41bd68529352e,
0x15500002279f79b61bd0c81b30c259b46b58943a1bb7dd0749f540e12b4442c55be49970249a47a7217387475f51963d93676619c128f9f34562f87144c83388170ab9cc32d77833177a32f77933377b1f294b1bf53694b54191554048c72b74a7636071c63eb8451469bf0020000058730db8350097303cf93c3e71bd60375d,
0x148c72b74a7636071c63eb8451469bf0020000058733e71bd0db8353e31b74817253df1ab47d7233db1a04797203d719047571d47371c3d117860375d5ff75873f7515fb75073b74b5f774a7377435f374273373b7317375ed7360dc9e328b65b2cb53218753103d53000973091554029352e00752c0ab9cc1f294b3cf93c8df,
0x13340710dd9f800b2c35e62c156217c9812c92102c720f2c520e6923bd1836c140a11b5ba9b247a72147671e7387477348435f51963d53573d936765d1e20380016619c129000a03b97f28f1f028d1ef41513b41113340d12340911340710c6683815c54ac5c14a35bd4955b94865b747f3e09b30a67150a59f618578c03f9e6,
0x11b970c2e70003390db0a722b44f9fa8fa5d34d41f15cc1f59610003341f248f0ab9f99611f490e1f310140717a40516e2287185b447a22d78b0aa7152251a922318e22117e47371c21f17347171a0e17340a780c22b9a05fb7505f37425ef73a7317375ed73672f7335eb7321bf53694b54f2279f70003391bc1ba0a432e332,
0x11bf5363035371bd6852f78f794b54f29352e03d5301875312cb5329155408df52900736c2279f70003390741ba0a43d83341b21b60712f82fc2fe0dc28e1f24729fd7a014d02a52a39814b5bc51c36d14f52d8df52900736c0003d828e3e60099fc0e05934561b86df0001be0711ba1bc1b643c44e9fb7287437574844bb5fe,
0x16011b46b16da2826ce2686ca25e2c322a2fa00c18379217f6b06a13f03016ae4191b818578c03a9c95ff75703f6c34201c840e19840a9a57427284226f42287184844bb22b9fa70c2e744e9fb43d2a96fb4800a67150ab9f948e72c21f1c222119522518622318574c7666067615f47455f073d0da71622d78b0e18fe73171b,
0x10dc1f273122b9fe9bf3df90c1478453d13476597c400200028b65b0099fc00590a3e72333ea2383e322e3db21f3d72146a53f92c86d36993d76953c941d1be4111a140d19160375c5f77495f374174672a73a7237367206a84024884c347c4a44784962c15625650907102ef7042cd7002bf17c00645245f44643f44242f181,
0x11bf53694b54f2279f70003390741ba0a43d83341b21b60712f82fc2fe0dc28e1f2a0056129000a14c00514902c28d79f51f3713e683614f52d29352e28b65b0008de28e00800514614a3da9ff9fa0a671544e9fb0ab9f943d17c48e72c5ed73574c7660da7160e17646061ca1bf53694b54f0003391bc1ba0a43341b6071457,
0x122aa016011800061b46b11836a32fa00c17f6b03016ae17d6c003a9c90a671540717a4201c840e19818578c0ab9f92286d803f6c348e72c2211952251862231854226f45ed73574c7666067615f47455f073d0da7160e19af22b9fe73071c4729fd3035372f78f703d5301875319155408df52900736c45646759a9b61bd685,
0x144242f1b46b16ca25e6c524a2fa00c5fb1ac3016ae4157d603a9c90a67154201c840e19840a9a50ab4d42286d85d216503f6c348e72c2211952251862231854226f474c7666067615f47455f073d0da7160e19af3035371bd68594b54f1875319155408df52900736c2279f70003390742f60a43d81b20712f82fc2fe0dc1f3,
0x13341b60714570dc1f222ba039fb44f9fa43d9ae0a67150ab49f5be12c40e26547a72130000c7387462fb6910da7160e17646061ca22aa013035372f78f745646759a9b61bd6851bf53694b54f2f92612fd2622ff2630003390741ba0a43d81b21b60716cd0dc1f3a027415f27917367206fb2a847849643d41a7002bf5810a5,
0x100014e14c3e63e2009a068451469bf3d13470020008df5290000066580043e63eb3d63da3e23de008a057171f11291ef1281f59610003d81f21ea1ec1e85bfa049fb44f9fa43d2a90a67156fb8f90ab9f96fe2b848e72c44018b74c7665f073d0da71647371c0e17647319fe6061ca1bf53694b54f1f59610003391bc1ba0a4,
0x1a0300536a14d5606601e76591db28ea001f3a020dd9f82ff2632fd2622f92616cc43845646707000259a9b606f4331b70c41b30c20735351bf5363035371bd6852f78f794b54f14f52d1875312cb5329155408df52900736c32f2c03332c13352c27022c62279f70003390741ba0a43d8445588a077a014b03b52a39852638f,
0x156509070c2e74884c347c4a447849617c00644e4567102ef7042cd7002bf1816015920de45245f44643f44242f1b46b16da2826ce2686ca25e1836a32fa00c17f6b03016ae03a9c90a67154201c840e19818578c0ab9f92286d803f6c348e72c2211952251862231854226f474c7666067615f47455f073d0da7160e19af22b,
0x142e59c0f558a0cb5860bd03d5301875312279f70003390a49143343d46996920710dc1f21b7a0890c3dea05002000009a063e322e3db21f3d72143ea2386a13f03e72332c896e2c321b4191b86a53f96993d76953c95ff75741d1be4111a140d19174272860375c5f77495f37416a84024844bb74672a73a7237367202c1562,
0x1a081f59611bf53694b54f2279f70003391bc1ba0a49143341b41b83d03d43e06996920710dc1f2a0900103b3d70393bd03f6c34111a12286d840a8d34226f45f774922b6a673a72373672047c4a44784960a67150ab9f948e72c22119522518622318574c7665f47455f073d0da7160e19bd7042cd7002bf45846f44643e442,
0x11865f073d2211955f474548e72c74c7662279f70000a49143d03d43e01f343d6fb0db22aa0a87e4161b340e1982286d840a8d34078e522b82573071c0a67154728f90ab9f948e72c22119522518622318574c7665fc7535f47455f073d0da7160e19bd6fa2a96fe2b845846f43c41844042759c0f35800a45846e61b20071b7,
0x13366d04178261f57f40aa9ae4561c922aa0a48c72b74a7626067610da7160e19bd70a2de6fa2a945846f44c44f43c41859c0f35900d65800a432d77833177a0003390a491432e3323343d03d43e00710dc1f31b3a0b71c4724807318e50a671540687e0ab4d44161b340e1985d21652286d840a8d34226f45fc753223185225,
0x144643e44242e59c0f558a0cb5860bd5850b61b60071b3a0b1f2a090dd9f81bf5361bd6852f78f794b54f03d5301875312279f70003390741ba0a491432e3323341b41b83d03d43e0699692071a0d7150ab4910a74965ba11c47972040a9997376a644018b00094a0742f60a43d40711f31b25844434597015f147722ba0c2db,
0x122318540a8d34226f474c7665f47455f073d03d5301875312279f70000a49143d46996921f322a0dba0e72373b74947c4a45f61a10a67154103d70ab4d403a0010393bd5d216503f6c32286d840a8d34226f422ba0c48e72c22119547671e22518622318574c7665f474573473e5f073d0da7160e19bd7042cd7002bf45846f,
0x182b06e00207353500094a0741ba0700dc22ba1019c47a49d22c7180a671522516a22316922116821f1670ab94f2299565f57485ea7340e07160dba0e2279f70000a49147033d469969206f0dc1f322aa0f72373b74947c4a35f61a15c01330a67154103d70ab4d403a0012286d80393bd5d216503f6c348e72c221195225186,
0x16f929f43b40c06e002071a0d69321069821f3332c132f2c007353557f95a1bd6851bf53694b54f2279f70003390741ba0a49147033341b41b83ce3d03d43e03db2c92fc2fe0dca1268d47147822c7180a671522516a22316922116821f1670ab94f2299565ea7342279f70000a491406f6f80dc22a5b40e1a117160e18510db,
0x172373173573b7495ec17a5f61a117c00647147840687e17f7e74103d718381f1818e30a67154161b340e19803a00118578c0ab9f92286d80393bd03f6c348e72c48272622119547671e22518622318540a8d34226f474c7667407545fc7535f474573473e5f073d0da7160e1a115b57fd1f3a0f22ba101f595503d530187531,
0x11875319155408df52900736c0003390741ba0a43d84453ce3d03d43e03e63db2c9a141311f09205c14a30a67150ab47a5b57fd1f59610000a43ce3db43a47047447847c1e81ee1f2a138471b20072fb2581b70b66c84255844244402b76fe48f5bb1181ee71743d2a91ed12f1eb12e1e991d6fb4801f18235c14a347371c47d,
0x14805b54760a67150ab9861f2a131ef91f1e991d48172547d72347972047571d47371c47171a73f75173b74b5f774a73774373373b73173772f7330dca122ff2632fd2626cc43443b40c06e002071a0d69321069821f07353557f95a1bd6851bf53694b54f03d53032f2c03332c13352c27022c61b50c31b90c5588a07549656,
0x167947068d4778db0ab5de22c8a722316922995622116822516a5ea7342279f700022a0dc0e10a7a175d71bc8af0005ed0aa91403f6fb075a166788df54a3ed9171f071747068d00022d1ea1e81f41ec1ee5d21f2a158d222b87b4419875bb11b40b3bd03800103b3d703f3aa41113340710c43d2a94051025c14a35b747f6fb,
0x15bf49c6ff48e5bb48d70b4b45d34d170349d48d1cb6077641f57e30735351bf53633870894b6451875319156463332fd1ed67b3312fc32d2fa1ef67c32f2fb71766a4831b65fd75636f78a4841ba5fe75a48f1d36097684801b05fa75247b19c5f57484781945f27444741845ee73c47217d5ec7384881c060275f1eb67a1e9,
0x144344b074a1893d57f7061bd685075a166fa4815b710b4073b454a0583d03485140141468b243a9150040004043aa0038273cf69854969700752c3e00813d806e3d40633ea0940095d58df5441848d756440355a3eb5523d254e3c303e8ab42115c41714540f12c40b11c4231651f2a154412b844d2de4452c65d14ca5c74b3,
0x129a33129932f29832d2971ef0fe1ed0fd48f1d34801b047819447418447217d6f84745b44731e96791eb67a4778db6097685fa7525f27445ee73c5ec73847068d0e078b36f78a1f57e300022a0aa0a522822da195468de6981ba6e43ce7061b509d1b309c0096be57e40c06e0021bd6850735351bf53600094a07043b43d43f,
0x17345eba1a22da192279f700022a0dc0aa0a5228a1b71822516a22316922116821f1672279f700022a22822c5eba1a3a453066b00869814f52d3ec6788df54a1f07173ce7cb1f310b4070ab58141c1bc8af074a1844a2d54422be43e2ae43c2a843a29f0719af33870891564694b6457084aa7004936fc4845b647c6fa47d333,
0x14161b35fc7535c64b04827267407545d24ce48e72c74c7663312b23332b36fe48b1ed1175ba48a47671e73473e32f2c070249a1eb1265be49947a7217387461e91565d04c732d2f17144c848c72b74a7620a47150000aa0a622940b0db03e338a1d70833930136f33f00022a94a74d717458a1c1862247b85f073d0da7160e1,
0x14516cc4385910d75890c31b49e130124f2ff24d2f72481b30a46c54195814181bd68500094a07444144544d43a3d140700543c071a1e83c4069e05b610a3d03485140141468b20040000038270093a453066b14f52d00752c3367e13ea1593e01423ec1628df54a3d8a043d48e71f06d11f38171f57e391555240e1985f4745,
0x103d53007353540e1985f47454161b35fc75303f6c31875315ba48a5d04c748c72b74a7625d24ce48e72c74c76607584b1bf53694b5419155524402b76fe48b47671e73473e4442c570249a47a72173874644c2dd70a4b148272674075400752c0001f40a60a522940b0db4234593398de0085b71f2a1f86b2fb2752fd2626d4,
0x107584b1bf5364402b76fe48b47671e73473e4442c570249a47a72173874644c2dd70a4b148272674075400752c0000a503c94a0db42303e4593398de0085b740743c1f1a204176c424f5800a93008c106e0021ba6ce071a1e43d2a96fb47e47371c7317355ec17a0040004069e00038273d01093ea15943b84a3d48e71f06d1,
0x14b14827267407540000a594a0db07433900600857e6c265840743c3d1a224176c424f5800a93008c106e0021ba6ce0735350000a594a0db07433940743c3d1070a214176c424f5800a93008c106e0021ba6ce071a1e0040000038273d01093ea15943b84a3d41190735355ba48a5d04c748c72b74a7625d24ce48e72c74c766,
0x16d627e2fe8f330353794b54191555244f2e770d4b94857287437575fe1b80000a52290db33940743c3e341941d5c95cd071a248eb17d8a240e1985f47454161b35fc75318578c9155520002290db03e3d00052c8a23a1e43b411070a210040000033474402b76fe48b47671e73473e4442c570249a47a72173874644c2dd70a,
0x10a594a0db0743398de008003070a2645d6da2875960e93008c106e0021ba6ce4532ef071a247114c148972a74775c6021be5cc1545c814c41c3f94183f003a0010393ad68f2076a42336a022e2c8a233e288b1470145153483e696903d53007353594b5419155520000a52290db03e0743398de0081f340743c3d0005a25457,
0x103e1bc44544d8de3344071f03d00030711b21ba3ea28da280071b70d81b90c51b50c35904515884386d52776cd2630001be1bc44544d0711b21ba3d83e02ffa270ef3eb82759a4643d492906e0021ba6ce0735351bf5361bd6854402b76fe48b47671e73473e4442c570249a47a7217387464562f87144c848c72b74a762000,
0x11bb8c100094a07444144d29228a00307143a3001b252528c2ff3e0a2a8aa17d09054a3b156440203a0010393ff68f2076a923800003c18642103e1844073d03ea2c9a298aa17d09054a3b156440268f2076a92382c85b62ffa2703a9c93e13813d93676691ef6611e61875311bf53694b54118578c2279f700091436a40f421,
0x100a28f1f06683813e0a2a2fe5b62c9a2928da2852403514600514d04714b04614904552f39b03d53018753118578c1bd68514f52d67279e29352e1bb8c194b5412279f700091436a40f42103e07444144544d8de28a3344071f03d000307143a3001b23eaa2b3573d49f065d1e11b50d728e00a5904512911f16d5277669382,
0x14201c860676103f6c31875314402b76fe48b47671e73473e4442c570249a47a72173874644c2dd70a4b148272674075400752c57f7063cf6981bd68507584b1bf53694b5419155526597c428b65b29352e0001f40a60a522940b0db4234593398de0086c25b7a2c4385890c36cd2631b49f03d93673d53576611e865d1e2290,
0x12632fe00c3d987f2fb2752fd26214d0346d44516cc4385237da2f95735910d75890c31470441b49f052e39a3d58273eaa2b1bb8c12f72481b30a43018e16c541958141843b411070a263df90c002000005a253d1a221f1a2043d2a96fb47e47371c7317355ec17a40610b33577c1f2a1f36b78503d53030353740e1985f4745,
0x13e7452409474183071a2f8b23e01423d81293d41190005bb5bf5c78de0051461f1a2e0141468b25153480040000038273d110a3e01423d8a043d48e71f06d15c64b04827267407541ed1175ba48a47671e73473e1eb1265be49947a7217387461e91565d04c748c72b74a76200752c0001f40a60a50db8de0085b63eb1f2a2d,
0x14472cd7058f14103d769821f3da3721820066621ea18107f28e00a55a3ea2911f169f22817f7e766938494b54103a0010398ea18578c18753103d5302279f70000a59140db40f41703e07433929228a1f317c2c90053e728c4524094743e0a306a31bb0e92ff2853018df59745e6db45f1bd68594b5410000a59140743391f3,
0x172a74775c6021be5cc15441c3f96a42333e696944f2e770d4b94857287437575fe1b85c814c4183f06a022e3e288b1470145153482c88eb03a0010398ea4161b35fc75340e1985f474518578c18753103d5309155520000a52290db03e0743398de0086c23eb1f33d017c0053d5a318762fd57e2fb57d2f957c1ba6ce071a2f,
0x11f33d017c005a329e11b39a81b50de2ff285183a2f3018df5934566db45f43b4110709b43d98b23e0a3047571d7337395ee1814083b969020b3d29014402b76fe48b47671e73473e4442c570249a47a7217387464562f87144c848c72b74a76229352e28b65b57f7063cf6981bf5361bd68594b54128d79f4532ef7114c1489,
0x11be5cc1543e288b41c3f91470146a42335153483e69690735354402b76fe48b47671e73473e4442c570249a47a7217387464562f87144c848c72b74a76257f7063cf6981bf5361bd68594b5412c88eb03a0010398ea4161b35fc75340e1985f474518578c18753103d5309155520000a522940b0db03e0743398de0086c23eb,
0x155240e1985f47454161b35fc7534201c860676100752c14f52d28b65b0001f40a60a522940b0db03e0743398de0086c25b63eba339f01b39a81b50de1bb0e930128759345659745e6db45f43b41107000218381f06f9293d5a3144f2e770d4b94857284532ef7437577114c15fe1b85c814c48972a4183f074775c6a022e602,
0x10db4234593394048de008a353676611e83d821929000a6963d128f1f055306b66838128d1e017e8e23e087e65d9193d13476597c428b65b29352e00091440b40f41703e8de0080034062c903b3d4a3403414c8205237da5243801470443e087e52e39a3d58273df90c002000005a3217d6c03d19e040710c1f2a2d03d530915,
0x17170020001f115900539c3eba335b7a2c67279e6c384928b65b3cf69803d53030353740e1985f47454161b35fc7534201c860676118578c03f6c31875311ed1171ef1185ba48a47671e73473e1eb1265be49947a7217387461e91565d04c748c72b74a76207584b1bf53694b54191555200752c29352e0001f40a60a522940b,
0x140b0db4234593394048dea373a768c20403a0012c88eb0398ea03d53018753140e1985f47454161b35fc75318578c9155520002290db03e4043cf17ca3600618107f18306d55a3ea5523d169f22817f7e76972193e13813d93676691ef6611e628c00a2911e228f1e165c3573d4a3403a0012c88eb0398ea17d6c040710c1f2,
0x10708ed3ed3a43ce730008a3553066b14f52d36b78503d5304201c86067615d24ce7164cf48e72c74c76618578c03f6c31875311ed1171ef1185ba48a1eb1265be4991e91565d04c748c72b74a7621bd68507584b1bf53694b5419155524402b76fe48b47671e73473e4442c570249a47a7217387462279f70001f40a60a5229,
0x17387461e91565d04c748c72b74a76207584b1bf53694b5419155524402b76fe48b47671e73473e0001f40a60a522940b0db423459339404a388f01b98ef2fe5b61b30a41bb8c16c54195814183018e143d6b92c920447371c68d3a773173503a0015ec17a0393fe4066c056509017ca364714735b51011f27171f11623352fe,
0x10a41b28ee5814184472cd3018e143d6b97058f847371c03a0017317354714730393fe5ec17a5b51015650904069e01f27170706ce2f78f717c8eb3d034b3ce3451f154a1bb5462c95450065298dea3703d53040e1985f47454161b35fc7534201c860676118578c03f6c31875311ed1171ef1185ba48a1eb1265be49947a721,
0x16a12c72022c52012c320003a0015ec17a18305668c8040393a52c15624066c056509055206a54a05354904c03d5302cb53294b5419155524201c86067615d24ce48e72c74c7661ed1171ef1185ba48a47671e73473e1eb1265be49947a7217387461e91565d04c748c72b74a7620001f40a522940b0db03e07433940517da39,
0x172b74a7621bd6854402b76fe48b47671e73473e4442c570249a47a72173874653066b14f52d2279f70001f40a594a0db42340f4174210743398de4074723cfa3a9bc1bb8c13d936e3018e151c9051f271714d0471490451f116252f39f3ed3a453066b00869814f52d8df5453ea23847371c0708ed2c800b6a84027317353ce,
0x12279f700022a0dc0aa0a6a3c80468d6a154965600003c1862ca03e4053cea3b0071b70cb1b50ca58b43e4472cd1b98ef7058f11b30a44108f26c541958141843d2a91bb8c16fb47e3018e15b610c1f27171f11623ed3a40086980708ed1bf5365d24ce48e72c74c7661ed1171ef1185ba48a1eb1265be4991e91565d04c748c,
0x17315ea16e404a38338a1d1bd68507584b458a1c1e91561eb1261ef1181ed11718578c7164cf5d24ce5d04c75be4995ba48a03f6c348e72c48c72b4161b347a72140e19847671e4226f474c76674a7625fc7537387465f474573473e1bf5360da71694b5412cb53218753103d53040a9a50e1956915552228a1b0a47151f57e3,
0x148c72b74a7622279f70000aa0a70db22903e0a50743cf8dea3d57a1b80072fc86b1b70cb1b50ca2fb26858b43e6cf43f4472cd7058f11b39a84108b81836a32f78f72ff2453012471bb0a16c341057f40f43b2a06f94755b41021f27171f11623ed3a40086980708ed3cea3b53066b14f52d8df5452c88eb17da3947171a72f,
0x11120708ed4157d64097d73388171f27171f11623352fe3ed3a453066b00869814f52d1f57e336b78540e1985f47454201c860676194b54118578c9155525d24ce7164cf48e72c74c7663312b23332b36fe48b1ed1171ef1185ba48a47671e73473e32f2c070249a1eb1265be49947a7217387461e91565d04c732d2f17144c8,
0x10065299155521ed1171ef1185ba48a47671e73473e1eb1265be49947a7217387461e91565d04c748c72b74a7620001f40a70db22903e0a58dfa3e5b62c920b1bb0b12ff2536913b93d235403a9c95170193d936e14600551c90558341f6c742014d01714b01614901543f2af51434c6fd4873d17a74754835fb1ac5ef1805b9,
0x120b68f2072c8a3f4201c860676103d53018753118578c9155520000db22903e8de0084083d03d3a4001951634e1460050020001495e914b5ee14d5f1005a2317c8eb40e1985f47454161b35fc75318578c91555200752c14f52d0000db22903e8de0083d03d32c8a3f1ac5fa7a74157d65ef7a41f27173d23533d034b1f154a,
0x16c14157d633881740e1985f47454161b35fc7534201c860676103d5309155523312b23332b36fe48b47671e73473e32f2c070249a47a72173874632d2f17144c848c72b74a7622279f70000aa0a70db22940b03e0a51f3a4271c47247f7317355b610c5ec17a0000a70db2291f3407a416c017c9094073ad03800103b3b9690,
0x11261ed1177164cf5d04c75c64b05be4995ba48a1f57e347671e73473e47a72173874648272674075448c72b74a76248e72c74c76640e1985f47454161b35fc75303f6c31875314226f41bf53694b5419155522287b82251865f073d2279f700022a0aa0a70db40b0a5a434a147c4a37058f15c01334108b817d6c0407a41183,
0x10a70db22940b03e1f25b63ce1ec1ea3d1a4500618108b17f0835613f855d3ef03a0010398ea00040f41703c18603e18441841c18217ca4471c73173547247f5ec17a5b610a4069e03d03485140141468b20040000038273ea1593e01423d41193d8a041f06d11f3a420097303cfa3d00752c8dfa3e07584b458a1c1e91561eb,
0x13fe2c156256509017ca441836c141d1be4191b84151ad60375c5ff7575fb74f74672a74272873e7254884c24844ba4804ac5cc1515c81495c41371ee7170040001f110a00334740e1985f47454161b35fc7534201c860676103d5301875312cb53218578c9155521e91056597c428b65b00973029352e8df5290073450001f4,
0x15b747f47371c7317355ec17a28b65b00973014f52d8df5290073452c156203a0010393fe5650904201c860676103d5309155522c322a0000a70db22903e0a41f24073ce1ec1ea3d017d69c6a06a4a4600a28f1f628d1f22911ee66f39666b38c66737c3e72333e322e3df2252c896e2c322a6a53f96a13f069d3e103a001039,
0x17193312c87054a447d7233352c23332c132f2c073b74970249e1bb7ed5f61a15bfa043e13804103d73d987f52582069821f14d0343da9bf5237da14704452e39a3d58270020000059693e72333e322e3df2253eaa292c896e47a72173874640e1985f47451875312cb5321bf53694b54118578c32d2a13372a76fb4801e9105,
0x173029352e8df5290073451bd6850000a747b48394a1f21e83ce1ec1ea41d1f133943c4520033ea2904574460741baa4986b3012872fd2831bd68500094a41d0742f61b22fe2fa6daa489b61bd0f21b30e459b46b5964611bb7dd0004211be452457075a4795c1b50a51bd0c81b30c258041b58943a074a1443d2a94442c5338,
0x103d5309155522c72230000aa0a70db22903e0a41f24073ce1ec1ea3d017d69c418a4a00a28f1f028d1e66683816603673e01423d8a045c64b55be49e70b2dd7032c544d44c4454335910d75890c31b40071b90e71b70e659745d6daa482fb86c2ff28b1b30eb6de46559a46406e0022f78f707182a0735351bf53628b65b009,
0x19aa3387e11f07171ef1513332ea5cd4c27114c348972a74775c6021be41c3f96a4a462c322a6a13f01f57e347a72173874648272674075448c72b74a7622cb5320735351bf53694b54118578c3372a76fb4801e91055b747f47371c7317355ec17a00973014f52d8df5290073452c156203a0010393fe5650904201c8606761,
0x11ba59aa4c00206f4640716a959b0ef3008c107353594b5419155520000a70db2294073393ea4570741bba4b00206f4640716a959b0ef3008c11baa49075a474472cd7054a447d7234562f873b7497144cc5f61a12915e75d11591460054106d32c400b3eb9671495e914b5ee14d5f10020002c92320059694532ef3e715243d,
0x13ce1ec1ea3d017d69ca4e00206f44c07143e5910d858a0cb1b60071b30eb59aa4c1b90c51b50c3588a071bba4b1bd6850735351bf53694b54191555243d2a96fb48047371c7317355ec17a0000a70db2290a440733944e3ea4573d844644544d074a4d0020719fb06f4641b70ed0735351bf5361bd68500094a43c44e457074,
0x12c522b5fe1b86a03f1418a4a2c72231f57e347a72173874648272674075448c72b74a7622cb5321bf53694b54118578c3372a76fb4801e91055b747f47371c7317355ec17a28b65b00973014f52d29352e8df52900734555d0822c156203a0010393fe5650904201c860676103d5309155520000aa0a70db22903e0a41f2407,
0x1a4d44c2dd4442c54472cd70a4b570249e7054a45c71425bfa0447d7233e13813d936773b7496691ef6611e65f61a14562f828c00a4103d77144cc2915e628f5e369821b5d11591460050020002c200b3eb9671495e914b5ee14d5f1005a232c922d44f2e73e314a3387e11f07173332e21ef14970d4bb5c94ba485728743757,
0x11bf5361bd6852f78f700094a3ea41d4574520741ba1b2589a506c64442c54402b770249e6fe48f5bfa045bb1193d93673d535706e0026611e865d1e207182a290a490735351bf5361bd6850000a747747b48394a1f21e83ce1ec1ea1f133943c3ea00341d4574520741ba446a4f0c91b29b61bd0f258a44159b46b1bb7dd074,
0x175448c72b74a7624201c860676103d5302cb5320735351bf53694b54118578c9155523372a76fb4801e91055b747f47371c7317355ec17a28b65b00973029352e8df5290073450000aa0a70db22903e0a41f24073ce1ec1ea3d017da51a482ff28b6db45d6de46506e00207145e5960e61b60072fb6b11b90c51b50c3073535,
0x148972a74375774775c5fe1b84562f86021be4183f07144cc41c3f96a022c5d11590020006a496e2c600b3eb967005a232c922443d2a93df1393387e11f07173332d11ef1377094ad5c54ac48172573f74f5fa1ad4143e12c52222c322169ca4e03a0010393fe2c15625650901f57e347671e73473e47a721738746482726740,
0x147371c7317355ec17a0000aa0a70db22940b03e0a41f24073ce1ec1eaa523816691f03e014228e00a5c64b52911e828d1e670b2dd66036744d44c3d8a045910d75be49e1b40077032c51b90cc44543358a43b06e0020719fb1b70c4589a50446a4f1b30eb59aa4c1bba4b1bd685075a4744f2e74532ef70d4bb7114c3485728,
0x136652e39a00200000596252499300973014f52d8df5290073450003ce3eb3da3e23d03d93e1a540071b70d81b90c51b50c31b30eb59044c58843359a4640001be1bc1ba45744544d06fa533b168f20703a0012c88eb0398ea54b8aa17da513d1a451f57e340e1985f47454161b35fc75303d53018753118578c9155525b747f,
0x168594b5410009140a440717d2c93d83e741d43c33944544d4520741baa58a482ff2852fb2821b30a46db45f58141800094a3e741d43c4520742f6071a5701414688b5153480097308df5290073450003ce3e23d0005a5687f14d02a14704451c36652e39a0097308df5290073450003ce3eb3d9003a5582014d02a14704451c,
0x165b00973014f52d8df5290073453332c13312d83ea2386a840203a0010393fe03d5309155525650904201c86067610000a70db22903e0a41f24073ce32e70370b17d2c93d23da3e21f03d0a598471b20072fb2751b70d82ff2632fd2626d444d59044c6cc43406e002071a571b90c51b50c3588a072f78f70735351bf5361bd,
0x11b30c21b90a71b70a61b50a558943a58041b074a581bb7ed4532ef44c2dd4442c533871943d9a93352c27114c348972a74775c6021be3e138041c3f95258206a423314d0343e69bf5237da1470443d9a5552e39a3df90c002000005a563d590140e1985f47451bf53694b54132d2a13372a76fb48047371c7317355ec17a28b,
0x17575f77495ef73974272873a72373271d4844ba70a4b547c4a370249e47448632f76b5c81475c713f5c012e5bf1265b810f47a72173874648272674075440e1985f47454161b35fc7534201c860676103d5309155526597c428b65b00973029352e8df5290073450000aa0a70db22940b03e0a41f24073ce1eba5a0071bd0c8,
0x10db229184039a5c8a42c723117c9742c921f2c521c18308c6a53f95553d66993d75613f80001862ca1848de41041c0053db03ba5b00a28f1ea2911f428d1f266337266b38c0040000033473d0a591f11103e322e3db21f3d320b6a13f06993d76913b903a0010393fe2c86d456509017c8b81837924191b84111a14091815ff,
0x11b6a5f9f043b4113016a907000206f4241b30a45850b65810a607353594b5419155520000a70db2294076c257e3d43394411ba0741b41b7a5e2332c88a43e690a3dba5b2c521c6993d717c9745553d618308c5613f82c72316a53f90001862ca18403b8de41041c005a5d0905643fe17c9094201c8606761187531915552000,
0x14073cea610ad1b4a5e5830ae1b6a5f91555243d2a96fb48047371c7317355ec17a0000a70db2294076c257e17d2c93d433944d4413e01ba44e074a608471b20072fd2591b90b72ff2772fb2751b50d76c84255844246d444d59044c06e0020719fb0735351bf5361bd68594b54100091440717d2c943c44d4413e01ba44e074,
0x15bc11f5bb1171eca521eba5a6597c429352e14f52d57f9106c384928b65b8df529405a3b00973000734547671e73473e4827267407544161b35fc7534201c86067611875312cb5321bf53630353794b54103a001039a5c18578c03d53091555232d2a13372a76fb48047371c7317355ec17a0000aa0a70db22940b03e0a41f2,
0x18273d13473df90c3ea2383e72333db21f3d72140020006a84022c800b005a5d2c15625650902c723117c9742c521c2c321b18308c6a53f96953c95553d66993d75613f841d1be4111a140d19160375c5f77495f374174672a73a7237367203332b34884c270a4b547c4a34784956fe48f33176e32f76d5cc1505c71405c012f,
0x114701e14d01751935e51434c3d41193d110a0005b614e0095255bb1f1a636e61bd0ba00040b1be1ba1b61b8584a626e61bd0dc1b90a71b70a658542b59145358041b074a6044f2e770d4bb4857281bb7ed7437573e13805fe1b85258204402b744c2dd43d2a94183f014d0343387196a022e5237da3352b43e2a051478453d5,
0x19155520001f40a70db22903b1f21e83db3e32c01ea410a6620b2c86d46913b94191b84111a14091815ff7575f77495ef73974272873a72373271d4844ba47c4a34744865c81475c012e5b810f4201c860676103a001039a5c18578c03d5309155520000a70db22903e3d317d1eba6582014d02e14702b00014e52551fa64820,
0x103151801e5170191f57e34827267407541875312cb53203a001039a5c18578c03d53017f7e740e1985f47454161b35fc7539155523da37551fa6452438714f52d8df5290073860000aa0a70db22940b03e1f21e83e0009147a677284844ba7437575c814a5fe1b81f07171ed6b34186d31ef6b42c921f2c321b6993d72cb532,
0x118403b8de14d3ea17da6896e2c322a2c92256a53f96a13f069d3e141d1be4191b84151ad60375c5ff7575fb74f74672a74272873e7254884c24844ba4804ac5cc1515c81495c41371ee7171ed12f1f18235c14a347d72373b7495f61a1410a661eba652c156217c00618381f1818e33e238f3de37e3d535e3d2354527039523,
0x13d034c52e04751b02651701c51501714c820147a6752438700869814f52d8df52917f7e70073861f57e340e1985f47454161b35fc7534201c860676118753103a001039a5c18578c03d5309155521e91055b747f47371c7317355ec17a3cea610000aa0a70db22940b03e0a41f24073e0a692386a84022c85f1565090000421,
0x101f3d821951935e6963d13d481f55306d14f52d8df54500091440b40f03e03b00914c2c9183a6a72548091f73f74f1ee9205fa1ad47972047571d4146c173774173373918200647171a5f21915ee18118107f72f73140c3c94083b955a3ea5ea16e69421469020b69f228404a362c88eb17da681f110a3eb39f3d63643d2354,
0x17427284884c24844ba5cc1515c81491ee7171ed12f1eb12e5c14a347d72373b7495f61a14108b8183a6a1f110a3d020768e3b12c88eb54b8aa40e1985f47454161b35fc75318753103a001039a5c18578c03d5309155521e91055b747f47371c7317355ec17a0001f40a70db22940b03e1f240700914c17ca6b90551d36e149,
0x13884201c86067612cb53203a001039a5c18578c03d5309155521e91055b747f47371c7317355ec17a0001f40a70db22940b03e1f24073e1009a6e0051495e914b5ee8df52a00018414614c17d2c814ea6d00514b04614904552f39f14f52d3ea2388df54500000914614c6a92c9a6ca4441d1be4191b860375c5ff75774672a,
0x103a001039a5c18578c03d5309155520000aa0a70db22940b03e0a41f2407a6f1b85ff7574183f07427286a022a4844ba2c26b45c81491ee7171ed12f5c14a347d72373b7495f61a1410a661eba651f154a3e238f3da3753d23548de52d52703d51f02f51701d14ea6d2c9a6c6a84022c156256509017ca6b14d038147035525,
0x10a70db22940b03e17c1efa701b85ff7574183f07427286a022a4844ba2c26b45c81491ee7171ed12f5c14a347d72373b7495f61a1410a662c15621eba6517c8eb3e238e3da3743d23531f154a2c95450065298de698009a6e3e0a693cea611e91055b747f47371c7317355ec17a1f57e340e1985f47454161b35fc7532cb532,
0x17234884c247c4a35cc1505c012f40e1985f47454161b35fc75303a001039a5c18578c03d5309155520000a70db22903e17c1eda71a441836c141d1be4191b84151ad60375c5ff7575fb74f74672a74272873e7254884c24844ba4804ac5cc1515c81495c413740e1985f47454161b35fc75303d53018753118578c915552000,
0x141d4520741ba06f1b22fe589a7527e2fe6a36d74573016ae1bd68594b5419155520000a70db22903b1833e333944e0741ba071a749ff14b02d28f1ea51f3716633720008de0080051463daa7300a28d1e62911e228f1e166036765c35700029228a3d53d9003a7208c5613f81828b841d1be4111a160375c5f774974672a73a,
0x146406e002071a742f78f707353544f2e770d4bb4857287437575fe1b81bd685075a474532ef7114c348972a74775c6021be41c3f856008c1bf5364201c860676194b5419155520000a70db22940b03b1834193e33d33db33945743e4461baa7645d6daa485960e62fb6b11b60071b90c51b50c31bf5361bd6852f78f700094a,
0x108c55306d1f57e348c72b74a76240e1985f47454201c86067611bf53694b54103a001039a5c18578c03d5309155523cf69867279e28b65b29352e8df52900734b0000aa0a70db22940b03e1f23d02c91ee1ec0081f0183a770071b58461b90e72fd25959745d6c825d1b70c46daa483006a32fb86c589a752ff86a1b30eb59a,
0x15ee1813352e33daa733e18b2408a4014701428d79f3d29015153483e69693e2a563ea39c004000003a727144cc32d7695d11561e87173312e932f2e01eb1473372d43332d17114c370d4bb5c94ba7094ad48972a48572848172574775c74375773f74f6021be3d82195fe1b85fa1ad41c3f86963d13d481f4187924146c1560,
0x10e23008c107353594b54191555244f2e770d4bb4857287437575fe1b80000a70db22903b3e34193390741bba786ad0708763008c12fd57e2fb57d2f957c1baa764472cd7054a440c6a747d7233d636243f2af73b74965e1e46fd487075a475f61a128e00a47571d4562f84532ef4103d72911f173373933871969821f669384,
0x140c57f910405a3b2cb53218753103d5303cf6988df52900734b3d19e01bf53694b5415960e66cf43d58a0cb00091440b40f41703e03b4062c900844e4461ba2f606f6df1b23001b7452a7a0071b70cb1b90e01b50de58b43d5934556ce26c6d62800001be41141944e4461bc1ba06f1b2301a7945506e0026d62800716ae592,
0x103e03b4062c90084113e344e4574464521bc1ba2f606fa7c2193d9a723d4a346963d100200055306b00596917e0063e723318108b6a53f95613f818753118578c29352e28b65b8df52900734b3d19e000091440b40f41703e03b40617c2c900818241ca7ba340020003d58fd0059693e72853ea28b3db26a6db45d2fe98e43b,
0x1001039a5c18578c03d5304161b35fc75340e1985f47459155520000a70db22940b03e4060081823e3339457074a7d0071b90e01b50de5934556d627e1b7a7a2fe98e301a791b30eb6de46559a46443b40c57f910405a3b2cb53218753103d5303cf6988df52900734b3d19e01bf53694b5414183f06a022e00091440b40f417,
0x140b03e40600818232c7153e3a7ea482fb2682ff27e1b39a86db45f6cf43f6d74573016ae07000206fa7c2f78f71bba781bd68507353594b54144f2e770d4bb4857287437575fe1b84183f06a022e4472cd7054a447d72373b7495f61a14108b84532ef7114c348972a74775c6021be41ca7b2c88eb17d6c04201c860676103a,
0x1a47074a7d4532ef4562f83387193352e33332e270d4bb4857287437575fe1b84183f06a022e1bf53694b54132f2c73312c83372cb7054a447d72373b7495f61a14108b87114c348972a74775c6021be41ca7b2c88eb17d6c04201c860676103a001039a5c18578c03d5304161b35fc75340e1985f47459155520000a70db229,
0x1a7e7144cc32d7695d11561e87171eb12e5c14a347d72373b7495f61a14108b8183a771f57e348c72b74a76218753103a001039a5c18578c2c88eb29352e1efa701eda7117d6c003d5304201c86067613cf69828b65b8df52900734b3d19e040e1985f47454161b35fc7539155520000aa0a70db22940b03e1f24060081f0a7f,
0x14108b818753103a001039a5c18578c2c88eb17d6c003d5304201c860676129352e28b65b8df52900734b3d19e040e1985f47454161b35fc7539155520000a70db22940b03e4060081f1182a803ea55b07f69f2281800063e138117f06b6691ef5523d128c00a6972192911e228f1e13d9a7265c3573d4a34002000005a563e3,
0x15304201c860676129352e8df52900734b3d19e040e1985f47454161b35fc7539155520000aa0a70db22940b03e1f2406008a8122869e3ea3e138155b07f6691ef18000628c00a17f08a2911e228f1e15603fa65c3573d4a346a52320020003e715200585c5cd4c25c14a348972a47d72374775c73b7496021be5f61a141ca7b,
0x100514d01714b01614901551434c008a8114f52d8df52900734b3d19e0407a6f91555240e1985f47454161b35fc7530000aa0a70db22940b03e0a41f2a8214a3e2a565c94ba004000485728003a727437573d82195fe1b86963d13d481f41879255306d182a801f0a7f28b65b3cf69803a001039a5c18578c2c88eb17d6c003d,
0x148e72c47671e74c76673473e0da71640a9a50e19560000dc0ab229a8472373b74947c4a35f61a15c013341097f407a414157d61f2a8203a001039a5c0a5a4318578c03f6c318753103d53040a9a59155522287b82251864226f45f073d0da7160e1a170a6a3c2279f700022a0dc0aaa8387e3e13883d535e52403551801e146,
0x10fd1eb0fc1e90fb5b447a47171a72f73340516e22871822318e5f374222d78b0e17342251a95fb75022117e5ef73a21f1735ed7365eb7320dca862279f700022a0aba87a1a22d5de5ea7340e07160dba85229a840aaa8300022a0dca861862247b85f073d2279f700022a2280dba858fa1f59611f16ba1f311c5d34d45bb491,
0x13d511a0a548a47171a72f73303f99240717a1875310aba8733377657f91040516e1bf53694b54191555240b18a22871822318e5f374222d78b0e17345eb7322251a95fb75022117e5ef73a21f1735ed73647671e73473f0dca862279f700022a1f13ce5f05baa886983ce0ff0095d88df54a1f07171f59611f31011ef0fe1ed,
0x194b54191555222871822318e5f374222d78b0e17345eb7322251a95fb75022117e5ef73a21f1735ed7364472cd7054a447d72373b74b44f2e770d4bb4857287437594532ef7114c348972a74775e0dca862279f700022a3ce0a73ea5d006f339420a892b74419880754131bd9113387e143b9253372b56f94776fe48f0a6715,
0x11a15f774a4151ad03d53003f99240717a40516e18753191555222871822318e5f374222d78b0e17345eb7322251a95fb75022117e5ef73a21f1735ed7360dca862279f700022a3ea421a8a98e2ff28b30128d2f72891bb0ef1b30eb6de46559a4644562f87144cc48c72b74a7636071c840516e43b9256f947747171a72f733,
0x148972a74775e0735350aba8733377600752c29352e28b65b57f9103cf6988df54a40516e1bf53694b54191555222871822318e5f374222d78b0e17345eb7322251a95fb75022117e5ef73a21f1735ed7360dca862279f700022a1f10083d50a7a8b98d6a83ff17d6c04191b85ff75841d1be60375d03800103b97f18578c411,
0x10dca862279f700022a1f10a55d0a8ca8906e0023387e107181a3372f60a54c77144cc48c72b74a7636071c8421a8a3e13816691ef28c00a2911e228f1e165c3575d11590020003eb90107541300585c3d31113d110a43b9255cd4c25c14a35b94865b747f6f947747171a72f73347371c73173747571d73373b47d72373b74b,
0x1a873337762279f700022a1f10085f00744203d0a8e86a2fe9d12f72891b30eb30125c2fd2592fb2586de46559a4646c84251bd68500094a40a4410050744573d33e33db43e44e44606fa8d7636071c874b72b421a8a48d4c73eb15a22871822318e5f374222d78b0e17345eb7322251a95fb75022117e5ef73a21f1735ed736,
0x10735351bf5363035374402b70040000038273ea1595d0a8c00752c1bd68594b5419155524562f87144c848c72b74a7636071c83387e13372b56fe48b0a47150a7a8b3d41195baa883cf6988df54a47671e73473f40b18a22871822318e5f374222d78b0e17345eb7322251a95fb75022117e5ef73a21f1735ed7360dca860ab,
0x100c1b20072f78f72fb2682fd27c2f927b1b50de1bb0e91b90e71b70e66cf43f6d745759345659745e2ff96607000206fa8d4472cd7054a25c01314532ef44f2e743f2af3daa737114c170d4b96fd4851470145cc1525c814a5b81115153483e69693e2a563d290147571d73373b47d72373b74b48572874375948972a74775e,
0x15f374222d78b0e17345eb7322251a95fb75022117e5ef73a21f1735ed73651701914600514b01614901514d01751434a6597c429352e14f52d8df54a1b30a41bb0a95814182ff24d6c541943d2a96fb47e5b610a47371c7317370dca862279f700022a1f128a40a0a533944100507443a3d10713d3a8f4696df28d59b0eb300,
0x10dca8629352e8df54a1b30a45814182279f700022a1f128a0a53394410051bc43a43c0711ba28c6c8a909fb44f2e71b76e170d4b96c925c5c814a3009e13e238c1b50ad66a1f258341f28c00a43f2af2911df28f1de6fd48565a3525b811147571d73373b4857287437590735351bf5361bd68594b54191555222871822318e,
0x140a0a533944100507443a3d1071a913726621ea3db13128e00a5c14a22911f47042cd66b38c44643e3e314a58a0ca5c94b91b400770c2e71b90b744e9fb5844291b76e147d72373b74b4857287437590735351bf53694b54191555222871822318e5f374222d78b0e17345eb7322251a95fb75022117e5ef73a21f1735ed736,
0x100022a1f10085f071745943a420a9286b30125c2fd2592fb2586c8a9028d1dd65b3513d3a8f2ff24d2f72481bb0a91b30a46c54195814181bd68594b54191555222871822318e5f374222d78b0e17345eb7322251a95fb75022117e5ef73a21f1735ed73643d2a96fb47e5b610a47371c7317370dca862279f700022a1f128a,
0x1a883cf6981bd68507584b4224066aa7973ec70f53066b14f52d00752c67464f29352e8df54a2cb53256667d03800103b97f18578c4111a15f774a4151ad03d53003f99240717a40516e1875311bf53694b54191555222871822318e5f374222d78b0e17345eb7322251a95fb75022117e5ef73a21f1735ed7360dca862279f7,
0x11b400744d9ee4456d21bb8c11b30eb30125c1b90b71b70b659a4646c842558442459c46c06e002071a913d0a8e4562f87144c848c72b74a7636071c84191b85ff75841d1be60375d07353528b65b4402b73387e13372b540b18a3337766fe48b47671e73473f0040000038273ea1595d0a8c0a47150a7a8b0aba873d41195ba,
0x116e18753191555222871822318e5f374222d78b0e17345eb7322251a95fb75022117e5ef73a21f1735ed7360dca8629352e3cf69828b65b2279f700022a8de008005421a932082c88a468f3ae2c522754a0532c721869e3e617ca446963cd4161b340e1985fc7555f47477417267397214834b147b49a18360370b2dd7032c5,
0x173a21f1735ed7360dca86333776421a930040000038273ea1595d0a8c0a47150a7a8b0aba873d41195baa883cf69800752c8df54a2279f700022a1f10085d35f0459a9400a28f1ea28d1e96633723db21f2919086993d52c897c55497418399417d6c003800103b97f18578c4111a15f774a4151ad03d53003f99240717a405,
0x122a1f10085f045843aa95a9243b84a7163024224066aa7973ec70f53066b14f52d67464f29352e2cb53256667d03800103b97f18578c4111a15f774a4151ad03d53003f99240717a40516e1875319155523387e13372b56fe48b47671e73473f40b18a22871822318e5f374222d78b0e17345eb7322251a95fb75022117e5ef,
0x11875319155524402b74562f87144c848c72b74a7636071c8421a930040000038273ea1595d0a8c00752c3387e13372b56fe48b0a47150a7a8b3d41195baa883cf6988df54a47671e73473f40b18a22871822318e5f374222d78b0e17345eb7322251a95fb75022117e5ef73a21f1735ed7360dca860aba873337762279f7000,
0x15f0a9646e6e029459c6cf2fe86b1bb8c12f72891b30eb30125c2fd2592fb2586de46559a4646c842506e002071a913d0a8e0754131bd91107353528b65b57f9101bf53694b5414224066aa7973ec70f53066b14f52d67464f29352e2cb53256667d03800103b97f18578c4111a15f774a4151ad03d53003f99240717a40516e,
0x147671e40b18a73473f47d72373b74b48972a74775e4111a15f774a41d1be60375d0735350aba8733377600752c29352e28b65b6c384930353757f9103cf6988df54a40516e1bf53694b54191555222871822318e5f374222d78b0e17345eb7322251a95fb75022117e5ef73a21f1735ed7360dca862279f700022a1f10085d3,
0x12279f700022a1f128a3390750a50051bda9785c5c14a25cd4c17042cd7102ef44644145246158b0cf5970ea1bc9b61b30b459b46b58542b1bb7dd07400206f40c07181243aa95459a944562f87144c848c72b74a7636071c8421a930040000038273ea1595d0a8c4402b73387e13372b56fe48b0a47150a7a8b3d41195baa88,
0x15ed7360dca8629352e8df54a1bb7dd2279f700022a1f128a3390750a559a005a9885c5c14a25cd4c17042cd7102ef44644145246158b0cf5970ea47d72373b74b48972a74775e4111a15f774a41d1be22871822318e5f374222d78b0e17345eb7322251a95fb75022117e5ef73a21f1735ed73660375d0dca8629352e8df54a,
0x12251a95fb75022117e5ef73a21f1735ed7360dca863ea1595d0a8c2279f700022a1f100840b0a5003a9985c5cd4c15c14a27102ef7042cd4524614464415970e458b0c91b29b61bda9747d72373b74b48972a74775e1bf53694b54191555222871822318e5f374222d78b0e17345eb7322251a95fb75022117e5ef73a21f173,
0x17345eb7322251a95fb75022117e5ef73a21f1735ed7360dca862279f700022a1f100840b43ba9a98117d9672c99653d58273d134740918140d19103800103b97f18578c4111a15f774a6597c428b65b29352e8df54a1836c14151ad03d53003f99240717a40516e18753191555222871822318e5f374222d78b0e17345eb732,
0x10052c8a9c8f71bb57b00094a0742f7a9b4c848c72b7152f874a76345746b6071c859aa98421a93004000003a990a47150740023387080a747706f40c36f3086f892507181247171a72f7330735350aba8700752c28b65b6c384930353757f9103cf6988df54a40516e1bf53694b54191555222871822318e5f374222d78b0e1,
0x12f61ba0712fe3eb4202c93d05c95cd0a5a9d8a417c98140918140d1912cb5321836c12c520e2c720f6923bd03800103b97f18578c4111a15f774a4151ad03d53003f99240717a40516e18753191555222871822318e5f374222d78b0e17345eb7322251a95fb75022117e5ef73a21f1735ed7360dca862279f700022a8de40b,
0x173373b48572874375948972a74775e1bf53630353794b54103800103b97f18578c4111a15f774a4151ad03d53003f99240717a40516e1875319155520aba878df54a33377648c72b74a7636071c822871822318e5f374222d78b0e17345eb7322251a95fb75022117e5ef73a21f1735ed7360dca862279f700022a1f10081bc,
0x122117e5ef73a21f1735ed7360dca862279f700022a1f21f10081ee1e81ba0712fe005a9e46959b0eb6df28d1b200730000c2fb2821b70e62fd27c1b90e02f92501b50ad6db45f59745e6d74575934566c742058341f4532ef44f2e743f2af7114c170d4b96fd4855b81113d29013d49654562f83387e13372f67144c847571d,
0x178c4111a15f774a67279e28b65b1816a840d1911836c14151ad03d53003f99240717a1875311bd9112f7a9b07541343ba9a40a1895f0a965d29173ec70f53066b14f52d00752c67464f29352e1f57e30aba8757f9103cf6988df54a40516e1bf53694b54191555222871822318e5f374222d78b0e17345eb7322251a95fb750,
0x178b0e17345eb7322251a95fb75022117e5ef73a21f1735ed7360dca862279f700022a1ba07136fa9fa130a5a9d3daa731470145cc1525c814a5153483e69693e2a563d120868f3ae54a05317c00617f0915654006a82392c8a9c421a933ea39c47171a72f73347571d73373b47972073774347d72373b74b03800103b97f185,
0x19173ec70f53066b14f52d00752c67464f29352e1f57e30aba873cf6988df54a91555222871822318e5f374222d78b0e17345eb7322251a95fb75022117e5ef73a21f1735ed7360dca862279f700022a1f21f10081ee1e81ba071aa082a44732445333343d30e73173773b74b74775e94b54191555222871822318e5f374222d,
0x116e1bf53694b54191555222871822318e5f374222d78b0e17345eb7322251a95fb75022117e5ef73a21f1735ed7360dca862279f700022a1f100840b1ba06f339005aa128d6de28c3009732fea9e421a930040003ea159003a995d0a8c0a49f833870836fa9f94b54132f7743337763357771bd91143ba9a40a1895f0a965d2,
0x15654000a7a8b74a7636a82393d42106071c82c8a9c421a933ea39c47571d73373b47d72373b74b48572874375948972a74775e0aba8767279e28b65b29352e1816a840d1911836c16923bd03800103b97f18578c4111a15f774a4151ad03d53003f99240717a1875311bd9112f7a9b07541343ba9a57f9103cf6988df54a405,
0x15ef73a21f1735ed7360dca862279f700022a1f21f10081ee1e81ba339aa298e2ff86a4472cd7054a243f2af5c01314532ef44f2e76fd4853daa737114c170d4b95b81111470145cc1525c814a3d29015153483e69693e2a563d120830128d1b30eb68f3ae6de46559a46454a0534562f817c0067144c817f0910a471548c72b,
0x13bd03800103b97f18578c4111a15f774a4151ad03d53003f99240717a18753106e002071aa007353507541343ba9a40a1895f0a965d29173ec70f53066b14f52d00752c67464f29352e1f57e30aba8757f9103cf6988df54a40516e1bf53694b54191555222871822318e5f374222d78b0e17345eb7322251a95fb75022117e,
0x173a21f1735ed7360dca862279f700022a1f21f10081ee1e8337004aa3a895d115942197c3eba052c92103e71523e314a3d71213d5a8b5cd4c25c94ba5bd4953dba130a67150a5a993df90c002000005aa147171a72f73347571d73373b47972073774347d72373b74b48572874375948972a74775e6597c428b65b1836c1692,
0x174375948972a74775e3cf6986597c428b65b1836c16923bd03800103b97f18578c4111a15f774a4151ad03d53003f99240717a40516e18753191555243ba9a40a1895f0a965d29173ec70f53066b14f52d00752c67464f29352e8df54a1f57e30aba8722871822318e5f374222d78b0e17345eb7322251a95fb75022117e5ef,
0x17322251a95fb75022117e5ef73a21f1735ed7360dca862279f700022a1f21f10081ee1e8337aa472b48d4cc74a7637152f66071c85d115942197c3eba052c92103e71523e314a3d71213d5a8b5cd4c25c94ba5bd4953dba130a67150a5a993df90c00200047171a72f73347571d73373b47972073774347d72373b74b485728,
0x11bb005aa54c80a471548c72b0a7a8b74a7633d42107152f66071c82c8a9c421a93004aa36923bd40a1895f0a965d29173ec70f53066b14f52d00752c67464f29352e8df54a1f57e30aba8703800103b97f18578c4111a15f774a4151ad03d53003f99240717a40516e18753191555222871822318e5f374222d78b0e17345eb,
0x165b29352e1816a840d1911836c16923bd03800103b97f18578c4111a15f774a4151ad03d53003f99240717a1875313008c107541343ba9a57f9103cf6988df54a40516e1bf53694b54191555222871822318e5f374222d78b0e17345eb7322251a95fb75022117e5ef73a21f1735ed7360dca862279f700022a1f100840b339,
0x175022117e5ef73a21f1735ed7360dca862279f700022a1f21f10081ee1e8aa62e744e45670d4b95920e25c814a3e2a563d120807000268f3ae06f46554a0534562f817c0067144c817f0910a471548c72b5654000a7a8b74a7636a82393d42106df28d6071c82c8a9c421a933ea39c4857287437590735350aba8767279e28b,
0x128b65b1836c12c520e2c720f6923bd03800103b97f18578c4111a15f774a4151ad03d53003f99240717a18753107541343ba9a40a1895f0a965d29173ec70f53066b14f52d00752c67464f29352e1f57e30aba8757f9103cf6988df54a40516e1bf53694b54191555222871822318e5f374222d78b0e17345eb7322251a95fb,
0x100b06fa892c15625d115942197c17c9811469bf3eba052c92103e71523e314a3d71213d5a8b5cd4c25c94ba5bd4953dba130a67150a5a993df90c002000005aa51baaa23387e1337aa447171a72f73347571d73373b47972073774347d72373b74b48572874375948972a74775e40918140d1912cb5320735353337766597c4,
0x173f75103800103b97f18578c4111a15f774a4151ad03d53003f99240717a40516e18753191555222871822318e5f374222d78b0e17345eb7322251a95fb75022117e5ef73a21f1735ed7360dca862279f700022a1f11efaa8a8c0a491d5d115647171a72f73347371c7317370dca8600022a1f11e9aa797e2915e60700022c2,
0x154a47171a72f73303800103b97f18578c4111a15f774a4151ad03d53003f99240717a40516e18753191555222871822318e5f374222d78b0e17345eb7322251a95fb75022117e5ef73a21f1735ed7360dca860aba872279f700022a1f21f1aa99802c99654217c53d912a3d511a0a491f5bf1285bb11847171a72f733481725,
0x174222d78b0e17345eb7322251a95fb75022117e5ef73a21f1735ed7360dca861f57e30aba871f1aa914b02014d02114f0222279f700022a1f20a50091ee1e8519148aaa9793e13883d535e52403551801e14600514d04714b04614904552f39f3ea1595d0a8c0a47150a74765b41003ce730008aa61efaa81e9aa714f52d8df,
0x15ef73a21f1735ed7360dca861f57e30aba871f1aa92279f700022a1f20a51ee1e83d43e73d12c9aab1985f474740f3cd73972169721947b4992c897a5bf1261ea7171ed97b3e13885240353d936e14600551c90503800103b97f18578c4111a15f774a4151ad03d53003f99240717a40516e18753191555222871822318e5f3,
0x17177387471ed1175f51985ba48a40f6bf47671e17e00673473f17d05318308c18108b5f118954b3ae5613f740b3bd68e2086a423369321040918141d1be60375d03800103b97f18578c4111a15f774a4151ad03d53003f99240717a40516e18753191555222871822318e5f374222d78b0e17345eb7322251a95fb75022117e,
0x114f0228df52951835d00735c4191b85ff75841d1be60375d2cb53203800103b97f18578c4111a15f774a4151ad03d53003f99240717a40516e18753191555222871822318e5f374222d78b0e17345eb7322251a95fb75022117e5ef73a21f1735ed7360dca862279f700022a1f20a50091ee1e83d4aac4995bf12647a7211ea,
0x140516e18753191555222871822318e5f374222d78b0e17345eb7322251a95fb75022117e5ef73a21f1735ed7360dca861f57e30aba871f1aa914701e51935e3d4aac2279f700022a1f20a50091ee1e814e2c8aad00b2c72372c52362c38e92c19906a998d17d5e91836cc2c9aab3eb39f3d034c52e045515015148aaa3e68ce,
0x122318e5f374222d78b0e17345eb7322251a95fb75022117e5ef73a21f1735ed7360dca862279f700022a1f20a50091e814e3e62c918217caae98140a18917da6d5f073f14d03873571e52538847748a3e097b5bb1171ec7171eb97a1836cc40918140d19103800103b97f18578c4111a15f774a4151ad03d53003f99240717a,
0x114e52b515aaf71e47748a73473f5bb1175f11891eca041eb12640b6a85be49918000647a72117f08373874755d3ee5f51986a022e40f3cd3e2a0669721914d02e3d990b51e3753db21f6993d555497440d1914191b85ff75803800103b97f18578c4111a15f774a4151ad03d53003f99240717a40516e187531915552228718,
0x174773473f5f51985f118940f3cc40b6c155306d03800103b97f18578c4111a15f774a4151ad03d53003f99240717a40516e18753191555222871822318e5f374222d78b0e17345eb7322251a95fb75022117e5ef73a21f1735ed7360dca861f57e30aba871f1aa92279f700022a1f20a51ee1e8183ab07a014d01714b016000,
0x103800103b97f18578c4111a15f774a4151ad03d53003f99240717a40516e18753191555222871822318e5f374222d78b0e17345eb7322251a95fb75022117e5ef73a21f1735ed7360dca8614701e14901f51935e3d4aac183ab02279f700022a1f20a50091ee1e814eab17171eb1261ed1175be4995ba48a47a72147671e738,
0x12cb53203800103b97f18578c4111a15f774a4151ad03d53003f99240717a40516e18753191555222871822318e5f374222d78b0e17345eb7322251a95fb75022117e5ef73a21f1735ed7360dca861f57e30aba871f1aa92279f700022a1f20a50091ee1e8ab23ae68e20854a0533d034c17caae515aaf3e73992c8aad52a712,
0x155222871822318e5f374222d78b0e17345eb7322251a95fb75022117e5ef73a21f1735ed7360dca862279f700022a4212c8ab300b2c32262c15622c720f2c520e69e3e617c9816923bd4161b340a1895fc7555f073f74172673571e4834b047748a5c71405bb1171ec7171eb97a2c95458de52d14eab1183ab040918140d191,
0x117d6c003800103b97f18578c4111a15f774a4151ad03d53003f99240717a40516e18753191555222871822318e5f374222d78b0e17345eb7322251a95fb75022117e5ef73a21f1735ed7360dca862279f700022a009421ab497c1836cc03800103b97f18578c4111a15f774a4151ad03d53003f99240717a40516e187531915,
0x140918140d1914151ad03d53018578c03f99240717a40516e18753191555222871822318e5f374222d78b0e17345eb7322251a95fb75022117e5ef73a21f1735ed7360dca862279f700022a1f20a5009ab59076a42336a022e69c2253e63983e238f3de37e52b040527039523031146a6c2c8ab314d04752f39f3eaa8a6a83ff,
0x159745e0700022f7a9b1bd6850735351bf53600094a4200053e745245744e1ba06e074ab600514f01814d01714901514b02914702751434c51d36e3d186f3d88cd17c00617f6bf1836c11816a840e19840a1895f47475f073f73972173571e47b49947748a5bf1285bb1181eeab21e91565d04c748c72b74a7636071c8421ab4,
0x145245744e44d1baab89b61bd0ea1b30e459b46b59646141d1be60375d1bf53694b54191555222871822318e5f374222d78b0e17345eb7322251a95fb75022117e5ef73a21f1735ed7360dca862279f700022a4524571ba075ab746959b0eb6df28d1b20073009d11b50de2ff2852fd2832fb2821b90e71b70e65934566db45f,
0x114614c14e1efab90cc58a43b1b800744698e2ff2771b70d81b50d71b30eb30128d6d444d59044c59a4646de46543b40c06eab62f7a9b1bd685075ab757f91040516e1bf53694b54191555222871822318e5f374222d78b0e17345eb7322251a95fb75022117e5ef73a21f1735ed7360dca862279f700022a4203ce0053e03e7,
0x1a8732d2f13372f67144c848c72b74a7636071c800752c3cf6988df52a3d12082c8a6d68f3ae54a05303800103b97f18578c4111a15f774a4151ad03d53003f99240717a40516e18753191555222871822318e5f374222d78b0e17345eb7322251a95fb75022117e5ef73a21f1735ed7360dca862279f700022a0a500842017d,
0x144c2dd70a4b148272674075544f2e74562f84532ef5fd1b33387194177ee3352e33e69693e18b23e288b00400000387f3d42103d88cc6923bd40e19840a1895f47475f073f73972173571e7114c170d4b947b49947748a33377233177132f7705cc1515c81495bf1285bb11848572874375948972a74775e07353594b5410ab,
0x172874375948972a74775e07353594b5419155521f57e30aba871f1aa91e91565d04c74562f87144c848c72b74a7636071c822871822318e5f374222d78b0e17345eb7322251a95fb75022117e5ef73a21f1735ed7360dca862279f700022a1f20a54201ee3e73393e31bbaba00206f44c0714565910da5920e20757dd1baab8,
0x153794b54191555222871822318e5f374222d78b0e17345eb7322251a95fb75022117e5ef73a21f1735ed7360dca861f57e30aba871f1aa92279f700022a1f20a51e81ee3393db1ba1bc2f607144fabb7171eb1471ed1505c94b95cd4c170c2e77102ef44e45645245e07000206f4656df28d5960e95920e23008c10757dd485,
0x1abc4586d727f5930dd30000c1b20072fd2831b90e72ff26a2f92671b50ca2fb25e1b70bd6db45f59745e6cf43f58b43e6cb42f58742e4532ef4472cd4432bf7114c17054a27016a55cc1505c012f5bc11f1ec7171eb1475c94b970c2e747972073774347d72373b74b48572874375948972a74775e4191b85ff7581bf536303,
0x147d72373b74b48972a74775e41d1be60375d0735351bf53630353794b5419155521f57e30aba871f1aa91e91565d04c74562f87144c848c72b74a7636071c822871822318e5f374222d78b0e17345eb7322251a95fb75022117e5ef73a21f1735ed7360dca861bbaba2279f700022a1f20a54201ee3e73390053db3e306e074,
0x175022117e5ef73a21f1735ed7360dca861f57e30aba871f1aa92279f700022a1f20a51e81ee3394571ba075abd4606db2865970e430000c1b20072fb2681b70cb6cf43f58b43e4472cd7054a25c012e1ea7171ed1505cd4c12ff27e2fd27c2f927b7102ef1b90e01b50de6d7457452ab659345644fabb0700022f7a9b1bd685,
0x117e5ef73a21f1735ed7360dca862279f700022a1f20a51e81468de2c91ee3390051ba07406f3001b2453abe9b61bd0b21b30ac58242243f2af6fd4855b810f1ea7171ed1505cd4c17102ef452ab759b46b47571d73373b48972a74775e4091811bf53694b54191555222871822318e5f374222d78b0e17345eb7322251a95fb,
0x15bf1265b810f1ea7171ed1502f92815cd4c143d9136da45c7102ef47571d73373b47d72373b74b48572874375948972a74775e03800103b97f18578c4111a15f774a4151ad03d53003f99240717a40516e1875311f57e30aba871f1aa91bd68594b54191555222871822318e5f374222d78b0e17345eb7322251a95fb750221,
0x15ef73a21f1735ed7360dca862279f700022a0a53ce3e73393e31ba1bc2f606f3001b24521ebabf3bd69321040a1893d58b25f073f3e02283d821973571e69e3e66963cd47748b4161b340e1986ff2b75fc7555f474744189e44f2e77417264472cd73972143f2af70d4b94834b07054a247b4996fd4855c81475c713f5c012e,
0x10dca862279f700022a1f20a542017d1468de2c91ee3e7339005ac00071b70e61b90e01b50de59745d5934556da2856d627e2fe98e44f2e74472cd70d4b97054a25c81475c012e47d72373b74b48572874375943b40c57f91040516e1bf53694b54191555222871822318e5f374222d78b0e17345eb7322251a95fb75022117e,
0x1abd1bbaba3e288b3daa7347d72373b74b94b54103800103b97f18578c4111a15f774a4151ad03d53003f99240717a40516e1875319155521f57e30aba871f1aa91e91565d04c73cf698009ab54562f87144c848c72b74a7636071c822871822318e5f374222d78b0e17345eb7322251a95fb75022117e5ef73a21f1735ed736,
0x11f1aa9009ab52279f700022a1f20a51e814614c8de2c95241ee003ac19d12ff2632fd2626cc4344442c570249a47a7217387475f519840f8cc3d98b23d42106923bd40a1892fb86c5f073f4472cd73571e7054a247748a3e097b5c012f5bb1171ec7171ebabf453abe1b30eb30128d59a4646de46506eabc2f7a9b1bd685075,
0x10a542017d1468de2c91ee0053e7ac272147b4997387475bf1265f51981ea71740f3cd1ed97b6972193e13803d987f03800103b97f18578c4111a15f774a4151ad03d53003f99240717a40516e18753191555222871822318e5f374222d78b0e17345eb7322251a95fb75022117e5ef73a21f1735ed7360dca861f57e30aba87,
0x145633644732444f32e45333343b30843d30e1bb7e236e708339ac072f73373173773b74b74375974775e1f57e30aba871f1aa974a7636071c857f9103cf69840516e1bf53694b54191555222871822318e5f374222d78b0e17345eb7322251a95fb75022117e5ef73a21f1735ed7360dca863e288b009ab52279f700022a1f2,
0x103f99240717a40516e18753191555222871822318e5f374222d78b0e17345eb7322251a95fb75022117e5ef73a21f1735ed7360dca861f57e30aba871f1aa92279f700022a1f20a51e81ee8dfac30071b70e61b90e01b50de59745d5934556da2856d627e2fe98e30128d1b30eb6de4652f7a9b59aa4c06eab60754131bd911,
0x173a21f1735ed7360dca861f57e30aba871f1aa9009ab52279f700022a1f20a51e80041461eeac400b2c32262c15622c720f2c520e69e3e617c6d56923bd4161b340a1895fc7555f073f74172673571e4834b047748a5c71405bb1171ec7171eb97a2c95454091812cb53203800103b97f18578c4111a15f774a4151ad03d530,
0x17360dca86009ab52279f700022a1f20a51e8004146ac57171ed97b1eb97a3e13802c9ac152582014d0345237da3df90c00200028b65b14f52d00752c8dfac303800103b97f18578c4111a15f774a4151ad03d53003f99240717a40516e18753191555222871822318e5f374222d78b0e17345eb7322251a95fb75022117e5ef,
0x16963cd17f6bf6923bd1836c11816a840e19840a1895f47475f073f73972173571e47b49947748a5bf1285bb1181eeac440918140d1912cb53203800103b97f18578c4111a15f774a4151ad03d53003f99240717a40516e18753191555222871822318e5f374222d78b0e17345eb7322251a95fb75022117e5ef73a21f1735ed,
0x140d1912cb53203800103b97f18578c4111a15f774a4151ad03d53003f99240717a40516e18753191555222871822318e5f374222d78b0e17345eb7322251a95fb75022117e5ef73a21f1735ed7360dca862279f700022a0a50081efac66f00020003d42108df54500734b2c800b3d186f2c15622c321617c0062c720f2c520e,
0x100022a1f20a58de2c9005ac73835240383e18b214cab9147014515348004000003a7228b65b29352e14f52d3d42108df54500734b2c800b3d186f2c15622c321617c0062c720f2c520e3d88cd6963cd17f6bf6923bd1836c11816a840e19840a1895f47475f073f73972173571e47b49947748a4217c55bf1285bb118409181,
0x13483d120868f3ae54a05317c00618309318109217f0915654006a8239421a933ea39c03800103b97f18578c4111a15f774a4151ad03d53003f99240717a40516e18753191555222871822318e5f374222d78b0e17345eb7322251a95fb75022117e5ef73a21f1735ed7360dca861efac667279e28b65b009ab529352e2279f7,
0x100103b97f18578c4111a15f774a4151ad03d53003f99240717a40516e18753191555222871822318e5f374222d78b0e17345eb7322251a95fb75022117e5ef73a21f1735ed7360dca860aba871f1aa91efac614f52d28b65b3df90c002000005ac700752c009ab52279f700022a1f20a58de2c9146ac8ac21470143e6969515,
0x100022a0a529228a2c90031ebac99970719a40759984402b743d2a933871932f2c070249a47a7213372b53352b43332b33312b27387476fe48b5f519847671e40f3cd73473f6972193e13805f11893d987f52582040b3bd6fb47e1ed10714d03469321032d7695b61055237da3d56f01e8ac547371c7317371bf53694b541038,
0x11e66683816603673e02283d821969e3e66963cd4161b340e1985fc7555f47477417267397214834b047b4995c713f5bf12603800103b97f18578c4111a15f774a4151ad03d53003f99240717a40516e18753191555222871822318e5f374222d78b0e17345eb7322251a95fb75022117e5ef73a21f1735ed7360dca862279f7,
0x1002000005ac703800103b97f18578c4111a15f774a4151ad03d53003f99240717a40516e18753191555222871822318e5f374222d78b0e17345eb7322251a95fb75022117e5ef73a21f1735ed7360dca861f57e30aba871f1aa91efac600752c29352e28b65b009ab52279f700022a1f20a58de2c9aca00a28f1f02911e828d,
0x10e17345eb7322251a95fb75022117e5ef73a21f1735ed7360dca861f57e30aba871f1aa91efac6009ab52279f700022a1f20a52c8acb2103d53576923bd65d1e240a18929000a5f073f28f1f028d1ef73571e66838147748a3e097b5bb1171ec7171ebac91e91565d04c748c72b74a7636071c8421a8a3eb39a52f044146ac8,
0x120f2c520e69e3e617c9816923bd4161b340a1895fc7555f073f74172673571e4834b047748a5c71405bb1171ec7171e91565d04c748c72b74a7636071c8421ab31eb97a1836cc40918140d1912cb53203800103b97f18578c4111a15f774a4151ad03d53003f99240717a40516e18753191555222871822318e5f374222d78b,
0x1009acf00a2911e228f1f028d1ef65c35766838100200028b65b00752c29352e0008de3d53e1004008ace9201ef91f1e991d0a67150a5acc1f1aa947171a72f73347371c73173747571d73373b47972073774348172573f7510dca861f57e30aba8700022a1f2acdaca8df5452c8acb00022a1f20a5acc00b2c32262c15622c7,
0x115b0a67150a57c103f99240717a40516e18753191555222871822318e5f374222d78b0e17345eb7322251a95fb75022117e5ef73a21f1735ed7360dca8633881732d7780aba8733177a32f77933377b1f2acd2279f700022a8de2c940b420417ad000514b01614d03814901f14701e51434c52538851935e00014e3d53e13d0,
0x147171a72f73394b54143d2a96fb48047371c73173743f2af6fd48747571d73373b4472cd7054a447d72373b74b44f2e770d4bb4857287437594532ef7114c348972a74775e14f52d29352e1816a840d1911836c13d42106923bd03800103b97f18578c4111a15f774a4151ad03d5304562f87144cc48c72b74a7636071c85d1,
0x133177a32f77933377b1f2acd2279f700022a8de2c940b420005ad198e2ff86a1b30eb1bb8c13daa7359a4643018672f7a9b14701406e0023d29010754133e2a5651534807188a3ea39c67279e1bd91157f910004ace28b65b3cf698009acf3d120868f3ae54a05317c0063e07ee17f7be4091810735351bf53643b9256f9477,
0x166b14f52d1816a840d1911836c14151ad03d5304562f87144cc48c72b74a7636071c85d115b44c2dd70a4b54827267407555fd1b30a67150a57c103f99240717a40516e18753191555222871822318e5f374222d78b0e17345eb7322251a95fb75022117e5ef73a21f1735ed7360dca865c7144417ad033881732d7780aba87,
0x13018676a823906e0022f7a9b3ea39c07541367279e57f91028b65b3cf6980093a407188a3ec3a10735351bf53603800103b97f18578c4111a15f774a43b9256f947747171a72f73394b54143d2a96fb48047371c7317374472cd7054a447d72373b74b44f2e770d4bb4857287437594532ef7114c348972a74775e29352e530,
0x13ea9b30020003e1ace3cf6980aba870a57c11f2acd03f99240717a40516e18753191555222871822318e5f374222d78b0e17345eb7322251a95fb75022117e5ef73a21f1735ed7360dca8600752c2279f700022a8de3d548d004008ad23e769e22955a07d3e027717c0062fe98e17f0911b30eb1bb8c15654006d444d59a464,
0x139952a71214901f14701e51935e4091814191b85ff7581816a840d1911836c13d42106923bd03800103b97f18578c4111a15f774a4151ad03d53003f99240717a40516e18753191555222871822318e5f374222d78b0e17345eb7322251a95fb75022117e5ef73a21f1735ed7360dca862279f700022a14e2c940b009ad3827,
0x132f77933377b0a67150a57c11f2acd03f99240717a40516e18753191555222871822318e5f374222d78b0e17345eb7322251a95fb75022117e5ef73a21f1735ed7360dca860aba8700752c2279f700022a8de3d5008004ad4a0614d02e3e322e51e3756a13ee3db85d55c08317e00617d05354b3ae68e2083d034c515aaf3e7,
0x13d42106923bd03800103b97f18578c4111a15f774a4151ad03d53003f99240717a40516e18753191555222871822318e5f374222d78b0e17345eb7322251a95fb75022117e5ef73a21f1735ed7360dca8614f52d2279f700022a8de2c940bad598b42115c4572f93eb8275d14ca7154cb00200048dad233881732d77833177a,
0x114f52d4402b76fe48f47671e73473f5f11895bb11b40bad50a67150a57c103f99240717a40516e18753191555222871822318e5f374222d78b0e17345eb7322251a95fb75022117e5ef73a21f1735ed7360dca8633881732d7780aba8733177a32f77933377b1f2acd2279f700022a8de2c9005ad6ad1421a93004ad4009ad3,
0x132f77933377b1f2acd005ad62279f700022a8de2c9008ad700617d05f18309318109217f09154f3be5654006922116a82393d49883ea39c07541367279e1bd91157f910421a9328b65b3cf6980093a43ec3a11bf53603800103b97f18578c4111a15f774a4151ad03d53043b9256f947747171a72f73394b54129352e53066b,
0x14130749881bd91157f9103d5ad43cf6981bf53643b9256f947747171a72f73394b5414402b76fe48f47671e73473f5f11895bb11b40bad50a67150a57c103f99240717a40516e18753191555222871822318e5f374222d78b0e17345eb7322251a95fb75022117e5ef73a21f1735ed7360dca8633881732d7780aba8733177a,
0x11f2acd53066b14f52d2279f700022a8de2c9ad9ab71bb7dd4532ef7114c30a67150a57c103f99240717a40516e18753191555222871822318e5f374222d78b0e17345eb7322251a95fb75022117e5ef73a21f1735ed73648972a74775e0dca8633881732d7780aba8733177a32f77933377b1f2acd2279f700022a457075ad8,
0x171e73473f5f11895bb11b40bad594b54103800103b97f18578c4111a15f774a4151ad03d53043d2a96fb4800a67150a57c103f99240717a40516e18753191555222871822318e5f374222d78b0e17345eb7322251a95fb75022117e5ef73a21f1735ed73647371c7317370dca8633881732d7780aba8733177a32f77933377b,
0x100022a1f08de3d5009ada86b1b30eb2fd2592fb2582ff29359a4646c84256e046d30186706e8613d034c515aaf52a71214901f14701e51935e3d49882f7a9b1bd685075ad8458a1c7164d348e72c4562f874c7677144cc6091cf5d316448c72b42340574a7636ab23e6071c85d115b3ed3a4421ab4008ad74402b76fe48f476,
0x177c43d2a96fb48047371c73173714f52d075ad84562f87144cc48c72b74a7636071c85d115b421ab32c9ad90a67150a57c103f99240717a40516e18753191555222871822318e5f374222d78b0e17345eb7322251a95fb75022117e5ef73a21f1735ed7360dca8633881732d7780aba8733177a32f77933377b1f2acd2279f7,
0x1a8733177a32f77933377b1f2acd94b54191555222871822318e5f374222d78b0e17345eb7322251a95fb75022117e5ef73a21f1735ed7360dca862279f700022a1f08de40aadb7a014d04714b04652f39f3ea28b2fe5b61bb8c16de46530186706e8613d034c515aaf52a71214901f14701e51935e36b99e94b54118578c335,
0x13d49884402b76fe48f47671e73473f5f11895bb11b07353543d2a96fb48047371c7317374472cd7054a447d72373b74b44f2e770d4bb4857287437594532ef7114c348972a74775e1bd685075ad84562f87144cc48c72b74a7636071c85d115b421ab32c9ad90a67150a57c103f99240717a40516e18753133881732d7780ab,
0x133881732d77833177a32f77933377b43b9256f94770a67150a57c11f2acd03f99240717a40516e1875310aba8747171a72f73394b54191555222871822318e5f374222d78b0e17345eb7322251a95fb75022117e5ef73a21f1735ed7360dca862279f700022a1bc3cf071adc98c30186706e00207188a004ad43cf698009ada,
0x153694b54103800103b97f18578c4111a15f774a4151ad03d53033881732d77833177a32f77933377b0a67150a57c11f2acd03f99240717a40516e18753191555222871822318e5f374222d78b0e17345eb7322251a95fb75022117e5ef73a21f1735ed7360dca860aba872279f700022a1f08deadd0a11ba9f857f40f33577c,
0x13ce7307407557387470085585fd1b35c71445f51985bf12b28a00a4173e640f3cd2915e628f5e328d5e169f226697216146a6d2c200b14d5f12c15622c720f2c520e17c9816923bd40aadb1bd685075ad84562f87144cc48c72b74a7636071c85d115b421ab31836cc2c9ad929352e14f52d40918140d1912cb5320735351bf,
0x10a67150a57c103f99240717a40516e18753191555222871822318e5f374222d78b0e17345eb7322251a95fb75022117e5ef73a21f1735ed73648972a74775e0dca8633881732d7780aba8733177a32f77933377b1f2acd2279f700022a8dfade8c11baa5330186706e002071adc44c2dd4442c570a4b570249e48272647a721,
0x10e61b50de59745d5934551b957a6da2836d627c2fc9892fb86c3018671b30eb06e86159aa4c1bd685075ad84562f87144cc48c72b74a7636071c85d115b421ab33d034b2ff5471bb5462c95450065291bf53694b54143d2a96fb48047371c7317374472cd7054a447d72373b74b44f2e770d4bb4857287437594532ef7114c3,
0x13d110a3cf1006aa6481f0add2c9ad98dfade5c914b5b710b5b51011f2acd03800103b97f56667d18578c03f9922cb53218753103d5304191b84151ad4111a140717a40516e91555222871822d78b2251a922318e22117e21f1730e17345ff7585fb7505f774a5f37425ef73a5ed7365eb7320dca862279f700022aadf0071b7,
0x17142f91f188947571d73373b94bae022aadf073ae336bae12279f70003390740dd4571ba8de2c80a73d0008ae653794bae0000303ae553694bae00001bfae453594bae0000073ae378822aadf00036dae278722aadf00036bae155422aadf00094bae011c5bb11940a1893d5ad45f0a965d2165005a560097304224063e314a,
0x173a4091135b948640d1235bd4951836cc30189b3ea28b2fe5b618578c33577c6de4650db82b06e00207182a4531bf60375d4471a35f774a43d17c5ed7360ab47a03f99240710c4051025b547647171a72f7331875319155401f29201e91055b747f47371c7317374797207377431ef1375c54ac48172573f7511f57f448c4cb,
0x12279f736bae1073ae30003390740dd4571ba8de2c80a7ae886a3e238f3da3753d235452703951f02b51701914600514d04714b04614904552f39f1bd68543f1835ef73a4471a35f774a44f1b95ff75894bae022aadf0000740dd06f1b214e2ff3eb009ae798c3d490f4406db40b98117d9673cf6981bd6856fd2ae43f1835ef,
0x14955b94865b747f5b547647171a72f73347371c73173747571d73373b47972073774347d72373b74b48172573f7516fd2ae43f1835ef73a7142f90db82b1b30eb59aa4c44f1b95ff7586de46506e00207182a4531bf60375d4471a35f774a43d17c5ed73600752c14f52d29352e03d5301875312cb53291554022aadf94bae0,
0x11bc0dd4571ba06f0a5ae98a42c720f2c520e17c9816923bd40a6db44189e2f92490040006c424d0033476597c43d0ae628b65b009ae730189b3ea28b0380012fe5b603b97f1836cc18578c03f99241513b41113340d12340911340710c40510233577c1f29201f57f41ef1371e91050ab47a48c4cb1f18895c54ac5c14a35bd,
0x17361bd68547171a72f73318753191554094bae022aadf1bfae4073ae30003390740dd4571ba8de445aeb29e4041013366de1f28791f18855b447a43b1705eb73247171a72f73343d17c5ed73647371c73173748172573f75144f1b95ff75822aadf0000dd6f832c32e3303320abaeaa5344489244c8c61bfae422aadf000339,
0x14051021f29204797207377431ef91f48172573f7511e991d47371c7317371f57e31f188947571d73373b5b54760a67150abaea3332d17092d544b1af5fb7503312b97012be4431935f374232f2aa6fd2ae43f1835ef73a32d2a16fb2a86f929f43b1705eb7320a5ae906e00207182a4531bf60375d4471a35f774a43d17c5ed,
0x17266923bd1836c11816a81b600774075540a6db2fd2621b90c51b50c370b2dd5fd1b44416c66cc43458843344da532f7a9b0db82b6de4652fb86c1b30eb59aa4c44f1b95ff7584091135b948640d1235bd49514f52d2c8ae803800103b97f18578c4111335c14a347d72373b74b41513b5c54ac03d53003f99240710c5b747f,
0x100207182a4531bf60375d4471a35f774a43d17c5ed73600752c9155401bfae4073ae394bae022aadf0000740dd1ba1b26df4048de4443d944c3e13003d0008aec8fd3e72853db26a3ea28b009acf2fe86b3d120830185e68f3ae4216c054a05317c0063e07ee17f7be4161446db45d6cf43d5c64b53d42105960e658a0cb482,
0x199240710c5b747f47371c7317374051025b547647171a72f73318753191554022aadf073ae394bae00003390740dd1ba1b26df0a71f38de2c944444caed4555920de6d627e1b40073e2a561b70c41b90d900400058943559144e003a556cc2646d42783ea28b2fe98e3cf6981bd6852f7a9b43b1705eb73244f1b95ff75806e,
0x169e3e64161445c64b548272674075570b2dd5fd1b406e00207182a4531bf60375d4471a35f774a43d17c5ed73641914c5c94ba48572874375941d1545cd4c248972a74775e14f52d3d82196963cd18306d5523cc40e12b5be88003800103b97f18578c4111335c14a347d72373b74b41513b5c54ac48172573f75103d53003f,
0x132f2aa6fd2ae43f1835ef73a32d2a16fb2a86f929f43b1705eb7320a5ae906e00207182a4531bf60375d4471a35f774a43d17c5ed7361bd68548172573f75194bae022aadf1bfae4073ae30003390740dd4571ba8deaee90514901514d03851d36e51434c525388008aec3d120830185e68f3ae4216c054a0533e022817ca44,
0x14652fb86c1b30eb59aa4c44f1b95ff7584051025b547640710c5b747f4091135b948640d1235bd4954111335c14a347d72373b74b41513b1f29204797207377431ef91f1e991d47171a72f73347371c7317371f57e31f188947571d73373b5c54ac0a67150abaea3332d17092d544b1af5fb7503312b97012be4431935f3742,
0x100565a3ea28b3e72853e327e3d186f2fe86b6db45d6d74553d421017c0062fd57a5960e75920e03018786923bd1816a81b800740a6db1b70d81b50d74419ee59044c44caed18306d5523cc17f6bf40e12b5be880445aeb03800103b97f18578c03f9922c8ae818753103d53091554029352e14f52d00752c2f7a9b0db82b6de,
0x171d73373b4797207377434471a35f774a48172573f75144f1b95ff7584531bf60375d1f57e30abaea3332d17092d544b1af5fb7503312b97012be4431935f374232f2aa6fd2ae43f1835ef73a32d2a16fb2a843d17c5ed7366f929f43b1705eb7321bfae494bae022aadf073ae30003390740dd4571baaef000003827009ae7,
0x10dd30106f1864210a7af00071b70e61b50de59745d5934551b957a6da2836d627c2fc98930189b03f9923ea39d1875312ff5472c954500652991554c8deaee40710c4051021f29201f18895b747f5b54760a67151ef91f1e991d0a5ae92fb86c1b30eb0db82b06e00259aa4c07182a1bd68547171a72f73347371c731737475,
0x113b40710c4051021f29201ef1371e91051f18895c54ac5b747f5b547647171a72f73347371c73173747571d73373b47972073774348172573f7511f57e30abaea3332d17092d544b1af5fb7503312b97012be4431935f374232f2aa6fd2ae43f1835ef73a32d2a16fb2a843d17c5ed7366f929f43b1705eb73222aadf000339,
0x13008c18df5461baaef1bd6850abaea3332d17092d544b1af5fb7503312b97012be4431935f374232f2aa6fd2ae43f1835ef73a32d2a16fb2a843d17c5ed7366f929f43b1705eb73294bae01bfae422aadf073ae30003390740dd457af289a004ace3cf69822aadf0003390dd8de06f0a53d53e1008af185f03f99240a8c2415,
0x15f374232f2aa6fd2ae43f1835ef73a32d2a16fb2a843d17c5ed7366f929f43b1705eb732073ae322aadf94bae00003390740dd1bbaf300514901f14b02914d03814703551935e51d36e525388008af13e00da3d89b43d492959044c4407fe44489244c8c60a47150a7af042028d6de46518753106e00291554014f52d0718cb,
0x11545cd4c248972a74775e03800103b97f18578c4111335c14a347d72373b74b41513b5c54ac48172573f75103d3a903f9921875314051025b547647171a72f73340710c5b747f47371c73173791554c1f298348c72b74a7636071c91f18890a67150a5877457af20abaea3332d17092d544b1af5fb7503312b97012be443193,
0x14471a344319343f18347371c43d17c47171a43b17074775e60375d74375973f7515fb75073b74b5f774a5f37425ef73a7317375ed73672f7335eb7321bd6852f7a9b94bae01bfae422aadf073ae30003390740ddaf400206f89b0718cb3008c10db7613ea98d6a83ff17d6c042015b5d088241914c5c94ba48572874375941d,
0x178c03f99218753103d3a991554c42015b41d15441914c41513b41113340710c4051021f29835d08821f18895cd4c25c94ba5c54ac5c14a35b747f5b547648c72b0a671574a7630a58776071c9457af20abaea3332d13312b932f2aa32d2a17092d57012be6fd2ae6fb2a86f929f48972a4531bf48572848172544b1af47d723,
0x11b968858943658542744d1b544519b44118c43a16f5fd7565f57485f17405ea7341bd6851bfae4073ae322aadf94bae00000741ba0710e1af67160e18510db6c922aadf1bfae40001bc0dc1ba06faf586b2ff28c2fd28a6df4662fb86c59a9b61b38a0301af006e00207182a1bbaf33ea98d6a83ff03800103b97f17d6c0185,
0x13d03d9afa71214702752baaf14901551d36e51434c00014e3d03d9009af9000005a56003a553cf69800752c0008de3e23d03d93eb008af87204784967376a67002bf44242e5860bd1b69fb43d2a94581d144f9fa6fb8256087650da7160e1af6070a101bd6850ddaf422aadf1bfae494bae00003390740a71baaf70c41b66e6,
0x154f3c40001864063d040f40b03fafb8aa18505717d05f54a3b354f3c403e7ed3e13816691f028e00a2911e828d1e040a9995850b866036765d9193d5a723df90c002000005a5628b65b3cf698009af92f7a9b00752c14f52d29352e1875319155408df54644018b5f073d4077ec94bae022aadf0000740a71bb0db0713e21b2,
0x1b0107817c8aa1850575583e354a3b30001864064143d003fb0097f03a9c918578c1875310009144064143d840f41042103eaff387525a643e1acf51e37500014e3d03da3d5009afe000005a560038273cf69800752c0008de3e23d03d53eb008afd72373b74947c4a45f61a37042cd22aadf0003390a70db447afc06017e87c,
0x13ea0ef5523cc59a4690380016df28d03b97f421aff18578c03fb0041126c3db0ce6cf43f58b43e40e2656cc4385890c63d9afa3d10a91b30a43e30e25814185934564157e84077ec3008c114f52d03d5301875319155408df54644018b5f073d44419a5f47454561c960676194bae022aadf0000740a71bb0db44e43c446071,
0x159c46c6e046d6d444d59044c6cc4346c84253d49293d89b406e002071b01447afc43d2a94581d14561c944c1b444419a44018b44f9fa6fb8256087656067615fc7535f47455f073d1bd6853008c191554053066b14f52d8df5461baaf71bfae494bae0073ae322aadf0003390740a70dbb02afd009afe3d499d40b8cd17f06b,
0x19f794bae01bfae4073ae322aadf0003390741bb070b0500206f8510718ca0e0716073ae322aadf0000740dc1bb0dab0400206f8510718ca0e07160dbb021baaf70ddaf4073ae322aadf0003390740a7b0324f6c54174069e05800a93d03485140141468b2004ace0093a403f6a03ec0f74222954162793e00da40e26540a25c,
0x159a4646d444d59044c6cc4346c84253d49293d89b406e0021bd6850a7b033008c100752c29352e53066b14f52d03d5301875312cb5329155408df54644c1b45fc7534581d16087651f57f448c72b74a7623312b23332b36fe2b844018b5f073d32f2c07022c644419a5f474532d2f17142f94561c96067610dab040ddaf4227,
0x13d16fb4724070a5b0712c5bf49f1f28f90aa7150000a647b48f6ff1f46fb47240f0a4b0610c1f2a2d5b747e47371c7318e56fa2a943ca224069e03d03485140146c32461468b26597c4405a3b57f706004ace28b65b3cf6980a47150093a403f6a00ab8263ec0f74222953ea0ef4162793e00da40e26540a25c59c46c6e046d,
0x148272674075448e72c74c7666fe2b844018b5f073d7022c644419a5f47451f57f448c72b74a7624561c960676122aadf0003390a61bb3010db0713d1b092c33365cd40fb061f28f90aa7150000a647b48f6ff7031f46fb4720a4b086d11f110a1f38e15b747e1f57f448c72b74a7624561c960676122aadf0003393010db071,
0x10e91470143e69695153481875312cb5329155408df5462279f722aadf0003391bb0db0713d01f30a518403b008005b0a6a003e9e041614440e12b40a11b4221641f26d11f110a407b075b747e5d24ce5c64b05be4995ba48a0a4b0847371c7317355ec17c6fa2a943c4185800a99155408df54647671e73473e47a721738746,
0x153003fafb40a11b5ba48a47671e73473e40e12b5be49947a7217387461875319155408df5460003391bb0db0713d04061f30a5008b0c6ca2c9a3417e8e29155402c120568f3b00008de40640b40f41703e03b0080033d4b0b15441ca5d5cd4c14118f148972a7042cd74775c44643e6021bf7102ef58a0ce45245e3daa73596,
0x173473e47a72173874648e72c74c76622aadf0003390a61bb0db0713d04061f30a5b0d00618306d18107f5523d155a3ea69721969f2282c882817f7e73e1ace3d9a723d4b0b002000005b0a28b65b00752c29352e2c120568f3b003a0010398ea17d6c042015b5d04c748c72b74a76218578c4161445c64b048272674075403d,
0x174a7623312b23332b36fe2b844018b5f073d32f2c07022c644419a5f474532d2f17142f94561c960676122aadf0003390a61bb0db0713d04061f3b0e7f73e13883d535e52403551801e14600514d01714b01614901551434c008b0c03fafb42216440e12b40a11b5d24ce5be4995ba48a14f52d1875319155408df54647671e,
0x13e01425b71091f06d15d04c75c64b00a47150abb0f3d47f514f52d8df54648272674075448c72b74a76222aadf0000a61bb0db70b1f433033232e32c0713d01f2b102da3e183933469b44c1b45fc75322aadf0000db70b1f433033232e32c1f20abb0f2db3365cd4178260aa7150a5b0d70a2de44c1b45fc7531f57f448c72b,
0x12a943c4195b610c6c424f406b0e1f2b103d1b09070b0532d2f132f2c03332b33312b21f57f47142f970a2de7022c66fe2b848e72c48c72b4561c944c1b447a72144419a44018b74c76674a7626067615fc7537387465f47455f073d0dab043008c10ddaf40a7b032279f722aadf94bae00003390741bbb11a2d009acf3ea159,
0x11bbb110ddaf48df52900734b91554c2279f722aadf94bae00003390741f33d00a50082ff3e13d5b1471c47247e7318e56fa2a92279f70003390db4075b70a543db138e573071c43c4194728e16c424f0da7160e1af6070a101bbb110ddaf42279f794bae022aadf0003390741f34070a5301b1247e0a4b0847371c7318e56fa,
0x13390741f33d04070a53d4b1515441ca5d5cd4c14118f148972a7042cd74775c44643f6021bf7102ef03a9c96ce26a45245f3d98b23daa736da2851470143e6969515348004ace1875312cb53240e12b5be49947a72173874642015b5d04c748c72b74a76218578c03f6a04221645d24ce48e72c74c7660da7160e1af6070a10,
0x1405a3b03f6a02cb53218753103d53091554c3cfa3a47347d6fb2a843db135b610c8df52900734b42015b5d04c74161445c64b048272674075440e12b5be49947a7217387464221645d24ce48e72c74c7661f57f448c72b74a7624561c96067610da7160e1af6070a101bbb110ddaf42279f722aadf1bfae494bae0303ae5000,
0x11135650905b948541914c17c8b847571d5c94b94118f17337394857287042cd3d82635ee1836fc2af74375744643e6cc43843e41f5fe1b970c2e718360358a0ca5890c35820ad44e9fb1b49f01b79ef44018b5f073d44419a5f474518578c0097302fe86b2fd6932f7a9b301b122fb6911b30a45814181bd68543b8126c3849,
0x119a5f474547a72173874644c1b45fc75348272674075448e72c74c7661f57f448c72b74a7624561c96067610da7160e1af6070a101bbb110ddaf403d5301875312cb53291554c29352e8df52900734b5b610c2279f722aadf1bfae494bae00003390741f33d04070a5b1622e3e2af86a13f03eaa2903a0012c86d40393fe409,
0x15960e75153481b80070040001b70d81b50d7003a7203a0015904513d8a270397ee6d52773e1b143d4b1528b65b2fe86b0097302fd6932fb6913cfa3a1b30a447347d5814186fb2a843db13301b1218578c03f6a042216442015b41614440e12b40a11b5d24ce5d04c75c64b05be4995ba48a1bd6852f7a9b47671e73473e444,
0x160218200618107f55a3ea69f2282c882817f7e71bd68503a0010398ea18578c18753103d5301bfae494bae00000741ba91440b40f41703e17c2c03003e0b182db3365cd4178260000db70b1f433033232e32c1f30abb17a5d41d1544118f15cd4c17042cd48972a44643f74775c6ce26a6021bf7102ef3daa7345245e147014,
0x17022c644419a5f47453332b33312b26fe2b844018b5f073d1f57f448c72b74a7624561c960676170a2de44c1b45fc7530a7b0347671e73473e0da71691554c6c524c2fe86b2fd6932f7a9b2fb6911bd6850e1af6070a100ddaf41bbb1194bae022aadf0003390741f33d03001b21b9b190071b96062fe6a31b56031b76041b3,
0x12279f794bae022aadf0003390741f33d03001b5b1a25a3d5b146c84290098ef5850b714f52d8df52900734b3e0b182c120568f3b003a0010398ea18578c17d6c042015b5d04c703d53003fafb407b161875314161445c64b048272674075440e12b5be49947a72173874640a11b5ba48a0a47150abb1732d2f17142f932f2c0,
0x16c042015b5d04c703fafb40a11b5ba48a47671e73473e40e12b5be49947a72173874618753103d53091554c407b160a47150abb1732d2f17142f932f2c07022c644419a5f47453332b33312b26fe2b844018b5f073d1f57f448c72b74a7624561c960676170a2de44c1b45fc7530da7160e1af6070a101bbb110ddaf40a7b03,
0x119a5f47453332b33312b26fe2b844018b5f073d1f57f448c72b74a7624561c960676170a2de44c1b45fc7530a7b0347671e73473e0da7160e1af6070a100ddaf491554c1bbb111b5b1a1bfae494bae022aadf0003390741f33d03001b2b1b8f17042cd4108b844643e18360358a0ca1bd6854161445c64b048272674075417d,
0x143d41a1b600758195c1b9b196c524c2fe86b2fd6932fb6911bd6852f7a9b14f52d8df52900734b3e0b182c120568f3b003a0010398ea18578c17d6c042015b5d04c703d53003fafb407b161875314161445c64b048272674075440e12b5be49947a72173874640a11b5ba48a0a47150abb1732d2f17142f932f2c07022c6444,
0x149947a721738746407b160a47150abb1732d2f17142f932f2c07022c644419a5f47453332b33312b26fe2b844018b5f073d1f57f448c72b74a7624561c960676170a2de44c1b45fc7530da7160e1af6070a101bbb110ddaf40a7b0318753191554c94bae022aadf0003390741f33d0300b1c25a3d5b146c84290098f05850b6,
0x144419a5f47453332b33312b26fe2b844018b5f073d1f57f448c72b74a7624561c960676170a2de44c1b45fc7530da7160e1af6070a101bbb110ddaf40a7b032279f794bae022aadf0003390741f3301411b1d9a81836021b2b1b1bd68517d6c042015b5d04c703d53018578c03fafb40a11b5ba48a47671e73473e40e12b5be,
0x15d04c70a47150abb1732d2f17142f932f2c07022c644419a5f47453332b33312b26fe2b844018b5f073d1f57f44561c960676170a2de44c1b45fc7530a7b0348c72b74a7620da7160e1af6070a101bbb110ddaf422aadf94bae00003390741f33d0b1e2cd44643f7058f16ce26c0a47150abb1732d2f17142f932f2c07022c6,
0x17610da7160e1af6070a101bbb110ddaf494bae022aadf0003390741f3b1f72573f74f4804ab5fa1af7082d644a4486d22725c413b41497f411b1d300b1c03a0010398ea18578c17d6c003fafb407b1603d53018753191554c40a11b5ba48a47671e73473e40e12b5be49947a7217387464161445c64b048272674075442015b,
0x13d0b1e42216441614440e12b40a11b5d24ce5c64b05be4995ba48a0a47150abb1718753191554c1bd6852f7a9b0a7b0347671e73473e47a72173874648272674075448e72c74c76670a2de44c1b45fc7531f57f448c72b74a7623312b23332b36fe2b844018b5f073d32f2c07022c644419a5f474532d2f17142f94561c9606,
0x10745c944fb220eb59a4691b29ac6df28d40f3d342140455206f564095184b2040b3c454e8be1bfae40001bc1ba0714414454578de3eb3d918628a3d130103f54bb212392c88a36a92342c05bd17c8aa0008de3eb18628a03f54b184b2086b2fd6932fb6912ff24d1b30a46c541958141843db13301b125b610c4069e003f6c3,
0x10ddaf422aadf1bfae494bae000033907443c5c0b237287437574844b95fe1b970c2e70a47150abb0f1f3b1f32d2f17142f932f2c07022c644419a5f47453332b33312b26fe2b844018b5f073d1f57f448c72b74a7624561c960676170a2de44c1b45fc7530da7160e1af6070a101bbb110ddaf40a7b0322aadf94bae0000339,
0x166b14f52d3ec1625d24ce48e72c74c7663e01425c64b04827267407543d48e75ba48a47671e73473e8df54a1f06d10a47150abb0f32d2f17142f932f2c07022c644419a5f47453332b33312b26fe2b844018b5f073d70a2de44c1b45fc7530a7b031f57f448c72b74a7624561c96067611f3b1f0da7160e1af6070a101bbb11,
0x170a2de44c1b45fc7530a7b0347671e73473e0da7160e1af6070a101bbb110ddaf41bfae422aadf94bae000033907443cb2472a74775c4884c16021bf7102ef45245e5960e61b69fb44fb225c814a3e238c66a1f429000a28f1ea28d79f6633723e68fd5cc85c3db1311bd6853ea1595d04c729352e28b65b004ace0093a4530,
0x189029352e28b65b51f02b146a2e004ace0093a453066b14f52d3ec1625d24ce48e72c74c7663e01423d48e78df54a1f06d15be49947a7217387465c64b04827267407545ba48a0a47150abb0f1f3b1f32d2f17142f932f2c07022c644419a5f47453332b33312b26fe2b844018b5f073d1f57f448c72b74a7624561c9606761,
0x11b444419a44018b74c76674a7626067615fc7535f47455f073d0da7160e1af6070a101bbb110a7b030ddaf494bae022aadf000339074b251f628e00a66f39628d1f23e715266b38c5cd4c13e314a48972a5c9b2274775c44e9fb6021bf7102ef1b70cb2911eb45282a58b43e6623734472cd3da1307054a25c0b231bd68547d,
0x173d0da7160dd9a00e15dd3005c71bc6e51bb7dd1bfae422aadf94bae0000075071b2671c73173547247e5ec17c6fa2a943cb245b6a2d0093a453066b14f52d3ea1593ec1628df54a1f06d15d24ce5d04c70a47150abb0f1f3b1f32d2f132f2c03332b33312b21f57f47142f970a2de7022c66fe2b848e72c48c72b4561c944c,
0x16fb8250a67150a54ce0ab5d85d316200870f0380013ed79703b4076ab79842384b48e72c4581d174c76660876503d5302cb53256667d18578c03f5d71875319155481bc6e51bb7dd074b2500752c53066b14f52d67464f29352e8df54a22aadf1bfae40003391f10dbb274296c925c58542b40b9b54561c944018b6067615f0,
0x158041b3ce91157e4136f929f43d17c47171a43b1705ed73672f7335eb7320dc7160dbb2753066b14f52d33377633177532f77432d7738df54a0e15dd03d53056667d18578c03f5d71875319155481bc6e51bb7dd074b251bfae422aadf0003391f1b288aa17d08254a3ac55c3ed4060aa4180e358041b59245943d2a944f9fa,
0x122aadf1bfae40003390ddb2a3ac54b8aa03800117d66703b40703d53056667d18578c03f5d71875319155484040a257e41343b1705eb7324060aa58041b43d17c5ed7361bc6e51bb7dd22aadf0000750dd422b293ac54b8aa03800117d66703b40742384b4581d160876774d72c48f6903ed3a44060aa0086984040a20abaea,
0x172c74c7677173016091d145984b422b291f57e30abaea3332d13312b932f2aa32d2a14040a27092d57012be6fd2ae6fb2a857e4136f929f48172544b1af47972044319347571d43f18347371c43d17c47171a43b17073f7515fb7507377435f374273373b5ef73a7317375ed73672f7335eb7321bc6e51bb7dd074b251f1b28,
0x15d79155480e15dd1bc6e51bb7dd074b2522aadf1bfae4000339b2c04f1820065483a517d66718166917f66803800103b40742384b4581d16087650da7160ddb2a0e15dd56667d18578c18753103d53091554803f5d71bc6e51bb7dd074b2522aadf1bfae4000339405b2b9201f31025b54761ef91f1e991d0a67150a54cf48e,
0x1339b2c0001f5b2d71a47068e72f7315ea17043a41357f0a2405b2b0ab6d03352fe3ed7976ab79832d2f132f2c03372b53332b33312b271630242384b1f57f47142f97022c640b9b56fe2b84581d148c72b4561c944419a44018b60876574a7626067615f47455f073d0da7160ddb2a56667d18578c2cb53218753103d53003f,
0x132d7784424311f27175870c11f16261eb6231ed6241ef6251e96224586741bc6e51bb7dd2c864800870f3ed7976ab7982cb53253066b14f52d00752c67464f29352e8df6e94093b554d05c40d3c555106803800103b40756667d18578c18753191552f03d409339b2c22aadf1f5b2d94bae01bfae400042203e183075b2e7f0,
0x140403e1834591f00ab33232e32cb300f759c46c1ba82b06e0020719ad3e122969f3e74178260da7160ddaea6f929d3365cd1f27171ed5ca0e17686081d21ef5cb1eb5c91e95c822aadf94bae0073ae31f5b2d0004042c93ec03955b0744591f00ab33232e32c330b2f4984797200aa8177376a65bd12233377b33177a32f779,
0x12bc33529c1f377a7002b96f9299330b2f1e95c82c86483ce73000870f3ed7976ab7982cb53253066b14f52d00752c67464f29352e8df6e955a08040d3c555106803800103b40756667d18578c18753191552f03d4091bd685075b2e0e17682291cf6081d21ef5cb1eb5c9339b2c94bae0073ae31f5b2d36dae222aadf000422,
0x16171b76131b56121b360c3005b71bb7e21e87173372a61f37781ed76c6fa2a132cb301eb5c991552f03d4091bd685075b2e2291cf6081d21ef5cb1bfae494bae01f5b2d339b2c36dae222aadf00042240403e4061834591f00ab33232eb317160dd8190db76607000274d72c1b961906f46d48f9f91bb7e21ec7176e164d337,
0x170f3ed7976ab79856667d18578c1875312cb53291552f53066b14f52d00752c67464f29352e8df6e903d4090e17686081d21f5b2d22aadf00042240403e4061834591f00abb337160db7660dd9a174d72c0a54d00a74d148f9f95d28fa3312ab33529c1f37797162fb6fc2aa6f92981f5b2d0003cf0e01f00ab32fb320071b9,
0x16e164d3372ff1ef7721f377b7162fd7032c16ff2b391552f03d4091bd6850e17682291cf6081d21f5b2d94bae0339b2c1bfae422aadf073ae336dae20004223ec40a40e0744591f00aa333b347160db7660dd9a174d72c0a54d00a74d148f9f95d28fa3312b933529c1f377b7162fd7012ba6f929a332b3132fb323ce730008,
0x1075b2e2291cf6081d244018b5f073d44419a5f47454561c960676122aadf1bfae4339b2c073ae394bae036dae200042203e1834591f01f20db336b357171eb1261ed1171e960f5be49e5ba48f1b29ac0a671547a72144419a47671e44018b0a56d17387465f474573473e5f073d0da7160dd9a007000206f46d3005b71bb7e2,
0x104614904552f39f3ea23847371c6a83ff73173542028d5ec17c6de46943c41859b0eb5800a41b29ac1bb7f207000206f46d6e164d3005b72c864800870f3ed7976ab7982cb53253066b14f52d00752c67464f29352e8df6e956008c40b3bc54f06240f3cc55306d03800103b40756667d18578c18753191552f03d4091bd685,
0x171547a72147671e0a56d173874673473e40b3bc54f06240f3cc55306d03800103b40756667d18578c18753191552f03d4091bd685075b2e339b2c94bae01f5b2d1bfae422aadf00042203e1834591f00aa1f20dbb3675c6021bf74672a45245f4889a96da28741c3f76a42333e13883e639852403552b7a014600514d04714b,
0x14591f00aa1f2b3961e1ee7e21f5b2d339b2c94bae00001f01f21bbb386a32ff2933012956e046d06e0020719a091552f03d4091bd685073ae322aadf94bae00004223ec1830744590dd1bab376113006021b20071b96171b76131b561207082b1e87171bb7e21eb1261ef1181ed1175be49e5ba48f7032c36ff2b5336b350a6,
0x177932d7781f2b39333b340abb333ed7976ab7982cb53240b3bc54f06240f3cc55306d03800103b40756667d18578c18753191552f03d409075b2e339b2c00042240403e4061834591f0b3ab381bab370dc7160dbb363ed7976ab79856667d18578c1875312cb53291552f03d409075b2e0e17686081d222aadf00042203e183,
0x17161bb83a0db7660a471574d72c0a747648f6904719167172ff6f929d3367e15b41000ab5d85d31623337761f0b3a0e17686081d23ce73000870f3ed7976ab79856667d18578c1875312cb53291552f53066b14f52d00752c67464f29352e8df6e903d409075b2e339b2c22aadf00042240403e406183459b3b81733177a32f,
0x1b2d36dae20004228de4060da43c48448f22c1f00aa337b4181733377b33177a32f77932d778339b2c0000aa1f3b40b3c0ab5d83ce7300003ec0096080dd1f1b3fb041bab3d0e07160000740da0dcb3eaf6070a1022aadf94bae00000740dc0e11bab3d69048e72c47171a74c76772f7330003ec3cf6081f10aa0ddb3cb370dc,
0x1b401f5b2d36dae20008de0da43c48422c1f00aa477331b4525c3005b76c842522918944018b36dae222aadf00091440a1bc1f206f3365f1b447171e97691ef76f1ed76c1eb76a1f3b401f5b2d0001f00aa32db437150a74770a54cf6f829c7172fe0003ec3cf47048f0aa335b427150a78330a54cf6fb2a67172ff1f3b401f5,
0x143d17c5ed73648572874375922d78b0e17345eb7320dcb3e075b2e1f5b2d36dae2339b2c073ae322aadf94bae000042203e4061830da48f1f00aab4760d3006021b20071b96171b76131b56121e86e81eb76b1bbb381f3b40339b2c94bae01f5b2d1bfae40009141831bc1f00aa32fb467150a548b0a78336ff2b26fb2a31f3,
0x103e406183b487150a548b0a78336ff2b36fb2a433271932fb46331b4547671e73473f5f1b4432db43335b42337b4106e0020719a01bbb381f3b403ce73000870f3ed7976ab7982cb53253066b14f52d00752c67464f29352e8df6e940b3bc54f06203800103b40756667d18578c18753191552f03d4091bd68547171a72f733,
0x132fb3247171a0e173472f7335eb7321f5b2d0003cf0ab1f01f20ddb498fa1f31015d34d45b447a0aab471f1b3f48e72c47171a74c76772f7330dcb3e0db7656091d1459b3b075b2e00870f3ed7976ab79856667d18578c1875312cb53291552f53066b14f52d00752c67464f29352e8df6e903d4091f5b2d22aadf000422404,
0x16d93365cd5b510133577c33377b33177a32f77932d7781f2b4b1f15d83ce7304073ac54b8aa94bae022aadf1f5b2d00018640418414e03a2c903900917c1820abb4cb4a0ddb490db76674d72c48f4d45d28fa1f5b2d0003cf0ab1f01f2b4b5dd074b3e0e071622aadf0000da0dcb4a7171ef0fe1ed0fd1e90fb1eb5c95b447a,
0x152e39e51c36d5203773eb2393d921a3dd2206a94006973ce69b3db42115c41313540f12c5640925560765d14cd5c34a85bf49f43b17043d17c1800065528e048c72b4561c947e72447a72144419a44018b5eb7315ed73517f82d74a76260676173c74d7387465f47455f073d0dab4a0ddaea72e71a73071c6f929d47047a472,
0x144018b5f073d44419a5f474544c1b45fc7531bfae422aadf00018618403917c1820db1ba1bc0713011b240eb4d9b40757dd0718751ba82c4471a35f77494531bf73a72360375c47c4a674672a5c11324884c54113d45cd15369921e41d3f63db3763d034c6a523251e02d515aaf3e739914a00552a71214704414902814d030,
0x11bc0716f9b4f4296c925c5850b740b3bc1b800754f0611b70d81b50d718000659045117f06b6d52795523cc4178ea40eb4d44018b5f073d44c1b45fc7531bfae422aadf00018618403917c1820db1ba1bc0713011b2b4e2794173e56d445155b07e5910d817e0061b60071810611b90c51b50c354e3bc58843840a9ac6cd265,
0x114d0473d12a552f39f6fb4803ea23847371c6a83ff73173542028d5ec17c6de46943c4181e961059b0eb5800a41b2b4e3005b733471933729d33329a33129932f298187531229a5c47a72173874648672974475b4561c960676122aadf94bae01f5b2d339b2c36dae200091440418414e2c903900917c1821f20db32c1ba0a7,
0x12b533671970249e6fe48f3337723317715bf1285bb11847671e73473e47a72173874632db430a67150a56d11f3b40339b2c1f5b2d00018618403917c1820aa0db1f033432e1efb517171ef0fe1ed0fd1eb0fc1e90fb1f5b2d0001f21f05b5b5014e5ca4bd1eca0470f2e81eb1263e53925be49e52803e7032c2146a6c3d9af9,
0x11f3b401ebb534173e555bb52339b2c1f5b2d00018618403917c1820aa0db1f03341e8b547193372db3312d870a4b533382432f76b5c713f48272674075432db430a67150a56d11f3b40339b2c1f5b2d0000aa4160db1f03341ebb5300618107f17f07e00018618417c18255bb5200617f06b1810615523cc54e3bc40e2c340a,
0x16131b56121e8b5447147833529c6f9b4f070a101bd6851875313ce73032db431bbb380a67150a56d10dab4a5b5b501f3b4022aadf1bfae494bae01f5b2d339b2c00091440418414e2c903900917c1820aa0dc1f0074b552db33671970a4b533382433176e5c71401ec7171efb5132f6e848272674075432db430a67150a56d1,
0x16486ab7982cb53203b40756667d14f52d8df6e918578c18753191552f03d409339b2c00042240403e17c0dcb577171eb6231ed6241ef6251e96221bc6e5074b551bbb381f3b401f5b2d94bae0339b2c22aadf00091440418414e2c903900917c1820aa0dc1f0b5617c43c4185ed7355800a473071c1b200747291d1b96171b7,
0x191552f03d40947171a72f7331bd6852f7a9b075b2994bae0303ae51bfae422aadf073ae3339b2c00042203e17c1820aa0dd1f1b589167172ff6f929d3367e14706905d31623337761f0b5648e72c0e174074c7665f073d0dab4a3ce7300abb4c183b484073ac54b8aa00870f3ed79753066b00752c67464f29352e0380012c8,
0x12752f92741b70d81b50d71b39a86d444d59044c2ff29330129544c1b46e046d5fc75506e0027417260719a04834b11bb83a0a471570b2db4581d10a74763367e1608b3c5b41003337763ce73000870f3ed7976ab7982cb53253066b14f52d00752c67464f29352e8df6e94173e555bb5203800103b40756667d18578c187531,
0x15324073ac54b8aa4173e555bb5203800103b40756667d18578c18753191552f03d40943d17c5ed7364471a35f774a4857287437591bd6852f7a9b22d78b0e17345eb73206e0020719a01bbb381f1b581f3b40075b2994bae01bfae422aadf1f5b2d36dae2073ae300042203e17c1820aa0dd0da337b5957a2fc00c1b80072fb,
0x173f5bb1185f118b1ee7174414241e96171ed6191eb6185850b722aadf1f5b2d94bae0339b2c0001f20dd1f006f0a51b9b5a57a1b80072fc86b1b70d81b50d72fb86c59044c1b39a844c1b42ff2933012955fc7556e046d7417264581d14834b16087670a471574d72c0a783348fb4170b2db6fb2a68df6e93ed7976ab7982cb,
0x13ce73000870f3ed7976ab79856667d18578c1875312cb53291552f53066b14f52d00752c67464f29352e8df6e903d409075b2947171a72f7334471a35f774a22aadf94bae0339b2c00042203e0aa0dd32c06f3360a51b232e1efb5c0071b76131b56121bfae494bae01f5b2d339b2c0001bc1ba1b81b21e9b5b71e47748a734,
0x1b291f3b401f5b2d073ae394bae022aadf00042203e0aa0dd1f03360a532e1ea1ec1b2b5e2793005b76d444d2291b344c1b436dae222aadf0009141f24161bc06f3365fdb5d46d6e12954581d130087460876744419a44018b74d72c5f47475f073f48fb4273972173571e33471947b49947748a3337723317715bf1285bb118,
0x152e8df6e947171a72f73332db434827267407555fdb5d06e0020719a01bbb381f1b581bd685075b294173e555bb5203800103b40756667d18578c1875311f3b4091552f03d409339b2c1f5b2d22aadf94bae0073ae300042203e17c1820aa0dd3360a5b5f7171efb5c1e9b5b1bd68532db431b9b5a06e0020719a01bbb38075,
0x152e8df6e903d4091f5b2d36dae222aadf94bae000042240403e17cb607723327191ee717335b421e915648e72c5d04c774c76748c72b6091d174a76345946d6071c96e12954574643009a859b0eb1b2b5e1ed1401eb13f3312d832f2d75c64b070a4b13ce73000870f3ed7976ab7982cb53253066b14f52d00752c67464f293,
0x16fa8330a67150a5b5f337b590db82c1bbb381f1b5822d78b4531bf4857284471a347371c43d17c43b1700e173460375d7437595f774a7317375ed7365eb7320dcb571f3b400abb4c183b484073ac54b8aa2c864803800103b40700870f3ed7976ab79856667d18578c1875312cb53291552f53066b14f52d00752c67464f293,
0x11b45f519a44d44c4454335910d75890c3339b2c22aadf0000dd33632c06f0a53341b5b6364d6e046d2291cf4581d191552f03d40994bae036dae222aadf0004223ec1f233606f609b624806fa83343d17c5ed73647371c73173748572874375922d78b0e17345eb7321f5b2d36dae222aadf0008de0dd1f20da1f00a7b61480,
0x13ce73000870f53066b14f52d00752c67464f29352e8df6e93ed7976ab79856667d18578c1875312cb53291552f03d40906e0020719a01bbb38075b2932db4322aadf1f5b2d94bae0339b2c1bfae4073ae300042203e0dd1f20aa3361f00a51b2b647193312d83332c132f2c070a4b170249a48272647a7217407557387475fd,
0x10aa3361f00a53341e832eb67719333772331771339b2c0000aa33632c33432e1efb662ea3327197114c133176e5cc150339b2c0004880aa33632c0a533432e1edb6571e47748a73473f5bb1175f118b1ecb5e32f6e84414241eb6145850b61b60071e9b5b1bd6851b9b5a1b5b63335b4248e72c74c767609b6247171a72f733,
0x129352e8df6e903d409075b2947171a72f73322aadf073ae394bae000042203e0dd1f20aa3360da1f0b696e81eb76b32eb671f5b2d0001f20aa3361f00a50dd3341e8b687193332e23312c870d4b97054a25c81475c012e1ea7171efb661edb6547d72373b74b48572874375948972a74775e32db43339b2c1f5b2d0000dd1f2,
0x175d22aadf94bae000042240403e0dd1f20aa336b6b7e1333776339b2c0000aa3361f1b6ab681e91565d04c748c72b74a7636071c945746459b0eb1b2b64335b4248e72c74c767609b620a47150a7b6106e0020719a01bbb383ce73000870f3ed7976ab79856667d18578c1875312cb53291552f53066b14f52d00752c67464f,
0x15ed7364471a35f774a44f1b95ff7584531bf60375d1bd6852f7a9b075b297172ff7152f6336b6b4213fe56509017cb6003800103b40756667d18578c18753191552f03d4091bfae494bae022aadf073ae300042240403e0dd1f20aa1f0b6c82c0dab691bbb381f1b6a43b1705eb73243d17c5ed7364471a35f774a4531bf603,
0x122aadf073ae3339b2c00042240403e0dd1f20aab6d0071b70e61b50de59745d5934556da2836d627c2fc86b2fb86c1b30eb2ff29330129559aa4c6e046d4561c94581d160676360876774b72b74d72c48d4c848f4cf1b9b5a0a47150a7b6106e0020db82c0719a01bbb388df6e93ed7976ab7982cb53243b1705eb73243d17c,
0x11d10a7476608b3c5b41001f0b6c7152f6336b6b3ce73000870f3ed7976ab7982cb53253066b14f52d00752c67464f29352e8df6e94213fe56509017cb6003800103b40756667d18578c18753191552f03d40947171a72f73343d17c5ed7364471a35f774a44f1b95ff7584531bf60375d1bd6852f7a9b075b291bfae494bae0,
0x13ce73000870f3ed7976ab79856667d18578c1875312cb53291552f53066b14f52d00752c67464f29352e8df6e903d40900042240403e0dd1f2b6e0071b70e61b50de59745d5934551b957a6da2836d627c2fc86b2fb86c1b30eb59aa4c2ff2933012954561c96e046d60676306e00274b72b0719a048d4c81bb83a0a4715458,
0x16231ed6241ef6251e96221f5b2d94bae0339b2c0001f21f01bdb714315870c14436a61bc6e57367201bb7dd478498074b2f5bd12233377b33177a32d7781f2b4b32fb321f15d83ce73022aadf0004042c93ec03900955b40c0e04590abb7047a0aab405b51011f2b6e47171a72f73300042240403e0ddb6fb4b1f15d80aab6d,
0x11af60375c5ff7575fb74f74672a74272873e7254884c24844ba4804ac70249e6fe48f5cc1515c81495c41375bf1285bb11817f05454a05347671e73473e47a7217387464561c907000206f8ff6067615f073d5f47450756e536dae222aadf1bfae4073ae300091403e14e00917d4144200db2281f21ba0a71bc1efb727171eb,
0x17452f7a9b0756e5303ae536dae21bfae422aadf94bae01f5b2d339b2c073ae300091403e14e2c903900954b4200db1f21ba0a71bc1edb73af93d186f3d88cd4072a740e2c340a2b56fb4803365b747371c30128d7317356de4695ec17c59b0eb43c9fb1b20071b70e61b50de1b90d359745e59345658f4474531bf44f1b944b,
0x12f92671b50ca6db45f43c82a6cf43f58b43e2fb25e1b70bd4531bf4471a36cb42f58742e60375c5f77494436a674672a73a7237367204884c270a4b547c4a34784956fe48f1b96195cc1505c71405c012f5bc11f5bb117229a5c18578c47671e73473e4827267407544561c94581d160876507000206f8ff6067615f073d5f4,
0x17387464561c907000206f8ff6067615f073d5f47450756e536dae21bfae422aadf94bae01f5b2d339b2c073ae300091414e2c903900954b4200db2281f21ba0a71bc1ebb742083d0acf3d48ce68f3ae3e07ee3e72854072a74162db40a2b52fe00c3365b730128d6fb4806de46947371c59b0eb7317351b20072fd2835ec17c,
0x11f5b2d339b2c073ae300091403e14e2c903900917d0db0aa1f0b75af93d82193d12086963cd68f3ae40e2c34072a73365b730128d6fb4806de46947371c59b0eb7317351b20075ec17c1b50ad43c9fb58341f44f1b943f1835ff7575ef73974272873271d4844ba70249e4744861b96181b76145c81475bf1265b810f47a721,
0x15312cb53291552f03d40922aadf00042240403eb7617c43c4185ed7355800a473071c1b200747247f1b96171b76131b56125b61051e87171ebb741edb731efb720700020756e506f8ff1bdb710a67150a56d11bbb3854a0534153dd5590784213fe5650905f073d5f4745606761229a5c18578c1f3b4022aadf1bfae494bae0,
0x104c5483aa03eb7618753191552f03d409000422404b779167172ff6f929d336b6a4706905d31621f0b750abb7048e72c4581d10e174074c7666087655f073d0dab4a0ddb6f40d3c555a07d55106517cb603ce73000870f0380013ed7972c864867464f53066b03b4076ab79829352e14f52d00752c56667d8df6e918578c187,
0x154a1bb54622aadf1f5b2d94bae0339b2c1bfae436dae20004228df40740e4094200aa0dcb798f41b30a43012475814186c341043d8e543b68c73071c72e71a4724804704776fa2a76f829e3ce3450065292f7a9b22aadf94bae02279f70004058df4070740db0710e00a7337b785441840068de69718304f18104e17f04d17d,
0x144242e47571d32f6e81eb6145860bd7337391e9b5b1b60075ee1831b90c51b50c31b30eb43e42058843859a4696c62556cd2656df28d3005b7337b780a67154581d148c72b4561c944419a0a56d160876574a7626067615f47450e1b3d070a100dab4a229912404b7791552f03d40933554b32db430756e51bdb711f3b401f1,
0x14200aab7b9830a5b6848c72b1e9b5b74a7631b90d31b30a46071c958f4465814174574656d22726c424f6df28d3005b7229912404b7791552f03d40943d17c5ed73644b1af5fb75006e0020719a00756e51bdb711f3b4022aadf36dae2073ae394bae00004221ba1f03344074154200aa0dd336b7a7207376a647891e1efb66,
0x173972174b72b5c54ab5b94855b747e47b49a48d4c80a47150a74777082d46fc2ad7032c36fa2a77152f66f829e336b7a06e00248172547571d47371c47171a0719a073f75173373b73173772f7330dcb790756e51bdb711f3b40404b771bb5461f154a33554b22aadf1bfae41f5b2d073ae394bae00004228df40740e409415,
0x194bae00001ba1f01f26de6c56c76cb0ddb7eb7b4143e34083ba55907a54d05b18000618306d5523d24063b354b8aa18554418753191552f03d4090abb7c00042203f17c8df17e42040eb7db4b1f35d91f154a3ce34500652900003f8df0abb7c71e47748a73473f5bb1175f18ff1ec7175f47476067631ef1371eb10f1e9105,
0x191552f03d40932db430756e51bdb711f3b400abb7c1f154a1bb5461f5b2d22aadf2279f794bae000042203f17c8df17e420b7f9830a5b5a48c72b1b800774a7631b70bd1b50ad1b30a46071c958742d58341e58141745746506e00244319343f18343d17c0719a05f37425ef73a5ed7360756e51bdb711bfae422aadf073ae3,
0x171c337b787376a65ee18372f68c7318e50a67154581d148c72b44242f43e42043a41043c4190a56d160876574a7620e1b3d070a100dab4a0ddb7e6ca2606c62556c22476c424f6df28d40c3ca4083ba32fb463006a355106854d05c1828e05533d340eb7d404b772ff54733554b3ce3450065294063b354b8aa185544187531,
0x10dab4a229912404b7791552f03d4093ce3450065290756e51bdb711f3b401f154a1bb54622aadf1bfae42279f736dae21f5b2d94bae00004228df4070aa40a40d4154200dcb81006183093181092565404420b7f18753191552f03d40918554400042203f17c8df17eb8091e47571d1e991d1efb6647972073373947171a473,
0x173973271d5ee1834746b743e41f4817255820ad47972073f74f47171a1b400747371c7376a65fa1af72f68c1b90b71b70b67318e51b30eb44242f44a44843a41058442943c41959a4696ca2606d22726c22476c925c6c424f6df28d3005b7337b780a67154581d14561c944018b0a56d16087656067615f073d0e1b3d070a10,
0x100248172547972047371c47171a336b7a0719a073f75173774373173772f7330dcb814214044143e340c3ca40b3c456409155907955106654e06017eb800756e51bdb711f3b400abb7c4063b354b8aa33554b1f154a1bb54618554418753191552f03d409404b7722aadf1bfae41f5b2d073ae394bae000042203f17c8dfb82,
0x147b4991b76145bf12606e0020719a00756e522aadf1bfae494bae01f5b2d339b2c073ae30001ba1bc0dd0a51b81b21ebb8372147b4997387475bf1265f58ff1ea7175f073f6067631ef1371e910573571e74b72b5c54ab5b747e47748b48d4c81ed11f0a47155bd6a50a74776ff2b57002bd7082d46fa2a77152f66f829e06e,
0x15bb1181ee7171ebb831b30eb59a4644561c96067631ed11f1e910574b72b5bd6a55b747e48d4c87002bd6fa2a77152f647371c7317374797207377431b9b5a06e0020719a00756e51bdb711bbb381f3b4022aadf1bfae41f5b2d073ae394bae00004200aa4071f00dd0a540d337b8419a4454335f47475890c37397211b4007,
0x11e9b5b1b70bd1b30a458742d5814176ca2606c424f3005b7337b84229912404b7791552f03d40943d17c5ed7364431935f37421b9b5a06e0020719a00756e51bdb711bbb381f3b401f5b2d22aadf1bfae436dae2073ae394bae00004224200aa4071f00dd0a540db858ff5f47475f073f73972173571e47b49947748a5bf128,
0x14834b047748a5c71405bb117229912404b7791552f03d40943d17c5ed7361b9b5a06e0020719a00756e51bdb711bbb3836dae21bfae422aadf073ae394bae00004224201f24071f00dd0a51edb867171ed1401ef1285c64b05be49948272647a7217407557387475fd1b45f519a44d44c4454335910d75890c31b40071ebb83,
0x1ae422aadf073ae394bae00001ba1bc0dd0a51b81b21efb89b8730124f6c54175800a400091417c4071bc43c06f1821b3b886081849a800018291417c1bc1b3300b875b73372f630124f7144c86c541748c72b5800a474a7631b20076071c91b50d71b70b64579ee59044c58442444c1b444018b5fc7555f073f74172673571e,
0x1b851b9b5a0a47150a7b610db82b06e00243d17c0719a05ed73691552f03d4098dfb820756e51bdb711bbb381f3b401f5b2d22aadf94bae0073ae300042203f17c4200aa4071f00ddb8a0071b50c31b70b658843358442444419a44018b5f47475f073f73972173571e47b49947748a5bf1285bb11806e0020719a00756e51bf,
0x152f03d4091bbb381bdb7147671e73473e47a7217387461f5b2d1bfae436dae200042203f1f24071f00db0710a71b21821ea1e843cb8c82a4531bf4471a360375c5f774974672a73a7234884c247c4a35cc1505c012f94bae022aadf0001ba0db0710a743c1edb8b7171e9b5b1efb891ebb831b3b881edb861830685503ca40d,
0x148f334b665cc1515c81495bf1285bb11800752c29352e47671e73473e47a7217387464561c960676194bae022aadf0008de4200aa1ba32c0740db06e0a732e6fa3366f81efb8d8e017f0605533d354f3c440e2c340a2b570249e6fe48f5bf1285bb1181ee7171edb8b1859b73365b730124f6c5419187531229912404b77915,
0x152f03d40932db430756e51bdb711bbb380a67150a56d11f3b401bfae422aadf94bae01f5b2d339b2c36dae22279f700042203f8de4200aa4071f00db06e0711b21821ea1b8b8eab63e6969004000003a724531bf44f1b928b65b60375c5ff75700973074672a7427283d82c23d42b43cf29c3d12a54884c24844ba70249e6fe,
0x122aadf1f5b2d94bae0339b2c00042203f8de4200aa4071f00db06e0711b21821eab8f0ca58b43e1b40074471a31b76155f774933471973a72333382447c4a333176e5c71405c012f1ec7171efb8d6f947747171a72f7315ea17043a4106c22473005b73372a76fb48047371c7318e543cb8c32f6e81e9b5b229912404b77915,
0x11834161b7b922796d44513006035910d70009141bc07144d1834161b5b9118343e41f5ef7395820ad73271d1b40074744861b96181b76145b810f22aadf1bfae494bae01f5b2d339b2c0001ba1bc0db0710a71b21ebb907254804ac73f74f5c41375fa1af1ee71744a4471e96171ed61958e0d31b8b8e0a67150a56d11f3b40,
0x14804ac73f74f5c41375fa1af1ee71744a4471e96171ed61958e0d31b80071b7b921b5b914173ec55a080182b8f1ebb9091552f03d4091bbb381bdb7144c1b45fc7530a67150a56d11f3b4022aadf1f5b2d94bae0339b2c1bfae400042203f8de4200aa4071f00db06e0711b2b932796d44513006045910d80009141bc07144d,
0x14071f10dc0a73eb00843c43a0741bab967575fe1b974272844e4574844ba6d627e5c814a22aadf0001f10db0a70712ff3e3b95b8718360230128d6de46959b0eb1b2b934561c9606761070a1006faf50dab4a0ddb8a0756e51bdb711bbb3891552f03d4098dfb821f3b4022aadf94bae000042203f17c4200aa4071f0b94725,
0x1404b777172ff6fa2a7336b6a073ae3339b2c94bae022aadf2279f70004225488de0aa4071f17140dcb970c35884381b49f06cd2633d5afd3d9af83e3b953d124d2fe86b2fd6932fb69130124f1b30a46c5419581418070a101bd6260e174044018b5f073d44419a5f47450dab4a2f7a9b94bae022aadf339b2c1f5b2d0008de,
0x15bb119336b6a22aadf0004200aa1f10dd0a53d4b9846d06e0026e12950718533008c11bab9607588668d6a143b1703cf69843d8e55eb7310093a473071c3ea15972e71a3ec1624724805d04cc4704775d24d30a67150a54c848e72c4581d148c72b74c76660876574a7620dab4a2cb53291552f03d40953066b14f52d6f829e,
0x11bfae4073ae3339b2c1f5b2d00042203f17c4200aa407b9a08a17e0065603fb18305c18108441d2ed54c3ba55c3f27114c14092ad4192e55cc1526fd48570d4b93e69695b81115c814a0040003d29013e2afd00382700752c00018603f17c8de1f13374744844880a53d00081843d53ebb9973f73571e5f118b47748a441844,
0x147e48d4c848f4cf5b54751bb83a0a47150a74772f7a9b48972a48572844f1b94471a347571d47371c43d17c47171a075b2974775e7437595ff7585f774a73373b7317375ed73672f7330dcb976fa2a77152f67172ff6f829e336b6a1bd6261f0b9418753191552f03d4095493ab404b7700752c29352e8dfb8222aadf94bae0,
0x1073ae31f5b2d94bae00004220aa1853d11f17146fe7020ddb9b7477397215f519a47b4994454345bf1296cd2623d9a722fc86b0020002ff28b00539c3ebb993d4b982fb86c1859b71b30eb3012956de46559aa4c6e046d67279e4561c94581d128b65b60676360876700973006e0023d110a74b72b74d72c3cf1000719a05b7,
0x10512cb53291552f03d40994bae022aadf073ae30004225484200aa1853d140a40e1f1b9c8ff5f47475f073f60676373972173571e74b72b47b49a47748b48d4c81bb83a0a471506e0020a74770718c043d17c47171a43b170075b295ed73672f7335eb73291552f03d4091bd6266f829e336b6a404b7722aadf1bfae4339b2c,
0x13eb3d128a3d91ba1bc301071b9e9b71b3b871bfae400091417c1821851ba1bc300b9d25c3008c16c84251baa1006e0020718c007588643d17c43b1705ed7355eb73173071c72e71a47247f4704770a67150a548b47671e44018b73473e5f073d0dab4a0ddb9b7032c36ff2b57152f66f829e5b610a336b6a404b7768d6a13cf,
0x140b3c46597c454e8be28b65b3d00573ea0940095d51848aa18305654a3b3407b9a1f3b4018753191552f03d4095493ab404b7700752c14f52d29352e8dfb825644031f5b2d22aadf94bae0073ae300042203f17c4200aab9fb214561c944419a44018b6067615f47455f073d0dab4a0dd9a022aadf94bae000018603f8de54b,
0x17171e91561eb1261ef1181ed1175d04c75be4995ba48a48c72b47a72147671e74a76373874773473f0a47156071c95f519a5f118b0a7b614574654454344414250db82b0dca1006e002071b9e6cd2656c925c6df28d300b9d0756e51bdb711bbb381f1b9c40f3d355206f3d836951c90514d01714901551434a004000003347,
0x168c0034075d06f96fb7117050dcba382a070a1094bae022aadf0000dc43c4524460741baba27660dab4a74d72c0ddaea48f4d46f929b3cf6985d26ba3345cc0095d833377633177532f77432d7731f0ba01f35d900003f8de0abba1b4a0dd7330db76672e71a74d72c47047a48f4d45b5b505d28fa1f5b2d0000ab1f21f0ba0,
0x1ae0339b2c22aadf1f5b2d00042254817c0aa1821850083ea00340741d4114191f1ba400206f8580718531baba20758864471a34531bf43b1705f774960375c43d8e55eb73173a72374672a73071c72e71a47c4a44884c34724804704770a67150a54c748c72b74a7620dab4a073ae322aadf339b2c2279f700003c5480aa008,
0x1adf94bae000091417c1824074114191ba1bc3010ddba5a791b3b8806e00207182a300b9d1bb83a0a47150a74774531bf44f1b94471a343d17c47171a075b2960375d5ff7585f774a5ed73672f7330dcba37042cb7102ed6fa2a76f829e5d1159336b6a1bd626404b7768d6a13cf0512cb53291552f03d4091bfae4073ae394b,
0x100539c6597c467279e28b65b3eb0950095d518400618309318109217f091565404420b9f1f3b400abba129352e14f52d00752c8dfb8218753191552f03d4095493ab404b771f5b2d22aadf2279f794bae000042203f17cba6a791b3b8806e00244f1b94471a343d17c0719a05ff7585f774a5ed7360756e51bfae4073ae322a,
0x1ba56ca2606c62556d22726c22476c424f300b9d0756e51bdb711bbb381f1ba44183f24103d940c3ca4083ba41c3fb55d08655507455106954d05d56108d3e33893db36f3d735f3d334e3e739352703951f02b51b02351701952b7a01460054063b34143e314d04714b04614904554b05755907c52f39b3d13473df90c002000,
0x15590784183f255d08217cba64581d160876548e72c74c7661f5b2d22aadf00042203f0db0714721f0301ba791e1ef91f47571d4817251e991d47171a73373973f74f47972047371c72f7315ee1835fa1af7376a67318e55ea1704581d148c72b43e42044a44844242f43c41943a4100a56d160876574a762070a100dab4a0dd,
0x136dae200042203f0db1bc4721f03001f2ba89201ef91f1e991d0a67150a56d10abba01f369448572847571d48172547171a74375747972073373973f74f72f7315fe1b97376a65ee1835fa1af5ea17044e45744242f43e42044a44843a4106d62806ca2606c62556d22726c2247404b774083ba54d05940c3ca5510654143e3,
0x10db071472babba8301ba71f3ba91bd685075b2694bae000042203f0db0714721f0baa5d90aab4000003f1f3ba97171eb1261ef1181ed1171e91055be49e5ba48f5b747f7032c36ff2b50a67153365b70a56d10abba0229912404b7791552f03d40940b3c454e05f40f3d355206a17cba647671e73473e47a7217387461f5b2d,
0x1bac8a2004ace2c92070093a43e01423d41193d110a3ec1625c64b55ba48f5b747f5d24d30a67150a54cf70b2db6ff2b57172ff53066b3367e10abba114f52d3337768df54a1f0baa40b3c454e05f4173ec55a07d68e20518556c2c05bd17cba691552f03d40947671e73473e48272674075448e72c74c766339b2c00042203f,
0x18a314b5ee14d5f11495e92c920714f52d3d124d8df8f42fe86b3019ac2fd6932fb6911b30a45814186c541943d17c5ed73573071c472bab2f7a9b1bd685075b2640b3c454e05f40f3d355206a68e20518556c2c05bd17cba691552f03d4090e174044018b5f073d44419a5f474594bae01bfae422aadf00042203f0db1ba071,
0x11d1071bab608765075b2947371c7317370dcbae94bae0073ae322aadf00042203f0dbbaf46d6e129506e0020717f23008c10757dd1babad4581d16087650dab4a1f3ba9073ae3339b2c94bae022aadf00042203f0dcbae5d71bc6e5074a10071bac0dab4a22aadf94bae000042203f0dc1babad8ef1b88f000855814600528a,
0x128b65b00590a0097303db1313e71523cf1005c14a25cd4c15b54750a47150a74777042cb7102ed6f829e336b6a68e20500752c29352e00040517d2c141141d18447047c4888de0aa1f1bb14770a67156f829e0a583a336b6a0abba11f0b388df5461f3ba9339b2c00040503f4701bbbb02956e046d3008c106e0021ba82b458,
0x176348d4c76078ff5d11565f47475f073f1e871773972173571e1eb10f1ed1501ef13747b49a47748b5b94855cd4c15c54ab7032c36ff2b56fc2ad7102ed7082d447571d73373b48172573f75148972a74775e22aadf1bfae41f5b2d00040940a40e41541d1f20dd1bc1ba06f1f00a5337bb22073d13472c88a36597c4002000,
0x13f255d08241c3fb56108918556c2c05bd17cba691552f03d4091f3ba943d17c5ed7364471a35f774a47d72373b74b44f1b95ff75848572874375948972a74775e1bd685075b2922d78b0e17345eb7320dbbaf1bbbb047171a72f7330dcbae404b7794bae01f5b2d339b2c1bfae436dae222aadf00042203f06f8debb372b74a,
0x142203f06f0a5bb46101e87173347191eb13f32f2d71ef1181ed1173332b35c64b070a4b15ba48a6fe48b331b4548272647671e74075573473f1b2a795fdb5d5f1b443005b7337bb20a471532db430a7b611f1bb10abba12299124083ba54d05940b3c454e05f40f3d355206a4103d95550704143e35590784173ec55a07d418,
0x1337bb222991291552f03d4094083ba54d05940b3c454e05f40f3d355206a4103d95550704143e35590784183f255d08241c3fb56108917cba61f3ba94471a35f774a44f1b95ff7581bd685075b291bbbb047171a72f7330dcbae404b7733554b32db431f154a0abb7c8debb3339b2c94bae01f5b2d1bfae436dae222aadf000,
0x10719a006fbb51bbbb047171a075b2972f7330dcbae404b77073ae322aadf94bae000042203fbb69201ef91f1e991d0a67150a5bb40abb7c1f154a8debb31f3ba947171a72f73347371c73173747571d73373b47972073774348172573f7510dcbae1f5b2d00042203f06fbb571932f60d33160e33360f1b2a791e8b683005b7,
0x1303ae500003e2f60dd4051f00aa0a51e870c6c46cd2fa2fc8dfbb99201ef91f1e991d0a671547371c73173747571d73373b47972073774348172573f7511f3b401f5b2d0004700dd1f00aa0a4bb83a503800154904f03b40718200656667d17d66718166917f66818578c03fbb6404b7718753191552f03d409000422bb7002,
0x12022c52012c32002c11ff03a00168c8040393a55496ea14f52d18578c0086983cea3b2cb53218753103d53091554000003e4058de42141c418182bba3a50380015496ea03b8b917d86f1836cc18753103d5304192e540e26540724f915549336b6830000c3d034b40a6eb33554b2ff5472c95451855440065291f3b402f9261,
0x175948972a74775e1b9b5a1f3b4022aadf00003e1bc2f606f1ba0dd4051f00aa0a51e81efbbc25c40b6c1300602182bba4192e541d2ed4152d44202f603d53091554000003e1bc4051b370870c7106c97158de337bbb39f3eaa6852e04714ca0617c0063e72333e322e18108b17f0832c800b6a53f95613f86a13f055d3ef2c7,
0x10086983cea3b2cb53218753103d53091554014f52d8dfbb97144c82fd2592fb25848c72b6cc4346c842574a76344419a44018b6071c95f47475f073f4574646c541773972173571e59b0eb5800a47114c170d4b97094ab47b49947748a1b2b895cc1515c81495c41375bf1285bb11843d17c5ed73648172573f751485728743,
0x148972a74775e1b9b5a22aadf1f5b2d0001bc06f1ba0dd1f01f20a51e81ee14e00933514c3e2bbe7171ed11f1eb10f5bd6a55b94857002bb6fc2ac3d63643d235451b02651701c47571d73373b4797207377431f3b401f5b2d0000dd1f00aa0a51e81ee00933514dbbd04714ca0652f39f3e72eb3e32e33ea2f5334b68337bbb,
0x13d936e1eb14751c9055c94b914903a70c2e35273903e2bbe14dbbd48572874375948972a74775e1f3b4022aadf1bfae41f5b2d0001bc06f1ba0dd1f00aa0a51e81ee14e009335bbf4644561c959b0eb6067631b2b8374b72b1ea71748d4c81ed1507152f55cd4c13eb39f7102eb52e0453e6a0614800514b03b14703952638f,
0x14b047748a5c71405bb11743d17c5ed73603d53018578c915540422bb72279f736bae1303ae51bfae422aadf00003e1bc06f1ba0dd1f00a51b88de3ec3343d11edbc02f57144c83eb39f48c72b52e04674a76314a7a06078ff52a3985f073f5f47473e72eb73571e7397217114c147748a47b49a5cc1505bb1177032c21ec717,
0x103d53018578c915540303ae5422bb72279f736bae122aadf1f5b2d00003e1bc2f606f1ba0dd1f01f20a51e81ee8de3ec3343d1bc100103b3b003940568e2086ab23e40724f2c85b630089c2ff24d6c54175800a41b20072f92741b50d71b70b66d444d59044c6c842558442444c1b444018b5fc7555f073f74172673571e483,
0x1ae1303ae522aadf00003e1bc2f606f1ba0dd1f00a51b88de3343373d83d31ebbc23b040724f03a00130000c0394052fb2752fd2622f926168e2086ab23e6d444d6cc4342c85b644c1b444419a2ff24d5fc7555f47476c54177417267397215800a44834b047b4991b2b835c713f5bf1261ea7171edbc043d17c5ed7361b9b5a,
0x11ba0dd4051f00aa0a51e88debc33b903a9c969020b40e2654202f62c85b630000c7144c82fb2752ff2632fd2622f926148c72b6d444d6cc43474a76344c1b444419a6071c95fc7555f47474574647417267397214092ad59b0eb4834b047b4996fd4851b2b835c713f5bf1265b810f47571d73373b18578c9155402279f736b,
0x13643d535e3d235451b02351801e5170193e639814600552baaf14d01714b01614901551434c3d9af93d1bc1336b68335bbf3ed3a40086983cea3b18578c2cb53218753103d53053066b91554014f52d47972073774348972a74775e1b9b5a1f3b401efbbc2f7a9b1bd6852279f736bae122aadf1f5b2d94bae000003e07406f,
0x11ff68c8045496ea1836cc2cb53218753103d53091554d336b6833554b2c95451855448debc31f3b4000003e07406f1ba0dd4051f00aa0a51e8bc400103b3f90393a56a42335496ea2c85b61836a72ff25a40a9876c842544018b5f073f41d2ed40d2bd73571e7114c17016a547748a5cc1505bc11f5bb1171ec7171ebbc23d6,
0x168c8042c15625496ea17cb8718360230124f6c54175800a403d5301875312cb53218578c303ae500003e1bc2f606f43c4059144071b3bc61c960676345746474b72b59b0eb48d4c71b2b5b5d11561e8bc41b9b5a0a4bb81f3b401bd68522aadf94bae000003e07406f4701ba0dd4051f00aabc500b2c72022c52012c32002c1,
0x194bae01bfae422aadf422bb700003e07406f4701ba0dd4051f0bc93a453066b00869814f52d3ec2938df5470003cf6e12ffbc80de5934551b40076d627c1b70c42fc86b589a751bd6852f7a9b1bfae494bae000007406f1ba44e45241d1b22fa3001b82febc700c2fd5fa2fb5f92f95f82ff5fc2c800b2c72022c52012c3200,
0x157a1b8bc72fc86b2ffbc8301a792fb86c1b3bc66e046d4581d160876774d72c48f4d441814b41013241c1533ce98640610b5d216591554c5c84bc5c04a65cc4c51f2ba05b64820aabc51bd6852f7a9b43d17c5ed73647371c7317374471a35f774a47d72373b74b44f1b95ff7584857287437594531bf60375d48972a74775e,
0x152d8df54a22aadf00003e06f0dd9141f13370090a53011b7bcc0071b70e61b50de59745d5934551b957a6da2836d627c1bd6851bfae494bae000007406f1ba44e4521b22fdbcb29e6f9475336b6a0a47150ab5d80a74760086985b41003cea3b2cb53218753103d5309155408df54a1f0bc900007406f4701ba03e0dd405bca,
0x10740dd9141f13370090a51b5bcd19a5f47474454347397216cd26547b49940f9e05bf1294072a73d936e6fb47e51c9055b610a14d03814901f3d0acf52538851935e3e01424162db3d411940a2b55c64b070a4b15ba48a6fe48b48272647671e74075573473f5fd1b45f118b44d44c4414245910d85850b647371c73173714f,
0x15f118b6ff2b54419973d535e40b9e051801f4072a71480056fb47e14d03814b0291470275b610a52538851d36e3d0af93e01424162db3d812940e2c35c64b070a4b15be49970249a48272647a7217407557387475fd1b45f519a44d44c4454335910d75890c306e00247371c73173714f52d8df54a22aadf073ae300003e070,
0x172147671e73874773473f5f519a5f118b4454334414245890c55850b71b80071b7bcc30086b2fdbcb2fb86c1bd6852f7a9b47371c7317374471a35f774a47d72373b74b44f1b95ff7584531bf60375d336b6a14f52d8df54a22aadf1bfae494bae000003e07406f1ba0dd9140aa1f10090a52fe1b41b2bce71e73473f47748b,
0x153118578c91552f03d3a9405bca0dca1006e002303ae522aadf073ae394bae000003e0700744701ba0aa3cf1f1bcf1b45fc75544d44d7417266d52794838234179e03e13883da3754072a752403851f02e6fb47e14c9055b610a14901f51d36e3d0af951935e3d812940e2c33d411940a2b55be49970249a5ba48a6fe48b47a,
0x114904552f39f4202f63ea1597144c85d04c748c72b74a7636071c94574646c541759b0eb5800a41b2bce1b5bcd2ffbc86e046d4581d10053a10a4715608b3f3ed3a453066b0a747600869814f52d00752c5b4100336b6a8df54a1bd6852f7a9b43d17c5ed73647571d73373b47972073774347d72373b74b485728743759187,
0x144d44018b44419a44c1b45f073f5f47474192e55fc7554112cb40d2bd73571e73972170d4b97417267054a27016a547748a4092ad47b4995c814a4838235c01315bc1215bb1196fd4855bf1293e238f3e13883da3753d63643d535e5b86b23d936e52703952403551f02b51b02351801e51701951c90514600514d04714b046,
0x172b74a7636071c945746459b0eb2c9bd03ed3a400869853066b14f52d22aadf2279f736bae100003e1bc2f606f1ba0dd4041f23cf1f00a51b38de337bd100103940503b3a76ab23e68c20403d3a9422bb700003e4043cf3ec2c9bd06c040724f17c00630000c1816a817f85d1837922fd2622fb2752f927440a9876cc4346d4,
0x10aa3cf1f00a51b38debd271e47748a73473f5bb1175f118b1eca044414255be4996c925a1ebbc247a7213d535e3d235473874751801e5170195f519a14600544543414d01714b0161490156cd26351434c3d9af93d124d2fe5b633529c6f929d18578c91552f03d3a91b9b5a6c54175800a443d17c5ed7361e91565d04c748c,
0x122aadf94bae000003e07406f0dd03c0a56c42c82fe3d13374214181efbd3a063e72eb3e32e314d0477114c170d4b952f39f5cc1515c81493ea2f51eebbf334b68337bd100869814f52d48572874375948972a74775e1f3b407144c81e91565d04c748c72b74a7636071c945746459b0eb22aadf00003e1bc2f606f1ba0dd404,
0x159b0eb22aadf1f5b2d94bae000003e07406f0dd03c1f21f00a51b32c82fe3d13375c9bd43cc03800155306b03b8b917e7a617d6c040a25c40e26540724f3009892fd2592fb2586cc4346c842544419a44018b5f47475f073f4152d473972173571e7094ab47b49947748a5c41375bf1285bb1181bd68548172573f75191552f,
0x174717d6d47417264112cb7397214092ad4834b07054a247b4996fd4855c713f5c012e5bf1265b810f1ea7171efbd34192e570d4b91ed1481bd68547571d73373b47d72373b74b4857287437591875312cb53218578c6c54175800a443d17c5ed7361e91565d04c71836cc91552f4202f67144c848c72b74a7636071c9457464,
0x17144c85d04c748c72b74a7636071c94574646c541759b0eb5800a41bd6852f7a9b43d17c5ed73647d72373b74b18753118578c91552f03d3a91f3b4022aadf1f5b2d94bae000003e07406f1ba0dd4040aa3cf1f00a51b3bd58ea41627940e2650380016d444d6cc43403b6d344c1b444419a2c19902c38e9300b875fc7555f4,
0x10744701ba0aa3cfbd60010393e503b3d655bb5255497417d6c041627940724f3009892fd2592fb2586d444d6c842544c1b444018b5fc7555f073f7417264112cb73571e4834b07054a247748a5c71405c012f5bb1171ec7171ef1491eb1475c9bd44202f6336b681836cc3d034b33554b2ff5472c95450065298debd21e9156,
0x1301bd8b5218306255a3e554e3bc00018618440b41717c039bd70071b50d71b70b659044c58442444c1b444018b5fc7555f073f74172673571e4834b047748a5c71405bb1171ec7171efb891ebb831e9b5b1b3bd51b9b5a0a4bb81f1bcf1bd685405bca0dca1006e0021f3b401bfae422aadf1f5b2d073ae394bae000003e070,
0x100003e06f0dd3ce0a570471071530140640b41703b335bdaace3e02773d425a0058a12fe00c0097308df5290073452fb2582fd2596c84252f927422aadf303ae50002f606f3ce4416d5300bd997418308c5553d65613f803a001039bd717d6c041627940a25c40724f18753118578c91552f00003e03c6c96d56c442141041c,
0x1bd841d2ed4112cb336b68335bda03a001039bd717d6c018753118578c91552f1f3b4040724f40a25c41627900003e06f0dd03c0aa3ce1f00a51e87047106c96d56c4715301421bdb7477397215f519a47b49a4454347032c26cd2653d9a5540fb0b0020003d58fd00590a3e72eb3db2c93ea2f50097308df52900734522aadf,
0x16c842558442444c1b444018b5fc7555f073f74172673571e7114c14834b07054a247748a5cc1505c71405c012f5bb11743d17c5ed73647d72373b74b48972a74775e18753118578c91552f6597c428b65b00973029352e8df5290073451b9b5a1f3b401bfae422aadf00003e1bc2f606f1ba0dd03c0aa3ce1f00a51e81edbdc,
0x17308df5290073453d19e091552f00003e03c3ce6fc70c71540641740f40b335bdd9672c92103d134717cbd76923bd0020000380013d58fd00590a03bbda3e72eb3db2c93ea2f5334b683372f6421bdb41627940a25c40724f300bd97144c86c541748c72b5800a474a7631b20076071c91b50d71b70b66d444d4579ee59044c,
0x134522aadf00003e06f0dd03c0aa3ce1f00a51e86fc70470c6c46cd6d5715301bdf7921828b817d6c04192e54112cb4202f6336b68335bdd91552f1f3b4000003e0dd03c0aa3ce1f00a51e86fc70470c71540641740f40bbde001039bd703bb0b17d8cc0020003d9af8005a563d59013e32e33d32ac3ea2f518753118578c009,
0x122aadf1bfae494bae01f5b2d339b2c00003e1bc2f606f1ba0dd03c0aa3ce1f00a51e81ebbe000a2911f428f1ea66b38c66337228d79f0040003e68fd0038273d42b43e32e33db2c93ea2f5334b683372b56fe48b47671e73473f5f118b4414256c925c40bbde40e26541627940724f1f3b4028b65b00973029352e8df529007,
0x176344c1b444419a6071c95fc7555f47474574646c541774172673972159b0eb5800a45846e670d4b94834b07054a247b4996fd4851b2b831b76145c81475c713f5c012e5bf1265b810f43d17c5ed73647571d73373b47d72373b74b48572874375918578c91552f28b65b00973029352e8df5290073451b9b5a1f3b40303ae5,
0x100c28b65b00973029352e8df5290073452fb2582fd2596c84252f926122aadf303ae50002f606f3ce4416cd300be100a2911e828f1f028d1e066036766838165d9190020003d525b0058a26c94263d82633e02773d124d2c95fc441bd92fe00c17cb87183602301bdf7144c82fb2752fd2622f926148c72b6d444d6cc43474a,
0x100a28f1f62911f428d1f266f39666b38c28b65b00973029352e8df5290073450003ce3e23e6005be37557417265fd1b44834b144d44d70b2db6d5279417a4418379217d6c041d2ed4192e54202f618753118578c91552f22aadf00003e06f0dd03c0a570c71071530140640f40b337be2a720020003d425a3d82630058a12fe,
0x14b97094ab47b49947748a1b2b895cc1515c81495c41375bf1285bb1181ee7171ebbe01edbdc43b40c57f95a43d17c5ed73648172573f75148572874375948972a74775e91552f14f52d6597c428b65b00973029352e8df5290073451b9b5a1f3b4022aadf1f5b2d1bfae400003e1bc2f606f1ba0dd03c0aa3ce1f00a51e8be4,
0x1be57557417265fdb5d48382241787e3e1380525a6451e36f3da9bf14704452e39a3d58273d13470020003ea2f5005be33e72eb3df2d23e32e3334b68337be240a25c40e26540724f300be17144c848c72b6cc4346c842574a76344419a44018b6071c95f47475f073f4574646c541773972173571e59b0eb5800a47114c170d,
0x15ef73a4471a35f774a42028d6de4651bfae422aadf00003e1bc06f1ba0dd9143370a54571b21b830141840f1822c8441be7b5b1b961794bae01f5b2d339b2c0001bc1ba1b21e9be61c960676345746474b72b59b0eb48d4c71b2b5b5d11561e8be41b9b5a0a4bb81f3b4022aadf00003e1bc2f606f4701ba0dd03c0aa3ce1f0,
0x179240a25c6c8be822aadf1bfae400003e06f1ba0dd03c1b80081f18de3370a541830142140f440be971e73473f47748b5f118b6ff2b544142540b25d22aadf00006f0dd3370a53016c8be88b817d6d44162db41126c40925570a4b16cf43d6c741e48272658a0ca5820ad7407551b40075fd1b41b70b644d9ee58442443f183,
0x10dd03c1b21b83ce1f13370a545741830140fbea0010393fe03ba5d565090004ace17ca443e01424162db5c64b070a4b148272674075541d2875fd1b441126c3d41196db45d44d44c6cf43d5ba48a5960e65910d858a0cb47671e1b6a6273473f5854265f118b4471a35f774a4531bf60375d1875312cb53218578c91552f183,
0x156509017c8b83e01424162db41126c3d81295c64b070a4b16cf43d5be49948272658a0ca47a7217407551b40077387475fd1b41b70b65f58ff2c8be744d9ee5844245f018c440be947371c7317374471a35f774a91552f0097308df5290073456061ca42028d6de46518379240a25c6c8be81bfae422aadf00003e1bc06f1ba,
0x129352e8df5290073452fd2621bfae494bae000007406f1ba4464521b83ce3006cd1b43d51b2bec7477397215f519a47b49a4454347032c36cd26540fbea22aadf0001bc06f1ba0dd03c1b21b83ce1f13370a545703e418301beba543e322e3ea2383db21f3d110a6a13f06a84026993d75b747e03a0016fa2a70393fe4066c0,
0x12a74066c04202f63ea1597144c85d04c748c72b74a7636071c945746417cb8718360259b0eb47371c73173718578c91552f303ae522aadf00003e1bc2f606f0dd03c0081f18de3370a53001b3bed90a3e72853db26a0040006db45d6cf43d003a725960e658a0cb3d82631b60072fe86b2fb86c1bd6852f7a9b28b65b009730,
0x17360dcaf522aadf1bfae494bae000003e1ba1bc0aa3ce1f106f0a53eb3d03e2bf073f5f118b73571e44142547748a6c925a5bb11922aadf00006f0dd1f12ff0a53d4bef4c75d115948c72b3eb28c74a7636df4666071c922aadf00006f0dd1f159b2ff0a5456bee00c2fd5fa2f95f82ff5fc2fb5f92c89673d110a5b747e6fa,
0x11b20075c714240e265300be11b50c31b90b71b70b63e13806cc43458843340a98758442452582044419a44018b14d0345f47475f073f5237da73972173571e14704447b49947748a52e39a3df90c5bf129420b985bb1190020003d9af83d5afd005a562f7a9b0756e528b65b00973014f52d9155408df52900734543d17c5ed,
0x17477397215f519a47b49a4454347032c36cd26522aadf00033706f0dd0a530140ebf300b2c92102c720f2c520e6923bd03800103bbf103d5302cb53200003e91441840b4062c22c03d4bf208317e8e255d3ef00003e91441840b4063d403bbf12796d444d417b0b44c1b440724f5fc7556c54177417265800a44834b003a9c9,
0x11ba1bc1f106f3ce0a5bf61c960676345746574b72b6df28d48d4c84212f722aadf00030133706f0dd0a5714bf50e759745d1b8beb6da28745646641c2ec6de28e710be24202f603d5309155494192e54536d643d4166c524e40ebf30dcaf559a9b61bfae422aadf00003e30140640b33770c1ba1bc1f106f3ce0a51b2715bf4,
0x15fd1b44834b144d44d70b2db6d52794179e03d09690040000038273ea1595d04c748c72b74a7636071c93d4bf24574643e71522c19902c38e959b0eb5cd4c117d6c01b2bf4710be24202f6714bf540ebf318578c1837924192e503d53091554900752c8df54a48972a74775e0dcaf500973022aadf00003e30140640b33770c,
0x173b74b73774373373b73173772f73307185443b40c0dcaf503d53018753118578c91554932d2a16fb2a63312b23332b36fe2b632f2e04192e50756e557f95a00752c29352e8df54a22aadf1bfae400003e30140640b33770c1ba1bc1f106fbf898d6a83ff17d6c003d53000003e91440641841c4103ea039421bf7755741726,
0x10013eba0503b97f3e71523e314a3df13900585c3d71214112cb41d2ed4152d45cd4c25c94ba5c54ac5c14a35bd4957054a47114c37094ad6597c43dba131ef91f1e991d0a671528b65b0a5bf60097303cfbd61f3b400abaea6f929d405bca48972a48572848172547d72347972047571d47371c47171a74775e74375973f751,
0x10ff3cf6981ef1375c51383df90c8df54a22aadf422bb70001f10a40aa0081e80031463e60ddbfb7ee4162db40a2b570a4b56fe48f48272647671e74075473473e91554003f6a0422bb70008de0a73375ba3e05c60390dbbfa4d45d26ba0001f148f0abbf97636071c974b72b45746548d4cc6df28d7152f6421bf75d1159038,
0x1003bfd2b540bbf16fe48f03a00147671e039bfa73473e03f6a003d530915540422bb70008de0a73374064183d45ba3e05c60dbbfc14a3e29bf5c94ba3dba1348572847d72347972047571d43b17074375973b74b73774373373b5eb7321f3b404714786f929d405a3b03f6a02cb53218753103d530915540336b6a0a67155b5,
0x128b30128d59a4646de4652f7a9b07541357f91094bae01bfae400091443a44644e4524043ce3ea42045706fbfe4c25cc15248972a3e6bfb74775e0dcb4a0dbbfc5c71423e138052582014d0345237da1470445bb11952e39a3d58273df90c14f52d0a6715336b6a28b65b8df54a1e91565d015a0001f10a40aa0084064183eb,
0x148572844f1b948172547d7234471a347371c47171a43b17074775e60375d7437595ff75873f75173b74b5f774a73173772f7335eb73200752c03d53018753118578c91554003f6a08df54a0a6715336b6a073ae322aadf1bfae4422bb70001f10a40aa0ddc008cb1ba9a094bae022aadf0000dd071bff98e1bb0ef1b30eb2ff,
0x10000db1f10a70084064183ea039c01bff07000206fbfe4561c960676374b72b48d4cc7152f6421bf75d11593ebbfd002000038001075413005a5603b97f00973057f91041d2ed4192e53e314a4152d44112cb4072a73d110a3cf10040529e7114c370d4bb5c94ba7094ad7054a46fb4805b747f5b54766f947748972a4531bf,
0x11f10a4003406418c022b56fe48f40bbf25bb1193d5ace3e01425c64b570b2db4173e555bb522c38e91836cc2c92382c12346a83ff47671e73473e48272674075418753118578c00539c67279e28b65b29352e17d6c04202f67144cc5d115948c72b74a762336b6a0abbf948e72c74c76603f6a003d5309155408df54a422bb7,
0x13d656008b55006755497418000618308517f08355d3ef03a001039c0117d6c04202f67144cc5d11593ebbfd1bd685075b2648c72b74a7624581d1608765336b6a1bb85303d53018753118578c91554003f6a08df54a0a67150abbf948e72c74c7660dab4a0ddbff0097303cf72e1bfae422aadf422bb7339b2c94bae0000071,
0x153218753103d5309155408df54a3cf72e1bfae494bae022aadf303ae5422bb7339b2c0000711f10032fc3001b40041b2c030071b90e71b3b871b50ca59745e1b70bd30126058b43e4531bf58742e6cb42f4471a360375c4436a65f774974672a73672073a7234884c347849647c4a47102ed7002bd7042cb41c3f840c3c8410,
0x167279e28b65b0097303cf72e29352e8df54a422bb794bae00000711f10a70034062fc3001b43eac04a273d9a723e1ace3d49f02fe86b2fb6911bd6852f7a9b075b260e174044018b5f073d44419a5f474544c1b45fc75329352e1bb8530abbf948e72c74c7660dab4a0ddbff28b65b00973043b8126c3849405a3b03f6a02cb,
0x17660dab4a0ddbff00973043b8126c3849405a3b03f6a02cb53218753103d5309155408df54a3cf72e94bae022aadf303ae5422bb7339b2c0000711f10a4003406c05b871836021b2c0317d6c04202f67144cc00539c5d11591bd685075b2648c72b74a76203f6a0336b6a0abbf948e72c74c7660dab4a0ddbff03d530915540,
0x1ae5339b2c422bb70000711f10a4003c068cc40e2c317cb8740a2b570249e1836026fe48f5bf1291b29f05bb1193d9a553d58273eac041b50de3012802fd27c5934566d745744f1b95ff7577427284844bb70c2e5418c021bd685075b2644018b5f073d47671e73473e47a721738746336b6a1bb8530a67150abbf948e72c74c,
0x13ebb965814186c541943d8e573071c4724806fa2a7406c0567279e43b81228b65b6c3849405a3b0097303cf72e1bd6852f7a9b075b260e17405f073d44419a5f474544c1b45fc75329352e03f6a0336b6a1bb85303d5301875312cb5329155408df54a0a67150abbf948e72c74c7660dab4a0ddbff94bae022aadf2279f7303,
0x14191bd62600752c14f52d8df54a44018b5f073d44419a5f47451bb8530abbf948e72c74c7660dab4a0ddbff1bfae4339b2c22aadf1f5b2d94bae00001f10020712ff3e21b843cc0700a28f1f02911e828d1e66683816603673e02773d82636d44516cc4385910d75890c31b4c032fe86b2fd6932fb69100539c1b30a430124f,
0x10abbf948e72c74c7662fd6931bd6260e17405f073d0dab4a0ddbff075b2694bae0339b2c1f5b2d22aadf0001f10020713001b23e25803d0c0947f5b610a47371c3d024c7317356c441a5ec17c43cc071b90af5820ad5810a53e3b950dab4a0ddbff22aadf0001f10020710a72ff1b5c08a560040003cf6983d124d0098f06c5,
0x15b610a3d0c0958195c1b5c083e3b952fe86b2fd6932fb6911bd6262f7a9b075b260e17405f073d1bb8530abbf948e72c74c7660dab4a0ddbff22aadf1bfae494bae0339b2c1f5b2d0001f10020710a73001b2c0aa560040003cf6980098ef1b8c0743d41a6c524c00752c14f52d8df54a44018b2fe86b2f7a9b2fb6911bb853,
0x13d535e52403551801e14600514d01714b01614901551434c14f52d8df54a336b6a0abbf948e72c74c7663d110a0001f10db0a75b6406418009c0d71252baaf14901514703951434c52638f008c0b14f52d0008de0023d03e2c0ca560040003cf69800752c0008de0023d03e2008c0b7355ec17c73071c43c41947247f6c424d,
0x17317355ec17c43c4185800a40dab4a0ddbff22aadf422bb70001f10020713011b30a7c0f00617f08318108b55d3ee5613f76a022c6a496e2c600b2c921f2c521c6993d503800103b3d62c19905549742c38e903d5301875312cb53218578c91554003f6a0422bb70008de17c4183db41c410182c0ebfc5c71425bba633e1388,
0x14a360375c5c013174672a3daa734884c21470145cc1525153483e6969004000009c0d4192806d745744f1b95ff7577427284844ba5c814a3e2c0c17d6c04072a73d110a6fb4805b747f00752c03d5301875312cb53218578c91554003f6a08df54a336b6a0abbf948e72c74c76642028d6de46959b0eb4561c960676147371c,
0x15800a491554003f6a053066b14f52d8df54a47671e73473e47a72173874648272674075448c72b74a7621f3b40336b6a0abbf948e72c74c7660dab4a0ddbff1f5b2d22aadf422bb70001f10020713011b3c1022e6a13ee0380012c86cc55c08503ba5d182c0e41126c6cf43f4471a341d2875f77496db45f73a7234531bf47c,
0x13374063d10a5c1247e5b6a2d0a47150a748047371c7318e543c4196c424f6fa2a70dab4a0ddbff1f3b401f5b2d2279f70008de0710aa3373010083eb407c112a74069e06fb47e3d01095b6a2d0093a440a2b53ea1594162db40e2c33ec1626fe48b5d04c770a4b170249a5d24ce0a47150a7c0f47371c7317355ec17c43c418,
0x172a3e314a74775c5c94ba6021bf48572845245e7437575960e75fe1b91b800744e9fb1b70d81b50d71bd6261bb8530abbf948e72c74c7660dab4a0ddbff22aadf1bfae4339b2c1f5b2d94bae00001f10711b23ce0050a743c591c139e040a2b54162db40e2c36fe48b70a4b170249a91554003f6a0422bb70008de47747b483,
0x1740754336b6a1bb8530abbf948e72c74c7660dab4a0ddbff22aadf1bfae4339b2c1f5b2d94bae00001f10711b23ce28a0054065b7c1585c5cd4c25c14a348972a47d72374775c73b7496021bf5f61a345245e44643e5960e658a0cb29352e8df54a0dab4a0ddbff22aadf0001f107128a0050a71b7c141525cd4c23e6be3489,
0x10001f10711b228a0056c45c90a7c161ea66337228e00a3db1312911f428d1f25c14a366b38c47d7233e314a73b7495c94ba5f61a348572844643e74375758a0ca5fe1b91b400744e9fb1b7c141b90d9591c1343d17c5ed73573071c47247f0a67150a5c123d01091bd62629352e8df54a47671e73473e47a721738746482726,
0x1c113ea39c67279e00400028b65b3cf69800752c29352e8df54a1f3b40336b6a0abbf948e72c74c7660dab4a0ddbff1b3c101f5b2d0001f1002071301008c1795c58041a1b50de43c9fb59345644f1b95ff7577427284844ba1b7c141bd6261bb8530abbf948e72c74c7660dab4a0ddbff1bfae422aadf339b2c1f5b2d94bae0,
0x118578c1bb8530a67150a54ce5d31621836cc2c9bd04052476c341043b1705eb73172e71a4706900abbf948e72c74c7660dab4a0ddbff3ce7303ed3a453066b14f52d91554003f6a08df54a22aadf422bb7339b2c1f5b2d94bae00001f10713011b20091463e3c18a2d0a47150a7c165c814a3e2c0c3d110a5b7c156c524e407,
0x15d31623ed3a453066b14f52d8df54a0abbf948e72c74c7660dab4a0ddbff22aadf073ae3422bb70001f10713010093d11b7c1922c6a13f02c600b4192802c55676d745703a00118000644f1b9039b4e2c19902c38e917f5ef5ff75717da6d14a00574272814d03c14903a4844ba5273905c814a1bd62603d5301875312cb532,
0x14c25c14a35be49e48972a47d7237032c374775c73b74940f9e06021bf4162795f61a340a25c45245e6d445144643e6c86e15960e65910d858a0cb91554003f6a044018b5f073d47a72173874644c1b45fc753336b6a43b1705eb73172e71a4706903ce73040724f6c541943d17c5ed73573071c47247f5b610a0a67150a54ce,
0x11bd62603d53018753118578c336b6a1bb8530a67150a54ce5d31621836cc2c9bd04052476c341043b1705eb73172e71a4706900abbf948e72c74c7660dab4a0ddbff3ce7303ed3a453066b14f52d91554003f6a08df54a422bb722aadf339b2c1f5b2d94bae00001f10713011b200914647cc1a90b3e71523db1313d81295cd,
0x14ce5d31621836cc2c9bd04052476c341043b1705eb73172e71a4706900abbf948e72c74c7660dab4a0ddbff3ce7303ed3a4008c1753066b14f52d91554003f6a08df54a1bfae422aadf422bb7339b2c1f5b2d94bae00001f1002071301146c1b00103b3d6039b4e55497417da6d14d02e51e3753db1314112cb5c14a37054a4,
0x15890c55850b75c04a574775c1b80077052ca6021bf1b50ca41126c452ba258b43e6cf43f4471a35f774973a72347cc1a4192e570d4bb4857287437575fe1b944e9fb1b7c1940724f6c541943d17c5ed73573071c47247f5b610a3d0c0c3e3c181bd626075b2644018b5f073d44419a5f4745336b6a1bb8531b3c100a67150a5,
0x13d134d52403551c02751801e514014146c1b0a67150a54ce5d31623ed3a4008c1791554053066b14f52d8df54a47671e73473e47a7217387464827267407541f3b40336b6a0abbf948e72c74c7660dab4a0ddbff2279f71f5b2d0001f1002071301c1cc0e17d86f41d2ed40e26540a25c7114c36cc4386c84293da13048972a,
0x15d31623ed3a41bd62603f6a053066b14f52d03d5309155408df54a336b6a0abbf948e72c74c7660dab4a0ddbff301c1c22aadf422bb7339b2c1f5b2d94bae00001f1002071009c1d8e573071c43c4194728f96c424f6fa2a740687e4162db40e2c340a2b570a4b570249e6fe48f5c71425bf1295bb1193e13883d936e3d535e,
0x118578c91554003f6a00dab4a0ddbff2f7a9b075b26301c1c3ea39c67279e28b65b29352e004000009c1d00752c8df54a94bae022aadf422bb7339b2c1f5b2d0001f10020710a7c1e0010393ed03b3af418c0d4072a75b747f6fb48047371c73173555d08254a0535ec17c17cb8743c4181836025800a41b2c0a0a67150a54ce,
0x17667407545fc7537387465f474573473e5f073d0dab4a075b260ddbff00752c29352e03f6a003d5301875312cb5329155408df54a2279f794bae01f5b2d303ae522aadf422bb70001f1002071c1f9d12fb5f92fd5fa2ffb952c89673e2c0c3d110a5b747f47371c7317355ec17c17cb8743c4181836025800a41b2c0a1bd626,
0x122aadf94bae0422bb71bfae40001f10705d10a60dbc2071c47247e7318e543ca1e6fa2a74069e03d010940a2b54162db40e2c35b6a2d6fe48b70a4b170249a0a47150a7c1e3ea39c43b81267279e6c3849405a3b00400028b65b3cf698009c1d336b6a1f3b400abbf948e72c48272644c1b447a72144419a47671e44018b74c,
0x148c6fe2b6336b6a0ab47a47171a72f7335b50ff3cf6985ba11a3d435951801e14600514d01714901514b01651434a3d01096597c428b65b29352e14f52d8df54a1bfae494bae022aadf339b2c1f5b2d422bb70001f10080050dd06f0a55b740b40fc2183a1ba82b0a471507584b0ab4cd4581d148c72b60876574a762339b2c,
0x16db45d6d74555960e75920e01b80072fe86b2fdbcb1b3bed3012792fb2751b70d81b50d76d444d59044c44c1b45fc755741726483c1247a49b4179e07022c403f6a003d53091554044f1b95ff7584531bf60375d2f7a9b07541343b1705eb73257f7061bd6261bb83a4072a76fb47e47371c7317375be12a3d836951c905476,
0x12fb86c7397211b3bed47b49a301bf37032c303f6a003d5309155404471a35f774a44f1b95ff7584531bf60375d2f7a9b07541343b1705eb73257f7061bd626336b6a1bb83a0ab47a47171a72f7335b50ff3cf6988df54a22aadf94bae0339b2c1f5b2d1bfae4422bb70001f10080dd06f0a53d93d540ec22be33e72853e327e,
0x136914600551c90514d01714b01614901551434a3d010914f52d6597c428b65b29352e2f7a9b07541343b1705eb73257f7061bd626336b6a0ab47a47171a72f7335b50ff3cf6988df54a94bae022aadf339b2c1f5b2d1bfae40001f10080050dd06f0a55b7c23bec1b90c51b50c358843344419a6cc2645f47472fe86b2fdbcb,
0x139c67279e28b65b29352e00400000752c8df54a94bae0339b2c073ae322aadf1f5b2d1bfae4422bb70001f10020080a6c2522e6a13ee2c86cc55c08591554003f6a0422bb70008de3e3418039183c242646cdbe12fe9d130125c2fd2592fb2586c842544018b5f073f73571e47748b6ff2b540bc2140ec223d435951801e3d8,
0x13e2c0c3d110a5b7c231bb83a0a4715336b6a06e0022f7a9b0ab47a07541348972a4531bf48572844f1b947d7234471a343f18347171a43b17074775e60375d7437595ff75873b74b5f774a5ef73a72f7335eb7320dcb4a0dbc2003d5301875312cb53218578c91554003f6a0071c1f57f7061bd6265b50ff3cf6985d015a3ea,
0x15153483e2c0c071c1f00400000752c8df54a0a6c2522aadf94bae0073ae3422bb71bfae40001f10020083d0c2686b2fdbcb2fb86c2ff86a1b3bed3d2901301bf53d4b987152f64213fe56509017cc0e183c2403800103ba5d4112cb7054a25c013141d2ed4192e53daa737114c170d4b91470145cc1525c814a5153483e6969,
0x182b06e00207584b43d17c4581d144c1b444419a44018b5ed7356087655fc7535f47455f073d0dab4a0dd73773071c47247f5b610a3d0c260a6c2591554003f6a08df54a071c1f94bae022aadf073ae3422bb71bfae40001f1002008c2788f1ba82b06e00207584b4581d16087650dab4a0dd7597427284844ba1470145c814a,
0x1c280ab5d83ed3a43ce730008c27071c1f1bd62603f6a053066b14f52d8df54a22aadf339b2c422bb71f5b2d94bae00001f1002c290f759c46c1ba82b06e00207584b4581d160876522aadf94bae0073ae3422bb71bfae40000703ec0dbc2824f4069e06c541740a25c40e2654162795800a93008c16d444d6cc4346c84251ba,
0x16a03d13476597c428b65b00973029352e8df54a43d17c5ed7364857287437591bb83a40a25c6c8be80a4c00336b6a0ab47a47171a72f7335b50ff3cf72e002c295f018c1b70b61b90b75844241bfae422aadf339b2c422bb71f5b2d94bae00001f10dd06f301441445c2abd60756e51bb83a47171a0a4c0072f7330dcb4a0db,
0x144f1b95ff7581bb83a6cc26640ebf36de28e4202f6714bf50a4c00336b6a0ab47a47171a72f7335b50ff3cf72e002c291bfae4339b2c22aadf422bb71f5b2d94bae00001f10dd06f301441c2b4b95c814a70cbf83e2bf040724f3ea1596c54175d04c75800a448c72b1b200774a7631b50c36078ff5884335f419b1bd62603f,
0x1714bf56c8be81bd62667279e28b65b00973029352e8df54a336b6a1bb83a0a4c000ab47a47171a72f7335b50ff3cf72e002c2922aadf1bfae4339b2c1f5b2d94bae00001f10dd06f301c2c2806d7455418beb5920de4564661b400759a9b61b30c2589435445c2a1b90b71b70b65844241bd62603f6a003d5309155408df54a,
0x154a00973057f7061bd6265b50ff3cf72e002c2994bae01bfae4339b2c073ae322aadf1f5b2d422bb70001f10700ddc2d1b45fc75544da5374172644419a4834b05f47475c71427397213e1ace47b49900539c5bf1293eb8273d9a723d41194564665ba48a59a9b647671e1b30b473473f5854265f118b441c2b6de28e4202f6,
0x1b4a0ddc2d0097303cf72e002c2922aadf94bae0073ae3422bb71bfae40001f1070c2e28b6de4653eb827456bee3d4bef2fe86b2fdbcb2fb86c59a9b61b3bed301c2c1bb83a0a4c00336b6a06e0022f7a9b0ab47a0754134531bf44f1b94471a347171a43b17060375d5ff7585f774a72f7335eb73203f6a003d5309155408df,
0x11f1c2f00048f0abc31b170aab4033377b33177a32f77932d77870a4b11f26d14827267407541f5b2d1f1c2f0000db0a5c30a723d81293d41195be4995ba48a47a72147671e73874673473e0dab4a0a4c060ddbff070c2e28b65b0097303cf72e002c2929352e8df54a0001f1c2f8581ba82b06e00207584b4581d16087650da,
0x1c334385890c36cd2631b49f03d9a553d582744018b44419a5f474500973043b8126c3849405a3b2cb53203f6a018753103d5309155408df5290073453cf72e2fe86b2f7a9b2fb6912fd6931bd6850e17405f073d0dab4a0ddbff075b2694bae022aadf303ae5422bb70000711ba0033001b23ebc321655d34d41f2ba0422bb7,
0x144c1b45fc75343b8126c3849405a3b2cb53203f6a018753103d5309155402fe86b2f7a9b2fb6912fd6931bd6850e17405f073d0dab4a0ddbff075b2652403514600514d04714904514b04652f39b3ebc3267279e28b65b00973029352e14f52d8df5290073453cf72e94bae022aadf303ae5422bb70000711ba0033001b23d4,
0x1c322fe86b2fd6932fb6911bd6852f7a9b075b260e17405f073d44419a5f474544c1b45fc7530dab4a0ddbff67279e28b65b00973029352e8df5290073453cf72e1bfae494bae022aadf0000711ba0033001b2c341e829000a66036728f1f03d82636683816cc4383e0a2a5890c328d1e01b49f065d91944018b44419a5f4745,
0x10ddbff2279f736bae11f1c2f1f5b2d22aadf422bb794bae0303ae50000711ba00370b300337c365b62c92283352da3e1ace00539c2ff28b3eb82767279e28b65b00973029352e18578c91554003f6a08df5290073453cf72e2279f736bae11f1c2f422bb70001ba00370b6df69f3d5c35a273e1ace3d9a723d4c3300539c3eb,
0x152d18578c3d13476597c428b65b00973029352e5b580d43b8126c3849405a3b2cb53218753103d5306de46959b0eb4561c960676154a05355d0822c156217cb871836021bd685075b2691554003f6a08df5290073453cf72e6fb48047371c7317355ec17c43c4185800a41b2c340a67150abc3148e72c74c7660a5c300dab4a,
0x13352c240e2c31460053d93673d736070249e14d5616611e865f1e55bf12629000a1ea71728f1f014b0371490361ef1181ed1176683815243805ba48f3e09a76ff2b528d1e040bbf265d9193d5c352c322669e3e64193ed03800122917903b3af4072a71e991d4714784162db6f929d47671e73473e47a7217387461f3b4014f,
0x10073453cf72e0000db00370b335c395b7337c361bd685075b261f3b400abc3148e72c74c7660dab4a915540229c3703f6a08df5290073453cf72e0ddbff36dae2422bb794bae00000711ba00370b300c38a8240a9a51f3b400a67150abc3148e72c74c7660a5c300dab4a0000dc03e229c375b62c92192ff28b6963cd3eb845,
0x11261ed1177152f55be49e5ba48f3eb8457032c26ff2b41460053d93673d73603d535714d5616611e865f1e565d1e229000a28f1f028d1ef14b0371490366683815243803e02da47671e73473e47a72173874648c72b74a7621f3b400a67150abc3148e72c74c7660a5c3014f52d3d13476597c428b65b00973029352e8df529,
0x138952703914600514d56129000a28f1f066838128b65b28d1e065d91929352e00973014903614b03752438014f52d8df5290073453cf72e2279f736bae11f1c2f22aadf422bb70000711ba00370b3373d43e11edc3b6111b2b5b1b96171bd685075b26339b2c94bae01f5b2d0000711ba3013371e9c3a1561e8a045d04cc1eb,
0x147371c60375c5f77494436a66c825d73173574672a73a72373672040a2b55ec17c4884c247c4a34784956fe48f43cb8b5cc1505c012f5bc11f5bb11747671e73473e4581d16087650a67150abc3148e72c74c7660a5c3003d53018578c91554003f6a0300c38335c390dab4a0ddbff3eb8453d736065f1e53d13476597c43e3,
0x17660dab4a0ddbff00973003f6a08df5290073453cf72e2279f71f5b2d422bb70000710033013374173d440f03b6ffc3da041eb1260001f21e83d81ec5bfc3c83403a001418bf20393bd2c32352c120541d28741126c1816a86932106a923868f2074072a76db45f6cf43f40d2602c85b66fb4804531bf4471a36cb42f2ff25a,
0x174c7660a5c3028b65b29352e03d53018578c91554003f6a0335c390dab4a0ddbff4162db1e9c3a300c3828d1e065d9190097308df5290073453cf72e22aadf1f1c2f1f5b2d2279f736bae1422bb70000711ba00370b3373d43e1c3e8e573071c43c4194728f96c424f6fa2a7406b0b40a2b50a5c301f3b400abc3148e72c74c,
0x14173d403b55b1ebc3f7495f61a373a72344643f47c4a36ce26c5c012e4108b81ea71717d05f1ef11854f3bf5ba48f40b2b66ffc3d18306d5523d103a0010393cd6972192c85b62ff2636cc26640e2c370249e5bfc3c1edc3b3d93676611e829000a28f1f066838147671e73473e47a7217387461f3b400a67150abc3148e72c,
0x11171f1c2f1f5b2d0001f21e81ea5bbc4008555d3ef182b5241928017d05f6d745754f3bf44f1b940b2b65ff7576ffc3d74272840e2c34844ba70249e5c81475bf12647a7217387460a67150abc3148e72c74c7660a5c300dab4a0ddbff18753118578c91554003f6a08df5290073453cf72e22aadf422bb7000071003301337,
0x1c401ebc3f17f07e55a3ea03a0010393e669f2282c85b62ff2773e1c3e47671e73473e1f3b400a67150abc3148e72c74c7660a5c3003d53018753118578c91554003f6a08df5290073453cf72e335c390dab4a0ddbff6d427a4162db1e9c3a300c382279f736bae11f1c2f422bb70000711ba00370b3373d4c417171ef1181ed,
0x1407c431bf60375c45245f74672a6da2874884c241c3f85cc15056008c1eca041828e05be49e5533cf7032c347a7217387461f3b400a67150abc3148e72c74c7660a5c300dab4a0ddbff18753118578c91554003f6a022aadf422bb70000718de3013371e83d803b17e1ea40ec428e05533cf18381f40fc3d40a2b56fe48f5bb,
0x174c7660a5c3067279e28b65b00973029352e03d53018753118578c91554003f6a08df5290073453cf72e300c38335c390dab4a0ddbff2279f736bae11f1c2f422bb70000711ba00370b337c448e573071c43c4194728f96c424f6fa2a70a5c301f3b400abc3148e72c74c7660dab4a0ddbff2279f71f5b2d0000713013376ff,
0x10dab4a0ddbff94bae01f5b2d339b2c1f1c2f0000711ba00370bc451265be49e1eac427032c340f3d155306d182b5217d05354b3af407c4317f07e6fe2b655a3ea40a3c003a0010393e669721969f2286922112c85b62ff2773e1ace00539c3eb8273d9a723d4c411e9c3a6d427a4162db47a7217387460a67150abc3148e72c,
0x14b50a67150abc3148e72c74c7660a5c304827267407540dab4a0ddbff94bae01f5b2d339b2c1f1c2f0000711ba70a33630133432ec4660f1b2b5b1b96171e8c401eb13f5ba48f5c68246ff2b3332719337c44335c39300c383312d832f2d71bd685075b2647671e73473e1f3b4032db430a67150abc3148e72c74c7660a5c30,
0x1003336c496101b2b5b1b961794bae01f5b2d339b2c0001bc1ba3013351e9c4860d1b2b5b1b96171e86e81bd685075b261f3b400abc3148e72c74c7660dab4a0ddbff339b2c94bae01f5b2d1f1c2f0000711ba1ea30132fc4760e1b2b5b1b96171e87171efb663307191bd685075b261f3b4032db433332d91eb13f1ed1405c6,
0x16fe48f1ee7175bbc401e9c48334c4632fc473005b71bd685075b2647671e73473e47a7217387461f3b4028b65b00973029352e915540229c3703f6a08df5290073453cf72e1eb13f1ed1405c64b570bc450a67150abc3148e72c74c7660a5c304827267407540dab4a0ddbff1f1c2f1f5b2d36dae2422bb794bae00000711ba,
0x15c64b54827267407544172dc70bc454714786f929d336c490a67150abc3148e72c74c7660a5c300dab4a0ddbff5b580d43b8126c3849405a3b2cb53203f6a018753103d5309155408df5290073453cf72e22aadf1bfae494bae01f5b2d339b2c1f1c2f422bb7303ae50000711ba003301c4a2c23d9a7270249e3d42b45bf128,
0x175759b0eb5fb74f74672a74272840e2c31b200773e7254884c24844ba70249e407c4340a2b51b70d81b50d71b961a48091f5cc1515c81495bf1286fe48f5904511ee7175bbc406d52791e9c3a1bd685075b2647671e73473e47a72173874644c1b45fc7534561c96067611f3b4028b65b00973029352e18578c1eb13f1ed140,
0x14827267407541f3b400a67150abc3148e72c74c7660a5c300dab4a0ddbff1f1c2f1f5b2d22aadf303ae5422bb794bae00000711ba003c4b00618108b17f0835613f855d3ef03a9c93d9a723d4bf22c19902c38e91836c141d28741928017d6c04152726db45f6d745742028d6d34484531bf44f1b96de46944b1af60375c5ff,
0x171c03800173173503b3e85ec17c2c156255d08255a07d43c41817cb871836025800a41b2c34301c4a4714784172dc6f929d336c491ed1401eb13f5c64b570bc455b580d43b8126c3849405a3b2cb53218753103d53003f6a091554029352e28b65b8df5290097300073453cf72e1bd685075b2647671e73473e47a721738746,
0x11282f7a9b47a7217387460a67150abc3148e72c74c7660a5c300dab4a06faf50ddbff1bd685075b26003c4b03f6c318753191554d22aadf1bfae494bae0303ae5422bb70000711ba33730040b1efc4cbf22c32163d5a726963cd3d88cc40e2c370249e40a2b55bf1286fe48f1ee7175bbc404072a71e991d6fb4804193ed473,
0x16fa2a747371c40686f7317353d0c0c17cb871836025ec17c3e327e8df5471b200743c6e02fe00c1b70e62fb2821b50de2f927b1b90d32fd26e59745e6db45f5934566d745758f4476d34484531bf44f1b944b1af60375c5ff7575fb74f74672a74272873e72540e2c34884c24844ba4804ac70249e5cc1515c81495c41375bf,
0x12fb25e4531bf4471a358742e6cb42f60375c5f77494436a674672a73a7237367204884c247c4a34784951b96195cc1505c012f5bc11f1bd6852f7a9b075b264561c96067614581d16087650a67150abc3148e72c74c7660a5c300dab4a0ddbff003c4b303ae51bfae422aadf94bae01f5b2d339b2c0000711ba3001edc4d480,
0x12279f70001ba1843348de2fe2c8c51616339b2c1f5b2d94bae00000713013371ed1b7c506a0422bb70008de03fc4f6c3422bb700018603fc4e7a014d04714b04652a39852f39f0080003ea28b00590a14f52d00752c6de4693db26a3e72858df54759b0eb2fe00c1b20072fd2831b50ca2f92676db45f58b43e6cf43f1b70bd,
0x1c5b719339b2c00032e33633232c334330c5a0071bfae40001ba1b61b81bc1b41b2c5900c303ae50003002f62fa2f82fe2fcc5818322aadf0005ee43fc578e52279f700043d0db407731c5617c22aadf0005ec43dc55853339b2c0000710aa1bbc5468594bae00000741bdc53002073ae300007007406ec525b61f1c2f36bae1,
0x10001f21bbc648c194bae00000743001bbc635b736dae20001f21bc228914300336c626e81f1c2f1f5b2d0001f21e81ea32fc617171f5b2d1f1c2f0001ec1e81f21ea1eec608fb36dae20009141f21bc3365f64116cec5f1b922aadf00044f5fec5e17022aadf0005ea43bc5d1bf22aadf000453602c5c1a322aadf0004475f6,
0x194bae00000742f7c6da1094bae022aadf0000700dc0741bac6c8241f1c2f1f5b2d0000db1f20a75c6333c6b1d122aadf000609458c6a1c922aadf000607456c69619339b2c1f5b2d94bae00001ed1b9c68617339b2c1f5b2d94bae00001e91b9c6784b1bfae4422bb7000075459c666e522aadf0001bc1ba075c65b381f1c2f,
0x11bc2f606f4701ba3ce0aa03c0ddc76bb81f1c2f0004700dd0aa0a4c75ba01f1c2f0001f20abc74b711f1c2f0001f21bdc73b681f1c2f0001f20aa0a51e80dd334336c72b5a1f1c2f0001f20dd06f0a51b9c71b511f1c2f00018432e1ef0aa1820db18617c334039c70b501f1c2f0001f25b5c6fb431f1c2f0000aa32dc6ea9b,
0x147a7217387464827267407540a67150abc3148e72c74c7660a5c300dab4a0ddbff003c4b03d5302cb53203fc4e18753191554d0000711ba3373001ebc782b540bc4c6fe48f1eec605bbc4047671e73473e1f3b400a67150abc3148e72c74c7660a5c300dab4a0ddbff1edc4d0000711ba3373001e81eac77be51f1c2f00003e,
0x12a72fec586fb4802fd27c2fb2682f925047371c6d74576cf43f6c742073173544fc5e447c5b43fc575ecc555ff7575f77495ef7392c156254a05343c4187427284162db73a72340e2c373271d17cb871836025800a44844ba70a4b547c4a370249e4744861b2b905c81475c713f5c012e5bf1265b810f1bdc532f7c6d075b26,
0x171c17cb871836025800a47144cc47247f1b2b5b1b9c675d11565b61051e8c771ebc781bdc53075b2648c72b74a7620a67150abc3148e72c74c7660a5c300dab4a0ddbff03d53003fc4e18753191554d0000711ba337300c7900b2c72182c92082c52272c32266963cd68f3ae69e3e60380013d0c0c03b3af3e327e8df547407,
0x1c3148e72c74c76603d53018578c03fc4e1875310000db91432e40b4066fa17c1821ef4183d1c7c3f06a022e03a0012c8c51039c703352e30abc3148e72c74c76603d53018578c03fc4e1875310000db1ba91432e17c1821ef41870c8de2fe3e3c7bc0c3d124d3e327e0000026c46d68de2ffc7a6c0407c5643c4184202f6730,
0x13e2c0c2ffc7a8df52900734b3d1c7c70d2e44192806d745744fc5e5ff7577427284844ba5c8149003c4b91554d32fc4740a2b56fb2a66c524e407c436fe48f5bbc401e9c3a1f3b4047671e73473e0a67150abc3148e72c74c7660a5c300dab4a0ddbff300c790000711ba3371ea17c1821efc7d001039c7003b8b93352a50ab,
0x1c7f26c4103d66cf43f03a001447c5b039bd75f77494162db73a72370a4b547c4a35c71405c012f1ecc601efc7d55497448272674075403d53018578c03fc4e18753191554d40a2b56fe48f5bbc401e9c3a300c791f3b4047671e73473e0a67150abc3148e72c74c7660a5c300dab4a0ddbff0000711ba3371ea17c182c7ec7b,
0x1419c7f40a2b503fc4e18753103d53091554d407c436fe48f5bbc401e9c3a1f3b4047671e73473e0a67150abc3148e72c74c7660a5c30300c79456c696067610dab4a0ddbff0000711ba3371ea44fc807575fec5e74272844e4574844bb6d628070c2e50a67150abc3148e72c74c7660a5c300dab4a0ddbff000071337301419,
0x1456c696067611f3b400a67150abc3148e72c74c7660a5c300dab4a0ddbff03d53003fc4e18753191554d1e9c3a419c7f300c790000711ba3371eac810a558041a1b4c5943cb8b1b9c681ecc601ef1495c94ba4857281b70df7437575924585fec5e1bdc53075b266d727f6c524e1b30eb59a4696df28d4216c017cc7e183792,
0x1721738746482726740754456c696067610a67150abc3148e72c74c7660a5c300dab4a0ddbff0000711ba337c8272a4884c274775c5cc151602c5c1eec6045245e1edc505960e61b6c591b90e01b50de59345644fc801b30eb59a4696df28d4216c017cc7e183792407c4340a2b56fe48f5bbc401bdc53075b2647671e73473e,
0x14072a717f6bf6fb48041126c40925547371c6cf43f6c7420731735447c5b43fc5742028d5ecc555f77495ef7396de46943c4184162db73a72340e2c373271d59b0eb5800a470a4b547c4a370249e4744861b2b905c713f5c012e5bf1265b810f1eac81419c7f300c7918578c03fc4e18753103d53091554d1bdc53075b2647a,
0x17283312d873a72359b0eb5800a44844ba70a4b5333c6b47c4a370249e1b2b9032f76b5c81475c713f5c012e5bf1261bdc53075b2647a721738746482726740754456c696067611f3b4032dc6e0a67150abc3148e72c74c7660a5c300dab4a0ddbff003c4b337c820000711ba1ebc833ef55c08503a00118286d0398ea17d6c0,
0x16db45f453c5c60375c74672a3daa734884c31470147102eb5153483e6969004000009af93e2c0c41928042028d3d12a5300c626fb48018578c229c372cb53218753103d530411c5f47371c6d745703fc4f91554014f52d00752c6cf43f73173544fc5e3d82c28df54b447c5b5ecc555ff757334c5a5f77496de46943c418742,
0x11ea1e85ccc86014146a73515348004000009afe00752c14f52d0000028de3d03d53dac8501e51935e14600500800014d5f11495e914b5ee0058a22c922e6a13f003a0010393fe56509000752c14f52d3e2c0c03d53018578c03fc4f9155400000028de3d03d542141817dc8409017cc0e5643fe183c2403800103ba5d41d287,
0x12b43d12a58df54b334c5a3332b33312b26fe48f32fc615bbc401e91056fb4805b747f47371c7317355ecc556de46943c41859b0eb5800a41bdc53075b2647671e73473e456c696067611f3b4032dc6e0a67150abc3148e72c74c7660a5c300dab4a0ddbff003c4b337c821ebc830000711ba1b3c87c601ef1511ed1500001f2,
0x1c3148e72c74c7660a5c300dab4a0ddbff0000711bac8800103b3ef039c2455c085182c0e41d2876db45f453c5c60375c74672a4884c25ccc86411c5f6cf43f447c5b5f774973a72347c4a47042c93dac8517dc844192806d745744fc5e5ff75774272842028d4844bb300c6270c2e3229c3703d5303e2c0c03fc4f9155403d4,
0x10757dd071c890001bbc8ac541bac880abc3148e72c74c7660dab4a0ddbff000071c89c601ef1491ed12f5c94ba5c14a348572847d72374375773b7495fec5e5f6c5b44e45644643e5920de58a0ca1b4c591b90e71b70e659745e453c5c60375c74672a4884c25ccc861e9be61b3c871ebc831bdc53075b261f3b400a67150ab,
0x1c6a40429d47171a6087676f8aea72f7330dcb4a0db76674d72c48fc313365cd03fba90aab4033377b33177a32f77932d7781bbc8a071c890001f3c8b40e57e0a16c22473ce98640429d47171a43bc5d6f8aea72f7335eb7320dcb4a0db76674d72c48fc313365cd0aab4033377b33177a32f77932d77806ec52300c631f2c64,
0x1c763cfbd603d53003fc4f9155400abc8c06ec911bbc8a0dcc921bdc8d2f7c90075c8f071c890004708dec93c6c071c891bbc8a075c8f0000dcc92c52071c89075c8f00006ec91c6d075c8f0002f7c90c651bbc8a1bdc8d000075c8fc6f1f3c8b0005b5c8ec731f3c8b0001bdc8dc741f3c8b0000abc8cbca06ec52075c66458,
0x171a72fc95470c96000c97c750abc8c0dcc920a5c94000470c967330dcc9200072fc95c6960676345746474b72b59b0eb48d4c71b2b5b5d11561e8c7233754d914531186c4e03ebd63ce34533554b0065298dec931b9c714714730dcc9206ec911bbc8a1bdc8d0abc8c1f3c8b075c8f071c895b5c8e0000a5c94]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem refuted : ¬ FormulaSat F :=
  checkW_sound F kk 12 pw (by decide +kernel)

theorem tab : ∀ r < 16, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 4 => r.testBit i) = r := by decide +kernel

theorem lower (t : ℕ) (h : PEqualNP.MetaComplexity.HasCircuitSize 4 (fun x : Fin 4 → Bool => (60072 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 6 ≤ t := by
  by_contra hlt
  obtain ⟨D, hD, hs, hr⟩ := h
  have hv := valid_ofCirc 4 5 gg (· ∈ rows) D hD (by have h0 : D.gates.length ≤ t := hs; omega) (fun r hm => by
    have h16 : r < 16 := by clear hD hs hr hlt; revert r; decide
    show D.eval (List.ofFn fun i : Fin 4 => r.testBit i) = _
    refine (hr _).trans ?_
    show (60072 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex fun i : Fin 4 => r.testBit i) = (60072 : ℕ).testBit r
    rw [tab r h16])
  obtain ⟨M, hM, hnf, hlx⟩ := exists_nf2 ⟨_, hv⟩
  exact refuted ⟨val 4 5 M, enc2_sat (by decide) hM hnf hlx⟩

end PEqualNP.Outside.V_meta_70832__k7_aux.Core


namespace PEqualNP.Outside.V_meta_70832__k7_aux

def target (x : Fin 5 → Bool) : Bool := (4008372936 : ℕ).testBit (tableIndex x)

def net : Circuit := ⟨[⟨.or,[1,3]⟩, ⟨.or,[5,4]⟩, ⟨.and,[0,6]⟩, ⟨.and,[3,4]⟩,
  ⟨.or,[2,8]⟩, ⟨.and,[1,9]⟩, ⟨.or,[7,10]⟩],11⟩

theorem upper : HasCircuitSize 5 target 7 := by
  refine ⟨net, ?_, by decide, ?_⟩
  · intro g hg
    simp only [net, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel

def order : Fin 5 → Fin 5 := ![0,1,4,2,3]
def reordered (x : Fin 5 → Bool) : Bool := target (x ∘ order)

theorem lower (h : HasCircuitSize 5 target 6) : False := by
  have h5 : HasCircuitSize 5 reordered 6 := PermInputs.relabel_size order target 6 h
  have h4 := gate_elim 4 reordered false 5
    ⟨fun i => decide (i.val = 1), by decide +kernel⟩
    ⟨fun _ => false, fun _ => true, by decide +kernel⟩ h5
  have eqn : (fun y => reordered (Fin.snoc y false)) = Core.fn := by
    exact funext (by decide +kernel)
  rw [eqn] at h4
  have bad := Core.lower 5 h4
  omega

end PEqualNP.Outside.V_meta_70832__k7_aux

open PEqualNP.Outside.V_meta_70832__k7_aux

theorem PEqualNP.Outside.V_meta_70832__k7 : PEqualNP.MetaComplexity.HasCircuitSize 5 (fun x : Fin 5 → Bool => (4008372936 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 (fun x : Fin 5 → Bool => (4008372936 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t := by
  refine ⟨upper, ?_⟩
  intro t ht
  by_contra! hlt
  obtain ⟨C, hf, hs, he⟩ := ht
  exact lower ⟨C, hf, le_trans hs (by omega), he⟩
