import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

/- Gate elimination, input relabeling and table search adapted from odinfree, open-goat/pequalnp-proofs PR 73804. Apache License 2.0. -/

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.V_meta_94044__k8_aux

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

end PEqualNP.Outside.V_meta_94044__k8_aux

namespace PEqualNP.Outside.V_meta_94044__k8_aux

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

end PEqualNP.Outside.V_meta_94044__k8_aux

namespace PEqualNP.Outside.V_meta_94044__k8_aux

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

end PEqualNP.Outside.V_meta_94044__k8_aux

namespace PEqualNP.Outside.V_meta_94044__k8_aux.PermInputs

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

end PEqualNP.Outside.V_meta_94044__k8_aux.PermInputs

namespace PEqualNP.Outside.V_meta_94044__k8_aux.TableSearch

open PEqualNP.CircuitLowerBounds

def gt (M : ℕ) : GateOp → List ℕ → ℕ
  | GateOp.and, [] => M
  | GateOp.and, [a] => a
  | GateOp.and, a :: b :: _ => a &&& b
  | GateOp.or, [] => 0
  | GateOp.or, [a] => a
  | GateOp.or, a :: b :: _ => a ||| b
  | GateOp.not, [] => M
  | GateOp.not, a :: _ => M ^^^ a
  | _, _ => 0

def tstep (M : ℕ) (T : List ℕ) (g : Gate) : List ℕ :=
  T ++ [gt M g.op (g.inputs.map fun i => T.getD i 0)]

def tabs (M : ℕ) (T0 : List ℕ) (gs : List Gate) : List ℕ :=
  gs.foldl (tstep M) T0

def GOk (g : Gate) : Prop :=
  (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2

theorem gt_testBit (M p : ℕ) (hM : M.testBit p = true) (op : GateOp)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (l : List ℕ)
    (hl : l.length ≤ 2) :
    (gt M op l).testBit p = op.eval (l.map fun t => t.testBit p) := by
  match l, hl with
  | [], _ => rcases hop with h | h | h <;> subst h <;> simp [gt, GateOp.eval, hM]
  | [a], _ => rcases hop with h | h | h <;> subst h <;> simp [gt, GateOp.eval, Nat.testBit_xor, hM]
  | [a, b], _ =>
    rcases hop with h | h | h <;> subst h <;>
      simp [gt, GateOp.eval, Nat.testBit_xor, Nat.testBit_land, Nat.testBit_lor, hM]

theorem getD_map_testBit (T : List ℕ) (p i : ℕ) :
    (T.map fun t => t.testBit p).getD i false = (T.getD i 0).testBit p := by
  rw [show false = (0 : ℕ).testBit p by simp, List.getD_map]

theorem wires_tabs (M p : ℕ) (hM : M.testBit p = true) :
    ∀ (gs : List Gate) (T0 : List ℕ), (∀ g ∈ gs, GOk g) →
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
          (T0.map fun t => t.testBit p)
        = (tabs M T0 gs).map fun t => t.testBit p := by
  intro gs
  induction gs with
  | nil => intro T0 _; rfl
  | cons g gs ih =>
    intro T0 hok
    have hg := hok g (by simp)
    have e : (T0.map fun t => t.testBit p) ++
        [g.op.eval (g.inputs.map fun i => (T0.map fun t => t.testBit p).getD i false)]
        = (tstep M T0 g).map fun t => t.testBit p := by
      simp only [tstep, List.map_append, List.map_cons, List.map_nil]
      congr 2
      rw [gt_testBit M p hM g.op hg.1 _ (by simpa using hg.2), List.map_map]
      congr 1
      apply List.map_congr_left
      intro i _
      exact getD_map_testBit T0 p i
    simp only [List.foldl_cons]
    rw [e]
    exact ih _ (fun g' hg' => hok g' (by simp [hg']))

def cands (M : ℕ) (S : List ℕ) : List ℕ :=
  M :: 0 :: ((0 :: S).map (fun a => M ^^^ a) ++ (0 :: S) ++
    ((0 :: S).flatMap fun a => (0 :: S).map fun b => a &&& b) ++
    ((0 :: S).flatMap fun a => (0 :: S).map fun b => a ||| b))

def nub : List ℕ → List ℕ
  | [] => []
  | a :: l => if (nub l).contains a then nub l else a :: nub l

theorem mem_nub (x : ℕ) : ∀ l : List ℕ, x ∈ nub l ↔ x ∈ l := by
  intro l
  induction l with
  | nil => simp [nub]
  | cons a l ih =>
    simp only [nub]
    split
    · rename_i h
      simp only [List.contains_iff_mem] at h
      rw [ih, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl | h') <;> [exact (ih.1 h); exact h']
    · simp [ih]

def next (M : ℕ) (S : List ℕ) : List ℕ :=
  nub ((cands M S).filter fun t => !(S.contains t))

def reach (M : ℕ) (good : ℕ → Bool) : ℕ → List ℕ → Bool
  | 0, S => (0 :: S).any good
  | k + 1, S => (0 :: S).any good || (next M S).any fun t => reach M good k (S ++ [t])

theorem cands_mono (M : ℕ) (S S' : List ℕ) (h : ∀ x, x ∈ S → x ∈ S') (t : ℕ)
    (ht : t ∈ cands M S) : t ∈ cands M S' := by
  have h0 : ∀ x, x ∈ (0 :: S) → x ∈ (0 :: S') := by
    intro x hx
    rcases List.mem_cons.1 hx with hx | hx
    · simp [hx]
    · exact List.mem_cons_of_mem _ (h x hx)
  simp only [cands, List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap] at ht
  simp only [cands, List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap]
  rcases ht with ht | ht | ((⟨a, ha, e⟩ | ht) | ⟨a, ha, b, hb, e⟩) | ⟨a, ha, b, hb, e⟩
  · exact Or.inl ht
  · exact Or.inr (Or.inl ht)
  · refine Or.inr (Or.inr (Or.inl (Or.inl (Or.inl ⟨a, ?_, e⟩))))
    have := h0 a (by simpa using ha); simpa using this
  · refine Or.inr (Or.inr (Or.inl (Or.inl (Or.inr ?_))))
    have := h0 t (by simpa using ht); simpa using this
  · refine Or.inr (Or.inr (Or.inl (Or.inr ⟨a, ?_, b, ?_, e⟩)))
    · have := h0 a (by simpa using ha); simpa using this
    · have := h0 b (by simpa using hb); simpa using this
  · refine Or.inr (Or.inr (Or.inr ⟨a, ?_, b, ?_, e⟩))
    · have := h0 a (by simpa using ha); simpa using this
    · have := h0 b (by simpa using hb); simpa using this

theorem mem_next (M : ℕ) (S : List ℕ) (t : ℕ) : t ∈ next M S ↔ t ∈ cands M S ∧ t ∉ S := by
  simp [next, mem_nub]

theorem any_congr_mem (l l' : List ℕ) (f f' : ℕ → Bool) (hl : ∀ x, x ∈ l ↔ x ∈ l')
    (hf : ∀ x, f x = f' x) : l.any f = l'.any f' := by
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨x, hx, e⟩; exact ⟨x, (hl x).1 hx, by rw [← hf]; exact e⟩
  · rintro ⟨x, hx, e⟩; exact ⟨x, (hl x).2 hx, by rw [hf]; exact e⟩

theorem reach_congr (M : ℕ) (good : ℕ → Bool) : ∀ (k : ℕ) (S S' : List ℕ),
    (∀ x, x ∈ S ↔ x ∈ S') → reach M good k S = reach M good k S' := by
  intro k
  induction k with
  | zero =>
    intro S S' h
    simp only [reach]
    exact any_congr_mem _ _ _ _ (by intro x; simp [h]) (fun _ => rfl)
  | succ k ih =>
    intro S S' h
    simp only [reach]
    congr 1
    · exact any_congr_mem _ _ _ _ (by intro x; simp [h]) (fun _ => rfl)
    · apply any_congr_mem
      · intro x
        rw [mem_next, mem_next]
        exact ⟨fun ⟨a, b⟩ => ⟨cands_mono M S S' (fun y => (h y).1) x a, by rwa [← h]⟩,
          fun ⟨a, b⟩ => ⟨cands_mono M S' S (fun y => (h y).2) x a, by rwa [h]⟩⟩
      · intro t
        exact ih _ _ (by intro x; simp [h])

theorem reach_of_zero (M : ℕ) (good : ℕ → Bool) (S : List ℕ) (h : reach M good 0 S = true) :
    ∀ k, reach M good k S = true := by
  intro k
  cases k with
  | zero => exact h
  | succ k => simp only [reach] at h ⊢; simp [h]

theorem reach_succ (M : ℕ) (good : ℕ → Bool) (k : ℕ) (S : List ℕ) :
    reach M good (k + 1) S
      = ((0 :: S).any good || (next M S).any fun t => reach M good k (S ++ [t])) := rfl

theorem reach_mono (M : ℕ) (good : ℕ → Bool) : ∀ (k : ℕ) (S : List ℕ),
    reach M good k S = true → reach M good (k + 1) S = true := by
  intro k
  induction k with
  | zero => intro S h; exact reach_of_zero M good S h 1
  | succ k ih =>
    intro S h
    rw [reach_succ M good k S] at h
    rw [reach_succ M good (k + 1) S]
    simp only [Bool.or_eq_true, List.any_eq_true] at h ⊢
    rcases h with h | ⟨t, ht, e⟩
    · exact Or.inl h
    · exact Or.inr ⟨t, ht, ih _ e⟩

theorem getD_mem_zero (S : List ℕ) (o : ℕ) : S.getD o 0 ∈ (0 :: S) := by
  rw [List.getD_eq_getElem?_getD]
  cases hs : S[o]? with
  | none => simp
  | some v => exact List.mem_cons_of_mem _ (List.mem_of_getElem? hs)

theorem mem_cands_not (M : ℕ) (S : List ℕ) (a : ℕ) (ha : a ∈ (0 :: S)) :
    M ^^^ a ∈ cands M S :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem ha)))))

theorem mem_cands_copy (M : ℕ) (S : List ℕ) (a : ℕ) (ha : a ∈ (0 :: S)) : a ∈ cands M S :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _ ha))))

theorem mem_cands_and (M : ℕ) (S : List ℕ) (a b : ℕ) (ha : a ∈ (0 :: S)) (hb : b ∈ (0 :: S)) :
    a &&& b ∈ cands M S :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_flatMap.2 ⟨a, ha, List.mem_map_of_mem hb⟩))))

theorem mem_cands_or (M : ℕ) (S : List ℕ) (a b : ℕ) (ha : a ∈ (0 :: S)) (hb : b ∈ (0 :: S)) :
    a ||| b ∈ cands M S :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
    (List.mem_flatMap.2 ⟨a, ha, List.mem_map_of_mem hb⟩)))

theorem gt_mem (M : ℕ) (S : List ℕ) (g : Gate) (hg : GOk g) :
    gt M g.op (g.inputs.map fun i => S.getD i 0) ∈ cands M S := by
  obtain ⟨hop, hl⟩ := hg
  have hm : ∀ i, S.getD i 0 ∈ (0 :: S) := getD_mem_zero S
  generalize g.inputs = ins at hl ⊢
  match ins, hl with
  | [], _ =>
    rcases hop with h | h | h <;> rw [h] <;> simp [gt, cands]
  | [i], _ =>
    rcases hop with h | h | h <;> rw [h] <;> simp only [gt, List.map_cons, List.map_nil]
    · exact mem_cands_copy M S _ (hm i)
    · exact mem_cands_copy M S _ (hm i)
    · exact mem_cands_not M S _ (hm i)
  | [i, j], _ =>
    rcases hop with h | h | h <;> rw [h] <;> simp only [gt, List.map_cons, List.map_nil]
    · exact mem_cands_and M S _ _ (hm i) (hm j)
    · exact mem_cands_or M S _ _ (hm i) (hm j)
    · exact mem_cands_not M S _ (hm i)

theorem reach_sound (M : ℕ) (good : ℕ → Bool) : ∀ (gs : List Gate) (k : ℕ) (S : List ℕ)
    (o : ℕ), gs.length ≤ k → (∀ g ∈ gs, GOk g) → good ((tabs M S gs).getD o 0) = true →
    reach M good k S = true := by
  intro gs
  induction gs with
  | nil =>
    intro k S o _ _ hgood
    apply reach_of_zero
    simp only [reach, List.any_eq_true]
    exact ⟨_, getD_mem_zero S o, hgood⟩
  | cons g gs ih =>
    intro k S o hk hok hgood
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    have hg := hok g (by simp)
    set t := gt M g.op (g.inputs.map fun i => S.getD i 0) with ht
    have h1 : reach M good k' (S ++ [t]) = true :=
      ih k' (S ++ [t]) o (by simpa using hk) (fun g' hg' => hok g' (by simp [hg'])) hgood
    by_cases hin : t ∈ S
    · have e : reach M good k' (S ++ [t]) = reach M good k' S :=
        reach_congr M good k' _ _ (by intro x; simp only [List.mem_append, List.mem_singleton]
                                      constructor
                                      · rintro (h | rfl) <;> assumption
                                      · exact Or.inl)
      exact reach_mono M good k' S (e ▸ h1)
    · simp only [reach, Bool.or_eq_true, List.any_eq_true]
      exact Or.inr ⟨t, (mem_next M S t).2 ⟨gt_mem M S g hg, hin⟩, h1⟩

theorem mod_eq_of_testBit (B t tgt : ℕ) (htgt : tgt < 2 ^ B)
    (h : ∀ p, p < B → t.testBit p = tgt.testBit p) : t % 2 ^ B = tgt := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases hi : i < B
  · simp [hi, h i hi]
  · simp only [hi, decide_false, Bool.false_and]
    symm
    apply Nat.testBit_eq_false_of_lt
    exact lt_of_lt_of_le htgt (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem lower_of_search (n B : ℕ) (f : (Fin n → Bool) → Bool) (T0 : List ℕ) (tgt k : ℕ)
    (htgt : tgt < 2 ^ B)
    (hpt : ∀ p, p < B → ∃ x : Fin n → Bool, List.ofFn x = T0.map (fun t => t.testBit p) ∧
      f x = tgt.testBit p)
    (hsearch : reach (2 ^ B - 1) (fun t => t % 2 ^ B == tgt) k T0 = false) :
    ¬ HasCircuitSize n f k := by
  rintro ⟨C, hC, hsize, hev⟩
  have hok : ∀ g ∈ C.gates, GOk g := by
    intro g hg
    obtain ⟨h1, h2⟩ := hC g hg
    refine ⟨?_, h2⟩
    simpa [Set.mem_insert_iff] using h1
  have hgood : (fun t => t % 2 ^ B == tgt) ((tabs (2 ^ B - 1) T0 C.gates).getD C.output 0)
      = true := by
    simp only [beq_iff_eq]
    apply mod_eq_of_testBit B _ tgt htgt
    intro p hp
    obtain ⟨x, hx, hfx⟩ := hpt p hp
    have hM : (2 ^ B - 1).testBit p = true := by
      rw [Nat.testBit_two_pow_sub_one]; simpa using hp
    have := hev x
    rw [hfx] at this
    rw [← this, Circuit.eval, Circuit.wires, hx, wires_tabs _ p hM _ _ hok,
      getD_map_testBit]
  have := reach_sound (2 ^ B - 1) (fun t => t % 2 ^ B == tgt) C.gates k T0 C.output hsize hok hgood
  rw [hsearch] at this
  exact absurd this (by decide)

end PEqualNP.Outside.V_meta_94044__k8_aux.TableSearch

namespace PEqualNP.Outside.V_meta_94044__k8_aux.BaseCert
open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn (x : Fin 4 → Bool) : Bool := (4951 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def rows : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]

def F : List (List ℕ) := enc2 4 4 (rowFun 4 fn) rows

def c_Kw_0 : List Nat := [
0x1188000000c3000308608001802fc5f0bd1780005d8000002e85c8b816e2d85a8b4000000598b2162000580af0000000000015c000000ad0002b0000000002ac550001522a05380000029852800000000520a300000000000000000000001440005080014027c4f09d13826c0000000026800000000264000000000004c00012e000000000000000000012c0004a80000000000000128000000000000000000000024c4909112023c470000000004688c1162284488800021c4308510820c41081100000000000fe1f8000000fa000000000001f03d87a0f21e03b8000ec0003a8740e61c8388700001bc3706d0d81ac350000000003486800019c000000cc194320630c4000308600be178000000000000005d0b80002d8000001682c8000b015c00056000154000000a8000298000a41442804f000000000000001380000009a0000004c096000000000941242404708c0002284400010c210410000002003f07c0f41e0000760001d0390700dc000360000d41a0330640001883005e0b81682c0000ac150290500000000000009c000000000980000004a090000000000001180004400000021000080000000000000f80003c000000000000740000000000000000000000000000000700d800000068000000000640c01702c0000000002a050000000260480880002003c0700d01802c0500901001c0300500800c01001,
0x129c000a6800000000000000005300014b2945240014828e5180000028a51000000286508a09400004fc000000000000000027c000000000000000013d0004f0000000000009d93a2724e000000000000001370000000000026c4d49a133000000001320004c4000000000000013025e000000000004b80000025a000000000000000012c0000000012b0004a894928000000001270004980000000049492123244484000000004800000023e0000000023c000000000000000011d23846c8d0000004648c11722c00000000000000000000004540000022844c00000000448000000000008891021e438000000000000000021a0000000000000000000000000000002180000000021642800000000424000000004208390600000000000000000000000000000000020a41081902000000809001fe3f87e8000000007e0000000007d8001f400000000000000000001f23e0000f7000000000000000007b0001ea3d07980000000000000000000000f20003c400000000000000000003c0778ee1da3b075800000000000ea0000007480000000000000000000740001ce398728e400000000000000000000e300038800000000000000001c2000000e01be00000000000000000de1ba3706d8da1b20006c0001ae0006b0001aa350698d200000000000000000688d019e338668cc19632864800190000638c600031400000,
0x1000000001b8000000000000006dc0000000000000000000000000000006d800000000000001b5000000000003686ccd91b1000000001b00000000000035e6b8d68000006b0d59aa3526a0d3800000000d3000000694d21a3000000001a200000000000342000d0000000000cf99e000674ce19b33466400000000000000003300000000000000000000000000001970000000000000000000000000000001960000000000000000000000000654000000000000000000000000000328000c98000000000000000000000192322000c8000000000000000000000018f000000000000000000000000063800000000000000000000000000000063400000000000000000000000018c00000000000000000000000000000018b0006280000000000000000000624c418700061800000000614c200000060c0000000000000000000000000003040000000000000000000302000c017f2fc0000017d2f85ecbd1790005e0bb9760005d4ba1732e4000b8800000000001700000000016f2dc5b40016c2d6000b50002d25a0000002ce598b296400058c00000000000000002c4000b09602be000af0002ba0000015c2b600000000000000000002b400000159000000000000000000000000000000000000000ac00000000000000000000001572ac000000002aa000000002a854c0000000000000000000548a89500000000014f,
0x14f49e53c0000009dc000000009d93aa7400000139800000001392710009c0000004de9b936a6c4d6001350000009a53426700000000266000995322634c400000261000000002604be9792ea5c000000000004b6968000000000012c8004b095d2b0004aa95129a5200000128a5049e93926a4c00000000000496929248000009200000000091c000000009180000000091522243000000002420009052023f0008f91ea3c0000011da3a4728e11ba360008d51a2334648c51822f45c8b4000000000011622b4548a51400000089d1322500089111a224420000022043e0010f21d43886c000000008690c8000000010c00000085d0b2150000010a213000000002124220010820f0000000020e41a83105800000828000000008250400000081d0300040a81101a02402800ff800000000ff1fd3f8000001fb000000fd1f93f0000fb800000000000000007d8fa8000007d0000000007ccf91f1000000f81ef0007b8f69ec3d67a8f49e83ce000f31e53c8000000003c6788f09e03be778ee9dc3b6768000003b2760eb8003ac754ea00000074c001d2000744e81cf39c000e6800000000e61cb39400000000392000e4000000000e380000000000000000000001c600000000000000714001c4000000001c33840000000000070400000000000e0000000000df9be37a6f0000000006ec00000000000001ba000000001b9,
0x1640c7d8f31d638c6c0031a632c618bb160000000000062a0018a31362400188b10000c3c00000000000000000000018730d618c2d85309610c1d83305608c0d813016000017fafe000bf57e00000000000000000bed7d2f95f0bdd7b2f55e8bcd792f15e0bbd772ed00000000000000bb175aea5d2ba173ae65cab9171ae25c2b816fade5bab716dada5b2b60002d75acb556a2d35a4000002d15a0b3d67000000b35662cb594000002c9590b1d63000000b15622c300000000000000000002c2000000000000000016080000000000000000001600000000000000057e00000000000000002be000000000000000015e80000000000000000af000000000000000005760000000000000000000574000000000000015c80000000000000000ae0000000000000000056ead95aab4000000002b300000000000000000002b20000000000000000158ab0000000002af55cab5562ab000aa800000552aa15380000000000000000a9952aa4000000002a3000001512a15400000029f0000014f0000000014ea9c00000000000000a6d4d0000000014c800000a614ba960000014a800000a500000000000149a92000001488000000014828f0000000000051ca3546000000a2c0000000000000000514a240028800000143a8650a000002840000000000000000141a82000a05400004fe9f93e8000009f0000004f600000000,
0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000069cd34000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a5b4a6920000000000000000000000d20000000000000000000000000000000d1da3000000000000000000000000068a0000000068800000000000000003430000000000000000000000000d09a0800000d019fb3e67acf000000676ce99cb3866ecd80000066acd000333664cc40033065ecb996b2c6560000032a652ca193800000c9992b24646c88000000000000000000000000321,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 11 c_Kw

def c_P_0 : List Nat := [
0x152d2e542cb54fa281a89b15a5eed680a34feefd5ebb5570ec55b62855588d59b143598955a1ab5b8019623483c189d5a9ad5bdc796a03a590df1199af5c1d496a86e59987d56e2155d86d55e1d5598ad58000f0ed493bcb0176290019a200e27d389a962269d879a561d6ccbc2a66a06bd701ad5bc6ad6e3aa55eeb1589b15a5eed680a34feec55b62855588d59b143580196271e5a98955a3483c00e9647525ab89d5ab7c4661b96662b5618755661b5578855761f55a003c38a06a201cd28c3346cc259a7b14800c4fa71352c48d3b10b665e55434f35eb80d6ade356b71d52af75cac8d8ad2f76b4051a7f762adb142aac46acd8a1ac00cb138f2d4c4aad1a41e0074b23a92d5c4ead5be2330dcb3315ab0c3aab30daabc42abb0faad001e1c502a66a001cd38ca34acc4d1b30968a005200313e9c4d4b13b665e95534e35eb80d6ade356b71d52af362b4bddad01469fdd8ab6c50aab11ab36286b0032c4e3cb5312ab46907801d2c8ea4b5713ab56f88cc372ccc56ac30eaacc36aaf10aaec3eab400787140a995434f00e6a4659a7664695989a36612d1400a400627d38db32f6ab0059af5c0acd709ad5bcac56f9ab5b8abd6ebaa55e6c5692b55a7eed680a34feec55b62855588d59b143580196271e5a98955a3483c00e9647525ab89d5ab7c4661b96662b5618755661b5578855761f55a003c38a054caa15534e,
0x1ba16c8d5b720084340e10764642d92909649080db00800000ccf5172088400420f6e0835b7a0b6dc014e430e16ecb47eb2b1f2ca47b3251e0c7470cae4e533553ccb549325504c55352f54600758a43d635346da84d63f1f5b8ea9adbc96d4f1db4bc56d0f05b33b96c4002d91ab142dc40210b04441d919096490a0e000800000ccf10d5d545c8180758a43d63000e3cc918780441483107b70008424129076470b0e280800000ccf10d5d242d7351720401d6290f58c0038f32861e0110520d6de71a178260100008300400667886ae8216b9484ae3a2e40403ac521eb180071e654c3c0220b6dc0210891841e45d0691641645400212a68db4018a14e429598caf16827d388a36b0ea9ad8005516c8d2b6c006285390a56612bc5989f4e228dac3aa6b6001535b2346dad616286ae001e4b6a5838a1ab80078eda5606286ae001e2b6857f8a1ab800784d9d5f6286ae001e0b6657b8a1ab80077ed955e6286ae001de3645778a1ab800774d8d5d6286ae001dcb625738a1ab80076cd855c6286ae001dab6056f8a1ab800764d7d5b6286ae001d8b5e5658a1ab80075cd7558e286ae001d635c55f8a1ab800754d6d69fbb6ac0015ab5a5a5eedab000362d6568fbb6ac00051b58587eedab000c50d5d6b7876a4003ddb5659fe1da90004fed55677876a4000bdb5459be1da90000ded4c039a91d469c6b9a519268c644c3,
0x14dc9f4bb59c6ecde0c0db44ecd1460b7d3116e53f39132d73550b611ff33553a736f5e1da917b6a89fdaabac6b8f25b53c56d0ec5af000566dd9ca1ad142d0d96b0e62ac46583800041ad1107165b1f43c86f6a6001bc86c4f05d5bf8020d688838b2c8fa1e037b53000de4362762e6df80106b45e1c5954800fe1bda98006f89c8365852dedf40106b4441c595c7d0ee1bda98006f21b13a1716f829cb8006928994b7b2a0e000835a232f2c24bbb042eac00b9afeb02514bdb540ded4fc3b52000e41393790d89d5bda200e0bee3d86f2dc018bcb082eec0cbaaff2e6bf4b8afcf0ed48bdb54000dd939b7a6e9658b358128e001bb3116f29f0362796f2dd2cb165b0251800376622de53e06c4eede0052796169dd8527f6abe1da90004f89e93a2722f2ddc5917800c5d5969736585dd974984de5c59596f6541c00106b4461b50fd812935f8a227c0149ecbaa792e89dcb9a752e49ccb897b6a81bda9a7f6aa001bb3946c0d0d96b446f3671bb26992e2ac380022dc01835a292f2c20bbb032eabfcb9afd2e2bf2c194b0ded4cbdb54f0ed48003926f61b139b7500c5d4391730e25dd9717965f1e9101716565bd950700049eca406b4469ccb1a752c85edaa06f6a6001bb3116f29f036597b00dd0cd3601fcac19a4cc552f25b5000ba06b452b73330cb07e2ae667331548a4006285b889f4e2f25b50a36b0ea9ad800,
0x100e6a5c31a770a695c209f4e868c5dcb17066ad6e1775b06b56f1795b5c796a06f6a65edaa3b56c0eb9ae9b16b2eb1ae000ea6e28052796049dd80a756009f56da7b5b21c59d2736f4ddc5d4af4e6291c11ae00e6a5c31a770a6b56f1ab5b9c796a1a570827d3a1a31772c5c1a7f6abe1da93ac6b86c5acbaa6b6003a997571200836a380d68b64108990220438b3a6f83425a2806fe3565ba83148e08d7007352e18d3b8535ab78d5adce3cb50d2b8413e9d0d18bb962e0c37b53758d70d8b59764d7dd8b5e001d4cb9b880041ad2986d44923c4d47c0ecde461071674e2877cc2530291c11ae00e6a5c31a770a6b56f1ab5b9c796a1a570827d3a1a31772c5c186f6a6eb1ae1b16b2efdb2800ea65bdc3803142a5852a809843aa5a8cb146d61dfb65762d780009e352e18018a150a295404b81af2d4650a36b0ed5b03b16bc0004f1a770a00c50a7d14a9ee5a0c996430c51b58762d79d735d000278d2b840062853e89f4e12d0644af166688039af7042953b9a917c69c5e9a51786b56f1ab5b9c796a0a36b0ec5af3aa6b66c5acbac6b8003a9cb170602d59b2055ac7555b1c552c6d53b1a562b7d57adde3cb515ab5af76d58007531486bdc1005276d00a1af6282bc89faef27abb4a2aca001d4b8f21120e9191fb814401c183c7b0e65d8031756fe5cdbf16f6fa5c5be179619610a7a7a0149d5bda796f29ddbc06d,
0x12935f8a25892ab614a859d2ec9f190ab17205e43ac9815d2144747d0ef1ec383493c51301db4d3df14022b6143719034b453a712018b4239a0f1764470564e8029435ec4fd779415e44f5769ad71e6c5acbac6b9e1da906f6a7d4dc51457180011f971728c8052a8056402e5a8d055ec7956b1d556c7154b1b54ec6bddb56762d795ab5a000ac1be1af726c8052a8756402e5c8dc55ec7956b1d556c7154b1b54ec68d73916ec87dca26d702901bca26f76d59dab6056ad68001ac8f92124cab0b115fec006d7245f1878b855ccccd5007346cc257a7314800cd4b8634ee14d2b84142aa04fa7554e602d917fba0672da981564c88d8b59754d6c51b58792da9d635cf0ed48001ac6f0e55bb9ae7229b4360020e2945ca99c0d6871c4991564c89bb38eb8a63cd7b1fba2665aa9fe8b014db0a1b8c81a5a11cd078bb22382b274014a1af627ebbca0af227abb63d87091a2624c0ae0ded4fc3b52f76d58a2b8cea6e280023f2e2ac5c8003142a584fa929843ba608e814ace5aa9fe8b014dab205078bb22d856274014a1af627ebbca0af227abb451b5877ed95de36428ae33a9b8a0008fcd6b8f644accbf1af63f6c8bef876a5eedab000686dd958b8e597d4dc5000492e3565753714000a2b8c593d4dc5000076e2c0106b4781b515c8511d1f83e17000c5d5c49737105bdc3b801b8dec638716752e143cb34f6291c11ae,
0x1286bd89faef282bc89eaed35ae3cb8b94564c8837b5378eda5dfb65f0ed48a2b8cea6e280023f2ec6b84f2a6b66e797120a010024d1a1170283d9f20d67705008106008435a410b68a425a121358e43d6331017fc7d6e1aa00e6a45b1a716a6945a1a31672c13a4ae4e04e8029435ec4fd779415e44f5769ad71fd4dc51b16b2eb1ae3aa6b6515c600048c8fcd709f73a5f1878b855ccccd5007346cc257a7314800cd4b8634ee14d2b84362d65d535b146d60001ac35ca9ad98a013ce700317565a5cd9616f6545edaa0002e05d9392764f05e038b9b66e1c186f876a40001ea7d2f2e69bba7b6189d584a736105e190f53715e1da9000358ac13e3996425e442a7d2a120116d8445cdf0c3db872b6ccbf37772ed24f144c0760f17613a00a50d7b13f5de5057913d5da6b5c7971728ac991753715e1da91457180011f97635ca995806b7300293a9404e64fd3eb0d4f6c30bc0064f25093b9410e2884ba8722e61c4b786fafc8763d21c4fed57c3b522f6d50001702ec1adbbb976ee9d4a727329a9ed867876a4000bca7cb08e58c2b14198ab999cb4500290018a16e26a8039a970c69dc29a56d868db589f4e2aa4c23b16bc28dac1b16b2ea9ad8003586b9535b8b64e54039a970c69dc29a57086adb91a36d627d3aaa7301744cddb32fd6d4c0ab26446bdc9b954d6df517377438de5be06a0041b5c90716569d4b9581,
0x15c84357490f58c0038f00820c42906ba501083485a1122683c87a0b21b48cdad2f3854a8de00400000cdd000010c998d32300c84a133a400e68c5d9ab6712c53b8a4006285d132237c0217120a010845c0a0f67c8359dc2703e4180210d69042da290968484d6390f58dc7d6c1a970c69dc29a57085d9d009f73a6bdd09ad71e4e8029435ec5057913f5de4f5769b16b2eb1ae0a36b1d4dc51457180012323f74601cd58ec34632261a9696a9f4d8b5977ed95d8b5e0006b0d71a434c6a1918a174487c360026ee2e835a2e0e2cea57a73afc512c2950148c813e39956402dbe393562c7d57b1e55ac7555b1c552c6d53b1a69278a2603b6847341e2ec88e0ac9d005286bd89faef282bc89eaed35ae3c37b53754d6fddb5656ad68a2b8cea6e280023f35ee853bcb0176290019a200e2853f1ab6296e0c1aa673e6a5c31a770a695c209f73a6b5c7bac6b828dac1b16b2ec5af7bb6ac0012323f2ec6b9d00020e2e6c36a1f4f25ad3b96a2f2e6abf144b325b53e3990d6e6139b7a5625f5bb97fb66e79aea138c0185a11cd078bb22382b274014a1af627ebbca0af227abb4d6b8f2e2e51593220ded4fc3b5228ae33a9b8a0008fcbb1ae13ca99cf8020e2e6c36a684f25ad3b96a4e65a4bcb9ab345c2cc96d4f8e65c999756264ae7aa5b8ea5c35b97140e71bb17e6ba84e300616ac8162d8566bc85c1e2ec8c61989d005,
0x12088400420f75e835d74280430700d41802b04c0610675882dd48a575001d62a1358fc7d6e3c16cc28dac3aa6b6001232413586b8d5808760000019b300a6ad8c8d962a3365ca8596a9f45000313e9c2578b761eeb69010aa2e40c03ac5e3eb71dab60762d7851b58754d6c000a43560220941983a83dd78000066a8029bb62a33591ba296a9f450003352e18d3b8534ae104fa7095e2dd87bada5443a8e105a2e40852ba800eb178fadc762d7851b58754d6c001ac35c6ac04412832835d700000a67c0199d00001804412a2cc3dd6808422bad07aea218ea906ba5426b1c85bab416ea400246483c78041067580149eb46276d149faf0282bcca1af728ae33a9b8a00091920f1e216eac0421168883da193c00a4eda1108008835d293f5e0505799435ee43d6321358e82dd4945719d4dc500048c9078f00820c430853aa00841d7110d5d042d729095c643d63000e3c02105ba9008435741095c68280421174e83dd320d74a42c1010703f099d221358e43d6300758ac8875b171a4c6c6f31f1c8c9c79009670c506671f5b86a8039a919669c651a518668c5dcc753d3094c4bf5232ed454b75072d1404b34f72c53b9b16b2f09b3bbf6caee9b1bb66c2ec9afbb16bceb9aebac6b8000d61ae14aea00000536e00cd4d262194748380062a0218f006422e9c0000535e00cd4d1e2114748300062a0218b00641ee9802109,
0x135ced51fba327ebc0a0af3286bdc37b53076e2ca2b8cf0ed49dfb65778d91dd36376ad81d935f75cd75d635c754d6fddb5656ad6ba9b8a000919209ac77600835a2d0da87a408838f41d18a9ae61c68037b53000df4383762ef04a0c809774018b789a2e2238ba8822e6206472539088f24022d0d400836bb82f6d5037b53000df4383786f4df9c0b867165e0bb3b900c5bc3b17512c5cc449710f91f51248b49520d1c47f4565edaa0006f0de9bf3862f05d836bb8008435a410968442dd590f58c50d7bf537140012324127641b8f3b70041b51c86b45d618a9d852a0d28f33493c40f17744f0831301e06f6a7d4dc5000482df53e8706fc4f5db0fb99aa9cd100714000cd4b8634ee14d2b8413e9c257bb4356ecc52ba8792da8d8b59146d61d535b000919209ac35ced4039a916c69c5a9a516868c599b16b2000d61ae3552bdda00421a074848148466e20b9a763c38d890c497ca3a5927813c00c50bb220eec4043b0216eac87ac6e3eb7052ba8774d8dd735d146d60002464826b0d71ab7660108481b21a0620e1b48306b58c8d962a3365ca8596a9f487ac6e3eb71dab60762d78001ab214024830a176400c50a9613e9d2610ec9622fd911be62268e1381f82804051b5877ed95d635c000290d580920eec40000337e014ddb251e0c8dd14c5534280019a970c69dc29a570827d384af16ec3dd6d2c2234a888517,
0x170e39e5fa917003725c2876fe3565ba836f631e59a7b6f230a58a770e2ce9be393562c7cd73a835af04a2b8c0ded4fddb56758d71d735d764d7ddab60774d8ddfb65f0ed49e136776cd85d535bea6e28002464862949f0377840041c9e406e76da58d46903381eb39aa2486a9125968a025ba83076e2dd935f762d780024314a6b5e080106e7a41c9d7698369a38c607ace65c2879669ec523bf358eeeaa927a9c4791fba3076e2ddab6075cd7400246482f00008393980dce5b421732b93809e0062853ecb419ed21df44c07711c1593a00a4f57703d77b52c8cd502404fd781415e650d7b83b716ea9ad8a36b0ec5af145719d4dc500047c904d68a477e0041b9dc0727781db8b0015441e44d690ef8018a150a27d3c4b81b72cc62b4c3dcd1cecc5108d1281b93c00a4ed930a36b0ed5b03ae6ba515c600047c4f8a014235a2901ebbd640ac8058a5668ac58faa762aaa58b2ab62eab58c2af633eedab2b56b4000d69af77800836a500d68f2c815b90a245aa1fc6326c81c0010040001bb3d00acf29090941802105ae2012ee907b3f422d060c015826030833b7426b1c03ac5e3eb60bb3b907ac9a2c0532740149ebb62f2c35c50ef7123a5c38e7700371bf8d56f631dbc8c26ee2e838b3a984a6260a9497ea465c28796ea0e59a7b9629de57a73148c813e39956402dbe393562c7d57b1e55ac7555b1c552c6d53b1a,
0x16beea9ad8a36b00005234a7032e5e30020d68f436a1fb12556bf14469a7bda11cd8a011e2382d27c0149eb27276c981e3c44f8e65c00dc6ee2e838b3a562c7cd73a835af065c28795e9cd1fba3482f00a0af4286be037b5328ae33ddb5676ad81d535bea6e2800246486295e28000066c404bba00a6960e81b83005a0b0148260348400420ef0d8987e8fe8aac114c68c75886b49216d1a250372780149d8568b48118d89364e2919109e6ac57d8c09190e90a49a5d91c94ec92549088f0350020da97ec5157b2c5a1a71f26b48341c00106ef089faf1aac4aeaf932ac44dca0af4286be1bb8ba95e9cdc18e0976a29c78f598ea7803ac521eb1b8fad82ecee4bcb0d4f8e65c50ef984a61c38e797ea45c00dc970a1dbf8d596ea0dbd8c79669edbc8c29629dc38b3a6f8e4d58b1f35cea0d6bc128ae3037b53076e2fa9b8af76d59d635c75cd75d935f76ad81dd36377ed97c3b52784d9ddb361754d6c002464862941e3c4748024d342703f05c0980758a84d63800e3cc8d9331a62441de1ba40126821381f8260308300421ad2084b42216d149d00527a12a299f0644279938a463624da795761e1d24725792697a43a43b169123da1e0d800835a2eb2657ec29506ae801a49dbaa2486ab12babe4c8a0af4286be1bb8ba95e9cdc18e0976a29c78f598ea7803ac521eb1909ac7e3eb60bb3b92f2c353e3997143be61298,
0x196a9f25b28195c9c04f0031429fadc188564c8852bc569679e2704227c0149eb27482f009db2647ee8ca0af4286be0d18d634e35cd8b59762d79d935f754d6c51b58f0ed48a2b8cea6e28002464860f5becb835cf300421168e83d73a0d5cc4280210979482dd480979201d6290f58c84d6390d69450d7c7537140012324327fc798a31861e419e580000a6ac0199d83005a0980d000c5187806010425e500421206c858178386d20c1ad000c518c10e21841804bc900e6b4699ab78e5bc43c82474df8c51a916c6945a4c55336e9414b65032b93809e0062853f5c83296e0c42b26446bc6e9a71ae68c6b4b978d211200a578ad2cf3c4e0844f80293d64e905e013b64c8fdd19415e850d7c1b16b2f05b33b26beea9ad8a36b0ec5af7876a4515c67537140012324307a1b4bc586b10df5c6b8179001084b2420eec40400000667885b47a2e4110800841edc106b6f416db8029c865a3f5958f96523da66aa6996a8e64a9fba0672e7197b98659ca26d72499dc82629302be4b0ac9282a0b9006a68db4bb89121ad2909ac721eb1803ac561c2dd928f06323678fadc286be052bc52e2238ba89095c9c1e4b6a78eda5e2b682f6d51d535bea6e28002464864fc3697890b2e15989f9885b8d5bc763cab8059ae644accc5ab1312ab4bdaab2f4aa4bcaa72f16f5425ba5056c93889e00628542fbb6acad5ad7876a4ed5b03b2,
0x17a400835a360daf3ac39524f8e65bf18a562626dd28213cf415932235ef34d6bcf69679e270426907862683d27c0149eb27482f009db2647ee8ca0af4286be052bc50ded4dd935f28ae33a9b8af0ed48002464860f4383d100000cce80976304c06106796c383997672e5c4380053911e90e5346da1a80121358e1b5e732d1fac646cb1519bc7d623762fc9f1cc9aa00e01cdedb272aac4c32a730668c6432374533553cb950b6e53f4b54fa280019a970c69dc29a5708ac9911af79a6b5e7b4b3cf138213483c31341e93e00a4f593a417804ed9323f7465057a1435f0295e286f6a66c5acbc96d4ed5b03b16bc28dac145719d4dc57876a40012324307a1c04f3d000627d408a14fb2dc69cb419e28dac3b26beec5af000148d25a51ad79e018ba88a2e2220bb8929048e98c0d86fc628d53b4b74a0a5727013c00cd68da142a165c3cc2e623cb788d90a8f9c0bc8718969be231b2858ac4955b0e54ac21512f2c355932235ef3452bc56907862683d69679e2704269a7be280476b08262e85b27c0149eb27482f009db2647ee8ca0af4286be0bdb54764d7dd535b146d61dab60f0ed48a2b8cea6e28002464860f43806d4faf3805ab3640ac58faaf63cab58eaab638aa58daa7634ad5ad7bb6ac000521af79a000029ab00667404bb18300560980c20cf2c03ac561c2dd8c8d962a3378fadc35401cd68d33522d8d28b4,
0x13586ad87b1320c430853da34e0200041602800ce39080090c1ea9077a8014e400758a43d635346da84d63f1f5b8000521ab6264288632c7b20149e84d2761162a9f48a27a81b0010727b1a88e269a36cd63d797aa325ca8514000ca2b8c076e2ddcb6276ad8051b58001556ac9402842901e13e13cf600000338e025d8c3004e419eb0053914d1b6a1358e43d6332d1fac646cb1519bc7d6e00737a6a803b237446bde69a570869dc29a970d2e542ccd54e68c644b54fa280019b16b2ec5af0a36b0f25b53b56c00005209e358f5c0c10c793060d680800000ce3c307aa014e400000cc518c32c21d4d4833d60084341510b0524241400021c41a183d500000cd200976305c098001486ac0300462641dea0062de268b888e2ee20cba8822e62058a8cd91c962422419008d0d500771664dc098b6fa620d18c8b8ea5edea86b729fa5aa7d14000cd4b8634ee14d2b8413ef48bcb370e0f44d6bcf69679da41e189c10a2683d27c0149eb27276c991fba3482f00a0af4286be15932235ef3452bc52f6d50d8b5977ed95dab60762d7851b5828ae33c3b52ea6e28002464860f5e98062ea258b98892e21f0b78762ee1d245a4b9068ee3fa2c8fa89e3da2170c639bf18a6f4609bc1816ec5f9870b7354ed2e128fb74a0adb279b689d6d927195c9c1593222f6d51dd363764d7dd735d758d71d535bf0ed48001ae3581c4bc09f,
0x18b415c1ca03abc4cd22009486f7920bc047ee8c1db8b492e34002466ac4f5f19cc88e0b01c001278f801ebbd27ef841b9cba9646ca1af9282f7d22009486f7920bc047ee8c1db8b492e37a9b8a000918d68a4686f88008393980f59444705a0dce5d4b23691004a437bc905e023f7460edc5a4971a0012334327ef84e64470560e00093a00a0f5de9435f2505ef83739752c8da4401290def2417808fdd183b716515c624971bd4dc500048c6b4523432784f9f000313ea3850a7d97e3965a0cf6a67e9a41e1078bd62b05189a0f851b58774d8dd8b5eea6e280024535a290a0bdf00a4f41613b057118e60380020dce5b421726b1eecae4e0279ec13f5e20f5e98a578a50d7c1415e95609655425152c8d1457180edc5baa6b7d4dc500048c90def1044200228b3ad416ea507baf41aeb804bb183806a0c015826030833da21af7085bdb426b1c03ac5624311870b7e3eb70d500735ef36592783462ccd28b434e2d4d48b695c9c04f3d827ebc41ebd314af14a1af8282bd2ac12caa84a0d8b59754d6fa9b8a75cd74002464866b1ee80527ad249db48282bd0a1af827ebc41ebd328ae33a9b8a00091921f1e21af700293d68c4eda29415e850d7c13f5e20f5e9945719d4dc500048c90f8f10b7b60210890441e40d06baea2ceb4049c9416b8e0c016826035963d9210010d7bcd00eb1509ac7860f5487ac6e3eb70000a4,
0x182c0520980d21001083be76502a64a264b325b5aea0f21ad2485b468c21889e00527614c9f85d8b27ee2fa0b6302458a0836aa56d8f8976261f98887b61e1d1ad96862e232422409008cac8a5091692a3fa2b8fa8923da1eb2e97e41a380d800887ac600eb1435a2ee3eb62c4955b0a540bb3b92f2c353e3997143bdc48e970e39dc00dc6f631dbc8c26ee2e838b3a6f8e4d58b1f7203e1c78f56fe354d73a8990a8a63a9e984a6260a9497ea465c28796ea0e59a7b9629de57a73ab84c2b1138286be4d6be669276ea892269a7a6aa92948802521bde482f011fba328ae3037b53f0ed4bddb5678ada1e136777ed95de364774d8ddab60764d7dd735d758d71d535b492e37a9b8a000918a003714afa08a53038883004002000845d3a0f74c82dd4805342024d041402104c0600758a84d63800e3cc598731063cc55949077ce0041c9f806e76da98e66903381eb3997ea465a280148f96a8922ab44b922009486f7920bc047ee8c1db8b774d8dd8b5e492e340024635af99de93f6500f0008377c84f5f1839406d747bb591e2d5c774c95413154d4c352c2800189f4e12bc5cb437c4505efd5e26650d7ca4401290def2417808fdd183b716f15b43c16ccefdb28a36b0ea9adf53714925c680048c6b4523e500a4fc3193b0b51850845d40f5809b56427650d7c945719d4dc500048a501ac35c2780ddf200106e8041eb27,
0x10d695036a1fb2657ebf1446ae819a11cd8b41622382e2800149fb2827ac9c9db26078fb93e3997143bdbb8ba0e2ce958b1f35cea26129895e9cc523ed35af98a1af948802524b8dea6e29d535b77ed97ddb5628ae3037b530009011f246484fbc00003374014dc80977509c0fc2403d0600ac130184180210d690425a110b68a4e80293d08c4fc1ec503db130efb21132c884f34c2aad20a848d49d23929d8847b6111706a0041b52fd902b7658b43543fad69068380020ddf41415eb544915552535709856227050d7ca4401290def2417808fdd1b8f1eb31d4f3771752bd39b891d33054a00758a43d6371f5b05d9dcb8a1df3094c17961a9f1ccb871cf2fd48b801b92e143b7f1ab2dd41b7b18f2cd3db791852c53b871674df1c9ab163e6b9d40a47da6b5f31457181bda983b717d4dc57bb6aceb1ae3ae6baec9afbb56c0ee9b1f876a4efdb2bbc6c8ea9adbc26ce925c680048c0f1f73eb012ec60980c20cfb18f0e362c345890c461c2df8fadc354ed25f28e96ca065927895c9c04f3d735ef35dd363764d7dd735d754d6c001ac148fb5ec90d03a42c0cb2d39308cdc41b360021f5c137d50c1ea90f58dc7d6e0001486ad87b1362ec7c833ec7d3459d6a0b75201d62a1358e0038f30f824021f580421a03c8580e2120340010e20d04df50084224110790341a4080021241545df48000066c4029a50126820e81b,
0x10fcc3c3a327148d6cb431b12723527c8b4951fd15c7b43d24d2f5974bf21d2186c0041adfe9767725e58690f7e7c7df883b7161bda9f876a4001cac4c8a115e2cc5f078df5bb3786f4e05c3388716df9c138e0e09f5ff95f6ae802c9257abe4d24789e48cfc00038b4fa5dc36837644ff9fcb21132c7c4bb271492352748b49324d2ed902b7638acd962d0d50fe3523eed6906038002024e48373b4cb05832213cc6048b14106d20a848e4a72111e48045b611174984d40edc5c307f4001cac4c8af1662f83c6fae05c3388716e393e9770d6ff4008393ee0dced3531ccd20674b45012fd48c4d07d1582883d7ec0edc5bba6c6ec5af00014a504d6bfc6e7744cd9ac750ac9911af20133154f876a4f25b500014ae51fdbd520e09c87bf30010c1fd00841ae950791221608e979c285670402000006fe083bf7422e9d05ba9426fd38fbf100efc800315632c8d9331e640021fc80421206c8681821605e0e1b18306a087bf3000c558c906006fe000003374014dcc2703f0900f0077e400191b2001041dfb8020d695036a1fb2657ebf1444f8e65c50ef6ee2e838b3a562c7cd73a86ae819a11cd35ace657a73984a622382e8b416037b53f76d59dfb65754d6c000a52820f5fb36d426fd0005347eab1f8fbf100084dfa2c6e3efc40010f7e6b178fbf100001df92d748cfc00071f7e2fbd21bde482f011fba3000919f8002,
0x1392c6c49b17118c9c5232213cc6048b14106cb05848748520d1bc934bb23929c8447920116c984d41a80106d4bf628abd862a7658b434e3e2d28f1b5a4180e0008378031782ec520971382113e00a4f41e13b076e51fd94180050d7d3771752bd39b831c12ed4538f1eb31d4f1767725e586a7c7326b5de3871cf2fd48b8a1df3094c3801b92e143b7f1ab2dd41b7b18f2cd3db791852c53b871674df1c9ab163e84dfa0077e5c7df8c307f41bda983b716515c67bb6aceb1ae3ae6baec9afbb56c0efdb2bba6c7e1da93c26ceed9b0baa6b6919f87537140005283c35f132013a52160810600884ce9108ba741ee9905ba901268209bea62820c83bc363e25d8987e61e1d1938a463624d8b88c9008c9913fe91692a3fa2b8f687a49a5e90e90e41a380d800835a2eb0a541a49dae3efc509bf400efc887bf30ded4c0037d0e0dd9bd386716df9c138e4fa5de26037802ffc38b3a4f8e65c78f5706381bf8d57143bdc48e970e39dc00dc6f631dbc8c26ee2e9be393562c7cd73a835aff01ebf68bc17a2c0548ac1462884889a0fa57a739629de59a7b96ea0e5c287976a2a5fa91982a526129898ea79ca3fbf76d59e136777ed95de364774d8ddb36176ad81d935f75cd75d635c754d6c000a5283000d04137d4021fc907786c89ff318122c5041c84481201195892ab614a834d3d0d24ed0360020e506321132c7c4bb13,
0x14a96211e86a0041b6040360020e60313f07b132011767725e586a7c732e3c7ab831c0dfc6ab8a1dee2474b871cee006e37b18ede4613771741c59d1ad778df1c9ab163f2bd39cb14ef2cd3dcb75072e143cbb5152fd48cc15293094c4c753c506001435f4515c606f6a60edc5f876a5eedab2467e1d4dc53c26ceefdb2bbc6c8ee9b1bb66c2ed5b03b26beeb9aebac6b8ea9ad80014a0f0d7c092a1611193493b720441d51246c5603a0d74a42c10426748024d04137d441de1b1f12ec4c3f30f0e8c9c5231b126c5c463227fd22d2547f4571ed0f4934bd21d21c83470919f871f7e201df92137e843df98006fadd9bd386716df9c138e4fa5dc1b86d81002108ba741ee9905ba9426fd003bf2e3efc40031663c0210631580e0149d83127a12a249d18a67c5a294a69e55ec0a25b16910360020d7015ca3fb283000a2b8c0ded4c000a5284df438378702e21c5b8271c9f4bb93e073018b45974bad6906c921495889d32680641dfbb21808024e4b2213cc6048b14106cb05848e4a72111e48045b261352467e10c1fd00072adf5c0b88716e393e9770721ae0295bb22939aa1fd918266ae13148cfc0003884fa5dc1c86b6430100420d74a84489a0f22442c11d2f3850ace080400000dfc20b75284dfa71f7e201df900062ac640432620d00c89d2f38484004004000835d28037f042c1010703f099d220f74c82dd4809,
0x1645e1da91af820001594127da29607800359045e68a581e000d7c1076c9019393c00a4fe0714381a4ed9327c732dfc6a8716748fdd0b7c726ac58f9ae7506b59c83c816506004b7506515c67bb6acec9af80014b03c0106b47a1b50fd892ab5f8a234d3ded08e6c5008f11c16871674ddc5d4af4e6e006e4b850e9f1ccab163e6b9d41ad6720f20586f6a7eedab3b56c0ea9ad80014a4fe0706e8ca86d960b06c05da4c26ab389ac350020db031ca3fb2ecee4bcb9a4f8e65c38e797ea45c50ef984a61c00dc970a1dbf8d596ea0dbd8c79669edbc8c29629dc38b3a6f8e4d58b1f35cea0d6b3907902c37b53f76d59d635c75cd75d935f76ad81dfb65774d8c000a528703421c4e3ccc5c4634b2a720d1c5874725d9dc9797349f1ccb871cf2fd48b8a1df3094c3801b92e143b7f1ab2dd41b7b18f2cd3db791852c53b871674df1c9ab163e6b9d41ad6720f205fbb6aceb1ae3ae6baec9afbb56c0efdb2bba6c6000529430db0300293d06e4ec1893f0bb17d0644b3ad124e88380020de0535b1e8d5876b4c1b4d206734718cd14609ac7506be049435f52c53bcb34f72d1404b850f3094c4c753c506001457180edc5f53714919f83c26ceefdb2bb56c0ec5af3ae6baeb1ae00014a0f2058052761589e84627e0f62d1ff8a07a2261da28ae3000140284d25a6b5706f0280293b0ac4f42345a3ff140f43562bed30aad92,
0x16c23fdab8ee69a36da48cfba2aa266aa7986a5a5ca8596a9f45000313f06004b3535904559412778d9003bf2e3efc5e4b6a77ed95dab60762d7851b5814b03c0003d286c9835c1b320e2526dc4527644ad4c11d0d54ff4580aac81fb906806c9c3045f41cd6a0cb220b2c6024b1407f16902c503dd130f0b571dcd346db4919f30d4b4b950b2d53e8a000627e0c06a0041b60b80966aaca093bc6c86b208bbf6caed5b03b16bc28dac0a581e1bda980007a50c3827d834655c7a5cb94a76cb96798e3cd59412784d9cd64110009f4358a16b5065cb9770e65c43830f0611e90e44739cdd8bf3421736c938cae4e0aca091ac822ea9ad80007a50c3589f830a12de18b13c00dc023f142a16c415697036da61ee8a21258cc1635904452c0f146d615941276ad800014307a9f436c1700c5d44e9771245cc479711005bc3fc8f4ab2151f481460e2cc9b81316df4c45c752f6f5435b94fc2800189f82a5e5cd17b6a8aca093bf6caed5b03b16bc28dac0a581e0001e9434fa1b58cc16310df118db94f9610a8cb419ed20f0c4d07ec55fcb220b316902b571dd30e0a3270c0c842ab1f0a517d074593fd15cfd35a1e6d50743521cb3194dcc05252f94700966aaca093b16bc6b208bc26ceef1b23ba6c60001e9434fa1b58c89f82a95ac916071664dab0edb8ea5559412359045dfb650009f43689f987051c79ac8220011fc13,
0x183627e0c06a0041b60f27d8341bda98a581e28dac1ac822f09b3ab2825d4dc517b6a9e1da927f6aa0001e9430e107c0527b60e9e58327760a5d80317569a5cda61711005bc3f97972c9d4a727329b20518585462df4c45b94f92d067b483c31341fb1583a278018a18389f60d27f6abe1da917b6a9d4dc52b2824ec5af1ac82228dac0a581e0001e9430e01b60f3072ec0193d00a2e62a0b78a64ee5a9399692f2280ba89d2e226d3c95d4ea5724aa62b3298e47a55b26959c899671664ee6a9fb8ea56640f79843b9ae2126ac816308658b616594be7646fdc833a5216b9906407012cd58783088e739a10b995c9c18883589274da20c09609d18b84489e79da50d396ca058f8528ae7e9a90e597ca39908558b27f9aa0e8980a484f0031430713ec1af0ed48bdb544fed555941278ada1dfb653590478fbf1778d9052c0f146d61dd363764d7dd635c754d6c0003d2861c036b1583a0293c95d4ee5513d94f4ea5393994d6280fec9a56b128fec2a31898785c599370262dbe98869233ee3a97b7aa1adca7e96a9f53fb55565048d641177ed95dab60762d780003d2869f0368a18381ccbb3978f4870b88986ece024624c962301c419068a74ee22938900d6608e8620685a11cd6aa7f80200088e0be2c0550066e987beb640fde1381f8280420980c20d00d9606d6441658c0496280fe3221a8b4816281ee898785ca99c,
0x147713cf3c7f45912cecc7d44ed6879b8631cd4872b4e1bedf8c534a1a6de8c134618ade0c0cc653770947cbe51d2e9445ba5052d940db64f32c93c5b44ea278018a18425e59b87083e0259a8a581e28dac3ac6b8eb9aebb26beed9b0bba6c6f09b397b6a884dfa0077e5c7df89ac822aca093b16bc0001e943846a56e31939843b9c52586ac8164789e8b6164bb0062e622641a3b6fc62add2822ea25a45a4b70c63ae128f2e21f23fa2c6f460adb2792de1da3ea276f0606da27513c00c50c212f2cdc3841f77ed9559412359044bdb54758d7052c0f146d61d735d774d8dd935f0000f4a1b22844a4ee29909823a1c4a526aa7fa460998b0155903f720d00d938608bf080bb0062de269910592e22398c0492ea208b98816280fe472588b4816422418a07ba40234898785c59936ae3b9c098b69a36dbe98869233ee3a97986a5adea86972a16dca7e96a9f404b352f2cdc3841f778d9159412359044bdb5477ed95dab60762d780003d2862861099571e982e529d924292638f364c17dada0e2ec018b98812ea20a402346fa622dca7e2e223a4224170262edea862de26a4725871664ee3a972f2cdc3841f565049e1367359044bdb5477ed95dab60762d780003d2862862fc200149ed83a7960c9dd8297600c5d5a69736985e4529711465bc512752c89ccb1c924b76592e38e32b7294ecc71e6d6d0745e0c028001b26,
0x172e9e4a12772825c4382756f75f90ec7a4389cdba86a00443df9f1f7e201df94307f54d1faa7f6abe1da906f6a6000383776f2dedaeb5f6c2c5187b90724e503642b2a361517a7c0152004227b60e5d9cba792849dca09710e09d5bdd7e43b1e90e2736ea1a80106d8521c61430e238e4ccbb9132d528e65cf5477354fb7d310e18c737e314de8c1378302dd8bf342172c5091cca1f53207bcc21dd6e53e5c251f6e9415b64f36d13adb24e32b9385503bed790ab5c422d590109e0060e0008a14fa0dced4b419f11c1744d07d1682c4600c91883427f6abe1da906f6a6919f82b2824f1db4bc56d06b208bb16bcee9b1bb26beeb9aebac6b8ea9ad8a36b02960783b7160f613000282d261500a4ee5a93c95d4f653d3a94e4e6536cca63b2695ac2a314fb051c5993b8ea553fb55565049dfb6500027e61b156f8e4036c2900c5d44b1731125c43e16f0ec5e43a9770e922d25c834771fd1647d44f1ed1097b6a8001a1b776f2dedbfb8761e1c6142fa48cfc3a9b8a07b0980014384f0949fc2428708c0003d84cca522bdf280ef51fc1335904452c0f0005081e93e84af3da59e76907862704289a0f4d641114b03c0003d27f0913e5b83112d067b7c468d20f0c811071341fb1580e835d290b04041de1c26748c8a1117600cc9c3017512cc7c2931b0985cc44b170885c43e3130745bc3b45f41d22d25c573f514cf9c83,
0x126acb49f3292792cc62cb11812bc5cd5f4035a50c565420d1cea34539ed0ce50360020e5013611fee4ccbb9132cd747bb8b326d5c7737d31133553dcf54b73550cc954171d4bcc352d6e53f0a000627e1644705d1241a44b0731682c4600c91903627f6aa1bda9ab2824ee9b19ac822919f810f7e601df94307f54d1fabae6baeb1ae3aa6b60edc583d84cf25b53c76d2f15b43bf6caec5af0a36b0296078002821c21730d4f8028bc0062e62a13b96a2ea2753c95d2ee210b88802de1fd3d94f4ea5393994d92a98acca6391e956c9a569028c2c2a31f0ed493fb552f6d50000706f8e29c83150db0b58397600c9e80516f1429ccb09791405c44da752b85cc542772d45d44ea792bb255315994c72452cd954b523d2ad934ac9f60a06c856e54ce39332ee44cb38d328e2cc9dd154d73d51dcd53f7254cdc752ac388e4cc1ff3287d4c81ef31078cc21dcc549254a398d810cb5e42ad7108b58410d59015513bc0e000837394de8c1378302dd8bf3421736d93cdb44eb6c938cae4e111c1745a0b11702e4600c9188344640d8d26157876a45edaa27f6aaaca093c96d4f1db4bc56d0f05b33bf6ca919f81ac8220edc583d84ceb9aebac6b8ea9ad8002821c04fc2c0084340c10b02e4259241835a835b79076460200020b6dc00ce3805390cb458b2b15aca4554994d925d334954c3670bbd9a2e1660b727c0149ed83976,
0x11380edc583d84c2960794384e506182467e05edaa2b28246b208bb96c4ed5b03b16bc28dac0000e323e40c3274a42c1020c80e41de1c26748c9c5231f12ec884f3141060259b31b126c4c3f3171185d8031710f85e43ac934c122d25c8748b20d1dc7f4591ed10b8e32ae18c7382318df8c537a304dd8bf3421737294e5c251f6f944dba5056d93cdb24e32b93816f1345cc4e175105c7df88077e484dfa17b6a8aca091ac822f09b3bba6c6ed9b0bb26beeb9aebaa6b600038c8f90227e1891c61f0a2a51cc70c639bf18a6f4609bc1816ec5f9a10b9b84a3edd282b6c9e6da275b649c65727013c00c50a969843b9ab2020700041bc2f0e10ba2d05888e0b9233f0565048d6411774d8dd935f75cd75d635c754d6c51b5814b03ddfb65076e2c1ec26000506180062ee278b789a6464d4b888e2f2214ba8822e620647258abe806422419008d1c59936ae3b9c098b6fa622e3a97986a5adea86b729f85000313e9c2578b968672a2382e8b4161a4c2a0e10b8bdb5448cfc159412359045dfb6576ad81d8b5e146d6052c0f754d6c0014106f0bc0527b2b09e4a12772829d5bda7d8336392457e43a9cdba86a0041b616b8631d709484bf1cad6d053533ed58c9cd5b25ec9ce1b1f370c50d6c2a0490880ec190304300210904a42c1010703f0b0e2c2637c0200037a304de0c0b762fc00ce38053916d93d5b44ed6c939323,
0x1ad2862afa01aa2efa3206a8b415e2603c69233e5aa7d6fa622dca7e70262edea866ae3ba61a9671664ee3a9772265ae6aa16c23fe66aa76ec5fad927295e2e5a19ca06c0041cc36f0ed4838c354fed54bdb540ded4d5941275cd74d641148cfc087bf3a68fd403bf2860fe81ec26754d6e23c33076e2de4b6a78ada1dfb6576ad81d8b5e0002849ec3a0e05c1cbc7a438001bb9760d70e40106b72e1b51f17111ce04c5dbd50cdd8bf5b24e52bc5cb433940d80083986c1bda987186aaca093aa6b66b208c478660f61303b716ed5b00001425da42c380041ad1406d47d1fc3ec841241bda987186a001c0319624decbbc3700a4fc2393d0784ec1dc513d7134eeb4919f2d53eb4d1b72e54294384e506181457186b208bb56c0ec5af0001420e61b43291c9624023471664dbe988b8ea5edca7e14000c4fc34565049dfb65762d7851b5814b03c0007186a732a591c07000587c2806e729c318e6fc629bd1826f0605bb17e6842e6e128fb74a0adb279b689d6d927195c9c223c3348cfc01db8b07b09959412359045dd363764d7dd735d758d71d535b0001c44fc3400a4fc1693d0584ec1594384e5061814571800223c333d5140238360024f9ec0393bd56096d542555409231c12ac6048b141065d80317111d22123c844825e442b8531ae04c5b4d1b6d2467dc151b6f5434b950b2d53e8a000627e189751045bc4d173,
0x132ed7c7d39132ce2cc9b4d1b6df4c44cd54f73d52ccb54973550dc752f2e542db94fc9fdaaf876a41c61a86f6a643df9d347ea01df92b28250c1fd3ae6baeb1ae2467e06b20894384e50618145718ea9adc478660edc583d84cf25b53c76d2f15b43bf6caed5b03b16bc00050c3d0041ad1106d4ab1f43d48e13e5da1db783036d13b4b1180d14e854d23ac88df3113460200042703f0500800338e014e41067accb49f319254c5492569431554f555177d19034c5008b1301db4919f2d53eb4d1b72e542b8b32771d4bb611ff335538360020e61b06f6a61c61aab2824eb1ae1ac822919f80077e50c1fd5347ea43df983d84c0edc5bc96d4efdb2bb56c0ec5af0001424ee1e30d4f8028bc0064ee5a8ba89d4f65793c95d2e22013a94e4e6536cca6391e956c9a569028c2c2a310d8008b988f2de23435c3990b0e1be988b729f9c5993b8ea5dc8996b9aa85bb17eb649ca578b96867281b0010730dbc3b520e30d53fb552f6d5037b53565049d535b35904623c3307b0981db8b78ada1dfb65762d78000a16465da1db0d4f8028bc0064f65b13b96a2ea2753c95d2e22013a94e4e6536cca6391e956c9a569028c2c2a310d800835c392e623cb788d90b0e0bbc376f460adb27a966315a39d5a9e47d941c562669e1682582c05084004630f58868182160808381f8306b6131be010000019c700a7219693e6464d58a924,
0x18b600086c5c3700222bb1e8b400211c5b25e919f855a8b20018f45a3f20e2293528a115e2c000ab51640293f0a04f42793b09c50e13941860515c60008af161f5f1f7e2c3a2a4138ac000044577d441c0610f7e600209c5600842c0c90d03a4240a10702106cd842337105cd3c1534643df9800622c4d8fb170131548e2467e152a2980061d150e634289111e198388a4002a54530020f61303b7160de28800071148e5447866d0a2400006f144729ac8232fa238006a5140c52b28256ea230006fd13c699ac8232da22800695138c12b28256da220006f5134629ac8232ca2180068d130c0ab28256d2210006f112c601ac8232c220800689128bf2b28256ca200006ed1245c9ac8232ba1f800685121473ba6c627a1f00097d11d413b26be27a1f000b7511940bb26be27a1f00096d1153cbae6ba27a1f000b6d1113c3ae6ba27a1f00096510d3abac6b827a1f000b691093a3ac6b827a1f00096110538baa6b627a1f000b65101383aa6b627a1f00095d0fc018a581e28dac0a187a0004f43e0149ed83a7d2869e4a12772829d5bd9768735f90ea736ea1a80106d85ac51eb10704d0b8e3008000de8c137830200ce38053916d93d5b44eccb49f32b27ac64954b318b2c46056943159d0a5553d4d1cea34539f19035c620cf14023c4b0711241993e00a4ee1e13d874dd8bf5b24e52bc5cb433940d80083986cd847fb93,
0x1621194003138cc6880445782b190003108ca0108581221204483c6321b17087bf30010563234b2dc0193900a2e62b13b96f2f2280ba89d2e226d3d95e4f25753a95c92e99ecda6891e956c9a5672665dc5993b9ea8d3ec14b8ea549d0059943ea610ee27e0cc9e8326bc859ab20389074ab313dabc4d6a691d654719911be62268e1782684e07e0a01048cfc3a9b8a2ef180bdb544fed5436462565049e3b6913d0f9dfb6528709ca0c3028ae30d6411071149a244a01115c001078c600838c350ded4c35c610001b2314396ed124bbc600001ae30c149843b8360026ac80c35a22abc4d63e87a6446f9889a384e07e0a01020d17d3e00a4f6c1d3cb064eec153ab044e6c0c4f43e35904437b530e30d41c4526f112d233f001115d3fb55f0ed48001778c00488500482868988c5d2120520b9a762517886c5c21efcc044570005dc8345f404d5c7745a0af30e0a13c00a1b00113f0704ec1b06b451128ec47f0fb53c8fa7c0149e58327760a9ed83a756089cd818388a46b20889e87c50e13941860515c606f6a61c61ab7a89ad1a262467e09fdaaf876a4000bbb128bc80dab8eeabc4d661c146446f83600284e08035a352140124188b2120518bc5582e69d3e00a4f2c193bb054f6c1d3ab044e6c0c1c452359045233f013d0f8044570ded4c38c356fd13c86c5c21efcd8f45a4fed57c3b520005dc833116271740ec23,
0x100c5edaa1759045c63f9778c05ce4096f8fc5e64000090627647c7d0005d6410949131f000173902219a446f9031ec0017990020240c7b0005c63f87f9031ec0016f8fc954364627171e80048f8fa9183646270b1e4004898f88c0364626fb1e0004818f664d59412b8f1dc0038b8f463559412b831d8003858f262159412b731d40037d8f0a544f43e77ed966147400171e3ba8b13d0f9dcb629791cc005c18ec9f04f43e762d7a5a4720016e63a8ee359045ab47100130a3a0e2359045a84700012f2398cf359045a446f0012d23920207114a2d46e000d5a389f507114a2a46d000d42381dd07114a2646c000d22378572791ac0045a8dc1349e46b0011523683c2791ac0044c8d8014a2b8c2830c0a1c272771a49fc6a0004f2358388951a00013f8d40da254680004ee349d868d1301c452a9f19c0044a8d047d233f06271980054f8cf0b5c899671664dbe988b9aa7ee3a95b729f2640f79843ba5a0cf6b8845ab20369077a30063abc4d6a812427c015911be6286b49e8412761021382083205e271e5214012a99262120518bc5582e69c364620e30d55941278ada04f43e77ed95d8b5e3590441c45248cfc0a1c272830c0a2b8c01115da544e20f18c86c5c21efcd8f45a]

def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 11 c_P (by decide +kernel)

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 4 fn t → 5 ≤ t :=
  size_of_unsat2 4 4 fn rows (by decide) unsat

end PEqualNP.Outside.V_meta_94044__k8_aux.BaseCert

namespace PEqualNP.Outside.V_meta_94044__k8_aux
open TableSearch
def target (x : Fin 7 → Bool) : Bool := (25707454011224022775725454816429168471 : ℕ).testBit (tableIndex x)
def net : Circuit := ⟨[⟨.or, [6, 5]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [2, 1]⟩, ⟨.and, [0, 11]⟩, ⟨.or, [10, 12]⟩, ⟨.not, [13]⟩], 14⟩
theorem upper : HasCircuitSize 7 target 8 := by
  refine ⟨net, ?_, by decide, by decide +kernel⟩
  simp [net, FanInTwo]
def order : Fin 7 → Fin 7 := ![0, 1, 2, 6, 5, 4, 3]
def f0 (x : Fin 7 → Bool) : Bool := (25354372437246396576176621083684198231 : ℕ).testBit (tableIndex x)
def f1 (x : Fin 6 → Bool) : Bool := (1374463283923456855 : ℕ).testBit (tableIndex x)
def f2 (x : Fin 5 → Bool) : Bool := (320017239 : ℕ).testBit (tableIndex x)
def f3 (x : Fin 4 → Bool) : Bool := (4951 : ℕ).testBit (tableIndex x)
theorem baseLower (h : HasCircuitSize 4 f3 4) : False := by
  have hk := PEqualNP.Outside.V_meta_94044__k8_aux.BaseCert.lower 4 h
  omega
theorem lower (h : HasCircuitSize 7 target 7) : False := by
  have h0 := PermInputs.relabel_size order target 7 h
  have eq0 : (fun x => target (x ∘ order)) = f0 := funext (by decide +kernel)
  rw [eq0] at h0
  have h1 := gate_elim 6 f0 true 6
    ⟨fun i => (10 : ℕ).testBit i.val, by decide⟩
    ⟨fun i => (0 : ℕ).testBit i.val, fun i => (3 : ℕ).testBit i.val, by decide⟩ h0
  have eq1 : (fun x => f0 (Fin.snoc x true)) = f1 :=
    funext (by decide +kernel)
  rw [eq1] at h1
  have h2 := gate_elim 5 f1 false 5
    ⟨fun i => (2 : ℕ).testBit i.val, by decide⟩
    ⟨fun i => (0 : ℕ).testBit i.val, fun i => (3 : ℕ).testBit i.val, by decide⟩ h1
  have eq2 : (fun x => f1 (Fin.snoc x false)) = f2 :=
    funext (by decide +kernel)
  rw [eq2] at h2
  have h3 := gate_elim 4 f2 false 4
    ⟨fun i => (2 : ℕ).testBit i.val, by decide⟩
    ⟨fun i => (0 : ℕ).testBit i.val, fun i => (3 : ℕ).testBit i.val, by decide⟩ h2
  have eq3 : (fun x => f2 (Fin.snoc x false)) = f3 :=
    funext (by decide +kernel)
  rw [eq3] at h3
  exact baseLower h3
end PEqualNP.Outside.V_meta_94044__k8_aux
theorem PEqualNP.Outside.V_meta_94044__k8 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (25707454011224022775725454816429168471 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (25707454011224022775725454816429168471 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t := by
  refine ⟨PEqualNP.Outside.V_meta_94044__k8_aux.upper, ?_⟩
  intro t ht
  by_contra! hlt
  obtain ⟨C, hf, hs, he⟩ := ht
  exact PEqualNP.Outside.V_meta_94044__k8_aux.lower ⟨C, hf, le_trans hs (by omega), he⟩
