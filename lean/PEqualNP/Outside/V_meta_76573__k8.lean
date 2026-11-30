import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

-- Gate elimination and input relabeling: adapted from odinfree (open-goat/pequalnp-proofs PR 73804) via foudress
-- (PR 74916), Apache License 2.0.
namespace PEqualNP.Outside.V_meta_76573__k8
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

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

end PEqualNP.Outside.V_meta_76573__k8

namespace PEqualNP.Outside.V_meta_76573__k8
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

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

end PEqualNP.Outside.V_meta_76573__k8

namespace PEqualNP.Outside.V_meta_76573__k8
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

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

end PEqualNP.Outside.V_meta_76573__k8


namespace PEqualNP.Outside.V_meta_76573__k8
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

open PEqualNP.CircuitLowerBounds

-- Two-gate elimination (koolkao, 29 Nov): if f reads its last input and both restrictions are nonconstant, a circuit
-- of size s + 2 for f yields a circuit of size s for one of the two restrictions.

def Drops (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : Prop :=
  (simplify g.op (n + acc.2.length) (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1 = none

theorem elim_append (n : ℕ) (A B : List Gate) (acc : List Stat × List Gate) :
    elim n (A ++ B) acc = elim n B (elim n A acc) := by
  simp [elim, List.foldl_append]

theorem elim_len1 (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).1.length = acc.1.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, ih]; simp [elimStep]; omega

theorem elim_split (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) (p : ℕ) (hp : p < gs.length) :
    elim n gs acc = elim n (gs.drop (p + 1)) (elimStep n (elim n (gs.take p) acc) gs[p]) := by
  conv_lhs => rw [← List.take_append_drop p gs, List.drop_eq_getElem_cons hp]
  rw [elim_append]; rfl

theorem elim_take_succ (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) (p : ℕ) (hp : p < gs.length) :
    elim n (gs.take (p + 1)) acc = elimStep n (elim n (gs.take p) acc) gs[p] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hp, elim_append]; rfl

theorem elimStep_len_drop (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (h : Drops n acc g) :
    (elimStep n acc g).2.length = acc.2.length := by
  unfold Drops at h
  simp only [elimStep, List.length_append, h]; simp

theorem elim_len_one (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) (p : ℕ) (hp : p < gs.length)
    (hd : Drops n (elim n (gs.take p) acc) gs[p]) :
    (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  rw [elim_split n gs acc p hp]
  have h1 := elim_len n (gs.take p) acc
  have h2 := elimStep_len_drop n _ _ hd
  have h3 := elim_len n (gs.drop (p + 1)) (elimStep n (elim n (gs.take p) acc) gs[p])
  simp only [List.length_take, List.length_drop] at h1 h3
  omega

theorem elim_len_two (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) (p q : ℕ) (hpq : p < q)
    (hq : q < gs.length)
    (hdp : Drops n (elim n (gs.take p) acc) (gs[p]'(by omega)))
    (hdq : Drops n (elim n (gs.take q) acc) gs[q]) :
    (elim n gs acc).2.length + 2 ≤ acc.2.length + gs.length := by
  rw [elim_split n gs acc q hq]
  have h1 := elim_len_one n (gs.take q) acc p (by simp; omega)
    (by rw [List.take_take, Nat.min_eq_left (by omega), List.getElem_take]; exact hdp)
  have h2 := elimStep_len_drop n _ _ hdq
  have h3 := elim_len n (gs.drop (q + 1)) (elimStep n (elim n (gs.take q) acc) gs[q])
  simp only [List.length_take, List.length_drop] at h1 h3
  have : min q gs.length = q := Nat.min_eq_left (by omega)
  omega

def ctrl (op : GateOp) : Bool :=
  match op with
  | GateOp.or => true
  | _ => false

theorem simplify_const (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : Stat.const (ctrl op) ∈ ins) :
    ∃ c, (simplify op m ins).2 = Stat.const c := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd, ctrl]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr, ctrl]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot, ctrl]

theorem supp_noread2 (n p : ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ q (g : Gate), gs[q]? = some g → (n ∈ g.inputs ∨ n + 1 + p ∈ g.inputs) → L.length + q = n + 1 + p) →
    (∀ j : ℕ, j ≠ n → j ≠ n + 1 + p → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ≠ n → j ≠ n + 1 + p → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g])
      (fun q g' hg' hr => by have := hno (q + 1) g' (by simpa using hg') hr; simp; omega)
    intro j hj1 hj2
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      have hn : a ≠ n := fun e => by
        have := hno 0 g rfl (Or.inl (e ▸ ha)); omega
      have hp : a ≠ n + 1 + p := fun e => by
        have := hno 0 g rfl (Or.inr (e ▸ ha)); omega
      exact h a hn hp hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj1 hj2

def Rd (gs : List Gate) (q a : ℕ) : Prop := ∃ g, gs[q]? = some g ∧ a ∈ g.inputs

theorem gate_elim2 (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc0 : ∃ y y' : Fin n → Bool, f (Fin.snoc y false) ≠ f (Fin.snoc y' false))
    (hnc1 : ∃ y y' : Fin n → Bool, f (Fin.snoc y true) ≠ f (Fin.snoc y' true))
    (h : HasCircuitSize (n + 1) f (s + 2)) :
    HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y false)) s ∨
      HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y true)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s + 2 := hsz
  set gs := C.gates.map normGate with hgs
  have hl : gs.length = C.gates.length := by simp [hgs]
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  have hnc : ∀ b : Bool, ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b) := by
    intro b; cases b
    · exact hnc0
    · exact hnc1
  have hval : ∀ (b : Bool) (y : Fin n → Bool),
      ((elim n gs (initStats n b, [])).1.getD C.output (Stat.const false)).val
        (wiresFrom (elim n gs (initStats n b, [])).2 (List.ofFn y)) = f (Fin.snoc y b) := by
    intro b y
    have hinv : Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool)))
        (elim n gs (initStats n b, [])) := by
      rw [ofFn_snoc]
      exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
    rw [((hinv).2 C.output).2, hevg]
  have outc : ∀ (b c : Bool), (elim n gs (initStats n b, [])).1.getD C.output (Stat.const false) ≠ Stat.const c := by
    intro b c hst
    obtain ⟨y, y', hne⟩ := hnc b
    apply hne
    rw [← hval b y, ← hval b y', hst]; rfl
  have fin : ∀ b : Bool, (elim n gs (initStats n b, [])).2.length ≤ s →
      HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s := by
    intro b hlen
    cases hst : (elim n gs (initStats n b, [])).1.getD C.output (Stat.const false) with
    | const c => exact absurd hst (outc b c)
    | wire j =>
      refine ⟨⟨(elim n gs (initStats n b, [])).2, j⟩, elim_ok n gs _ (by simp), hlen, ?_⟩
      intro y
      have := hval b y
      rw [hst] at this
      exact this
  have pick : ∀ b : Bool, (elim n gs (initStats n b, [])).2.length ≤ s →
      HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y false)) s ∨
        HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y true)) s := by
    intro b hb; cases b
    · exact Or.inl (fin false hb)
    · exact Or.inr (fin true hb)
  -- stat facts
  have len0 : ∀ b : Bool, (initStats n b).length = n + 1 := by intro b; simp [initStats]
  have statN : ∀ (b : Bool) (A : List Gate), (elim n A (initStats n b, [])).1.getD n (Stat.const false) = Stat.const b := by
    intro b A
    rw [elim_getD n n _ A _ (by simp [initStats])]
    exact getD_snoc_len _ _ _ _ (by simp)
  have dropN : ∀ (b : Bool) (q : ℕ) (hq : q < gs.length), n ∈ (gs[q]).inputs →
      Drops n (elim n (gs.take q) (initStats n b, [])) gs[q] := by
    intro b q hq hr
    have hk := hnok _ (List.getElem_mem hq)
    apply simplify_count _ _ _ hk.1.1 (by simpa using hk.1.2) (fun e => by simpa using hk.2 e)
    exact ⟨b, List.mem_map.2 ⟨n, hr, statN b _⟩⟩
  have rdE : ∀ q a, Rd gs q a → ∃ hq : q < gs.length, a ∈ (gs[q]).inputs := by
    intro q a ⟨g, hg, ha⟩
    obtain ⟨hq, he⟩ := List.getElem?_eq_some_iff.1 hg
    exact ⟨hq, he ▸ ha⟩
  have rdI : ∀ q a (hq : q < gs.length), a ∈ (gs[q]).inputs → Rd gs q a :=
    fun q a hq ha => ⟨gs[q], List.getElem?_eq_getElem hq, ha⟩
  have hfin : ∀ b : Bool, (elim n gs (initStats n b, [])).2.length + 2 ≤ gs.length →
      HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y false)) s ∨
        HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y true)) s :=
    fun b hb => pick b (by omega)
  by_cases two : ∃ p q, p < q ∧ Rd gs p n ∧ Rd gs q n
  · obtain ⟨p, q, hpq, hp, hq⟩ := two
    obtain ⟨hp', hpr⟩ := rdE p n hp
    obtain ⟨hq', hqr⟩ := rdE q n hq
    apply hfin false
    have := elim_len_two n gs (initStats n false, []) p q hpq hq' (dropN false p hp' hpr) (dropN false q hq' hqr)
    simpa using this
  by_cases one : ∃ p, Rd gs p n
  · obtain ⟨p, hp⟩ := one
    obtain ⟨hp', hpr⟩ := rdE p n hp
    have uniq : ∀ q, Rd gs q n → q = p := by
      intro q hq
      rcases Nat.lt_trichotomy p q with h1 | h1 | h1
      · exact absurd ⟨p, q, h1, hp, hq⟩ two
      · exact h1.symm
      · exact absurd ⟨q, p, h1, hq, hp⟩ two
    set b := ctrl (gs[p]).op with hb
    have hk := hnok _ (List.getElem_mem hp')
    -- the stat of gate p is constant
    have gconst : ∃ c, (elim n (gs.take (p + 1)) (initStats n b, [])).1.getD (n + 1 + p) (Stat.const false)
        = Stat.const c := by
      rw [elim_take_succ n gs _ p hp']
      have hlen1 := elim_len1 n (gs.take p) (initStats n b, [])
      rw [len0, List.length_take, Nat.min_eq_left (by omega)] at hlen1
      simp only [elimStep]
      rw [getD_snoc_len _ _ _ _ hlen1]
      apply simplify_const _ _ _ hk.1.1 (by simpa using hk.1.2) (fun e => by simpa using hk.2 e)
      exact List.mem_map.2 ⟨n, hpr, statN b _⟩
    obtain ⟨c0, hc0⟩ := gconst
    have finalG : (elim n gs (initStats n b, [])).1.getD (n + 1 + p) (Stat.const false) = Stat.const c0 := by
      have e : gs = gs.take (p + 1) ++ gs.drop (p + 1) := (List.take_append_drop _ _).symm
      rw [e, elim_append, elim_getD]
      · exact hc0
      · rw [elim_len1, len0, List.length_take, Nat.min_eq_left (by omega)]; omega
    by_cases r : ∃ q, q ≠ p ∧ Rd gs q (n + 1 + p)
    · obtain ⟨q, hqp, hq⟩ := r
      obtain ⟨hq', hqr⟩ := rdE q _ hq
      have dq : Drops n (elim n (gs.take q) (initStats n b, [])) gs[q] := by
        have hkq := hnok _ (List.getElem_mem hq')
        apply simplify_count _ _ _ hkq.1.1 (by simpa using hkq.1.2) (fun e => by simpa using hkq.2 e)
        rcases Nat.lt_or_gt_of_ne hqp with h1 | h1
        · refine ⟨false, List.mem_map.2 ⟨n + 1 + p, hqr, ?_⟩⟩
          apply List.getD_eq_default
          rw [elim_len1, len0, List.length_take, Nat.min_eq_left (by omega)]; omega
        · refine ⟨c0, List.mem_map.2 ⟨n + 1 + p, hqr, ?_⟩⟩
          have e : gs.take q = gs.take (p + 1) ++ (gs.take q).drop (p + 1) := by
            conv_lhs => rw [← List.take_append_drop (p + 1) (gs.take q)]
            rw [List.take_take, Nat.min_eq_left (by omega)]
          rw [e, elim_append, elim_getD]
          · exact hc0
          · rw [elim_len1, len0, List.length_take, Nat.min_eq_left (by omega)]; omega
      apply hfin b
      rcases Nat.lt_or_gt_of_ne hqp with h1 | h1
      · have := elim_len_two n gs (initStats n b, []) q p h1 hp' dq (dropN b p hp' hpr)
        simpa using this
      · have := elim_len_two n gs (initStats n b, []) p q h1 hq' (dropN b p hp' hpr) dq
        simpa using this
    · exfalso
      push Not at r
      have hout1 : C.output ≠ n + 1 + p := fun e => outc b c0 (e ▸ finalG)
      have hout2 : C.output ≠ n := fun e => outc b b (e ▸ statN b gs)
      obtain ⟨x, hx⟩ := hdep
      apply hx
      have hns := supp_noread2 n p gs (inputSupps (n + 1))
        (by
          intro q g hg hrd
          have hq : q = p := by
            rcases hrd with hrd | hrd
            · exact uniq q ⟨g, hg, hrd⟩
            · by_contra hne; exact r q hne ⟨g, hg, hrd⟩
          simp [inputSupps]; omega)
        (by
          intro j hj1 _
          exact inputSupps_noread n j hj1) C.output hout2 hout1
      have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
        (agree_inputs _ _)).2.2 C.output (by
          intro k hk
          have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
          simp [Function.update_of_ne this])
      rw [← hevg, ← hevg]
      exact hag
  · exfalso
    push Not at one
    have hread : ∀ g ∈ gs, n ∉ g.inputs := by
      intro g hg hn
      obtain ⟨q, hq, he⟩ := List.getElem_of_mem hg
      exact one q (rdI q n hq (he ▸ hn))
    have hout : C.output ≠ n := fun e => outc false false (e ▸ statN false gs)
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

end PEqualNP.Outside.V_meta_76573__k8

namespace PEqualNP.Outside.V_meta_76573__k8
open PEqualNP.MetaComplexity

theorem mono {m : ℕ} {f : (Fin m → Bool) → Bool} {t t' : ℕ} (h : HasCircuitSize m f t) (ht : t ≤ t') :
    HasCircuitSize m f t' := by
  obtain ⟨C, hf, hs, he⟩ := h
  exact ⟨C, hf, le_trans hs ht, he⟩

end PEqualNP.Outside.V_meta_76573__k8

namespace PEqualNP.Outside.V_meta_76573__k8.PermInputs
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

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

end PEqualNP.Outside.V_meta_76573__k8.PermInputs

namespace PEqualNP.Outside.V_meta_76573__k8

open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def fw (c : List Nat) : Nat := List.foldl (fun a x => Nat.lor (Nat.shiftLeft a 64) x) 0 c

def g0 (x : Fin 4 → Bool) : Bool := (65192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def B0rows : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]

def B0F : List (List ℕ) := enc2 4 4 (rowFun 4 g0) B0rows

set_option maxRecDepth 100000 in
def B0cK_0 : List (List Nat) := [
[0x8360000001a83406,0x6000000000000c80,0x0,0x18830000000,0x1782e,0x5a0b00002b0540a,0x41400004e0981282,0x4000000118000000,0x44000000,0x420800f80003c,0x740e01b0000680c,0x81802e0000001602,0xa050000000260480,0x880002003c0700d0,0x1802c0500901001c,0x300500800c01001],
[0x800000000000000c,0xe000000660ca0000,0x0,0x190000630c4184,0x300000000002f85e,0xba000000000b816,0xc2d0000b20000000,0x0,0xb015c000,0xac1542a0530a4,0x144000000a013c27,0x4d0980002584a09,0x2120238460000002,0x2844086108208000,0x1001f83e07a0f0,0x3b0740e41c037],
[0x8000002380000000,0x0,0x0,0x23400000000230,0x8b11422444087,0x10c21,0x4420831040000008,0x10002003f87e0fa1,0xf03d8000000003d0,0x790f00003b876000,0x3a8740e61c838,0x8000e00000006f0d,0xc1b43606b0d41a40,0x68000000000000,0x0,0x0],
[0x8b5000000000b416,0x6000590b10000000,0xb0000000578ae1,0x5a2b0558aa1522a0,0x5380000000053000,0x14a2900000000028,0xc000000000000000,0x0,0x288000,0x50800140,0x27c4f00000000000,0x0,0x2740009c1362684,0xc89812e000000000,0x2584a894126000,0x1242444808f],
[0x8d91b035c0000000,0x358000000000006,0xa8001a8000000000,0xd31a4000,0x688d019e00000000,0x0,0x670000000000000,0x668001980,0x0,0xcb000328648c818e,0xc600000000,0xc5188000618c200,0x304000000003000,0xbf17c2f45e0bb1,0x74000000000002e4,0x5c00016e2d800000],
[0x8001f4000000001f,0x23e07b8000003d87,0xa8f41e6000790f11,0xe03bc000ee1da3b0,0x758001d43a4740e7,0x398728e41c600,0x710000003847000,0x3,0x7c000000000006f0,0x0,0x0,0x0,0x6e8001b80000,0x0,0x0,0x36c000da],
[0x8000000009180000,0x911210004800,0x23e4788e91c2,0x364680011923045c,0x8b11522800000113,0x4488880000044,0x8780021c0008680,0x21842c851092104,0x1c0010620a410818,0x0,0x81,0x2020000000000,0x2003fc7,0xf0fd0000007e0000,0x7d800000000,0x0],
[0x80000051ca314528,0x800000143000000a,0x11412804fc000000,0x4f80013d2784ec,0x9d1392704dc9b000,0x4d49a13300000,0x4c89880,0x0,0x980,0x4bc00000000,0x0,0x12e25a0009612b25,0x4000001290004a00,0x939262,0x4a00000000000000,0x124],
[0x8000000000000000,0x5b8b696c000000b,0x5800000000000000,0x0,0xb51690005a0b3966,0x2ca000000002c858,0xcb10002c25800000,0x2be578ae95c2b60,0x0,0x0,0xad0002b200000,0x1582a,0xe558aa95400054c0,0x2a4544a814f0,0x53800000000534,0xa614b294524a4000],
[0x8000000000000033,0x2660001970006580,0x32a000001943,0x26648c8990000000,0xc798e000000c698c,0x3166280018931061,0xc00000000618c280,0x30860c000000006,0x800000302600bf8,0x2fc000be8002f8,0x5ec0017a2f25e000,0x1770005d8ba9742e,0x600000000000000b,0x91712e05bc000000,0x0,0x0],
[0x9b40000000000036,0x66c8d89b00006bc0,0x0,0x6b80000035a6b0,0x1ab000000d5000,0x0,0x0,0xd49a80006,0x9c001a634a690d19,0xa2000000d0800340,0x0,0x33e6780000033,0xa000ce0000000000,0x0,0x0,0xcd80033400000000],
[0x9ea3d2000f41e700,0x1e60000000,0x0,0x3ca790,0xf1800000788f09e0,0x3be778ee9dc3b676,0x8ec9d83ae758ea9d,0x400074ce91d13a07,0x3ce71cd39872ce51,0xc939071c0000038c,0x714001c4386708e0,0x800000700df80037,0xc6f4001bc3766e80,0x6e4dc0003,0x6e6d8000000006d4,0x0],
[0xa1142083d0700000,0x1068000000010,0x620b000001052094,0x1000103a0640a811,0x1a02402001001ff,0x3fc000000003fa00,0xfe0000000000000,0x7,0xec00000000000000,0x0,0xfd1f900000000,0x1f80000000000000,0x7dcf,0xb1f53e87ccf91f13,0xe07bcf70000007b4,0x7b0f5800],
[0x8000000000000000,0x2390000000,0x23846e000000000,0x1,0x1b2350008d119a32,0x8c51822f00000,0x11700000000116a2,0xc4568a8000004528,0xa00022744c000000,0x0,0x112,0xa240000000022344,0x4001108004400010,0xfa1e43a8700021b4,0x348650c00042e859,0xa80042884d09000],
[0x8000000000000000,0x0,0x2654c8000000004,0xc6000002624c2981,0x2fa5e4ba0012e000,0x4b69692ca584ae00,0x12b0000009552a25,0x34a49452800049e0,0x24e49a93125a,0x4a0009240024848e,0x91922a4448600121,0x2414808fd1f00047,0xa8f11d8000000000,0x0,0x23a000000,0x0],
[0x8000000014480000,0xa2143a860000000,0x28550800141a825,0x200000280000000,0x27f4fc00000000,0x4fa0000000000000,0x0,0x13e0000000,0x13d8000009e8002,0x794f09dd3b000000,0x0,0x4ea9d0002734e,0x49c4002704de9b80,0x4da000000004,0xd89ac0026a000001,0x34a684ce99800000],
[0x800000001552a900,0x0,0xaa0000005,0x4e0000000054ca94,0xa9000000,0xa8d5100054200,0x2a053ea780000,0x0,0x53a000000,0xa714da9a000,0x14c800000a6000,0xa5d4b00052,0xa00000294526a480,0x522000002900,0x28f51c001,0x46800000a3145a8a],
[0x8000000000000058,0x8000000000000016,0x1800000000000005,0x8400000000000b04,0x0,0x5800000000000000,0x15f800000000002b,0xe57a00000000578a,0xed5d0000000015ca,0xb8000000002b756c,0xad55a2b3564ac400,0x56,0xabd57000000ab40,0xab0000000,0x0,0x2ab],
[0xaf75ecbd57a2f300,0xbc97,0x8af05debb976aec5,0xd6ba974ae85ceb99,0x72ae45c6b8970ae0,0x5beb796eadc5b6b6,0x96cad85ae000002d,0x65aab5169800000b,0x4968ad059e000002,0xce59ab3165800000,0xb296480059000000,0xb1c0000000,0x0,0xb18000000,0x0,0x162800],
[0xb3065ecb996b2c00,0x195b2a652ca19,0x3b26000000000000,0x64ac91,0x91b22642c818fb1e,0x63a0000000000000,0x31,0xc636c68003196300,0x18b800000000000,0x31662a,0xc5189b12622c4187,0xb0e61ac3185b0a61,0x2c2183b0660ac118,0x1b02000000000000,0x180b005febf9,0x7eafc5f6be97caf8],
[0x800000000000006a,0x4d45a80000000000,0x0,0x0,0x34f,0x69c0000000000000,0x1a680,0x1a60000000,0xd2c000,0x0,0xd29a4b4868e00000,0x34668ad11a1b4200,0x1a0b4067ecf99,0xeb3c0000019db3a6,0x72ce19bb36000001,0x9ab34666cc998800],
[0x8000000000000000,0x0,0x0,0x0,0xd6000000,0x0,0x357000d580000,0x1aa8000000,0x1aa0006a6000000,0x0,0x0,0x0,0x0,0x0,0x0,0x0],
[0x8000000000000000,0x0,0x0,0x0,0x0,0xd880036100000,0x0,0x6c0000000000000,0x0,0x0,0x35f6bcd7400,0x0,0xd71ad8000000000,0x0,0x0,0xd69ac800],
[0x8000000000000000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],
[0x8000000000000000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],
[0x8000000000000000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],
[0x800000000000000,0x0,0x0]]

def B0cK : List Nat := List.map fw (B0cK_0)

set_option maxRecDepth 100000 in
def B0cP_0 : List (List Nat) := [
[0xbae762ec9dabba54,0xcd90039a71506959,0xb1a366b2b9420a40,0x62854989f51c6a5,0x8ddba31d6e4c32aa,0x6c4ad56c1b15afee,0xd6a8a3506000d72b,0x2358ac0d52ae754e,0xc5d93ba54caa1b18,0x73522a4d3b3734a,0xcd8d1b3595ca1052,0x3142a7c4fa8eb8,0x466edc98755802c5,0x1a830006b9591ac5,0x606a9573aa762ee8,0xd82b454caa155362],
[0xabc75eae5d6ab775,0x6ad7142b1c46ac98,0x71bac4aacd57ae33,0x56b88032c968480f,0x13ab4562b94d6ae4,0xe3cb641d2cd6ec90,0x159ae735eb9ba92d,0xa0dcb470fabac42a,0xef0dab6c3aae315a,0xbd001e1db280734a,0x29cd1b3595ca1052,0x313ea5850a8b35,0x2c68d3b18b7a652d,0xb181550d8cd8ad7f,0x76b5451a830006b9,0x591ac5606a9573aa],
[0xb6f56b8a1b500075,0x6db96c7bb6d20015,0xab6d5afeedb48003,0x62db16b7bb6d2000,0x51b6b591eedb4800,0xc50da96df876ca00,0x3ddb695a9e1db280,0x4feda169f876ca0,0xbdb675a5e1db28,0xded99424af14c,0x290019a200e27d52,0x8a150e6a58c9a762,0xe6958b5c73436d0b,0xd2a66c86c56bfbb5,0xaa28d41bbe588eed,0x613b457eecd5f3b0],
[0xb7075adbc51b6b00,0x6b1581aa55caa15,0x52ac13c291be2c7c,0x50da8003c86f6b1b,0x1436a000f19bd2c5,0xc50da8003c26f2b1,0x31436a000ef9bc2c,0x3c50da8003bc6eeb,0xb1436a000eedbb2,0xc1c50da8003b86ea,0xb031436a000eddba,0x2bfc50da8003b46e,0x6afb1436a000ecdb,0x92bcc50da8003b06,0xe2ae71436a000ebd,0xb82b7c50da8003ad],
[0x9a967069d9b9a566,0xc6c5b60003586a95,0x32a835caa9560a56,0xfe02d56b21556c81,0x54b1f35cc9d5ab6d,0xf76da7c3b65000ac,0x1572a6564df80527,0x92e29dcb82752de9,0xccb727f6d00013e2,0x7ab38df5921ae00e,0xac8059a919c69c60,0x1a5168a9cbd1a315,0xf2fd4f4b75252cd4,0x55b550f2c5430a00,0x7eedb49b16d8ad5,0xb6bbb6ececdb93af],
[0x9aa55ca99541ae70,0x601cd48a9346cd4d,0x3b3734acda572841,0x4800c50a9fb8466d,0x5638113ee00d8b6c,0x756db851b6b776dd,0x8001ac5606a9572a,0x65506b9553826f82,0x95bf89f700000d62,0xb0354ab9532a835c,0xaa95638100e68c6a,0x9a518a6a45d1a717,0x3309524b852b2d14,0x69b16d8ef9bc3b46,0xe6ec1b88003586a8,0xd709f70001cd1b35],
[0x9a514e68d9acae50,0x8290018a15166a58,0xd1a76316d8c0aa87,0x627dc01af708e48,0xd9ab26fca9cd79b1,0x6d8eadb70a36d6eb,0xdb87bb6d2000d62b,0x354abae7b8555b3,0x286f0a4648f19bd7,0xbb6d200159b9335e,0xe10039a715068d9a,0x9a566d2b9420a400,0x6285499a96376e8c,0x72aa70427dc01b16,0xd8eadb70a36d6ecd,0xb97bb6d2000d62b0],
[0xb86000515c42ceea,0x6e180003b70e018b,0xa86b2e61a8b88692,0xde1a23d23b0d4008,0x36a7e72a385bb0ae,0xe2d00d700734629,0x8d4b3834ecdcd2b3,0x699aac257284148d,0xf04faab55a6c9559,0xb15526c2e7b85b38,0xdf557ae3356b893d,0xadf2eeb7958ae535,0xab913eae12f2b838,0xf2d92f6d9c37b663,0x62db1e437b756db9,0xe337a001d4dc3007],
[0x83b70e925c480068,0x6d792323e4800f1c,0x70010728e41b9ffa,0xcc4c2a5908076e1c,0x3436bc0f121b8d,0xa5057c13f5ea4f,0x579945711d4dc300,0x2745091fb8c0041,0xb52906b4772003d4,0x7b0d01bdb30000e0,0xdddbe16f7160293c,0xb134eec493ab114e,0x6c40bc3264feda3c,0x3b65ea6e18002b03,0x589e93e38a5a1d4d,0xc3000492e2567f53],
[0xa415ed11c1b83b70,0xe925c4f5370c001a,0x1a460788f89fb920,0x20e5088373fd130,0x2344706c0edc3800,0x686d201e13d72200,0x41ca1106e7fa2604,0x588e0d41db87000d,0xda403c276e40029,0x410b44fc2693d082,0x4ec1d94365f15d15,0x44f43912d0744941,0x6515c400068ad1da,0x5b5348c0f5c78010,0x728e41b9ffacc4c6,0xa590948802521b8d],
[0x93b72050d8014571,0xedc3f5370c001a,0x1b4848e0e01e3967,0x284f5c893b7200f5,0xc7800686d15a3b4b,0x6a6d212339501291,0x57fa435fc9057ea3,0xf5f8509c9f5370c9,0x25c480048c0f1a19,0x3a278e5004a455f6,0x90d7d2415f250002,0x93f7248fdc624971,0x3d4dc3145710001a,0x1a460784e89e1427,0x2680aa5909070005,0x2200906e7f921af7],
[0xc4740a0f1cb03942,0x491484a432109048,0x3a3f20d5408c54a2,0x16919cab140fcc38,0x3617600cd24a6352,0x2bad28a834628ad1,0xa03422765c434d8,0x54a363932d864ad6,0x9255804875f91e4,0x7a4761a80106d4a4,0x5d43e9730f85bdc5,0x9457105edb386f6c,0xc000383776f2dedb,0xe37f70e5e13ec817,0x2e014a083827e0de,0x231fe06c0049eb91],
[0xd4b2155448b94571,0xedc3f5370c0018,0xa30e686cb1a42477,0x36014a1849282cb8,0x9fb2d27acb09db2b,0x898850a2b88000c5,0x1a423e4809092203,0xd734018ba8a42e62,0x8e4ca7d0d800835a,0x3b8f6e60bdb670de,0xd98000706eee50b7,0x1782e05d9cc8062e,0xa1acb986a2f6d9c0,0x16e2f05c0bb47b7,0x30014a183a282cb8,0x9fb2d27acb09db2b],
[0xa348a08862621428,0x6cbc1e39c48ee6da,0xb96969a55da494c6,0x5a295a113bb269c6,0xc4a60b0a94e4ca7d,0xafc8fc3600261e1b,0x435a3b28ae2037b6,0x60001c1bbb7c700e,0x29ca27d2eec523d3,0x9d7284f5c893b720,0x1a1b4848c0f1ce,0x52820e09f83788,0xc8081c00127ae449,0xdb90286c001eb9a4,0x8a4cd2193206e7fd,0x2091447e44eb4934],
[0xb4541716c2fc4807,0x61bdb30000e0de5c,0x527d07a4edd00052,0x821689f84d2860ea,0x2ba2a89e87223a05,0x6a4575a51506844e,0xec7265b0c95abf23,0xc0d400836a53b085,0x31a421489ae78a2b,0x880ded98000706ee,0xdf1bfb874fac5187,0x83d2784e9cf80528,0x6124a084827e11ca,0x2b88000c509e13a8,0x9ae780293b0be4f4,0x289410904fc23c5a],
[0x80539800cdc10d5d,0xc42d759095d34707,0x75171c443d658073,0x9dc7d6f06f6cc000,0x383797145dd8a30f,0x416e8c0421120a83,0xc8220d20682c8100,0x4254d1d10020da9,0x8035a4ab1055ec19,0x45698885a3a0e8a2,0x14625041278e7c9d,0xba00ded98000706e,0xede5bdb7c6fee01c,0x3b8a4fac518783d7,0x4200836a710d690e,0xc9169b02501ab234],
[0x908010e980000537,0x202594c1301a00cd,0xc00000cc3d065162,0x12e940106d4be1ad,0x24c841151fc3c318,0x3c0c4ce3c1d03f05,0x80a10800841d9400,0x8000014e60033704,0x357790b5d947077d,0x171c643d6580739d,0xc7d6f06f6cc00038,0x37b7005dd8a30f41,0x4835d20020da9c03,0x5a4291c26e3e8726,0x447d5889c184e0ae,0xa01001000083004],
[0x9767325c43dc8172,0xe9f19316f717d4dc,0x30005601c0d63776,0xf2dedbe37f700e1d,0xc53942f0ea40210d,0x3241d9410b65506,0xe78006284390520,0xe210025d40042160,0x6083b2883073c043,0xa6212e9486af0a2e,0x39087acb00e73800,0x314e3cc3d0520c41,0xee9c06106009048d,0xc90b5da010000033,0x70435785171c843d,0x65800e3c01987a0f],
[0xbbb6eced1b9bb36e,0x4ec1b8baf6e0eb5b,0x7bab6ddeedb48003,0x5eeac0527d62a9ed,0x8a2796269dd89275,0x6229cd88178753e1,0xdb2a7f6d0000381a,0xc6eede5bdb7c6fee,0x1c3ab0714e51d50,0x42160388380c824,0x6e486af100800004,0xba8212e94019b8a2,0xe3950800841ee9d0,0x6ba4416e8d8706c8,0xf4e7509acc21eb2c,0x39cee3eb798a87f],
[0xbad2f6d9fc3b6500,0x1c139bae0149f58,0xaa7b6289e589a776,0x249d588a736209fd,0xb47876ca00038179,0x75ac9fc3b6535eea,0xc002b2758ea9ca8e,0x1716369c30d27023,0x29bf0c46fa2fdbd0,0xb86f02cdbb0ae35a,0xce838b4099aac261,0xaa797ca825ca9896,0xca525aa90964a325,0x828895ca10523245,0x64df958b2355ec89,0x53b1e790deddf378],
[0x977560ce9a10ac95,0xca11d5b6e0016c85,0x29ad76000c50a811,0x4acea570ad358c99,0x589776848101e2f2,0x47c026d9978482d4,0x9bba3b0d40084faa,0x50da9c6e39a748ed,0x5522b54486d4e238,0x358f61a2c91642f2,0xeb451b6b756dbba9,0xb86492e25593ac0d,0xed99df3780001c13,0xe2752de4edc53af0,0xc5bd809776165d5,0x839736085c581179],
[0xdb4301730d75cb35,0x76ccbc37848ae413,0xdb8f4f2ddd1f86c0,0x4aacd1aa73421ad,0x375c6350e29d793a,0xa50db01416b84f,0xdac13d6af25050c9,0x313b23c4b47c0df1,0xec3416e00c5dd861,0x756105cd82971607,0x65cb557f26c5e5d6,0x9b16d86bdd5bab6d,0xc28db5bad6def09b,0xcab27581bdb31457,0x11d4dc317b6cfe1d,0xb28000e09f13abb1],
[0x89291c9ca4626c0d,0x800835a502eec34b,0xab092e6c1ac9965b,0x22582c29472f2eb4,0xbdb670ded9bc3b65,0x1c1beb897169d,0xdd997655cce5870a,0xa35401cd48a934e2,0xa0d28a734629a572,0x84362db0d7bab756,0xdb8005b2358295d9,0x17655cce5870aa35,0x401cd6bb0346cd4d,0x4b3834ecdcd2b369,0x5ca1052003142a1d,0x549ad13eaa5569a9],
[0xc5e46c8fdc61436c,0x2505af249713d4dc,0x3145710000bc27c4,0xf65cc35b5b274d34,0x1e03776e5558c0c6,0xb1297a5c29770266,0x1da373564eb00027,0xb90a1ac509abb78e,0xd80083746c0e5040,0x3d40917c32448077,0x11c1a83b70e001a1,0x3446b64edda96c64,0xc36ecba7798caa9c,0x79ac784de5593ac0,0x9ee4986b1426ae,0xe53b400c5bc4b171],
[0xc810f91f4382b064,0xc515c41b16d86bdd,0x5bbb6eceddba3b36,0xe4ebdb83ad6de28d,0xb5bb06e2ac9d6753,0x70c000bc27c358d0,0x85227b2e61addd00,0x106eedc1db870005,0xe13e27b2e61adad9,0x3a69a0e01e3b900a,0x4fc2b93d08d14d11,0xc4d422515c400028,0x509a434e2740e5d,0xc00948ed6d21af72,0x7c015229204824b8,0x9e865aa887ab1237],
[0xb86076e1c001784f,0x89ecb9b4947c0f09,0xfbbc00a4fc1b93d0,0x6c515c4000280508,0x9d4477760149f837,0x27a0da23204078ee,0x41cbb869865ade3b,0x6276ed5ad1aab94e,0xd0d5007352339a79,0x9934e300d28b4346,0x2be5fa9eb7ea6e5b,0xa92966a2a58a8614,0xda297e6926284,0xfa8eb6a5fedc98b6,0xf2909bea4f286d84,0xa0b5e92427e42087],
[0xb77760dc451b6b0d,0xed9ba9b860001c13,0xe1ac6842913d9737,0x7c0252192748e475,0x2291cab88b6a921a,0x700041ba16482bd,0x22c85c89e1309e00,0x527eef01ea0488ee,0xed1fb8c286d84a0b,0x5e492e241db87ea6,0xe18a2b880005e13e,0x3424f65cda5b496a,0xac589d3bd22c9100,0x4d5042691dad0380,0x20dd07a435ee905,0x7b44d08e925c4f53],
[0x9aa148f000189f50,0xa295424b01632bc5,0x50a36d6eb5b7bab6,0xdc001870a0b6ac44,0xd5bbf27cc4458d80,0x48f2c542b782ff6d,0xbf34476a4e9deb1,0x7184d50cfb483132,0xdd489aa701711515,0xb851c278018a1526,0xd28c835a3556e8c9,0xdca358df92c38e4f,0x1b00106b7752484,0xfc821051f4382b06,0x4c5e5d6bad6deac9,0xd63b36e46bdd5bbc],
[0xc130180000330e62,0xc8c83bc411e5d80,0x348a4d25d5999716,0x625bd9817b6ce000,0xb917863ce1939274,0x4f01c5e180735233,0x8d38c034a2d0d18a,0xf97ea7a5ba92966a,0x2a58a86140f00d6b,0x1d362db0d7bab776,0xdd9d9b7275edc1d6,0xb6ff76da4002b114,0x86a9e13b235aec00,0x5b214af05c009e0,0x66b58e9af75628d,0xb5fbb6d2001588a0],
[0x906210f1c042115e,0x283d7820d5de82d7,0x710c00842de2a135,0x9843d65f1f5c4000,0xd5b2314841884008,0x78c00c50a9213ea3,0x65b0c296a2ed8b1d,0x362a7368e8f10080,0x1080080067b907a,0xed41abb105aeb84e,0xb60d01c83206109,0xacc00eb2b8fae214,0x6dadd9b72760dc40,0x1ab6462900410b7,0x8a000019ee00a6f8,0x49bb84e0ae0a010],
[0xa7d2989e4ad27729,0xa9d4a127327b65cb,0x5d8529363cadd872,0x9d60ca1d8127c000,0x52310624c518b31e,0x64ce19beb8f6846b,0x1a4a7b792018ba87,0xd2e2278b789d9009,0x52492790d8008bbb,0xf0e2f0c35a502f2,0xc50bdb670ded9bc3,0xb65000c79c337d71,0xe9eec25964e49d13,0xc1727900108680f2,0x1603a091bb010f18,0x1ab21cc8c5230e],
[0x800684d19a713a06,0xc508a03cd1e28400,0x451c39a83d76a0d5,0xd882d75c19030010,0x10a008024ec10d,0x3a4240d90703400,0xde5a1359843d6580,0x75940018af1e62f0,0x6de600421206c838,0x1a21a06485818834,0x7460c1c8000c558b,0x90e006f2c0106d4b,0x1ad278714832084,0x14810f91ec3506f6,0xcc001bb37e6fa5cd,0xe53be0e2cc8b93c8],
[0x93a692c981bbd100,0x20f51a8394011683,0x1c46074509e69417,0x9c0edc3800684d19,0xa7352274c8dabb0f,0x6cf41555cb35628,0x1b8f4ec27d5459,0x72db31c6e3c26f2a,0xc9d60a36d6000520,0x6b4fa6b5ad3cf002,0xe51383d4091582d,0x4470700edc380068,0x4d481b14179c0149,0xf85727a10629a238,0x968301c00107a812,0x23bbb28ae201db87],
[0xaff486bf920afd47,0xebf223839284f358,0x7bd0282f381bbd2e,0xa6e1924b89000d6d,0xa134669cd489d349,0x646d5de9b0048c02,0x4a100548a4592092,0xe4864ad1f92927a1,0x941ea152821209f8,0x47aa0842b1237abc,0x8c22f23689883fa9,0xb86492e24a2b8800,0xd6c9d3496ae0dde,0x90052861989e8652,0x821209f8478bc8da,0x2620f28ae200035b],
[0xd840dac40520a17b,0x19d900a7120,0xe81f82c050840042,0x1af58049f62160b4,0x87acb00eb2800323,0xe3cc488331984ef5,0xc042115e283d7820,0xd5de82d772135980,0x38f00821af5804a,0x476009157fa49713,0xd4dc30000788f921,0x240286f54d3b8b4d,0xf719535932d130c6,0xc2b2758ef9bc0003,0x5a9f4358a16acf51,0x802460120f502245],
[0x87e62a7268e8f142,0x21078fea547bc0,0x100041aba8029c40,0x126ed05ae982c052,0x980d210f1c83bc4,0x6261e58786d35401,0xe3fa4c8f68f4d48c,0xe34e301bd98534a2,0xd0d18af6ee5e65fa,0x9e96ea4adba8b966,0xa2a58a86b66a0909,0xacc21eb2c03acae3,0xeb79593ac760dc4d,0x8b6c35eeadddb767,0x66dc9d7b7075adbd,0xd5b6e000c8cbb9ac],
[0x9c600a6f8019b761,0xcf120b8138280420,0x980c20cf6989bd96,0x30318d5380970a54,0x3acae3eb78d7bab,0x768dcc003232ee1b,0x4d631014827ded9c,0x82a048043c62140,0x108682e2120b213b,0xd721eb2c00323e3c,0xc40521ab632c4883,0x3da30b6dd44b7a49,0x92c85b47e0f2ac9d,0x63af6e0000bb86d1,0x3e6ad89bd93176e1,0x47b7d4a92d45dc81],
[0xd7f47d1ed1eb4829,0x6e1ccf1a919ce0cc,0xd37f32669c6037b3,0xa6945a37930068c,0x57b772f3611ec5c3,0x53f2fd4f5bf5376e,0xd49cb75256dd45cb,0x35156d543cb150d6,0xcd410a000627ded9,0xf59601d6571f5bd,0xd4dc32b2758f09bc,0x9b16d86bdd5bbb6e,0xceddba3b36e4ebdb,0x83ad6deeadb70a36,0xd6001919774fa1b4,0xd6310148f7000009],
[0x9774fa1b5532aa35,0x8c41eebd507a86d2,0x1afe482bf51fafc8,0x9e13ca13cd282f38,0x1bbd1276ed5ad16d,0xb2c9e5c71abb94aa,0xa638db926281939f,0x7004000029c40127,0x821583083a07e0b0,0x14632f68843c720e,0xf11a995e69e565a5,0x95162e215a394662,0x61e5a29416864f18,0x786db1e9a0d5007b,0x16992c3a59906962,0xc1a4d8fe932c0a46],
[0x8000da9f4d68a190,0x92e1f00b1962a14d,0x538013c00c52bde1,0x42a1d5697c5525ee,0xda1806f09163e073,0x620f75593ac146da,0xcd7bab75adbc0017,0x74fa1b5533235546,0xb1ef8d7354dfe61a,0xa735eeaddf378000,0xc8d532aa358aa156,0xa57bc01cd58b035,0x22a4d28a7346cd4d,0x3b37960a22572841,0x48f70d8b6c35eead,0xd6b6f756db800323],
[0xbe5000024f08053a,0x70701041a0384280,0x20033dc434171090,0x580000310e62cc8d,0x8c90684cf91ea83d,0x43690d7f2415fa8f,0xd7e44f09fd4dc300,0x694c58a1be3356e,0x3d3cdca55565cb6c,0xc71b8ac9d63c26f2,0x36a7d35a28649,0x35a7c4f4c9dbb500,0xc8da134468cd39a,0x9357692d6df0a61b,0x12559c019769a326,0xde297564eb1da373],
[0xbaf6e0eb5b78a36d,0x600188b481496e1f,0x3a8d96a2f44f0033,0x58f7c50a9f55668d,0x539a1b8467ae31a8,0x70c99dc527091c26,0xdd8371146dadddb7,0x6564eb0001776472,0x2da40a44fa1b5f30,0x84223e1078f4a40,0x77a8f9d400800001,0x9d941aba905ae983,0xa07c8400421af580,0x49f62160b6133e44,0x26b3087acb00eb28,0x71e62cc8d8c906],
[0xb6c35eeadd5b6e00,0x5dd91b15622c3a4,0x5b487d200835a500,0xdaf9ac294b4f8029,0x3db0f0e2955be18b,0xb70f9d3cb0e4eec3,0x53ab0c4e6c2c37b6,0x64feda3c3b65564e,0xb000177646c4640c,0x8b690291f400735a,0x2f4d48ce34e300d2,0x8b43562c4d18af96,0x8a3e5fa9e96ea4a5,0x9a8a962a18500031,0x3ea38d8b6c35eead,0xd8371776dd9d9b72],
[0x9fca68e8886bd642,0x6b3087acb00e7d18,0x70aa65a37c04b3ee,0x3eb8991bde35401d,0x569755565d154973,0x54e5c8d68be3522a,0x4d38a834a29cd18a,0x6b64f0666ab096aa,0x4257284362db0d7b,0xab790dedd8371756,0xdb80034914afa909,0x5502300e1cb24673,0x80f59fb421586b00,0x39ab1546a4549a71,0x50694539a314d2b9,0x420a47d12003f9b1],
[0x8060e2954ba87d2f,0x6d9c001762dc5c0b,0x937d902fb80316f1,0x2c5c44348e4dd211,0x2e06a0041b5f6179,0x75a1c53497511c5e,0xdb386f6cc001bc37,0xa70ce2dc09722ed2,0x29f68062e21d8b78,0x6f8fe9323ea452f6,0xd9c003786f45c8bb,0x1742f01b5f600421,0xa03c8580e2120348,0x380c00043a09beb0,0x842c0710901a41c,0x641236e00800005],
[0x94179c0dde91437c,0x64eddab4b2a2d1ca,0x3345282d0c9e3173,0xa49f00551f1ea9ec,0xa4a10010c54e435a,0x1b8d586c3531a283,0xd768020006b1c000,0x93ea6ac6b20d5d88,0x2d75c2705b0640c2,0x1359801d654c6551,0x309522b2758eddba,0x27f6d06bdd5bbe6f,0xf09bc8004e41b6c,0x2a744ec9e2bf09f9,0x7d602c1586e3c42d,0xa4804644fbdd6978],
[0xa99b145665d0cc69,0xcf85ad0dc6ac361a,0x98d168e519a29416,0x864f0d63804f8028,0xd58cd4f64e98e9e5,0x61c6ec040000067b,0x9913ef84e0b61002,0x200eb2a632a8984a,0x925e29c564eb1dbb,0x7435eead3fb68770,0xdd5df378784de400,0x2720db6153a2764f,0x15f84fcbeb0160ac,0x3412e3c42da48047,0xe0669c1264b7ea66,0xc5159974331a73cd],
[0xbe16447c9ad0dc6a,0xc361a98d1a543fda,0x394668a505a193c3,0x58e01080084f8028,0xd58bb41ebb53d94f,0x62af30049fd62c74,0xd961fc008fc106ae,0xc416bae180348340,0x729a3a2426b32632,0xa8984a925a28d564,0xeb1dbb7435eead3f,0xb68760dc5df37878,0x4de4002720db6153,0xa2764f15f84fcbeb,0x160ac3412e3c42d,0xa4bf1334e09325bf],
[0xdb550b600a0cb016,0x4ac9d63ad6de0013,0xe86d35a27da2bf60,0xa24f1cf45043b131,0x78367e8001a4b42,0x68cd39a9142628d3,0x49d3f579a505e700,0x684d19a73522844,0xe81b3f479c501e68,0x377a44edda800692,0xd09a234669cd48a1,0x3576b6fcd931ad17,0xa9f4a5ab1313d4dc,0x3000b725e2c2cb56,0x90fc8cd3824c96fd,0x4cd8a2b32e86634e],
[0xb4669cd48bbb1262,0x8508041097f65e5b,0xb23eb66a02bf13c9,0x5c2b5593ac756db8,0x27d0da6b44fb43,0x7f4669c1264b7ea6,0x6c5159974331593a,0xc76edd00027d0da6,0xb44fb4f7f2615bd2,0x4db6ea26c1146964,0x2dd593ac75edc000,0x27d0da6b44fb477f,0x679c3268b86a76c,0x715e97c345593ac7,0x76dd80027d0da6b4,0x4fb537ee601bc246],
[0xcbb5356ed49cb752,0x56dd45cb35156d54,0x3cb150d6cd414af5,0x304df590f59601d,0x651791005c43d96f,0xf45edb3ab2758ee,0xdbb3b76e8ecdb93a,0xf6e0eb5b7bab6dc0,0x13eb49900df436f,0x1e2146b450bfc7ea,0x4eddab4c190d69f1,0x4b87c124c5048511,0x2c9cfbb193b20080,0x53890ac1841d0,0x3f0580a0004fad24,0x3680635a285a1344],
[0x8004fad264037d0d,0xbc7a095352146b5f,0xebd106cfd09dbb56,0xb4f8a498a064e7dc,0x100000a6fa1582f,0x82804083004212fe,0xc86bd60126eca1be,0x362a1fd8887361e1,0xb58987962e214bb0,0x62ea23a45a672e6,0xf2a41a588fe9323e,0xa458f68f5c399e6a,0x6345a78cc6fe64da,0x58c36f6615a38b76,0xf2601a28b26ee5e5,0xa18adb86a7e5fa9e],
[0x8a40dbc784f9ab63,0x2c8c1e9417fe8562,0x604a078f5521afe4,0x82bf51fafcea6e18,0x34962a50dff000,0xa7f0019b765a19,0xd87039012cee32a3,0xa88c8101e3d5486b,0xf920afd47ebf0a13,0xf36c0381ad0dc6ac,0x361a1bfa69efe5a3,0xbf86a6fdda2bf699,0x8aba632a8984a904,0xf003142ff003aca1,0x4afaba9b86790ded,0xe137977cde051b6b],
[0x93e00b11ddd9417f,0xe4f42313b08b1350,0xa807594295f53af6,0xe0ac9d63ab6dc515,0xc40004fad2436f1e,0x13e6ad8cb232840f,0x6003c420cf69898b,0x66222c5878ab966a,0x2658a8595ea02db1,0x85b68602d91796f4,0x935bc2466ec8fac1,0x146b00506bf13c68,0xc835a220a6848122,0x58438920fa238380,0xeb29d7b7075adbd,0xd5b6e564eb00027d],
[0xa813522a4d38a834,0xa29cd18a6768dcc5,0x1b6b362db0d7bab7,0x56db8000a46986aa,0x57c037765041c13b,0x6a000a1447804f1,0x833da00eb2b8fae,0x2000290d5b19646c,0x3989310802f10833,0xda6262d988bbf966,0xa25878abb6c616da,0x18095ea0050a826f,0x4935bc246b645e6c,0x1146b00505bb23e6,0x8c835a220aafc4f2,0x258428920f5a1204],
[0x8bd97ea7657a8098,0xcaa2612a4b78a5ad,0xc28e968a3487acb2,0x8ae21593ac776dd9,0xd5b6e784de5df378,0x768dcdd837100050,0x923009e3c9ee4048,0x40db6cee19ad13f0,0x18018a56fe27dc00,0xa36d66bdd5800354,0xa99542aa558280d6,0x40500c5c59896f66,0x5d5999736645edb,0x38004e49d13b1762,0xf09e038c0452b2e4,0x6409e0066b0038a1],
[0x83d67ed25f54ae50,0x82900189f80c6b20,0x28a1504ab4baaab2,0xe8aa4b9aa72e5708,0xcf5b22f2e1933b76,0x47ceadb70a36d6ac,0x9d60002846a92300,0x9e3c9eebfc809092,0x2c36c0779c0dde91,0x4000a4eda793d6a0,0x4fda890c00842c10,0x10902e41c0b41d3c,0x3064e83182a8c50a,0x4d884c36112a3531,0xa2d0c56b5a1b8d58,0x6c38032edf0c5b48],
[0xa8fb86a7e5fa9e97,0x6a6a59a8a95ea04d,0x638314000d58bc21,0x3ea395397a552604,0x52bc1b7262eda97f,0xb6e612d99786fa93,0xdbca426f6925bba3,0xb0d400836c079142,0x3a428889021f63f8,0x778fa1c487acb28a,0xe21593ac760dc5dd,0xb7676edd1d7b7075,0x6db8d7bab146dac3,0x7b66000508d52460,0x12abb8f27bafe1c2,0x3d175810e71a10ac],
[0xa350728322d06089,0x41041db870000d9a,0x335727b0286e4c65,0x54d6ddadcb3564e8,0x2b8f4ea505ae13f,0x6b04f5abc9313af0,0x9bcab2758515c475,0x370c000d68a1684d,0x10a11784f81acb7c,0x941f134240367e8,0x5000293b69e4f5a8,0x13f6a24300210b04,0xa42412107047088f,0x4b1f2b963d333481,0x7ae1ccf3531a2d3c,0x6634716ed0c56cb4],
[0x8af35a2b65c29797,0xea7a5ba92b6ea2e5,0x9a8a962a1a57a811,0x4000c4fa9614af06,0xde997b665e1c0a5c,0x6ee8ee428868fc1d,0xa3d86906e7fa23c0,0x228ae201db87564e,0xb1df378362db0d7b,0xab768dcdddb76766,0xdc9d7b7075adbdd5,0xb6e146dac001424f,0xad0c359718180252,0x390a48a425219084,0x8241d1f906492e24,0x30ea9702c0083d],
[0xd8328703ca5d844a,0xd25ff37c316c505,0xddb851d2d146ab27,0x58ec1b88003569f4,0x3594313f0399e978,0x8085dd9a00007a9c,0x93a2764f09e838c0,0xd00a5042193f0844,0xec2044a41a0f0008,0x3940552e0593d814,0xd58b45924dee28d3,0xdc654d30c6b32380,0x2c4458b1818cc4c5,0xb30f156d1ca31aa0,0xf60d259a919c69c,0x6037b30a6945a1a3],
[0xb126fc0f49e17382,0x18ba88e2de1be4,0x5a662e620a3ea44b,0x1c57a41a57b00505,0xa9229b0c544b8876,0x68882a2b85b694f8,0xe3fa4b8920fdc399,0xe63e341bf99362e3,0x9bd9856f2601888,0xb1b86a7e5fa9eb76,0xa4e5ba92b6ea2eda,0xa87962a185000313,0xf038bdb67564eb1d,0xdb76766dc9d7b707,0x5adbc51b6b0000f4,0x521ab4fa5e035976],
[0x9a768a505c5a6eb0,0x2912478968f81bc8,0x7acb00eb2b8fae22,0x8ae21df378564eb0,0x6b3569f4a10a1,0x148c398837807a4f,0xb7c114bae00cbd8,0x92ad6f14bb4d4452,0xe4634500a4c66009,0x3e00ac886b14109c,0x4ec25cc254d1390d,0xdc734ed2ca8b8b4d,0xd61d2bc8f1312084,0x12b2758ed1b99457,0x10ef9bc0000d66ad,0x3e94214229187310],
[0x8000d66ac5097763,0x104d37d932d0e28d,0x3b5746b7195345a0,0xc530c6b14000ac8e,0x93f0b24ec2c318,0x18d15914cb852ed4,0xcaf5bd32f63d3338,0x14b922847485110a,0xc9d63be6f0515c43,0xb46e6000359ab4fa,0x508508a461cc4189,0x38607a4f0bac1221,0xc919a554c218421e,0x3a3e65641de213a0,0xac886b14107c4fc,0x1ecc254d121055c7],
[0x8082eb060000033b,0x2014e241d03f0580,0xa00000cc48043192,0x1305c3013c82516d,0x1a8000d66ac508a4,0x61cc41893862ea9f,0x5ab94207b0580317,0x51105c44317b6ce0,0xbc1762dc5ca42c,0x1534ee2d375c654d,0x23c4d4c31acc8e00,0xb18826ac9d63be6f,0x359ab1422918,0x73106245de0a197b,0x78a5dc0a5c97231a,0x42889564eb1da373],
[0x9060084260bb261b,0x7319555cb356e3d3,0xb5972dad6d1b0360,0x20e5143532bc9f0,0x527b2cf64937b8a,0x34f719534c31acc8,0xe00b1818d2e14bdb,0xd32e9e58558f4cce,0x52e0714829dd84a,0x756109cd83c8a11d,0x2144447b0d6f09bc,0xab27580edc3a7f6d,0xef9bc3b46e7e1db,0x280007917aad86b3,0x560188710a218284,0x5230e6ecc4189386],
[0xa6e908970bbc132f,0x6d9c001ab630285c,0xb8b0d70693ab8e3,0x5724c4f5ca5545c0,0x34c71b65e5d6b27,0x3ee1c53a1731305b,0xc4b0020012393700,0x537ce28d3c2b05f0,0x50085c654c418024,0xc31ac4260bb23802,0x5de0a2b2758f09bc,0x97b6ceef9bc0000d,0x66ac0310e2144305,0x8a461cc41890082,0xe8c660c8000067dc,0x29be8560be0a010],
[0xa72b109853e00a92,0x62824789a90a2253,0xdb0f2ec0193c95a4,0xee5353a9422e6208,0xb88762de1bec7a68,0xb16992c3a59b0693,0x6c0a469069623fa4,0xc8fa916bfa3e0d80,0x939bae2f2eb4a2b,0x884feda3c3b652f6,0xd9c37b66000c61bb,0x3786f4c59bf38270,0xce0591326716e3c3,0x51740e106c031797,0x5a5cc4c16f12c1c5,0x311751105c44348e],
[0xb86768dcdd7b7075,0xadbdd5b6e146dac0,0x30e0105089d1406,0x860f4d58a4358c62,0xf3982e21a4bb878,0x2de1d4bcb3d8f490,0x63f24e0000f5bb31,0x26f41c60ebbb2860,0xe4a08382760d4003,0xe88f0700293f0c2,0x5042993d0a316917,0xc5043a0d9fa1437c,0x64eddab4f2b2d2ca,0x8b4728cd14a0b432,0x78d68b6b4c2acd4c,0xaf3562d16593cd92],
[0xa1169883da5a4722,0x48357520b5d35388,0x810878e901961077,0x884f002b221ac4fc,0x294c254d145115c7,0x34ed30ab38b83562,0x12e86a0041b51f57,0xe2789f19317975a1,0xc60eb8032edecc2b,0x1316cc4458ab12ee,0xddcbcdbc52f6dd45,0xcb35152c5435b350,0x42800189f52b2e46,0x321359843d65f1f5,0x9201cdd145710ef9,0xbc2b27581bdb3753],
[0xc514451350ab4c2a,0xcd20a5d884bb6112,0x838032edf0c5dbc5,0x2d6e147145710ac9,0xd63b46e6ec1b8800,0x2844e8a003d4fa1a,0xc4fc2082c5d00335,0x62d05cc4c16f12d6,0x4937c8e4dce28d3d,0xc654d30c6b177828,0xc8e00b8733cc4458,0xdc353f2c54317b6c,0xeac9d63be6f0eedb,0xb3ad6de001871420,0x7a6ac523192f09f4,0x359706242860f808],
[0xa8895ca105200313,0xf081593ac362db0d,0x7bab776dd9da3737,0x66dc9d837175edc1,0xd6b6f756db851b6b,0x1c01e94227450,0x358a04fb0885b31,0x283f2cd450a00062,0x7e101718181a8010,0x6d47d5f89e27c64c,0xac4bbdb32f05e5d6,0xbaf6e028db586f6c,0xdd4dc32b27580018,0x7142274501a183d3,0x56290d63190e0dda,0x1080527e1489e846],
[0xb654feda0000700d,0x69f1bbc23742e18c,0xeb7e324de8c23782,0xfee04cc38b351708,0xce5ba31f6d8c15b4,0x2fb6f4cadc734ac7,0x867b1918ec5860b1,0x5178c485ab10160a,0xb99cb0e154df5281,0xaa00ec8def585296,0xdd8bc2ad2eaaacba,0x2a92e6a9cb91a915,0x269c541a514e68c5,0x31ad67ed25f55b27,0x832f9504b95312d9,0x4a4b55212c9464b0],
[0xb7275edc1d6b6f00,0x1c01e9426864e8a,0xa184a0149e8462,0x7e14a26a158a2889,0xa40bd6983225c295,0x968a34d632613c00,0xd5897714af06d997,0x86ef08d3ec222f2e,0xb4a2b88768dcdd83,0x71ea6e1851b6b564,0xeb00007007a509a1,0x93a2801ac5042461,0xe5d9cc27a0145c43,0x496f0d09e49c2772,0x6f1e91dd7e4789d5,0xd8a7375c5e5d6f87],
[0xcb852b2d1469ac64,0xc27801a7d278ac4b,0xb8a57835fd1f5b32,0xf0515c43b46e6ec1,0xb8f5370c28db5ab2,0x758000bc03d284d0,0xc9d1401401b5bb42,0x637704df580883c4,0x3d65b19842c3c55f,0x1f5c46a8039a919c,0x69c601a516868c57,0xb772f26b4568a550,0x92fd4f4b75252cd4,0x54b150d6cd414af5,0x26c5b61af756ac9,0xd63ab6dceedbb3b3],
[0x9aa00e6b4569a31a,0xa694629a917469c5,0xccaf501309525bc5,0x2d2e14adb851d2d1,0x46bb36e4ac9d6145,0x711d4dc31b16d86b,0xdd5bab6dcef9bc3b,0x46e6ec1b88002f00,0xf4a1343274500500,0x6db6627e1400527e,0x1489e8468a288a26,0xa15698659a418928,0xae200003d2844e8a,0x5b9b7aac6138052,0x7a1189f85289a856,0x28a226902f5a60c8],
[0xb7684c1b00106b84,0x82861297975aac9d,0x61af756f21bdbbe6,0xf0eedbb3b46e6ecd,0xb93b06e2ebdb83ad,0x6de28db586f6cc00,0x3803d284d0c9d14,0x852f958b8c220ef,0x125ba91622efedd1,0x93b68601bf2596f0,0x91ac3151b00505a5,0x21b68882a2784c89,0x20f09e00527e11e2,0x62146930013e3265,0x6309c03aca644359,0x8c0c661e2af8fae2],
[0xa0e70c675bf1926f,0x4611bc17f72a6d9c,0x9987166a1be98c8,0x94106e119cb7463e,0xdb182b685f6e89b4,0xb7a656e39a5b7262,0x9e39e55cce62621,0x465a37d918d763c3,0x3d8c8c762c3058a8,0xbc6242d5880b0354,0xdfcd6b3f692faa66,0xab0986a9e5f2a097,0x2a625b29496aa425,0x928c960a20520031,0x3f0a1569755565d1,0x5497354e5cad9179],
[0x8020e307436a3e62,0x62d9888b161e2aeb,0xf13c35401d3e3267,0xe678d48ce6fe64c,0xd38c06f6614d28b4,0x6f2600d18af5625d,0xdbb979b86a7e5fa9,0xeb76a4e5ba92b6ea,0x2e59a8ab6aa1e58a,0x86b66a0a57a812f6,0xd9c37b66362db0d7,0xbabea6e19593ac77,0x6dd9d9b7275edc1d,0x6b6f756db80003d2,0x84d0c9e0a43585e0,0x50c2a306ac1d5347],
[0xb3d0000f4bcc2c00,0x41c60686b4d69ecb,0x12792709dc9ba752,0x6c9cc9ad912c75f8,0x9e06d7fe9f19371f,0x5c4c886b2b133ee2,0xd03201a6c60631a,0xa701309525c45453,0x150cb852a278018,0xa18541bdb375370c,0xac9d61af756ef9bc,0x3bc6eeed1b98a36d,0x60001e9426865049,0xe3541486b0bc42b0,0xc5d6091738205be,0x89778285c60606a],
[0xc4b081615f92b131,0x24ea14b4942a5042,0x444c85c84d6610f5,0x97c7d713221acdf0,0xc58a55206a9c04c2,0x5496e1474b451a5e,0x6163af6e0ac9d606,0xf6cdd4dc33b06e26,0xbdd5bbe6f00001e8,0x70284d0cd609f85f,0xb4a042927a1189d,0x8452f30b00003d0e,0x509a19ac1491321,0x722e8b0179aa42b0,0x509a183d1486b0,0xbc1412790b5d6871],
[0xdbc52d6e1474b451,0xa5edb3ab27586bdd,0x5bbc6eeed1b9bb06,0xe2000bc1ac0e227e,0x1883c2790aa2403b,0x14000c9d42913f0b,0xcbcc2c146dac0003,0xd284d0cd60a42801,0xc2182e8414020049,0xc66262d908b4641e,0xd1106b4182e04e59,0xa8920c012db18521,0x6d3486b4f212d29b,0xd24d48e4b436002b,0x451aaf92968c834,0x35a504f8c991f32b],
[0xb433582903843316,0xc6a803b1283a6a46,0x71a7180decc29a51,0x6868c57b772f32fd,0x4f4b75256dd45cb3,0x5152c5435b350428,0x189f8625e6161b,0x16d86bdd5ab2758e,0xedbb3b36e4ebdb83,0xad6deeadb70a36d6,0x1e9ac1481c619,0x62ea250b98872e,0xe1fcb887b2de1ea4,0x6a6d90a98a40a557,0x10681c01976f862d,0x8a0bb354e02e22a2],
[0xb73778ddca2b8800,0xf4a134386c0000,0x29fc0066de9a3a28,0x26fad09acc21eb2c,0x39f465a37d870aa,0x12cfb8fae2646f7,0x8d500755a5d55597,0x45525cd539723522,0xa4d38a834a29cd18,0xa6b64f0666ab095c,0xa1052434756db9e4,0x37b35eeacd8b6c00,0x5081eb433590d61,0x98718640001e9426,0x866b052434090502,0x1844c85c0001e942],
[0xbb36e4ebdb83ad6d,0xe28db5f5370c0001,0xe80520c4221d0000,0x67ec029fc000020,0x3535862cb21c804,0x2160d08483320e0c,0x80010e2190c21c43,0x668481223c020000,0xf4a143700a5042f1,0x3f0a44f42313b08b,0x165174514451350a,0xb541a8d306434817,0xb30150cb852b2d14,0x689e006285408a56,0x7f2b8569ac86aead,0xb70a36d6ec1b8bb4],
[0x8ce34e300d28b434,0x62be5fa9e96ea4a5,0x9a8a962a18500031,0x3ee00d68ad95f00d,0xa1204356f1e23c1c,0x14afa9911f261e6e,0x5a6a22690e6a950f,0xfa2e3962805562af,0x31080086307718b1,0xd341ebb506aec416,0xbae0e02083407085,0x4826fac86bd642,0x6b3087acb012ced2,0x2aff486bf920afd4,0x7ebf38fadc2850dc,0xd8b6c35eeadddb76],
[0xc3b362db0d7bab75,0x6db851b6b0008480,0x2c1c848829063136,0x1c6b21e80841e3ed,0x88f8a507b2901de,0x64034d8c0c6354e0,0x2602a1970a54d7ba,0xb778dddda3730008,0x4802c1c848829061,0xac13f0f0039a919c,0x69c601ab16c6945a,0x1a315f2fd4f4b752,0x52cd454b150c6c5b,0x61af756eedbb3b36,0xe4ebdb83ad6de001,0x899ac1430ec039a9],
[0x8e541e3928b1b961,0xc0e6232046870f98,0x91c441aba905ae98,0x4a0a20e81f82c051,0x9acc012cef8fadc,0x2850dc0003d824d8,0x290987eab84f00,0x3142a06668e014ac,0xfe570ad3590f5878,0x3a88e814a1437790,0xdec51b6b756db800,0x3d424d8002c1c84,0x8829063136870f80,0x39ab1546a4549a71,0x50694539a314d2b9,0x420a400627e1e0a1],
[0x9777be285412a92e,0x6a9cb91730f96c8b,0xcc804a8dd91f06c0,0x41ad285892ad614,0xa5d7e2789f1932b1,0x312df0c5aad30eaa,0xcc35b87ce1c6191a,0xd8825e6162b2758e,0xd1b98a36d6eadb70,0x6f6cdd4dc300007a,0xc45a434c61cc8da1,0x8a488500cd58aa14,0xacfe570ad0000f5a,0x630e6866b6208084,0x223b5078ec000849,0x520ca3710004211],
[0xb66ea6e180003d62,0x2d21a644688a01cd,0x58aa3522a4d38a83,0x4a29cd18a6362db0,0xd7bab000c38d64af,0x88801cd58aa3522a,0x4d38a834a29cd18a,0x695ca105244235b1,0x5a120488f071911,0xf261e6e6950ffa2e,0x394d8b6c35eeadd5,0xb6e0000f60900562,0x2d21a62118870564,0x22612de1bdc01978,0xfa916de2966f2600,0x4f003b6aefcd5405],
[0x9be416ba20e01e83,0x5a0a01020d0e88,0x4c3f426b3003aca0,0x12cef8fadc2850dc,0x3d824d8002c46,0x54930c6b09e0066a,0xa028a1504aa4b9aa,0x72e56c8bcb7647c1,0xb00106b4a1614a5d,0x7e2789f1932b1312,0xdf0c5aad30eaacc3,0x3238856e1f387186,0x4295424af8886b62,0xb0f074d09021428,0x6e5e6163be6f028d,0xb5bab6dcac9d606f],
[0x9798581bdb375370,0xcac9d63ab6dc28db,0x5bb06e20001eb0e6,0x866b052314624c41,0xa39ab89201083ae8,0x216bac86bd621eb2,0xc0071e01042105c4,0x85d0828041060088,0x3c7810b031470e4c,0x18390435eb213598,0x43d65800e3c02001,0x9084188418ac4701,0x83471a0f74d458d,0xcb0e07311a22a118,0x86d35114500aad25,0xff3183b8c50e5b10],
[0xacc012cef8fadc28,0x50ddd5b6e0000f40,0x1b0e686d32258073,0x52338d38c034a2d0,0xd18af97ea7a5ba92,0x966a2a58a8614000,0xc4fb8035712451b6,0xb75adbdd7b70766d,0xc9ddb7635eeacd8b,0x6c000c39a19ac148,0xc518903d620d1e25,0x40f2ef050350020d,0xa8fac1146afc4f13,0xe3265625ddbb979b,0x66a085000313ea36,0x5a8bb0e30c8a1437],
[0xb7b756db80036068,0x6290d6c4e5d48322,0x10800882c7510b0,0x2a41c09d1a387058,0xe110d7ac84d6610f,0x5960038f008006c4,0xe26a0d68f12a2584,0x42850dc0003d61cd,0xd8a0a46206b1894,0x4c894d1906b1137b,0x12c225191d0c4ce1,0xa0e01146e2020b89,0xc5623a111f08347,0xb10903e295425203,0xb5070eccaf888c60,0x2a1ad88314110a13],
[0xa8a962a1ad9a8256,0x4eb037b6677cde1d,0xa373362db0d7babe,0xa6e19ddb76766dc9,0xd7b7075adbdd5b6e,0x5e1a1b183581c,0x1910a18a3130d6c4,0xe14afa9a439a0000,0xf51f240484911b03,0xe686c49883148a0,0x2105c484223a507,0x8e841a39c84811a3,0x6f60a1bc426b300,0x71e01000d88c4f0,0x627d570a1503334,0x704ae15a28db5bc8],
[0x80007ac39a1b1864,0x46b22a2ea4180208,0x40044163f083bc4a,0x547bd88c4f21af59,0x9acc21eb2c03aca,0x1c780400361c42,0x90721064714c631a,0xa7012e14a9af756e,0xd1b98006306b04fc,0x52834e28d3b8032e,0x1a8015c654d6f14b,0x86d47d30c6b4b918,0xd5f89e1aa00e9f19,0x31a919c69c601a51,0x6868c57ab12eeddc,0xbccbf53d2dd494b3],
[0xb3f35915191c5342,0x23c5078f02160628,0xe1c98307218a4506,0x2313d89c4d632156,0x28a2269912da1204,0x88f071879b700400,0x2c466c28ea3206,0x76590e618438a68e,0x8a09beb21af5909a,0xcc21eb2c03aca012,0xced22aff486bf920,0xafd47ebf38fadc28,0x50dfa9b860000f62,0xac510e30c8500031,0x4aa104fc5295f110,0xbcc2c146dadd5b6e],
[0x80035a285bc37a6f,0xce198c0709701b62,0xd08e91699cba41b0,0xd800835c1a71c6ad,0xc51a7b94aaae32a6,0x98e36e618d60ded9,0x9593ac784de5df37,0x8000285bb3786f4d,0xf9c13866301c1913,0x1664ce04d5c59010,0x8357520b5d284d66,0xe3c0210820e21,0x3162011438ac0022,0x3c577aa90d7f2415,0xfa8fd7e03d8abd4d,0xc300028715a270a5],
[0x952908972c425d0d,0x400836c5a70065ed,0xe29797232139bae2,0xf2eb7c3b652f6d9d,0x3fb6828715837b66,0x564eb1da3730006b,0x450b42688de1bd37,0xe70cc603834c8b6f,0x813e00a90a2253db,0xf2ec0193c95a2ea,0x238b98824ee534b8,0x8764ea508b786fb1,0xe9a245a67906962c,0x3a598fe932c1a4d8,0xfa91539bae2f2eb5,0x3fb68f0ed94bdb67],
[0x9720e117987a7a01,0x45d8031750fa9e4a,0x417113c5be04a757,0x6320127d844a1249,0x3aa7d79e9cdd7179,0x75be1db2a7f6d05e,0xdb39438ac000d68a,0x1148d09a235a71ed,0xf4b90704ec1ae2e8,0x3b8928209d3f4070,0x4a1c56076e1c1e,0xc55000d09a234669,0xcd481b45c60c5c80,0x32760145be049771,0x125d44417110c9ec,0xaa27d2ac9e4a9a75],
[0x9ad142291a137668,0x8de1bd37e70c0dea,0xa93b6ace3dc5b188,0xbe9ca4789ab265a1,0x91bc44f80298786d,0x6221cd3db0f2ec01,0x93c95a2ea238b887,0x64ea508b786fb1e9,0xa245a678fe932c1a,0x4d8fa9163da3d0d8,0x835c5d4eeecd39,0xbae2f2eb53fb68f0,0xed94bdb670ded980,0x1ad142291a13766,0x88de1bd3866b4d59,0xc7b8b00c41dbeb89],
[0xb100e40259e17600,0xc5e4371751285c43,0xd96f0f51f12447a4,0x8323536c814aa1c2,0x2f173794e20d037c,0x31771151db851e01,0x4ee4c11a92d45ec1,0xc03cd55163494204,0x180255d24f5448a9,0xf59642da690d69e,0x90804909695c7d64,0xa4724201cefa3f5e,0x4d6ddaa452409048,0xf97b6ceac9d63bc6,0xeeec1b89438ac925,0xc483d8abd4dc3000],
[0x8702ef1840420d1f,0xa845a452b3e44180,0x220f74c82e240040,0x42da6a42012425,0xa500389e91c8790d,0x7ac84d6610f59601,0xd6530e0d8c8c4db1,0xe40259e71f5bc5,0xd8031790dc5bc341,0x7313e5d44c97112f,0x1f12447a48324d3d,0x48f4e88fd791438a,0xc925c497b6ce0f62,0xaf5370c001a13766,0xf09012213ba98e3d,0xc58718c113c01000],
[0x806620c5401c6400,0x41ad3706d4b123c4,0xc4821041bdb30006,0xfce2c381738c6238,0xba3ec91699c00378,0x6f4e18bc1762e41b,0x6313c420cf959109,0xa62e2158887361e1,0xb6472729069623ea,0x458f68f4360020d6,0xf3ec99684f802803,0xaca4f6c3d3cb0e4e,0xec353ab0ce3eb793,0x9bae0ded993fb68f,0xed94001ad148dd9,0xbc37e6b4d59c5b19],
[0xb426ecd11bc37a6f,0xce181bd5527719c7,0xdd283d883a2c4250,0x504200210b03906d,0xe63167ca8447d10d,0x4c024e010702149,0xcf3c233cd054df10,0xf5960018cb1ee3cc,0x8d88315642016332,0xa3982352e29a06aa,0x8b1c4a6baba4a2c8,0x961778ddd593ac00,0x6b4508370d69ed2,0x3b208caf9483bc46,0x2ef2d879b7826fac,0x87acb000c678f323],
[0xb0a914239bec5d2e,0x80193b9652e2278b,0x7c094eaec6c926f9,0x249d53ebcf0d4008,0x36c622e718cbbc61,0x4e6eb8bcbad0e318,0x18c45f71469dc71a,0xbb8ca9ae52aa9863,0x62638dc6ae8bea6a,0x747ebc9adbb58b6,0x17e2403b48a48120,0x91f492e25d83714f,0xeda1593acf0ed94b,0xdb6728715837b667,0x7cde1e1379ea6e18,0x1ec550006b4508a4],
[0x86a0e11a5879767d,0xc1c53a1716b25be0,0x4c8049f2393727d7,0xa85e58a7876cbd4d,0xc31438ac000d68a1,0x684d109fb566fae2,0xcb927b0d71a00210,0xd0544241210b0404,0x1c0f4253db088f4c,0x1d3c2020000058cc,0xc82328038c8c508b,0xb1121e91804a4322,0xb5410810f59601cf,0x434817ac88b3f1f5,0xbec7cae4b451e9e8,0x558f4cd6e4c5a79],
[0x8700d41b23680107,0xb1541db870000e01,0xb46c7305e43716f0,0xd05c44b9776691e9,0x20c8f4e8001a1376,0x7169e838c6b1085d,0x9cc16f0d05c598c8,0x24b71e9208708d21,0xae342752a5620aa9,0x796285cde57876ca,0xd68a1684dd9a2,0x3786f4df9c313f6a,0xcc598cb7d7169ee3,0x54620d8008bbb0f2,0xf2c5037b66f0ed94,0x3786f4e18b927b],
[0x8006f96e63b98556,0x4eb00037bb6d1d8c,0x2b2758001bcdb48,0xea5e5593ac000dde,0xd94740149fdb4000,0x4e49d13d2764f89e,0x239809492e240024,0x447c901212468e40,0x1cd7bab362db0001,0xa434c688d61aa351,0x1c40317b6ce000bc,0x1722e05b8bb1748e,0x14a2b882871580,0x13c2804f89d46f0,0x628db5800148280,0x4f46e0041bdb3000],
[0xc57000d0ea503990,0x87fa23c57000d0c1,0xbc8336aac9d60007,0x29746411b3564eb0,0x5cf725204d5ab2,0x758002e5b8e9006a,0x1593ac000e2ee347,0xf34eac9d6000b8ee,0x2a3f1a0564eb0003,0x88b8b1f4cf2b2758,0x1c3dc28f866959,0x3ac000e0edf47b32,0xeac9d60007016f63,0xd193564eb00037fb,0x751e4c62b2758002,0xdc37d8f062d593ac],
[0x8a19696e248a8e76,0xdc4005b813f2414,0x6bb06e20025a09f9,0x1ea2dd7b700016dc,0x50c8e514ebdb8000,0x96628646a8975edc,0x9fb6f2ce4628,0x775adbc005b51432,0x2d433ad6de002588,0xa1914a15d6b6f000,0x27e58db5912a11d5,0xb6e0012b852c8850,0x4eadb7000b662864,0x3a81756db8004af1,0x43219403ab6dc002,0x57db313f21501447],
[0xc9e53aeedbb00013,0xf70e5fc9d536eddb,0xa000b7e2864e29a7,0x6edd0004bb14326d,0x4cbb76e80004fdbf,0x9772694c3b46e600,0x25c8a5932a5dda37,0x30002865c5bc930a,0x59da3730016f04fc,0x9752aed1b9800970,0x27e4b294766dc800,0x4b614b25549bb36e,0x4002dd8a1928a49d,0x9b720012dc50c935,0x22ecdb900013f6ee,0x5bc9251eec1b8800],
[0xbc66f400050ccab9,0xd2a9553c26f20005,0xcc6b952a554bc26,0xf2002e509f950aa1,0xe13790013184fca7,0x54eef9bc00098629,0x6532a677cde0000a,0x198571a52aa577cd,0xe0005c613f291523,0xbe6f00026109f946,0xa8dde37700028660,0x5c4944a89de37700,0x17104fca1542ef1b,0xb80098027e5029f7,0x76dd8005c314327d,0x4f3bb6ec0025f8a1],
[0xf876ca0013a97396,0xcc0fc3b650001c13,0xa97196abec1ec55e,0xa6e180014148b2d1,0x7d75370c00121941,0x966be7a9b8600090,0x4a0cb25ee0f62af5,0x370c0012193f962b,0xdba9b860009049fc,0xb05ebd4dc300047e,0x4fe57af407b157a9,0xb860004f520cae5e,0x40f62af5370c0009,0xda3f95aac1e437b0,0x133452cac55ef21,0xbd800ba027e55aac],
[0xa41984d08a1c5600,0x91b8f20d20e4ed2,0x805982c9ba9b860,0x6b0bc2b04f9301,0x929438ac000d571e,0x2ecab93d24697ec7,0x3ddb69000abcd6cb,0xe629e1db28004f65,0xe65eb0ff0ed94002,0x7b0e05de5e30ef0e,0xd94002792ef2ed86,0xf876ca0013b97797,0x4c33c3b650009d4b,0xbcb9617e1db28004,0xe65de5c306f0ed94,0x702e69de5bb05],
[0x90d996d3ca1c5600,0x4ef8f24621b329a,0x71438ac0009ef1e4,0x8c42e64b4d287158,0x13be3c91885cc8,0x69450e2b000277c7,0x92310998ed24a1c5,0x60008478f00520e9,0x189da4598cd20a1c,0x5600041f8f13b48c,0x90d08cc568e50e2b,0x423c7883a4627,0x6906623452871580,0x20fe3c41d2313b4,0x8330da19438ac000,0x1bf1e20e8349da46],
[0xb5fea6e180027c2f,0xe4ba94148e9ee6,0xa35eea6e180027c2,0xf0504b9cd36bbd4d,0xc30004f85e0a0971,0x9a4d73a9b860009f,0xbc1412df345acf5,0x370c0009f9784f85,0xc668358ea6e18001,0x3f2f09f0b7ccf6af,0xd4dc30004f85e09e,0x96f99cd5ba9b8600,0x9f0bc2472769e4b,0x7ccd6a250e2b0002,0x7fc792310d998d40,0xa1c560004f78f246],
[0x8369befcca1c5600,0xd11a934e68cd25a,0x13576b7379ce03d8,0xaa001a1a46691375,0xcb03d8aa001a1838,0x69091e6e39207b15,0x40034347c9189fcd,0xb7220f62a8006864,0xf5a44da7200f62a8,0x686d209dcd971c,0xf62a8006869011f,0x35e48d361c61438a,0xc0009d23f9aee0cd,0x7bab000ac1531ac5,0x506a9574d67006bd,0xd58003586a84fcd5],
[0x8a1148d09bb3446f,0xde9a537e70c0dda,0x6ce42909e239a757,0x636112827d7a89cd,0xd700035a285ab37d,0x4f41c13b06b9c706,0x1ec5500117aad90,0xa0d6018873862182,0x845230e6ecc41890,0x83565d671409287,0x158001ad142d09a2,0x1780d69f0b7ce181,0x50e2b0003549ee3,0xd2aee3c5d6bf8704,0x8c026703f4287158,0x34269cd19a913a],
[0x86d2ed18ac7a68b0,0x69363ea458f68f43,0x646d0d738d3bbb34,0xe6eb8bcbad0e31ad,0x3dc6a2e6f29c547e,0x7111f5be477b8d29,0x6e24a200e75adc49,0x16304878fadd9863,0x62608d462e47a5a8,0xbd48d1c9aba2f6aa,0x8aea9a1769283d21,0xcb18b61862c85d89,0xc1362684727d1bd1,0xfcd727719d229204,0x8247ca085327a146,0xaa21e8a0874001ad],
[0xb786f4df9c327a71,0x61c18c9ad6acdf67,0x33c420cf959109a9,0x1c9cac99684f91cc,0x39bae3eb793c95a,0x62e2153a9426221c,0xd8786d2ed18ac7a6,0x8906962c1a4d8fa9,0x163da3d0d91b435c,0xe32e718d39bae2f2,0xeb4001ad142dd9bc,0x37a6fce193d38b0e,0xc65ab37d4ed395e,0x21067cac884d48e4,0xe564cb427c8e69e4,0xad275284c4439b0f],
[0xb8606ee053d38b0e,0xd5c9d37c9d31cd3,0xc9534ee5953abb1b,0x10976c926f4faf50,0x3546d0db39da40bd,0x969246dcc776fb39,0x939bae0006b450b7,0x66f0de9bf3867029,0xe9c5870632d5a744,0x734fa5313c95a4ee,0x5353a942b0a94ec7,0xa68b0e966c1a4d00,0xde9bf3864f49c9b,0xe3490db39e3686d4,0xb21ad2858629b614,0xa3a769ca00050b76],
[0x810e3eb78001ad14,0x2d09a234669cd498,0xcb576fa1b4bbb100,0xc9f40410820f3b1,0xe21067ca01cdd000,0x632c3988316e3cc8,0xe75c734fa5593a95,0x24f25213b965b109,0x76c2250b249bc003,0x4c7029e9c5a726fa,0x1ae754734f254d3a,0x9524ee5953ebcfb1,0x976c926f0d51b43,0x6ce76b6f49a40bd9,0x69246dcc774e6eb8,0x1ad142291bd37e],
[0xa75284c4439b0f0d,0xa5da3158f4d120d2,0xc5874b31fd265834,0x9b1f522c7b47a1b2,0x3686b9d4df27493b,0xbf16917b569d05c,0xe31b188b69cdd717,0x975a1c6358368b80,0xd68a1148d09bb3,0x446f0d19bd37e69c,0xd49c334c7029e9c5,0xced4a9614a5c810f,0xcd266f31588ed69f,0x12111f08347b4931,0x41480ed3273ee008,0x537d0ac17c14],
[0xb42688df9c334c70,0x29e9c53570e13c23,0x9a792b49dca6d8f4,0xd161d2c8006fce19,0x3d2724f89d036cef,0x8da1ad2e86d4e362,0x4ab5922d2001a638,0x1714d5c3827d9dc7,0x6a908f8004001080,0x800a74d07aed41a,0xbb20d01c21401083,0xcec41712084c1721,0xaf58049bb826fad0,0x9acc21eb2d3e4730,0xe6eb8fade4f2569,0x8b8854ee53589879],
[0xb982e21a4b786890,0xa98a3d241826fac8,0x7acb00eb28003767,0x3c78bc0719e4e60,0xbc86e2e21a4b7896,0x2eecd23d24191c9c,0xc384f06ac362614a,0x5b8f1f9c5ced0002,0x84523426ecd11bc3,0x466f4df9a735270c,0xd30d6b814f53c60a,0x97396e5de5d2768e,0x69e4a996f9c32112,0xe5884ba1aa3686d9,0xde9d5d8a7d9dc9cd,0xd717975a000d68a1],
[0xcbf93d2ee4ddbb92,0x92de49db791d2ce4,0x6db59172c6455b39,0xf2be4300035a286,0x7b2589042083646d,0x2e51a4003786f4df,0x9c327b0e01aa7ac6,0x90d6970b9887000d,0xe1bd3867029ec384,0x849e8e60b8869000,0x5e0bb16e8f73ce2c,0x10800884472a0f1e,0xe42c1010703d458d,0xcd213bb074ee0040,0x435eb00336ec64,0x45009678c3836176],
[0xa2b8b48be2620f6a,0x8351ab0d86902f66,0x4a29852965a491b,0x8b1f6e3c7eb731dd,0xc4a6a71718ca0cd3,0x6faf2a468932e505,0x4b7ce10d53d6424f,0x44fa55ac41552ef2,0xf18c45b0e33c8bcc,0xbde3eb7d3d4f1701,0x1eade498972321a6,0xce406d171c3c7c6a,0x6345a78cc6ff1e5a,0x58c36f71d9a38b76,0xf31d5a28b26ef1d1,0xa18ad14b222e1c9f],
[0xadf2f2eb4000704f,0x6e05bb389716e3db,0xf17270cde27d8042,0x160a4848308487aa,0x151f700043886321,0x64e41801cfa00000,0xcfb80537d0ac17c1,0x402000003310010c,0x9c83cf98da1ad248,0x6d48b1fc3ac7c0de,0x383786f65be7c,0x8d2dd056453ed90,0x93d0bbcbc2f2eb40,0x704f6e05c59727,0xcde1bd4f78de4f4,0x2e13b0be4fc23c58],
[0xb817165c835cfc01,0x8347ea0f1e88447,0xd20b1cd4acf951f3,0xa949cf3d1937e010,0x39f441e7cb26,0x2d6c80b0d964f364,0x13649313d2344910,0xd7ac5c2383239d60,0x24ddb182a8c7cae1,0x7511cc5ca7b1127e,0xc3c9d5884c363d34,0x48b4cf61d2cd8148,0xd5fd1f06c8da1ad2,0xe48582a5be7c37a9,0xef04df5a1359843d,0x658075945de5e71f],
[0xcd16a4f38a046f27,0xb3fc9fcfe6872101,0xc46c06ef489dcfd6,0x8a2ca58c89b691d5,0xbc2458f81bc001ad,0x2f027da4b576b61b,0x6a516fa00fe13e4c,0xe68d028001ad2f02,0x7dab86d2de0d89ec,0xff7f2d3911a7c99f,0x1482b80035a5e04f,0x86d2de0e49fcfe8d,0x80dd1783941116c2,0xfc48076001abb442,0x773f44b16e82b239,0x374844b8000bc176],
[0xd8127c435eb4137d,0x643d65807595c7d6,0xf8004e49ec4fb494,0xec1b6bf5860109d1,0x3c58597cc9ec1108,0x62140c5bcb3918d1,0xa055b68ec4f237b7,0xa4984fe6847e0ec0,0xd697813ed5c368,0x362745013e171a05,0x1c0b8cd22eb3513e,0xbf748d1c9a93ce48,0xb2d121cb34832c81,0xc46c0006b4bc27b2,0xec27cb906d2dc0d9,0xa123e283405fba7c],
[0xb5b4ec5c836d7eb0,0xc020b72744f0c641,0xb13a2805c282c899,0x602cada475688825,0xbc246a9843ec013f,0x62140c84c1762651,0x2c1a4d64c4bdbdc7,0x648d1cadbc8c4864,0x9e590b7ac48e2ae2,0x2d68d02920cae8be,0x1962c85c0711b000,0x1ad4e49ec0309f69,0x2d55abb5b4ec1b6b,0xf5860109d13c3190,0x6c8fac2cbe4884f6,0x82004216fc483cf9],
[0xb496fad55abb5b4e,0xc5c836d7eb0c020b,0x72744f0c641b3422,0x7541a44cb01656d2,0x3ab44412de12354c,0x21f6009fb109d6c8,0x8962468e557919a4,0x39629065845b0c24,0xfa3793da0891492d,0x5b450d4c68cbf93b,0x70a3e3864cf6112a,0x48a11d205f71748e,0x8fe6b8388d8c5ca,0x7b0f27401d6571f5,0xbe000d69784e49ec,0xbb09f692df5aab57],
[0xa4125c90c95cb016,0x55891c55e466d11d,0xaa3f95b17c3245b0,0xbe4ea833439080e2,0x3616fa0152e05b17,0x29ec3c9d5874b35f,0xd1f1737949ddd997,0x7979c7d6fa7375c5,0xe5d680035a1c13db,0x816ec27da4b7d6aa,0xe25abb8b6b6e3dbf,0x6d0109d13c31906,0xd41e6fb4f7f2d1df,0xc3537ee9f281170a,0xa50680a3f9ae000,0xd69784e49ecbb09f],
[0x93e2e4c5d23170a1,0x71c0ba8832e22040,0x1782ec5b8b9483a,0x1541d8c1544f254d,0x3a952b1098642c15,0x2e6f281bd082ef2f,0xbcbad0006b43827,0xb702dd84fb496fad,0x55c4b57716d6dc78,0x6d0105b9bf5090be,0x4e9e945a45e001a4,0xb576b60de8412548,0x91caada2848e4b1a,0x98d16473ae5fc9d6,0x224fee147cb02919,0xc34fb6f31d6dac89],
[0x93e2e543256a3e8e,0x44ea37a412444f42,0xb55744914d11b4f1,0x992ee4d5be8f6e09,0x3258a2b0c68f2522,0x1f28380424524a84,0x47aa0d1e682c7914,0x179d56d1451e3aad,0x4c688040012fe4e8,0x379706de65c28f8,0xc50a4b864cf6112a,0x48a11d205f71748e,0xe23621359843d6,0x5807595c7d6f8003,0x5a5e13d97613edf4,0x1b06d0105b9a1242],
[0xa7d2a043d6580759,0x5c7d6f80035a5e13,0xd86d13ed6cb9b156,0x955489f13c68561e,0x86a46b004fdbcc75,0x6213e6dac8920c01,0x2580b264c5ac85cc,0x821331da23b5b2c9,0xe49d50228334a498,0x9e2e142d2391e62c,0x5393e950b0c96a41,0xd0a48646c86bd621,0xeb2c03acae3eb7c0,0x1ad2f09ecbb09f6,0xfad5dadb8f06c1b4,0x416e684dfda5552],
[0x9ad2f09ee9a86d13,0xed25beb5b2e6c559,0xb23aac4f89e3426,0x2c0228800000a74c,0x19c88340720c818,0x198ab1601042,0xe878000067b8029b,0xe84e0ae0a0100000,0x199180862041e871,0xbe6224fc02000b02,0x918049d06f31d60c,0x16828042dac8920,0xc012580b221331c8,0x6cca688ed48581c2,0x751bc01bcb836f31,0x2391e28334d8b14e],
[0xc193a1094f6b0e37,0x60228831729f61e8,0x6b4390954d0cc137,0xd643d65f1f5be000,0xd69784f74d43689f,0x692df5ad8392e6c5,0x590b236955589f13,0xca95444f1804000c,0x6c918033d491a63c,0x2505107810908008,0x41e8731127f60523,0x3798eb6d644cb016,0x4d11da93a8de5066,0x9a7d7fa42e8790d7,0xad2043e4137d643d,0x65807595c7d6f800],
[0xd5744914d11c4f43,0xd3c6634b1872ee4,0xd4b7924c80b0dbe8,0xf76ea3cd904d8e09,0x31b7e8c61c59948d,0x1272184654ba245e,0x65e8004f74d58aa7,0x66466b436b7d7162,0x7da4b896b60e4b9d,0x138e96ce42b7647d,0x2b856d7e274d0900,0xb0e816000d6a7b0d,0xa27c1cd4ba251bc9,0xdcc828334c850044,0xfa4ec8481721a0a8,0x8382748e42ebf13a],
[0x8714b761d2cb7fa1,0x80268a3182a96213,0xc83a152160ac7b9,0xe60de844137d65e6,0x5e8004f601887212,0x62a6b436b7d13ed2,0x5c0b55712d5dc5b5,0xb71e5b9a117227cc,0x85a55522ed4583fc,0x814aa5da020002f0,0xc553b2784e4df53a,0x71a2a0108582021,0x205c8682a20e09e0,0xe9e1832742129ed0,0x4398ab21632026,0x8a51127a1589f84d],
[0xb154ec9e0d686d6f,0xa27da4b816aae25a,0xbb8b6b6e3c1c96e6,0x845c89f321a3345a,0xa9a190009ec0310e,0x424c54d686d6fa27,0xda4b816aae25abb8,0xb6b6e3c1c96e6845,0xc89f3212ecd2a8c5,0x150e12f139cb82f3,0x2f40027b62a9d93c,0x37d4e85de8b80842,0x2395068e34163890,0x78f4a2c6e68f9d40,0x8000019b761c4e6,0xbf23f6ed4258b94f],
[0x939afc8fdbb50900,0x9ec032128246b43,0x6b7d13ed25c0b557,0x12d5dc5b5b71e5b8,0x3847a6fcc580451a,0x1084472a0d1c682,0xc7120f1e9458dcd1,0xf3a80100000336ec,0x389cd7e47edda84b,0x1729e1c52dd874b2,0xdfe3cdbb9252d861,0xb4aa300268a3182a,0x962130c83a152160,0xac7b9e65de8ba752,0xbf640b14137d65e6,0x5e8004f601887212],
[0xcbe826facbccbd00,0x9ec0310e424c553,0xb27835a1b5be89f6,0x92e05c4b57716d6d,0xc797227d474a7b16,0xa3561d2c8004f601,0x90941235a1b5be89,0xf692e05aab896aee,0x2dadb8f2dc1c23d0,0x86fd47270247217,0x5f89d30e377c7d6f,0x8004f70495754a35,0x41c0bac7a01346c0,0x42111ca83471a0b1,0xc483c7a51637347c,0xea00400000cdbb0e],
[0x8c348a459a722369,0x4862a82134872c52,0xcb047f2be290578,0x9c136268472df402,0xa5d122f32f40027b,0xc84a091ad0dadf,0x44fb49702d55c4b5,0x7716d6dc783927f4,0x7a86553432d2c61c,0xb79256ea3cb7ea38,0x268dc7b7305d238,0x17712a1c53697112,0x5231361ab1a7644b,0xb21a32d0e4216fa,0x152e890388d80de,0x843541a9302502af],
[0xa1262a6b436d202c,0xf64939323a2723c4,0xc172a3a4fe8f0388,0xd80de8438e900d68,0x6e38a8fcd586c388,0x8fad506a3808f4d2,0x5edca95131a53dc,0x694930a51dc49433,0x2505bc92f2d247d,0x3474504df58004f6,0x188721262a9d93c,0x1ad0dadf44fd1f73,0x5de5e47aa381c52,0xdc834b0024ddb7f8,0xf2c3c859719a16ee,0x492468e49f5fccb6],
[0xcfc90093c3546d2e,0xf2f038cf26ef1d03,0x6d12b67216a54849,0x5c2b4bccbde3eb7c,0x27b35a27dbeb81,0x7160e5a1d228de4f,0xc291410c51450fc5,0xb4620e26e13b9b24,0xf66d2469bad5c6cb,0x4d192d08563497d5,0x30e534b99332ba44,0x35a2969098956,0xce9a4bea1491b84,0xfd1fb711e1be2531,0x433d93c9484ee51e,0xc214a0009ec0310e],
[0x86b35a27da4b552e,0xec8d8cb270729f40,0x434ba4e1709e46f8,0xb08b49dcc52832ce,0xae9274851c92391d,0x48a4712091a47e46,0x6a921a89f4940035,0x5e3c0e5a5b1620e8,0x449f5268de504271,0x3d0984ec2580027d,0x13e928c36945425b,0xc92b0c95add47900,0x1acd689f4fadfe9,0x246d0e298835a4f9,0x821e4087c000df5,0xc086c2e748c3e172],
[0xc89b0050436bf696,0x2c9a2209a9843e3,0xe0730000e4d689f2,0xee91c3827d6234a2,0x3ab784896d644d80,0x2832c05934441353,0x87a468e49148b55,0x42690e58a419608,0xfe57c4d08e4fa932,0x100108348020f1e9,0x4b8fcd1f3a801000,0x47c0e600cf7310a1,0xc82d7442b05f09c1,0x59067cac5c42c834,0xaf618a8b7fa4884d,0x66007595c7d6f000],
[0xbcc21af5909acc21,0xeb2c03aca001c798,0xab216460218bd2c8,0x710c61c90d7accb4,0x528096792653f90f,0x59601d6571f5bc00,0x1ca977a6a1c695a5,0x4b0a52640a5562b4,0x5c384bc4f51cd3ed,0x294f32ed3bcba4eb,0x2e539cb80006b44f,0xb7d06c5dc36d2a8b,0x8d15fb34f7f2d1df,0xc3537eed0dfd0003,0x5a27c1b06d4fb4a6,0x3ab784881aa36db5],
[0xa73971c7d6f23fa5,0xe000bbb2363241c0,0x431100ac5508b276,0x926b6984d72772b4,0x23fa5f1bc9dcc4,0x27b2b8a0cb2001c7,0x89f24620e84520d2,0xe0a24f237c504404,0xee63141969554900,0x72d378f13e48c,0x41c02a1148b4b402,0x107056424144263e,0x7090f652b1fd4a47,0xda0e0108447aa0d1,0xe682c7951e3aa010,0x10b03800de5c1b],
[0xcb8e3eb791fd2f00,0x5dd91b1620ec458,0xaa1163ed24d609fa,0x654b89fcb0001c78,0x83a1148c90698c72,0x4834b922d2d27e13,0x52191b89e862a9a1,0x969749c3546d48f4,0xa036d2a0711b13e4,0x7306f42038a554f7,0x45dad0dc6ac361aa,0xd4698321be47798,0xd29e614a39812825,0xc496b712404f46e1,0x433d852bea9001fd,0x3ccbb4ef2e93acb9],
[0xa428e490698a4524,0xa91c87d5b4515350,0x48388d80de843532,0xbcd14a0b5a2dad58,0xb43542c763d33581,0x4896593b5924df64,0x13586a8da1b5efb8,0x78f8de63aa7c8e77,0xe4edb59121c52aa,0x7ba2f2f8684b0162,0xe3a4038a8fca9cd0,0xb888fadf23baab30,0xc6aa6adca95171a5,0x25c49436e24848a1,0x212003fc7c0e69e6,0x5da779749d65ca73],
[0xa1359801d6571f5b,0xc000bbc12646c598,0xcd351b66aa6acc69,0x4e27a370a5910286,0x1dcaf88800187313,0x64c6b29a4d6562f0,0x95498155e5f55397,0xa3562c6dbc8eb6b2,0x2e58c8a1411b84fd,0x3235b4c052bea690,0xfa64509064c7e18f,0x1e761e6e697101a4,0xc3ea8b8e50005de0,0x932362cc64838086,0x220158aa11a67499,0xa521927f2c6a911b],
[0x8002ef23e421ada6,0xd1b436d2a0d69d41,0xbd080e2955c74806,0xb4371ab0d86f91dd,0xa40bdb952a2634a7,0x98528edc49096923,0xc4f46e14b48450cf,0x63594d2498a064e7,0xe5891c561e6e6979,0xa343ae8b8e3418,0x2108d339001fd07,0x8f462872e8f9d400,0x80018850e4171200,0x19ee01275c848118,0x560be1382b83606a,0xc016828040833e5],
[0xdb791d2ce46cb191,0x4282370a5a6e27e2,0x91ada6d21444b19a,0x6b2384da799769de,0x5d2759729ce5c000,0x2ef04991b16a711c,0x4d58c13522a4d38a,0x834a29cd18a696d2,0x5657488000c58d60,0xa5a6f4a83646d06f,0x42038a740d6971ad,0xdc7151f9ab0d870,0x11e9be4776902f66,0x34a7b8d292614a3b,0x7925edc49096923c,0x4f46e14b48450cf6],
[0x8a1a720038f32362,0xe6b29dd2c0134519,0xd36282ed8c4523,0x55356604a096923c,0x87acb001c7991b17,0x35827e9d4d6562f0,0x95798f3563095498,0x154e5e852c88b772,0x525bc93b6f23adac,0x8b95f21800317358,0x2869cbdc0d91b53e,0x4730d704d888b14f,0x72f0d54710e293a3,0xf878352338d38c06,0xf71d8d28b43462bd,0x89c3b97f27a5bc93],
[0x977a6b238d6d3da5,0x80268a32012ac503,0xf48c4d52012786a8,0xda1b695037a101c5,0x3135a1b8d586c388,0x8fae023d37c8eed2,0x5ecc694f30a51dc,0x49436f24bdb89212,0xd247b1811227a374,0x84a6c296908a19ec,0x6b29db16a712384d,0xc137d643d65f1f5b,0xc000bbb23a791c4d,0x58d73522a4d38a83,0x4a29cd18a698729a,0x574881491b84fd3a],
[0x9f183674c0010e64,0x4c598810c00b500f,0xe004000cb46f8096,0x7c00cdb9aa8e2c3a,0x221a915269c541a5,0x14e68c534cd9592b,0xa4400000d04a9a9a,0xc14b4fc6b1aa9ab3,0xa518006446b04fd,0x3ea541b236871a56,0xde8406b4dce5241,0x35a1b8e2a3f3561b,0xdf23bb4817b7425,0x5cc694f71a524c29,0x476e2484b491e27a,0x370a5a422867b000],
[0xc9b96f24edbc8e96,0x7236dac8b96322ad,0x9c8795f2185046e1,0x4b4fc4fd3e35b4f6,0x4789a6474f29a3a2,0x826fad09acc21eb2,0xc03aca4f32ed3bcb,0xa4eb2e539cb8e3eb,0x7800177a871c922c,0xb44832c91fd2f000,0x90923141a8516108,0x8ff41e3e6959f0a4,0x678a1302c83c0840,0x71e644c68040032,0x1350402107020424,0x1610b039054df427],
[0x93f0c35791845a45,0xe0da6f93b9fad58b,0x43532bcd3cacb472,0x8cd14a0b43279649,0x3958f4d162d32583,0x49b6052357f47c1b,0x23690d7ace2a3f06,0xb828024dddc694a9,0xf239b1b196c4458b,0xf15730c6b27b978,0x6aa3887149d1fc3c,0x3878f86a4673838f,0x669c6037b8ec6945,0xa3798ea68c57b778,0xe8c5e9cb1387770e,0x4fcbf93d6fe4e4bb],
[0xd43000919bb37e6f,0xa1c6a2cdd692201a,0x106e8f490640a552,0xf13c8384597011e9,0xbe477b79262dc491,0x97231a5a8bb63276,0x98a9c9a423e28e8f,0x1000c8b8f2463562,0x858b3766f0de9bf3,0x8270c00d93211a89,0x202e54a971e9e663,0x8db92628193cf9b2,0xe5b4830046b68d88,0x5cc98be1949e46f2,0x8350884d41004000,0x2d4048e4b12192b],
[0x8073e88fe9780064,0x49192055b8bc4308,0x51ab13c022a3ce22,0xe90643546d0db188,0xbcbad0e35158c1db,0xa403dd0700841a3b,0xcb9bcaa3a729be47,0x762a2f2dc4912ef5,0xc0000621c849235,0x5b8bc430851ab010,0x29050b0e6ecc41bc,0x3126f4df9c300341,0x50660ea1096951a6,0xeb49100d0837178a,0x145bc3d4824b71e9,0x20c814aa5cde5177],
[0x8bb96951908d4472,0x5206e74aa9963759,0x59fa64f3e6178318,0x3807a0c01620c011,0x5c4821350401000,0xb501c3c7c7071e,0xd8d8cb6ff1e5bdc7,0x66262d9bcc756222,0xc5bbc7461e2ad8bd,0x3935b3dae1c9fb7f,0x2725dc9bb77252db,0xc8e967236dac8b96,0x322ad9c8795f2185,0x46e14b2b2660df6,0x590e618438a68e89,0x9acc21eb2f8fac9],
[0x8bd97125a5a48f13,0xd1b852d213595280,0x3228254d6a85548,0xa0282a5c6e14b4fc,0x4fd3e00e7d000322,0x8254d4501aca954e,0x4d6cf6000c5c50d4,0x990c282374ae1562,0x959f30e376022a38,0x9f94730c6b000645,0x4923240ab717886,0x10a3575226c35f14,0x4d083747a48325d3,0xe1789e41c22cb808,0xf56f24c4b918cc64,0xed5211ec83223b14],
[0xb57716d6dc783668,0x4d283854f8e26a46,0x71a71806945a1a31,0x5e6b67b4bf93d2de,0x49cb391b2c645000,0x354286a746f27e14,0x89d8500005009e45,0xa9b1c4d48ce34e3,0xd28b43462bcd6c,0xf697f27a5bc93967,0x23658c8a14152cd5,0xd4821732486ccb8b,0xe19628851000c8b8,0xf412a6a91920550a,0xa956c9ed4c8d80e5,0x10037420d3064348],
[0xc6e4f52fc52d2155,0xf2f8d654a1435380,0x49f584e0ac830043,0x5752084cc7217320,0x86cca8be1909d46f,0x89f4969a3a2826fa,0xd09acc21eb2f8fac,0x900e7d0bbd43000c,0x892314048152aa85,0x52ab64f09f550a38,0xdfe8647b9e65cc4c,0x16fa012393906c8d,0xa1ad3797997a5dea,0x180000c84a0954aa,0xa44f8041ad4f627e,0xc93496fae05aab89],
[0xd211433d80034835,0xb54a360394260dd0,0x7800aa1131a4d518,0xe05bc4697313e5d5,0x9997166322934c93,0x4f41c2a7b878f970,0xe4ecbe1a2d2d0d35,0x2450d0e420388d80,0xdd0838e900d686e3,0x8a8fcd586c3888fa,0xd506a3808f4df23b,0xb4817a9e4b32752c,0x972a544c694f71a5,0x24c294771250cc09,0x416f24bdb89212d2,0x47d932ce5e65e89e],
[0xdb390f2be430a0a9,0x46b6a9349aa24366,0x63439b71342393ea,0xa04f6a655a24b554,0x905532395448b54b,0x21291239141a854d,0x1d14137d684d6610,0xf597c7d648073e88,0xfe97800644919212,0x40aa8942c294b0d5,0x1b53e4c00db188bc,0xbad2e6f2838d4556,0x2625be47735b548b,0xbd43000919a43766,0xf0de9bf386b7354e,0x4789e8dd2d45e8a5],
[0xb186ae286aacbd4f,0x51acbc4f20e1165c,0x47ab792625c8c66,0x3276a908f6418021,0x93cf94223c5078f0,0x20c0128e1c921743,0xd8a0bb969246dcd5,0x341712084d410040,0x1c547e00b500049,0xbbb8d2958d8cb622,0x2c5878ab986359c3,0xc7c7071edbfc796f,0x71d9bcc756ef1d0d,0x554e62f526e1c9fb,0x7f2725dc9bb77252,0xdbc8eb6b22e58c8a],
[0x9060084266390b99,0x4366545f0c91302,0x293a8de4f65713f9,0x6158c9755e254902,0xaa141a854d1d1413,0x7d684d6610f597c7,0xd648073e80019124,0x64855584e1789e52,0x3d3a0708b2e023d3,0x8a8fd6f24c5c694b,0x2e4634c31ace1e3e,0x3838f6dfe3cb7b8e,0xcde63ab778e86aaa,0x75c393f6fe4e5bb9,0x296de475b59176ce,0x43800645c798b326],
[0x8032100e5a12b06a,0xf5623793b0be4f42,0xe45a46716116b561,0xb0d506a0388d930a,0x51cc09400dd0809e,0x8dcd22a90a5a4228,0x67b000aa1572af13,0xe2806b6abca798e3,0x704f46e35952850d,0x5514afa9ada386ac,0x8c9a421163276993,0x9f762e7441c46c00,0x40001bcc200b3069,0x8f641802105c480,0x127d507cc3423312,0x1582f84e0ae0d81a],
[0x9737941c6a2cc11a,0x6df23bb213d76e24,0x8d291f72d45da0e0,0x10c5623a0d1ece3a,0x405203b572a54b18,0xaab31c6da11a88c9,0xe7c906008d5516b4,0x842242e64c590b91,0x302313c8de4ec2fc,0x5a46682e2410d7ac,0xc4e1d9aaa9cc5ea4,0xa1359843d65f1f59,0x201cfa177a860019,0x1246ab95789f1403,0x5829050b766f0de9,0xbf38270cc418f008],
[0xc632f2eb438c6071,0xd202e54a998e36d9,0x3cf920c01085cc82,0x751bc9e8608b68c5,0xabd58562645a5219,0x68721086bd66ff1e,0x4d554eb772512291,0xc21eb2f8fac900e7,0xd0bbd43000c89235,0x4aa9954eae55e27c,0x501201ac148285bb,0x3786f4e09c331063,0xc021c58032100e6a,0xca6bb2258c3546d7,0x111f53e38a0db188,0xbcbadb892893dbc9],
[0x8d670f1f1c1c7b6f,0xf1e5bdc766f31d5b,0xbc743555398bd49b,0x8727e5fc9eb7f272,0x5dc9bb77252dbc8e,0xb6b22e58c8ab6721,0xe57c8614152852d3,0xf35b55d209102832,0xcc9fcb1abe4aeae9,0x27ab6492a911baa2,0x456a7911a9a436a5,0x90848555a9a3a282,0x6fad09acc21eb2f8,0xfac900e7d0003224,0x8d5693786a8db64c,0xb406d8c49f260173],
[0xd5c7305e44896f11,0xa5c44bc7a4832293,0x4c8f4e85dea18006,0xece19c5b520e356c,0x489789e522934870,0x8b2e023d5bc9312e,0x4633193b54847b20,0xc010c9e7ca111e28,0x3c78106009470e49,0xba1ec505dcb4923,0x6e6a9b5344cd2508,0x368d80e6aca0b89,0x426a0802000016a,0x10d7ace2a3f0093,0x7771a52b1f1a0c6c,0x65b11162c3c55cc3],
[0xb1588e838042111f,0x8347b5203b4c606,0x34b89316f63d3819,0xf81aa3686d8c45ce,0x3197975a82e2410d,0x7ac6aaa721359843,0xd65f1f5925dea180,0xc29050b126f0d,0xe9bf38661cc40043,0x8b0064203855d4de,0x1aa36d932d01b631,0x27c9805ce3197975,0xa1c6adab134cd4d1,0x3357460e2a3f177a,0x86002af1ac6ecde1,0xbd37e70d71ead037],
[0xd4021af59c547eab,0x6498049bba9702ee,0x34a563e3418d8cb6,0x222c5878ab986359,0xc3c7c6ff1e5bdc76,0x6f31d5bbc746270e,0xcd554e62f526e1c9,0xf97f27a5dc9bb772,0x52dbc8eb6b22e58c,0x8ab6721e57c86141,0x52852d3fabe4b123,0x55a826fac87acbe3,0xeb24039f42ef50c0,0x322a6a6b2af24f6,0xf91de4087db71244,0xba41996a2ec85aed],
[0xa54b0a5213c4734f,0x659d3abb1b249c93,0xed290d91b435a6e2,0xe225d39bae2f2eb4,0xbbd43000c88d689f,0x6fad5dc58362744f,0x83827691d5823817,0x310e5bc3d1791385,0xd44c97112f215314,0x814ab23d3a177a86,0x1beb816aee2c38,0xd5f7305e65e96f11,0xa5c44bc7a4829ea3,0x5c8a4d323d3a070a,0xbad0e420388d80de,0xae109a8200800005],
[0xd884c29f69486c8d,0xa1ae7e48582a5cc4,0xc16f12d23ab02777,0x669cdd717975a1c6,0xaf93f0c24ec2fc5a,0x4660e236037460e2,0xa3f3561b0e223eb8,0x8f4df23bdc69493,0xa51dc49436f24bd,0xb892027a370a5a42,0x2867b1acabd57c96,0x246ab54d1d121359,0x843d65f1f59201cf,0xa177a868fe978006,0x45586379419a24f6,0x7f96e7dc5cc3e480],
[0x97975ac8ab0977a8,0x68fe978000e0e2cd,0x689f6fae05aab896,0xaed6dc783691f58c,0x61cb7924d290cdba,0x8f35488f37ea38c5,0xa75809376c3c85a1,0x359801d6554ba25c,0x7d6fb48aa4c8ab08,0xe0e2cd689f6fa,0xe05aab896aed6dc7,0x8392dd1e836a7b63,0x304988247ac4fba4,0x2542e340ac29492,0x83405a1d2262b481,0x3d4734f254d3abb1],
[0x97835a27dbeb576b,0x60e4b81740da9eeb,0x21e101143a0e01e2,0xc01084cc7217320,0x86cca48f5898893f,0xb02919bcc75b6b22,0x6580b26893f49d50,0x22e0fba40254b0a5,0x258ad20826fad09a,0xcc21eb2c03aca630,0x550a0d0168748b8f,0xadf4f51cd3c9534e,0xaec6c42614fb4a43,0x646d0d73f242c158,0xf73ccb98982de258,0x1c46c4eeecd39bae],
[0xa7da521b23686b4d,0xc5d44c97112f23eb,0x18388d80de842777,0x66e3a4035a1b8d58,0x6c3888fad506a380,0x8f4df23bdca95131,0xa53cc294771250cc,0x9416f24bdb89202,0x7a37348aa4296908,0xa19ec9cdd717975a,0x8fe97977a8600038,0x38b35b5952a4810f,0x9614a49728e0c569,0x16fa0084d6610f5,0x9601d6554ba25c7d,0x6fb48aa45dea1800],
[0xb78422e181ca7a0d,0xb59e9334a4324fe5,0x8d5223690a39241a,0x6291492a4721f56d,0x1454d412d4caf345,0x282d50b1a7c8e764,0x13627596d23449a7,0x92b48fe978004e4e,0x278f27662c41d88a,0x110729e836d80b1c,0x5ceb34cd48d1c89d,0x46f48a4252190848,0x241ca0cd127f3f89,0xecffa95400b74702,0xe61f240254b0a521,0x3c4734f75913abb1],
[0xa760db600b727a2e,0x89e01b972ad33f03,0x546d2e748cbcbad2,0xef50c00070716df5,0xc086cad1499a5219,0x27f2c6a911b4851c,0x920d3148a4952390,0xfab68a2a6a096a65,0x79a29416a858d3e4,0x73b209b13acb591a,0x248b84702e75993c,0x95a2ea238b786fb1,0xe9a245a67b0291a3,0xea454e6eb8bcbad4,0x7f4bcbbd430001c1,0xc4f1e4ecc5883b11],
[0xf1f5c4e3a403888f,0xae023d37c8eec622,0x91aa9ab72a544c69,0x4f71250cc09416f2,0x4bdb89212d2479ad,0xaca9cdd717975ac8,0xab08000e0e2c4fd6,0xa8de4fc2e9410a64,0xf42893b76b16115c,0x5043ad14a0b5a2da,0xd50b1b4c2ac9f239,0xd964f3641365884c,0x29d65ac9313d2344,0x948582a5c2383439,0x69cdd717975a5de,0xa18000e0e05c4b8f],
[0xa6cb089513acb691,0xe262468939021f0b,0x956906d1b01cd674,0xf2568ba88e4f64fc,0xb786fb1e9a245a67,0xb0291a3ea450d95a,0x1c3c7cb872765f0d,0x63c79e930fa4200,0x210690041e3d1bcc,0x75a5c7e68f9d4b6b,0x224020009602c401,0x9ee416ba18850e85,0x60be1382b20cf940,0x4d1462f4ed09acc2,0x1eb2c03aca4eeecd,0x930db64034d8a0bb],
[0xb7b8ecde63adc393,0xf6de475b59162823,0x70a5ad85ce31b7f8,0xf36eeb589fad46b6,0xb297975a5dea1800,0xe0e2d532aa0daab,0x2b6973550f7ad93c,0x1645584002a65546,0xb1560a5ad91b852b,0xde1432515498d645,0x584002a65546b04f,0x2acb775ae3793d0b,0x85042413f08e4ee7,0xec5845713107b452,0x82d58b43542c6d21,0xf927c8e764939590],
[0xdb791d6d645cb191,0x56ce43caf90c5e5d,0x6977a86c8ab08000,0xe0286b80c6971261,0x8cc01b7b1e9888b1,0x61e2adc0cfc6270e,0xcd554e96322a57c8,0x62e718c3546d1411,0xb9bfc790db5b452d,0x6cb775ad56d6e13f,0x5a8d6d6555668d53,0x9a1b8d1fcbcbad64,0x5584bbd430001c1c,0x5d6f8dc2864f8a57,0x83708cddb32ea000,0x4f2adadd189c3c7c],
[0xc159249d64225c0d,0x51b436c622e6f29b,0xe477b712465a8bb6,0x2a725c7480a3a3c6,0xe54a9421162638db,0x41e3f9939f7a547b,0xc0100000a711c047,0xa0126ee1583082c0,0x52de498826fac843,0xc797231887acb20e,0xf118cc01e3eb8803,0x9d670f1f1bfc796f,0x71d9bcc756222c5b,0xbc7461e2ac52c886,0x270ecd554e62f524,0xd6cf6b8727eddc94],
[0xc7a6f91de634a7b8,0xd292614a3b892866,0x4a0b7925edc4909,0x6923c38571645584,0xbbd4300027eba54d,0x2821889e8468a287,0xe2da3189a8440035,0x6690d301cd737bca,0xb4baaab2e8aa4b9a,0xa72e46b690db2782,0xc8ab080014b5c9ef,0x2ab2e8a9cb91ada4,0x36c9e08a48dc286b,0x809f948ab4d22a93,0x4571e3f38badec8a,0xb08000e15c44e96e],
[0xdc393b2f86831e3c,0xf4987d3440e88400,0x447c4908348020f1,0xe8de63ad2e3f347c,0xea5b5912010004b0,0x16200cf720b5d0c4,0x28742b05f09c1590,0x67ca0268a317a768,0x4d6610f59601d653,0x261b6c8069b14177,0xc7d7134d116d2440,0x3188a46aa6a9788e,0x6b46c1751285cc4,0x39710f65bc3d357a,0xbf23536c854c5205,0x2ab8a8fce223eb80],
[0xd7c0005e2bf8698f,0x55f000171afc1a23,0xd57c0005bebea410,0xe15c5bbd7a0011ea,0xbe40b61f5e40054b,0xaf71d2d9d77000dd,0xebd0ab3555e257d7,0x6000c3ebcd4e1415,0xd4001aaaf121c505,0x750016cebbc86141,0x5d4004afaed1b852,0xd7213f5d0000a0ae,0xb1bc9d8582820f89,0xf83d27a0f22b2258,0x908181b46c0735cd,0xa90919149a5c3c7c],
[0xc6c073,0x6081bd8100160e42,0x54baf6d0ac000007,0x360a41b42b000001,0xbd810dc5e2bfc7aa,0xf8001a15807305de,0xa196fafa5c6bf47a]]

def B0cP : List Nat := List.map fw (B0cP_0)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem B0unsat : ¬ FormulaSat B0F :=
  checkW_sound B0F (unpack 11 B0cK) 11 B0cP (by decide +kernel)

theorem L0 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 4 g0 t → 5 ≤ t :=
  size_of_unsat2 4 4 g0 B0rows (by decide) B0unsat

def g1 (x : Fin 5 → Bool) : Bool := (4008225440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def g2 (x : Fin 5 → Bool) : Bool := (4272466088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem L1 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 g1 t → 6 ≤ t := by
  intro t ht
  by_contra hlt
  have h0 : PEqualNP.MetaComplexity.HasCircuitSize 5 g1 5 := mono ht (by omega)
  have h1 := PermInputs.relabel_size (![0, 4, 1, 2, 3] : Fin 5 → Fin 5) g1 5 h0
  have e1 : (fun x => g1 (x ∘ (![0, 4, 1, 2, 3] : Fin 5 → Fin 5))) = g2 := funext (by decide +kernel)
  rw [e1] at h1
  have h2 := gate_elim 4 g2 true 4 ⟨fun i => (9 : ℕ).testBit i.val, by decide⟩ ⟨fun i => (3 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide⟩ h1
  have e2 : (fun x => g2 (Fin.snoc x true)) = g0 := funext (by decide +kernel)
  rw [e2] at h2
  have := L0 4 h2
  omega

def g3 (x : Fin 4 → Bool) : Bool := (60128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def B2rows : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]

def B2F : List (List ℕ) := enc2 4 3 (rowFun 4 g3) B2rows

set_option maxRecDepth 100000 in
def B2cK_0 : List (List Nat) := [
[0x81d03806c0d00000,0x0,0x0,0x32000,0x0,0x1800000,0x170000000000,0x0,0x0,0x2c00000015028,0x4c0001202204007,0x8000000000700000,0x0,0xd000030000000,0x160000500901001c,0x300500800c01001],
[0x8000000000000000,0x0,0x0,0x0,0x1900006200000000,0xc01782e00000,0x5a0000000,0x0,0x160,0x560a800029000,0xa01382604a00000,0x900000000,0x8c1,0x1000000000000000,0x4200000000000000,0x400000f81e],
[0x8000001380000000,0x0,0x0,0x26800000000,0x260000000002584a,0x920002400000000,0x4708c0002280,0x880,0x0,0x10c21000000,0x1040000000000020,0x3f0000000003e00,0x1e83c0760e81,0xc83806e000000000,0x6c0d41a033000000,0x0],
[0x8570000000005600,0x0,0x2a8000,0x0,0x54,0x14c0000000000,0x0,0x0,0x0,0xa4,0x0,0x0,0x2,0x8800000000000000,0xa0000,0x2780000000000000],
[0x86a0d20003400000,0x19c000000cc0000,0xca000000000,0xc818c00000000000,0x31000,0x0,0x308600be1782e80,0x0,0x0,0x5c000,0x0,0x5b00,0x5a0000000,0x0,0x164,0x2c000],
[0x800000000000770e,0xc1d4000000000000,0xe81cc390000,0x0,0x710e01bc37000,0x0,0x0,0x0,0x0,0x0,0x3680000000000,0x0,0x0,0x0,0x1b0,0x1ac00000],
[0x8000000000000000,0x0,0x890,0x0,0x22000000,0x21c0000000021,0x8000000000000000,0x0,0x0,0x10a00000000000,0x4200010620800,0x811000003f80000,0x1f83e87c0000000,0x3d8000,0x0,0x7a0f21e000000],
[0x8000000004d00000,0x991300000,0x971,0x2c0004a800000250,0x4980000024800000,0x9100000,0x9,0x2,0x3c00000000238000,0x4688c000,0x0,0x8b0000004500000,0x0,0x0,0x0,0x0],
[0x800000000528a414,0x6288000000002845,0x0,0x0,0x0,0x0,0x0,0x13e0,0x0,0x0,0x13c27400,0x0,0x13826c0,0x0,0x0,0x0],
[0x8000000000000000,0x2f45,0xe0000000005d8000,0x0,0x5d00000000000000,0x1720000000000000,0x0,0x2e0000000000,0x16e2d85a8,0xb40002cc000b2000,0x2c4580af00000000,0xae15a0000000000,0x1582ac0,0x2a8000000,0x54800000000,0x54000000000538a6],
[0x8d60000006a80000,0x6a0d30003480,0x1a2340678000,0x0,0x670cd000000000cc,0x658ca19200,0x190000000c,0x718c314000000003,0x1061800184304600,0x0,0x2fc5f00000000000,0x0,0x0,0x0,0x0,0x0],
[0x8e51c838c7100000,0x0,0x0,0x0,0x0,0x0,0x708000000000000,0x0,0x0,0xe000037c00000000,0xde00000000,0xdd1b80000000000,0x36c6d0000000000,0x0,0x0,0x6c8000000006c0d7],
[0x9032044040000020,0x3fc7f0fd0000007,0xe0fb1f43e4000001,0xf03dc000f6000000,0x0,0x1ea00,0x0,0x7a0000000,0x1e6000000,0x3c800000000,0x0,0xf1000000000001e,0x3bc000001dc0007,0x68000003b0758000,0xea000000,0x748e8000000738e6],
[0x8000000009900026,0x24c0978000000000,0x0,0x97000000000,0x12d,0x2584ac9512925000,0x12,0x724c494001242460,0x91000000000000,0x9092023e,0x4788e91c2364688c,0x91822e4588a91400,0x8,0x99122224408790e2,0x1a0000010c216428,0x8490820e41882904],
[0x8000000000000000,0x0,0x0,0x0,0x26e0009b000,0x0,0x0,0x0,0x26a000000,0x0,0x0,0x0,0x4d0000000000000,0x0,0x0,0x99800],
[0x8000000000000000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],
[0x8000000000000000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],
[0x400000000000,0x0]]

def B2cK : List Nat := List.map fw (B2cK_0)

set_option maxRecDepth 100000 in
def B2cP_0 : List (List Nat) := [
[0x83d72e365c78cf71,0x6325c48c50004e09,0xb2c0584b196713a0,0xd24e4029330704c4,0x9792f25ce186186c,0x419c6e13524d18,0x4431fa26e80c8113,0xb20377c7f86b1840,0x9c20026c7f95f2,0xc95a27d8fc068270,0x149a8392664c098,0x92f25e4b9c30c30d,0x8008338d38b21fcf,0xe0080d6308001384,0x4d8ff2be5924e9,0x11f63f01a0fd137],
[0x8c25a03c9678f159,0x43c1640ee58e3b16,0x18e958239d5f8e59,0x7c38a5d8e34b422e,0x5e8e43fe4209b907,0xc3dd460a240242,0x89c909af440c1c0f,0xb96e3ae5c8ed9663,0x9a5a8e89823bc005,0xad27630dc38360d8,0x8970050ce35c9a,0x924266488989218b,0x620c9d901bbe3fc3,0x58c20004e09b2be5,0x961a0fb93a00a4d4,0x269330884c42012f],
[0xcbe280001619461c,0xf2f8a00005825147,0x2cbe2800015f9442,0x577c9f80040650c,0x80ddf27e0009d942,0x20177c9f8000d650,0x47b5df27e0025f14,0x2096b49d800bbe4,0xfc7f5ad276000e79,0x3e1fb6b49d80020e,0x4f47e5ad2760001c,0x93c00a4c41b92f25,0xce186186c00419c6,0x993524a4cc91c590,0xfc7e09c1f72741a4,0x9c93b20377c7f86b],
[0x92f2a401ce587039,0x21bce386e38a1b4e,0x793e0007321d1510,0x107f4951fb2527e4,0x941f724e4e096a03,0x28777c9fdad27600,0xff2002a03d65f14,0xb70a78f497c5,0x2d729c3ce5f1,0x40000b4ca68f297c,0x500002d02983c65f,0x140000b3ca58f097,0xc500002ca2943ba5,0xf140000b20a48ec9,0x7c500002c72903aa,0x5f140000b14a38e9],
[0x9380d0558010671a,0x41b461b91090e1c1,0xc93400a4ccaa1312,0xa64bca90692721ac,0xa0ac8292afca213b,0x284b3ca5ac7290b0,0xca32c128a0009b1f,0x83ec4e0aa8020ce3,0x6c368c3732139c38,0x380d65056814c57e,0x5100006826655001,0x671a41b497b9108,0xe1aca0ac8292000f,0xc06826254c010671,0xac1b4973930961ac,0xa0aca294000fb068],
[0x83717caac29a8c07,0x80ec993a51c2e186,0x186c2584e0abc3a2,0xa2800a81ff2104dc,0x839cd20c41482907,0x27a0e49e2dc29eaf,0xca25df27e002bd95,0x82ac1a49c93b284b,0x4a2ac328cb1ca42,0xcf2960009b1382ae,0x30dc38370d800898,0x50ce34c9a9258b,0x21f8fc1552665509,0x79523ee4e96514ab,0xbe4fd64149276508,0x3594157e51000136],
[0x92039647ce491e38,0xe474e291c208576d,0x693b39e4f80003a5,0x1aaa8af0042060d4,0x808341fe0cc7e832,0x6e62f41b00106a27,0xdaa95c20e4f41c93,0xc0000e946aaa2085,0x74021030384040d8,0xff0343f40c90727a,0x823552b83eabd,0x95800066cad8f9af,0x6560000d32b43e2b,0xd95800001cac8042,0x60708081b1fe068,0x7e8196a827c1a001],
[0x9cc2ca01ce591f39,0x2478e391d38a470e,0x793eb5a4ec001cc2,0xa59044a790a47f8,0x98ba51c24d8b12dc,0x29e0023686d2c655,0xc9c9600004d8b112,0xdb5a4ec9c9600008,0xb095f400020ff9,0x2b3fa4a8fd9293f2,0x4a0fb92740650eef,0x93f0004e4b015e55,0x614d4603c0764c9d,0x28e170c30c3612cb,0xbe4fd5f9445b853c,0x13940257c039cd],
[0x8818c03722d0d78b,0x34c8393d4005856,0x814c594529641490,0xec820672ce004,0x1b8a106a281aa95c,0x83a1808292039859,0x52d83b70e2fc3300,0x20da58e3608a5545,0x78348c189c1cc1c9,0x3cb5a4ec9b16257e,0x5103594140058400,0x28d074598039cb0b,0xe7242f1c70ba7142,0xe41c1420d8008351,0x3ed54ae1052c873c,0x9f0392780014683a],
[0x83e3fc4c5c88d571,0xc345c50cb71031c3,0x60020ce59c829680,0xd650560945586519,0x639485905249b162,0x4005848393d0001a,0x1db542d22d1af02,0x852c205320498b03,0x4dc80d20cc008368,0xc370e0e92d81e400,0x5849b16259052435,0x94157e5100006807,0x6d508296800840c1,0x78ff054404130fd0,0x48d9c5d36116ed7c,0x5a29e10ea6042296],
[0xac72904d8b100020,0x819d328fd06e971c,0x796d0e29681d1fe2,0x62e1861c4f2d64d8,0xb12bf2880003696c,0xe4800b0a8d2d400,0x22796b2d2d545203,0xa2cc1a460c4e0e6a,0xfca22002c2001469,0x6a00840c13901046,0x3fc100fd03ed7859,0xb5d15cd6454b5714,0xea5c412940f8a403,0xc28e0eb164404560,0xf71483bc500e8994,0x2526208a97820a5c],
[0x89419e040cd95baf,0x65606995a0009953,0x262194ca8b80000,0x62540289065a04d,0x9400d00e56400265,0x4c00206696f00000,0xc4c00912801446b2,0xf02acac073240160,0x1cac8004ce971310,0xcb2dc00004897006,0x2440288d65804995,0x80e64802c650031a,0x24d46793419a4cce,0x686684a2b54a87d8,0xae3393104500e564,0x6995aaf656100161],
[0xa6d4c4cacb900000,0x62680488e66a0599,0x280c19c00c028921,0xa20446680f6545c0,0x6596e4c6119c796d,0x4c210d2e83f71a33,0x1c48c48a81ea2807,0x65242a9470a506c0,0x41a8b56c20a5ad0,0x216ac07c039591a6,0x5689b16258a51d60,0x9454005841c93c00,0x4101d0674ca99d4,0xca6d1fa5c4031992,0x2465c8899522064c,0x878d0006334b7809],
[0x8072b35ecac00020,0x80e833a974cea7c7,0xe26201032cba8073,0x961b0e68618622f2,0xf8a606c0041a8b9,0x39245ce391638a45,0x5b382e39e4f81c93,0xcb5a4ec0003a53e9,0x75472a02025d0008,0x3515e0dc5435f04a,0xd60100392780001d,0x2975203fcb980000,0x62680489766a0599,0x601419c00c028921,0xa20446680f196038,0x39591a656800265],
[0x9186be09c1c93c39,0xe4fad693b0000e94,0xba6152440cbb0010,0x6e2ec1a8af6d00c5,0xaf82720401080974,0x1fe5cd508885221e,0x6318de8a6321cd05,0x7141093709d4bc2,0x3dff05a7dc150ca0,0x632e154cc85851e,0x1d9f98937ec26628,0x8c4008001c403f00,0x6260c990b4b85b99,0x78150724f08393d4,0x5856994d586518,0x9b16233656d60945],
[0xa9f1f8988bc0504d,0xc271cd8de0080023,0x1088006255500bc6,0x6c05d968138601b0,0x6600339401c68936,0x39245c8000439a19,0xe386338a1887f82,0x28462adad8aa26c5,0x896994d00e565001,0x611a6568e793eaf6,0x562d693b20e4f400,0x10407419d328fc19,0xc020652615244081,0xb977157088320360,0x27300383515e72c,0x8d9c923471c8c9c5],
[0x8ac84a2b41b00106,0xa5e4e793eb5a4ec8,0x393d0724f0001040,0x74a5d4f8fc4c6a50,0x8117a008404170ff,0x4ad985cb5e15e41,0xc9e800208a5d4f8f,0xc2040d4bc8042020,0xb87f8256cc2e5af0,0xaf0680041b977206,0x5d94987a8aa331c6,0x434c05c06597501,0x2250678106565c88,0x393d0724f1001615,0x8a51c9b162000410,0x1d0674caa5d33a6d],
[0xad0298b28a52c829,0x20008203a0ce5f4b,0xda950fb15c6738e0,0x8c988bc1362c4b1c,0xa42002c20001d067,0x4caa5d33a6d208a7,0xc7e17c15b0903303,0x60027300383515e7,0x2c8d9c923471c8c9,0xc5230d7c139022f5,0x6b49d9cf27c0e49e,0x74a5d4f8fc20,0x898d4a17b0d07280,0x3c2616471c8a1c52,0x26d7c128fe008404,0x119cd0cc72432b5d],
[0x80106e2e01a8af6c,0x80b1af8270724f00,0x3a538a5c8197f0,0xb700c4f19800c008,0x19721c02446195,0x21a64c8633a030c8,0xc050ce006014490d,0x102233407b2a2e06,0x6cad8072b35ecac0,0xd32b40012d2604c4,0x9c9328ca2fc5f07e,0x97153c21d3604f53,0x2113304c52c2053,0x20498c0371cc0db8,0xb435dc90d68b034d,0xc80d24005849b162],
[0x8cd26634cad57b2b,0x821cc1943f4c,0x191739001c800043,0x8a1a87e8298502d9,0xb00b5b5a4ece793e,0x20e4f4001040743f,0x88103538c728e629,0x93042114c8b68b43,0x621486b726131339,0x6e1945f932069400,0x5856514a26c58800,0x694b4971302624e,0x40d6139cd3020107,0xe81f20208dab8a56,0xba2b08393d000411,0x472941fc4081b980],
[0x9040746180210105,0xc3fc169030563f41,0x4b66172d805a9072,0x7a0008229953e0d4,0xc280739245ce2915,0x2000107e9831965b,0x93304c7243622d88,0x4532608e69813961,0xa0e386784c2c01a0,0x106e6008197f1fe,0x5cce793eb5a4ec83,0x93d26c5896514a40,0x5841c93c0004101,0xd0694b4971472904,0xc09894a29c4e4a5c,0xc20031a24d467934],
[0xa64092e406a45910,0x2a5cc22730a2a844,0x429d10aa543ea630,0x8c98421a910f2a3c,0x3b25d07e96c1db9f,0x1c118c6fc5f1b515,0xc6838f19ee3466c5,0x31951446338918ae,0x1c6006800419cbe8,0x6d2d81aca0abf288,0xb04a2ac328cb14a3,0xac7290b3ca5ad329,0xab5ca72c82935eca,0xc0072b2b28a519b2,0xb64d8b12d0298800,0xb083927841c9e800],
[0x8a351a5a81d18900,0xd50c512020861ed,0x693b3986200003a3,0x1259082187000730,0xc418607628daa95c,0x51a5a80010430e01,0x7f8302060b08082,0x61fa091b48bb6ca2,0xe1af8b106c0041a9,0x8553c21e300dd732,0x13d3689b7fa164cb,0x633215cca85653,0x211fa0968b43600,0x100032642dc984c0,0xa2340488c4ce5b9,0x9200b6460246517e],
[0x22d01,0xd1896bc64d4b1920,0x6501410430e990,0xc88006bc64c40a00,0x2c3160c800052c64,0x8249362c4e40c780,0x4c864469ac82921,0x98c70008b0640692,0xc8292198c7000720,0x63c0106d2d81aca0,0x86931a0003318e18,0xafca23863180003,0x498d0764d8b125a3,0x16001c318c03a410,0xc3b543140012d18b]]

def B2cP : List Nat := List.map fw (B2cP_0)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem B2unsat : ¬ FormulaSat B2F :=
  checkW_sound B2F (unpack 11 B2cK) 11 B2cP (by decide +kernel)

theorem L2 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 4 g3 t → 4 ≤ t :=
  size_of_unsat2 4 3 g3 B2rows (by decide) B2unsat

def g4 (x : Fin 4 → Bool) : Bool := (61160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def B3rows : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]

def B3F : List (List ℕ) := enc2 4 3 (rowFun 4 g4) B3rows

set_option maxRecDepth 100000 in
def B3cK_0 : List (List Nat) := [
[0x8140260480880000,0x0,0x0,0x40,0x0,0x0,0x0,0x1e000000000000,0x0,0x1c00000000000,0xd00000000,0xc00,0x0,0x2c000000,0x500901001c,0x300500800c01001],
[0x8000000000000000,0x0,0x0,0x0,0x0,0x900002300000,0x440000000,0x0,0x0,0x8400000000,0x1001f00000000,0x780000000,0x740001c0360680,0xc800000000000000,0x3000000000000000,0x2e0000b015],
[0x8430841040000000,0x0,0x0,0x20000000000,0x1f8000000000003e,0x1e80000000,0x3c0760001d00,0x720,0xe01b836000000000,0xd41a000000,0xcc0000000000019,0x310000000003000,0x1782e05a0b01,0x582a052000000000,0x5009c13025000000,0x0],
[0x84b0000000004a00,0x490900000,0x238000,0x0,0x46,0x1140000000000,0x0,0x0,0x0,0x88,0x0,0x0,0x0,0x0,0x0,0x0],
[0x85d0b80000000000,0x16c000000b40000,0xb21602b8560,0x55000000,0x5400000000000,0x5300014,0x82885009e1382680,0x0,0x0,0x0,0x0,0x0,0x0,0x4c000000000000,0x0,0x0],
[0x8000000000006d0d,0x81ac000000000000,0xd41a4340000,0x0,0x670cc19432000,0x0,0x0,0x318000000,0x0,0x0,0x0,0x3100000,0x308000c00000,0x0,0xbe000,0x17800000],
[0x8000000000000000,0x0,0x0,0x0,0x1f000000,0x1e,0xc000000000000000,0x0,0x0,0xf400000000000,0x3c8000001e000,0x3b80000,0x1d8000000000000,0x3a8740,0x1cc39071000000,0x700de1b800000],
[0x8000000000000000,0x890000000,0x880,0x43800000218,0x42800,0x21,0x8,0x3000000000000000,0x208000,0x40880000,0x0,0x7f0000003f00000,0x0,0x0,0x0,0x3e800],
[0x8000000004989212,0x2240478000002384,0x6800000000000000,0x0,0x0,0x0,0x8,0xc000000000000000,0x0,0x0,0x0,0x0,0x0,0x8b000000450000,0x0,0x0],
[0x8000000000000000,0x0,0x548000,0x2a000000000000,0xa7,0x14c0000000000000,0x0,0x0,0x294520,0x28c00000000,0x2885080000000000,0xa013e0000000013,0xc2740009c0000000,0x9b134264000000,0x2604b800000000,0x4b0000000004a894],
[0x8000000006180000,0x610c10000000,0x1802fc5f0000,0x2f400000178000,0x1762e8000b9,0x5c0b716c00,0x16a000000b,0x41662c8000000002,0xc45800015e2b8568,0x0,0x2b05580000000000,0x0,0x0,0x0,0x154000,0x0],
[0x8d019e3386680000,0x0,0x0,0x0,0x0,0x0,0x660cb0000000000,0x0,0x0,0x0,0x0,0xca0000000000000,0x324640c70000000,0x0,0x0,0x63000000000628c4],
[0x8eb000000750e91d,0x39c000001cc3947,0x20e3000000710e10,0x38000000000000,0x0,0x6f80000000,0x0,0x0,0xde000000000,0x1ba00000000000,0x6e,0x1b,0x6000000000003680,0x3646c0000,0x35c6b0d5000000,0x6a0d3000000690d1],
[0x80023c0008e91c23,0x6000000000000000,0x4688c9182,0x2e00000000000000,0x4588a914,0x2264488880000000,0x4408790,0xe000434860002160,0x0,0x2144248410720c,0x4148210320440480,0xff1fc3f40000000,0x3f07,0xd8fa0003e47c0001,0xee3d87a8f41e63c8,0x788f01de3b8768ec],
[0x8000000000000000,0x0,0x0,0x0,0x24400000000,0x0,0x0,0x0,0x90800000000000,0x0,0x0,0x12000,0x0,0x0,0x0,0x23e00000000],
[0x8000000000000000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],
[0x8000000000000000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],
[0x10,0x0,0x0]]

def B3cK : List Nat := List.map fw (B3cK_0)

set_option maxRecDepth 100000 in
def B3cP_0 : List (List Nat) := [
[0x92f05ee5c63b8f17,0xce2c5b3891640009,0xc136580b09632ce2,0x741a4920052660a8,0x9891b25e469c30b0,0xd8008338ba26a43,0xe2a8703f4489018e,0xc2763aeef8e90d62,0xbc001384004d8ff2,0xbe58a7d8fc068246,0x149a82b26647098,0x91b25e469c30b00d,0x8008338ba8aa1c4f,0xe0080d62bc001384,0x4d8ff2be58a4e9,0x11f63f01a0fd122],
[0x86b15eb3c6e2ca1b,0x6b206d2c71b2b106,0xbac31a8b04692bf1,0xa12f866cbb19c968,0x3fcbd19e7fc79137,0x1e201870a8c12080,0x47a1391e75e87683,0x81cb2dc6acb91ad2,0xcc68cb51a73046c0,0xb5a49858387050,0x1b00112e00a19c62,0x13521a4cc8593121,0x516c3c13b1d777c7,0x486b15e0009c1365,0x7cb2c341f724a014,0x9a8402660e498832],
[0x8d497c4ac002c326,0x234a5f12b000b049,0x80d097c4ac002bf2,0x5e3b2ef92a00080c,0x970ebbbe4a80013b,0x25a3aaef92a0001a,0xc960e0bbe4a8004b,0xe2563bad69260017,0x7c950e8b5a498001,0xcf25239ed6926000,0x41c940e6b5a49800,0x3924e0149882925,0xe469c30b00d80083,0x38c126a4389990c8,0xb21d8fc1233ee494,0x349242763aeef8e9],
[0x86b258b289a8003e,0xc1a09793c00e72c3,0x31c90ca71c321c50,0xc673c948003990e8,0x9d8083fa44cfd912,0x3f2444fb91027045,0x90192ebbe4aad692,0x60007f90013a1bf2,0xf8958005b84e46f4,0xbe2560016b9381bb,0x2f8958005a04dc6e,0x4be256001679361b,0x72f8958005944d46,0xd4be256001641341,0xb32f89580058e4cc,0x6bcbe25600162132],
[0x92d0d64b15f92f00,0x4d89c0682800083,0x38b90da2c1c68367,0xe0ac9a0052664f8,0x9893d25e4f034924,0xd64b16213257e4b,0xc9d92d59e4d96393,0x35864c5609300004,0xd8fc1f62704fc010,0x671721b45838d06a,0xe1c1506b258b1099,0x2bf25e0003413327,0xc008338c00da46dc,0x883c0d64b1641340,0x7e03413127a008,0x338c30da469c983e],
[0x8111fa041aa08c06,0x80041b8ab5561154,0x602e076479d28cc7,0xc2c036115270506,0x1d13b4004e8ff8f2,0x26e3c4e68f020a3b,0xc8392807249d6e13,0x957e4beef92a0015,0xeca11400d24909d9,0x2d5824c16193158e,0x4cd679360004d89c,0x141160e1c1486c00,0x44c0028671824d48,0x74590ec7e09f9332,0x7c4bc9e1f724ab28,0x9addf254b209a13b],
[0x9390004e50094900,0xe734849cb2107248,0x39c720c714829042,0x8f6b4931cf252000,0x1d28d55452002103,0x4e404130ff04a3f,0x4123731540d80083,0x5118d54a31072500,0xe493800074a35551,0x428e01081813202,0x487f8111fa04083,0x928000411aa9461c,0x95eca10003365147,0x1d7b284000699441,0xc55eca100000e50c,0x2103026404090ff],
[0x9cf2520e49380051,0xa0e8e614f00e72c8,0x41c920e71c831c52,0xa73c94dad24c000,0xe610529c1f53c844,0x3fc475d28cc26c53,0x16e1390011b43694,0xd2824e4a500026c5,0x308b5ad24c4e4a50,0x40052ca4a00010,0x7fc8a1fd2267ec89,0x1f92227dc8820325,0xd77c95000272528a,0x42ab08aa301703b2,0x3ce94663861601b0,0x8addf254afc97adc],
[0xb5b13aa783da960e,0xea4839c601931606,0xc5417441c942002,0x96b409bac8268b10,0x9900007641033951,0x20dc4783511ad5,0x4a341d0a0414849c,0xc29e96c16b871581,0x980106d29b1b03f2,0xaa2901a45744e0d2,0xe493dad24c4d8a6,0x2bf25e1ac9620029,0x60014683a2a001ce,0x584f392138e384d3,0x8a1320e08f06c004,0x1a88c6aa5188294e],
[0xc550e514836c500d,0x49841c25e0669701,0x81fe23ae345e38a1,0x70e205a06c00419c,0xa89052a41ac962c1,0x260b0c98ac42644d,0x8a620029641c9400,0xd00edaa15313ad,0x680e2920e69801bc,0x54174e305c866004,0x1b45838705896c0a,0xa002964d8a62c426,0x41ac962bf25e0003,0x403b6a8414a90042,0x608c8081f1fe064,0x7e8186ce2a1af8a3],
[0x9cd72e560039cd0a,0x871c29c2112ea443,0x7c5316a978199cf2,0x52800a5ac32624d8,0xa60000ce7101b9ca,0x390e2cab8674b40b,0xff11d70c2c22795,0x526c5315f92f0001,0xb4ab06840052d469,0x5400113caa9536aa,0x2481d1500d22ba27,0x6957e4bd0014b00,0xa34aa00420606c8,0x81a1fe05c7e8166,0xb4271ac8986ae255,0x498745201b94706b],
[0x8d11f6fc824bf108,0xe34ca20072875eca,0x10004c29a9311923,0x2865cad80319a03c,0x6591767422c04000,0x621c028821a23e,0x8678f87ea129f704,0x61a651003943af65,0x8002654bc9c8c91,0x952b427d4a875848,0x16a2b8bd4c40e900,0x14b58e4cc9b14c00,0x19c1b9cd71e5645,0x329d0f50b03045f1,0x8c9a820a00296b3c,0x9b13629800033837],
[0x88e40052d6b93826,0xc5314695400019d3,0xa6539a720e51c40,0x6e578400081eac8c,0x48ca0063447c8cf,0x1ee3347b57b28434,0xca20004b464cae80,0x31a20306791919a4,0x6065917654218040,0xa224018837f4,0x12df8848330018cb,0x95b336514039431a,0x65100026a4c4984c,0x91942b800c6780e1,0x9a46065917664228,0x400000a21401883],
[0xb60148d785035a13,0x241c94000526a5d4,0xc90406a580020fd0,0x403fc0f103036404,0xd360148d785035a,0x1320d0008372bc71,0x42e9cb0ac7242ac2,0x80bd0882c1052124,0x1c9403924f6b4930,0x7419d30a934ca,0xa5d33a9939a57c3e,0x2a415319c654340c,0x4e7821a722b4650a,0xe1932ba97c1a2630,0x769ac2125b0a2e2c,0xabb8f2b2e5cac41d],
[0x9275a04dd6513559,0x4d1621320000e83,0x396400e72c821c92,0x671c811c520273c,0x94dad24c0001d1cc,0x20658c2b1ca00f08,0x84d9c920071c7f9c,0x51fcd6c0d1cf2536,0xb493000074a4ce60,0x37202588039c90c2,0x72c2dc2e14f09851,0x1c71fa7147e36704,0x4d7c0f1cf2536b49,0x3000074a5d4f9cc0,0x6e3fcb08041fa080,0x7f81e20606c8081a],
[0x9cc1fa5944080400,0x974188031100244,0x2389162cbc06b280,0x16c90054500d8328,0x1a8e126344908cf,0x2403348fb5602c3f,0x21032c6404b10f,0xf2c20d8008352c04,0x14a71cd2bea783da,0x980f29981fa960ee,0x9901ea920e69801b,0xc601931686239218,0x716060b901811505,0xd38c17201ca19362,0x98b049820029634c,0xa257b28441c94039],
[0xdad24c0001d10420,0x43f0e396700e72c2,0xf9c90b271c299c50,0xa50b45342513f084,0x4bc1f12873c94800,0x51ca414a29c3980d,0xcb303f4ce221c90c,0x50040022d87900a2,0x54c8a401245d978,0xd6480281a001194,0xc1b8931a248467,0x92019a47db08206a,0xc0588294e26c5316,0x513500e50d0014b0,0x7249c69944af6508,0x3a0d297147192],
[0x92907249c0003a0d,0x29714725e5209894,0xa26a5389c8c91cc2,0xd40f53295a720308,0xca15c8b21dd30037,0x52e281c60bb6be07,0xa2a8731fc0114989,0xa2024021185526c5,0x316413440052d621,0x3220e4a2d6926000,0xe834a5e4c49a939,0x1922084087e03539,0x25a4021011fc3fc7,0xe1072516b4930002,0x84087e1c52d0010,0x7f8fd2023fc83928],
[0xa612b8654ad2642d,0x6800a5ac42644d8a,0x60000d29793126a4,0xe4648e68352d81de,0x2c0c252e285c883d,0x84e1710014b5904d,0x9b14c0001a4e683,0x54c85acad1942b89,0x901ea6006ee40613,0x8c1771643bc550e6,0xa5c50a9313509c2d,0xc230ac728039c92d,0x2714b41c72ce0d00,0x8372cc3f4b29032,0xc6414a7136298b20,0x9a2c4264800a59cf],
[0xb8f17d14c5bb8b16,0xd14459b89164e1c5,0x686800419cb21362,0x98800a5ad7270b3c,0x9b2c7266b0c98ac1,0x260afc9786b2581b,0x4ab0000745b80210,0x30424040e8ff02e3,0xf40b36514ad744f3,0x5912cd5c49836002,0xd4b6105212730b5,0x5ad24c0e49390725,0x34a5c51c9794,0x82625289a94e03a4,0xe4648b68738a82ed,0x4989a71a0de11857],
[0x9320cc5d0004542e,0xc2e5621320cc5d00,0x38c2ea008369560,0xd64b034973000198,0xba0ad57e4bdc3172,0x1a4b982d26c53,0x12d171000e18b901,0x46a85bc821700009,0x68b89466a85bc001,0x42e024546954074,0x5b8003542de5b4c9,0x95d4e610d4e87a4d,0x61094a8754c60ed4,0x886f4be0d14786c4,0xba0c52d82d73e32e,0x2f8c872e31e2b8bf],
[0x2,0x2741d16e5245e1ad,0x1790005e80e1042e,0x980bb8006b45e43,0x9a00297150bb0005,0x245e01b936298e30,0xba8004c05dc5d2c4]]

def B3cP : List Nat := List.map fw (B3cP_0)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem B3unsat : ¬ FormulaSat B3F :=
  checkW_sound B3F (unpack 11 B3cK) 11 B3cP (by decide +kernel)

theorem L3 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 4 g4 t → 4 ≤ t :=
  size_of_unsat2 4 3 g4 B3rows (by decide) B3unsat

def g5 (x : Fin 5 → Bool) : Bool := (4008241888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem L4 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 g5 t → 6 ≤ t := by
  intro t ht
  by_contra hlt
  have h0 : PEqualNP.MetaComplexity.HasCircuitSize 5 g5 5 := mono ht (by omega)
  have h1 := h0
  have h2 := gate_elim2 4 g5 3 ⟨fun i => (3 : ℕ).testBit i.val, by decide⟩ ⟨fun i => (5 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide⟩ ⟨fun i => (3 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide⟩ h1
  have e0 : (fun x => g5 (Fin.snoc x false)) = g3 := funext (by decide +kernel)
  have e1 : (fun x => g5 (Fin.snoc x true)) = g4 := funext (by decide +kernel)
  rw [e0, e1] at h2
  rcases h2 with h2 | h2
  · have := L2 3 h2
    omega
  · have := L3 3 h2
    omega

def g6 (x : Fin 6 → Bool) : Bool := (17215267827425520288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem L5 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 g6 t → 8 ≤ t := by
  intro t ht
  by_contra hlt
  have h0 : PEqualNP.MetaComplexity.HasCircuitSize 6 g6 7 := mono ht (by omega)
  have h1 := h0
  have h2 := gate_elim2 5 g6 5 ⟨fun i => (6 : ℕ).testBit i.val, by decide⟩ ⟨fun i => (5 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide⟩ ⟨fun i => (5 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide⟩ h1
  have e0 : (fun x => g6 (Fin.snoc x false)) = g1 := funext (by decide +kernel)
  have e1 : (fun x => g6 (Fin.snoc x true)) = g5 := funext (by decide +kernel)
  rw [e0, e1] at h2
  rcases h2 with h2 | h2
  · have := L1 5 h2
    omega
  · have := L4 5 h2
    omega

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215267827425520288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t :=
  L5

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 12]⟩], 13⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215267827425520288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_76573__k8

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_76573__k8 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215267827425520288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215267827425520288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_76573__k8.upper, PEqualNP.Outside.V_meta_76573__k8.lower⟩
