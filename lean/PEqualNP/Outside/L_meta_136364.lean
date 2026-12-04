import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_136364
section Part1

-- Circuit normalization and gate elimination from L_meta_10824 at 855573c15c16919a45e24e6c848232997ae176cb.
namespace Lib.Helpers
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds
def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w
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
end Lib.Helpers
namespace Lib.Helpers
open PEqualNP.MetaComplexity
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
end Lib.Helpers
namespace Lib.Helpers
open PEqualNP.MetaComplexity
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
end Lib.Helpers
namespace Lib.Helpers
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds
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
end Lib.Helpers
namespace Lib.Helpers
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds
def CleanGate (m : ℕ) (g : Gate) : Prop :=
  (g.op = GateOp.not ∧ ∃ j, j < m ∧ g.inputs = [j]) ∨
  ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ j k, j < m ∧ k < m ∧ g.inputs = [j, k])
def CleanL (m : ℕ) (gs : List Gate) : Prop :=
  ∀ (p : ℕ) (g : Gate), gs[p]? = some g → CleanGate (m + p) g
theorem CleanGate.nok {m : ℕ} {g : Gate} (h : CleanGate m g) : NOk g := by
  rcases h with ⟨h1, j, _, h2⟩ | ⟨h1 | h1, j, k, _, _, h2⟩
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [h1]; exact Or.inr (Or.inr rfl)
    · rw [h2]; simp
    · intro _; rw [h2]; simp
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [h1]; exact Or.inl rfl
    · rw [h2]; simp
    · intro h; rw [h1] at h; cases h
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [h1]; exact Or.inr (Or.inl rfl)
    · rw [h2]; simp
    · intro h; rw [h1] at h; cases h
theorem CleanGate.lt {m : ℕ} {g : Gate} (h : CleanGate m g) : ∀ a ∈ g.inputs, a < m := by
  intro a ha
  rcases h with ⟨_, j, hj, h2⟩ | ⟨_, j, k, hj, hk, h2⟩
  · rw [h2] at ha
    simp at ha
    subst ha; exact hj
  · rw [h2] at ha
    simp at ha
    rcases ha with rfl | rfl
    · exact hj
    · exact hk
theorem clean_nok (m : ℕ) (gs : List Gate) (h : CleanL m gs) : ∀ g ∈ gs, NOk g := by
  intro g hg
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 hg
  exact (h p g hp).nok
theorem simplify_clean (op : GateOp) (m : ℕ) (ins : List Stat) (hv : ∀ s ∈ ins, s.Valid m) :
    ∀ g ∈ (simplify op m ins).1, CleanGate m g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg
    subst hg
    refine Or.inr ⟨Or.inl rfl, _, _, ?_, ?_, rfl⟩
    · exact hv _ List.mem_cons_self
    · exact hv _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg
    subst hg
    refine Or.inr ⟨Or.inr rfl, _, _, ?_, ?_, rfl⟩
    · exact hv _ List.mem_cons_self
    · exact hv _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;> simp [simpNot] at hg
    subst hg
    refine Or.inl ⟨rfl, _, ?_, rfl⟩
    exact hv _ List.mem_cons_self
  · simp at hg
  · simp at hg
private theorem optionListSome {α : Type} (o : Option α) (k : ℕ) (a : α)
    (h : o.toList[k]? = some a) : k = 0 ∧ a ∈ o := by
  cases o with
  | none => simp at h
  | some b =>
    cases k with
    | zero => simp at h; simp [h]
    | succ k => simp at h

theorem clean_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      CleanL n acc.2 → CleanL n (elim n gs acc).2 := by
  induction gs with
  | nil => intro w acc _ _ h; exact h
  | cons g gs ih =>
    intro w acc hok hinv hcl
    have hinv' : Inv n y (wiresFrom [g] w) (elimStep n acc g) :=
      inv_elim n y hy [g] w acc (fun g' hg' => hok g' (by simp at hg'; simp [hg'])) hinv
    refine ih _ (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg')) hinv' ?_
    intro p g' hp
    have hp' : (acc.2 ++ (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList)[p]? = some g' := hp
    by_cases hlt : p < acc.2.length
    · rw [List.getElem?_append_left hlt] at hp'
      exact hcl p g' hp'
    · rw [List.getElem?_append_right (by omega)] at hp'
      obtain ⟨h0, hmem⟩ := optionListSome _ _ _ hp'
      have hpl : p = acc.2.length := by omega
      rw [hpl]
      exact simplify_clean _ _ _ (fun s hs => by
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        exact (hinv.2 a).1) g' hmem
def HasClean (n : ℕ) (f : (Fin n → Bool) → Bool) (s : ℕ) : Prop :=
  ∃ (gs : List Gate) (o : ℕ), CleanL n gs ∧ gs.length ≤ s ∧
    ∀ x : Fin n → Bool, (wiresFrom gs (List.ofFn x)).getD o false = f x
def idStats (n : ℕ) : List Stat := List.ofFn (fun i : Fin n => Stat.wire i)
theorem inv_id (n : ℕ) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y) (idStats n, []) := by
  refine ⟨by simp [idStats], ?_⟩
  intro i
  by_cases hlt : i < n
  · simp [idStats, hlt, Stat.Valid, Stat.val, wiresFrom]
  · rw [List.getD_eq_default _ _ (by simp [idStats]; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨trivial, rfl⟩
theorem clean_of (n : ℕ) (f : (Fin n → Bool) → Bool) (s : ℕ)
    (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (h : HasCircuitSize n f s) : HasClean n f s := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  have hok : ∀ g ∈ C.gates, Ok g := ok
  set acc := elim n C.gates (idStats n, []) with hacc
  have hinv : ∀ y : Fin n → Bool,
      Inv n (List.ofFn y) (wiresFrom C.gates (List.ofFn y)) acc :=
    fun y => inv_elim n _ (by simp) C.gates _ _ hok (inv_id n y)
  have hval : ∀ y : Fin n → Bool,
      (acc.1.getD C.output (Stat.const false)).val (wiresFrom acc.2 (List.ofFn y)) = f y := by
    intro y
    rw [((hinv y).2 C.output).2, ← hev y]; rfl
  cases hst : acc.1.getD C.output (Stat.const false) with
  | const c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | wire j =>
    refine ⟨acc.2, j, ?_, ?_, ?_⟩
    · exact clean_elim n (List.ofFn fun _ : Fin n => false) (by simp) C.gates _ _ hok
        (inv_id n _) (by intro p g hp; simp at hp)
    · have := elim_len n C.gates (idStats n, [])
      rw [← hacc] at this
      simp only [List.length_nil, zero_add] at this
      omega
    · intro y
      have := hval y
      rw [hst] at this
      exact this
theorem getD_ofFn {α : Type} (m : ℕ) (F : Fin m → α) (d : α) (j : Fin m) :
    (List.ofFn F).getD j d = F j := by
  simp
def statAt (n : ℕ) (i : Fin (n + 1)) (b : Bool) : List Stat :=
  List.ofFn (Fin.insertNth i (Stat.const b) (fun k : Fin n => Stat.wire k) : Fin (n + 1) → Stat)
theorem statAt_length (n : ℕ) (i : Fin (n + 1)) (b : Bool) : (statAt n i b).length = n + 1 := by
  simp [statAt]
theorem statAt_at (n : ℕ) (i : Fin (n + 1)) (b : Bool) :
    (statAt n i b).getD i (Stat.const false) = Stat.const b := by
  rw [statAt, getD_ofFn, Fin.insertNth_apply_same]
theorem statAt_above (n : ℕ) (i : Fin (n + 1)) (b : Bool) (k : Fin n) :
    (statAt n i b).getD (i.succAbove k) (Stat.const false) = Stat.wire k := by
  rw [statAt, getD_ofFn, Fin.insertNth_apply_succAbove]
theorem inv_at (n : ℕ) (i : Fin (n + 1)) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn (Fin.insertNth i b y : Fin (n + 1) → Bool))
      (statAt n i b, []) := by
  refine ⟨by simp [statAt], ?_⟩
  have key : ∀ j : Fin (n + 1),
      ((statAt n i b).getD j (Stat.const false)).Valid (n + 0) ∧
      ((statAt n i b).getD j (Stat.const false)).val (List.ofFn y)
        = (List.ofFn (Fin.insertNth i b y : Fin (n + 1) → Bool)).getD j false := by
    intro j
    rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
    · rw [statAt_at, getD_ofFn, Fin.insertNth_apply_same]
      exact ⟨trivial, rfl⟩
    · rw [statAt_above, getD_ofFn, Fin.insertNth_apply_succAbove]
      refine ⟨?_, ?_⟩
      · show (k : ℕ) < n + 0
        have := k.isLt
        omega
      · show (List.ofFn y).getD k false = y k
        exact getD_ofFn n y false k
  intro j
  by_cases hlt : j < n + 1
  · exact key ⟨j, hlt⟩
  · show ((statAt n i b).getD j (Stat.const false)).Valid (n + 0) ∧
      ((statAt n i b).getD j (Stat.const false)).val (List.ofFn y)
        = (List.ofFn (Fin.insertNth i b y : Fin (n + 1) → Bool)).getD j false
    rw [List.getD_eq_default _ _ (by rw [statAt_length]; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨trivial, rfl⟩
def stF (n : ℕ) (gs : List Gate) (i : Fin (n + 1)) (b : Bool) (a : ℕ) : Stat :=
  (elim n gs (statAt n i b, [])).1.getD a (Stat.const false)
theorem stF_self (n : ℕ) (gs : List Gate) (i : Fin (n + 1)) (b : Bool) :
    stF n gs i b i = Stat.const b := by
  show (elim n gs (statAt n i b, [])).1.getD i (Stat.const false) = _
  rw [elim_getD n i _ gs _ (by
    show (i : ℕ) < (statAt n i b).length
    rw [statAt_length]; exact i.isLt)]
  exact statAt_at n i b
theorem split_at {α : Type} : ∀ (l : List α) (p : ℕ) (g : α), l[p]? = some g →
    ∃ pre post, l = pre ++ g :: post ∧ pre.length = p := by
  intro l
  induction l with
  | nil => intro p g h; simp at h
  | cons x l ih =>
    intro p g h
    cases p with
    | zero =>
      simp at h
      subst h
      exact ⟨[], l, rfl, rfl⟩
    | succ p =>
      simp at h
      obtain ⟨pre, post, rfl, rfl⟩ := ih p g h
      exact ⟨x :: pre, post, rfl, rfl⟩
theorem elim_split_getD (n : ℕ) (pre : List Gate) (g : Gate) (post : List Gate)
    (acc : List Stat × List Gate) (a : ℕ) (d : Stat) (h : a ≤ acc.1.length + pre.length) :
    (elim n (pre ++ g :: post) acc).1.getD a d = (elimStep n (elim n pre acc) g).1.getD a d := by
  rw [elim_append, elim_cons, elim_getD n a d post _ (by
    show a < ((elim n pre acc).1 ++ [_]).length
    rw [List.length_append, elim_fst_len, List.length_singleton]; omega)]
theorem elim_split_getD_lt (n : ℕ) (pre : List Gate) (g : Gate) (post : List Gate)
    (acc : List Stat × List Gate) (a : ℕ) (d : Stat) (h : a < acc.1.length + pre.length) :
    (elim n (pre ++ g :: post) acc).1.getD a d = (elim n pre acc).1.getD a d := by
  rw [elim_split_getD n pre g post acc a d (le_of_lt h)]
  show ((elim n pre acc).1 ++ [_]).getD a d = _
  exact getD_snoc_ne _ _ _ _ (by rw [elim_fst_len]; omega)
theorem const_of_read (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) (p : ℕ) (g : Gate)
    (hp : gs[p]? = some g) (hg : NOk g) (a : ℕ) (ha : a ∈ g.inputs)
    (hlt : a < acc.1.length + p)
    (hc : (elim n gs acc).1.getD a (Stat.const false) = Stat.const (fixBit g)) :
    ∃ c, (elim n gs acc).1.getD (acc.1.length + p) (Stat.const false) = Stat.const c := by
  obtain ⟨pre, post, rfl, rfl⟩ := split_at gs p g hp
  rw [elim_split_getD_lt n pre g post acc a _ hlt] at hc
  obtain ⟨c, hc'⟩ := elimStep_const n (elim n pre acc) g hg a ha hc
  refine ⟨c, ?_⟩
  rw [elim_split_getD n pre g post acc _ _ (le_refl _)]
  rw [elim_fst_len] at hc'
  exact hc'
theorem elim_count (n : ℕ) (acc : List Stat × List Gate) : ∀ gs : List Gate,
    (∀ g ∈ gs, NOk g) → ∀ S : Finset ℕ,
    (∀ p ∈ S, ∃ g, gs[p]? = some g ∧ ∃ a ∈ g.inputs, a < acc.1.length + p ∧
        ∃ c, (elim n gs acc).1.getD a (Stat.const false) = Stat.const c) →
      (elim n gs acc).2.length + S.card ≤ acc.2.length + gs.length := by
  intro gs
  induction gs using List.reverseRecOn with
  | nil =>
    intro _ S hS
    have hE : S = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨g, hg, _⟩ := hS p hp
      simp at hg
    subst hE
    simp [elim]
  | append_singleton gs g ih =>
    intro hok S hS
    have hstep : elim n (gs ++ [g]) acc = elimStep n (elim n gs acc) g := by
      rw [elim_append]; rfl
    have hpre : ∀ (a : ℕ) (d : Stat), a < acc.1.length + gs.length →
        (elim n (gs ++ [g]) acc).1.getD a d = (elim n gs acc).1.getD a d :=
      fun a d h => elim_split_getD_lt n gs g [] acc a d h
    have hok' : ∀ g' ∈ gs, NOk g' := fun g' h => hok g' (List.mem_append_left _ h)
    have ih' := ih hok' (S.erase gs.length) (by
      intro p hp
      obtain ⟨hne, hpS⟩ := Finset.mem_erase.1 hp
      obtain ⟨g', hg', a, ha, hlt, c, hc⟩ := hS p hpS
      have hpl : p < gs.length := by
        obtain ⟨h1, _⟩ := List.getElem?_eq_some_iff.1 hg'
        rw [List.length_append, List.length_singleton] at h1
        omega
      rw [List.getElem?_append_left hpl] at hg'
      rw [hpre a _ (by omega)] at hc
      exact ⟨g', hg', a, ha, hlt, c, hc⟩)
    rw [hstep, List.length_append, List.length_singleton]
    by_cases hin : gs.length ∈ S
    · obtain ⟨g', hg', a, ha, hlt, c, hc⟩ := hS _ hin
      have hgg : g' = g := by
        rw [List.getElem?_concat_length] at hg'
        exact (Option.some.inj hg').symm
      subst hgg
      rw [hpre a _ hlt] at hc
      have h2 := elimStep_none n (elim n gs acc) g' (hok g' (by simp)) a ha c hc
      have hcard := Finset.card_erase_of_mem hin
      have hpos : 1 ≤ S.card := Finset.card_pos.2 ⟨_, hin⟩
      omega
    · have h2 : (elimStep n (elim n gs acc) g).2.length ≤ (elim n gs acc).2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + (elim n gs acc).2.length)
          (g.inputs.map fun i => (elim n gs acc).1.getD i (Stat.const false))).1
        omega
      rw [Finset.erase_eq_of_notMem hin] at ih'
      omega
theorem supp_B (m : ℕ) (i : Fin m) (B : ℕ → Prop) (hi : B i) : ∀ gs : List Gate,
    (∀ p g, gs[p]? = some g → ¬ B (m + p) → ∀ a ∈ g.inputs, ¬ B a) →
    ∀ j, ¬ B j → i ∉ (suppsFrom gs (inputSupps m)).getD j ∅ := by
  intro gs
  induction gs using List.reverseRecOn with
  | nil =>
    intro _ j hj
    show i ∉ (inputSupps m).getD j ∅
    by_cases hlt : j < m
    · rw [inputSupps_getD m j hlt, Finset.mem_singleton]
      intro e
      apply hj
      have e' : (i : ℕ) = j := congrArg Fin.val e
      rw [← e']; exact hi
    · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp
  | append_singleton gs g ih =>
    intro h j hj
    have ih' := ih (fun p g' hp => h p g' (by
      obtain ⟨hpl, _⟩ := List.getElem?_eq_some_iff.1 hp
      rw [List.getElem?_append_left hpl]; exact hp))
    have hs : suppsFrom (gs ++ [g]) (inputSupps m) = suppsFrom gs (inputSupps m)
        ++ [gateSupp (suppsFrom gs (inputSupps m)) g] := by
      rw [suppsFrom_append]; rfl
    have hl : (suppsFrom gs (inputSupps m)).length = m + gs.length := by
      rw [length_suppsFrom]; simp [inputSupps]
    rw [hs]
    by_cases hjl : j = m + gs.length
    · subst hjl
      rw [getD_snoc_len _ _ _ _ hl]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp _ g _).1 hmem
      exact ih' a (h gs.length g List.getElem?_concat_length hj a ha) hia
    · rw [getD_snoc_ne _ _ _ _ (by rw [hl]; exact hjl)]
      exact ih' j hj
theorem exists_reader (m : ℕ) (i : Fin m) (B : ℕ → Prop) (hi : B i) (gs : List Gate) (o : ℕ)
    (ho : ¬ B o) (hdep : i ∈ (suppsFrom gs (inputSupps m)).getD o ∅) :
    ∃ p g, gs[p]? = some g ∧ ¬ B (m + p) ∧ ∃ a ∈ g.inputs, B a := by
  by_contra hno
  exact supp_B m i B hi gs
    (fun p g hp hB a ha hBa => hno ⟨p, g, hp, hB, a, ha, hBa⟩) o ho hdep
def RC (n : ℕ) (gs : List Gate) (i : Fin (n + 1)) (b : Bool) (p : ℕ) : Prop :=
  ∃ g, gs[p]? = some g ∧ ∃ a ∈ g.inputs, ∃ c, stF n gs i b a = Stat.const c
end Lib.Helpers
namespace Lib.Helpers
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds
def vl {k : ℕ} (gs : List Gate) (u : Fin k → Bool) (j : ℕ) : Bool :=
  (wiresFrom gs (List.ofFn u)).getD j false
theorem vl_input {k : ℕ} (gs : List Gate) (u : Fin k → Bool) (j : ℕ) (h : j < k) :
    vl gs u j = u ⟨j, h⟩ := by
  unfold vl
  rw [getD_wiresFrom gs _ j (by simpa using h)]
  exact getD_ofFn k u false ⟨j, h⟩
theorem vl_gate {k : ℕ} (gs : List Gate) (hcl : CleanL k gs) (u : Fin k → Bool) (p : ℕ)
    (g : Gate) (hp : gs[p]? = some g) :
    vl gs u (k + p) = g.op.eval (g.inputs.map (vl gs u)) := by
  have hlt := (hcl p g hp).lt
  obtain ⟨pre, post, rfl, rfl⟩ := split_at gs p g hp
  have hwl : (wiresFrom pre (List.ofFn u)).length = k + pre.length := by
    rw [length_wiresFrom]; simp
  have e : wiresFrom (pre ++ g :: post) (List.ofFn u)
      = wiresFrom post (wiresFrom pre (List.ofFn u) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn u)).getD i false)]) := by
    rw [wiresFrom_append]; rfl
  have full : ∀ j, j < k + pre.length →
      (wiresFrom (pre ++ g :: post) (List.ofFn u)).getD j false
        = (wiresFrom pre (List.ofFn u)).getD j false := by
    intro j hj
    rw [e, getD_wiresFrom _ _ j (by simp [hwl]; omega), getD_snoc_ne _ _ _ _ (by omega)]
  have top : (wiresFrom (pre ++ g :: post) (List.ofFn u)).getD (k + pre.length) false
      = g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn u)).getD i false) := by
    rw [e, getD_wiresFrom _ _ _ (by simp [hwl]), getD_snoc_len _ _ _ _ hwl]
  show (wiresFrom (pre ++ g :: post) (List.ofFn u)).getD (k + pre.length) false
    = g.op.eval (g.inputs.map fun j => (wiresFrom (pre ++ g :: post) (List.ofFn u)).getD j false)
  rw [top]
  congr 1
  apply List.map_congr_left
  intro a ha
  exact (full a (hlt a ha)).symm
theorem vl_congr {k : ℕ} (gs : List Gate) (hcl : CleanL k gs) (u u' : Fin k → Bool) (p : ℕ)
    (g : Gate) (hp : gs[p]? = some g) (h : ∀ a ∈ g.inputs, vl gs u a = vl gs u' a) :
    vl gs u (k + p) = vl gs u' (k + p) := by
  rw [vl_gate gs hcl u p g hp, vl_gate gs hcl u' p g hp]
  congr 1
  exact List.map_congr_left h
theorem vl_abs {k : ℕ} (gs : List Gate) (hcl : CleanL k gs) (u : Fin k → Bool) (p : ℕ) (g : Gate)
    (hp : gs[p]? = some g) (hop : g.op = GateOp.and ∨ g.op = GateOp.or) (w : ℕ)
    (hw : w ∈ g.inputs) (hv : vl gs u w = fixBit g) : vl gs u (k + p) = fixBit g := by
  rw [vl_gate gs hcl u p g hp]
  rcases hop with h | h
  · have hf : fixBit g = false := by simp [fixBit, h]
    rw [hf] at hv ⊢
    rw [h]
    show (g.inputs.map (vl gs u)).all id = false
    rw [List.all_eq_false]
    exact ⟨vl gs u w, List.mem_map.2 ⟨w, hw, rfl⟩, by simp [hv]⟩
  · have hf : fixBit g = true := by simp [fixBit, h]
    rw [hf] at hv ⊢
    rw [h]
    show (g.inputs.map (vl gs u)).any id = true
    rw [List.any_eq_true]
    exact ⟨vl gs u w, List.mem_map.2 ⟨w, hw, rfl⟩, by simp [hv]⟩
theorem agree_B {k : ℕ} (gs : List Gate) (hcl : CleanL k gs) (u u' : Fin k → Bool)
    (B : ℕ → Prop) (L : ℕ) (hin : ∀ j, j < k → ¬ B j → vl gs u j = vl gs u' j)
    (hstep : ∀ p g, gs[p]? = some g → k + p < L → ¬ B (k + p) → (∃ a ∈ g.inputs, B a) →
      (∀ j, j < k + p → ¬ B j → vl gs u j = vl gs u' j) → vl gs u (k + p) = vl gs u' (k + p)) :
    ∀ j, j < L → ¬ B j → vl gs u j = vl gs u' j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hjL hB
    by_cases hjk : j < k
    · exact hin j hjk hB
    · obtain ⟨p, rfl⟩ : ∃ p, j = k + p := ⟨j - k, by omega⟩
      cases hp : gs[p]? with
      | none =>
        have hlen : gs.length ≤ p := List.getElem?_eq_none_iff.1 hp
        have h1 : ∀ v : Fin k → Bool, vl gs v (k + p) = false := by
          intro v
          unfold vl
          exact List.getD_eq_default _ _ (by rw [length_wiresFrom]; simp; omega)
        rw [h1, h1]
      | some g =>
        by_cases hr : ∃ a ∈ g.inputs, B a
        · exact hstep p g hp hjL hB hr (fun j' hj' hB' => ih j' hj' (by omega) hB')
        · exact vl_congr gs hcl u u' p g hp (fun a ha =>
            ih a ((hcl p g hp).lt a ha) (by have := (hcl p g hp).lt a ha; omega)
              (fun hBa => hr ⟨a, ha, hBa⟩))
theorem takes {k : ℕ} (gs : List Gate)
    (hM1 : ∀ p g, gs[p]? = some g → ∀ c, ¬ ∀ u : Fin k → Bool, vl gs u (k + p) = c)
    (w : ℕ) (hw : w < k + gs.length) (c : Bool) : ∃ u : Fin k → Bool, vl gs u w = c := by
  by_cases hwk : w < k
  · exact ⟨fun _ => c, by rw [vl_input gs _ w hwk]⟩
  · obtain ⟨p, rfl⟩ : ∃ p, w = k + p := ⟨w - k, by omega⟩
    have hpl : p < gs.length := by omega
    by_contra hno
    apply hM1 p gs[p] (List.getElem?_eq_getElem hpl) (!c)
    intro u
    have h := fun h => hno ⟨u, h⟩
    revert h
    cases vl gs u (k + p) <;> cases c <;> simp
theorem gate_eq {gs : List Gate} {p q : ℕ} {g g' : Gate} (h : gs[p]? = some g)
    (h' : gs[q]? = some g') (e : p = q) : g = g' := by
  subst e
  rw [h] at h'
  exact Option.some.inj h'
theorem two_inputs {m : ℕ} {g : Gate} (hg : CleanGate m g) (a b w : ℕ) (ha : a ∈ g.inputs)
    (hb : b ∈ g.inputs) (hab : a ≠ b) (hw : w ∈ g.inputs) : w = a ∨ w = b := by
  rcases hg with ⟨_, j, _, hin⟩ | ⟨_, j, k, _, _, hin⟩ <;> rw [hin] at ha hb hw <;>
    simp at ha hb hw <;> omega
theorem drop_core (k : ℕ) (pre : List Gate) (g : Gate) (post : List Gate)
    (hcl : CleanL k (pre ++ g :: post)) (o : ℕ) (S : Stat)
    (hS : ∀ y : Fin k → Bool, S.Valid (k + (elim k pre (idStats k, [])).2.length) ∧
      S.val (wiresFrom (elim k pre (idStats k, [])).2 (List.ofFn y))
        = vl (pre ++ g :: post) y (k + pre.length))
    (hnc : ∃ y y' : Fin k → Bool, vl (pre ++ g :: post) y o ≠ vl (pre ++ g :: post) y' o) :
    ∃ gs' o', CleanL k gs' ∧ gs'.length + 1 ≤ (pre ++ g :: post).length ∧
      ∀ y : Fin k → Bool, vl gs' y o' = vl (pre ++ g :: post) y o := by
  have hok : ∀ g' ∈ pre ++ g :: post, Ok g' := fun g' hg' => (clean_nok _ _ hcl g' hg').1
  have hokpre : ∀ g' ∈ pre, Ok g' := fun g' h => hok g' (List.mem_append_left _ h)
  have hokpost : ∀ g' ∈ post, Ok g' :=
    fun g' h => hok g' (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  have inv1 : ∀ y : Fin k → Bool, Inv k (List.ofFn y) (wiresFrom pre (List.ofFn y))
      (elim k pre (idStats k, [])) :=
    fun y => inv_elim k _ (by simp) pre _ _ hokpre (inv_id k y)
  have hwl : ∀ y : Fin k → Bool, (wiresFrom pre (List.ofFn y)).length = k + pre.length := by
    intro y; rw [length_wiresFrom]; simp
  have hfull : ∀ y : Fin k → Bool, wiresFrom (pre ++ g :: post) (List.ofFn y)
      = wiresFrom post (wiresFrom pre (List.ofFn y) ++
        [g.op.eval (g.inputs.map fun a => (wiresFrom pre (List.ofFn y)).getD a false)]) := by
    intro y; rw [wiresFrom_append]; rfl
  have hgv : ∀ y : Fin k → Bool, vl (pre ++ g :: post) y (k + pre.length)
      = g.op.eval (g.inputs.map fun a => (wiresFrom pre (List.ofFn y)).getD a false) := by
    intro y
    show (wiresFrom (pre ++ g :: post) (List.ofFn y)).getD (k + pre.length) false = _
    rw [hfull, getD_wiresFrom _ _ _ (by simp [hwl y]), getD_snoc_len _ _ _ _ (hwl y)]
  have inv2 : ∀ y : Fin k → Bool, Inv k (List.ofFn y)
      (wiresFrom pre (List.ofFn y) ++
        [g.op.eval (g.inputs.map fun a => (wiresFrom pre (List.ofFn y)).getD a false)])
      ((elim k pre (idStats k, [])).1 ++ [S], (elim k pre (idStats k, [])).2) := by
    intro y
    obtain ⟨hl, hi⟩ := inv1 y
    refine ⟨by simp [hl], ?_⟩
    intro a
    show (((elim k pre (idStats k, [])).1 ++ [S]).getD a (Stat.const false)).Valid
        (k + (elim k pre (idStats k, [])).2.length) ∧
      (((elim k pre (idStats k, [])).1 ++ [S]).getD a (Stat.const false)).val
        (wiresFrom (elim k pre (idStats k, [])).2 (List.ofFn y)) = _
    by_cases hal : a = (elim k pre (idStats k, [])).1.length
    · rw [hal, getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨(hS y).1, by rw [(hS y).2, hgv]⟩
    · rw [getD_snoc_ne _ _ _ _ hal, getD_snoc_ne _ _ _ _ (by omega)]
      exact hi a
  have inv3 : ∀ y : Fin k → Bool, Inv k (List.ofFn y)
      (wiresFrom (pre ++ g :: post) (List.ofFn y))
      (elim k post ((elim k pre (idStats k, [])).1 ++ [S], (elim k pre (idStats k, [])).2)) := by
    intro y
    rw [hfull]
    exact inv_elim k _ (by simp) post _ _ hokpost (inv2 y)
  have hc1 : CleanL k (elim k pre (idStats k, [])).2 :=
    clean_elim k (List.ofFn fun _ : Fin k => false) (by simp) pre _ _ hokpre (inv_id k _)
      (by intro p g' hp; simp at hp)
  have hc3 : CleanL k
      (elim k post ((elim k pre (idStats k, [])).1 ++ [S], (elim k pre (idStats k, [])).2)).2 :=
    clean_elim k (List.ofFn fun _ : Fin k => false) (by simp) post _ _ hokpost (inv2 _) hc1
  have hlen : (elim k post ((elim k pre (idStats k, [])).1 ++ [S],
      (elim k pre (idStats k, [])).2)).2.length + 1 ≤ (pre ++ g :: post).length := by
    have h1 : (elim k post ((elim k pre (idStats k, [])).1 ++ [S],
        (elim k pre (idStats k, [])).2)).2.length
        ≤ (elim k pre (idStats k, [])).2.length + post.length := elim_len k post _
    have h2 : (elim k pre (idStats k, [])).2.length ≤ 0 + pre.length :=
      elim_len k pre (idStats k, [])
    simp only [List.length_append, List.length_cons]
    omega
  have hval : ∀ y : Fin k → Bool,
      ((elim k post ((elim k pre (idStats k, [])).1 ++ [S],
        (elim k pre (idStats k, [])).2)).1.getD o (Stat.const false)).val
        (wiresFrom (elim k post ((elim k pre (idStats k, [])).1 ++ [S],
          (elim k pre (idStats k, [])).2)).2 (List.ofFn y))
      = vl (pre ++ g :: post) y o := fun y => ((inv3 y).2 o).2
  cases hst : (elim k post ((elim k pre (idStats k, [])).1 ++ [S],
      (elim k pre (idStats k, [])).2)).1.getD o (Stat.const false) with
  | const c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]
    rfl
  | wire j =>
    refine ⟨_, j, hc3, hlen, ?_⟩
    intro y
    have h := hval y
    rw [hst] at h
    exact h
theorem drop_alias (k : ℕ) (gs : List Gate) (hcl : CleanL k gs) (o p j : ℕ) (hp : p < gs.length)
    (hj : j < k + p) (heq : ∀ y : Fin k → Bool, vl gs y (k + p) = vl gs y j)
    (hnc : ∃ y y' : Fin k → Bool, vl gs y o ≠ vl gs y' o) :
    ∃ gs' o', CleanL k gs' ∧ gs'.length + 1 ≤ gs.length ∧
      ∀ y : Fin k → Bool, vl gs' y o' = vl gs y o := by
  obtain ⟨g, hg⟩ : ∃ g, gs[p]? = some g := ⟨gs[p], List.getElem?_eq_getElem hp⟩
  obtain ⟨pre, post, rfl, rfl⟩ := split_at gs p g hg
  apply drop_core k pre g post hcl o ((elim k pre (idStats k, [])).1.getD j (Stat.const false))
    ?_ hnc
  intro y
  have hokpre : ∀ g' ∈ pre, Ok g' :=
    fun g' h => (clean_nok _ _ hcl g' (List.mem_append_left _ h)).1
  have inv1 := inv_elim k (List.ofFn y) (by simp) pre _ _ hokpre (inv_id k y)
  refine ⟨(inv1.2 j).1, ?_⟩
  rw [(inv1.2 j).2, heq y]
  show (wiresFrom pre (List.ofFn y)).getD j false
    = (wiresFrom (pre ++ g :: post) (List.ofFn y)).getD j false
  rw [wiresFrom_append, getD_wiresFrom (g :: post) (wiresFrom pre (List.ofFn y)) j
    (by rw [length_wiresFrom]; simp; omega)]
theorem drop_const (k : ℕ) (gs : List Gate) (hcl : CleanL k gs) (o p : ℕ) (c : Bool)
    (hp : p < gs.length) (heq : ∀ y : Fin k → Bool, vl gs y (k + p) = c)
    (hnc : ∃ y y' : Fin k → Bool, vl gs y o ≠ vl gs y' o) :
    ∃ gs' o', CleanL k gs' ∧ gs'.length + 1 ≤ gs.length ∧
      ∀ y : Fin k → Bool, vl gs' y o' = vl gs y o := by
  obtain ⟨g, hg⟩ : ∃ g, gs[p]? = some g := ⟨gs[p], List.getElem?_eq_getElem hp⟩
  obtain ⟨pre, post, rfl, rfl⟩ := split_at gs p g hg
  exact drop_core k pre g post hcl o (Stat.const c) (fun y => ⟨trivial, (heq y).symm⟩) hnc
abbrev ins {n : ℕ} (i : Fin (n + 1)) (b : Bool) (y : Fin n → Bool) : Fin (n + 1) → Bool :=
  Fin.insertNth i b y
def passG (n : ℕ) (gs : List Gate) (i : Fin (n + 1)) (b : Bool) : List Gate :=
  (elim n gs (statAt n i b, [])).2
def IsC (n : ℕ) (gs : List Gate) (i : Fin (n + 1)) (b : Bool) (a : ℕ) : Prop :=
  ∃ c, stF n gs i b a = Stat.const c
theorem inv_stF (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1)) (b : Bool)
    (y : Fin n → Bool) :
    Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (ins i b y))) (elim n gs (statAt n i b, [])) :=
  inv_elim n _ (by simp) gs _ _ (fun g hg => (clean_nok _ gs hcl g hg).1) (inv_at n i b y)
theorem st_val_const (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1))
    (b : Bool) (j : ℕ) (c : Bool) (h : stF n gs i b j = Stat.const c) (y : Fin n → Bool) :
    vl gs (ins i b y) j = c := by
  have h1 := ((inv_stF n gs hcl i b y).2 j).2
  rw [show (elim n gs (statAt n i b, [])).1.getD j (Stat.const false) = Stat.const c from h] at h1
  exact h1.symm
theorem st_val_wire (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1))
    (b : Bool) (j q : ℕ) (h : stF n gs i b j = Stat.wire q) (y : Fin n → Bool) :
    vl gs (ins i b y) j = vl (passG n gs i b) y q := by
  have h1 := ((inv_stF n gs hcl i b y).2 j).2
  rw [show (elim n gs (statAt n i b, [])).1.getD j (Stat.const false) = Stat.wire q from h] at h1
  exact h1.symm
theorem st_gate (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1)) (b : Bool)
    (p : ℕ) (g : Gate) (hp : gs[p]? = some g) :
    ∃ t, stF n gs i b (n + 1 + p)
      = (simplify g.op (n + t) (g.inputs.map (stF n gs i b))).2 := by
  have hlt := (hcl p g hp).lt
  obtain ⟨pre, post, rfl, rfl⟩ := split_at gs p g hp
  have hL : (statAt n i b, ([] : List Gate)).1.length = n + 1 := statAt_length n i b
  refine ⟨(elim n pre (statAt n i b, [])).2.length, ?_⟩
  have e1 : stF n (pre ++ g :: post) i b (n + 1 + pre.length)
      = (elimStep n (elim n pre (statAt n i b, [])) g).1.getD (n + 1 + pre.length)
        (Stat.const false) :=
    elim_split_getD n pre g post _ _ _ (by rw [hL])
  have e2 : (elimStep n (elim n pre (statAt n i b, [])) g).1.getD (n + 1 + pre.length)
        (Stat.const false)
      = (simplify g.op (n + (elim n pre (statAt n i b, [])).2.length)
          (g.inputs.map fun a => (elim n pre (statAt n i b, [])).1.getD a (Stat.const false))).2 :=
    getD_snoc_len _ _ _ _ (by rw [elim_fst_len, hL])
  have e3 : (g.inputs.map fun a => (elim n pre (statAt n i b, [])).1.getD a (Stat.const false))
      = g.inputs.map (stF n (pre ++ g :: post) i b) :=
    List.map_congr_left (fun a ha =>
      (elim_split_getD_lt n pre g post _ a _ (by rw [hL]; exact hlt a ha)).symm)
  rw [e1, e2, e3]
theorem simp_allconst (op : GateOp) (t : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (h : ∀ s ∈ ins, ∃ c, s = Stat.const c) : ∃ c, (simplify op t ins).2 = Stat.const c := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩
    · exact ⟨_, rfl⟩
    · obtain ⟨c, rfl⟩ := h a (by simp)
      exact ⟨_, rfl⟩
    · obtain ⟨c, rfl⟩ := h a (by simp)
      obtain ⟨c', rfl⟩ := h d (by simp)
      exact ⟨_, rfl⟩
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩
    · exact ⟨_, rfl⟩
    · obtain ⟨c, rfl⟩ := h a (by simp)
      exact ⟨_, rfl⟩
    · obtain ⟨c, rfl⟩ := h a (by simp)
      obtain ⟨c', rfl⟩ := h d (by simp)
      exact ⟨_, rfl⟩
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · exact ⟨_, rfl⟩
    · obtain ⟨c, rfl⟩ := h a (by simp)
      exact ⟨_, rfl⟩
theorem st_allconst (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1))
    (b : Bool) (p : ℕ) (g : Gate) (hp : gs[p]? = some g)
    (h : ∀ a ∈ g.inputs, IsC n gs i b a) : IsC n gs i b (n + 1 + p) := by
  obtain ⟨t, ht⟩ := st_gate n gs hcl i b p g hp
  have hn := (hcl p g hp).nok
  obtain ⟨c, hc⟩ := simp_allconst g.op (n + t) (g.inputs.map (stF n gs i b)) hn.1.1
    (by simpa using hn.1.2) (by
      intro s hs
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hs
      exact h a ha)
  exact ⟨c, by rw [ht]; exact hc⟩
theorem const_read (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1))
    (b : Bool) (p : ℕ) (g : Gate) (hp : gs[p]? = some g) (a : ℕ) (ha : a ∈ g.inputs)
    (hc : stF n gs i b a = Stat.const (fixBit g)) : IsC n gs i b (n + 1 + p) := by
  have hL : (statAt n i b, ([] : List Gate)).1.length = n + 1 := statAt_length n i b
  have h := const_of_read n gs (statAt n i b, []) p g hp ((hcl p g hp).nok) a ha
    (by rw [hL]; exact (hcl p g hp).lt a ha) hc
  rw [hL] at h
  exact h
theorem st_shape (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1)) (b : Bool)
    (p : ℕ) (g : Gate) (hp : gs[p]? = some g) (a : ℕ) (ha : a ∈ g.inputs) (c : Bool)
    (hc : stF n gs i b a = Stat.const c) (hn : ∀ c', stF n gs i b (n + 1 + p) ≠ Stat.const c') :
    (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ c ≠ fixBit g ∧
      ∃ w ∈ g.inputs, ∀ c', stF n gs i b w ≠ Stat.const c' := by
  have hw : ∃ w ∈ g.inputs, ∀ c', stF n gs i b w ≠ Stat.const c' := by
    by_contra hno
    obtain ⟨c', hc'⟩ := st_allconst n gs hcl i b p g hp (fun a' ha' => by
      by_contra h'
      exact hno ⟨a', ha', fun c' hc' => h' ⟨c', hc'⟩⟩)
    exact hn c' hc'
  refine ⟨?_, ?_, hw⟩
  · rcases hcl p g hp with ⟨_, j, _, hin⟩ | ⟨hop, _⟩
    · exfalso
      obtain ⟨w, hw1, hw2⟩ := hw
      have e1 : w = j := by rw [hin] at hw1; simpa using hw1
      have e2 : a = j := by rw [hin] at ha; simpa using ha
      exact hw2 c (by rw [e1, ← e2]; exact hc)
    · exact hop
  · intro e
    obtain ⟨c', hc'⟩ := const_read n gs hcl i b p g hp a ha (by rw [← e]; exact hc)
    exact hn c' hc'
def Red (n : ℕ) (gs : List Gate) (o : ℕ) : Prop :=
  ∃ (i : Fin (n + 1)) (b : Bool) (gs' : List Gate) (o' : ℕ), CleanL n gs' ∧
    gs'.length + 4 ≤ gs.length ∧ ∀ y : Fin n → Bool, vl gs' y o' = vl gs (ins i b y) o
structure Min (n : ℕ) (gs : List Gate) (o : ℕ) : Prop where
  hcl : CleanL (n + 1) gs
  hdep : ∀ (i : Fin (n + 1)) (u : Fin (n + 1) → Bool),
    vl gs (Function.update u i (!u i)) o ≠ vl gs u o
  hnc : ∀ (i : Fin (n + 1)) (b : Bool), ∃ y y' : Fin n → Bool,
    vl gs (ins i b y) o ≠ vl gs (ins i b y') o
  m1 : ∀ p g, gs[p]? = some g → ∀ c, ¬ ∀ u : Fin (n + 1) → Bool, vl gs u (n + 1 + p) = c
  m2 : ∀ p g, gs[p]? = some g → ∀ j, j < n + 1 + p →
    ¬ ∀ u : Fin (n + 1) → Bool, vl gs u (n + 1 + p) = vl gs u j
  nored : ¬ Red n gs o
section S1
variable {n : ℕ} {gs : List Gate} {o : ℕ}
theorem Min.out (M : Min n gs o) (i : Fin (n + 1)) (b c : Bool) :
    stF n gs i b o ≠ Stat.const c := by
  intro h
  obtain ⟨y, y', hne⟩ := M.hnc i b
  exact hne ((st_val_const n gs M.hcl i b o c h y).trans
    (st_val_const n gs M.hcl i b o c h y').symm)
theorem Min.pass (M : Min n gs o) (i : Fin (n + 1)) (b : Bool) :
    ∃ j, CleanL n (passG n gs i b) ∧
      ∀ y : Fin n → Bool, vl (passG n gs i b) y j = vl gs (ins i b y) o := by
  cases hst : stF n gs i b o with
  | const c => exact absurd hst (M.out i b c)
  | wire j =>
    refine ⟨j, ?_, fun y => (st_val_wire n gs M.hcl i b o j hst y).symm⟩
    exact clean_elim n (List.ofFn fun _ : Fin n => false) (by simp) gs _ _
      (fun g hg => (clean_nok _ gs M.hcl g hg).1) (inv_at n i b _) (by intro p g hp; simp at hp)
theorem Min.reader (M : Min n gs o) (i : Fin (n + 1)) (B : ℕ → Prop) (hi : B i) (ho : ¬ B o) :
    ∃ p g, gs[p]? = some g ∧ ¬ B (n + 1 + p) ∧ ∃ a ∈ g.inputs, B a := by
  apply exists_reader (n + 1) i B hi gs o ho
  by_contra hns
  refine M.hdep i (fun _ => false) ?_
  exact (agree_wiresFrom (Function.update (fun _ => false) i (!false)) (fun _ => false) gs _ _ _
    (agree_inputs _ _)).2.2 o (by
      intro k hk
      have : k ≠ i := fun e => hns (e ▸ hk)
      simp [Function.update_of_ne this])
theorem Min.cb (M : Min n gs o) (i : Fin (n + 1)) (b : Bool) (B : ℕ → Prop) (hi : B i)
    (hB : ∀ a, B a → IsC n gs i b a) :
    ∃ h1 h2, h1 ≠ h2 ∧ ¬ B (n + 1 + h1) ∧ ¬ B (n + 1 + h2) ∧ RC n gs i b h1 ∧ RC n gs i b h2 := by
  have ho : ¬ B o := fun h => by
    obtain ⟨c, hc⟩ := hB o h
    exact M.out i b c hc
  obtain ⟨h1, g1, hg1, hB1, a1, ha1, hBa1⟩ := M.reader i B hi ho
  have r1 : RC n gs i b h1 := ⟨g1, hg1, a1, ha1, hB a1 hBa1⟩
  by_cases hex : ∃ h2 g2, h2 ≠ h1 ∧ gs[h2]? = some g2 ∧ ¬ B (n + 1 + h2) ∧ ∃ a ∈ g2.inputs, B a
  · obtain ⟨h2, g2, hne, hg2, hB2, a2, ha2, hBa2⟩ := hex
    exact ⟨h1, h2, Ne.symm hne, hB1, hB2, r1, ⟨g2, hg2, a2, ha2, hB a2 hBa2⟩⟩
  by_cases hc1 : IsC n gs i b (n + 1 + h1)
  · obtain ⟨h2, g2, hg2, hB2, a2, ha2, hBa2⟩ := M.reader i (fun a => B a ∨ a = n + 1 + h1)
      (Or.inl hi) (fun h => h.elim ho (fun e => by
        obtain ⟨c, hc⟩ := hc1
        exact M.out i b c (by rw [e]; exact hc)))
    have hB2' : ¬ (B (n + 1 + h2) ∨ n + 1 + h2 = n + 1 + h1) := hB2
    have hBa2' : B a2 ∨ a2 = n + 1 + h1 := hBa2
    refine ⟨h1, h2, fun e => hB2' (Or.inr (by rw [e])), hB1, fun h => hB2' (Or.inl h), r1,
      g2, hg2, a2, ha2, ?_⟩
    rcases hBa2' with h | h
    · exact hB a2 h
    · rw [h]; exact hc1
  · exfalso
    obtain ⟨c1, hc1'⟩ := hB a1 hBa1
    obtain ⟨hop, _, w, hw, hwn⟩ := st_shape n gs M.hcl i b h1 g1 hg1 a1 ha1 c1 hc1'
      (fun c' h => hc1 ⟨c', h⟩)
    have hBw : ¬ B w := fun h => by
      obtain ⟨c, hc⟩ := hB w h
      exact hwn c hc
    have hwlt : w < n + 1 + h1 := (M.hcl h1 g1 hg1).lt w hw
    have hl1 : h1 < gs.length := (List.getElem?_eq_some_iff.1 hg1).1
    obtain ⟨u, hu⟩ := takes gs M.m1 w (by omega) (fixBit g1)
    apply M.hdep i u
    refine agree_B gs M.hcl _ _ B (o + 1) ?_ ?_ o (by omega) ho
    · intro j hj hBj
      rw [vl_input gs _ j hj, vl_input gs _ j hj]
      exact Function.update_of_ne
        (fun e => hBj (by rw [show j = (i : ℕ) from congrArg Fin.val e]; exact hi)) _ _
    · intro p g hp _ hBp hr hear
      obtain ⟨a, ha, hBa⟩ := hr
      have hp1 : p = h1 := by
        by_contra hne
        exact hex ⟨p, g, hne, hp, hBp, a, ha, hBa⟩
      rw [hp1] at hear ⊢
      rw [vl_abs gs M.hcl _ h1 g1 hg1 hop w hw (by rw [hear w hwlt hBw]; exact hu),
        vl_abs gs M.hcl u h1 g1 hg1 hop w hw hu]
end S1
end Lib.Helpers
namespace Lib.Helpers.PermInputs
open PEqualNP.MetaComplexity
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
theorem snoc_swap (n : ℕ) (p : Fin (n + 1)) (x : Fin (n + 1) → Bool) (b : Bool) :
    (Fin.snoc (fun j : Fin n => x (Equiv.swap p (Fin.last n) j.castSucc)) b :
        Fin (n + 1) → Bool) ∘ (Equiv.swap p (Fin.last n))
      = Function.update x p b := by
  funext j
  simp only [Function.comp_apply]
  by_cases hj : j = p
  · subst hj
    rw [Equiv.swap_apply_left, Fin.snoc_last, Function.update_self]
  · have hl : Equiv.swap p (Fin.last n) j ≠ Fin.last n := by
      intro e
      apply hj
      have := congrArg (Equiv.swap p (Fin.last n)) e
      rwa [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
    obtain ⟨t, ht⟩ := Fin.exists_castSucc_eq.2 hl
    rw [← ht, Fin.snoc_castSucc, ht, Equiv.swap_apply_self, Function.update_of_ne hj]
end Lib.Helpers.PermInputs
namespace Lib.Helpers.Forest
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_136364.Lib.Helpers.PermInputs
theorem one_gate_at (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (p : Fin (n + 1)) (b : Bool)
    (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x p (!x p)) ≠ f x)
    (hnc : ∃ x y : Fin (n + 1) → Bool,
      f (Function.update x p b) ≠ f (Function.update y p b))
    (h : HasCircuitSize (n + 1) f (s + 1)) :
    HasCircuitSize (n + 1) (fun x => f (Function.update x p b)) s := by
  set σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap p (Fin.last n) with hσ
  have hg : HasCircuitSize (n + 1) (fun x => f (x ∘ σ)) (s + 1) := relabel_size (⇑σ) f _ h
  have hss : ∀ x : Fin (n + 1) → Bool, (x ∘ σ) ∘ σ = x := by
    intro x; funext j; simp [hσ, Equiv.swap_apply_self]
  have hsl : σ.symm (Fin.last n) = p := by
    rw [hσ, Equiv.symm_swap, Equiv.swap_apply_right]
  have hdep' : ∃ x : Fin (n + 1) → Bool,
      (fun x => f (x ∘ σ)) (Function.update x (Fin.last n) (!x (Fin.last n)))
        ≠ (fun x => f (x ∘ σ)) x := by
    obtain ⟨x0, hx0⟩ := hdep
    refine ⟨x0 ∘ σ, ?_⟩
    simp only
    rw [Function.update_comp_equiv, hsl, hss]
    have : (x0 ∘ ⇑σ) (Fin.last n) = x0 p := by
      simp [hσ, Equiv.swap_apply_right]
    rw [this]
    exact hx0
  have hnc' : ∃ y y' : Fin n → Bool,
      (fun x => f (x ∘ σ)) (Fin.snoc y b) ≠ (fun x => f (x ∘ σ)) (Fin.snoc y' b) := by
    obtain ⟨x, y, hxy⟩ := hnc
    refine ⟨fun j => x (σ j.castSucc), fun j => y (σ j.castSucc), ?_⟩
    simp only
    rw [snoc_swap, snoc_swap]
    exact hxy
  have h' := PEqualNP.Outside.L_meta_136364.Lib.Helpers.gate_elim n _ b s hdep' hnc' hg
  have h'' := relabel_size (fun j : Fin n => σ j.castSucc) _ s h'
  have e : (fun x : Fin (n + 1) → Bool =>
      (fun y : Fin n → Bool => (fun x => f (x ∘ σ)) (Fin.snoc y b))
        (x ∘ fun j : Fin n => σ j.castSucc))
      = fun x => f (Function.update x p b) := by
    funext x
    simp only
    exact congrArg f (snoc_swap n p x b)
  rw [e] at h''
  exact h''
end Lib.Helpers.Forest
namespace Lib.Helpers.Readers
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136364.Lib.Helpers
open PEqualNP.Outside.L_meta_136364.Lib.Helpers.PermInputs
def Dep {m : ℕ} (f : (Fin m → Bool) → Bool) (p : Fin m) : Prop :=
  ∃ x : Fin m → Bool, f (Function.update x p (!x p)) ≠ f x
abbrev set2 {m : ℕ} (x : Fin m → Bool) (p : Fin m) (a : Bool) (q : Fin m) (b : Bool) :
    Fin m → Bool :=
  Function.update (Function.update x p a) q b
def PairFunnel {m : ℕ} (f : (Fin m → Bool) → Bool) (p q : Fin m) : Prop :=
  ∃ a b : Bool, ∀ x : Fin m → Bool,
    f (set2 x p (!a) q b) = f (set2 x p a q (!b)) ∧
    f (set2 x p a q (!b)) = f (set2 x p (!a) q (!b))
def Drop {m : ℕ} (f : (Fin m → Bool) → Bool) (y : Fin m) (b : Bool) (k s : ℕ) : Prop :=
  ∃ s' : ℕ, s' + k ≤ s ∧ HasCircuitSize m (fun x => f (Function.update x y b)) s'
structure Least (m : ℕ) (f : (Fin m → Bool) → Bool) (gs : List Gate) (o : ℕ) : Prop where
  hcl : CleanL m gs
  hev : ∀ x : Fin m → Bool, vl gs x o = f x
  hmin : ∀ (gs' : List Gate) (o' : ℕ), CleanL m gs' → (∀ x : Fin m → Bool, vl gs' x o' = f x) →
    gs.length ≤ gs'.length
def Reads (gs : List Gate) (p w : ℕ) : Prop := ∃ g, gs[p]? = some g ∧ w ∈ g.inputs
theorem Drop.mono {m : ℕ} {f : (Fin m → Bool) → Bool} {y : Fin m} {b : Bool} {k s k' s' : ℕ}
    (h : Drop f y b k s) (hk : k' ≤ k) (hs : s ≤ s') : Drop f y b k' s' := by
  obtain ⟨t, ht, hc⟩ := h
  exact ⟨t, by omega, hc⟩
theorem has_of_clean (k : ℕ) (gs : List Gate) (o : ℕ) (hcl : CleanL k gs) :
    HasCircuitSize k (fun y => vl gs y o) gs.length := by
  refine ⟨⟨gs, o⟩, ?_, le_refl _, fun y => rfl⟩
  intro g hg
  exact (clean_nok k gs hcl g hg).1
theorem reads_lt {k : ℕ} {gs : List Gate} (hcl : CleanL k gs) {q w : ℕ} (h : Reads gs q w) :
    w < k + q := by
  obtain ⟨g, hg, hw⟩ := h
  exact (hcl q g hg).lt w hw
theorem reads_len {gs : List Gate} {q w : ℕ} (h : Reads gs q w) : q < gs.length := by
  obtain ⟨g, hg, _⟩ := h
  exact (List.getElem?_eq_some_iff.1 hg).1
theorem vl_beyond {k : ℕ} (gs : List Gate) (u : Fin k → Bool) (w : ℕ) (h : k + gs.length ≤ w) :
    vl gs u w = false := by
  unfold vl
  exact List.getD_eq_default _ _ (by rw [length_wiresFrom]; simp; omega)
theorem vl_not {k : ℕ} (gs : List Gate) (hcl : CleanL k gs) (u : Fin k → Bool) (q : ℕ) (g : Gate)
    (hq : gs[q]? = some g) (j : ℕ) (hop : g.op = GateOp.not) (hin : g.inputs = [j]) :
    vl gs u (k + q) = !vl gs u j := by
  rw [vl_gate gs hcl u q g hq, hop, hin]
  rfl
theorem exists_least (m : ℕ) (f : (Fin m → Bool) → Bool) (s : ℕ)
    (hnc : ∃ x y : Fin m → Bool, f x ≠ f y) (h : HasCircuitSize m f s) :
    ∃ (gs : List Gate) (o : ℕ), Least m f gs o ∧ gs.length ≤ s := by
  classical
  have hc := clean_of m f s hnc h
  have hex : ∃ t, HasClean m f t := ⟨s, hc⟩
  obtain ⟨gs, o, hcl, hsz, hev⟩ := Nat.find_spec hex
  have hfs : Nat.find hex ≤ s := Nat.find_min' hex hc
  refine ⟨gs, o, ⟨hcl, hev, ?_⟩, by omega⟩
  intro gs' o' hc' he'
  have := Nat.find_min' hex ⟨gs', o', hc', le_refl _, he'⟩
  omega
theorem drop_dead (k : ℕ) (gs : List Gate) (hcl : CleanL k gs) (o p : ℕ) (hp : p < gs.length)
    (ho : o ≠ k + p) (hno : ∀ q, ¬ Reads gs q (k + p))
    (hnc : ∃ y y' : Fin k → Bool, vl gs y o ≠ vl gs y' o) :
    ∃ gs' o', CleanL k gs' ∧ gs'.length + 1 ≤ gs.length ∧
      ∀ y : Fin k → Bool, vl gs' y o' = vl gs y o := by
  obtain ⟨g, hg⟩ : ∃ g, gs[p]? = some g := ⟨gs[p], List.getElem?_eq_getElem hp⟩
  have hpos : 0 < k + p := by
    rcases hcl p g hg with ⟨_, j, hj, _⟩ | ⟨_, j, _, hj, _, _⟩ <;> omega
  let g0 : Gate := ⟨GateOp.and, [0, 0]⟩
  let gs' := gs.set p g0
  have hlen : gs'.length = gs.length := by simp [gs']
  have hget_p : gs'[p]? = some g0 := by simp [gs', hp]
  have hget_ne : ∀ r, r ≠ p → gs'[r]? = gs[r]? := by
    intro r hr
    simp [gs', Ne.symm hr]
  have hcl' : CleanL k gs' := by
    intro r g' hr'
    by_cases hrp : r = p
    · subst hrp
      rw [hget_p] at hr'
      cases hr'
      exact Or.inr ⟨Or.inl rfl, 0, 0, hpos, hpos, rfl⟩
    · rw [hget_ne r hrp] at hr'
      exact hcl r g' hr'
  have hagree : ∀ y : Fin k → Bool, ∀ w, w ≠ k + p → vl gs' y w = vl gs y w := by
    intro y w
    induction w using Nat.strong_induction_on with
    | _ w ih =>
      intro hw
      by_cases hwk : w < k
      · rw [vl_input gs' y w hwk, vl_input gs y w hwk]
      · obtain ⟨r, rfl⟩ : ∃ r, w = k + r := ⟨w - k, by omega⟩
        have hrp : r ≠ p := fun e => hw (by rw [e])
        cases hr : gs[r]? with
        | none =>
          have hl : gs.length ≤ r := List.getElem?_eq_none_iff.1 hr
          rw [vl_beyond gs' y _ (by omega), vl_beyond gs y _ (by omega)]
        | some g' =>
          have hr' : gs'[r]? = some g' := by rw [hget_ne r hrp]; exact hr
          rw [vl_gate gs' hcl' y r g' hr', vl_gate gs hcl y r g' hr]
          congr 1
          apply List.map_congr_left
          intro a ha
          have hlt := (hcl r g' hr).lt a ha
          exact ih a hlt (fun e => hno r ⟨g', hr, e ▸ ha⟩)
  have halias : ∀ y : Fin k → Bool, vl gs' y (k + p) = vl gs' y 0 := by
    intro y
    rw [vl_gate gs' hcl' y p g0 hget_p]
    simp [g0, GateOp.eval]
  have hnc' : ∃ y y' : Fin k → Bool, vl gs' y o ≠ vl gs' y' o := by
    obtain ⟨y, y', h⟩ := hnc
    exact ⟨y, y', by rw [hagree y o ho, hagree y' o ho]; exact h⟩
  obtain ⟨gs'', o'', hc'', hl'', he''⟩ :=
    drop_alias k gs' hcl' o p 0 (by omega) hpos halias hnc'
  exact ⟨gs'', o'', hc'', by omega, fun y => by rw [he'' y, hagree y o ho]⟩
section S2
variable {m : ℕ} {f : (Fin m → Bool) → Bool} {gs : List Gate} {o : ℕ}
theorem Least.ncv (L : Least m f gs o) (hnc : ∃ x y : Fin m → Bool, f x ≠ f y) :
    ∃ y y' : Fin m → Bool, vl gs y o ≠ vl gs y' o := by
  obtain ⟨x, y, h⟩ := hnc
  exact ⟨x, y, by rw [L.hev, L.hev]; exact h⟩
theorem Least.lower (L : Least m f gs o) (hnc : ∃ x y : Fin m → Bool, f x ≠ f y) (s : ℕ)
    (h : HasCircuitSize m f s) : gs.length ≤ s := by
  obtain ⟨gs', o', hc', hl', he'⟩ := clean_of m f s hnc h
  have := L.hmin gs' o' hc' he'
  omega
theorem Least.no_const (L : Least m f gs o) (hnc : ∃ x y : Fin m → Bool, f x ≠ f y) (p : ℕ)
    (hp : p < gs.length) (c : Bool) : ¬ ∀ u : Fin m → Bool, vl gs u (m + p) = c := by
  intro hall
  obtain ⟨gs', o', hc', hl', he'⟩ := drop_const m gs L.hcl o p c hp hall (L.ncv hnc)
  have := L.hmin gs' o' hc' (fun x => by rw [he' x]; exact L.hev x)
  omega
theorem Least.no_alias (L : Least m f gs o) (hnc : ∃ x y : Fin m → Bool, f x ≠ f y) (p : ℕ)
    (hp : p < gs.length) (j : ℕ) (hj : j < m + p) :
    ¬ ∀ u : Fin m → Bool, vl gs u (m + p) = vl gs u j := by
  intro hall
  obtain ⟨gs', o', hc', hl', he'⟩ := drop_alias m gs L.hcl o p j hp hj hall (L.ncv hnc)
  have := L.hmin gs' o' hc' (fun x => by rw [he' x]; exact L.hev x)
  omega
theorem Least.live (L : Least m f gs o) (hnc : ∃ x y : Fin m → Bool, f x ≠ f y) (p : ℕ)
    (hp : p < gs.length) (ho : o ≠ m + p) : ∃ q, p < q ∧ Reads gs q (m + p) := by
  by_contra hno
  have hno' : ∀ q, ¬ Reads gs q (m + p) := by
    intro q hq
    by_cases hpq : p < q
    · exact hno ⟨q, hpq, hq⟩
    · have := reads_lt L.hcl hq
      omega
  obtain ⟨gs', o', hc', hl', he'⟩ := drop_dead m gs L.hcl o p hp ho hno' (L.ncv hnc)
  have := L.hmin gs' o' hc' (fun x => by rw [he' x]; exact L.hev x)
  omega
end S2
theorem upd_ins {n : ℕ} (i : Fin (n + 1)) (b : Bool) (x : Fin (n + 1) → Bool) :
    Function.update x i b = ins i b (Fin.removeNth i x) :=
  (Fin.insertNth_removeNth i b x).symm
theorem restr_const {n : ℕ} {f : (Fin (n + 1) → Bool) → Bool} {gs : List Gate} {o : ℕ}
    (hcl : CleanL (n + 1) gs) (hev : ∀ x : Fin (n + 1) → Bool, vl gs x o = f x)
    (i : Fin (n + 1)) (b c : Bool) (h : stF n gs i b o = Stat.const c) (x : Fin (n + 1) → Bool) :
    f (Function.update x i b) = c := by
  rw [upd_ins, ← hev]
  exact st_val_const n gs hcl i b o c h _
theorem save (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (gs : List Gate) (o : ℕ)
    (hcl : CleanL (n + 1) gs) (hev : ∀ x : Fin (n + 1) → Bool, vl gs x o = f x)
    (i : Fin (n + 1)) (b : Bool)
    (hnc : ∃ x y : Fin (n + 1) → Bool, f (Function.update x i b) ≠ f (Function.update y i b))
    (S : Finset ℕ) (hS : ∀ p ∈ S, RC n gs i b p) : Drop f i b S.card gs.length := by
  have hL : (statAt n i b, ([] : List Gate)).1.length = n + 1 := statAt_length n i b
  have hcount := elim_count n (statAt n i b, []) gs (clean_nok _ gs hcl) S (by
    intro p hp
    obtain ⟨g, hg, a, ha, c, hc⟩ := hS p hp
    refine ⟨g, hg, a, ha, ?_, c, hc⟩
    rw [hL]
    exact (hcl p g hg).lt a ha)
  simp only [List.length_nil, zero_add] at hcount
  cases hst : stF n gs i b o with
  | const c =>
    exfalso
    obtain ⟨x, y, hxy⟩ := hnc
    exact hxy ((restr_const hcl hev i b c hst x).trans (restr_const hcl hev i b c hst y).symm)
  | wire j =>
    have hc : CleanL n (passG n gs i b) :=
      clean_elim n (List.ofFn fun _ : Fin n => false) (by simp) gs _ _
        (fun g hg => (clean_nok _ gs hcl g hg).1) (inv_at n i b _) (by intro p g hp; simp at hp)
    have h2 := relabel_size (Fin.succAbove i) _ _ (has_of_clean n (passG n gs i b) j hc)
    have e : (fun x : Fin (n + 1) → Bool => f (Function.update x i b))
        = fun x => vl (passG n gs i b) (x ∘ Fin.succAbove i) j := by
      funext x
      rw [upd_ins, ← hev, st_val_wire n gs hcl i b o j hst]
      rfl
    refine ⟨(passG n gs i b).length, hcount, ?_⟩
    rw [e]
    exact h2
section S3
variable {n : ℕ} {f : (Fin (n + 1) → Bool) → Bool} {gs : List Gate} {o : ℕ}
theorem Least.save (L : Least (n + 1) f gs o) (i : Fin (n + 1)) (b : Bool)
    (hnc : ∃ x y : Fin (n + 1) → Bool, f (Function.update x i b) ≠ f (Function.update y i b))
    (S : Finset ℕ) (hS : ∀ p ∈ S, RC n gs i b p) : Drop f i b S.card gs.length :=
  PEqualNP.Outside.L_meta_136364.Lib.Helpers.Readers.save n f gs o L.hcl L.hev i b hnc S hS
theorem Least.save3 (L : Least (n + 1) f gs o) (i : Fin (n + 1)) (b : Bool)
    (hnc : ∃ x y : Fin (n + 1) → Bool, f (Function.update x i b) ≠ f (Function.update y i b))
    (p1 p2 p3 : ℕ) (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3)
    (h1 : RC n gs i b p1) (h2 : RC n gs i b p2) (h3 : RC n gs i b p3) :
    Drop f i b 3 gs.length := by
  have := L.save i b hnc {p1, p2, p3} (by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption)
  rwa [Finset.card_eq_three.2 ⟨p1, p2, p3, h12, h13, h23, rfl⟩] at this
theorem Least.save4 (L : Least (n + 1) f gs o) (i : Fin (n + 1)) (b : Bool)
    (hnc : ∃ x y : Fin (n + 1) → Bool, f (Function.update x i b) ≠ f (Function.update y i b))
    (p1 p2 p3 p4 : ℕ) (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h14 : p1 ≠ p4)
    (h23 : p2 ≠ p3) (h24 : p2 ≠ p4) (h34 : p3 ≠ p4)
    (h1 : RC n gs i b p1) (h2 : RC n gs i b p2) (h3 : RC n gs i b p3) (h4 : RC n gs i b p4) :
    Drop f i b 4 gs.length := by
  have := L.save i b hnc {p1, p2, p3, p4} (by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption)
  have hcard : ({p1, p2, p3, p4} : Finset ℕ).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
      Finset.card_eq_three.2 ⟨p2, p3, p4, h23, h24, h34, rfl⟩]
  rwa [hcard] at this
theorem rc_input {gs : List Gate} {q : ℕ} {i : Fin (n + 1)} (b : Bool) (h : Reads gs q i) :
    RC n gs i b q := by
  obtain ⟨g, hg, hin⟩ := h
  exact ⟨g, hg, i, hin, b, stF_self n gs i b⟩
theorem rc_of_reads {gs : List Gate} {q w : ℕ} {i : Fin (n + 1)} {b : Bool} (h : Reads gs q w)
    (hc : IsC n gs i b w) : RC n gs i b q := by
  obtain ⟨g, hg, hin⟩ := h
  obtain ⟨c, hc⟩ := hc
  exact ⟨g, hg, w, hin, c, hc⟩
theorem Least.next (L : Least (n + 1) f gs o) (i : Fin (n + 1)) (b : Bool)
    (hnc : ∃ x y : Fin (n + 1) → Bool, f (Function.update x i b) ≠ f (Function.update y i b))
    (p : ℕ) (hp : p < gs.length) (hc : IsC n gs i b (n + 1 + p)) :
    ∃ q, p < q ∧ Reads gs q (n + 1 + p) ∧ RC n gs i b q := by
  have hfnc : ∃ x y : Fin (n + 1) → Bool, f x ≠ f y := by
    obtain ⟨x, y, h⟩ := hnc
    exact ⟨_, _, h⟩
  have ho : o ≠ n + 1 + p := by
    intro e
    obtain ⟨c, hc'⟩ := hc
    obtain ⟨x, y, hxy⟩ := hnc
    rw [← e] at hc'
    exact hxy ((restr_const L.hcl L.hev i b c hc' x).trans (restr_const L.hcl L.hev i b c hc' y).symm)
  obtain ⟨q, hpq, hr⟩ := L.live hfnc p hp ho
  exact ⟨q, hpq, hr, rc_of_reads hr hc⟩
end S3
end Lib.Helpers.Readers
namespace Lib.Helpers.Readers
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136364.Lib.Helpers
theorem gate_cases {k : ℕ} (gs : List Gate) (hcl : CleanL k gs) (q : ℕ) (g : Gate)
    (hq : gs[q]? = some g) (a : ℕ) (ha : a ∈ g.inputs) :
    (g.op = GateOp.not ∧ g.inputs = [a] ∧ ∀ u : Fin k → Bool, vl gs u (k + q) = !vl gs u a) ∨
    ∃ w, (g.inputs = [a, w] ∨ g.inputs = [w, a]) ∧
      ((g.op = GateOp.and ∧ ∀ u : Fin k → Bool, vl gs u (k + q) = (vl gs u a && vl gs u w)) ∨
       (g.op = GateOp.or ∧ ∀ u : Fin k → Bool, vl gs u (k + q) = (vl gs u a || vl gs u w))) := by
  rcases hcl q g hq with ⟨hop, j, _, hin⟩ | ⟨hop, j, j', _, _, hin⟩
  · left
    have e : a = j := by rw [hin] at ha; simpa using ha
    subst e
    exact ⟨hop, hin, fun u => vl_not gs hcl u q g hq a hop hin⟩
  · right
    have e : a = j ∨ a = j' := by rw [hin] at ha; simpa using ha
    rcases e with e | e
    · subst e
      refine ⟨j', Or.inl hin, ?_⟩
      rcases hop with hop | hop
      · exact Or.inl ⟨hop, fun u => by rw [vl_gate gs hcl u q g hq, hop, hin]; simp [GateOp.eval]⟩
      · exact Or.inr ⟨hop, fun u => by rw [vl_gate gs hcl u q g hq, hop, hin]; simp [GateOp.eval]⟩
    · subst e
      refine ⟨j, Or.inr hin, ?_⟩
      rcases hop with hop | hop
      · refine Or.inl ⟨hop, fun u => ?_⟩
        rw [vl_gate gs hcl u q g hq, hop, hin]
        simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id,
          Bool.and_true]
        exact Bool.and_comm _ _
      · refine Or.inr ⟨hop, fun u => ?_⟩
        rw [vl_gate gs hcl u q g hq, hop, hin]
        simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id,
          Bool.or_false]
        exact Bool.or_comm _ _
section S4
variable {m : ℕ} {f : (Fin m → Bool) → Bool} {gs : List Gate} {o : ℕ}
theorem Least.no_tri (L : Least m f gs o) (hnc : ∃ x y : Fin m → Bool, f x ≠ f y) (p q a : ℕ)
    (hpa : Reads gs p a) (hqa : Reads gs q a) (hqp : Reads gs q (m + p)) : False := by
  obtain ⟨gp, hgp, hap⟩ := hpa
  obtain ⟨gq, hgq, haq⟩ := hqa
  obtain ⟨gq', hgq', hpq⟩ := hqp
  have e : gq' = gq := by rw [hgq] at hgq'; exact (Option.some.inj hgq').symm
  subst e
  have hlt_a : a < m + p := (L.hcl p gp hgp).lt a hap
  have hlt_p : m + p < m + q := (L.hcl q gq' hgq).lt _ hpq
  have hqlen : q < gs.length := (List.getElem?_eq_some_iff.1 hgq).1
  rcases gate_cases gs L.hcl q gq' hgq a haq with ⟨_, hin, _⟩ | ⟨w, hin, hq⟩
  · rw [hin] at hpq
    simp at hpq
    omega
  · have hw : w = m + p := by
      rcases hin with hin | hin <;> rw [hin] at hpq <;> simp at hpq <;> omega
    subst hw
    rcases gate_cases gs L.hcl p gp hgp a hap with ⟨_, _, hp⟩ | ⟨w', _, hp⟩
    · rcases hq with ⟨_, hq⟩ | ⟨_, hq⟩
      · exact L.no_const hnc q hqlen false (fun u => by
          rw [hq u, hp u]; cases vl gs u a <;> rfl)
      · exact L.no_const hnc q hqlen true (fun u => by
          rw [hq u, hp u]; cases vl gs u a <;> rfl)
    · rcases hq with ⟨_, hq⟩ | ⟨_, hq⟩ <;> rcases hp with ⟨_, hp⟩ | ⟨_, hp⟩
      · exact L.no_alias hnc q hqlen (m + p) hlt_p (fun u => by
          rw [hq u, hp u]; cases vl gs u a <;> cases vl gs u w' <;> rfl)
      · exact L.no_alias hnc q hqlen a (by omega) (fun u => by
          rw [hq u, hp u]; cases vl gs u a <;> cases vl gs u w' <;> rfl)
      · exact L.no_alias hnc q hqlen a (by omega) (fun u => by
          rw [hq u, hp u]; cases vl gs u a <;> cases vl gs u w' <;> rfl)
      · exact L.no_alias hnc q hqlen (m + p) hlt_p (fun u => by
          rw [hq u, hp u]; cases vl gs u a <;> cases vl gs u w' <;> rfl)
end S4
section S5
variable {n : ℕ} {f : (Fin (n + 1) → Bool) → Bool} {gs : List Gate} {o : ℕ}
theorem isC_reader (hcl : CleanL (n + 1) gs) (i : Fin (n + 1)) (p : ℕ) (gp : Gate)
    (hgp : gs[p]? = some gp) (hip : (i : ℕ) ∈ gp.inputs) (b : Bool)
    (h : gp.op = GateOp.not ∨ b = fixBit gp) : IsC n gs i b (n + 1 + p) := by
  rcases h with h | rfl
  · apply st_allconst n gs hcl i b p gp hgp
    intro a ha
    rcases hcl p gp hgp with ⟨_, j, _, hin⟩ | ⟨hop, _⟩
    · rw [hin] at ha hip
      simp at ha hip
      rw [ha, ← hip]
      exact ⟨b, stF_self n gs i b⟩
    · rcases hop with hop | hop <;> rw [hop] at h <;> cases h
  · exact const_read n gs hcl i _ p gp hgp i hip (stF_self n gs i _)
theorem Least.third (L : Least (n + 1) f gs o) (i : Fin (n + 1)) (b : Bool)
    (hnc : ∃ x y : Fin (n + 1) → Bool, f (Function.update x i b) ≠ f (Function.update y i b))
    (p q : ℕ) (hpq : p ≠ q) (hp : Reads gs p i) (hq : Reads gs q i)
    (hc : IsC n gs i b (n + 1 + p)) : Drop f i b 3 gs.length := by
  have hfnc : ∃ x y : Fin (n + 1) → Bool, f x ≠ f y := by
    obtain ⟨x, y, h⟩ := hnc
    exact ⟨_, _, h⟩
  obtain ⟨J, hJp, hJr, hJrc⟩ := L.next i b hnc p (reads_len hp) hc
  have hJq : J ≠ q := by
    rintro rfl
    exact L.no_tri hfnc p J i hp hq hJr
  exact L.save3 i b hnc p q J hpq (by omega) (Ne.symm hJq) (rc_input b hp) (rc_input b hq) hJrc
theorem Least.fourth (L : Least (n + 1) f gs o) (i : Fin (n + 1)) (b : Bool)
    (hnc : ∃ x y : Fin (n + 1) → Bool, f (Function.update x i b) ≠ f (Function.update y i b))
    (p q : ℕ) (hpq : p ≠ q) (hp : Reads gs p i) (hq : Reads gs q i)
    (hcp : IsC n gs i b (n + 1 + p)) (hcq : IsC n gs i b (n + 1 + q)) :
    Drop f i b 4 gs.length := by
  have hfnc : ∃ x y : Fin (n + 1) → Bool, f x ≠ f y := by
    obtain ⟨x, y, h⟩ := hnc
    exact ⟨_, _, h⟩
  obtain ⟨J1, h1p, h1r, h1rc⟩ := L.next i b hnc p (reads_len hp) hcp
  obtain ⟨J2, h2q, h2r, h2rc⟩ := L.next i b hnc q (reads_len hq) hcq
  have h1q : J1 ≠ q := by
    rintro rfl
    exact L.no_tri hfnc p J1 i hp hq h1r
  have h2p : J2 ≠ p := by
    rintro rfl
    exact L.no_tri hfnc q J2 i hq hp h2r
  by_cases h12 : J1 = J2
  · have h2r' : Reads gs J1 (n + 1 + q) := by rw [h12]; exact h2r
    have h2q' : q < J1 := by rw [h12]; exact h2q
    obtain ⟨gJ, hgJ, hinp⟩ := h1r
    obtain ⟨gJ', hgJ', hinq⟩ := h2r'
    have e : gJ' = gJ := gate_eq hgJ' hgJ rfl
    subst e
    have hcJ : IsC n gs i b (n + 1 + J1) := st_allconst n gs L.hcl i b J1 gJ' hgJ (fun a ha => by
      rcases two_inputs (L.hcl J1 gJ' hgJ) (n + 1 + p) (n + 1 + q) a hinp hinq (by omega) ha
        with e | e
      · rw [e]; exact hcp
      · rw [e]; exact hcq)
    obtain ⟨K, hKJ, _, hKrc⟩ := L.next i b hnc J1 (List.getElem?_eq_some_iff.1 hgJ).1 hcJ
    exact L.save4 i b hnc p q J1 K hpq (by omega) (by omega) (Ne.symm h1q) (by omega) (by omega)
      (rc_input b hp) (rc_input b hq) h1rc hKrc
  · exact L.save4 i b hnc p q J1 J2 hpq (by omega) (Ne.symm h2p) (Ne.symm h1q) (by omega) h12
      (rc_input b hp) (rc_input b hq) h1rc h2rc
theorem Least.not_two_readers (L : Least (n + 1) f gs o) (i : Fin (n + 1))
    (hnc : ∀ b : Bool, ∃ x y : Fin (n + 1) → Bool,
      f (Function.update x i b) ≠ f (Function.update y i b))
    (r : ℕ) (g : Gate) (hr : gs[r]? = some g) (hop : g.op = GateOp.not)
    (hin : (i : ℕ) ∈ g.inputs) (p q : ℕ) (hpq : p ≠ q) (hp : Reads gs p (n + 1 + r))
    (hq : Reads gs q (n + 1 + r)) : Drop f i false 3 gs.length ∧ Drop f i true 3 gs.length := by
  have key : ∀ b, Drop f i b 3 gs.length := by
    intro b
    have hc := isC_reader L.hcl i r g hr hin b (Or.inl hop)
    have hpr := reads_lt L.hcl hp
    have hqr := reads_lt L.hcl hq
    exact L.save3 i b (hnc b) r p q (by omega) (by omega) hpq (rc_input b ⟨g, hr, hin⟩)
      (rc_of_reads hp hc) (rc_of_reads hq hc)
  exact ⟨key false, key true⟩
end S5
end Lib.Helpers.Readers
namespace Lib.Helpers.Readers
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136364.Lib.Helpers
theorem set2_p {m : ℕ} (x : Fin m → Bool) {p q : Fin m} (h : p ≠ q) (a b : Bool) :
    set2 x p a q b p = a := by
  simp [set2, Function.update_of_ne h]
theorem set2_q {m : ℕ} (x : Fin m → Bool) (p q : Fin m) (a b : Bool) :
    set2 x p a q b q = b := by
  simp [set2]
theorem set2_o {m : ℕ} (x : Fin m → Bool) (p q : Fin m) (a b : Bool) (i : Fin m) (hp : i ≠ p)
    (hq : i ≠ q) : set2 x p a q b i = x i := by
  simp [set2, Function.update_of_ne hp, Function.update_of_ne hq]
section S6
variable {n : ℕ} {f : (Fin (n + 1) → Bool) → Bool} {gs : List Gate} {o : ℕ}
end S6
end Lib.Helpers.Readers
namespace Lib.Helpers.Readers
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136364.Lib.Helpers
end Lib.Helpers.Readers
namespace Lib.EdgeFn
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136364.Lib.Helpers
open PEqualNP.Outside.L_meta_136364.Lib.Helpers.Readers
def rd (N p a w : ℕ) : ℕ := if w < N + p then w else if w = N + p then a else w - 1
def rdel (N p a : ℕ) (gs : List Gate) : List Gate :=
  gs.take p ++ (gs.drop (p + 1)).map fun g => ⟨g.op, g.inputs.map (rd N p a)⟩
def TailOK (N : ℕ) (F : (Fin N → Bool) → Bool) (gs : List Gate) (j : ℕ) : Prop :=
  ∃ g, gs[j]? = some g ∧ (g.op = GateOp.not ∨
    (g.op = GateOp.or ∧ ∀ x : Fin N → Bool, vl gs x (N + j) = true → F x = true))
def TailGE (N : ℕ) (F : (Fin N → Bool) → Bool) (gs : List Gate) (t : ℕ) : Prop :=
  t ≤ gs.length ∧ ∀ j, gs.length ≤ j + t → j < gs.length → TailOK N F gs j
def StmtLift : Prop :=
  ∀ (N : ℕ) (F : (Fin N → Bool) → Bool) (gs : List Gate) (o p l h : ℕ) (g : Gate),
    Least N F gs o → (∃ x y : Fin N → Bool, F x ≠ F y) →
    gs[p]? = some g → g.op = GateOp.or → (g.inputs = [l, h] ∨ g.inputs = [h, l]) →
    (∀ x : Fin N → Bool, vl gs x h = true → F x = true) →
    Least N F (rdel N p l gs ++ [⟨GateOp.or, [rd N p l o, h]⟩]) (N + (gs.length - 1)) ∧
    (¬ TailOK N F gs p → ∀ t, TailGE N F gs t →
      TailGE N F (rdel N p l gs ++ [⟨GateOp.or, [rd N p l o, h]⟩]) (t + 1))
def StmtXMove : Prop :=
  ∀ (N : ℕ) (F : (Fin N → Bool) → Bool) (gs : List Gate) (o p p' l q h : ℕ) (g g' : Gate),
    Least N F gs o → (∃ x y : Fin N → Bool, F x ≠ F y) → p < p' →
    gs[p]? = some g → g.op = GateOp.and → (g.inputs = [l, h] ∨ g.inputs = [h, l]) →
    gs[p']? = some g' → g'.op = GateOp.and → (g'.inputs = [q, h] ∨ g'.inputs = [h, q]) →
    (∀ x : Fin N → Bool, vl gs x h = false → F x = true) →
    ∃ (gs' : List Gate) (o' : ℕ), Least N F gs' o' ∧
      ∀ t, TailGE N F gs t → TailGE N F gs' (t + 2)
def StmtExch : Prop :=
  ∀ (N : ℕ) (F : (Fin N → Bool) → Bool) (gs : List Gate) (o h : ℕ) (T : Finset ℕ),
    CleanL N gs → (∀ x : Fin N → Bool, vl gs x o = F x) → (∃ x y : Fin N → Bool, F x ≠ F y) →
    (∀ x : Fin N → Bool, vl gs x h = false → F x = true) →
    (∀ t ∈ T, Reads gs t h ∨ ∃ (r : ℕ) (g : Gate), gs[r]? = some g ∧
      (g.op = GateOp.or ∨ g.op = GateOp.not) ∧ Reads gs r h ∧ Reads gs t (N + r)) →
    ∃ (gs' : List Gate) (o' : ℕ), CleanL N gs' ∧ (∀ x : Fin N → Bool, vl gs' x o' = F x) ∧
      gs'.length + T.card ≤ gs.length + 2
def zeroOn {N : ℕ} (D : Finset (Fin N)) (x : Fin N → Bool) : Fin N → Bool :=
  fun i => if i ∈ D then false else x i
structure DeepHyp {N : ℕ} (F : (Fin N → Bool) → Bool) (D : Finset (Fin N)) : Prop where
  nc : ∀ y ∈ D, ∀ b : Bool, ∃ x x' : Fin N → Bool,
    F (Function.update x y b) ≠ F (Function.update x' y b)
  nf : ∀ y ∈ D, ∀ y' ∈ D, y ≠ y' → ¬ PairFunnel F y y'
  win : ∀ y ∈ D, ∀ x : Fin N → Bool, F (zeroOn D x) = false →
    ∃ x' : Fin N → Bool, (∀ i, i ∉ D → x' i = x i) ∧ x' y = false ∧ F x' = false ∧
      F (Function.update x' y true) = true
  mono : ∀ x : Fin N → Bool, F (zeroOn D x) = true → F x = true
  zero : F (fun _ => false) = false
def IsLit (N : ℕ) (gs : List Gate) (y : Fin N) (l : ℕ) : Prop :=
  l = (y : ℕ) ∨ ∃ pn, l = N + pn ∧ gs[pn]? = some ⟨GateOp.not, [(y : ℕ)]⟩
def DFree {N : ℕ} (D : Finset (Fin N)) (gs : List Gate) (h : ℕ) : Prop :=
  ∀ y ∈ D, y ∉ (suppsFrom gs (inputSupps N)).getD h ∅
def OneReader {N : ℕ} (D : Finset (Fin N)) (gs : List Gate) : Prop :=
  (∀ y ∈ D, ∀ p q : ℕ, Reads gs p (y : ℕ) → Reads gs q (y : ℕ) → p = q) ∧
  (∀ y ∈ D, ∀ pn : ℕ, gs[pn]? = some ⟨GateOp.not, [(y : ℕ)]⟩ →
    ∀ p q : ℕ, Reads gs p (N + pn) → Reads gs q (N + pn) → p = q)
def Front {N : ℕ} (D : Finset (Fin N)) (gs : List Gate) (p : ℕ) (g : Gate) (y : Fin N)
    (l h : ℕ) : Prop :=
  gs[p]? = some g ∧ (g.op = GateOp.and ∨ g.op = GateOp.or) ∧
    (g.inputs = [l, h] ∨ g.inputs = [h, l]) ∧ y ∈ D ∧ IsLit N gs y l ∧ DFree D gs h
def StmtFront : Prop :=
  ∀ (n : ℕ) (F : (Fin (n + 1) → Bool) → Bool) (D : Finset (Fin (n + 1))) (gs : List Gate)
    (o : ℕ), DeepHyp F D → D.Nonempty → Least (n + 1) F gs o → OneReader D gs →
    ∃ (p : ℕ) (g : Gate) (y : Fin (n + 1)) (l h : ℕ), Front D gs p g y l h ∧ o ≠ n + 1 + p
def StmtWin : Prop :=
  ∀ (n : ℕ) (F : (Fin (n + 1) → Bool) → Bool) (D : Finset (Fin (n + 1))) (gs : List Gate)
    (o p : ℕ) (g : Gate) (y : Fin (n + 1)) (l h : ℕ),
    DeepHyp F D → Least (n + 1) F gs o → OneReader D gs → Front D gs p g y l h →
    (g.op = GateOp.or → ∀ x : Fin (n + 1) → Bool, vl gs x h = true → F x = true) ∧
    (g.op = GateOp.and →
      (∀ x : Fin (n + 1) → Bool, vl gs x h = false → F x = true) ∧ n + 1 ≤ h)
def StmtTwo : Prop :=
  ∀ (n : ℕ) (F : (Fin (n + 1) → Bool) → Bool) (D : Finset (Fin (n + 1))) (gs : List Gate)
    (o p : ℕ) (g : Gate) (y : Fin (n + 1)) (l h : ℕ),
    DeepHyp F D → Least (n + 1) F gs o → OneReader D gs → Front D gs p g y l h →
    g.op = GateOp.and → (∃ r, r ≠ p ∧ Reads gs r h) →
    ∃ (r : ℕ) (g' : Gate) (q : ℕ), r ≠ p ∧ gs[r]? = some g' ∧ g'.op = GateOp.and ∧
      (g'.inputs = [q, h] ∨ g'.inputs = [h, q]) ∧
      ∀ t, Reads gs t h → t = p ∨ t = r
def StmtAnd : Prop :=
  ∀ (n : ℕ) (F : (Fin (n + 1) → Bool) → Bool) (gs : List Gate) (o p ph l : ℕ) (g : Gate)
    (y : Fin (n + 1)),
    Least (n + 1) F gs o →
    (∀ b : Bool, ∃ x x' : Fin (n + 1) → Bool,
      F (Function.update x y b) ≠ F (Function.update x' y b)) →
    Dep F y → gs[p]? = some g → g.op = GateOp.and →
    (g.inputs = [l, n + 1 + ph] ∨ g.inputs = [n + 1 + ph, l]) → IsLit (n + 1) gs y l →
    ph < gs.length → (∀ t, Reads gs t (n + 1 + ph) → t = p) →
    o ≠ n + 1 + p → o ≠ n + 1 + ph →
    (l = (y : ℕ) → Drop F y false 3 gs.length) ∧
    (l ≠ (y : ℕ) → Drop F y true 4 gs.length)
end Lib.EdgeFn
namespace Lib.EdgeFn
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136364.Lib.Helpers
open PEqualNP.Outside.L_meta_136364.Lib.Helpers.Readers
theorem rdel_length (N p a : ℕ) (gs : List Gate) (hp : p < gs.length) :
    (rdel N p a gs).length + 1 = gs.length := by
  simp [rdel]; omega
theorem rdel_get_lt (N p a : ℕ) (gs : List Gate) (hp : p < gs.length) (j : ℕ) (hj : j < p) :
    (rdel N p a gs)[j]? = gs[j]? := by
  unfold rdel
  rw [List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt hj]
theorem rdel_get_ge (N p a : ℕ) (gs : List Gate) (hp : p < gs.length) (j : ℕ) (hj : p ≤ j) :
    (rdel N p a gs)[j]? =
      (gs[j + 1]?).map fun g => (⟨g.op, g.inputs.map (rd N p a)⟩ : Gate) := by
  unfold rdel
  rw [List.getElem?_append_right (by simp; omega)]
  simp only [List.length_take, List.getElem?_map, List.getElem?_drop]
  congr 2
  omega
theorem vl_append_lt {N : ℕ} (gs gs' : List Gate) (x : Fin N → Bool) (w : ℕ)
    (hw : w < N + gs.length) : vl (gs ++ gs') x w = vl gs x w := by
  unfold vl
  rw [wiresFrom_append, getD_wiresFrom _ _ w (by rw [length_wiresFrom]; simp; omega)]
theorem rd_lt (N p a w : ℕ) (hw : w < N + p) : rd N p a w = w := by
  simp [rd, hw]
theorem rd_eq (N p a : ℕ) : rd N p a (N + p) = a := by
  simp [rd]
theorem rd_gt (N p a w : ℕ) (hw : N + p < w) : rd N p a w = w - 1 := by
  unfold rd
  split_ifs <;> omega
theorem rdel_clean (N p a : ℕ) (gs : List Gate) (hcl : CleanL N gs) (hp : p < gs.length)
    (ha : a < N + p) : CleanL N (rdel N p a gs) := by
  intro j g hj
  by_cases hjp : j < p
  · rw [rdel_get_lt N p a gs hp j hjp] at hj
    exact hcl j g hj
  · rw [rdel_get_ge N p a gs hp j (by omega)] at hj
    obtain ⟨g0, hg0, rfl⟩ := Option.map_eq_some_iff.1 hj
    have hc := hcl (j + 1) g0 hg0
    have hmap : ∀ i, i < N + (j + 1) → rd N p a i < N + j := by
      intro i hi
      unfold rd
      split_ifs <;> omega
    rcases hc with ⟨h1, i, hi, h2⟩ | ⟨h1, i, k, hi, hk, h2⟩
    · exact Or.inl ⟨h1, rd N p a i, hmap i hi, by simp [h2]⟩
    · exact Or.inr ⟨h1, rd N p a i, rd N p a k, hmap i hi, hmap k hk, by simp [h2]⟩
theorem rdel_prefix (N p a : ℕ) (gs : List Gate) (hcl : CleanL N gs) (hp : p < gs.length)
    (ha : a < N + p) (x : Fin N → Bool) :
    ∀ w : ℕ, w < N + p → vl (rdel N p a gs) x w = vl gs x w := by
  have hcl' := rdel_clean N p a gs hcl hp ha
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw
    by_cases hwN : w < N
    · rw [vl_input _ x w hwN, vl_input _ x w hwN]
    · obtain ⟨j, rfl⟩ : ∃ j, w = N + j := ⟨w - N, by omega⟩
      have hj : j < p := by omega
      obtain ⟨g, hg⟩ : ∃ g, gs[j]? = some g := ⟨gs[j], List.getElem?_eq_getElem (by omega)⟩
      have hg' : (rdel N p a gs)[j]? = some g := by rw [rdel_get_lt N p a gs hp j hj, hg]
      rw [vl_gate _ hcl' x j g hg', vl_gate _ hcl x j g hg]
      congr 1
      apply List.map_congr_left
      intro i hi
      exact ih i ((hcl j g hg).lt i hi) (by have := (hcl j g hg).lt i hi; omega)
theorem rdel_all (N p a : ℕ) (gs : List Gate) (hcl : CleanL N gs) (hp : p < gs.length)
    (ha : a < N + p) (x : Fin N → Bool) (hx : vl gs x (N + p) = vl gs x a) :
    ∀ w : ℕ, vl (rdel N p a gs) x (rd N p a w) = vl gs x w := by
  have hcl' := rdel_clean N p a gs hcl hp ha
  have hlen := rdel_length N p a gs hp
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    rcases lt_trichotomy w (N + p) with hw | rfl | hw
    · rw [rd_lt N p a w hw]
      exact rdel_prefix N p a gs hcl hp ha x w hw
    · rw [rd_eq, hx]
      exact rdel_prefix N p a gs hcl hp ha x a ha
    · rw [rd_gt N p a w hw]
      obtain ⟨j, rfl⟩ : ∃ j, w = N + (j + 1) := ⟨w - N - 1, by omega⟩
      have e : N + (j + 1) - 1 = N + j := by omega
      rw [e]
      by_cases hjl : j + 1 < gs.length
      · obtain ⟨g, hg⟩ : ∃ g, gs[j + 1]? = some g := ⟨gs[j + 1], List.getElem?_eq_getElem hjl⟩
        have hg' : (rdel N p a gs)[j]? = some ⟨g.op, g.inputs.map (rd N p a)⟩ := by
          rw [rdel_get_ge N p a gs hp j (by omega), hg]; rfl
        rw [vl_gate _ hcl' x j _ hg', vl_gate _ hcl x (j + 1) g hg]
        simp only [List.map_map]
        congr 1
        apply List.map_congr_left
        intro i hi
        exact ih i ((hcl (j + 1) g hg).lt i hi)
      · rw [vl_beyond _ x _ (by omega), vl_beyond _ x _ (by omega)]
theorem TailGE.zero (N : ℕ) (F : (Fin N → Bool) → Bool) (gs : List Gate) : TailGE N F gs 0 :=
  ⟨Nat.zero_le _, fun j h1 h2 => absurd h2 (by omega)⟩
theorem TailGE.mono {N : ℕ} {F : (Fin N → Bool) → Bool} {gs : List Gate} {t t' : ℕ}
    (h : TailGE N F gs t) (ht : t' ≤ t) : TailGE N F gs t' :=
  ⟨le_trans ht h.1, fun j h1 h2 => h.2 j (by omega) h2⟩
theorem TailGE.le {N : ℕ} {F : (Fin N → Bool) → Bool} {gs : List Gate} {t : ℕ}
    (h : TailGE N F gs t) : t ≤ gs.length := h.1
theorem TailGE.lt_of_not {N : ℕ} {F : (Fin N → Bool) → Bool} {gs : List Gate} {t p : ℕ}
    (h : TailGE N F gs t) (hp : p < gs.length) (hn : ¬ TailOK N F gs p) : p + t < gs.length := by
  by_contra hc
  exact hn (h.2 p (by omega) hp)
theorem tailGE_rdel_app (N : ℕ) (F : (Fin N → Bool) → Bool) (gs new : List Gate) (p a t : ℕ)
    (S : (Fin N → Bool) → Prop) (hcl : CleanL N gs) (hp : p < gs.length) (ha : a < N + p)
    (ht : TailGE N F gs t) (hpt : p + t < gs.length)
    (hS : ∀ x, S x → vl gs x (N + p) = vl gs x a) (hF : ∀ x, ¬ S x → F x = true)
    (hnew : ∀ i, i < new.length → TailOK N F (rdel N p a gs ++ new) (gs.length - 1 + i)) :
    TailGE N F (rdel N p a gs ++ new) (t + new.length) := by
  have hlen := rdel_length N p a gs hp
  have hl' : (rdel N p a gs ++ new).length = gs.length - 1 + new.length := by
    simp; omega
  refine ⟨by rw [hl']; omega, ?_⟩
  intro j h1 h2
  rw [hl'] at h1 h2
  by_cases hj : gs.length - 1 ≤ j
  · have := hnew (j - (gs.length - 1)) (by omega)
    rwa [show gs.length - 1 + (j - (gs.length - 1)) = j by omega] at this
  · have hok := ht.2 (j + 1) (by omega) (by omega)
    obtain ⟨g, hg, hop⟩ := hok
    have hj' : (rdel N p a gs ++ new)[j]? = some ⟨g.op, g.inputs.map (rd N p a)⟩ := by
      rw [List.getElem?_append_left (by omega), rdel_get_ge N p a gs hp j (by omega), hg]; rfl
    refine ⟨_, hj', ?_⟩
    rcases hop with hop | ⟨hop, hbel⟩
    · exact Or.inl hop
    · refine Or.inr ⟨hop, fun x hx => ?_⟩
      by_cases hSx : S x
      · apply hbel x
        rw [← rdel_all N p a gs hcl hp ha x (hS x hSx) (N + (j + 1)),
          rd_gt N p a _ (by omega), show N + (j + 1) - 1 = N + j by omega,
          ← vl_append_lt (rdel N p a gs) new x (N + j) (by omega)]
        exact hx
      · exact hF x hSx
theorem least_of {N : ℕ} {F : (Fin N → Bool) → Bool} {gs gs0 : List Gate} {o o0 : ℕ}
    (h0 : Least N F gs0 o0) (hcl : CleanL N gs) (hev : ∀ x, vl gs x o = F x)
    (hle : gs.length ≤ gs0.length) : Least N F gs o :=
  ⟨hcl, hev, fun gs' o' hc he => le_trans hle (h0.hmin gs' o' hc he)⟩
end Lib.EdgeFn
namespace Lib.EdgeFn
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136364.Lib.Helpers
open PEqualNP.Outside.L_meta_136364.Lib.Helpers.Readers
theorem deepHyp_dep {N : ℕ} {F : (Fin N → Bool) → Bool} {D : Finset (Fin N)}
    (hD : DeepHyp F D) {y : Fin N} (hy : y ∈ D) : Dep F y := by
  have h0 : F (zeroOn D (fun _ => false)) = false := by
    have : zeroOn D (fun _ : Fin N => false) = fun _ => false := by
      funext i; simp [zeroOn]
    rw [this]; exact hD.zero
  obtain ⟨x', -, hx'y, hF, hF'⟩ := hD.win y hy _ h0
  refine ⟨x', ?_⟩
  rw [hx'y, hF, show (!false) = true from rfl, hF']
  simp
theorem least_len {N : ℕ} {F : (Fin N → Bool) → Bool} {gs gs' : List Gate} {o o' : ℕ}
    (L : Least N F gs o) (L' : Least N F gs' o') : gs.length = gs'.length :=
  le_antisymm (L.hmin gs' o' L'.hcl L'.hev) (L'.hmin gs o L.hcl L.hev)
theorem vl_bin {N : ℕ} (gs : List Gate) (hcl : CleanL N gs) (x : Fin N → Bool) (p l h : ℕ)
    (g : Gate) (hg : gs[p]? = some g) (hin : g.inputs = [l, h] ∨ g.inputs = [h, l]) :
    (g.op = GateOp.or → vl gs x (N + p) = (vl gs x l || vl gs x h)) ∧
    (g.op = GateOp.and → vl gs x (N + p) = (vl gs x l && vl gs x h)) := by
  rw [vl_gate gs hcl x p g hg]
  constructor <;> intro hop <;> rw [hop] <;>
    rcases hin with e | e <;> rw [e] <;> simp [GateOp.eval, Bool.or_comm, Bool.and_comm]
theorem not_tailOK_or {n : ℕ} {F : (Fin (n + 1) → Bool) → Bool} {D : Finset (Fin (n + 1))}
    {gs : List Gate} {o p : ℕ} {g : Gate} {y : Fin (n + 1)} {l h : ℕ}
    (hD : DeepHyp F D) (L : Least (n + 1) F gs o) (hf : Front D gs p g y l h)
    (hop : g.op = GateOp.or) : ¬ TailOK (n + 1) F gs p := by
  obtain ⟨hg, -, hin, hy, hlit, -⟩ := hf
  rintro ⟨g', hg', hop' | ⟨-, hbel⟩⟩
  · rw [hg] at hg'; cases hg'; rw [hop] at hop'; cases hop'
  · rw [hg] at hg'; cases hg'
    have key : ∀ b : Bool, (∀ x : Fin (n + 1) → Bool, x y = b → vl gs x l = true) → False := by
      intro b hb
      obtain ⟨x, x', hne⟩ := hD.nc y hy b
      have : ∀ z : Fin (n + 1) → Bool, F (Function.update z y b) = true := by
        intro z
        apply hbel
        rw [(vl_bin gs L.hcl _ p l h g hg hin).1 hop, hb _ (by simp)]
        rfl
      exact hne (by rw [this, this])
    rcases hlit with rfl | ⟨pn, rfl, hpn⟩
    · apply key true
      intro x hx
      rw [vl_input gs x y y.isLt]
      simpa using hx
    · apply key false
      intro x hx
      rw [vl_not gs L.hcl x pn _ hpn y rfl rfl, vl_input gs x y y.isLt]
      simpa using hx
end Lib.EdgeFn
namespace Lib.Helpers.TableSearch
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds
def cands (M : ℕ) (S : List ℕ) : List ℕ :=
  M :: 0 :: ((0 :: S).map (fun a => M ^^^ a) ++ (0 :: S) ++
    ((0 :: S).flatMap fun a => (0 :: S).map fun b => a &&& b) ++
    ((0 :: S).flatMap fun a => (0 :: S).map fun b => a ||| b))
def nub : List ℕ → List ℕ
  | [] => []
  | a :: l => if (nub l).contains a then nub l else a :: nub l
def next (M : ℕ) (S : List ℕ) : List ℕ :=
  nub ((cands M S).filter fun t => !(S.contains t))
end Lib.Helpers.TableSearch
namespace Lib.Exchange
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
end Lib.Exchange
namespace Lib.Exchange
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136364.Lib.Helpers
theorem elim_prefix (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    ∃ t : List Gate, (elim n gs acc).2 = acc.2 ++ t := by
  induction gs with
  | nil => intro acc; exact ⟨[], by simp [elim]⟩
  | cons g gs ih =>
    intro acc
    obtain ⟨t, ht⟩ := ih (elimStep n acc g)
    refine ⟨(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList ++ t, ?_⟩
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, ht]
    simp [elimStep]
theorem elim_count (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length →
    (∃ c, acc.1.getD k (Stat.const false) = Stat.const c) →
    (elim n gs acc).2.length + gs.countP (fun g => g.inputs.contains k)
      ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _; simp [elim]
  | cons g gs ih =>
    intro acc hok hk hc
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, List.length_cons, List.countP_cons]
    have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
      (by simp [elimStep]; omega)
      (by
        obtain ⟨c, hc⟩ := hc
        refine ⟨c, ?_⟩
        simp only [elimStep]
        rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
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
      have hct : g.inputs.contains k = true := by simpa using hkg
      simp only [hct, ↓reduceIte]
      omega
    · have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1
        omega
      have hct : g.inputs.contains k = false := by simpa using hkg
      simp only [hct, Bool.false_eq_true, ↓reduceIte]
      omega
def startStats (m h : ℕ) : List Stat :=
  (List.range m).map fun i => if i = h then Stat.const true else Stat.wire i
theorem startStats_getD (m h i : ℕ) :
    (startStats m h).getD i (Stat.const false) =
      if i < m then (if i = h then Stat.const true else Stat.wire i) else Stat.const false := by
  unfold startStats
  by_cases hi : i < m
  · simp [hi]
  · rw [List.getD_eq_default _ _ (by simp; omega)]; simp [hi]
theorem inv_start (n h : ℕ) (pre : List Gate) (y : List Bool) (hy : y.length = n)
    (hh : (wiresFrom pre y).getD h false = true) :
    Inv n y (wiresFrom pre y) (startStats (n + pre.length) h, pre) := by
  have lw : (wiresFrom pre y).length = n + pre.length := by rw [length_wiresFrom, hy]
  refine ⟨by simp [startStats, lw], ?_⟩
  intro i
  rw [startStats_getD]
  by_cases hi : i < n + pre.length
  · by_cases hih : i = h
    · subst hih; simp only [hi, ite_true]; exact ⟨trivial, hh.symm⟩
    · simp only [hi, hih, ite_true, ite_false]; exact ⟨hi, rfl⟩
  · simp only [hi, ite_false]
    exact ⟨trivial, by rw [List.getD_eq_default _ _ (by omega)]; rfl⟩
end Lib.Exchange
namespace Lib.EdgeFn
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136364.Lib.Helpers
open PEqualNP.Outside.L_meta_136364.Lib.Helpers.Readers
theorem exch_startStats_length (m h : ℕ) : (Exchange.startStats m h).length = m := by
  simp [Exchange.startStats]
theorem exch_clean_take (N k : ℕ) (gs : List Gate) (hcl : CleanL N gs) :
    CleanL N (gs.take k) := by
  intro p g hp
  rw [List.getElem?_take] at hp
  by_cases hpk : p < k
  · rw [if_pos hpk] at hp; exact hcl p g hp
  · rw [if_neg hpk] at hp; cases hp
theorem exch_const_reader (N : ℕ) (post : List Gate) (acc : List Stat × List Gate)
    (hok : ∀ g ∈ post, NOk g) (h q : ℕ) (g : Gate) (hq : post[q]? = some g)
    (hop : g.op = GateOp.or ∨ g.op = GateOp.not) (hh : h ∈ g.inputs) (hlt : h < acc.1.length)
    (hst : acc.1.getD h (Stat.const false) = Stat.const true) :
    ∃ c, (elim N post acc).1.getD (acc.1.length + q) (Stat.const false) = Stat.const c := by
  obtain ⟨pre, post', rfl, rfl⟩ := split_at post q g hq
  rw [elim_split_getD N pre g post' acc _ _ (le_refl _)]
  have hgok : NOk g := hok g (by simp)
  have hl : (elim N pre acc).1.length = acc.1.length + pre.length := elim_fst_len N pre acc
  simp only [elimStep]
  rw [getD_snoc_len _ _ _ _ hl]
  apply simplify_const _ _ _ hgok.1.1 (by simpa using hgok.1.2)
    (fun h' => by simpa using hgok.2 h') true
  · intro h'; rcases hop with h2 | h2 <;> rw [h2] at h' <;> cases h'
  · intro _; rfl
  · refine List.mem_map.2 ⟨h, hh, ?_⟩
    rw [elim_getD N h _ pre acc hlt]; exact hst
theorem stmtExch : StmtExch := by
  intro N F gs o h T hcl hev hnc hcov hT
  have hyl : ∀ x : Fin N → Bool, (List.ofFn x).length = N := by simp
  have hnotT : ¬ ∀ x : Fin N → Bool, F x = true := by
    intro hT'
    obtain ⟨x, y, hxy⟩ := hnc
    exact hxy (by rw [hT' x, hT' y])
  have hex : ∃ x0 : Fin N → Bool, vl gs x0 h = true := by
    by_contra hne
    push Not at hne
    exact hnotT fun x => hcov x (by simpa using hne x)
  obtain ⟨x0, hx0⟩ := hex
  have hhs : h < N + gs.length := by
    by_contra hlt
    rw [vl_beyond gs x0 h (by omega)] at hx0
    cases hx0
  set k := h + 1 - N with hk
  have hks : k ≤ gs.length := by omega
  have hhk : h < N + k := by omega
  set pre := gs.take k with hpre
  set post := gs.drop k with hpost
  have hlpre : pre.length = k := by simp [hpre]; omega
  have hlpost : post.length = gs.length - k := by simp [hpost]
  have hnok : ∀ g ∈ gs, NOk g := clean_nok N gs hcl
  have hnokpost : ∀ g ∈ post, NOk g := fun g hg => hnok g (List.mem_of_mem_drop hg)
  have hclpre : CleanL N pre := exch_clean_take N k gs hcl
  have hwg : ∀ y : List Bool, wiresFrom gs y = wiresFrom post (wiresFrom pre y) := by
    intro y
    rw [← wiresFrom_append, hpre, hpost, List.take_append_drop]
  have hwh : ∀ x : Fin N → Bool, vl gs x h = (wiresFrom pre (List.ofFn x)).getD h false := by
    intro x
    show (wiresFrom gs (List.ofFn x)).getD h false = _
    rw [hwg, getD_wiresFrom _ _ _ (by rw [length_wiresFrom, hyl, hlpre]; exact hhk)]
  set acc0 : List Stat × List Gate := (Exchange.startStats (N + pre.length) h, pre) with hacc0
  have hl0 : acc0.1.length = N + k := by
    rw [hacc0, exch_startStats_length, hlpre]
  set acc := elim N post acc0 with hacc
  have hinv : ∀ x : Fin N → Bool, vl gs x h = true →
      Inv N (List.ofFn x) (wiresFrom gs (List.ofFn x)) acc := by
    intro x hx
    rw [hwg, hacc]
    exact inv_elim N _ (hyl x) post _ _ (fun g hg => (hnokpost g hg).1)
      (Exchange.inv_start N h pre _ (hyl x) (by rw [← hwh]; exact hx))
  obtain ⟨tl, htl⟩ := Exchange.elim_prefix N post acc0
  rw [← hacc] at htl
  have hLk : acc.2.length = k + tl.length := by rw [htl]; simp [hacc0, hlpre]
  have hclacc : CleanL N acc.2 :=
    clean_elim N (List.ofFn x0) (hyl x0) post _ _ (fun g hg => (hnokpost g hg).1)
      (Exchange.inv_start N h pre _ (hyl x0) (by rw [← hwh]; exact hx0)) hclpre
  have hsth0 : acc0.1.getD h (Stat.const false) = Stat.const true := by
    rw [hacc0, Exchange.startStats_getD]; simp [hlpre, hhk]
  have hsth : acc.1.getD h (Stat.const false) = Stat.const true := by
    rw [hacc, elim_getD N h _ post acc0 (by omega)]; exact hsth0
  have hTk : ∀ t ∈ T, k ≤ t := by
    intro t ht
    rcases hT t ht with hr | ⟨r, g, _, _, hrh, htr⟩
    · have := reads_lt hcl hr; omega
    · have := reads_lt hcl hrh; have := reads_lt hcl htr; omega
  have hcount := Helpers.elim_count N acc0 post hnokpost (T.image fun t => t - k) (by
    intro p hp
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hp
    have htk := hTk t ht
    have hpt : post[t - k]? = gs[t]? := by
      rw [hpost, List.getElem?_drop]; congr 1; omega
    rcases hT t ht with ⟨g, hg, hhg⟩ | ⟨r, g', hg', hop, hrh, ⟨g, hg, hrg⟩⟩
    · refine ⟨g, by rw [hpt]; exact hg, h, hhg, ?_, true, ?_⟩
      · have := (hcl t g hg).lt h hhg; omega
      · rw [← hacc]; exact hsth
    · refine ⟨g, by rw [hpt]; exact hg, N + r, hrg, ?_, ?_⟩
      · have := (hcl t g hg).lt _ hrg; omega
      · have hrk : k ≤ r := by have := reads_lt hcl hrh; omega
        obtain ⟨g'', hg'', hhg''⟩ := hrh
        rw [hg'] at hg''
        cases hg''
        have hpr : post[r - k]? = some g' := by
          rw [hpost, List.getElem?_drop]
          have e : k + (r - k) = r := by omega
          rw [e]; exact hg'
        obtain ⟨c, hc⟩ := exch_const_reader N post acc0 hnokpost h (r - k) g' hpr hop hhg''
          (by omega) hsth0
        refine ⟨c, ?_⟩
        have e : acc0.1.length + (r - k) = N + r := by omega
        rw [e] at hc; exact hc)
  have hcard : (T.image fun t => t - k).card = T.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    have := hTk a ha; have := hTk b hb
    simp only at hab; omega
  rw [hcard, ← hacc] at hcount
  have hsize : acc.2.length + T.card ≤ gs.length := by
    have : acc0.2.length = k := by simp [hacc0, hlpre]
    omega
  have hwhA : ∀ x : Fin N → Bool, (wiresFrom acc.2 (List.ofFn x)).getD h false = vl gs x h := by
    intro x
    rw [htl, wiresFrom_append, hwh, getD_wiresFrom _ _ _ (by
      rw [length_wiresFrom, hyl]; simp [hacc0, hlpre]; exact hhk)]
  have hval : ∀ x : Fin N → Bool, vl gs x h = true →
      (acc.1.getD o (Stat.const false)).val (wiresFrom acc.2 (List.ofFn x)) = F x := by
    intro x hx
    rw [((hinv x hx).2 o).2, ← hev x]; rfl
  have hvalid : (acc.1.getD o (Stat.const false)).Valid (N + acc.2.length) :=
    ((hinv x0 hx0).2 o).1
  cases hst : acc.1.getD o (Stat.const false) with
  | const c =>
    cases c with
    | true =>
      exfalso
      apply hnotT
      intro x
      by_cases hx : vl gs x h = true
      · rw [← hval x hx, hst]; rfl
      · exact hcov x (by simpa using hx)
    | false =>
      refine ⟨pre ++ [⟨GateOp.not, [h]⟩], N + k, ?_, ?_, ?_⟩
      · intro p g hp
        by_cases hlt : p < pre.length
        · rw [List.getElem?_append_left hlt] at hp; exact hclpre p g hp
        · rw [List.getElem?_append_right (by omega)] at hp
          have hp0 : p - pre.length = 0 := by
            by_contra hne
            rw [List.getElem?_singleton, if_neg hne] at hp; cases hp
          rw [hp0, List.getElem?_singleton, if_pos rfl] at hp
          cases hp
          have hpl : p = k := by omega
          rw [hpl]
          exact Or.inl ⟨rfl, h, by omega, rfl⟩
      · intro x
        show (wiresFrom (pre ++ [⟨GateOp.not, [h]⟩]) (List.ofFn x)).getD (N + k) false = _
        rw [wiresFrom_append]
        have hl : (wiresFrom pre (List.ofFn x)).length = N + k := by
          rw [length_wiresFrom, hyl, hlpre]
        show ((wiresFrom pre (List.ofFn x)) ++ [GateOp.not.eval
          ([h].map fun i => (wiresFrom pre (List.ofFn x)).getD i false)]).getD (N + k) false = _
        rw [getD_snoc_len _ _ _ _ hl]
        simp only [List.map_cons, List.map_nil, GateOp.eval, List.headD_cons]
        rw [← hwh]
        by_cases hx : vl gs x h = true
        · rw [hx, ← hval x hx, hst]; rfl
        · rw [hcov x (by simpa using hx)]; simpa using hx
      · simp only [List.length_append, List.length_cons, List.length_nil, hlpre]
        omega
  | wire j =>
    rw [hst] at hvalid
    have hj : j < N + acc.2.length := hvalid
    set L := acc.2.length with hL
    refine ⟨acc.2 ++ [⟨GateOp.not, [h]⟩, ⟨GateOp.or, [j, N + L]⟩], N + L + 1, ?_, ?_, ?_⟩
    · intro p g hp
      by_cases hlt : p < L
      · rw [List.getElem?_append_left hlt] at hp; exact hclacc p g hp
      · rw [List.getElem?_append_right (by omega)] at hp
        by_cases h0 : p - L = 0
        · rw [h0] at hp
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hp
          subst hp
          have hpl : p = L := by omega
          rw [hpl]
          exact Or.inl ⟨rfl, h, by omega, rfl⟩
        · by_cases h1 : p - L = 1
          · rw [h1] at hp
            simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
              Option.some.injEq] at hp
            subst hp
            have hpl : p = L + 1 := by omega
            rw [hpl]
            exact Or.inr ⟨Or.inr rfl, j, N + L, by omega, by omega, rfl⟩
          · obtain ⟨d, hd⟩ : ∃ d, p - L = d + 2 := ⟨p - L - 2, by omega⟩
            rw [hd] at hp
            simp at hp
    · intro x
      show (wiresFrom (acc.2 ++ [⟨GateOp.not, [h]⟩, ⟨GateOp.or, [j, N + L]⟩])
        (List.ofFn x)).getD (N + L + 1) false = _
      rw [wiresFrom_append]
      set W := wiresFrom acc.2 (List.ofFn x) with hW
      have hl : W.length = N + L := by rw [hW, length_wiresFrom, hyl]
      set W' := W ++ [GateOp.not.eval ([h].map fun i => W.getD i false)] with hW'
      have hl' : W'.length = N + L + 1 := by simp [hW', hl]
      show (W' ++ [GateOp.or.eval ([j, N + L].map fun i => W'.getD i false)]).getD
        (N + L + 1) false = _
      rw [getD_snoc_len _ _ _ _ hl']
      have e1 : W'.getD j false = W.getD j false := List.getD_append _ _ _ _ (by omega)
      have e2 : W'.getD (N + L) false = !(W.getD h false) := by
        rw [hW', getD_snoc_len _ _ _ _ hl]; simp [GateOp.eval]
      simp only [List.map_cons, List.map_nil, GateOp.eval, List.any_cons, List.any_nil,
        id, Bool.or_false, e1, e2]
      rw [hW, hwhA]
      by_cases hx : vl gs x h = true
      · rw [hx, ← hval x hx, hst]; simp [Stat.val]
      · have hx' : vl gs x h = false := by simpa using hx
        rw [hcov x hx', hx']; simp
    · simp only [List.length_append, List.length_cons, List.length_nil]
      omega
end Lib.EdgeFn
namespace Lib.EdgeFn
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136364.Lib.Helpers
open PEqualNP.Outside.L_meta_136364.Lib.Helpers.Readers
theorem out_lt_of_nc {N : ℕ} {F : (Fin N → Bool) → Bool} {gs : List Gate} {o : ℕ}
    (hev : ∀ x, vl gs x o = F x) (hnc : ∃ x y : Fin N → Bool, F x ≠ F y) :
    o < N + gs.length := by
  by_contra hc
  obtain ⟨x, y, hxy⟩ := hnc
  apply hxy
  rw [← hev x, ← hev y, vl_beyond _ x o (by omega), vl_beyond _ y o (by omega)]
theorem stmtLift : StmtLift := by
  intro N F gs o p l h g hle hnc hg hop hin hbel
  have hcl := hle.hcl
  have hp : p < gs.length := (List.getElem?_eq_some_iff.1 hg).1
  have hlen := rdel_length N p l gs hp
  have ho := out_lt_of_nc hle.hev hnc
  have hlh : l < N + p ∧ h < N + p := by
    rcases hcl p g hg with ⟨h1, _⟩ | ⟨_, j, k, hj, hk, h2⟩
    · rw [hop] at h1; cases h1
    · rcases hin with e | e <;> rw [e] at h2 <;> simp at h2 <;> omega
  obtain ⟨hl, hh⟩ := hlh
  have hS : ∀ x : Fin N → Bool, vl gs x h = false → vl gs x (N + p) = vl gs x l := by
    intro x hx
    rw [vl_gate _ hcl x p g hg, hop]
    rcases hin with e | e <;> rw [e] <;> simp [hx, GateOp.eval]
  have hro : rd N p l o < N + (gs.length - 1) := by
    unfold rd; split_ifs <;> omega
  set gs2 := rdel N p l gs ++ [⟨GateOp.or, [rd N p l o, h]⟩] with hgs2
  have hcl' := rdel_clean N p l gs hcl hp hl
  have hcl2 : CleanL N gs2 := by
    intro j g' hj
    by_cases hj' : j < (rdel N p l gs).length
    · rw [hgs2, List.getElem?_append_left hj'] at hj
      exact hcl' j g' hj
    · rw [hgs2, List.getElem?_append_right (by omega)] at hj
      obtain ⟨e1, e2⟩ := List.getElem?_eq_some_iff.1 hj
      simp at e1
      have ej : j = (rdel N p l gs).length := by omega
      subst ej
      simp at e2
      subst e2
      exact Or.inr ⟨Or.inr rfl, rd N p l o, h, by omega, by omega, rfl⟩
  have hlast : (gs2)[gs.length - 1]? = some ⟨GateOp.or, [rd N p l o, h]⟩ := by
    rw [hgs2, List.getElem?_append_right (by omega)]
    rw [show gs.length - 1 - (rdel N p l gs).length = 0 by omega]; rfl
  have hval : ∀ x : Fin N → Bool, vl gs2 x (N + (gs.length - 1)) = F x := by
    intro x
    rw [vl_gate _ hcl2 x _ _ hlast]
    have e1 : vl gs2 x (rd N p l o) = vl (rdel N p l gs) x (rd N p l o) :=
      vl_append_lt _ _ x _ (by omega)
    have e2 : vl gs2 x h = vl gs x h := by
      rw [vl_append_lt _ _ x _ (by omega), rdel_prefix N p l gs hcl hp hl x h hh]
    simp only [List.map, GateOp.eval, e1, e2]
    cases hx : vl gs x h
    · rw [rdel_all N p l gs hcl hp hl x (hS x hx) o, hle.hev x]; simp
    · rw [hbel x hx]; simp
  refine ⟨least_of hle hcl2 hval (by simp [hgs2]; omega), ?_⟩
  intro hnt t ht
  have hpt := ht.lt_of_not hp hnt
  have := tailGE_rdel_app N F gs [⟨GateOp.or, [rd N p l o, h]⟩] p l t
    (fun x : Fin N → Bool => vl gs x h = false) hcl hp hl ht hpt hS
    (fun x hx => hbel x (by simpa using hx)) ?_
  · simpa using this
  · intro i hi
    simp at hi
    subst hi
    refine ⟨_, by simpa using hlast, Or.inr ⟨rfl, fun x hx => ?_⟩⟩
    rw [← hval x]; simpa using hx
end Lib.EdgeFn
namespace Lib.EdgeFn
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136364.Lib.Helpers
open PEqualNP.Outside.L_meta_136364.Lib.Helpers.Readers
theorem not_tailOK_and {N : ℕ} {F : (Fin N → Bool) → Bool} {gs : List Gate} {j : ℕ} {g : Gate}
    (hg : gs[j]? = some g) (hop : g.op = GateOp.and) : ¬ TailOK N F gs j := by
  rintro ⟨g0, hg0, h | ⟨h, _⟩⟩ <;>
  · rw [hg] at hg0
    cases hg0
    rw [hop] at h
    cases h
theorem vl_and_true {N : ℕ} (gs : List Gate) (hcl : CleanL N gs) (x : Fin N → Bool) (p l h : ℕ)
    (g : Gate) (hg : gs[p]? = some g) (hop : g.op = GateOp.and)
    (hin : g.inputs = [l, h] ∨ g.inputs = [h, l]) (hx : vl gs x h = true) :
    vl gs x (N + p) = vl gs x l := by
  rw [vl_gate gs hcl x p g hg, hop]
  rcases hin with hi | hi <;> rw [hi] <;> simp [GateOp.eval, hx]
theorem stmtXMove : StmtXMove := by
  intro N F gs o p p' l q h g g' hL hnc hpp hg hop hin hg' hop' hin' hbel
  have hcl := hL.hcl
  have hp's : p' < gs.length := (List.getElem?_eq_some_iff.1 hg').1
  have hl : l < N + p := (hcl p g hg).lt l (by rcases hin with hi | hi <;> simp [hi])
  have hh : h < N + p := (hcl p g hg).lt h (by rcases hin with hi | hi <;> simp [hi])
  have hq : q < N + p' := (hcl p' g' hg').lt q (by rcases hin' with hi | hi <;> simp [hi])
  have ho : o < N + gs.length := by
    by_contra hc
    obtain ⟨x, y, hxy⟩ := hnc
    apply hxy
    rw [← hL.hev x, ← hL.hev y, vl_beyond _ x o (by omega), vl_beyond _ y o (by omega)]
  have hcl1 := rdel_clean N p' q gs hcl hp's hq
  have hlen1 := rdel_length N p' q gs hp's
  have hp1 : p < (rdel N p' q gs).length := by omega
  have hg1 : (rdel N p' q gs)[p]? = some g := by rw [rdel_get_lt N p' q gs hp's p hpp, hg]
  have hcl2 := rdel_clean N p l (rdel N p' q gs) hcl1 hp1 hl
  have hlen2 := rdel_length N p l (rdel N p' q gs) hp1
  have ho2 : rd N p l (rd N p' q o) < N + (rdel N p l (rdel N p' q gs)).length := by
    unfold rd
    split_ifs <;> omega
  have hh2 : h < N + (rdel N p l (rdel N p' q gs)).length := by omega
  have hgood : ∀ x : Fin N → Bool, vl gs x h = true →
      vl (rdel N p l (rdel N p' q gs)) x (rd N p l (rd N p' q o)) = F x ∧
      vl (rdel N p l (rdel N p' q gs)) x h = true := by
    intro x hx
    have hx1 := vl_and_true gs hcl x p' q h g' hg' hop' hin' hx
    have hx2 : vl (rdel N p' q gs) x (N + p) = vl (rdel N p' q gs) x l := by
      rw [rdel_prefix N p' q gs hcl hp's hq x (N + p) (by omega),
        rdel_prefix N p' q gs hcl hp's hq x l (by omega)]
      exact vl_and_true gs hcl x p l h g hg hop hin hx
    refine ⟨?_, ?_⟩
    · rw [rdel_all N p l _ hcl1 hp1 hl x hx2, rdel_all N p' q gs hcl hp's hq x hx1, hL.hev x]
    · rw [rdel_prefix N p l _ hcl1 hp1 hl x h hh,
        rdel_prefix N p' q gs hcl hp's hq x h (by omega), hx]
  set gs2 := rdel N p l (rdel N p' q gs) with hgs2
  set o2 := rd N p l (rd N p' q o) with ho2def
  set new : List Gate := [⟨GateOp.not, [h]⟩, ⟨GateOp.or, [o2, N + gs2.length]⟩] with hnew
  have hget0 : (gs2 ++ new)[gs2.length]? = some ⟨GateOp.not, [h]⟩ := by simp [hnew]
  have hget1 : (gs2 ++ new)[gs2.length + 1]? = some ⟨GateOp.or, [o2, N + gs2.length]⟩ := by
    simp [hnew]
  have hclA : CleanL N (gs2 ++ new) := by
    intro j g0 hj
    by_cases hj2 : j < gs2.length
    · rw [List.getElem?_append_left hj2] at hj
      exact hcl2 j g0 hj
    · rw [List.getElem?_append_right (by omega)] at hj
      have hjl : j - gs2.length < 2 := by
        have := (List.getElem?_eq_some_iff.1 hj).1
        simpa [hnew] using this
      rcases (by omega : j - gs2.length = 0 ∨ j - gs2.length = 1) with e | e
      · rw [e] at hj
        simp [hnew] at hj
        subst hj
        exact Or.inl ⟨rfl, h, by omega, rfl⟩
      · rw [e] at hj
        simp [hnew] at hj
        subst hj
        exact Or.inr ⟨Or.inr rfl, o2, N + gs2.length, by omega, by omega, rfl⟩
  have hvtop : ∀ x : Fin N → Bool, vl (gs2 ++ new) x (N + (gs2.length + 1)) = F x := by
    intro x
    have h0 : vl (gs2 ++ new) x (N + gs2.length) = !vl gs2 x h := by
      rw [vl_gate _ hclA x _ _ hget0]
      simp [GateOp.eval, vl_append_lt gs2 new x h hh2]
    rw [vl_gate _ hclA x _ _ hget1]
    simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id,
      Bool.or_false]
    rw [h0, vl_append_lt gs2 new x o2 ho2]
    by_cases hx : vl gs x h = true
    · obtain ⟨e1, e2⟩ := hgood x hx
      rw [e1, e2]
      simp
    · have hF := hbel x (by simpa using hx)
      have e2 : vl gs2 x h = vl gs x h := by
        rw [hgs2, rdel_prefix N p l _ hcl1 hp1 hl x h hh,
          rdel_prefix N p' q gs hcl hp's hq x h (by omega)]
      rw [hF, e2]
      simp [hx]
  have hlenA : (gs2 ++ new).length = gs.length := by simp [hnew]; omega
  refine ⟨gs2 ++ new, N + (gs2.length + 1),
    least_of hL hclA hvtop (le_of_eq hlenA), ?_⟩
  intro t ht
  have hpt' : p' + t < gs.length := ht.lt_of_not hp's (not_tailOK_and hg' hop')
  have hF : ∀ x : Fin N → Bool, ¬ (vl gs x h = true) → F x = true :=
    fun x hx => hbel x (by simpa using hx)
  have ht1 : TailGE N F (rdel N p' q gs) t := by
    have := tailGE_rdel_app N F gs [] p' q t (fun x => vl gs x h = true) hcl hp's hq ht hpt'
      (fun x hx => vl_and_true gs hcl x p' q h g' hg' hop' hin' hx) hF
      (fun i hi => absurd hi (by simp))
    simpa using this
  have hS2 : ∀ x : Fin N → Bool, vl gs x h = true →
      vl (rdel N p' q gs) x (N + p) = vl (rdel N p' q gs) x l := by
    intro x hx
    rw [rdel_prefix N p' q gs hcl hp's hq x (N + p) (by omega),
      rdel_prefix N p' q gs hcl hp's hq x l (by omega)]
    exact vl_and_true gs hcl x p l h g hg hop hin hx
  have hlen2' : gs2.length = (rdel N p' q gs).length - 1 := by omega
  have := tailGE_rdel_app N F (rdel N p' q gs) new p l t (fun x => vl gs x h = true) hcl1 hp1 hl
    ht1 (by omega) hS2 hF (by
      intro i hi
      have hi2 : i < 2 := by simpa [hnew] using hi
      rw [← hlen2']
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · exact ⟨_, by simpa using hget0, Or.inl rfl⟩
      · refine ⟨_, hget1, Or.inr ⟨rfl, fun x hx => ?_⟩⟩
        rw [show N + (gs2.length + 1) = N + (gs2.length + 1) from rfl, hvtop x] at hx
        exact hx)
  simpa [hnew] using this
end Lib.EdgeFn
namespace Lib.EdgeFn
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136364.Lib.Helpers
open PEqualNP.Outside.L_meta_136364.Lib.Helpers.Readers
def andSwap (gs : List Gate) (ph : ℕ) {N : ℕ} (y : Fin N) : List Gate :=
  gs.set ph ⟨GateOp.not, [(y : ℕ)]⟩
theorem andSwap_length (gs : List Gate) (ph : ℕ) {N : ℕ} (y : Fin N) :
    (andSwap gs ph y).length = gs.length := by
  simp [andSwap]
theorem andSwap_get_ne (gs : List Gate) (ph : ℕ) {N : ℕ} (y : Fin N) (r : ℕ) (hr : r ≠ ph) :
    (andSwap gs ph y)[r]? = gs[r]? := by
  simp [andSwap, Ne.symm hr]
theorem andSwap_get_eq (gs : List Gate) (ph : ℕ) {N : ℕ} (y : Fin N) (hph : ph < gs.length) :
    (andSwap gs ph y)[ph]? = some ⟨GateOp.not, [(y : ℕ)]⟩ := by
  simp [andSwap, hph]
theorem andSwap_clean {N : ℕ} (gs : List Gate) (ph : ℕ) (y : Fin N) (hcl : CleanL N gs)
    (hph : ph < gs.length) : CleanL N (andSwap gs ph y) := by
  intro r g' hr'
  by_cases hrp : r = ph
  · subst hrp
    rw [andSwap_get_eq gs r y hph] at hr'
    cases hr'
    exact Or.inl ⟨rfl, y, by omega, rfl⟩
  · rw [andSwap_get_ne gs ph y r hrp] at hr'
    exact hcl r g' hr'
theorem andSwap_agree {N : ℕ} (gs : List Gate) (hcl : CleanL N gs) (p ph l : ℕ) (g : Gate)
    (y : Fin N) (hph : ph < gs.length) (hgp : gs[p]? = some g) (hop : g.op = GateOp.and)
    (hin : g.inputs = [l, N + ph] ∨ g.inputs = [N + ph, l]) (hlne : l ≠ N + ph)
    (hone : ∀ t, Reads gs t (N + ph) → t = p) (x : Fin N → Bool) (hlx : vl gs x l = false) :
    ∀ w, w ≠ N + ph → vl (andSwap gs ph y) x w = vl gs x w := by
  have hcl' := andSwap_clean gs ph y hcl hph
  have hlen := andSwap_length gs ph y
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw
    by_cases hwk : w < N
    · rw [vl_input _ x w hwk, vl_input gs x w hwk]
    · obtain ⟨r, rfl⟩ : ∃ r, w = N + r := ⟨w - N, by omega⟩
      have hrp : r ≠ ph := fun e => hw (by rw [e])
      cases hr : gs[r]? with
      | none =>
        have hl : gs.length ≤ r := List.getElem?_eq_none_iff.1 hr
        rw [vl_beyond _ x _ (by omega), vl_beyond gs x _ (by omega)]
      | some g' =>
        have hr' : (andSwap gs ph y)[r]? = some g' := by
          rw [andSwap_get_ne gs ph y r hrp]; exact hr
        rw [vl_gate _ hcl' x r g' hr', vl_gate gs hcl x r g' hr]
        by_cases hrp' : r = p
        · subst hrp'
          rw [hgp] at hr
          cases hr
          have hllt : l < N + r := (hcl r g hgp).lt l (by rcases hin with h | h <;> simp [h])
          have hl' : vl (andSwap gs ph y) x l = false := by rw [ih l hllt hlne]; exact hlx
          rw [hop]
          rcases hin with h | h <;> rw [h] <;> simp [GateOp.eval, hl', hlx]
        · congr 1
          apply List.map_congr_left
          intro a ha
          have hlt := (hcl r g' hr).lt a ha
          exact ih a hlt (fun e => hrp' (hone r ⟨g', hr, e ▸ ha⟩))
theorem andUpd_self {N : ℕ} (x : Fin N → Bool) (y : Fin N) (b : Bool) :
    Function.update x y b y = b := Function.update_self y b x
theorem and_core (n : ℕ) (F : (Fin (n + 1) → Bool) → Bool) (gs : List Gate) (o p ph l : ℕ)
    (g : Gate) (y : Fin (n + 1)) (L : Least (n + 1) F gs o) (b : Bool)
    (hnc : ∃ x x' : Fin (n + 1) → Bool,
      F (Function.update x y b) ≠ F (Function.update x' y b))
    (hgp : gs[p]? = some g) (hop : g.op = GateOp.and)
    (hin : g.inputs = [l, n + 1 + ph] ∨ g.inputs = [n + 1 + ph, l]) (hlne : l ≠ n + 1 + ph)
    (hph : ph < gs.length) (hone : ∀ t, Reads gs t (n + 1 + ph) → t = p)
    (ho2 : o ≠ n + 1 + ph)
    (hlx : ∀ x : Fin (n + 1) → Bool, x y = b → vl gs x l = false)
    (S : Finset ℕ) (hS : ∀ q ∈ S, RC n (andSwap gs ph y) y b q) :
    Drop F y b S.card gs.length := by
  have hcl' := andSwap_clean gs ph y L.hcl hph
  have hag : ∀ x : Fin (n + 1) → Bool,
      vl (andSwap gs ph y) (Function.update x y b) o = F (Function.update x y b) := by
    intro x
    rw [andSwap_agree gs L.hcl p ph l g y hph hgp hop hin hlne hone _
      (hlx _ (andUpd_self x y b)) o ho2, L.hev]
  have hnc' : ∃ x x' : Fin (n + 1) → Bool,
      vl (andSwap gs ph y) (Function.update x y b) o
        ≠ vl (andSwap gs ph y) (Function.update x' y b) o := by
    obtain ⟨x, x', h⟩ := hnc
    exact ⟨x, x', by rw [hag, hag]; exact h⟩
  obtain ⟨s', hs', hc⟩ := save n (fun x => vl (andSwap gs ph y) x o) (andSwap gs ph y) o hcl'
    (fun _ => rfl) y b hnc' S hS
  refine ⟨s', by rw [andSwap_length] at hs'; exact hs', ?_⟩
  have e : (fun x : Fin (n + 1) → Bool => F (Function.update x y b))
      = fun x => (fun x => vl (andSwap gs ph y) x o) (Function.update x y b) := by
    funext x
    exact (hag x).symm
  rw [e]
  exact hc
theorem stmtAnd : StmtAnd := by
  intro n F gs o p ph l g y L hnc _hdep hgp hop hin hlit hph hone ho1 ho2
  have hfnc : ∃ x x' : Fin (n + 1) → Bool, F x ≠ F x' := by
    obtain ⟨x, x', h⟩ := hnc false
    exact ⟨_, _, h⟩
  have hlmem : l ∈ g.inputs := by rcases hin with h | h <;> simp [h]
  have hhmem : n + 1 + ph ∈ g.inputs := by rcases hin with h | h <;> simp [h]
  have hp : p < gs.length := (List.getElem?_eq_some_iff.1 hgp).1
  have hphp : n + 1 + ph < n + 1 + p := (L.hcl p g hgp).lt _ hhmem
  have hllt : l < n + 1 + p := (L.hcl p g hgp).lt _ hlmem
  have hlne : l ≠ n + 1 + ph := by
    intro e
    apply L.no_alias hfnc p hp (n + 1 + ph) hphp
    intro u
    rw [vl_gate gs L.hcl u p g hgp, hop]
    rcases hin with h | h <;> rw [h, ← e] <;> simp [GateOp.eval]
  have hcl' := andSwap_clean gs ph y L.hcl hph
  have hgp' : (andSwap gs ph y)[p]? = some g := by
    rw [andSwap_get_ne gs ph y p (by omega)]; exact hgp
  obtain ⟨S, hpS, hSr⟩ := L.live hfnc p hp ho1
  have hSr' : Reads (andSwap gs ph y) S (n + 1 + p) := by
    obtain ⟨g', hg', hm⟩ := hSr
    exact ⟨g', by rw [andSwap_get_ne gs ph y S (by omega)]; exact hg', hm⟩
  have hphR : Reads (andSwap gs ph y) ph y := ⟨_, andSwap_get_eq gs ph y hph, by simp⟩
  have hpR : Reads (andSwap gs ph y) p l := ⟨g, hgp', hlmem⟩
  refine ⟨fun hly => ?_, fun hly => ?_⟩
  ·
    subst hly
    have hlx : ∀ x : Fin (n + 1) → Bool, x y = false → vl gs x y = false := by
      intro x hx
      rw [vl_input gs x y y.isLt]
      exact hx
    have hcp : IsC n (andSwap gs ph y) y false (n + 1 + p) :=
      isC_reader hcl' y p g hgp' hlmem false (Or.inr (by simp [fixBit, hop]))
    have h3 := and_core n F gs o p ph y g y L false (hnc false) hgp hop hin hlne hph hone ho2 hlx
      {ph, p, S} (by
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl
        · exact rc_input false hphR
        · exact rc_input false hpR
        · exact rc_of_reads hSr' hcp)
    rwa [Finset.card_eq_three.2 ⟨ph, p, S, by omega, by omega, by omega, rfl⟩] at h3
  ·
    rcases hlit with e | ⟨pn, rfl, hpn⟩
    · exact absurd e hly
    have hpnp : pn < p := by omega
    have hpnph : pn ≠ ph := fun e => hlne (by rw [e])
    have hpn' : (andSwap gs ph y)[pn]? = some ⟨GateOp.not, [(y : ℕ)]⟩ := by
      rw [andSwap_get_ne gs ph y pn hpnph]; exact hpn
    have hlx : ∀ x : Fin (n + 1) → Bool, x y = true → vl gs x (n + 1 + pn) = false := by
      intro x hx
      rw [vl_not gs L.hcl x pn _ hpn (y : ℕ) rfl rfl, vl_input gs x y y.isLt]
      simp [hx]
    have hpnR : Reads (andSwap gs ph y) pn y := ⟨_, hpn', by simp⟩
    obtain ⟨c, hc⟩ := isC_reader hcl' y pn _ hpn' (by simp) true (Or.inl rfl)
    have hc0 : c = false := by
      have h1 := st_val_const n _ hcl' y true _ c hc (fun _ => false)
      rw [vl_not _ hcl' _ pn _ hpn' (y : ℕ) rfl rfl, vl_input _ _ y y.isLt] at h1
      simp [ins] at h1
      exact h1
    subst hc0
    have hcp : IsC n (andSwap gs ph y) y true (n + 1 + p) :=
      const_read n _ hcl' y true p g hgp' (n + 1 + pn) hlmem (by simp [hc, fixBit, hop])
    have h4 := and_core n F gs o p ph (n + 1 + pn) g y L true (hnc true) hgp hop hin hlne hph
      hone ho2 hlx {ph, pn, p, S} (by
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact rc_input true hphR
        · exact rc_input true hpnR
        · exact rc_of_reads hpR ⟨false, hc⟩
        · exact rc_of_reads hSr' hcp)
    have hcard : ({ph, pn, p, S} : Finset ℕ).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_eq_three.2 ⟨pn, p, S, by omega, by omega, by omega, rfl⟩]
    rwa [hcard] at h4
end Lib.EdgeFn
namespace Lib.EdgeFn
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136364.Lib.Helpers
open PEqualNP.Outside.L_meta_136364.Lib.Helpers.Readers
theorem vl_dfree {N : ℕ} {D : Finset (Fin N)} {gs : List Gate} {h : ℕ} (hD : DFree D gs h)
    (u u' : Fin N → Bool) (hu : ∀ i, i ∉ D → u i = u' i) : vl gs u h = vl gs u' h := by
  unfold vl
  exact (agree_wiresFrom u u' gs _ _ _ (agree_inputs _ _)).2.2 h (fun i hi =>
    hu i (fun hiD => hD i hiD hi))
theorem out_ne_lit {N : ℕ} {F : (Fin N → Bool) → Bool} {gs : List Gate} {o : ℕ}
    (hcl : CleanL N gs) (hev : ∀ x : Fin N → Bool, vl gs x o = F x) (y : Fin N)
    (hnc : ∀ b : Bool, ∃ x x' : Fin N → Bool,
      F (Function.update x y b) ≠ F (Function.update x' y b))
    (l : ℕ) (hl : IsLit N gs y l) : o ≠ l := by
  intro e
  subst e
  obtain ⟨x, x', hne⟩ := hnc false
  apply hne
  rw [← hev, ← hev]
  rcases hl with e | ⟨pn, e, hpn⟩
  · rw [e, vl_input _ _ _ y.isLt, vl_input _ _ _ y.isLt]
    simp
  · rw [e, vl_not gs hcl _ pn _ hpn (y : ℕ) rfl rfl, vl_not gs hcl _ pn _ hpn (y : ℕ) rfl rfl,
      vl_input _ _ _ y.isLt, vl_input _ _ _ y.isLt]
    simp
theorem win_core {N : ℕ} {F : (Fin N → Bool) → Bool} {D : Finset (Fin N)} {gs : List Gate}
    {o p : ℕ} {g : Gate} {y : Fin N} {l h : ℕ} (H : DeepHyp F D) (hcl : CleanL N gs)
    (hev : ∀ x : Fin N → Bool, vl gs x o = F x) (hO : OneReader D gs)
    (hF : Front D gs p g y l h) : ∀ x : Fin N → Bool, vl gs x h = fixBit g → F x = true := by
  obtain ⟨hp, hop, hin, hy, hl, hD⟩ := hF
  intro x hx
  cases hFx : F x with
  | true => rfl
  | false =>
  exfalso
  have hz : F (zeroOn D x) = false := by
    cases e : F (zeroOn D x) with
    | false => rfl
    | true => rw [H.mono x e] at hFx; cases hFx
  obtain ⟨x', hx'D, _, hF0, hF1⟩ := H.win y hy x hz
  have hagr : ∀ i, i ∉ D → x i = Function.update x' y true i := by
    intro i hi
    have hiy : i ≠ y := fun e => hi (e ▸ hy)
    rw [Function.update_of_ne hiy, hx'D i hi]
  have hagr' : ∀ i, i ∉ D → x i = x' i := fun i hi => (hx'D i hi).symm
  have hlmem : l ∈ g.inputs := by rcases hin with e | e <;> simp [e]
  have hhmem : h ∈ g.inputs := by rcases hin with e | e <;> simp [e]
  have hc1 : vl gs x' (N + p) = fixBit g :=
    vl_abs gs hcl x' p g hp hop h hhmem (by rw [← vl_dfree hD x x' hagr']; exact hx)
  have hc2 : vl gs (Function.update x' y true) (N + p) = fixBit g :=
    vl_abs gs hcl _ p g hp hop h hhmem (by rw [← vl_dfree hD x _ hagr]; exact hx)
  have hol : o ≠ l := out_ne_lit hcl hev y (H.nc y hy) l hl
  have hoy : o ≠ (y : ℕ) := out_ne_lit hcl hev y (H.nc y hy) y (Or.inl rfl)
  have key := agree_B gs hcl x' (Function.update x' y true) (fun j => j = (y : ℕ) ∨ j = l)
    (o + 1)
    (by
      intro j hj hB
      rw [vl_input _ _ _ hj, vl_input _ _ _ hj]
      have hne : (⟨j, hj⟩ : Fin N) ≠ y := fun e => hB (Or.inl (by rw [← e]))
      rw [Function.update_of_ne hne])
    (by
      intro q g' hq _ hBq hBa _
      obtain ⟨a, ha, hBa⟩ := hBa
      have hreads : Reads gs q a := ⟨g', hq, ha⟩
      have hqp : q = p := by
        rcases hl with el | ⟨pn, el, hpn⟩
        · have hay : a = (y : ℕ) := by
            rcases hBa with e | e
            · exact e
            · rw [e, el]
          exact hO.1 y hy q p (hay ▸ hreads) ⟨g, hp, el ▸ hlmem⟩
        · rcases hBa with e | e
          · exfalso
            have hq' := hO.1 y hy q pn (e ▸ hreads) ⟨_, hpn, by simp⟩
            apply hBq
            right
            rw [el, hq']
          · exact hO.2 y hy pn hpn q p (by rw [← el, ← e]; exact hreads)
              ⟨g, hp, el ▸ hlmem⟩
      rw [hqp, hc1, hc2])
    o (by omega) (by rintro (e | e) <;> contradiction)
  rw [hev, hev, hF0, hF1] at key
  cases key
theorem stmtWin : StmtWin := by
  intro n F D gs o p g y l h H L hO hF
  have core := win_core H L.hcl L.hev hO hF
  refine ⟨fun e x hx => core x (by simp [fixBit, e, hx]),
    fun e => ⟨fun x hx => core x (by simp [fixBit, e, hx]), ?_⟩⟩
  by_contra hge
  have hlt : h < n + 1 := by omega
  have h0 := core (fun _ => false) (by rw [vl_input _ _ _ hlt]; simp [fixBit, e])
  rw [H.zero] at h0
  cases h0
end Lib.EdgeFn
namespace Lib.EdgeFn
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136364.Lib.Helpers
open PEqualNP.Outside.L_meta_136364.Lib.Helpers.Readers
theorem vl_update_of_not_supp {N : ℕ} (gs : List Gate) (h : ℕ) (y : Fin N)
    (hy : y ∉ (suppsFrom gs (inputSupps N)).getD h ∅) (x : Fin N → Bool) (b : Bool) :
    vl gs (Function.update x y b) h = vl gs x h := by
  have A := agree_wiresFrom (Function.update x y b) x gs _ _ _
    (agree_inputs (Function.update x y b) x)
  refine A.2.2 h ?_
  intro i hi
  have hiy : i ≠ y := fun e => hy (e ▸ hi)
  exact Function.update_of_ne hiy b x
theorem stmtTwo : StmtExch → StmtWin → StmtTwo := by
  intro hEx hWin n F D gs o p g y l h hD L hOne hF hand hsec
  obtain ⟨hgp, _, hin, hyD, hlit, hfree⟩ := hF
  have hcl := L.hcl
  have hnc : ∃ x x' : Fin (n + 1) → Bool, F x ≠ F x' := by
    obtain ⟨x, x', hx⟩ := hD.nc y hyD false
    exact ⟨_, _, hx⟩
  obtain ⟨-, hW⟩ := hWin n F D gs o p g y l h hD L hOne ⟨hgp, Or.inl hand, hin, hyD, hlit, hfree⟩
  obtain ⟨hcov, hhN⟩ := hW hand
  have hT : ∀ T : Finset ℕ, (∀ t ∈ T, Reads gs t h ∨ ∃ (r : ℕ) (g : Gate), gs[r]? = some g ∧
      (g.op = GateOp.or ∨ g.op = GateOp.not) ∧ Reads gs r h ∧ Reads gs t (n + 1 + r)) →
      T.card ≤ 2 := by
    intro T hTm
    obtain ⟨gs', o', hc', he', hlen⟩ := hEx (n + 1) F gs o h T hcl L.hev hnc hcov hTm
    have := L.hmin gs' o' hc' he'
    omega
  have hpread : Reads gs p h := ⟨g, hgp, by rcases hin with e | e <;> rw [e] <;> simp⟩
  obtain ⟨r, hrp, hrr⟩ := hsec
  have hall : ∀ t, Reads gs t h → t = p ∨ t = r := by
    intro t ht
    by_contra hne
    push_neg at hne
    have := hT {p, r, t} (by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact Or.inl hpread
      · exact Or.inl hrr
      · exact Or.inl ht)
    rw [Finset.card_insert_of_notMem (by simp [hrp.symm, hne.1.symm]),
      Finset.card_insert_of_notMem (by simp [hne.2.symm]), Finset.card_singleton] at this
    omega
  obtain ⟨gr, hgr, hhr⟩ := hrr
  have hrlen : r < gs.length := (List.getElem?_eq_some_iff.1 hgr).1
  have hhlt : h < n + 1 + r := reads_lt hcl ⟨gr, hgr, hhr⟩
  rcases hcl r gr hgr with ⟨hnot, j, _, hjin⟩ | ⟨hop, j, k, _, _, hjk⟩
  ·
    exfalso
    have hj : j = h := by rw [hjin] at hhr; simp at hhr; exact hhr.symm
    rw [hj] at hjin
    by_cases ho : o = n + 1 + r
    ·
      have h0 : F (zeroOn D (fun _ => false)) = false := by
        have : zeroOn D (fun _ : Fin (n + 1) => false) = fun _ => false := by
          funext i; simp [zeroOn]
        rw [this]; exact hD.zero
      obtain ⟨x', _, hx'y, hFx', hFx''⟩ := hD.win y hyD _ h0
      have e1 := L.hev x'
      have e2 := L.hev (Function.update x' y true)
      rw [ho, vl_not gs hcl _ r gr hgr h hnot hjin] at e1 e2
      rw [vl_update_of_not_supp gs h y (hfree y hyD) x' true] at e2
      have : F x' = F (Function.update x' y true) := by rw [← e1, ← e2]
      rw [this, hFx''] at hFx'
      exact Bool.noConfusion hFx'
    · obtain ⟨t, hrt, htr⟩ := L.live hnc r hrlen ho
      have htp : t ≠ p := by
        rintro rfl
        obtain ⟨g2, hg2, hmem⟩ := htr
        have := gate_eq hgp hg2 rfl
        subst this
        have hm : n + 1 + r = l ∨ n + 1 + r = h := by
          rcases hin with e | e <;> rw [e] at hmem <;> simp at hmem <;> omega
        rcases hm with e | e
        · rcases hlit with e' | ⟨pn, e', hpn⟩
          · have := y.isLt; omega
          · have hrpn : r = pn := by omega
            subst hrpn
            have := gate_eq hgr hpn rfl
            rw [this] at hjin
            simp at hjin
            have := y.isLt; omega
        · omega
      have := hT {p, r, t} (by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · exact Or.inl hpread
        · exact Or.inl ⟨gr, hgr, hhr⟩
        · exact Or.inr ⟨r, gr, hgr, Or.inr hnot, ⟨gr, hgr, hhr⟩, htr⟩)
      rw [Finset.card_insert_of_notMem (by simp [hrp.symm, htp.symm]),
        Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton] at this
      omega
  · rcases hop with hop | hop
    ·
      refine ⟨r, gr, (if j = h then k else j), hrp, hgr, hop, ?_, hall⟩
      rw [hjk] at hhr ⊢
      by_cases hjh : j = h
      · subst hjh; right; simp
      · left
        simp at hhr ⊢
        omega
    ·
      exfalso
      by_cases ho : o = n + 1 + r
      ·
        apply hnc.elim
        intro x hx
        obtain ⟨x', hxx'⟩ := hx
        have key : ∀ z : Fin (n + 1) → Bool, F z = true := by
          intro z
          cases hz : vl gs z h
          · exact hcov z hz
          · rw [← L.hev z, ho, vl_gate gs hcl z r gr hgr, hop, hjk]
            rw [hjk] at hhr
            simp at hhr
            rcases hhr with e | e <;> subst e <;> simp [GateOp.eval, hz]
        exact hxx' (by rw [key x, key x'])
      · obtain ⟨t, hrt, htr⟩ := L.live hnc r hrlen ho
        have htp : t ≠ p := by
          rintro rfl
          obtain ⟨g2, hg2, hmem⟩ := htr
          have := gate_eq hgp hg2 rfl
          subst this
          have hm : n + 1 + r = l ∨ n + 1 + r = h := by
            rcases hin with e | e <;> rw [e] at hmem <;> simp at hmem <;> omega
          rcases hm with e | e
          · rcases hlit with e' | ⟨pn, e', hpn⟩
            · have := y.isLt; omega
            · have hrpn : r = pn := by omega
              subst hrpn
              have := gate_eq hgr hpn rfl
              rw [this] at hop
              exact GateOp.noConfusion hop
          · omega
        have := hT {p, r, t} (by
          intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl
          · exact Or.inl hpread
          · exact Or.inl ⟨gr, hgr, hhr⟩
          · exact Or.inr ⟨r, gr, hgr, Or.inl hop, ⟨gr, hgr, hhr⟩, htr⟩)
        rw [Finset.card_insert_of_notMem (by simp [hrp.symm, htp.symm]),
          Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton] at this
        omega
end Lib.EdgeFn
namespace Lib.EdgeFn
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136364.Lib.Helpers
open PEqualNP.Outside.L_meta_136364.Lib.Helpers.Readers
theorem front_suppsFrom_prefix {m : ℕ} (gs : List Gate) :
    ∀ L : List (Finset (Fin m)), ∃ T, suppsFrom gs L = L ++ T := by
  induction gs with
  | nil => intro L; exact ⟨[], by simp [suppsFrom]⟩
  | cons g gs ih =>
    intro L
    obtain ⟨T, hT⟩ := ih (L ++ [gateSupp L g])
    exact ⟨[gateSupp L g] ++ T, by
      show suppsFrom gs (L ++ [gateSupp L g]) = _
      rw [hT, List.append_assoc]⟩
theorem front_supp_input {m : ℕ} (gs : List Gate) (i : ℕ) (hi : i < m) :
    (suppsFrom gs (inputSupps m)).getD i ∅ = {(⟨i, hi⟩ : Fin m)} := by
  obtain ⟨T, hT⟩ := front_suppsFrom_prefix gs (inputSupps m)
  rw [hT, List.getD_append _ _ _ _ (by simp [inputSupps]; exact hi)]
  simp [inputSupps, hi]
theorem front_supp_beyond {m : ℕ} (gs : List Gate) (w : ℕ) (hw : m + gs.length ≤ w) :
    (suppsFrom gs (inputSupps m)).getD w ∅ = ∅ :=
  List.getD_eq_default _ _ (by rw [length_suppsFrom]; simp [inputSupps]; omega)
theorem front_supp_gate {m : ℕ} (gs : List Gate) (hcl : CleanL m gs) (p : ℕ) (g : Gate)
    (hp : gs[p]? = some g) (i : Fin m) :
    i ∈ (suppsFrom gs (inputSupps m)).getD (m + p) ∅ ↔
      ∃ a ∈ g.inputs, i ∈ (suppsFrom gs (inputSupps m)).getD a ∅ := by
  have hlt := (hcl p g hp).lt
  obtain ⟨pre, post, rfl, rfl⟩ := split_at gs p g hp
  set L0 := suppsFrom pre (inputSupps m) with hL0
  have hl0 : L0.length = m + pre.length := by rw [hL0, length_suppsFrom]; simp [inputSupps]
  have e : suppsFrom (pre ++ g :: post) (inputSupps m)
      = suppsFrom post (L0 ++ [gateSupp L0 g]) := by
    rw [suppsFrom_append]; rfl
  obtain ⟨T, hT⟩ := front_suppsFrom_prefix post (L0 ++ [gateSupp L0 g])
  have full : ∀ j, j < m + pre.length →
      (suppsFrom (pre ++ g :: post) (inputSupps m)).getD j ∅ = L0.getD j ∅ := by
    intro j hj
    rw [e, hT, List.getD_append _ _ _ _ (by simp [hl0]; omega), getD_snoc_ne _ _ _ _ (by omega)]
  have top : (suppsFrom (pre ++ g :: post) (inputSupps m)).getD (m + pre.length) ∅
      = gateSupp L0 g := by
    rw [e, hT, List.getD_append _ _ _ _ (by simp [hl0]), ← hl0, getD_snoc_eq]
  rw [top, mem_gateSupp]
  constructor
  · rintro ⟨a, ha, hia⟩
    exact ⟨a, ha, by rw [full a (hlt a ha)]; exact hia⟩
  · rintro ⟨a, ha, hia⟩
    exact ⟨a, ha, by rw [← full a (hlt a ha)]; exact hia⟩
section S7
variable {n : ℕ} {F : (Fin (n + 1) → Bool) → Bool} {D : Finset (Fin (n + 1))} {gs : List Gate}
  {o : ℕ}
theorem front_nlit (DH : DeepHyp F D) {y : Fin (n + 1)} (hy : y ∈ D) (c : Bool) :
    ¬ ∀ u, F u = xor (u y) c := by
  intro h
  obtain ⟨x, x', hx⟩ := DH.nc y hy false
  apply hx
  rw [h, h]
  simp
theorem front_fnc (DH : DeepHyp F D) {y : Fin (n + 1)} (hy : y ∈ D) :
    ∃ x x' : Fin (n + 1) → Bool, F x ≠ F x' := by
  obtain ⟨x, x', hx⟩ := DH.nc y hy false
  exact ⟨_, _, hx⟩
theorem front_dep (DH : DeepHyp F D) (L : Least (n + 1) F gs o) {y : Fin (n + 1)} (hy : y ∈ D) :
    y ∈ (suppsFrom gs (inputSupps (n + 1))).getD o ∅ := by
  have hz : zeroOn D (fun _ : Fin (n + 1) => false) = fun _ => false := by
    funext i; simp [zeroOn]
  obtain ⟨x', -, -, hF0, hF1⟩ := DH.win y hy (fun _ => false) (by rw [hz]; exact DH.zero)
  by_contra hno
  have hag := (agree_wiresFrom (Function.update x' y true) x' gs _ _ _
    (agree_inputs _ _)).2.2 o (by
      intro k hk
      have : k ≠ y := fun e => hno (e ▸ hk)
      simp [Function.update_of_ne this])
  have e : F (Function.update x' y true) = F x' := by
    rw [← L.hev, ← L.hev]
    exact hag
  rw [hF0, hF1] at e
  cases e
theorem front_dlit (L : Least (n + 1) F gs o) (hfnc : ∃ x x' : Fin (n + 1) → Bool, F x ≠ F x')
    (p0 : ℕ) (hmin : ∀ r < p0, ∀ g, gs[r]? = some g → (g.op = GateOp.and ∨ g.op = GateOp.or) →
      ∀ i ∈ D, i ∉ (suppsFrom gs (inputSupps (n + 1))).getD (n + 1 + r) ∅) :
    ∀ w, w < n + 1 + p0 → (∃ i ∈ D, i ∈ (suppsFrom gs (inputSupps (n + 1))).getD w ∅) →
      ∃ y ∈ D, ∃ c : Bool, (∀ u, vl gs u w = xor (u y) c) ∧
        (w = y ∨ ∃ pn, pn < p0 ∧ w = n + 1 + pn ∧ gs[pn]? = some ⟨GateOp.not, [(y : ℕ)]⟩) := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    rintro hw ⟨i, hi, his⟩
    by_cases hwn : w < n + 1
    · rw [front_supp_input gs w hwn, Finset.mem_singleton] at his
      subst his
      exact ⟨⟨w, hwn⟩, hi, false, fun u => by rw [vl_input gs u w hwn]; simp, Or.inl rfl⟩
    · obtain ⟨r, rfl⟩ : ∃ r, w = n + 1 + r := ⟨w - (n + 1), by omega⟩
      cases hg : gs[r]? with
      | none =>
        have hlen : gs.length ≤ r := List.getElem?_eq_none_iff.1 hg
        rw [front_supp_beyond gs _ (by omega)] at his
        simp at his
      | some g =>
        have hrl : r < gs.length := (List.getElem?_eq_some_iff.1 hg).1
        rcases L.hcl r g hg with ⟨hop, j, hj, hin⟩ | ⟨hop, _⟩
        · obtain ⟨a, ha, hia⟩ := (front_supp_gate gs L.hcl r g hg i).1 his
          rw [hin, List.mem_singleton] at ha
          subst ha
          obtain ⟨y, hy, c, hv, hs⟩ := ih a (by omega) (by omega) ⟨i, hi, hia⟩
          rcases hs with e | ⟨pn, hpn, e, hgpn⟩
          · have hge : g = ⟨GateOp.not, [(y : ℕ)]⟩ := by
              cases g
              simp only at hop hin
              rw [hop, hin, e]
            refine ⟨y, hy, !c, fun u => ?_, Or.inr ⟨r, by omega, rfl, by rw [← hge]; exact hg⟩⟩
            rw [vl_not gs L.hcl u r g hg a hop hin, hv]
            cases u y <;> cases c <;> rfl
          · exfalso
            have hpl : pn < gs.length := (List.getElem?_eq_some_iff.1 hgpn).1
            refine L.no_alias hfnc r hrl y (by have := y.isLt; omega) (fun u => ?_)
            rw [vl_not gs L.hcl u r g hg a hop hin, e,
              vl_not gs L.hcl u pn _ hgpn (y : ℕ) rfl rfl, vl_input gs u y y.isLt]
            simp
        · exact absurd his (hmin r (by omega) g hg hop i hi)
theorem front_out (DH : DeepHyp F D) (L : Least (n + 1) F gs o) (p : ℕ) (g : Gate)
    (hg : gs[p]? = some g) (hop : g.op = GateOp.and ∨ g.op = GateOp.or) (l : ℕ)
    (hl : l ∈ g.inputs) {y : Fin (n + 1)} (hy : y ∈ D) (c : Bool)
    (hv : ∀ u, vl gs u l = xor (u y) c) : o ≠ n + 1 + p := by
  intro e
  obtain ⟨x, x', hx⟩ := DH.nc y hy (xor (fixBit g) c)
  have hc : ∀ z : Fin (n + 1) → Bool, F (Function.update z y (xor (fixBit g) c)) = fixBit g := by
    intro z
    rw [← L.hev, e]
    refine vl_abs gs L.hcl _ p g hg hop l hl ?_
    rw [hv]
    simp
  exact hx (by rw [hc, hc])
theorem front_two (DH : DeepHyp F D) (L : Least (n + 1) F gs o) (OR : OneReader D gs) (p : ℕ)
    (g : Gate) (hg : gs[p]? = some g) (hop : g.op = GateOp.and ∨ g.op = GateOp.or) (j k : ℕ)
    (hin : g.inputs = [j, k]) (hj : j < n + 1 + p) (hk : k < n + 1 + p)
    (yj : Fin (n + 1)) (hyj : yj ∈ D) (cj : Bool) (hvj : ∀ u, vl gs u j = xor (u yj) cj)
    (hsj : j = yj ∨ ∃ pn, pn < p ∧ j = n + 1 + pn ∧ gs[pn]? = some ⟨GateOp.not, [(yj : ℕ)]⟩)
    (yk : Fin (n + 1)) (hyk : yk ∈ D) (ck : Bool) (hvk : ∀ u, vl gs u k = xor (u yk) ck)
    (hsk : k = yk ∨ ∃ pn, pn < p ∧ k = n + 1 + pn ∧ gs[pn]? = some ⟨GateOp.not, [(yk : ℕ)]⟩) :
    False := by
  have hfnc := front_fnc DH hyj
  have htl : p < gs.length := (List.getElem?_eq_some_iff.1 hg).1
  have hRj : Reads gs p j := ⟨g, hg, by rw [hin]; simp⟩
  have hRk : Reads gs p k := ⟨g, hg, by rw [hin]; simp⟩
  have hopnd : ∀ (w : ℕ) (v : Fin (n + 1)), v ∈ D → Reads gs p w →
      (w = v ∨ ∃ pn, pn < p ∧ w = n + 1 + pn ∧ gs[pn]? = some ⟨GateOp.not, [(v : ℕ)]⟩) →
      ∀ p' a, (a = (v : ℕ) ∨ a = w) → Reads gs p' a → n + 1 + p' ≠ w → p' = p := by
    intro w v hv hw hs p' a ha hr hne
    rcases hs with e | ⟨r, _, er, hg'⟩
    · have ha' : a = v := by
        rcases ha with ha | ha
        · exact ha
        · rw [ha, e]
      rw [ha'] at hr
      exact OR.1 v hv p' p hr (by rw [← e]; exact hw)
    · have hrv : Reads gs r v := ⟨_, hg', by simp⟩
      rcases ha with ha | ha
      · rw [ha] at hr
        have := OR.1 v hv p' r hr hrv
        exact (hne (by rw [this, er])).elim
      · rw [ha, er] at hr
        rw [er] at hw
        exact OR.2 v hv r hg' p' p hr hw
  have hvjk : yj ≠ yk := by
    intro e
    have hjk : j ≠ k := by
      intro e'
      subst e'
      exact L.no_alias hfnc p htl j hj (fun u => by
        rw [vl_gate gs L.hcl u p g hg, hin]
        rcases hop with h | h <;> rw [h] <;> simp [GateOp.eval])
    rcases hsj with ej | ⟨r1, hr1, ej, hg1⟩ <;> rcases hsk with ek | ⟨r2, hr2, ek, hg2⟩
    · exact hjk (by rw [ej, ek, e])
    · have := OR.1 yj hyj p r2 (by rw [← ej]; exact hRj) ⟨_, hg2, by rw [← e]; simp⟩
      omega
    · have := OR.1 yk hyk p r1 (by rw [← ek]; exact hRk) ⟨_, hg1, by rw [e]; simp⟩
      omega
    · have := OR.1 yj hyj r1 r2 ⟨_, hg1, by simp⟩ ⟨_, hg2, by rw [← e]; simp⟩
      exact hjk (by rw [ej, ek, this])
  have KC : ∀ u u' : Fin (n + 1) → Bool, (∀ i, i ≠ yj → i ≠ yk → u i = u' i) →
      vl gs u (n + 1 + p) = vl gs u' (n + 1 + p) → F u = F u' := by
    intro u u' hagr hgv
    rw [← L.hev, ← L.hev]
    refine agree_B gs L.hcl u u' (fun a => a = (yj : ℕ) ∨ a = (yk : ℕ) ∨ a = j ∨ a = k) (o + 1)
      ?_ ?_ o (by omega) ?_
    · intro a ha hBa
      have hBa' : ¬ (a = (yj : ℕ) ∨ a = (yk : ℕ) ∨ a = j ∨ a = k) := hBa
      rw [vl_input gs u a ha, vl_input gs u' a ha]
      apply hagr
      · intro e
        exact hBa' (Or.inl (congrArg Fin.val e))
      · intro e
        exact hBa' (Or.inr (Or.inl (congrArg Fin.val e)))
    · intro p' g' hp' _ hB' hr _
      have hB'' : ¬ (n + 1 + p' = (yj : ℕ) ∨ n + 1 + p' = (yk : ℕ) ∨ n + 1 + p' = j ∨
          n + 1 + p' = k) := hB'
      obtain ⟨a, ha, hBa⟩ := hr
      have hBa' : a = (yj : ℕ) ∨ a = (yk : ℕ) ∨ a = j ∨ a = k := hBa
      have hR : Reads gs p' a := ⟨g', hp', ha⟩
      have hpt : p' = p := by
        rcases hBa' with e | e | e | e
        · exact hopnd j yj hyj hRj hsj p' a (Or.inl e) hR
            (fun e' => hB'' (Or.inr (Or.inr (Or.inl e'))))
        · exact hopnd k yk hyk hRk hsk p' a (Or.inl e) hR
            (fun e' => hB'' (Or.inr (Or.inr (Or.inr e'))))
        · exact hopnd j yj hyj hRj hsj p' a (Or.inr e) hR
            (fun e' => hB'' (Or.inr (Or.inr (Or.inl e'))))
        · exact hopnd k yk hyk hRk hsk p' a (Or.inr e) hR
            (fun e' => hB'' (Or.inr (Or.inr (Or.inr e'))))
      rw [hpt]
      exact hgv
    · intro hB
      have hB' : o = (yj : ℕ) ∨ o = (yk : ℕ) ∨ o = j ∨ o = k := hB
      rcases hB' with e | e | e | e
      · exact front_nlit DH hyj false (fun x => by
          rw [← L.hev, e, vl_input gs x yj yj.isLt]; simp)
      · exact front_nlit DH hyk false (fun x => by
          rw [← L.hev, e, vl_input gs x yk yk.isLt]; simp)
      · exact front_nlit DH hyj cj (fun x => by rw [← L.hev, e, hvj])
      · exact front_nlit DH hyk ck (fun x => by rw [← L.hev, e, hvk])
  have hag : ∀ (x : Fin (n + 1) → Bool) (a b a' b' : Bool), ∀ i, i ≠ yj → i ≠ yk →
      set2 x yj a yk b i = set2 x yj a' yk b' i := by
    intro x a b a' b' i e1 e2
    rw [set2_o x yj yk a b i e1 e2, set2_o x yj yk a' b' i e1 e2]
  have hval : ∀ (x : Fin (n + 1) → Bool) (a b : Bool),
      vl gs (set2 x yj a yk b) (n + 1 + p) = g.op.eval [xor a cj, xor b ck] := by
    intro x a b
    rw [vl_gate gs L.hcl _ p g hg, hin]
    simp only [List.map_cons, List.map_nil]
    rw [hvj, hvk, set2_p x hvjk, set2_q x]
  apply DH.nf yj hyj yk hyk hvjk
  rcases hop with hop | hop
  · refine ⟨!cj, !ck, fun x => ⟨KC _ _ (hag x _ _ _ _) ?_, KC _ _ (hag x _ _ _ _) ?_⟩⟩ <;>
      rw [hval, hval, hop] <;> cases cj <;> cases ck <;> rfl
  · refine ⟨cj, ck, fun x => ⟨KC _ _ (hag x _ _ _ _) ?_, KC _ _ (hag x _ _ _ _) ?_⟩⟩ <;>
      rw [hval, hval, hop] <;> cases cj <;> cases ck <;> rfl
end S7
theorem stmtFront : StmtFront := by
  intro n F D gs o DH hD L OR
  classical
  obtain ⟨y0, hy0⟩ := hD
  have hfnc := front_fnc DH hy0
  by_cases hex : ∃ p g, gs[p]? = some g ∧ (g.op = GateOp.and ∨ g.op = GateOp.or) ∧
      ∃ i ∈ D, i ∈ (suppsFrom gs (inputSupps (n + 1))).getD (n + 1 + p) ∅
  · obtain ⟨g, hg, hop, i, hi, his⟩ := Nat.find_spec hex
    set p := Nat.find hex with hpdef
    have hmin : ∀ r < p, ∀ g', gs[r]? = some g' → (g'.op = GateOp.and ∨ g'.op = GateOp.or) →
        ∀ i ∈ D, i ∉ (suppsFrom gs (inputSupps (n + 1))).getD (n + 1 + r) ∅ :=
      fun r hr g' hg' hop' i hi his => Nat.find_min hex hr ⟨g', hg', hop', i, hi, his⟩
    rcases L.hcl p g hg with ⟨hop2, _⟩ | ⟨_, j, k, hj, hk, hin⟩
    · rcases hop with h | h <;> rw [h] at hop2 <;> cases hop2
    obtain ⟨a, ha, hia⟩ := (front_supp_gate gs L.hcl p g hg i).1 his
    rw [hin] at ha
    have hlitof : ∀ (w : ℕ) (y : Fin (n + 1)),
        (w = y ∨ ∃ pn, pn < p ∧ w = n + 1 + pn ∧ gs[pn]? = some ⟨GateOp.not, [(y : ℕ)]⟩) →
        IsLit (n + 1) gs y w := by
      rintro w y (e | ⟨pn, _, e, hpn⟩)
      · exact Or.inl e
      · exact Or.inr ⟨pn, e, hpn⟩
    by_cases mj : ∃ i ∈ D, i ∈ (suppsFrom gs (inputSupps (n + 1))).getD j ∅ <;>
      by_cases mk : ∃ i ∈ D, i ∈ (suppsFrom gs (inputSupps (n + 1))).getD k ∅
    · exfalso
      obtain ⟨yj, hyj, cj, hvj, hsj⟩ := front_dlit L hfnc p hmin j hj mj
      obtain ⟨yk, hyk, ck, hvk, hsk⟩ := front_dlit L hfnc p hmin k hk mk
      exact front_two DH L OR p g hg hop j k hin hj hk yj hyj cj hvj hsj yk hyk ck hvk hsk
    · obtain ⟨y, hy, c, hv, hs⟩ := front_dlit L hfnc p hmin j hj mj
      refine ⟨p, g, y, j, k, ⟨hg, hop, Or.inl hin, hy, hlitof j y hs,
        fun y' hy' hm => mk ⟨y', hy', hm⟩⟩,
        front_out DH L p g hg hop j (by rw [hin]; simp) hy c hv⟩
    · obtain ⟨y, hy, c, hv, hs⟩ := front_dlit L hfnc p hmin k hk mk
      refine ⟨p, g, y, k, j, ⟨hg, hop, Or.inr hin, hy, hlitof k y hs,
        fun y' hy' hm => mj ⟨y', hy', hm⟩⟩,
        front_out DH L p g hg hop k (by rw [hin]; simp) hy c hv⟩
    · exfalso
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact mj ⟨i, hi, hia⟩
      · exact mk ⟨i, hi, hia⟩
  · exfalso
    have hmin : ∀ r < gs.length, ∀ g', gs[r]? = some g' →
        (g'.op = GateOp.and ∨ g'.op = GateOp.or) →
        ∀ i ∈ D, i ∉ (suppsFrom gs (inputSupps (n + 1))).getD (n + 1 + r) ∅ :=
      fun r _ g' hg' hop' i hi his => hex ⟨r, g', hg', hop', i, hi, his⟩
    by_cases hol : o < n + 1 + gs.length
    · obtain ⟨y, hy, c, hv, _⟩ := front_dlit L hfnc gs.length hmin o hol
        ⟨y0, hy0, front_dep DH L hy0⟩
      exact front_nlit DH hy c (fun u => by rw [← L.hev, hv])
    · obtain ⟨x, x', hxx⟩ := hfnc
      apply hxx
      rw [← L.hev, ← L.hev, vl_beyond gs x o (by omega), vl_beyond gs x' o (by omega)]
end Lib.EdgeFn
namespace Lib
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_136364.Lib.Helpers
open PEqualNP.Outside.L_meta_136364.Lib.Helpers.PermInputs
open PEqualNP.Outside.L_meta_136364.Lib.Helpers.Forest
open PEqualNP.Outside.L_meta_136364.Lib.Helpers.Readers
open PEqualNP.Outside.L_meta_136364.Lib.EdgeFn
end Lib

end Part1

section Part2

namespace SignedCore

-- Signed live-wire search adapted from L-meta-8463 and L-meta-1449, Apache-2.0.

section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

def live (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

theorem compress {ops : α → α → Finset α} {goal : α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) : ∃ s ⊆ available, live ops goal k s := by
  induction k generalizing available with
  | zero =>
    exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ available := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega

theorem live_separates {ops : α → α → Finset α} {goal : α} (D : α → Prop)
    (hd : D goal) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live ops goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

theorem first_live {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal (k + 1) s) :
    s = {goal} ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩
      · exact .inl done
      · exact .inr ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩
    · exact .inr step

end Live

-- The upper and lower halves represent opposite target labels on 60 pairs of assignments.
abbrev W := BitVec 120
-- Free complementation leaves four binary choices up to output polarity.
def ops (x y : W) : List W := [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]
def sep (x : W) : BitVec 60 := ((x >>> 60) ^^^ x).setWidth 60
def cuts (ws : List W) : BitVec 60 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 60) ++ (0 : BitVec 60)
def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

theorem pick_one {α : Type} {a : α} {ws : List α} (h : a ∈ ws) :
    ∃ rest, (a, rest) ∈ singles ws ∧ ws.Perm (a :: rest) := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e | h
    · subst x; exact ⟨xs, by simp [singles], .refl _⟩
    · obtain ⟨rest, hm, hp⟩ := ih h
      refine ⟨x :: rest, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, rest), hm, rfl⟩), ?_⟩
      exact (hp.cons x).trans (.swap _ _ _)

theorem pick_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b) :
    ∃ rest, ((a, b, rest) ∈ pairs ws ∨ (b, a, rest) ∈ pairs ws) ∧
      ws.Perm (a :: b :: rest) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with h | ha
    · subst x
      obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hb).resolve_left (Ne.symm hne))
      exact ⟨r, .inl (List.mem_append_left _ (List.mem_map.mpr ⟨(b, r), hm, rfl⟩)), hp.cons a⟩
    · rcases List.mem_cons.mp hb with h | hb
      · subst x
        obtain ⟨r, hm, hp⟩ := pick_one (ws := xs) (a := a) (by assumption)
        exact ⟨r, .inr (List.mem_append_left _ (List.mem_map.mpr ⟨(a, r), hm, rfl⟩)),
          (hp.cons b).trans (.swap _ _ _)⟩
      · obtain ⟨r, hm, hp⟩ := ih ha hb
        refine ⟨x :: r, ?_,
          (hp.cons x).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons a))⟩
        rcases hm with hm | hm
        · exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨(a, b, r), hm, rfl⟩))
        · exact .inr (List.mem_append_right _ (List.mem_map.mpr ⟨(b, a, r), hm, rfl⟩))

abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

def differs (i : Fin 60) (w : W) : Prop :=
  w.getLsbD (60+i.val) ≠ w.getLsbD i.val

theorem ops_differs (i : Fin 60) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra! fail
  obtain ⟨ha,hb⟩ := fail
  apply hd
  unfold differs at ha hb
  simp only [not_not] at ha hb
  have hi : 60+i.val < 120 := by omega
  have hi' : i.val < 120 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
      Bool.true_and, ha, hb]

theorem cuts_spec (ws : List W) (i : Fin 60) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have bx (p q : Bool) : Bool.xor p q = true ↔ p ≠ q := by cases p <;> cases q <;> decide
    simp [sep, i.isLt, differs, Nat.add_comm, bx]

theorem cuts_full {g : W} (hg : g = goal ∨ g = ~~~goal) {k : ℕ} {ws : List W}
    (h : live basicOps g k ws.toFinset) : cuts ws = -1 := by
  have hd : ∀ i, differs i g := by rcases hg with rfl | rfl <;> unfold differs <;> decide +kernel
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (hd ⟨j,hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 60)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  rw [BitVec.and_comm a b, BitVec.or_comm a b]
  tauto

def keepChoices (a b : W) (r : List W) : List (List W) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {ws r : List W} {a b : W} {needed : Finset W}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v
    simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

theorem singleton_list {goal : W} {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

def dispatch (extra : ℕ) (next : ℕ → List W → Bool) (a b : W) (r : List W) : Bool :=
  let base := cuts r
  (ops a b).any fun w =>
    let v := sep w ||| base
    ((v == -1) && next extra (w :: r)) ||
    ((extra != 0) && (((v ||| sep a == -1) && next (extra - 1) (w :: a :: r)) ||
                       ((v ||| sep b == -1) && next (extra - 1) (w :: b :: r)))) ||
    ((extra ≥ 2) && (v ||| sep a ||| sep b == -1) && next (extra - 2) (w :: a :: b :: r))

def optimized : ℕ → ℕ → List W → Bool
  | 0, _, ws => (ws == [goal] || ws == [~~~goal])
  | k + 1, extra, ws => (ws == [goal] || ws == [~~~goal]) ||
    (pairs ws).any (fun (a, b, r) => dispatch extra (optimized k) a b r)

theorem dispatch_complete {k extra : ℕ} {a b z : W} {r kept : List W}
    (next : ℕ → List W → Bool)
    (hz : z ∈ basicOps a b) (hk : kept ∈ keepChoices a b r)
    (he : extra + r.length = k) (hn : kept.length ≤ k)
    (hc : cuts (z :: kept) = -1) (ht : next (k - kept.length) (z :: kept) = true) :
    dispatch extra next a b r = true := by
  apply List.any_eq_true.mpr
  refine ⟨z, List.mem_toFinset.mp hz, ?_⟩
  simp [keepChoices] at hk
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp only [cuts, List.foldr_cons] at hc ⊢ <;>
    (try simp only [List.length_cons] at *) <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne]
  · left; left; exact ⟨hc, by convert ht using 2; omega⟩
  · left; right; exact ⟨by omega, .inl ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · left; right; exact ⟨by omega, .inr ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · right; exact ⟨⟨by omega, by convert hc using 1; ac_rfl⟩, by convert ht using 2; omega⟩

theorem optimized_complete {g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) (ws : List W) (extra : ℕ) (hn : ws.Nodup)
    (room : extra + ws.length = n + 1) (h : live basicOps g n ws.toFinset) :
    optimized n extra ws = true := by
  induction n generalizing ws extra with
  | zero => rcases hg with rfl | rfl <;> simp [optimized, singleton_list hn h]
  | succ k ih =>
    rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
    · rcases hg with rfl | rfl <;> simp [optimized, singleton_list hn done]
    · obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      have go {a b : W} (perm : ws.Perm (a :: b :: r))
          (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b) :
          dispatch extra (optimized k) a b r = true := by
        obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hset
        have hznew : z ∉ kept := by
          intro hu
          apply hout
          rw [hset]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
        have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
        have hl : live basicOps g k (z :: kept).toFinset := by
          simpa [hfin] using tail
        have hc := live_card hl
        rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
        have len := perm.length_eq
        simp only [List.length_cons] at len
        apply dispatch_complete (k := k) (extra := extra) (optimized k) hop hk (by omega) (by omega) (cuts_full hg hl)
        apply ih _ _ hnd _ hl
        simp; omega
      simp only [optimized, Bool.or_eq_true, List.any_eq_true]
      right
      rcases hm with direct | swap
      · exact ⟨(a, b, r), direct, go hp hs hz⟩
      · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)⟩

def search (n : ℕ) (inputs : List W) : Bool :=
  inputs.sublists.any fun ws =>
    decide (ws.length ≤ n+1) && (cuts ws == -1) && optimized n (n+1-ws.length) ws

theorem search_complete {g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) (inputs : List W)
    (hn : inputs.Nodup) (h : build basicOps g n inputs.toFinset) : search n inputs = true := by
  classical
  obtain ⟨s,hs,hl⟩ := compress h
  let ws := inputs.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have hnd : ws.Nodup := hn.filter _
  have hl' : live basicOps g n ws.toFinset := eq.symm ▸ hl
  have sz := live_card hl'
  rw [List.toFinset_card_of_nodup hnd] at sz
  exact List.any_eq_true.mpr ⟨ws,List.mem_sublists.mpr (List.filter_sublist ..),
    by simp [sz, cuts_full hg hl', optimized_complete hg n ws _ hnd (by omega : n+1-ws.length+ws.length=n+1) hl']⟩

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def holds (av : Finset W) (z : W) : Prop :=
  z = 0 ∨ z = ~~~0 ∨ ∃ a ∈ av, z = a ∨ z = ~~~a

theorem holds_insert {av : Finset W} {z a : W} (h : holds av z) : holds (insert a av) z := by
  rcases h with h|h|⟨u,hu,he⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨u,Finset.mem_insert_of_mem hu,he⟩)

theorem holds_not {av : Finset W} {z : W} (h : holds av z) : holds av (~~~z) := by
  rcases h with rfl|rfl|⟨a,ha,he⟩
  · exact .inr (.inl rfl)
  · exact .inl BitVec.not_not
  · rcases he with he|he <;> rw [he]
    · exact .inr (.inr ⟨a, ha, .inr rfl⟩)
    · exact .inr (.inr ⟨a, ha, .inl BitVec.not_not⟩)

def reachable (av : Finset W) (z : W) : Prop :=
  holds av z ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ w ∈ basicOps a b, holds (insert w av) z

theorem reachable_not {av : Finset W} {z : W} (h : reachable av z) : reachable av (~~~z) := by
  rcases h with h|⟨a,ha,b,hb,ne,w,hop,hw⟩
  · exact .inl (holds_not h)
  · exact .inr ⟨a,ha,b,hb,ne,w,hop,holds_not hw⟩

set_option maxRecDepth 5000 in
theorem and_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x &&& y) := by
  have const : holds av (0 : W) := .inl rfl
  have oldx := hx
  rcases hx with rfl|rfl|⟨a,ha,ea⟩
  · rw [show (0 : W) &&& y = 0 from BitVec.zero_and]; exact .inl const
  · change reachable av (BitVec.allOnes 120 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 120)
    rw [BitVec.and_allOnes]; exact .inl oldx
  by_cases h : a = b
  · subst b
    rcases ea with ea|ea <;> rcases eb with eb|eb <;> rw [ea,eb] <;>
      simp only [BitVec.and_self, BitVec.and_not_self, BitVec.not_and_self] <;>
      first | exact .inl const | exact .inl (.inr (.inr ⟨a,ha,.inl rfl⟩)) |
        exact .inl (.inr (.inr ⟨a,ha,.inr rfl⟩))
  have add (w : W) (hw : w ∈ basicOps a b) (z : W) (hz : z = w ∨ z = ~~~w) :
      reachable av z :=
    .inr ⟨a,ha,b,hb,h,w,hw,.inr (.inr ⟨w,Finset.mem_insert_self ..,hz⟩)⟩
  rcases ea with ea|ea <;> rcases eb with eb|eb <;> rw [ea,eb]
  · exact add _ (by simp [basicOps,ops] : a &&& b ∈ basicOps a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps,ops] : a &&& ~~~b ∈ basicOps a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps,ops] : b &&& ~~~a ∈ basicOps a b) _ (.inl (BitVec.and_comm ..))
  · exact add _ (by simp [basicOps,ops] : a ||| b ∈ basicOps a b) _ (.inr BitVec.not_or.symm)

theorem or_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x ||| y) := by
  simpa only [BitVec.not_and, BitVec.not_not] using reachable_not (and_reach (holds_not hx) (holds_not hy))

private def bit (k : Fin 120) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 120) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

def legal (g : Gate) : Prop := (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

def action (w : List W) (g : Gate) : W := match g.op with
  | .not => ~~~(g.inputs.head?.map (fun i => w.getD i 0)).getD 0
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) (~~~0)
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0

set_option maxRecDepth 5000 in
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 120) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change (0#120)[k.val] = false; simp
  all_goals rcases hop with rfl|rfl|rfl <;>
    simp only [step, List.map_cons,List.map_nil,read_bit,List.map_append] <;>
    simp only [action, GateOp.eval, List.foldr_cons,List.foldr_nil,List.head?_cons,List.head?_nil,
      List.headD_cons,List.headD_nil,Option.map_some,Option.map_none,Option.getD_some,Option.getD_none,
      List.all_cons,List.all_nil,List.any_cons,List.any_nil,List.map_cons,List.map_nil,id_eq,
      Bool.and_true,Bool.or_false, bit,BitVec.getElem_and,BitVec.getElem_or,BitVec.getElem_not,
      bit0,Bool.not_false]

def isBinary (g : Gate) : Bool := match g.op with
  | .not => false
  | _ => true
def binaryCost (gs : List Gate) := (gs.filter isBinary).length

theorem available_read {av : Finset W} {w : List W} (hw : ∀ u ∈ w, holds av u) (i : ℕ) :
    holds av (w.getD i 0) := by
  by_cases h : i < w.length
  · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]
    exact .inl rfl

set_option maxRecDepth 5000 in
theorem gate_reach (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (g : Gate) (hg : legal g) :
    if isBinary g then reachable av (action w g) else holds av (action w g) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals rcases hop with rfl|rfl|rfl <;> simp only [isBinary,Bool.false_eq_true,ite_false,ite_true,
    action,List.head?_nil,List.head?_cons,List.map_nil,List.map_cons,List.foldr_nil,List.foldr_cons,
    Option.map_none,Option.map_some,Option.getD_none,Option.getD_some,
    show ∀ x : W, x ||| (0 : W) = x from fun x => BitVec.or_zero,
    show ∀ x : W, x &&& ~~~0 = x from fun x => BitVec.and_allOnes]
  all_goals first
    | exact .inl (.inl rfl)
    | exact .inl (.inr (.inl rfl))
    | exact .inr (.inl rfl)
    | exact .inl (available_read hw _)
    | exact holds_not (available_read hw _)
    | exact and_reach (available_read hw _) (available_read hw _)
    | exact or_reach (available_read hw _) (available_read hw _)

set_option maxRecDepth 4000 in
theorem compile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k (~~~goal)) :
    ∃ t, (t = goal ∨ t = ~~~goal) ∧ build basicOps t (binaryCost gs) av := by
  induction gs generalizing w av with
  | nil =>
    have hv : w.getD out 0 = ~~~goal := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i,hi⟩
    have h := hv ▸ available_read hw out
    rcases h with zero|ones|⟨t,ht,eq|eq⟩
    · exact False.elim ((by decide : ~~~goal ≠ 0) zero)
    · exact False.elim ((by decide : ~~~goal ≠ ~~~0) ones)
    · exact ⟨t, .inr eq.symm, ht⟩
    · exact ⟨t, .inl (by simpa only [BitVec.not_not] using congrArg (fun w : W => ~~~w) eq.symm), ht⟩
  | cons g gs ih =>
    let z := action w g
    have stepOK := action_spec w g (hg g (by simp))
    have nextEval : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k (~~~goal) := by
      intro k; simpa only [List.foldl_cons, stepOK] using he k
    have tail := ih (fun t ht => hg t (by simp [ht])) (w ++ [z])
    have cont (A : Finset W) (hold : ∀ u ∈ w, holds A u) (new : holds A z) :=
      tail A (by
        intro u hu
        rcases List.mem_append.mp hu with hu|hu
        · exact hold u hu
        · exact (List.mem_singleton.mp hu) ▸ new) nextEval
    have stepClass := gate_reach w av hw g (hg g (by simp))
    cases neg : isBinary g
    · simp only [neg,Bool.false_eq_true,ite_false] at stepClass
      simpa [binaryCost,neg] using cont av hw stepClass
    · simp only [neg,ite_true] at stepClass
      have len : binaryCost (g::gs) = binaryCost gs+1 := by simp [binaryCost,neg]
      rw [len]
      rcases stepClass with existing|⟨a,ha,b,hb,ne,new,op,rep⟩
      · obtain ⟨t,ht,run⟩ := cont av hw existing
        exact ⟨t,ht,Or.inl run⟩
      · obtain ⟨t,ht,run⟩ := cont (insert new av) (fun u hu => holds_insert (hw u hu)) rep
        exact ⟨t,ht,Or.inr ⟨a,ha,b,hb,ne,new,op,run⟩⟩
theorem bound_from_impossible (n : ℕ) (inputs : List W) (f : (Fin 6 → Bool) → Bool)
    (width : inputs.length = 6)
    (sample_rows : ∀ j : Fin 120, f (fun i => (inputs.getD i.val 0)[j.val]) = (~~~goal)[j.val])
    (impossible : ∀ t, t = goal ∨ t = ~~~goal → build basicOps t n inputs.toFinset → False)
    (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = f x) :
    n < binaryCost gs := by
  by_contra! low
  have init : ∀ u ∈ inputs, holds inputs.toFinset u := by
    intro u hu
    exact .inr (.inr ⟨u, List.mem_toFinset.mpr hu, .inl rfl⟩)
  have evaluate (k : Fin 120) :
      (gs.foldl step (inputs.map (bit k))).getD o false = bit k (~~~goal) := by
    let x (i : Fin 6) : Bool := bit k (inputs.getD i.val 0)
    have same : List.ofFn x = inputs.map (bit k) := by
      apply List.ext_getElem
      · simp [width]
      · intro i hi hj
        have hlt : i < inputs.length := by simpa using hj
        simp only [List.getElem_ofFn, List.getElem_map, x, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hlt, Option.getD_some]
    change Circuit.eval ⟨gs,o⟩ (inputs.map (bit k)) = bit k (~~~goal)
    rw [← same, he]
    exact sample_rows k
  obtain ⟨t,ht,run⟩ := compile gs o hg inputs inputs.toFinset init evaluate
  have lift {a b : ℕ} (h : a ≤ b) (hr : build basicOps t a inputs.toFinset) :
      build basicOps t b inputs.toFinset := by
    induction h with
    | refl => exact hr
    | step _ ih => exact Or.inl ih
  exact impossible t ht (lift low run)

-- Signed checker adapted from the accepted L_meta_8620 at 855573c15c16919a45e24e6c848232997ae176cb.
-- The target and sample are the triangle sharing an edge with a pentagon.
def core (x : Fin 6 → Bool) : Bool := (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 1 && x 2) || (x 1 && x 4) || (x 3 && x 5) || (x 4 && x 5)

def sample : List W := [0xfffc03c00780007fffc47c24f8454f, 0x3c000003c38fffcbc4490abcb9, 0x3c00e381c0c00003c88e391c8d2, 0xfc01ff000001111fc21ff04, 0xfffe00000002222fffe1020, 0x3fff000000000003fff92452200]

theorem lower (reject : search 8 sample = false) (C : Circuit) (hfit : FanInTwo C)
    (heval : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = core x) :
    9 ≤ binaryCost C.gates := by
  obtain ⟨gs, o⟩ := C
  have legal' : ∀ g ∈ gs, legal g := by
    intro g hg
    simpa [legal, Set.mem_insert_iff, Set.mem_singleton_iff] using hfit g hg
  have h : 8 < binaryCost gs := bound_from_impossible 8 sample core (by decide) (by decide +kernel)
    (fun g hg hr => Bool.false_ne_true (reject.symm.trans
      (search_complete hg 8 sample (by decide) hr))) gs o legal' heval
  exact h

end SignedCore

end Part2

section Part3
-- Weighted sensitive-pin deletion from L_meta_6574 at 855573c15c16919a45e24e6c848232997ae176cb.
namespace Weighted

-- Constant propagation and sensitive restriction from L_meta_2958 by ylwang0701.
-- Basic circuit semantics and constant propagation from the project proof of L_meta_720.
open PEqualNP.MetaComplexity
namespace Helpers
open PEqualNP.CircuitLowerBounds
def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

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

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2
theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

abbrev Stat := Sum Bool ℕ

def Stat.val (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def Stat.Valid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg; (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg; (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg; (subst hg; simp [Ok])
  · simp at hg
  · simp at hg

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
    · cases a <;> cases b <;> (rename_i c e; cases c) <;> cases e <;>
        simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (rename_i c e; cases c) <;> cases e <;>
        simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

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

theorem Stat.valid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, s.Valid m → s.Valid m'
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem Stat.val_append (w t : List Bool) : ∀ s : Stat, s.Valid w.length →
    s.val (w ++ t) = s.val w
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    (acc.1.getD i (Sum.inl false)).Valid (n + acc.2.length) ∧
    (acc.1.getD i (Sum.inl false)).val (wiresFrom acc.2 y) = w.getD i false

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
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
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
    show ((acc.1 ++ [r.2]).getD i (Sum.inl false)).Valid (n + (acc.2 ++ r.1.toList).length) ∧
      ((acc.1 ++ [r.2]).getD i (Sum.inl false)).val (wiresFrom (acc.2 ++ r.1.toList) y) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨Stat.valid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, Stat.val_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

noncomputable def charged (g : Gate) : Bool :=
  GateOp.rec true true false (fun _ => true) true g.op

noncomputable def cost (gs : List Gate) : ℕ := gs.countP charged

-- A surviving charged gate has two live operands. A surviving NOT has one.
-- Hence if no charged gate is lost, probes agreeing on live wires still agree.
theorem step_account (op : GateOp) (m : ℕ) (ins : List ℕ)
    (M : ℕ → Stat) (u v : ℕ → Bool)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (hlen : ins.length ≤ 2) (hag : ∀ i j, M i = Sum.inr j → u i = v i) :
    let r := simplify op m (ins.map M)
    let original := cost [⟨op, ins⟩]
    cost r.1.toList ≤ original ∧
      (cost r.1.toList = original → ∀ j, r.2 = Sum.inr j →
        op.eval (ins.map u) = op.eval (ins.map v)) := by
  rcases hop with rfl | rfl | rfl <;>
    rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;>
    (try have ha := hag a; cases hma : M a) <;>
    (try have hb := hag b; cases hmb : M b) <;>
    simp_all [simplify, simpAnd, simpOr, simpNot, cost, charged, GateOp.eval]

theorem weakCost (n : ℕ) (gs : List Gate) : ∀ (acc : List Stat × List Gate),
    (∀ g ∈ gs, Ok g) → cost (elim n gs acc).2 ≤ cost acc.2 + cost gs := by
  induction gs with
  | nil => intros; simp [elim,cost]
  | cons g gs ih =>
    intro acc hok
    have hg := hok g List.mem_cons_self
    have h := (step_account g.op (n + acc.2.length) g.inputs
        (fun i => acc.1.getD i (Sum.inl false)) (fun _ => false) (fun _ => false)
        hg.1 hg.2 (fun _ _ _ => rfl)).1
    change cost (simplify g.op (n + acc.2.length) (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList ≤ cost [g] at h
    have ht := ih (elimStep n acc g) (fun g' h' => hok g' (List.mem_cons_of_mem _ h'))
    show cost (elim n gs (elimStep n acc g)).2 ≤ _
    have hcons : cost (g::gs) = cost [g] + cost gs := List.countP_append
      (p := charged) (l₁ := [g]) (l₂ := gs)
    rw [hcons]
    have hadd : cost (elimStep n acc g).2 = cost acc.2 +
        cost (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList :=
      List.countP_append
    rw [hadd] at ht
    omega

theorem strictCost (n : ℕ) (gs : List Gate) (out j : ℕ) :
    ∀ (acc : List Stat × List Gate) (u v : List Bool),
      (∀ g ∈ gs, Ok g) → u.length = acc.1.length → v.length = acc.1.length →
      (∀ i k, acc.1.getD i (Sum.inl false) = Sum.inr k → u.getD i false = v.getD i false) →
      (elim n gs acc).1.getD out (Sum.inl false) = Sum.inr j →
      (wiresFrom gs u).getD out false ≠ (wiresFrom gs v).getD out false →
      cost (elim n gs acc).2 + 1 ≤ cost acc.2 + cost gs := by
  induction gs with
  | nil =>
    intro acc u v _ _ _ hag hj hdiff
    exact (hdiff (hag out j hj)).elim
  | cons g gs ih =>
    intro acc u v hok hu hv hag hj hdiff
    let M := fun i => acc.1.getD i (Sum.inl false)
    let r := simplify g.op (n + acc.2.length) (g.inputs.map M)
    have hg := hok g List.mem_cons_self
    have ha := step_account g.op (n + acc.2.length) g.inputs M
      (fun i => u.getD i false) (fun i => v.getD i false) hg.1 hg.2 hag
    change cost r.1.toList ≤ cost [g] ∧ _ at ha
    have hcost : cost (elimStep n acc g).2 = cost acc.2 + cost r.1.toList := by
      apply List.countP_append
    have hcons : cost (g::gs) = cost [g] + cost gs := List.countP_append
      (p := charged) (l₁ := [g]) (l₂ := gs)
    have htail (g' : Gate) (h' : g' ∈ gs) := hok g' (List.mem_cons_of_mem _ h')
    change cost (elim n gs (elimStep n acc g)).2 + 1 ≤ _
    rw [hcons]
    by_cases heq : cost r.1.toList = cost [g]
    · let U := g.op.eval (g.inputs.map fun i => u.getD i false)
      let V := g.op.eval (g.inputs.map fun i => v.getD i false)
      have hnext := ih (elimStep n acc g) (u ++ [U]) (v ++ [V]) htail
        (by simp [elimStep,hu]) (by simp [elimStep,hv]) (by
          intro i k h
          change (acc.1 ++ [r.2]).getD i (Sum.inl false) = Sum.inr k at h
          by_cases hi : i = acc.1.length
          · subst i
            rw [getD_snoc_eq] at h
            rw [← hu, getD_snoc_eq, hu, ← hv, getD_snoc_eq]
            exact ha.2 heq k h
          · rw [getD_snoc_ne _ _ _ _ hi] at h
            rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
            exact hag i k h) hj hdiff
      omega
    · have hweak := weakCost n gs (elimStep n acc g) htail
      omega

-- Track the surviving input wire for each occurrence in the original input list.
def pinStat {n : ℕ} (p : Fin (n+1)) : Fin (n+1) → Stat :=
  Fin.insertNth (α := fun _ => Stat) p (Sum.inl false) (fun j => Sum.inr j.val)

theorem pinStat_val {n : ℕ} (p i : Fin (n+1)) (y : Fin n → Bool) :
    (pinStat p i).val (List.ofFn y) = Fin.insertNth (α := fun _ => Bool) p false y i := by
  cases i using Fin.succAboveCases p
  · simp [pinStat, Stat.val]
  · rename_i j
    simp only [pinStat, Fin.insertNth_apply_succAbove, Stat.val]
    rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using j.isLt),List.getElem_ofFn]

theorem getMap {α β : Type*} (f : α → β) (l : List α) (i : ℕ) (d : β) :
    (l.map f).getD i d = if h : i < l.length then f l[i] else d := by
  by_cases h : i < l.length
  · rw [dite_eq_left h,List.getD_eq_getElem _ _ (by simpa using h),List.getElem_map]
  · rw [dite_eq_right h,List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt h)]

private theorem pinStat_valid {n : ℕ} (p i : Fin (n+1)) : (pinStat p i).Valid n := by
  cases i using Fin.succAboveCases p <;> simp [pinStat, Stat.Valid]

private theorem pinValid {n : ℕ} (p : Fin (n+1)) (l : List (Fin (n+1))) (k : ℕ) :
    ((l.map (pinStat p)).getD k (Sum.inl false)).Valid n := by
  rw [getMap]
  split
  · exact pinStat_valid _ _
  · trivial

theorem pinMap {n : ℕ} (p : Fin (n+1)) (l : List (Fin (n+1))) (y : Fin n → Bool) (k : ℕ) :
    ((l.map (pinStat p)).getD k (Sum.inl false)).val (List.ofFn y) =
      (l.map (Fin.insertNth (α := fun _ => Bool) p false y)).getD k false := by
  rw [getMap,getMap]; split
  · exact pinStat_val _ _ _
  · rfl

theorem pinAgree {n : ℕ} (p : Fin (n+1)) (l : List (Fin (n+1))) (x : Fin (n+1) → Bool) (k j : ℕ)
    (h : (l.map (pinStat p)).getD k (Sum.inl false) = Sum.inr j) :
    (l.map (Function.update x p true)).getD k false = (l.map (Function.update x p false)).getD k false := by
  rw [getMap] at h
  rw [getMap,getMap]
  by_cases hk : k < l.length
  · simp only [dite_eq_left hk] at h ⊢
    have e : l[k] ≠ p := by
      intro e
      simp [e,pinStat] at h
    simp [Function.update_of_ne e]
  · simp [hk]

theorem restrictSensitive (n : Nat) (p : Fin (n+1)) (C : Circuit) (l : List (Fin (n+1)))
    (hfan : FanInTwo C)
    (hprobe : ∃ x : Fin (n+1) → Bool, C.eval (l.map (Function.update x p true)) ≠
      C.eval (l.map (Function.update x p false)))
    (hnc : ∃ a b : Fin n → Bool, C.eval (l.map (p.insertNth false a)) ≠ C.eval (l.map (p.insertNth false b))) :
    ∃ D : Circuit, FanInTwo D ∧ cost D.gates+1 ≤ cost C.gates ∧
      circuitFun n D = fun y => C.eval (l.map (p.insertNth false y)) := by
  obtain ⟨x, hx⟩ := hprobe
  let M := l.map (pinStat p)
  let gs := C.gates
  let acc := elim n gs (M,[])
  have hok (g) (hg : g ∈ gs) : Ok g := hfan g hg
  have hval (y : Fin n → Bool) : (acc.1.getD C.output (Sum.inl false)).val
      (wiresFrom acc.2 (List.ofFn y)) = C.eval (l.map (p.insertNth false y)) := by
    let z := l.map (p.insertNth false y)
    have hi : Inv n (List.ofFn y) z (M,[]) := by
      refine ⟨by simp [M,z],?_⟩
      intro k
      exact ⟨pinValid p l k,pinMap p l y k⟩
    have he := ((inv_elim n (List.ofFn y) (by simp) gs z (M,[]) hok hi).2 C.output).2
    exact he
  cases ho : acc.1.getD C.output (Sum.inl false) with
  | inl b =>
    obtain ⟨a,c,hac⟩ := hnc
    exact (hac (by rw [← hval a, ← hval c, ho]; rfl)).elim
  | inr j =>
    let u := l.map (Function.update x p true)
    let v := l.map (Function.update x p false)
    have hdiff : (wiresFrom gs u).getD C.output false ≠ (wiresFrom gs v).getD C.output false := by
      exact hx
    have hs := strictCost n gs C.output j (M,[]) u v hok
      (by simp [u,M]) (by simp [v,M]) (pinAgree p l x) ho hdiff
    refine ⟨⟨acc.2,j⟩, elim_ok n gs (M,[]) (by simp), ?_, ?_⟩
    · change cost acc.2 + 1 ≤ cost gs
      simpa only [show cost [] = 0 from rfl, Nat.zero_add] using hs
    · funext y
      have h := hval y
      rw [ho] at h
      exact h

end Helpers
end Weighted
end Part3

section Part4

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def F (x : Fin 10 → Bool) : Bool :=
  (x 0 && x 1) || (x 0 && x 9) || (x 1 && x 9) || (x 2 && x 5) ||
  (x 2 && x 7) || (x 3 && x 5) || (x 3 && x 6) || (x 4 && x 5) ||
  (x 4 && x 9) || (x 6 && x 7) || (x 6 && x 8) || (x 7 && x 8) || (x 8 && x 9)

namespace TrueBranch

open Weighted.Helpers

private theorem cost_eq (gs : List Gate) : cost gs = SignedCore.binaryCost gs := by
  have same : charged = SignedCore.isBinary := by
    funext g
    rcases g with ⟨op, ins⟩
    cases op <;> rfl
  rw [cost, SignedCore.binaryCost, List.countP_eq_length_filter, same]

private theorem dropWeighted (n : ℕ) (C : Circuit)
    (f : (Fin (n+1) → Bool) → Bool) (g : (Fin n → Bool) → Bool)
    (pins : List (Fin (n+1))) (legal : FanInTwo C)
    (obs : ∀ x, C.eval (pins.map x) = f x)
    (sen : ∃ x, f (Function.update x (Fin.last n) true) ≠ f (Function.update x (Fin.last n) false))
    (cof : ∀ x, f ((Fin.last n).insertNth false x) = g x)
    (nc : ∃ x y, g x ≠ g y) :
    ∃ D : Circuit, FanInTwo D ∧ cost D.gates + 1 ≤ cost C.gates ∧
      circuitFun n D = g := by
  obtain ⟨x, source⟩ := sen
  obtain ⟨a,b,diff⟩ := nc
  obtain ⟨D,ok,small,same⟩ := restrictSensitive n (Fin.last n) C pins legal
    ⟨x,by simpa only [obs] using source⟩
    ⟨a,b,fun eq => diff ((cof a).symm.trans ((obs _).symm.trans (eq.trans ((obs _).trans (cof b)))))⟩
  exact ⟨D,ok,small,funext fun y => ((congrFun same y).trans (obs _)).trans (cof _)⟩

private def coreOn (a : ℕ) (x : Fin (6+a) → Bool) : Bool :=
  SignedCore.core (fun i => x (Fin.castAdd a i))

private def f7 (x : Fin 7 → Bool) : Bool := coreOn 1 x || (x 6 && x 5)
private def f8 (x : Fin 8 → Bool) : Bool := coreOn 2 x || (x 6 && x 5) || x 7
private def f9 (x : Fin 9 → Bool) : Bool := coreOn 3 x || (x 6 && x 5) || x 7 || x 8

private def π : Fin 10 → Fin 9 := ![8,8,4,3,6,5,0,1,2,7]

private theorem f9_eq (y : Fin 10) (hy : y = 0 ∨ y = 1) :
    ∀ x : Fin 9 → Bool, F (Function.update (x ∘ π) y true) = f9 x := by
  rcases hy with rfl | rfl <;> decide +kernel

private theorem f9_sen : ∃ x : Fin 9 → Bool,
    f9 (Function.update x 8 true) ≠ f9 (Function.update x 8 false) :=
  ⟨fun _ => false, by decide⟩
private theorem f8_sen : ∃ x : Fin 8 → Bool,
    f8 (Function.update x 7 true) ≠ f8 (Function.update x 7 false) :=
  ⟨fun _ => false, by decide⟩
private theorem f7_sen : ∃ x : Fin 7 → Bool,
    f7 (Function.update x 6 true) ≠ f7 (Function.update x 6 false) :=
  ⟨fun i => decide (i = 5), by decide⟩

private theorem f8_nc : ∃ x z : Fin 8 → Bool, f8 x ≠ f8 z :=
  ⟨fun _ => false, fun i => decide (i = 0 ∨ i = 1), by decide⟩
private theorem f7_nc : ∃ x z : Fin 7 → Bool, f7 x ≠ f7 z :=
  ⟨fun _ => false, fun i => decide (i = 0 ∨ i = 1), by decide⟩
private theorem core_nc : ∃ x z : Fin 6 → Bool, SignedCore.core x ≠ SignedCore.core z :=
  ⟨fun _ => false, fun i => decide (i = 0 ∨ i = 1), by decide⟩

theorem binary_lower (reject : SignedCore.search 8 SignedCore.sample = false)
    (y : Fin 10) (hy : y = 0 ∨ y = 1) (C : Circuit) (ok : FanInTwo C)
    (hev : ∀ x : Fin 10 → Bool, C.eval (List.ofFn x) = F (Function.update x y true)) :
    12 ≤ SignedCore.binaryCost C.gates := by
  have hobs (x : Fin 9 → Bool) : C.eval ((List.ofFn π).map x) = f9 x := by
    rw [List.map_ofFn]
    exact (hev (x ∘ π)).trans (f9_eq y hy x)
  have h89 : ∀ x : Fin 8 → Bool, f9 ((Fin.last 8).insertNth false x) = f8 x := by decide +kernel
  have h78 : ∀ x : Fin 7 → Bool, f8 ((Fin.last 7).insertNth false x) = f7 x := by decide +kernel
  have h67 : ∀ x : Fin 6 → Bool, f7 ((Fin.last 6).insertNth false x) = SignedCore.core x := by decide +kernel
  obtain ⟨C8, ok8, cost8, e8⟩ := dropWeighted 8 C f9 f8 (List.ofFn π) ok hobs f9_sen h89 f8_nc
  have obs8 (x : Fin 8 → Bool) : C8.eval ((List.finRange 8).map x) = f8 x := by
    rw [← List.ofFn_eq_map]
    exact congrFun e8 x
  obtain ⟨C7, ok7, cost7, e7⟩ := dropWeighted 7 C8 f8 f7 (List.finRange 8) ok8 obs8 f8_sen h78 f7_nc
  have obs7 (x : Fin 7 → Bool) : C7.eval ((List.finRange 7).map x) = f7 x := by
    rw [← List.ofFn_eq_map]
    exact congrFun e7 x
  obtain ⟨C6, ok6, cost6, e6⟩ := dropWeighted 6 C7 f7 SignedCore.core (List.finRange 7)
    ok7 obs7 f7_sen h67 core_nc
  have low := SignedCore.lower reject C6 ok6 (congrFun e6)
  simp only [cost_eq] at cost8 cost7 cost6
  omega

end TrueBranch

end Part4

section Part5
-- Same-arity restrictions and explicit retained-gate witnesses, adapted from
-- Readers.save and Parity4.st_gate at 855573c15c16919a45e24e6c848232997ae176cb,
-- in lean/PEqualNP/MetaComplexity/Helpers/Readers.lean and Parity4.lean.
namespace Fixing

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_136364.Lib.Helpers PEqualNP.Outside.L_meta_136364.Lib.Helpers.Readers

variable {m : ℕ}

def inputs (p : Fin m → Option Bool) (x : Fin m → Bool) : Fin m → Bool :=
  fun i => (p i).getD (x i)

def seed (p : Fin m → Option Bool) : List Stat × List Gate :=
  (List.ofFn fun i => match p i with
    | some b => Stat.const b
    | none => Stat.wire i, [])

def result (p : Fin m → Option Bool) (gs : List Gate) : List Stat × List Gate :=
  elim m gs (seed p)

def status (p : Fin m → Option Bool) (gs : List Gate) (w : ℕ) : Stat :=
  (result p gs).1.getD w (Stat.const false)

def rc (p : Fin m → Option Bool) (gs : List Gate) (j : ℕ) : Prop :=
  ∃ w, Reads gs j w ∧ ∃ b, status p gs w = Stat.const b

lemma seed_len (p : Fin m → Option Bool) : (seed p).1.length = m := by simp [seed]

lemma input_status (p : Fin m → Option Bool) (gs : List Gate) (i : Fin m) (b : Bool)
    (hp : p i = some b) : status p gs i = Stat.const b := by
  unfold status result
  rw [elim_getD m i _ gs (seed p) (by rw [seed_len]; exact i.isLt)]
  simp only [seed, getD_ofFn, hp]

lemma input_rc (p : Fin m → Option Bool) (gs : List Gate) (i : Fin m) (b : Bool)
    (hp : p i = some b) {j : ℕ} (hr : Reads gs j i) : rc p gs j :=
  ⟨i, hr, b, input_status p gs i b hp⟩

lemma rc_absorb (p : Fin m → Option Bool) (gs : List Gate) (cl : CleanL m gs)
    {j w : ℕ} {g : Gate} (hg : gs[j]? = some g) (hw : w ∈ g.inputs)
    (hc : status p gs w = Stat.const (fixBit g)) : ∃ b, status p gs (m+j) = Stat.const b := by
  have hn := clean_nok m gs cl g (List.mem_iff_getElem?.mpr ⟨j, hg⟩)
  have hlt : w < (seed p).1.length + j := by rw [seed_len]; exact (cl j g hg).lt w hw
  simpa [status, result, seed_len] using const_of_read m gs (seed p) j g hg hn w hw hlt hc

lemma gate_status (p : Fin m → Option Bool) (gs : List Gate) (cl : CleanL m gs)
    {j : ℕ} {g : Gate} (hg : gs[j]? = some g) :
    ∃ t, status p gs (m+j) = (simplify g.op (m+t) (g.inputs.map (status p gs))).2 := by
  have hlt := (cl j g hg).lt
  obtain ⟨pre, post, rfl, rfl⟩ := split_at gs j g hg
  refine ⟨(elim m pre (seed p)).2.length, ?_⟩
  have e1 : status p (pre ++ g :: post) (m+pre.length) =
      (elimStep m (elim m pre (seed p)) g).1.getD (m+pre.length) (Stat.const false) :=
    elim_split_getD m pre g post _ _ _ (by rw [seed_len])
  have e2 : (elimStep m (elim m pre (seed p)) g).1.getD (m+pre.length) (Stat.const false) =
      (simplify g.op (m+(elim m pre (seed p)).2.length)
        (g.inputs.map fun a => (elim m pre (seed p)).1.getD a (Stat.const false))).2 :=
    getD_snoc_len _ _ _ _ (by rw [elim_fst_len, seed_len])
  have e3 : (g.inputs.map fun a => (elim m pre (seed p)).1.getD a (Stat.const false)) =
      g.inputs.map (status p (pre ++ g :: post)) :=
    List.map_congr_left (fun a ha =>
      (elim_split_getD_lt m pre g post _ a _ (by rw [seed_len]; exact hlt a ha)).symm)
  rw [e1, e2, e3]

lemma all_const (p : Fin m → Option Bool) (gs : List Gate) (cl : CleanL m gs)
    {j : ℕ} {g : Gate} (hg : gs[j]? = some g)
    (h : ∀ w ∈ g.inputs, ∃ b, status p gs w = Stat.const b) :
    ∃ b, status p gs (m+j) = Stat.const b := by
  obtain ⟨t, hs⟩ := gate_status p gs cl hg
  have hOk := (clean_nok m gs cl g (List.mem_iff_getElem?.mpr ⟨j,hg⟩)).1
  have hop : g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not := by
    simpa [Ok, Set.mem_insert_iff, Set.mem_singleton_iff] using hOk.1
  obtain ⟨b, hb⟩ := simp_allconst g.op (m+t) (g.inputs.map (status p gs)) hop
    (by simpa using hOk.2) (by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    exact h w hw)
  exact ⟨b, hs.trans hb⟩

lemma inv_seed (p : Fin m → Option Bool) (x : Fin m → Bool) :
    Inv m (List.ofFn x) (List.ofFn (inputs p x)) (seed p) := by
  refine ⟨by simp [seed], ?_⟩
  intro j
  by_cases hj : j < m
  · let i : Fin m := ⟨j,hj⟩
    change ((seed p).1.getD (i : ℕ) (Stat.const false)).Valid (m+0) ∧
      ((seed p).1.getD (i : ℕ) (Stat.const false)).val (List.ofFn x) =
        (List.ofFn (inputs p x)).getD (i : ℕ) false
    cases hi : p i <;> simp [seed, getD_ofFn, hi, inputs, Stat.Valid, Stat.val, i, hj]
  · rw [List.getD_eq_default _ _ (by rw [seed_len]; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨trivial, rfl⟩

lemma result_eval (p : Fin m → Option Bool) (gs : List Gate) (cl : CleanL m gs)
    (x : Fin m → Bool) (w : ℕ) :
    (status p gs w).val (wiresFrom (result p gs).2 (List.ofFn x)) = vl gs (inputs p x) w :=
  ((inv_elim m (List.ofFn x) (by simp) gs _ _ (fun g hg => (clean_nok m gs cl g hg).1)
    (inv_seed p x)).2 w).2

lemma result_fit (p : Fin m → Option Bool) (gs : List Gate) (cl : CleanL m gs) (o : ℕ) :
    FanInTwo ⟨(result p gs).2, o⟩ := by
  have h := clean_elim m (List.ofFn fun _ : Fin m => false) (by simp) gs _ _
    (fun g hg => (clean_nok m gs cl g hg).1) (inv_seed p (fun _ => false))
    (by intro j g h; simp [seed] at h)
  exact fun g hg => (clean_nok m (result p gs).2 h g hg).1

lemma count (p : Fin m → Option Bool) (gs : List Gate) (cl : CleanL m gs)
    (S : Finset ℕ) (hS : ∀ j ∈ S, rc p gs j) :
    (result p gs).2.length + S.card ≤ gs.length := by
  have h := elim_count m (seed p) gs (clean_nok m gs cl) S (by
    intro j hj
    obtain ⟨w,⟨g,hg,hw⟩,b,hb⟩ := hS j hj
    refine ⟨g,hg,w,hw,?_,b,hb⟩
    rw [seed_len]
    exact (cl j g hg).lt w hw)
  simpa [result, seed] using h

lemma witness (p : Fin m → Option Bool) (gs : List Gate) (cl : CleanL m gs)
    (o : ℕ) (nc : ∃ x y : Fin m → Bool, vl gs (inputs p x) o ≠ vl gs (inputs p y) o) :
    ∃ j, FanInTwo ⟨(result p gs).2, j⟩ ∧
      ∀ x : Fin m → Bool, Circuit.eval ⟨(result p gs).2, j⟩ (List.ofFn x) = vl gs (inputs p x) o := by
  cases hs : status p gs o with
  | const b =>
    obtain ⟨x,y,hxy⟩ := nc
    have h1 := result_eval p gs cl x o
    have h2 := result_eval p gs cl y o
    rw [hs] at h1 h2
    exact (hxy (h1.symm.trans h2)).elim
  | wire j =>
    refine ⟨j, result_fit p gs cl j, fun x => ?_⟩
    have h := result_eval p gs cl x o
    rw [hs] at h
    exact h

lemma save (p : Fin m → Option Bool) (gs : List Gate) (cl : CleanL m gs)
    (o : ℕ) (nc : ∃ x y : Fin m → Bool, vl gs (inputs p x) o ≠ vl gs (inputs p y) o)
    (S : Finset ℕ) (hS : ∀ j ∈ S, rc p gs j) :
    ∃ k, k + S.card ≤ gs.length ∧ HasCircuitSize m (fun x => vl gs (inputs p x) o) k := by
  obtain ⟨j, fit, ev⟩ := witness p gs cl o nc
  exact ⟨_, count p gs cl S hS, ⟨⟨_,j⟩,fit,le_rfl,ev⟩⟩

private lemma retain_prefix (gs : List Gate) (acc : List Stat × List Gate) {g : Gate}
    (h : g ∈ acc.2) : g ∈ (elim m gs acc).2 := by
  induction gs generalizing acc with
  | nil => exact h
  | cons k gs ih =>
    rw [elim_cons]
    exact ih _ (List.mem_append_left _ h)

lemma retain_not (p : Fin m → Option Bool) (gs : List Gate) (cl : CleanL m gs)
    {j : ℕ} {g : Gate} (hg : gs[j]? = some g) (hop : g.op = GateOp.not)
    (hn : ¬ rc p gs j) : ∃ g' ∈ (result p gs).2, g'.op = GateOp.not := by
  have hlt := (cl j g hg).lt
  have clean := cl j g hg
  obtain ⟨a, hin⟩ : ∃ a, g.inputs = [a] := by
    rcases clean with ⟨_,a,_,ha⟩ | ⟨hop',a,b,_,_,hab⟩
    · exact ⟨a,ha⟩
    · rcases hop' with h|h <;> rw [h] at hop <;> cases hop
  have ha : a ∈ g.inputs := by simp [hin]
  have hex : ∃ w, status p gs a = Stat.wire w := by
    cases hs : status p gs a with
    | const b => exact (hn ⟨a,⟨g,hg,ha⟩,b,hs⟩).elim
    | wire w => exact ⟨w,rfl⟩
  obtain ⟨w,hw⟩ := hex
  obtain ⟨pre,post,rfl,rfl⟩ := split_at gs j g hg
  unfold status result at hw
  rw [elim_split_getD_lt m pre g post (seed p) a _ (by rw [seed_len]; exact hlt a ha)] at hw
  refine ⟨⟨GateOp.not,[w]⟩, ?_, rfl⟩
  unfold result
  rw [elim_append, elim_cons]
  apply retain_prefix
  simp only [elimStep, hop, hin, List.map_cons, List.map_nil, hw, simplify, simpNot,
    Option.toList_some, List.mem_append, List.mem_singleton, or_true]

end Fixing

end Part5

section Part6
 

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_136364.Lib.Helpers PEqualNP.Outside.L_meta_136364.Lib.Helpers.Readers
open PEqualNP.Outside.L_meta_136364.Lib.EdgeFn (vl_bin)

namespace OOState

variable {N : ℕ} {F : (Fin N → Bool) → Bool} {gs : List Gate} {o : ℕ}
variable {y v : Fin N}

abbrev ff (F : (Fin N → Bool) → Bool) (y v : Fin N) : (Fin N → Bool) → Bool :=
  fun x => F (set2 x y false v false)

theorem pin_getD (x : Fin N → Bool) (y v : Fin N) :
    (fun i : Fin N => (if i = y ∨ i = v then some false else none).getD (x i)) =
      set2 x y false v false := by
  funext i
  by_cases hiv : i = v
  · subst i
    simp [set2]
  · by_cases hiy : i = y
    · subst i
      simp [set2, Function.update_of_ne hiv]
    · simp [set2, hiy, hiv, Function.update_of_ne hiy, Function.update_of_ne hiv]

def OrRead (gs : List Gate) (p w : ℕ) : Prop :=
  ∃ g, gs[p]? = some g ∧ g.op = GateOp.or ∧ w ∈ g.inputs

private theorem OrRead.reads {p w : ℕ} (h : OrRead gs p w) : Reads gs p w := by
  obtain ⟨g, hp, _, ha⟩ := h
  exact ⟨g, hp, ha⟩

 

structure JointFalse (F : (Fin N → Bool) → Bool) (gs : List Gate) (o : ℕ)
    (y v : Fin N) where
  C : ℕ → Bool → Prop
  pin_y : C y false
  pin_v : C v false
  non_or_false : ∀ p g, gs[p]? = some g → g.op ≠ GateOp.or →
    ∀ w ∈ g.inputs, C w false → ∃ b, C (N + p) b
  all_const : ∀ p g, gs[p]? = some g →
    (∀ w ∈ g.inputs, ∃ b, C w b) → ∃ b, C (N + p) b
  sound : ∀ w b, C w b → ∀ x : Fin N → Bool, vl gs (set2 x y false v false) w = b
  joint_save : (∃ x x', ff F y v x ≠ ff F y v x') →
    ∀ S : Finset ℕ, (∀ p ∈ S, ∃ w b, Reads gs p w ∧ C w b) →
      ∃ t, t + S.card ≤ gs.length ∧ HasCircuitSize N (ff F y v) t

private abbrev Touched (J : JointFalse F gs o y v) (p : ℕ) : Prop :=
  ∃ w b, Reads gs p w ∧ J.C w b

private theorem noOutput (L : Least N F gs o) (J : JointFalse F gs o y v)
    (hnc : ∃ x x', ff F y v x ≠ ff F y v x') {w : ℕ} {c : Bool}
    (hc : J.C w c) : o ≠ w := by
  intro h
  obtain ⟨x, x', hxx'⟩ := hnc
  apply hxx'
  have h1 := J.sound w c hc x
  have h2 := J.sound w c hc x'
  rw [← h, L.hev] at h1 h2
  exact h1.trans h2.symm

private theorem twoInputs {g : Gate} {m a b : ℕ} (hg : CleanGate m g)
    (hab : a ≠ b) (ha : a ∈ g.inputs) (hb : b ∈ g.inputs) :
    (g.op = GateOp.and ∨ g.op = GateOp.or) ∧
      (g.inputs = [a, b] ∨ g.inputs = [b, a]) := by
  rcases hg with ⟨_, j, _, hj⟩ | ⟨hop, j, k, _, _, hjk⟩
  · simp only [hj, List.mem_singleton] at ha hb
    exact (hab (ha.trans hb.symm)).elim
  · refine ⟨hop, ?_⟩
    have ha' : a = j ∨ a = k := by simpa [hjk] using ha
    have hb' : b = j ∨ b = k := by simpa [hjk] using hb
    rcases ha' with h1 | h1 <;> rcases hb' with h2 | h2
    · exact (hab (h1.trans h2.symm)).elim
    · exact Or.inl (by rw [hjk, h1, h2])
    · exact Or.inr (by rw [hjk, h1, h2])
    · exact (hab (h1.trans h2.symm)).elim

private theorem four (J : JointFalse F gs o y v)
    (hnc : ∃ x x', ff F y v x ≠ ff F y v x')
    {i j k r : ℕ} (hij : i ≠ j) (hik : i ≠ k) (hir : i ≠ r)
    (hjk : j ≠ k) (hjr : j ≠ r) (hkr : k ≠ r)
    (hi : Touched J i) (hj : Touched J j) (hk : Touched J k) (hr : Touched J r) :
    ∃ t, t + 4 ≤ gs.length ∧ HasCircuitSize N (ff F y v) t := by
  classical
  have h := J.joint_save hnc {i, j, k, r} (by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption)
  have hc : ({i, j, k, r} : Finset ℕ).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hij, hik, hir]),
      Finset.card_eq_three.2 ⟨j, k, r, hjk, hjr, hkr, rfl⟩]
  rwa [hc] at h

private theorem sensitiveReader (L : Least N F gs o) {p q : ℕ}
    (hoy : o ≠ (v : ℕ)) (hyv : y ≠ v)
    (hdep : ∃ x : Fin N → Bool, x y = true ∧ F (Function.update x v (!x v)) ≠ F x)
    (hp : OrRead gs p y) (hq : OrRead gs q y) :
    ∃ e, Reads gs e v ∧ e ≠ p ∧ e ≠ q := by
  obtain ⟨x, hxy, hx⟩ := hdep
  let x' := Function.update x v (!x v)
  have hxy' : x' y = true := (Function.update_of_ne hyv _ _).trans hxy
  have absorb : ∀ i, OrRead gs i y → vl gs x' (N + i) = vl gs x (N + i) := by
    intro i hi
    obtain ⟨g, hg, hop, hyn⟩ := hi
    have hb : fixBit g = true := by simp [fixBit, hop]
    have ha (u : Fin N → Bool) (hu : u y = true) : vl gs u (N + i) = true := by
      rw [← hb]
      apply vl_abs gs L.hcl u i g hg (Or.inr hop) y hyn
      rw [vl_input gs u y y.isLt, hb]
      exact hu
    rw [ha x' hxy', ha x hxy]
  by_contra hn
  apply hx
  rw [← L.hev, ← L.hev]
  refine agree_B gs L.hcl x' x (fun w => w = (v : ℕ)) (o + 1) ?_ ?_ o (by omega) hoy
  · intro w hw hwv
    rw [vl_input gs x' w hw, vl_input gs x w hw]
    exact Function.update_of_ne (fun h => hwv (congrArg Fin.val h)) _ _
  · intro i g hg _ _ hin _
    obtain ⟨w, hwg, rfl⟩ := hin
    by_cases hip : i = p
    · subst i
      exact absorb p hp
    by_cases hiq : i = q
    · subst i
      exact absorb q hq
    exact (hn ⟨i, ⟨g, hg, hwg⟩, hip, hiq⟩).elim

private theorem shared_forbidden (L : Least N F gs o) (J : JointFalse F gs o y v)
    (hnc : ∃ x x', ff F y v x ≠ ff F y v x')
    (hFnc : ∃ x x' : Fin N → Bool, F x ≠ F x')
    (hno : ¬ ∃ t, t + 4 ≤ gs.length ∧ HasCircuitSize N (ff F y v) t)
    (hyv : y ≠ v) {p q e : ℕ} (hpq : p ≠ q) (hep : e ≠ p) (heq : e ≠ q)
    (hp : OrRead gs p y) (hq : OrRead gs q y) (he : Reads gs e v) : ¬ Reads gs p v := by
  intro hpv
  have hplen := reads_len hpv
  obtain ⟨g, hg, hor, hy⟩ := hp
  obtain ⟨g', hg', hv⟩ := hpv
  have heqg : g' = g := Option.some.inj (hg'.symm.trans hg)
  subst g'
  have hyv' : (y : ℕ) ≠ (v : ℕ) := fun h => hyv (Fin.ext h)
  have inp := (twoInputs (L.hcl p g hg) hyv' hy hv).2
  have hvalue (x : Fin N → Bool) : vl gs x (N + p) = (x y || x v) := by
    simpa only [vl_input gs x y y.isLt, vl_input gs x v v.isLt] using
      (vl_bin gs L.hcl x p y v g hg inp).1 hor
  obtain ⟨b, hb⟩ := J.all_const p g hg (by
    intro w hw
    rcases inp with h | h <;> simp only [h, List.mem_cons, List.not_mem_nil, or_false] at hw <;>
      rcases hw with rfl | rfl
    all_goals first | exact ⟨false, J.pin_y⟩ | exact ⟨false, J.pin_v⟩)
  obtain ⟨r, hpr, hr⟩ := L.live hFnc p hplen (noOutput L J hnc hb)
  have hqr : q ≠ r := by
    intro h
    subst r
    have hqlen := reads_len hq.reads
    obtain ⟨gq, hgq, hoq, hyq⟩ := hq
    obtain ⟨gq', hgq', hqout⟩ := hr
    have eq : gq' = gq := Option.some.inj (hgq'.symm.trans hgq)
    subst gq'
    have hin := (twoInputs (L.hcl q gq hgq) (by have := y.isLt; omega) hyq hqout).2
    apply L.no_alias hFnc q hqlen (N + p) (by omega)
    intro x
    calc
      vl gs x (N + q) = (x y || vl gs x (N + p)) := by
        simpa only [vl_input gs x y y.isLt] using (vl_bin gs L.hcl x q y (N + p) gq hgq hin).1 hoq
      _ = vl gs x (N + p) := by rw [hvalue]; cases x y <;> rfl
  have her : e ≠ r := by
    intro h
    subst r
    have helen := reads_len he
    obtain ⟨ge, hge, hve⟩ := he
    obtain ⟨ge', hge', heout⟩ := hr
    have eq : ge' = ge := Option.some.inj (hge'.symm.trans hge)
    subst ge'
    obtain ⟨hop, hin⟩ := twoInputs (L.hcl e ge hge) (by have := v.isLt; omega) hve heout
    rcases hop with ha | ho
    · apply L.no_alias hFnc e helen v (by have := v.isLt; omega)
      intro x
      rw [(vl_bin gs L.hcl x e v (N + p) ge hge hin).2 ha, hvalue, vl_input gs x v v.isLt]
      cases x v <;> cases x y <;> rfl
    · apply L.no_alias hFnc e helen (N + p) (by omega)
      intro x
      rw [(vl_bin gs L.hcl x e v (N + p) ge hge hin).1 ho, hvalue, vl_input gs x v v.isLt]
      cases x v <;> cases x y <;> rfl
  exact hno (four J hnc hpq hep.symm (by omega) heq.symm hqr her
    ⟨y, false, ⟨g, hg, hy⟩, J.pin_y⟩ ⟨y, false, hq.reads, J.pin_y⟩
    ⟨v, false, he, J.pin_v⟩ ⟨N + p, b, hr, hb⟩)

 

theorem uniqueOtherOr (L : Least N F gs o) (J : JointFalse F gs o y v)
    (hyv : y ≠ v)
    (hnc : ∃ x x', ff F y v x ≠ ff F y v x')
    (hdep : ∃ x : Fin N → Bool, x y = true ∧ F (Function.update x v (!x v)) ≠ F x)
    (hno : ¬ ∃ t, t + 4 ≤ gs.length ∧ HasCircuitSize N (ff F y v) t)
    {p q : ℕ} (hpq : p ≠ q) (hp : OrRead gs p y) (hq : OrRead gs q y) :
    ∃ e, e ≠ p ∧ e ≠ q ∧ OrRead gs e v ∧ ∀ r, Reads gs r v → r = e := by
  classical
  obtain ⟨e, he, hep, heq⟩ := sensitiveReader L (noOutput L J hnc J.pin_v) hyv hdep hp hq
  have hFnc : ∃ x x' : Fin N → Bool, F x ≠ F x' := by
    obtain ⟨x, x', h⟩ := hnc
    exact ⟨_, _, h⟩
  have hnp := shared_forbidden L J hnc hFnc hno hyv hpq hep heq hp hq he
  have hnq := shared_forbidden L J hnc hFnc hno hyv hpq.symm heq hep hq hp he
  have tp : Touched J p := ⟨y, false, hp.reads, J.pin_y⟩
  have tq : Touched J q := ⟨y, false, hq.reads, J.pin_y⟩
  have te : Touched J e := ⟨v, false, he, J.pin_v⟩
  have hu : ∀ r, Reads gs r v → r = e := by
    intro r hr
    by_contra hre
    have hpr : p ≠ r := fun h => hnp (by simpa only [h] using hr)
    have hqr : q ≠ r := fun h => hnq (by simpa only [h] using hr)
    exact hno (four J hnc hpq hep.symm hpr heq.symm hqr (Ne.symm hre) tp tq te ⟨v, false, hr, J.pin_v⟩)
  refine ⟨e, hep, heq, ?_, hu⟩
  obtain ⟨g, hg, hvg⟩ := he
  by_cases hor : g.op = GateOp.or
  · exact ⟨g, hg, hor, hvg⟩
  exfalso
  have ec := J.non_or_false e g hg hor v hvg J.pin_v
  let P : ℕ → Prop := fun i => i < gs.length ∧ ∃ b, J.C (N + i) b
  have pe : P e := ⟨reads_len ⟨g, hg, hvg⟩, ec⟩
  let i := Nat.findGreatest P gs.length
  obtain ⟨hi, bi, hbi⟩ : P i := Nat.findGreatest_spec (Nat.le_of_lt pe.1) pe
  have hmax : ∀ j, P j → j ≤ i := fun j hj => Nat.le_findGreatest (Nat.le_of_lt hj.1) hj
  obtain ⟨r, hir, hr⟩ := L.live hFnc i hi (noOutput L J hnc hbi)
  have hprop (u : ℕ) (hru : Reads gs u (N + i)) (hyu : OrRead gs u y) : P u := by
    have hulen := reads_len hru
    obtain ⟨g, hg, _, hyg⟩ := hyu
    obtain ⟨g', hg', hig⟩ := hru
    have eq : g' = g := Option.some.inj (hg'.symm.trans hg)
    subst g'
    have inp := (twoInputs (L.hcl u g hg) (by have := y.isLt; omega) hyg hig).2
    refine ⟨hulen, J.all_const u g hg ?_⟩
    intro w hw
    rcases inp with h | h <;> simp only [h, List.mem_cons, List.not_mem_nil, or_false] at hw <;>
      rcases hw with rfl | rfl
    all_goals first | exact ⟨false, J.pin_y⟩ | exact ⟨bi, hbi⟩
  have hpr : p ≠ r := by
    intro h
    subst r
    have := hmax p (hprop p hr hp)
    omega
  have hqr : q ≠ r := by
    intro h
    subst r
    have := hmax q (hprop q hr hq)
    omega
  have her : e ≠ r := by have := hmax e pe; omega
  exact hno (four J hnc hpq hep.symm hpr heq.symm hqr her tp tq te ⟨N + i, bi, hr, hbi⟩)

end OOState

end Part6

section Part7
namespace BranchTools

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
open Lib.Helpers Lib.Helpers.Readers Lib.EdgeFn

variable {m : ℕ} {gs : List Gate} {o : ℕ} {f : (Fin m → Bool) → Bool}

def good (x z : Fin m → Bool) (w : ℕ) : Prop :=
  vl gs x w = true → vl gs z w = true

lemma goodInputs (cl : CleanL m gs) {x z : Fin m → Bool} (hx : ∀ i, x i = true → z i = true) :
    ∀ w < m, @good m gs x z w := by
  intro w hw
  unfold good
  rw [vl_input _ _ _ hw, vl_input _ _ _ hw]
  exact hx _

lemma goodGate (cl : CleanL m gs) {x z : Fin m → Bool} {p : ℕ} {g : Gate}
    (hg : gs[p]? = some g) (hop : g.op ≠ GateOp.not)
    (ha : ∀ a ∈ g.inputs, @good m gs x z a) : @good m gs x z (m+p) := by
  have shape := cl p g hg
  rcases shape with ⟨hn, _⟩ | ⟨hb,a,b,_,_,hin⟩
  · exact (hop hn).elim
  have ha' := ha a (by simp [hin])
  have hb' := ha b (by simp [hin])
  unfold good at ha' hb' ⊢
  rcases hb with ho | ho
  · rw [(vl_bin gs cl x p a b g hg (Or.inl hin)).2 ho,
      (vl_bin gs cl z p a b g hg (Or.inl hin)).2 ho]
    simpa only [Bool.and_eq_true] using fun ⟨h1,h2⟩ => And.intro (ha' h1) (hb' h2)
  · rw [(vl_bin gs cl x p a b g hg (Or.inl hin)).1 ho,
      (vl_bin gs cl z p a b g hg (Or.inl hin)).1 ho]
    simpa only [Bool.or_eq_true] using Or.imp ha' hb'

lemma goodExcept (cl : CleanL m gs) {x z : Fin m → Bool} (bad : ℕ → Prop)
    (hi : ∀ w < m, ¬bad w → @good m gs x z w)
    (hg : ∀ p g, gs[p]? = some g → ¬bad (m+p) →
      (∀ a ∈ g.inputs, ¬bad a → @good m gs x z a) → @good m gs x z (m+p)) :
    ∀ w, ¬bad w → @good m gs x z w := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hn
    by_cases hw : w < m
    · exact hi w hw hn
    · obtain ⟨p,rfl⟩ : ∃ p, w = m+p := ⟨w-m, by omega⟩
      cases he : gs[p]? with
      | none =>
        have hp := List.getElem?_eq_none_iff.mp he
        unfold good
        rw [vl_beyond gs x _ (by omega)]
        simp
      | some g =>
        exact hg p g he hn (fun a ha hab => ih a ((cl p g he).lt a ha) hab)

lemma goodAll (cl : CleanL m gs) {x z : Fin m → Bool}
    (hi : ∀ i, x i = true → z i = true) (hn : ∀ g ∈ gs, g.op ≠ GateOp.not) :
    ∀ w, @good m gs x z w := by
  intro w
  exact goodExcept cl (fun _ => False) (fun w h _ => goodInputs cl hi w h)
    (fun p g hg _ ih => goodGate cl hg (hn g (List.mem_iff_getElem?.mpr ⟨p,hg⟩))
      (fun a ha => ih a ha (fun h => h))) w (fun h => h)

lemma positiveInputs (cl : CleanL m gs) {p w : ℕ} {g : Gate}
    (hg : gs[p]? = some g) (ho : g.op = GateOp.or) (hr : w ∈ g.inputs) :
    ∃ h, h ∈ g.inputs ∧ (g.inputs = [w,h] ∨ g.inputs = [h,w]) := by
  have hh := cl p g hg
  rcases hh with ⟨hn,_⟩ | ⟨_,a,b,_,_,hab⟩
  · rw [ho] at hn; cases hn
  · rw [hab] at hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨b,by simp [hab],Or.inl hab⟩
    · exact ⟨a,by simp [hab],Or.inr hab⟩

lemma twoWire (cl : CleanL m gs) {p a b : ℕ} {g : Gate}
    (hg : gs[p]? = some g) (hn : a ≠ b) (ha : a ∈ g.inputs) (hb : b ∈ g.inputs) :
    g.op ≠ GateOp.not ∧ (g.inputs = [a,b] ∨ g.inputs = [b,a]) := by
  rcases cl p g hg with ⟨ho,w,_,hi⟩ | ⟨ho,w,v,_,_,hi⟩
  · simp only [hi, List.mem_singleton] at ha hb
    exact (hn (ha.trans hb.symm)).elim
  · have hn' : g.op ≠ GateOp.not := by rcases ho with h|h <;> simp [h]
    simp only [hi, List.mem_cons, List.mem_nil_iff, or_false] at ha hb
    refine ⟨hn',?_⟩
    rcases ha with he|he <;> rcases hb with hf|hf
    · exact (hn (he.trans hf.symm)).elim
    · exact Or.inl (by rw [hi,he,hf])
    · exact Or.inr (by rw [hi,he,hf])
    · exact (hn (he.trans hf.symm)).elim

lemma rcOfStatus (pin : Fin m → Option Bool) {p a : ℕ}
    (hr : Reads gs p a) (hc : ∃ b, Fixing.status pin gs a = Stat.const b) : Fixing.rc pin gs p :=
  ⟨a,hr,hc⟩

lemma constOutput (pin : Fin m → Option Bool) (cl : CleanL m gs) {w : ℕ}
    (nc : ∃ x z : Fin m → Bool, vl gs (Fixing.inputs pin x) o ≠ vl gs (Fixing.inputs pin z) o)
    (hc : ∃ b, Fixing.status pin gs w = Stat.const b) : o ≠ w := by
  intro eq
  subst o
  obtain ⟨x,z,hxz⟩ := nc
  obtain ⟨b,hb⟩ := hc
  have h1 := Fixing.result_eval pin gs cl x w
  have h2 := Fixing.result_eval pin gs cl z w
  rw [hb] at h1 h2
  exact hxz (h1.symm.trans h2)

lemma readRcNot (pin : Fin m → Option Bool) (cl : CleanL m gs) {p : ℕ} {g : Gate}
    (hg : gs[p]? = some g) (hop : g.op = GateOp.not) (hr : Fixing.rc pin gs p) :
    ∃ b, Fixing.status pin gs (m+p) = Stat.const b := by
  obtain ⟨a,⟨g',hg',ha⟩,b,hb⟩ := hr
  have hgg : g' = g := Option.some.inj (hg'.symm.trans hg)
  subst g'
  rcases cl p g hg with ⟨_,w,_,hin⟩ | ⟨ho,_⟩
  · simp only [hin, List.mem_singleton] at ha
    apply Fixing.all_const pin gs cl hg
    intro i hi
    simp only [hin, List.mem_singleton] at hi
    rw [hi,←ha]; exact ⟨b,hb⟩
  · rcases ho with h|h <;> rw [h] at hop <;> cases hop

lemma binaryShort (ds : List Gate) (hn : ∃ g ∈ ds, g.op = GateOp.not) :
    SignedCore.binaryCost ds + 1 ≤ ds.length := by
  induction ds with
  | nil => simp at hn
  | cons g gs ih =>
    by_cases hg : SignedCore.isBinary g = true
    · have htail : ∃ g ∈ gs, g.op = GateOp.not := by
        obtain ⟨k,hk,hn⟩ := hn
        rcases List.mem_cons.mp hk with rfl|hm
        · simp [SignedCore.isBinary,hn] at hg
        · exact ⟨k,hm,hn⟩
      have hh := ih htail
      simp only [SignedCore.binaryCost, List.filter_cons,hg,if_true,List.length_cons] at hh ⊢
      omega
    · have h := List.length_filter_le (p := SignedCore.isBinary) gs
      simp [SignedCore.binaryCost, List.filter_cons,hg]
      omega

end BranchTools

end Part7

section Part8
namespace BranchTools

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
open Lib.Helpers Lib.Helpers.Readers Lib.EdgeFn

variable {m : ℕ} {gs : List Gate} {f : (Fin m → Bool) → Bool} {o : ℕ}

open Classical in
noncomputable def charged (pin : Fin m → Option Bool) (gs : List Gate) : Finset ℕ :=
  (Finset.range gs.length).filter (Fixing.rc pin gs)

lemma chargedMem {pin : Fin m → Option Bool} {p : ℕ} (hr : Fixing.rc pin gs p) :
    p ∈ charged pin gs := by
  classical
  obtain ⟨a,ha,hc⟩ := hr
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (reads_len ha),⟨a,ha,hc⟩⟩

lemma chargedRc {pin : Fin m → Option Bool} {p : ℕ} (hr : p ∈ charged pin gs) :
    Fixing.rc pin gs p := by
  classical
  exact (Finset.mem_filter.mp hr).2

lemma accounted {pin : Fin m → Option Bool} (cl : CleanL m gs) :
    (Fixing.result pin gs).2.length + (charged pin gs).card ≤ gs.length :=
  Fixing.count pin gs cl _ (fun _ => chargedRc)

private lemma fourExact {R : Finset ℕ} {p q r s : ℕ} (hc : R.card ≤ 4)
    (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s)
    (hp : p ∈ R) (hq : q ∈ R) (hr : r ∈ R) (hs : s ∈ R) : R = {p,q,r,s} := by
  have eq : ({p,q,r,s} : Finset ℕ).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hpq,hpr,hps]),
      Finset.card_eq_three.2 ⟨q,r,s,hqr,hqs,hrs,rfl⟩]
  symm
  refine Finset.eq_of_subset_of_card_le ?_ (by omega)
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl|rfl|rfl|rfl <;> assumption

private lemma noCross (L : Least m f gs o) (nc : ∃ x z, f x ≠ f z)
    {y : Fin m} {p q : ℕ} {gp gq : Gate}
    (hp : gs[p]? = some gp) (hq : gs[q]? = some gq)
    (hop : gp.op = GateOp.or) (hoq : gq.op = GateOp.or)
    (hyp : (y : ℕ) ∈ gp.inputs) (hyq : (y : ℕ) ∈ gq.inputs) :
    ¬ Reads gs q (m+p) := by
  intro hr
  obtain ⟨g,hg,hin⟩ := hr
  have eq : g = gq := Option.some.inj (hg.symm.trans hq)
  subst g
  have hi := (twoWire L.hcl hq (by have := y.isLt; omega) hyq hin).2
  have hlt := (L.hcl q gq hq).lt _ hin
  apply L.no_alias nc q (List.getElem?_eq_some_iff.mp hq).1 (m+p) hlt
  intro x
  rw [(vl_bin gs L.hcl x q y (m+p) gq hq hi).1 hoq]
  cases hx : vl gs x y with
  | false => simp [hx]
  | true =>
    have ht : vl gs x (m+p) = true := by
      have hfix : fixBit gp = true := by simp [fixBit,hop]
      rw [← hfix]
      exact vl_abs gs L.hcl x p gp hp (Or.inr hop) y hyp (hx.trans hfix.symm)
    simp [hx,ht]

 

lemma ooRetained (L : Least m f gs o) (nc : ∃ x z, f x ≠ f z)
    (pin : Fin m → Option Bool) (nc' : ∃ x z,
      vl gs (Fixing.inputs pin x) o ≠ vl gs (Fixing.inputs pin z) o)
    {y v : Fin m} {p q e h : ℕ} {gp gq ge : Gate}
    (py : pin y = some true) (hpq : p ≠ q)
    (hp : gs[p]? = some gp) (hq : gs[q]? = some gq)
    (hop : gp.op = GateOp.or) (hoq : gq.op = GateOp.or)
    (hyp : (y : ℕ) ∈ gp.inputs) (hyq : (y : ℕ) ∈ gq.inputs)
    (he : gs[e]? = some ge) (hin : ge.inputs = [(v : ℕ),h] ∨ ge.inputs = [h,(v : ℕ)])
    (hep : e ≠ p) (heq : e ≠ q)
    (x z : Fin m → Bool) (hi : ∀ i, x i = true → z i = true) (zy : z y = true)
    (hh1 : vl gs x h = true) (hh0 : vl gs z h = false)
    (cap : (charged pin gs).card ≤ 4) :
    4 ≤ (charged pin gs).card ∧ ∃ g ∈ (Fixing.result pin gs).2, g.op = GateOp.not := by
  classical
  have ok := L.hcl
  have hpfix : fixBit gp = true := by simp [fixBit,hop]
  have hqfix : fixBit gq = true := by simp [fixBit,hoq]
  have yi := Fixing.input_status pin gs y true py
  have pC := Fixing.rc_absorb pin gs ok hp hyp (yi.trans (congrArg Stat.const hpfix.symm))
  have qC := Fixing.rc_absorb pin gs ok hq hyq (yi.trans (congrArg Stat.const hqfix.symm))
  have pR := chargedMem (Fixing.input_rc pin gs y true py ⟨gp,hp,hyp⟩)
  have qR := chargedMem (Fixing.input_rc pin gs y true py ⟨gq,hq,hyq⟩)
  have hpCross := noCross L nc hp hq hop hoq hyp hyq
  have hqCross := noCross L nc hq hp hoq hop hyq hyp
  obtain ⟨r, hpr, hr⟩ := L.live nc p (List.getElem?_eq_some_iff.mp hp).1 (constOutput pin ok nc' pC)
  have hqr : q ≠ r := fun h => hpCross (h ▸ hr)
  have hrR := chargedMem (rcOfStatus pin hr pC)
  have pG : @good m gs x z (m+p) := by
    unfold good
    intro _
    rw [← hpfix]
    apply vl_abs gs ok z p gp hp (Or.inr hop) y hyp
    rw [vl_input gs z y y.isLt,hpfix]
    exact zy
  have qG : @good m gs x z (m+q) := by
    unfold good
    intro _
    rw [← hqfix]
    apply vl_abs gs ok z q gq hq (Or.inr hoq) y hyq
    rw [vl_input gs z y y.isLt,hqfix]
    exact zy
  have hfall : ¬ @good m gs x z h := fun hgood => Bool.false_ne_true (hh0.symm.trans (hgood hh1))
  have noNot {j : ℕ} {g : Gate} (hn : ¬ ∃ g ∈ (Fixing.result pin gs).2, g.op = GateOp.not)
      (hg : gs[j]? = some g) (hj : j ∉ charged pin gs) : g.op ≠ GateOp.not := by
    intro hop
    exact hn (Fixing.retain_not pin gs ok hg hop (fun hr => hj (chargedMem hr)))
  by_cases common : ∃ u, Reads gs u (m+p) ∧ Reads gs u (m+q)
  · obtain ⟨u,hu,hv⟩ := common
    have hpu : p < u := by have := reads_lt ok hu; omega
    have hqu : q < u := by have := reads_lt ok hv; omega
    obtain ⟨gu,hgu,hguP⟩ := hu
    obtain ⟨gu',hgu',hguQ⟩ := hv
    have heqg : gu' = gu := Option.some.inj (hgu'.symm.trans hgu)
    subst gu'
    obtain ⟨noU,uIn⟩ := twoWire ok hgu (by omega : m+p ≠ m+q) hguP hguQ
    have uC : ∃ b, Fixing.status pin gs (m+u) = Stat.const b := by
      apply Fixing.all_const pin gs ok hgu
      intro a ha
      rcases uIn with h|h <;> simp only [h,List.mem_cons,List.mem_nil_iff,or_false] at ha <;>
        rcases ha with rfl|rfl <;> first | exact pC | exact qC
    obtain ⟨s,hus,hs⟩ := L.live nc u (List.getElem?_eq_some_iff.mp hgu).1 (constOutput pin ok nc' uC)
    have hR := fourExact cap hpq (by omega : p ≠ u) (by omega : p ≠ s)
      (by omega : q ≠ u) (by omega : q ≠ s) (by omega : u ≠ s) pR qR
      (chargedMem (rcOfStatus pin ⟨gu,hgu,hguP⟩ pC)) (chargedMem (rcOfStatus pin hs uC))
    have hcard : (charged pin gs).card = 4 := by
      rw [hR, Finset.card_insert_of_notMem (by simp [hpq,show p ≠ u by omega,show p ≠ s by omega]),
        Finset.card_eq_three.2 ⟨q,u,s,by omega,by omega,by omega,rfl⟩]
    refine ⟨by omega,?_⟩
    by_contra hn
    apply hfall (goodAll ok hi ?_ h)
    intro g hg hgN
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hg
    by_cases hjR : j ∈ charged pin gs
    · rw [hR] at hjR
      simp only [Finset.mem_insert, Finset.mem_singleton] at hjR
      rcases hjR with rfl|rfl|rfl|rfl
      · rw [hp] at hj; cases hj; rw [hop] at hgN; cases hgN
      · rw [hq] at hj; cases hj; rw [hoq] at hgN; cases hgN
      · rw [hgu] at hj; cases hj; exact noU hgN
      · have sC := readRcNot pin ok hj hgN (rcOfStatus pin hs uC)
        obtain ⟨t,hst,ht⟩ := L.live nc j (List.getElem?_eq_some_iff.mp hj).1 (constOutput pin ok nc' sC)
        have htR := chargedMem (rcOfStatus pin ht sC)
        rw [hR] at htR
        simp only [Finset.mem_insert, Finset.mem_singleton] at htR
        omega
    · exact noNot hn hj hjR hgN
  · have sep : ∀ u, Reads gs u (m+p) → ¬ Reads gs u (m+q) := fun u hu hv => common ⟨u,hu,hv⟩
    obtain ⟨s,hqs,hs⟩ := L.live nc q (List.getElem?_eq_some_iff.mp hq).1 (constOutput pin ok nc' qC)
    have hps : p ≠ s := fun h => hqCross (h ▸ hs)
    have hrs : r ≠ s := fun he => sep r hr (he ▸ hs)
    have hR := fourExact cap hpq (by omega : p ≠ r) hps hqr (by omega : q ≠ s) hrs pR qR
      hrR (chargedMem (rcOfStatus pin hs qC))
    have card : (charged pin gs).card = 4 := by
      rw [hR, Finset.card_insert_of_notMem (by simp [hpq,show p ≠ r by omega,hps]),
        Finset.card_eq_three.2 ⟨q,r,s,hqr,by omega,hrs,rfl⟩]
    refine ⟨by omega,?_⟩
    by_contra hn
    let B (w : ℕ) : Prop := (w = m+r ∨ w = m+s) ∧ ∃ b, Fixing.status pin gs w = Stat.const b
    have noE : ∀ j, Reads gs e (m+j) → @good m gs x z (m+j) → False := by
      intro j hj hg
      obtain ⟨g,hg',hmem⟩ := hj
      have hegg : g = ge := Option.some.inj (hg'.symm.trans he)
      subst g
      have hm : m+j = (v : ℕ) ∨ m+j = h := by rcases hin with he|he <;> simpa [he,or_comm] using hmem
      rcases hm with hm|hm
      · have := v.isLt; omega
      · exact hfall (hm ▸ hg)
    have her : e ≠ r := fun h => noE p (h.symm ▸ hr) pG
    have hes : e ≠ s := fun h => noE q (h.symm ▸ hs) qG
    have hB : ¬ B h := by
      rintro ⟨_,hC⟩
      have rE : Reads gs e h := ⟨ge,he,by rcases hin with hi|hi <;> simp [hi]⟩
      have hR' := chargedMem (rcOfStatus pin rE hC)
      rw [hR] at hR'
      simp [hep,heq,her,hes] at hR'
    apply hfall (goodExcept ok B (fun w hw _ => goodInputs ok hi w hw) ?_ h hB)
    intro j g hg hnb ih
    by_cases hjp : j = p
    · subst j; exact pG
    by_cases hjq : j = q
    · subst j; exact qG
    by_cases hjs : j = r ∨ j = s
    · have hknown : ∃ a ∈ g.inputs, (a = m+p ∨ a = m+q) ∧
          (∃ b, Fixing.status pin gs a = Stat.const b) := by
        have hj : Reads gs j (m+p) ∨ Reads gs j (m+q) := by
          rcases hjs with rfl|rfl
          · exact Or.inl hr
          · exact Or.inr hs
        rcases hj with ⟨g',hg',hm⟩|⟨g',hg',hm⟩
        · have heq : g' = g := Option.some.inj (hg'.symm.trans hg)
          subst g'; exact ⟨_,hm,Or.inl rfl,pC⟩
        · have heq : g' = g := Option.some.inj (hg'.symm.trans hg)
          subst g'; exact ⟨_,hm,Or.inr rfl,qC⟩
      obtain ⟨a,ha,hpa,ca⟩ := hknown
      have hnot : g.op ≠ GateOp.not := fun hop => hnb ⟨by omega,readRcNot pin ok hg hop
        (rcOfStatus pin ⟨g,hg,ha⟩ ca)⟩
      apply goodGate ok hg hnot
      intro w hw
      apply ih w hw
      rintro ⟨hwB,cw⟩
      have hne : a ≠ w := by rcases hpa with h|h <;> rcases hwB with h'|h' <;> omega
      have inp := (twoWire ok hg hne ha hw).2
      apply hnb
      refine ⟨by omega,Fixing.all_const pin gs ok hg ?_⟩
      intro i hi
      rcases inp with h|h <;> simp only [h,List.mem_cons,List.mem_nil_iff,or_false] at hi <;>
        rcases hi with rfl|rfl <;> first | exact ca | exact cw
    · have hj : j ∉ charged pin gs := by rw [hR]; simp [hjp,hjq,not_or.mp hjs]
      apply goodGate ok hg (noNot hn hg hj)
      intro w hw
      apply ih w hw
      rintro ⟨_,hC⟩
      exact hj (chargedMem (rcOfStatus pin ⟨g,hg,hw⟩ hC))

end BranchTools

end Part8

section Part9
-- The private-companion swap is the pinned Maj.EdgeFn construction
-- (855573c15c16919a45e24e6c848232997ae176cb, L_meta_10824).
-- Insert after OOAccounting and before the concrete front classification.
namespace BranchTools

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
open Lib.Helpers Lib.Helpers.Readers Lib.EdgeFn

-- The last-output observation also replaces the consumer of RunPNA.pna_out_last.
private lemma negativeOutLast {m : ℕ} {F : (Fin m → Bool) → Bool} {gs : List Gate} {o : ℕ}
    (L : Least m F gs o) (nc : ∃ x z, F x ≠ F z) (hne : 0 < gs.length) :
    o = m + (gs.length - 1) := by
  by_contra hn
  obtain ⟨j,hj,hr⟩ := L.live nc (gs.length-1) (by omega) hn
  have := reads_len hr
  omega

private lemma negativeBinary {m : ℕ} {F : (Fin m → Bool) → Bool} {gs : List Gate}
    {o pn p ph : ℕ} {g : Gate} {y : Fin m}
    (L : Least m F gs o) (sz : gs.length ≤ 16)
    (nc : ∃ x z, F (Function.update x y true) ≠ F (Function.update z y true))
    (x : Fin m → Bool) (hx : F x = false)
    (hz : F (Function.update x y true) = true)
    (hpn : gs[pn]? = some ⟨GateOp.not, [(y : ℕ)]⟩)
    (onlyY : ∀ j, Reads gs j y → j = pn)
    (hp : gs[p]? = some g) (hop : g.op = GateOp.and)
    (hin : g.inputs = [m+pn,m+ph] ∨ g.inputs = [m+ph,m+pn])
    (onlyN : ∀ j, Reads gs j (m+pn) → j = p)
    (hph : ph < gs.length) (onlyH : ∀ j, Reads gs j (m+ph) → j = p)
    (ho : o ≠ m+p)
    (lower : ∀ C : Circuit, FanInTwo C →
      (∀ u : Fin m → Bool, C.eval (List.ofFn u) = F (Function.update u y true)) →
      12 ≤ SignedCore.binaryCost C.gates) : False := by
  classical
  have cl := L.hcl
  obtain ⟨a,b,hab⟩ := nc
  have fnc : ∃ u v, F u ≠ F v := ⟨_,_,hab⟩
  have hpL := (List.getElem?_eq_some_iff.mp hp).1
  have hnMem : m+pn ∈ g.inputs := by rcases hin with h|h <;> simp [h]
  have hhMem : m+ph ∈ g.inputs := by rcases hin with h|h <;> simp [h]
  have hnp : pn < p := by have := (cl p g hp).lt _ hnMem; omega
  have hhp : ph < p := by have := (cl p g hp).lt _ hhMem; omega
  have hnh : pn ≠ ph := by
    intro e
    subst ph
    apply L.no_alias fnc p hpL (m+pn) ((cl p g hp).lt _ hnMem)
    intro u
    rw [vl_gate gs cl u p g hp, hop]
    rcases hin with h|h <;> rw [h] <;> simp [GateOp.eval]
  have outLast := negativeOutLast L fnc (by omega)
  have outY : o ≠ (y : ℕ) := by have := y.isLt; omega
  have outN : o ≠ m+pn := by omega
  have outH : o ≠ m+ph := by omega
  have notVal (u : Fin m → Bool) (hu : u y = true) : vl gs u (m+pn) = false := by
    rw [vl_not gs cl u pn _ hpn y rfl rfl, vl_input gs u y y.isLt, hu] <;> rfl
  let ds := andSwap gs ph y
  have cl' : CleanL m ds := andSwap_clean gs ph y cl hph
  have len : ds.length = gs.length := andSwap_length gs ph y
  have same {j : ℕ} (hj : j ≠ ph) : ds[j]? = gs[j]? := andSwap_get_ne gs ph y j hj
  let pin (i : Fin m) := if i = y then some true else none
  have pinY : pin y = some true := by simp [pin]
  have upd (u : Fin m → Bool) : Fixing.inputs pin u = Function.update u y true := by
    funext i
    by_cases h : i = y <;> simp [pin, Fixing.inputs, Function.update_apply, h]
  have correct (u : Fin m → Bool) : vl ds (Fixing.inputs pin u) o = F (Function.update u y true) := by
    rw [upd, andSwap_agree gs cl p ph (m+pn) g y hph hp hop hin (by omega) onlyH _
      (notVal _ (Function.update_self y true u)) o outH, L.hev]
  have nc' : ∃ u v, vl ds (Fixing.inputs pin u) o ≠ vl ds (Fixing.inputs pin v) o :=
    ⟨a,b,by rw [correct,correct]; exact hab⟩
  obtain ⟨j,fit,ev⟩ := Fixing.witness pin ds cl' o nc'
  have low : 12 ≤ SignedCore.binaryCost (Fixing.result pin ds).2 :=
    lower ⟨(Fixing.result pin ds).2,j⟩ fit (fun u => (ev u).trans (correct u))
  have lc : SignedCore.binaryCost (Fixing.result pin ds).2 ≤ (Fixing.result pin ds).2.length :=
    List.length_filter_le _ _
  have total := accounted (pin:=pin) cl'
  have cap : (charged pin ds).card ≤ 4 := by omega
  let ng : Gate := ⟨GateOp.not, [(y : ℕ)]⟩
  have hng : ds[pn]? = some ng := (same hnh).trans hpn
  have hhg : ds[ph]? = some ng := andSwap_get_eq gs ph y hph
  have hpg : ds[p]? = some g := (same (by omega : p ≠ ph)).trans hp
  have pinC := Fixing.input_status pin ds y true pinY
  have nC : Fixing.status pin ds (m+pn) = Stat.const false := by
    obtain ⟨k,hk⟩ := Fixing.gate_status pin ds cl' hng
    simpa [ng, pinC, simplify, simpNot] using hk
  have nR := chargedMem (Fixing.input_rc pin ds y true pinY ⟨ng,hng,by simp [ng]⟩)
  have hR := chargedMem (Fixing.input_rc pin ds y true pinY ⟨ng,hhg,by simp [ng]⟩)
  have pR := chargedMem (rcOfStatus pin ⟨g,hpg,hnMem⟩ ⟨false,nC⟩)
  have pC := Fixing.rc_absorb pin ds cl' hpg hnMem (by simpa [fixBit,hop] using nC)
  obtain ⟨r,hpr,hr⟩ := L.live fnc p hpL ho
  have transfer {k w : ℕ} (hk : k ≠ ph) (hw : Reads gs k w) : Reads ds k w := by
    obtain ⟨g',hg',hm⟩ := hw
    exact ⟨g',(same hk).trans hg',hm⟩
  have rr := rcOfStatus pin (transfer (by omega : r ≠ ph) hr) pC
  have chargedEq := fourExact cap hnh (by omega : pn ≠ p) (by omega : pn ≠ r)
    (by omega : ph ≠ p) (by omega : ph ≠ r) (by omega : p ≠ r) nR hR pR (chargedMem rr)
  have four : (charged pin ds).card = 4 := by
    rw [chargedEq,Finset.card_insert_of_notMem (by simp [hnh,show pn ≠ p by omega,show pn ≠ r by omega]),
      Finset.card_eq_three.2 ⟨ph,p,r,by omega,by omega,by omega,rfl⟩]
  have rNot {gr : Gate} (hgr : ds[r]? = some gr) : gr.op ≠ GateOp.not := by
    intro hn
    have rC := readRcNot pin cl' hgr hn rr
    have hrL : r < gs.length := reads_len hr
    obtain ⟨s,hrs,hs⟩ := L.live fnc r hrL (constOutput pin cl' nc' rC)
    have hsR := chargedMem (rcOfStatus pin (transfer (by omega : s ≠ ph) hs) rC)
    rw [chargedEq] at hsR
    simp only [Finset.mem_insert,Finset.mem_singleton] at hsR
    omega
  have retained : ∃ g' ∈ (Fixing.result pin ds).2, g'.op = GateOp.not := by
    by_contra hn
    let z := Function.update x y true
    have zy : z y = true := Function.update_self y true x
    -- Backtrack a rise past binary gates; the three masked wires cannot
    -- transmit it. Equivalently, reverse the order test on all unmasked wires.
    let bad (w : ℕ) := w = (y : ℕ) ∨ w = m+pn ∨ w = m+ph
    have hy1 : vl gs z o = true := (L.hev z).trans hz
    have hy0 : vl gs x o = false := (L.hev x).trans hx
    have hfail : ¬ @good m gs z x o :=
      fun hg => Bool.false_ne_true (hy0.symm.trans (hg hy1))
    apply hfail
    refine goodExcept cl bad ?_ ?_ o (fun h => h.elim outY (fun h' => h'.elim outN outH))
    · intro w hw hbad
      have hwy : (⟨w,hw⟩ : Fin m) ≠ y := fun h => hbad (Or.inl (congrArg Fin.val h))
      unfold good
      rw [vl_input _ _ _ hw,vl_input _ _ _ hw]
      simpa [z,Function.update_apply,hwy]
    · intro k g' hg' hbad ih
      by_cases hkp : k = p
      · subst k
        have abs : vl gs z (m+p) = false := by
          rw [(vl_bin gs cl z p (m+pn) (m+ph) g hp hin).2 hop, notVal z zy] <;> rfl
        unfold good
        simp [abs]
      have hkn : k ≠ pn := fun e => hbad (Or.inr (Or.inl (by rw [e])))
      have hkh : k ≠ ph := fun e => hbad (Or.inr (Or.inr (by rw [e])))
      have hgD := (same hkh).trans hg'
      have op : g'.op ≠ GateOp.not := by
        intro hnot
        by_cases hkr : k = r
        · subst k; exact rNot hgD hnot
        refine hn (Fixing.retain_not pin ds cl' hgD hnot ?_)
        intro rc
        have hm := chargedMem rc
        rw [chargedEq] at hm
        simpa [hkn,hkh,hkp,hkr] using hm
      apply goodGate cl hg' op
      intro w hw
      apply ih w hw
      rintro (rfl|rfl|rfl)
      · exact hkn (onlyY k ⟨g',hg',hw⟩)
      · exact hkp (onlyN k ⟨g',hg',hw⟩)
      · exact hkp (onlyH k ⟨g',hg',hw⟩)
  have := binaryShort _ retained
  omega

end BranchTools

end Part9

section Part10
namespace Twin

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
open Lib.Helpers Lib.Helpers.Readers Lib.EdgeFn Lib.Helpers.PermInputs
open BranchTools

abbrev marked : Finset (Fin 10) := {0,1}
abbrev other (y : Fin 10) : Fin 10 := if y = 0 then 1 else 0

theorem pairCases {y : Fin 10} (hy : y ∈ marked) :
    (y = 0 ∧ other y = 1) ∨ (y = 1 ∧ other y = 0) := by
  simp only [marked,Finset.mem_insert,Finset.mem_singleton] at hy
  rcases hy with rfl|rfl <;> decide

theorem nc (y : Fin 10) (hy : y ∈ marked) : ∀ b : Bool,
    ∃ x x' : Fin 10 → Bool, F (Function.update x y b) ≠ F (Function.update x' y b) := by
  intro b
  rcases pairCases hy with ⟨rfl,_⟩|⟨rfl,_⟩ <;> cases b <;>
    exact ⟨fun _ => false,fun i => decide (i = 2 ∨ i = 5),by decide⟩

theorem ncF : ∃ x x' : Fin 10 → Bool, F x ≠ F x' :=
  ⟨fun _ => false,fun i => decide (i = 2 ∨ i = 5),by decide⟩

theorem ncH (y : Fin 10) (hy : y ∈ marked) :
    ∃ x x' : Fin 10 → Bool, OOState.ff F y (other y) x ≠ OOState.ff F y (other y) x' := by
  rcases pairCases hy with ⟨rfl,_⟩|⟨rfl,_⟩ <;>
    exact ⟨fun _ => false,fun i => decide (i = 2 ∨ i = 5),by decide⟩

theorem dependsWithTwin (y : Fin 10) (hy : y ∈ marked) :
    ∃ x : Fin 10 → Bool, x y = true ∧ F (Function.update x (other y) (!x (other y))) ≠ F x := by
  rcases pairCases hy with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact ⟨fun i => decide (i = 0),by decide⟩
  · exact ⟨fun i => decide (i = 1),by decide⟩

theorem deep : DeepHyp F marked := by
  refine ⟨nc,?_,?_,?_,by decide⟩
  · intro y hy z hz hne
    simp only [marked,Finset.mem_insert,Finset.mem_singleton] at hy hz
    rcases hy with rfl|rfl <;> rcases hz with rfl|rfl
    · exact (hne rfl).elim
    · rintro ⟨a,b,hab⟩
      have h0 := hab (fun _=>false)
      have h9 := hab (fun i=>decide (i=9))
      cases a <;> cases b <;> revert h0 h9 <;> decide
    · rintro ⟨a,b,hab⟩
      have h0 := hab (fun _=>false)
      have h9 := hab (fun i=>decide (i=9))
      cases a <;> cases b <;> revert h0 h9 <;> decide
    · exact (hne rfl).elim
  · intro y hy x hfalse
    by_cases h : y = 0
    · subst y
      let z := set2 x 0 false 1 (!x 9)
      refine ⟨z,fun i hi => ?_,by simp [z,set2],?_,?_⟩
      · have hi' : i ≠ 0 ∧ i ≠ 1 := by simpa [marked] using hi
        simp [z,set2,Function.update_of_ne hi'.1,Function.update_of_ne hi'.2]
      · have ok : ∀ x : Fin 10 → Bool, F (zeroOn marked x) = false →
            F (set2 x 0 false 1 (!x 9)) = false := by decide +kernel
        exact ok x hfalse
      · have ok : ∀ x : Fin 10 → Bool,
            F (Function.update (set2 x 0 false 1 (!x 9)) 0 true) = true := by decide +kernel
        exact ok x
    · have h1 : y = 1 := by simpa [marked,h] using hy
      subst y
      let z := set2 x 1 false 0 (!x 9)
      refine ⟨z,fun i hi => ?_,by simp [z,set2],?_,?_⟩
      · have hi' : i ≠ 0 ∧ i ≠ 1 := by simpa [marked] using hi
        simp [z,set2,Function.update_of_ne hi'.1,Function.update_of_ne hi'.2]
      · have ok : ∀ x : Fin 10 → Bool, F (zeroOn marked x) = false →
            F (set2 x 1 false 0 (!x 9)) = false := by decide +kernel
        exact ok x hfalse
      · have ok : ∀ x : Fin 10 → Bool,
            F (Function.update (set2 x 1 false 0 (!x 9)) 1 true) = true := by decide +kernel
        exact ok x
  · decide +kernel

private theorem ifOn (y : Fin 10) (hy : y ∈ marked) (x : Fin 10 → Bool)
    (h : x y = true ∨ x 9 = true) : F (Function.update x (other y) true) = true := by
  rcases pairCases hy with ⟨rfl,_⟩|⟨rfl,_⟩
  all_goals revert x; decide +kernel

private theorem baseFalse (y : Fin 10) (hy : y ∈ marked) (x : Fin 10 → Bool)
    (hf : F x = false) (hy0 : x y = false) (hz0 : x 9 = false) :
    F (Function.update (Function.update x (other y) false) y true) = false := by
  rcases pairCases hy with ⟨rfl,_⟩|⟨rfl,_⟩
  all_goals revert x; decide +kernel

lemma orTailImpossible {gs : List Gate} {o p q : ℕ} {g : Gate} {y : Fin 10}
    (L : Least 10 F gs o) (hy : y ∈ marked)
    (hg : gs[p]? = some g) (hop : g.op = GateOp.or)
    (hin : g.inputs = [(y : ℕ),q] ∨ g.inputs = [q,(y : ℕ)]) : ¬ TailOK 10 F gs p := by
  rintro ⟨g', hg', hop' | ⟨-,below⟩⟩
  · rw [hg] at hg'; cases hg'; rw [hop] at hop'; cases hop'
  · rw [hg] at hg'; cases hg'
    have on (x : Fin 10 → Bool) : F (Function.update x y true) = true := by
      apply below
      rw [(vl_bin gs L.hcl _ p y q g hg hin).1 hop,vl_input gs _ y y.isLt]
      simp
    obtain ⟨x,z,hn⟩ := nc y hy true
    exact hn ((on x).trans (on z).symm)

lemma outputNeInput {gs : List Gate} {o : ℕ} {y : Fin 10}
    (L : Least 10 F gs o) (hy : y ∈ marked) : o ≠ (y : ℕ) := by
  intro ho
  obtain ⟨x,z,hn⟩ := nc y hy true
  apply hn
  rw [← L.hev,← L.hev,ho,vl_input gs _ y y.isLt,vl_input gs _ y y.isLt]
  simp

lemma companionFall {gs : List Gate} {o e h t : ℕ} {g : Gate} {y : Fin 10}
    (L : Least 10 F gs o) (hy : y ∈ marked)
    (ht : TailGE 10 F gs t) (hmax : ∀ ds j s, Least 10 F ds j → TailGE 10 F ds s → s ≤ t)
    (he : gs[e]? = some g) (ho : g.op = GateOp.or)
    (hin : g.inputs = [(other y : ℕ),h] ∨ g.inputs = [h,(other y : ℕ)])
    (eonly : ∀ j, Reads gs j (other y) → j = e) :
    ∃ x z : Fin 10 → Bool, (∀ i, x i = true → z i = true) ∧ z y = true ∧
      vl gs x h = true ∧ vl gs z h = false := by
  let v := other y
  have hv : v ∈ marked := by rcases pairCases hy with ⟨_,h⟩|⟨_,h⟩ <;> simp [v,h,marked]
  have hne : y ≠ v := by rcases pairCases hy with ⟨h,h'⟩|⟨h,h'⟩ <;> simp [v,h,h']
  have hhr : h ∈ g.inputs := by rcases hin with he|he <;> simp [he]
  have hlt : h < 10 + e := (L.hcl e g he).lt h hhr
  have hva : h ≠ (v : ℕ) := by
    intro eq
    apply L.no_alias ncF e (List.getElem?_eq_some_iff.mp he).1 v (by have := v.isLt; omega)
    intro x
    rw [(vl_bin gs L.hcl x e v h g he hin).1 ho,eq,Bool.or_self]
  have adj (x : Fin 10 → Bool) (b : Bool) {w : ℕ} (hw : w < 10+e) (hn : w ≠ (v : ℕ)) :
      vl gs (Function.update x v b) w = vl gs x w := by
    refine agree_B gs L.hcl (Function.update x v b) x (fun u => u = (v : ℕ)) (10+e) ?_ ?_ w hw hn
    · intro i hi hnv
      rw [vl_input _ _ _ hi,vl_input _ _ _ hi,Function.update_of_ne]
      exact fun h => hnv (congrArg Fin.val h)
    · intro j g' hgj hj _ hr _
      obtain ⟨a,ha,rfl⟩ := hr
      have := eonly j ⟨g',hgj,ha⟩
      omega
  have absorbed (x : Fin 10 → Bool) (b : Bool) (hh : vl gs x h = true) :
      F (Function.update x v b) = F x := by
    rw [← L.hev,← L.hev]
    refine agree_B gs L.hcl (Function.update x v b) x (fun u => u = (v : ℕ)) (o+1)
      ?_ ?_ o (by omega) (outputNeInput L hv)
    · intro i hi hnv
      rw [vl_input _ _ _ hi,vl_input _ _ _ hi,Function.update_of_ne]
      exact fun h => hnv (congrArg Fin.val h)
    · intro j g' hgj _ _ hr _
      obtain ⟨a,ha,rfl⟩ := hr
      have heq := eonly j ⟨g',hgj,ha⟩
      subst j
      rw [he] at hgj
      cases hgj
      rw [(vl_bin gs L.hcl _ e v h g he hin).1 ho,
        (vl_bin gs L.hcl _ e v h g he hin).1 ho,adj x b hlt hva,hh]
      simp
  have exposed : ∃ x : Fin 10 → Bool, vl gs x h = true ∧ F x = false := by
    by_contra! hn
    have below : ∀ x, vl gs x h = true → F x = true := by
      intro x hx
      have hh := hn x hx
      cases hx' : F x <;> simp_all
    obtain ⟨L',grow⟩ := stmtLift 10 F gs o e v h g L ncF he ho hin below
    have big := hmax _ _ (t+1) L' (grow (orTailImpossible L hv he ho hin) _ ht)
    omega
  obtain ⟨w,hw,hF⟩ := exposed
  have w0 : w y = false ∧ w 9 = false := by
    by_contra! bad
    have on : w y = true ∨ w 9 = true := by
      cases h : w y
      · right
        cases h9 : w 9
        · exact (bad h h9).elim
        · rfl
      · exact Or.inl rfl
    have h1 := ifOn y hy w on
    exact Bool.false_ne_true (hF.symm.trans ((absorbed w true hw).symm.trans h1))
  let x := Function.update w v false
  let z := Function.update x y true
  have z1 : z y = true := by simp [z]
  refine ⟨x,z,fun i hi => ?_,z1,?_,?_⟩
  · by_cases e : i = y <;> simp [z,Function.update_apply,e,hi]
  · rw [adj w false hlt hva]; exact hw
  · by_contra! hz
    have hhz : vl gs z h = true := by cases h : vl gs z h <;> simp_all
    have b := baseFalse y hy w hF w0.1 w0.2
    have u := ifOn y hy z (Or.inl z1)
    have eq := absorbed z true hhz
    change F z = false at b
    exact Bool.false_ne_true (b.symm.trans (eq.symm.trans u))

end Twin

end Part10

section Part11
namespace TriangleProof
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Lib.Helpers Lib.Helpers.Readers
-- Reader classification adapted from RunAsm5 at 855573c15c16919a45e24e6c848232997ae176cb.
 
theorem asm_two_or {n : ℕ} {f : (Fin (n + 1) → Bool) → Bool} {gs : List Gate} {o : ℕ}
    (L : Least (n + 1) f gs o) (i : Fin (n + 1))
    (hnc : ∀ b : Bool, ∃ x y : Fin (n + 1) → Bool,
      f (Function.update x i b) ≠ f (Function.update y i b))
    (p q : ℕ) (hpq : p ≠ q) (gp gq : Gate) (hgp : gs[p]? = some gp) (hip : (i : ℕ) ∈ gp.inputs)
    (hgq : gs[q]? = some gq) (hiq : (i : ℕ) ∈ gq.inputs) :
    Drop f i false 3 gs.length ∨ (gp.op = GateOp.or ∧ gq.op = GateOp.or) := by
  have hp : Reads gs p i := ⟨gp, hgp, hip⟩
  have hq : Reads gs q i := ⟨gq, hgq, hiq⟩
  have cp := isC_reader L.hcl i p gp hgp hip
  have cq := isC_reader L.hcl i q gq hgq hiq
  by_cases hnp : gp.op = GateOp.not
  · exact Or.inl (L.third i false (hnc false) p q hpq hp hq (cp false (Or.inl hnp)))
  by_cases hnq : gq.op = GateOp.not
  · exact Or.inl (L.third i false (hnc false) q p (Ne.symm hpq) hq hp (cq false (Or.inl hnq)))
  have hor : ∀ g : Gate, fixBit g = true → g.op = GateOp.or := by
    intro g h
    unfold fixBit at h
    revert h
    cases g.op <;> simp
  by_cases hfb : fixBit gp = fixBit gq
  · cases hc : fixBit gp
    · exact Or.inl ((L.fourth i false (hnc false) p q hpq hp hq
        (cp false (Or.inr hc.symm)) (cq false (Or.inr (by rw [← hfb, hc])))).mono
        (by norm_num) le_rfl)
    · exact Or.inr ⟨hor gp hc, hor gq (by rw [← hfb, hc])⟩
  · left
    by_cases hb : false = fixBit gp
    · exact L.third i false (hnc false) p q hpq hp hq (cp false (Or.inr hb))
    · have hb' : false = fixBit gq := by
        revert hb hfb
        cases fixBit gp <;> cases fixBit gq <;> simp
      exact L.third i false (hnc false) q p (Ne.symm hpq) hq hp (cq false (Or.inr hb'))
end TriangleProof

end Part11

section Part12
namespace TriangleProof

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Lib.Helpers Lib.Helpers.Readers Lib.EdgeFn Lib.Helpers.PermInputs Lib.Helpers.Forest
open Twin BranchTools

abbrev HLower := ∀ y ∈ marked, ∀ s, HasCircuitSize 10 (OOState.ff F y (other y)) s → 13 ≤ s
abbrev TLower := ∀ y ∈ marked, ∀ C : Circuit, FanInTwo C →
  (∀ x : Fin 10 → Bool, C.eval (List.ofFn x) = F (Function.update x y true)) →
  12 ≤ SignedCore.binaryCost C.gates

private lemma other_ne (y : Fin 10) (hy : y ∈ marked) : y ≠ other y := by
  rcases pairCases hy with ⟨h,h'⟩|⟨h,h'⟩ <;> simp [h,h']

private lemma falseBound (hl : HLower) (y : Fin 10) (hy : y ∈ marked) (s : ℕ)
    (hs : HasCircuitSize 10 (fun x => F (Function.update x y false)) s) : 14 ≤ s := by
  by_contra! hbad
  obtain ⟨C,hc,hsz,hf⟩ := hs
  let G (x : Fin 10 → Bool) := F (Function.update x y false)
  have ht : HasCircuitSize 10 G (12+1) := ⟨C,hc,by omega,hf⟩
  have dep : Dep G (other y) := by
    dsimp [Dep,G]
    rcases pairCases hy with ⟨rfl,_⟩|⟨rfl,_⟩ <;> exact ⟨fun i => decide (i=9),by decide⟩
  have nc' : ∃ x x' : Fin 10 → Bool,
      G (Function.update x (other y) false) ≠ G (Function.update x' (other y) false) := by
    dsimp [G]
    rcases pairCases hy with ⟨rfl,_⟩|⟨rfl,_⟩ <;>
      exact ⟨fun _ => false,fun i => decide (i = 2 ∨ i = 5),by decide⟩
  have heq : (fun x => G (Function.update x (other y) false)) = OOState.ff F y (other y) := by
    funext x
    rcases pairCases hy with ⟨rfl,_⟩|⟨rfl,_⟩ <;> revert x <;> decide +kernel
  have hc' := one_gate_at 9 G (other y) false 12 dep nc' ht
  have := hl y hy 12 (heq ▸ hc')
  omega

private def initJoint {gs : List Gate} {o : ℕ} (L : Least 10 F gs o) (y : Fin 10) :
    OOState.JointFalse F gs o y (other y) := by
  let pn (i : Fin 10) := if i=y ∨ i=other y then some false else none
  have eq (x : Fin 10 → Bool) : Fixing.inputs pn x = set2 x y false (other y) false := OOState.pin_getD x y (other y)
  refine ⟨fun w b => Fixing.status pn gs w = Stat.const b, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Fixing.input_status pn gs y false (by simp [pn])
  · exact Fixing.input_status pn gs (other y) false (by simp [pn])
  · intro p g hg ho w hw hc
    have hb : fixBit g = false := by simp [fixBit,ho]
    exact Fixing.rc_absorb pn gs L.hcl hg hw (by rw [hb]; exact hc)
  · intro p g hg hc
    exact Fixing.all_const pn gs L.hcl hg hc
  · intro w b hc x
    have h := Fixing.result_eval pn gs L.hcl x w
    change Fixing.status pn gs w = Stat.const b at hc
    rw [hc,eq] at h
    exact h.symm
  · intro hnc S hS
    have hx : ∃ x z, vl gs (Fixing.inputs pn x) o ≠ vl gs (Fixing.inputs pn z) o := by
      obtain ⟨x,z,hn⟩ := hnc
      exact ⟨x,z,by rw [eq,eq,L.hev,L.hev]; exact hn⟩
    obtain ⟨s,sz,hs⟩ := Fixing.save pn gs L.hcl o hx S (by
      intro p hp
      obtain ⟨w,b,hr,hb⟩ := hS p hp; exact ⟨w,hr,b,hb⟩)
    have heq : (fun x => vl gs (Fixing.inputs pn x) o) = OOState.ff F y (other y) := by
      funext x; rw [eq,L.hev]
    exact ⟨s,sz,heq ▸ hs⟩

private lemma excludeOO (hH : HLower) (hT : TLower) {gs : List Gate} {o t : ℕ}
    (L : Least 10 F gs o) (sz : gs.length ≤ 16)
    (ht : TailGE 10 F gs t) (hm : ∀ ds j s, Least 10 F ds j → TailGE 10 F ds s → s ≤ t)
    {y : Fin 10} (hy : y ∈ marked) {p q : ℕ} (hpq : p ≠ q)
    {gp gq : Gate} (hp : gs[p]? = some gp) (hq : gs[q]? = some gq)
    (hop : gp.op = GateOp.or) (hoq : gq.op = GateOp.or) (hyp : (y : ℕ) ∈ gp.inputs) (hyq : (y : ℕ) ∈ gq.inputs) : False := by
  have hno : ¬ ∃ s, s + 4 ≤ gs.length ∧ HasCircuitSize 10 (OOState.ff F y (other y)) s := by
    rintro ⟨s,sz',hs⟩
    have := hH y hy s hs
    omega
  obtain ⟨e,hep,heq,he',heOnly⟩ := OOState.uniqueOtherOr L (initJoint L y) (other_ne y hy)
    (ncH y hy) (dependsWithTwin y hy) hno hpq ⟨gp,hp,hop,hyp⟩ ⟨gq,hq,hoq,hyq⟩
  obtain ⟨g,he,hor,hr⟩ := he'
  obtain ⟨h,_,hin⟩ := positiveInputs L.hcl he hor hr
  obtain ⟨x,z,hi,zy,hx,hz⟩ := companionFall L hy ht hm he hor hin heOnly
  let pn (i : Fin 10) := if i=y then some true else none
  have upd (x : Fin 10 → Bool) : Fixing.inputs pn x = Function.update x y true := by
    funext i; by_cases h : i=y <;> simp [pn,Fixing.inputs,h,Function.update_apply]
  have hnc : ∃ x z, vl gs (Fixing.inputs pn x) o ≠ vl gs (Fixing.inputs pn z) o := by
    obtain ⟨x,z,hn⟩ := nc y hy true
    exact ⟨x,z,by rw [upd,upd,L.hev,L.hev]; exact hn⟩
  obtain ⟨j,fit,ev⟩ := Fixing.witness pn gs L.hcl o hnc
  have lb : 12 ≤ SignedCore.binaryCost (Fixing.result pn gs).2 :=
    hT y hy ⟨(Fixing.result pn gs).2,j⟩ fit (fun x => by rw [ev x,upd,L.hev])
  have lc : SignedCore.binaryCost (Fixing.result pn gs).2 ≤ (Fixing.result pn gs).2.length :=
    List.length_filter_le _ _
  have total := accounted (pin:=pn) L.hcl
  obtain ⟨four,kept⟩ := ooRetained L ncF pn hnc (by simp [pn]) hpq hp hq hop hoq hyp hyq he hin
    hep heq x z hi zy hx hz (by omega)
  have := binaryShort _ kept
  omega

private lemma frontNegative (hT : TLower) {gs : List Gate} {o pm ph pn : ℕ}
    (L : Least 10 F gs o) (sz : gs.length ≤ 16) {y : Fin 10} (hy : y ∈ marked)
    (hOne : OneReader marked gs) {g : Gate} (hg : gs[pm]? = some g) (hop : g.op = GateOp.and)
    (hin : g.inputs = [10+pn,10+ph] ∨ g.inputs = [10+ph,10+pn])
    (pnNot : gs[pn]? = some ⟨GateOp.not,[(y : ℕ)]⟩)
    (hph : ph < gs.length) (honly : ∀ j, Reads gs j (10+ph) → j = pm) (hno : o ≠ 10+pm) : False := by
  let x : Fin 10 → Bool := fun i => decide (i = other y)
  have hx : F x = false := by
    rcases pairCases hy with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
  have hz : F (Function.update x y true) = true := by
    rcases pairCases hy with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
  have eh : ∀ j, Reads gs j y → j = pn := fun j hj =>
    hOne.1 y hy j pn hj ⟨_,pnNot,by simp⟩
  have nh : ∀ j, Reads gs j (10+pn) → j = pm := fun j hj =>
    hOne.2 y hy pn pnNot j pm hj ⟨g,hg,by rcases hin with h|h <;> simp [h]⟩
  exact BranchTools.negativeBinary L sz (nc y hy true) x hx hz pnNot eh hg hop hin nh hph honly hno (hT y hy)

-- Keep the maximizing tail witness through the front classification.
private lemma maxShape (s : ℕ) (hs : HasCircuitSize 10 F s) :
    ∃ (gs : List Gate) (o t : ℕ), Least 10 F gs o ∧ gs.length ≤ s ∧ TailGE 10 F gs t ∧
      (∀ ds j k, Least 10 F ds j → TailGE 10 F ds k → k ≤ t) ∧
      (¬ OneReader marked gs ∨
        ∃ (p : ℕ) (g : Gate) (y : Fin 10) (l h : ℕ), Front marked gs p g y l h ∧
          g.op = GateOp.and ∧ 10 ≤ h ∧ o ≠ 10+p ∧ ∀ j, Reads gs j h → j = p) := by
  classical
  have hne : marked.Nonempty := ⟨0,by simp [marked]⟩
  obtain ⟨gs0,o0,L0,hs0⟩ := exists_least 10 F s ncF hs
  let P (k : ℕ) := ∃ ds j, Least 10 F ds j ∧ TailGE 10 F ds k
  have p0 : P 0 := ⟨gs0,o0,L0,TailGE.zero _ _ _⟩
  have hb : ∀ k, P k → k ≤ gs0.length := by
    rintro k ⟨ds,j,he,hk⟩
    exact (least_len he L0) ▸ hk.le
  let M := Nat.findGreatest P gs0.length
  obtain ⟨gs,o,L,ht⟩ : P M := Nat.findGreatest_spec (Nat.zero_le _) p0
  have hM : ∀ k, P k → k ≤ M := fun k h => Nat.le_findGreatest (hb k h) h
  refine ⟨gs,o,M,L,by rw [least_len L L0]; exact hs0,ht,
    fun ds j k ld td => hM k ⟨ds,j,ld,td⟩,?_⟩
  by_contra stop
  push Not at stop
  obtain ⟨hone,hnoand⟩ := stop
  obtain ⟨p,g,y,l,h,hf,ho⟩ := stmtFront 9 F marked gs o deep hne L hone
  have hw := stmtWin 9 F marked gs o p g y l h deep L hone hf
  obtain ⟨hg,hor,hin,-,-,-⟩ := id hf
  rcases hor with hand | hor
  · obtain ⟨below,hh⟩ := hw.2 hand
    obtain ⟨t,hr,hne⟩ := hnoand p g y l h hf hand hh ho
    obtain ⟨r,g',q,hrp,hg',hand',hin',-⟩ := stmtTwo stmtExch stmtWin 9 F marked gs o p g y l h
      deep L hone hf hand ⟨t,hne,hr⟩
    have big : P (M+2) := by
      rcases lt_or_gt_of_ne hrp with hl|hl
      · obtain ⟨ds,j,ld,td⟩ := stmtXMove 10 F gs o r p q l h g' g L ncF hl hg' hand' hin'
          hg hand hin below
        exact ⟨ds,j,ld,td M ht⟩
      · obtain ⟨ds,j,ld,td⟩ := stmtXMove 10 F gs o p r l q h g g' L ncF hl hg hand hin
          hg' hand' hin' below
        exact ⟨ds,j,ld,td M ht⟩
    have := hM _ big
    omega
  · obtain ⟨ld,td⟩ := stmtLift 10 F gs o p l h g L ncF hg hor hin (hw.1 hor)
    have := hM (M+1) ⟨_,_,ld,td (not_tailOK_or deep L hf hor) M ht⟩
    omega

theorem lower (hH : HLower) (hT : TLower) (s : ℕ)
    (hs : HasCircuitSize 10 F s) : 17 ≤ s := by
  by_contra! hsmall
  obtain ⟨gs,o,t,L,hlen,ht,hM,shape⟩ := maxShape s hs
  have sz : gs.length ≤ 16 := by omega
  have noThree (y : Fin 10) (hy : y ∈ marked) (hd : Drop F y false 3 gs.length) : False := by
    obtain ⟨k,ks,hk⟩ := hd
    have := falseBound hH y hy k hk
    omega
  by_cases hone : OneReader marked gs
  · obtain ⟨p,g,y,l,h,hfront,hop,hh,ho,honly⟩ := shape.resolve_left (fun h => h hone)
    obtain ⟨hg,_,hin,hy,hlit,_⟩ := hfront
    obtain ⟨ph,rfl⟩ : ∃ ph, h = 10+ph := ⟨h-10,by omega⟩
    have hp := (List.getElem?_eq_some_iff.mp hg).1
    have hhr : Reads gs p (10+ph) := ⟨g,hg,by rcases hin with h|h <;> simp [h]⟩
    have hlt := reads_lt L.hcl hhr
    have ho' : o ≠ 10+ph := by rw [negativeOutLast L ncF (by omega)]; omega
    rcases hlit with e|⟨pn,rfl,hpn⟩
    · have h := stmtAnd 9 F gs o p ph l g y L (nc y hy) (deepHyp_dep deep hy) hg hop hin
        (Or.inl e) (by omega) honly ho ho'
      exact noThree y hy (h.1 e)
    · exact frontNegative hT L sz hy hone hg hop hin hpn (by omega) honly ho
  · simp only [OneReader,not_and_or] at hone
    push Not at hone
    rcases hone with ⟨y,hy,p,q,hp,hq,hne⟩|⟨y,hy,pn,hpn,p,q,hp,hq,hne⟩
    · obtain ⟨gp,hgp,hip⟩ := hp
      obtain ⟨gq,hgq,hiq⟩ := hq
      rcases asm_two_or L y (nc y hy) p q hne gp gq hgp hip hgq hiq with h|⟨h1,h2⟩
      · exact noThree y hy h
      · exact excludeOO hH hT L sz ht hM hy hne hgp hgq h1 h2 hip hiq
    · exact noThree y hy (L.not_two_readers y (nc y hy) pn _ hpn rfl (by simp) p q hne hp hq).1

end TriangleProof

end Part12

section PartH
-- False-twin cofactor certificate comes from the accepted L_meta_8533 at 855573c15c16919a45e24e6c848232997ae176cb.
-- From PR 12665 by brianstrauch, with grouped block checks and a smaller separating sample set.
-- The finite circuit verification framework is adapted from dsgallups and the authors of
-- PEqualNP/Outside/L_meta_1665.lean and L_meta_1667.lean under Apache-2.0.
namespace HCert
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 512
def zero : Sig := 0
def one : Sig := BitVec.allOnes 512
def neg (a : Sig) : Sig := ~~~a
def bin (d : Bool) (a b : Sig) : Sig := if d then a ||| b else a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
private theorem bin_comm (d : Bool) (a b : Sig) : bin d a b = bin d b a := by
  cases d <;> simp [bin,BitVec.and_comm,BitVec.or_comm]

def Live (target : Sig) : Nat → Nat → Finset Sig → Prop
  | 0,t,S => t = 0 ∧ proper target ∧ S = {target}
  | k+1,t,S => (∃ (u : Nat) (U : Finset Sig) (a : Sig), t = u+1 ∧ S = insert a U ∧ proper a ∧
        neg a ∉ insert a U ∧ Live target k u (insert (neg a) U)) ∨
      (∃ (U : Finset Sig) (a b : Sig) (d : Bool), S = insert a (insert b U) ∧ proper a ∧ proper b ∧
        a ≠ b ∧ bin d a b ∉ insert a (insert b U) ∧ Live target k t (insert (bin d a b) U))
theorem Live.stop {target : Sig} (hp : proper target) : Live target 0 0 {target} := ⟨rfl,hp,rfl⟩
theorem Live.unary {target : Sig} {k t : Nat} {U : Finset Sig} {a : Sig} (ha : proper a)
    (hfresh : neg a ∉ insert a U) (tail : Live target k t (insert (neg a) U)) :
    Live target (k+1) (t+1) (insert a U) := Or.inl ⟨t,U,a,rfl,rfl,ha,hfresh,tail⟩
theorem Live.binary {target : Sig} {k t : Nat} {U : Finset Sig} {a b : Sig} {d : Bool}
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live target k t (insert (bin d a b) U)) :
    Live target (k+1) t (insert a (insert b U)) := Or.inr ⟨U,a,b,d,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {target : Sig} {motive : ∀ (k t : Nat) (S : Finset Sig), Live target k t S → Prop}
    (stop : ∀ (hp : proper target), motive 0 0 {target} (Live.stop hp))
    (unary : ∀ {k t : Nat} {U : Finset Sig} {a : Sig} (ha : proper a)
      (hfresh : neg a ∉ insert a U) (tail : Live target k t (insert (neg a) U)),
      motive _ _ _ tail → motive _ _ _ (Live.unary ha hfresh tail))
    (binary : ∀ {k t : Nat} {U : Finset Sig} {a b : Sig} {d : Bool}
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live target k t (insert (bin d a b) U)),
      motive _ _ _ tail → motive _ _ _ (Live.binary ha hb hab hfresh tail))
    {k t : Nat} {S : Finset Sig} (h : Live target k t S) : motive k t S h := by
  induction k generalizing t S with
  | zero =>
    obtain ⟨rfl,hp,rfl⟩ := h
    exact stop hp
  | succ k ih =>
    have hh := h
    rcases hh with ⟨u,U,a,rfl,rfl,ha,hf,tl⟩ | ⟨U,a,b,d,rfl,ha,hb,hab,hf,tl⟩
    · exact unary ha hf tl (ih tl)
    · exact binary ha hb hab hf tl (ih tl)

private lemma live_proper {k t S} (h : Live target k t S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => simpa using hp
  | unary ha hf _ ih => simpa using And.intro ha (fun a h => ih a (Finset.mem_insert_of_mem h))
  | binary ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩

private lemma live_size {k t S} (h : Live target k t S) : t ≤ k ∧ S.card+t ≤ k+1 := by
  induction h using Live.ind with
  | stop hp => simp
  | @unary k t U a ha hf _ ih =>
    have hu : neg a ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hu] at ih
    have hc := Finset.card_insert_le a U
    exact ⟨by omega,by omega⟩
  | @binary k t U a b d ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    exact ⟨by omega,by omega⟩

def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (bin false) one
  | .or => xs.foldr (bin true) zero
  | .not => neg (xs.headD zero)
  | _ => zero

def execute (gs : List Gate) (w : List Sig) : List Sig :=
  gs.foldl (fun l g => l ++ [gv l g]) w

def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v

private lemma get_rep (w : List Sig) (i : Nat) : represented w (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact Or.inr (fun h => h.1 rfl)
  | some a => exact Or.inl (List.mem_of_getElem? h)

private lemma bin_laws (a : Sig) :
    bin false a one = a ∧ bin true a zero = a ∧
    bin false a zero = zero ∧ bin true a one = one ∧
    bin false a a = a ∧ bin true a a = a := by
  simp only [bin,one,zero,Bool.false_eq_true,ite_false,ite_true,BitVec.and_allOnes,BitVec.or_zero,BitVec.and_zero,BitVec.or_allOnes,BitVec.and_self,BitVec.or_self,and_self] <;> simp

private lemma neg_laws : neg zero = one ∧ neg one = zero := by simp [neg,zero,one]

private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz,ho⟩),hz,ho⟩)

def witness (w : List Sig) (z : Sig) : Prop :=
  (∃ a ∈ w, proper a ∧ z = neg a) ∨
  (∃ d a b, a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b)

private lemma bin_rep {w a b} (d : Bool) (ha : represented w a) (hb : represented w b) :
    represented w (bin d a b) ∨ witness w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1,a0,az,ao,aa,aa'⟩ := bin_laws a
  obtain ⟨b1,b0,bz,bo,bb,bb'⟩ := bin_laws b
  rcases operand_cases ha with rfl | rfl | ⟨ham,hap⟩
  · rw [bin_comm]; cases d <;> simp_all
  · rw [bin_comm]; cases d <;> simp_all
  rcases operand_cases hb with rfl | rfl | ⟨hbm,hbp⟩
  · cases d <;> simp_all
  · cases d <;> simp_all
  by_cases he : a=b
  · subst b; cases d <;> simp_all
  exact Or.inr (Or.inr ⟨d,a,b,ham,hbm,hap,hbp,he,rfl⟩)

private lemma gate_rep (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2) :
    represented w (gv w g) ∨ witness w (gv w g) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩ := h
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  have nx (a : Sig) (ha : represented w a) : represented w (neg a) ∨ witness w (neg a) := by
    rcases operand_cases ha with rfl | rfl | ⟨hm,hp⟩
    · exact Or.inl (neg_laws.1 ▸ ro)
    · exact Or.inl (neg_laws.2 ▸ rz)
    · exact Or.inr (Or.inl ⟨a,hm,hp,rfl⟩)
  cases l with
  | nil =>
    rcases ho with rfl | rfl | rfl
    · exact Or.inl ro
    · exact Or.inl rz
    · exact nx _ rz
  | cons i l =>
    cases l with
    | nil =>
      rcases ho with rfl | rfl | rfl
      · simpa only [gv,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,(bin_laws _).1] using Or.inl (b := witness w (w.getD i zero)) (get_rep w i)
      · simpa only [gv,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,(bin_laws _).2.1] using Or.inl (b := witness w (w.getD i zero)) (get_rep w i)
      · exact nx _ (get_rep w i)
    | cons j l =>
      cases l with
      | cons a l => simp at hl
      | nil =>
        rcases ho with rfl | rfl | rfl
        · simpa only [gv,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,(bin_laws _).1] using bin_rep false (get_rep w i) (get_rep w j)
        · simpa only [gv,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,(bin_laws _).2.1] using bin_rep true (get_rep w i) (get_rep w j)
        · exact nx _ (get_rep w i)

-- Remove a last computed signal from a backward derivation. A gate whose value
-- is already available, or is unused by the suffix, needs no entry in the plan.
private lemma pull_gate {w : List Sig} {z : Sig} {k t S} (h : Live target k t S)
    (hz : represented w z ∨ witness w z) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' t' S', k' ≤ k+1 ∧ Live target k' t' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,t,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | (⟨a,ha,hp',eq⟩ | ⟨d,a,b,ha,hb,pa,pb,hab,eq⟩)
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (neg a)
        have ht : Live target k t (insert (neg a) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : neg a ∉ insert a U := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          · exact hw (hu _ u)
        exact ⟨_,_,_,Nat.le_refl _,Live.unary hp' hf ht,by simpa using And.intro ha hu⟩
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live target k t (insert (bin d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,_,Nat.le_refl _,Live.binary pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,t,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha

private lemma extract (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (hp : proper target) (hout : target ∈ execute gs w) :
    ∃ k t S, k ≤ gs.length ∧ Live target k t S ∧ ∀ a ∈ S, a ∈ w := by
  induction gs generalizing w with
  | nil => exact ⟨0,0,{target},by simp,Live.stop hp,by simpa [execute] using hout⟩
  | cons g gs ih =>
    obtain ⟨k,t,S,hk,ht,hs⟩ := ih (w++[gv w g]) (fun a ha => legal a (by simp [ha])) hout
    obtain ⟨l,u,T,hl,hu,hT⟩ := pull_gate ht (gate_rep w g (legal g (by simp))) hs
    exact ⟨l,u,T,by simp; omega,hu,hT⟩

def bit (i : Fin 512) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp [bit,zero]
private lemma bit_one (i) : bit i one = true := by unfold bit one; rw [BitVec.getLsbD_allOnes]; simp
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp [bit,neg,i.isLt]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> simp [bit,bin]

private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl

private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (bin false _ _) = (_ && _)
      rw [bit_bin]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (bin true _ _) = (_ || _)
      rw [bit_bin]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg,bit_zero]
    | cons a l => exact bit_neg _ _

private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l++[g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w++[gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (by simp [ha]))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,run_bit i g w (hg g (by simp))]

abbrev Wire (R : Type) := R → Bool

def inv {R} (a : Wire R) : Wire R := fun r => !(a r)

def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r

def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b

noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0

noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum

def Available {R} (pool : List (Wire R)) (v : Wire R) : Prop := v ∈ pool ∨ Constant v

def supply {R} (pool xs : List (Wire R)) := ∀ a ∈ xs, Available pool a

def Reach {R} (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0,bank => bank = roots
  | p+1,bank => (∃ (b : List (Wire R)) (a : Wire R), bank = inv a :: b ∧ Reach roots p b ∧ Available b a) ∨
      (∃ (b : List (Wire R)) (a c : Wire R) (op : Bool), bank = combine op a c :: b ∧ Reach roots p b ∧
        Available b a ∧ Available b c)
theorem Reach.start {R} {roots : List (Wire R)} : Reach roots 0 roots := rfl
theorem Reach.one {R} {roots : List (Wire R)} {p : Nat} {bank : List (Wire R)} {a : Wire R}
    (h : Reach roots p bank) (ha : Available bank a) : Reach roots (p+1) (inv a :: bank) :=
  Or.inl ⟨bank,a,rfl,h,ha⟩
theorem Reach.two {R} {roots : List (Wire R)} {p : Nat} {bank : List (Wire R)} {a b : Wire R} (op : Bool)
    (h : Reach roots p bank) (ha : Available bank a) (hb : Available bank b) :
    Reach roots (p+1) (combine op a b :: bank) := Or.inr ⟨bank,a,b,op,rfl,h,ha,hb⟩
theorem Reach.ind {R} {roots : List (Wire R)}
    {motive : ∀ (p : Nat) (bank : List (Wire R)), Reach roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (one : ∀ {p : Nat} {bank : List (Wire R)} {a : Wire R} (h : Reach roots p bank) (ha : Available bank a),
      motive _ _ h → motive _ _ (Reach.one h ha))
    (two : ∀ {p : Nat} {bank : List (Wire R)} {a b : Wire R} (op : Bool) (h : Reach roots p bank)
      (ha : Available bank a) (hb : Available bank b), motive _ _ h → motive _ _ (Reach.two op h ha hb))
    {p : Nat} {bank : List (Wire R)} (h : Reach roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero =>
    have hh := h
    obtain rfl : bank = roots := hh
    exact start
  | succ p ih =>
    have hh := h
    rcases hh with ⟨b,a,rfl,hb,ha⟩ | ⟨b,a,c,op,rfl,hb,ha,hc⟩
    · exact one hb ha (ih hb)
    · exact two op hb ha hc (ih hb)

def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x::xs else xs

def Run {R} (goal : Wire R) (s : Nat) (xs : List (Wire R)) : Prop :=
  ∀ P : Nat → List (Wire R) → Prop, P 0 [goal] →
    (∀ {s : Nat} {xs zs : List (Wire R)}, xs.Perm zs → P s xs → P s zs) →
    (∀ {s : Nat} {a : Wire R} {rest : List (Wire R)} (save : Bool),
      P s (inv a :: kept save a rest) → P (s+1) (a::rest)) →
    (∀ {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op ka kb : Bool),
      P s (combine op a b :: kept ka a (kept kb b rest)) → P (s+1) (a::b::rest)) → P s xs
theorem Run.stop {R} {goal : Wire R} : Run goal 0 [goal] := fun _ h0 _ _ _ => h0
theorem Run.perm {R} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run goal s xs) : Run goal s zs := fun P h0 hp h1 h2 => hp p (h P h0 hp h1 h2)
theorem Run.one {R} {goal : Wire R} {s : Nat} {a : Wire R} {rest : List (Wire R)} (save : Bool)
    (h : Run goal s (inv a :: kept save a rest)) : Run goal (s+1) (a::rest) :=
  fun P h0 hp h1 h2 => h1 save (h P h0 hp h1 h2)
theorem Run.two {R} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op ka kb : Bool)
    (h : Run goal s (combine op a b :: kept ka a (kept kb b rest))) : Run goal (s+1) (a::b::rest) :=
  fun P h0 hp h1 h2 => h2 op ka kb (h P h0 hp h1 h2)
theorem Run.ind {R} {goal : Wire R} {motive : ∀ (s : Nat) (xs : List (Wire R)), Run goal s xs → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs) (h : Run goal s xs),
      motive _ _ h → motive _ _ (Run.perm p h))
    (one : ∀ {s : Nat} {a : Wire R} {rest : List (Wire R)} (save : Bool)
      (h : Run goal s (inv a :: kept save a rest)), motive _ _ h → motive _ _ (Run.one save h))
    (two : ∀ {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op ka kb : Bool)
      (h : Run goal s (combine op a b :: kept ka a (kept kb b rest))), motive _ _ h →
      motive _ _ (Run.two op ka kb h))
    {s : Nat} {xs : List (Wire R)} (h : Run goal s xs) : motive s xs h := by
  have key : ∃ h' : Run goal s xs, motive s xs h' := by
    refine h (fun s xs => ∃ h' : Run goal s xs, motive s xs h') ⟨_,stop⟩ ?_ ?_ ?_
    · rintro s xs zs p ⟨h',m⟩
      exact ⟨_,perm p h' m⟩
    · rintro s a rest save ⟨h',m⟩
      exact ⟨_,one save h' m⟩
    · rintro s a b rest op ka kb ⟨h',m⟩
      exact ⟨_,two op ka kb h' m⟩
  exact key.2

theorem mass_cons {R} (a : Wire R) (xs) : mass (a::xs)=cost a + mass xs := by
  simp [mass]

theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k <;> simp [kept,mass_cons]

theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨!v,rfl⟩

theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) :
    Constant (combine op a b) := by
  obtain ⟨v,rfl⟩ := h
  obtain ⟨w,rfl⟩ := g
  cases op <;> exact ⟨_,rfl⟩

theorem from_constant {R} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available bank a) (hb : Available bank b) :
    Available bank (combine op a b) := by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr ⟨false, by funext x; simp [combine]⟩
    · simpa [combine] using hb
    · simpa [combine] using hb
    · exact Or.inr ⟨true, by funext x; simp [combine]⟩
  · cases op <;> cases v
    · exact Or.inr ⟨false, by funext x; simp [combine]⟩
    · simpa [combine] using ha
    · simpa [combine] using ha
    · exact Or.inr ⟨true, by funext x; simp [combine]⟩

theorem available_cons {R} {bank v} (w : Wire R) (h : Available bank v) :
    Available (w::bank) v := by
  exact h.elim (fun h => Or.inl (List.mem_cons_of_mem _ h)) Or.inr

theorem extend_one {R} (roots : List (Wire R)) {p bank a} (hp : Reach roots p bank)
    (ha : Available bank a) :
    ∃ q next, Reach roots q next ∧ Available next (inv a) ∧
        (∀ v, Available bank v → Available next v) ∧ q+cost a ≤ p+1+cost (inv a) := by
  classical
  by_cases c : Constant a
  · exact ⟨p,bank,hp,Or.inr (inv_constant c),fun _ h => h,by simp [cost,c,inv_constant c]⟩
  · exact ⟨p+1,_,Reach.one hp ha,Or.inl (by simp),fun _ h => available_cons _ h,by simp [cost,c]⟩

theorem extend_two {R} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach roots p bank)
    (ha : Available bank a) (hb : Available bank b) :
    ∃ q next, Reach roots q next ∧ Available next (combine op a b) ∧
        (∀ v, Available bank v → Available next v) ∧
        q+cost a+cost b ≤ p+1+cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p,bank,hp,from_constant op c ha hb,fun _ h => h,?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp [cost,ca,cb,both_constant op ca cb]
    · simp [cost,ca,cb]
    · simp [cost,ca,cb]
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    exact ⟨p+1,_,Reach.two op hp ha hb,Or.inl (by simp),fun _ h => available_cons _ h,
      by simp [cost,ca,cb]⟩

theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) :
    x=a ∨ x∈xs := by cases k <;> simp_all [kept]

theorem contraction {R} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach roots p bank) (hs : supply bank ws) :
    ∃ q next, Reach roots q next ∧ Available next goal ∧ q+mass ws ≤ p+s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop =>
    exact ⟨p,bank,hp,hs _ (by simp),by simp [mass,cost,nc]⟩
  | perm eq _ ih =>
    have hsub : supply bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩ := ih hp hsub
    exact ⟨q,W,hW,hv,by simpa only [mass,←(eq.map cost).sum_eq] using hl⟩
  | @one s a rest save _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩ := extend_one roots hp (hs a (by simp))
    have ht : supply T (inv a :: kept save a rest) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · exact inc v (hs v (List.mem_cons.mpr (mem_kept hh)))
    obtain ⟨q,W,hW,hv,hl⟩ := ih hT ht
    have hlen := mass_kept a rest save
    rw [mass_cons] at hl ⊢
    exact ⟨q,W,hW,hv,by omega⟩
  | @two s a b rest op ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩ := extend_two roots op hp (hs a (by simp)) (hs b (by simp))
    have ht : supply T (combine op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v
        apply hs
        rcases mem_kept hh with rfl | hh
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q,W,hW,hv,hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [mass_cons,mass_cons]
    omega

def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S :=
  fun r => a (rows r)

theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) =
    kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by
  cases k <;> simp [kept]

theorem restrict_run {R S : Type} (rows : S → R) {goal s ws} (h : Run goal s ws) :
    Run (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | one save _ ih =>
    simp only [List.map_cons,restrict_kept] at ih ⊢
    exact Run.one save ih
  | two op ka kb _ ih =>
    simp only [List.map_cons,restrict_kept] at ih ⊢
    cases op
    · exact Run.two false ka kb ih
    · exact Run.two true ka kb ih

theorem projected_bound {R S : Type} (rows : S → R) {goal s ws} (h : Run goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach roots p bank) (hs : supply bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach roots q bs → Available bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p+s := by
  obtain ⟨q,bs,hq,ht,hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega

abbrev Row := Fin 512
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)

theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit,table,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]; simp [r.isLt]

theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact bit_table (observe v) ⟨j,hj⟩

theorem observe_table (f : Wire Row) : observe (table f) = f := by
  funext r
  exact bit_table f r

theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by
  funext r
  exact bit_neg _ _

theorem obs_bin (d : Bool) (a b : Sig) :
    observe (bin d a b) = combine d (observe a) (observe b) := by
  funext r
  cases d <;> exact bit_bin _ _ _ _

theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl

theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k <;> simp [kept,hn,ha]

theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by
  cases k <;> simp [kept]

theorem list_run {T : Sig} {k u S} (h : Live T k u S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp) hv
      simpa [eqv]
    exact Run.perm (eq.map _) Run.stop
  | @unary k u U a ha fresh _ ih =>
    let rest := (U.erase a).toList
    let save := decide (a ∈ U)
    let tail := kept save a rest
    have er : rest.toFinset = U.erase a := by simp [rest]
    have hm : a ∉ rest := by simp [rest]
    have hr : rest.Nodup := Finset.nodup_toList _
    have ht : tail.toFinset = U := by
      rw [show tail=kept save a rest by rfl,kept_fin,er]
      by_cases hh : a ∈ U <;> simp [save,hh]
    have nd := kept_nd save a rest hr hm
    have hf : neg a ∉ tail := by
      intro hz
      exact fresh (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz))
    have progress := ih (neg a::tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by simp [ht])
    rw [List.map_cons,map_kept,obs_neg] at progress
    have perm : (a::rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨hm,hr⟩) hv
      simp [er,eqv]
    exact Run.perm (perm.map _) (Run.one save progress)
  | @binary k u U a b d ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := by simp [rest]
    have ar : a ∉ rest := by simp [rest]
    have br : b ∉ rest := by simp [rest]
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by cases h : kb <;> simp [mid,kept,h,hab,ar]
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin,kept_fin,er]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases aj : j=a <;>
        by_cases bj : j=b <;> simp_all [ka,kb]
    have hf : bin d a b ∉ tail := by
      intro hz
      exact fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b::tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by simp [ht])
    change Run _ _ ((bin d a b::kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons,map_kept,map_kept,obs_bin] at progress
    have perm : (a::b::rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp [hab,ar,br,hr]) hv
      ext j
      by_cases ja : j=a <;> by_cases jb : j=b <;> simp_all [er]
    exact Run.perm (perm.map _) (Run.two d ka kb progress)

theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [←table_observe (neg (table f)),obs_neg,observe_table]

theorem table_bin (d : Bool) (f g : Wire Row) :
    table (combine d f g) = bin d (table f) (table g) := by
  rw [←table_observe (bin d (table f) (table g)),obs_bin,observe_table,observe_table]

theorem available_rep {bank : List (Wire Row)} {a} (h : Available bank a) :
    represented (bank.map table) (table a) := by
  rcases h with hm | ⟨b,rfl⟩
  · exact Or.inl (List.mem_map_of_mem hm)
  · apply Or.inr
    cases b
    · have z : table (fun _ => false) = zero := by
        apply BitVec.eq_of_getLsbD_eq
        intro j hj
        exact (bit_table _ ⟨j,hj⟩).trans (bit_zero ⟨j,hj⟩).symm
      exact fun hp => hp.1 z
    · have z : table (fun _ => true) = one := by
        apply BitVec.eq_of_getLsbD_eq
        intro j hj
        exact (bit_table _ ⟨j,hj⟩).trans (bit_one ⟨j,hj⟩).symm
      exact fun hp => hp.2 z

theorem inv_rep {w a} (ha : represented w a) :
    represented w (neg a) ∨ witness w (neg a) := by
  rcases operand_cases ha with rfl | rfl | ⟨hm,hp⟩
  · exact Or.inl (Or.inr fun h => h.2 neg_laws.1)
  · exact Or.inl (Or.inr fun h => h.1 neg_laws.2)
  · exact Or.inr (Or.inl ⟨a,hm,hp,rfl⟩)

theorem pull_cons {w : List Sig} {z : Sig} {T k t S} (h : Live T k t S)
    (hz : represented w z ∨ witness w z) (hs : ∀ a ∈ S, a ∈ z::w) :
    ∃ k' t' S', k' ≤ k+1 ∧ Live T k' t' S' ∧ ∀ a ∈ S', a ∈ w := by
  apply pull_gate h hz
  intro a hm
  simpa [or_comm] using hs a hm

theorem reach_live_sub {roots : List (Wire Row)} {p bank}
    (h : Reach roots p bank) {T k t S} (run : Live T k t S)
    (sub : ∀ a ∈ S, a ∈ bank.map table) :
    ∃ l v U, l ≤ p+k ∧ Live T l v U ∧ ∀ a ∈ U, a ∈ roots.map table := by
  induction h using Reach.ind generalizing k t S with
  | start => exact ⟨k,t,S,by omega,run,sub⟩
  | @one p bank a h ha ih =>
    rw [List.map_cons,table_inv] at sub
    obtain ⟨k',t',S',hk,run',sub'⟩ := pull_cons run (inv_rep (available_rep ha)) sub
    obtain ⟨l,v,U,hl,hr,hs⟩ := ih run' sub'
    exact ⟨l,v,U,by omega,hr,hs⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons,table_bin] at sub
    obtain ⟨k',t',S',hk,run',sub'⟩ := pull_cons run (bin_rep d (available_rep ha) (available_rep hb)) sub
    obtain ⟨l,v,U,hl,hr,hs⟩ := ih run' sub'
    exact ⟨l,v,U,by omega,hr,hs⟩

theorem reach_live {roots : List Sig} {p bank T} (hp : proper T)
    (h : Reach (roots.map observe) p bank) (hit : Available bank (observe T)) :
    ∃ k t S, k ≤ p ∧ Live T k t S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l,v,U,hl,hr,hs⟩ := reach_live_sub h (Live.stop hp) (by simpa using mem)
  refine ⟨l,v,U,by omega,hr,?_⟩
  simpa [List.map_map,Function.comp_def,table_observe] using hs

theorem live_row_difference {T k t S} (h : Live T k t S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,diff⟩
  | @unary k t U a hp hf _ ih =>
    obtain ⟨v,hv,hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · refine ⟨a,by simp,?_⟩
      exact fun he => hd (by rw [bit_neg,bit_neg,he])
    · exact ⟨v,Finset.mem_insert_of_mem hu,hd⟩
  | @binary k t U a b d ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b,by simp,?_⟩
        intro beq
        exact hd (by rw [bit_bin,bit_bin,aeq,beq])
      · exact ⟨a,by simp,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩

theorem raw_required {T k t S} (h : Live T k t S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v,hv,hd⟩ := live_row_difference h diff
  by_cases veq : v=a
  · simpa [veq] using hv
  · exact False.elim (hd (isolated v (sub v hv) veq))

def inputs : List Sig := [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000]
theorem input_list : List.ofFn (fun j : Fin 9 => inputs.getD j.val zero) = inputs := rfl
def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) :
    bit r (rename f a) = bit (f r) a := bit_table _ _
theorem observe_rename (f : Row → Row) (a : Sig) :
    observe (rename f a) = restrictRows f (observe a) := by funext r; exact bit_rename f a r
theorem rename_neg (f : Row → Row) (a : Sig) : rename f (neg a) = neg (rename f a) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  change bit ⟨j,hj⟩ (rename f (neg a)) = bit ⟨j,hj⟩ (neg (rename f a))
  rw [bit_rename,bit_neg,bit_neg,bit_rename]
theorem rename_bin (f : Row → Row) (d : Bool) (a b : Sig) :
    rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  change bit ⟨j,hj⟩ (rename f (bin d a b)) = bit ⟨j,hj⟩ (bin d (rename f a) (rename f b))
  rw [bit_rename,bit_bin,bit_bin,bit_rename,bit_rename]
theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) :
    Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩ := onto ⟨j,hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b
  rw [bit_rename,bit_rename,hr] at he
  exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j,hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j,hj⟩).symm)
  · exact (bit_rename f one ⟨j,hj⟩).trans ((bit_one _).trans (bit_one ⟨j,hj⟩).symm)
theorem live_rename {T k t S} (h : Live T k t S) (f : Row → Row) (onto : Function.Surjective f) :
    Live (rename f T) k t (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz,fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)),fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simpa using Live.stop (pp _ hp)
  | @unary k t U a hp hf _ ih =>
    have fresh : rename f (neg a) ∉ (insert a U).image (rename f) := by
      intro hm
      obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp hm
      exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,rename_neg] at fresh ih ⊢
    exact Live.unary (pp _ hp) fresh ih
  | @binary k t U a b d ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm
      obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp hm
      exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,rename_bin] at fresh ih ⊢
    exact Live.binary (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih

theorem mono_row_difference {T k t S} (h : Live T k t S) (none : t=0) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) :
    ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,pos,negRow⟩
  | unary _ _ _ _ => omega
  | @binary k t U a b d ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩ := ih none
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      cases d <;> cases p : bit r a <;> cases q : bit s a <;>
        cases u : bit r b <;> cases z : bit s b <;> simp_all
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hp,hn⟩

def Lower (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach (roots.map observe) p bank → Available bank (observe T) → L ≤ p

def Impossible (T : Sig) (cap : Nat) (S : Finset Sig) : Prop :=
  ∀ k t, k ≤ cap → ¬Live T k t S

def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v

theorem lower_impossible {roots T L} (hp : proper T)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible T L roots.toFinset) : Lower roots T (L+1) := by
  intro p bank h ha
  obtain ⟨k,t,S,hk,run,hs⟩ := reach_live hp h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k t (by omega) (he.symm ▸ run)

theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b,h⟩
  have hr : represented ([] : List Sig) v := by
    have avail : Available ([] : List (Wire Row)) (observe v) := Or.inr ⟨b,h⟩
    simpa only [List.map_nil,table_observe] using available_rep avail
  exact (hr.resolve_left (by simp)) hv

theorem mass_append {R} (a b : List (Wire R)) : mass (a++b) = mass a + mass b := by
  simp [mass]
theorem mass_constants {R} (xs : List (Wire R)) (hc : ∀ x ∈ xs, Constant x) :
    mass xs = xs.length := by
  induction xs with
  | nil => simp [mass]
  | cons a xs ih =>
    have ha := hc a (by simp)
    simp only [mass_cons,List.length_cons,cost,if_pos ha,ih (fun x hx => hc x (by simp [hx]))]
    omega

theorem lower_slice {roots other : List Sig} {T G : Sig} (pT : proper T) (pG : proper G)
    (r : Row → Row) (eq : rename r T = G)
    (covered : ∀ a ∈ roots, Available (other.map observe) (observe (rename r a)))
    (singles : Finset Sig) (necessary : ∀ a ∈ singles, Essential T roots a)
    (constant : ∀ a ∈ singles, Constant (observe (rename r a)))
    (L : Nat) (prior : Lower other G L) : Lower roots T (L + singles.card) := by
  classical
  intro p bank hh ha
  obtain ⟨k,t,S,hk,run,sub⟩ := reach_live pT hh ha
  have subS : singles ⊆ S := by
    intro a hs
    obtain ⟨i,j,hd,hiso⟩ := necessary a hs
    exact raw_required run roots a sub i j hd hiso
  let front := singles.toList ++ (S \ singles).toList
  have nd : front.Nodup := by
    simp only [front,List.nodup_append]
    refine ⟨Finset.nodup_toList _,Finset.nodup_toList _,?_⟩
    intro a ha b hb he
    subst b
    exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hb)).2 (Finset.mem_toList.mp ha)
  have fe : front.toFinset=S := by ext a; simp [front,Finset.union_sdiff_of_subset subS]
  have run' := list_run run front nd fe
  have gc : restrictRows r (observe T) = observe G := (observe_rename _ _).symm.trans (congrArg observe eq)
  have supp : supply (other.map observe) ((front.map observe).map (restrictRows r)) := by
    intro v hv
    obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
    obtain ⟨a,hmem,rfl⟩ := List.mem_map.mp hm
    rw [←observe_rename]
    exact covered a (sub _ (fe ▸ List.mem_toFinset.mpr hmem))
  have bound := projected_bound r run' (gc ▸ observe_proper pG) Reach.start supp
    (L:=L) (gc ▸ prior)
  have massLo : singles.card ≤ mass ((front.map observe).map (restrictRows r)) := by
    simp only [front,List.map_append,mass_append]
    let xs := (singles.toList.map observe).map (restrictRows r)
    have only : ∀ v ∈ xs, Constant v := by
      intro v hv
      obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
      obtain ⟨a,hmem,rfl⟩ := List.mem_map.mp hm
      rw [←observe_rename]
      exact constant _ (Finset.mem_toList.mp hmem)
    have sz := mass_constants xs only
    simp only [xs,List.length_map,Finset.length_toList] at sz
    change singles.card ≤ mass xs + _
    rw [sz]
    omega
  omega

def childOne (ws : List Sig) (a : Sig) (keep : Bool) : List Sig :=
  neg a :: kept keep a (ws.erase a)
def childTwo (ws : List Sig) (a b : Sig) (d ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))

theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x
  simp [h.mem_erase_iff]

theorem enum_step {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (oneStep : ∀ a ∈ ws, ∀ keep, neg a ∉ ws → proper (neg a) →
      (childOne ws a keep).length ≤ cap →
      Impossible T (cap-1) (childOne ws a keep).toFinset)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible T (cap-1) (childTwo ws a b d ka kb).toFinset) :
    Impossible T cap ws.toFinset := by
  classical
  intro k t hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp =>
    have mem : T ∈ ws.toFinset := he.symm ▸ Finset.mem_singleton_self _
    exact out (List.mem_toFinset.mp mem)
  | @unary k t U a ha hf tail =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have fresh : neg a ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let keep := decide (a ∈ U)
    have er := erase_fin hn a
    have rest : (kept keep a (ws.erase a)).toFinset = U := by
      rw [kept_fin,er,he]
      by_cases hm : a ∈ U <;> simp [keep,hm]
    have nd : (childOne ws a keep).Nodup := by
      have na : a ∉ ws.erase a := hn.not_mem_erase
      have nk := kept_nd keep a (ws.erase a) (hn.erase _) na
      refine List.nodup_cons.mpr ⟨?_,nk⟩
      intro h
      exact hf (Finset.mem_insert_of_mem (rest ▸ List.mem_toFinset.mpr h))
    have eq : (childOne ws a keep).toFinset = insert (neg a) U := by simp [childOne,rest]
    have sc := (live_size tail).2
    have len : (childOne ws a keep).length ≤ cap := by
      rw [←List.toFinset_card_of_nodup nd,eq]
      omega
    exact oneStep a am keep fresh hz len k t (by omega) (eq.symm ▸ tail)
  | @binary k t U a b d ha hb hab hf tail =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest=(ws.erase a).erase b by rfl,erase_fin (hn.erase _) b,
        erase_fin hn a]
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin,kept_fin,er,he]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases ja : j=a <;>
        by_cases jb : j=b <;> simp_all [ka,kb]
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases kb <;> simp [kept,ar,hab]
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_,kept_nd ka a _ nk ax⟩
      intro h
      exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b::kept ka a (kept kb b rest)).toFinset = _
      simp [ke]
    have sc := (live_size tail).2
    have len : (childTwo ws a b d ka kb).length ≤ cap := by
      rw [←List.toFinset_card_of_nodup nd,eq]
      omega
    exact twoStep a am b bm d ka kb hab fresh hz len k t (by omega) (eq.symm ▸ tail)

def Sep (T : Sig) (width : Nat) (pos negRow : Fin width → Row)
    (asig : Sig → BitVec width × BitVec width) : Prop :=
  (∀ i, bit (pos i) T = true ∧ bit (negRow i) T = false) ∧
  ∀ w i, (asig w).1.getLsbD i.val = bit (pos i) w ∧
    (asig w).2.getLsbD i.val = bit (negRow i) w

def column {n} (oriented : Bool) (s : BitVec n × BitVec n) : BitVec n :=
  if oriented then s.1 &&& ~~~s.2 else s.1 ^^^ s.2

def covered {n} (oriented : Bool) (sig : Sig → BitVec n × BitVec n) : List Sig → BitVec n
  | [] => 0
  | a::ws => column oriented (sig a) ||| covered oriented sig ws

theorem covered_bit {n : Nat} {oriented : Bool} {sig : Sig → BitVec n × BitVec n} {ws : List Sig} {i : Fin n} :
    (covered oriented sig ws).getLsbD i.val = true ↔
    ∃ a ∈ ws, (column oriented (sig a)).getLsbD i.val = true := by
  induction ws with
  | nil => simp [covered]
  | cons a ws ih =>
    simp only [covered,BitVec.getLsbD_or,Bool.or_eq_true,ih,List.mem_cons,exists_eq_or_imp]

theorem cover_sound {T k t S} (h : Live T k t S) {ws : List Sig} (he : ws.toFinset=S)
    {width : Nat} {r s : Fin width → Row} {sig} (correct : Sep T width r s sig)
    (oriented : Bool) (zeroNot : oriented=true → t=0) :
    covered oriented sig ws = BitVec.allOnes width := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let i : Fin width := ⟨j,hj⟩
  have yes := (correct.1 i).1
  have no := (correct.1 i).2
  rw [BitVec.getLsbD_allOnes]; simp only [hj,decide_true]
  apply (covered_bit (i:=i)).mpr
  cases oriented with
  | false =>
    obtain ⟨a,ha,hd⟩ := live_row_difference h (show bit (r i) T ≠ bit (s i) T by simp [yes,no])
    refine ⟨a,List.mem_toFinset.mp (he.symm ▸ ha),?_⟩
    simp only [column,Bool.false_eq_true,ite_false,BitVec.getLsbD_xor,(correct.2 a i).1,(correct.2 a i).2]
    cases hx : bit (r i) a <;> cases hy : bit (s i) a <;> simp_all
  | true =>
    obtain ⟨a,ha,hp,hn⟩ := mono_row_difference h (zeroNot rfl) yes no
    refine ⟨a,List.mem_toFinset.mp (he.symm ▸ ha),?_⟩
    simp only [column,ite_true,BitVec.getLsbD_and,BitVec.getLsbD_not,i.isLt,decide_true,
      Bool.true_and,(correct.2 a i).1,(correct.2 a i).2,hp,hn,Bool.not_false,Bool.and_self]

theorem cover_required {T cap ws k t} (h : Live T k t (List.toFinset ws))
    (hk : k ≤ cap) (hn : ws.Nodup) {n : Nat} {r s : Fin n → Row} {sig}
    (correct : Sep T n r s sig) :
    covered (decide (ws.length=cap+1)) sig ws = BitVec.allOnes n := by
  apply cover_sound h rfl correct
  intro hh
  have eq := of_decide_eq_true hh
  have bound := (live_size h).2
  rw [List.toFinset_card_of_nodup hn] at bound
  omega

def Slice (raw : List Sig) (T d : Sig) (L : Nat) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) d = true) ∧
    (∀ a ∈ raw, Available (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe T)) ∧
    ∀ p bank, Reach (roots.map observe) p bank → Available bank (restrictRows f (observe T)) → L ≤ p

def masked (d a : Sig) := a &&& d
def availableB (d : Sig) (pool : List Sig) (a : Sig) :=
  let m := masked d a
  m == zero || m == d || (pool.map (masked d)).any (fun v => v==m)

theorem masked_eq {f : Row → Row} {d a b : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = masked d b) :
    restrictRows f (observe a) = restrictRows f (observe b) := by
  funext r
  have h := congrArg (bit (f r)) eq
  change bit (f r) a = bit (f r) b
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using h

theorem masked_zero {f : Row → Row} {d a : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = zero) : restrictRows f (observe a) = fun _ => false := by
  funext r
  have he := congrArg (bit (f r)) eq
  change bit (f r) a = false
  rw [bit_zero] at he
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using he

theorem masked_one {f : Row → Row} {d a : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = d) : restrictRows f (observe a) = fun _ => true := by
  funext r
  have he := congrArg (bit (f r)) eq
  change bit (f r) a = true
  rw [dom r] at he
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using he

def poolSupply (f : Row → Row) (bank : List (Wire Row)) (pool : List Sig) :=
  ∀ a ∈ pool, Available bank (restrictRows f (observe a))

theorem availableB_sound {f : Row → Row} {d a : Sig} {bank pool}
    (dom : ∀ r, bit (f r) d = true) (supplyB : poolSupply f bank pool)
    (check : availableB d pool a = true) : Available bank (restrictRows f (observe a)) := by
  simp only [availableB,List.any_map,Function.comp_def,Bool.or_eq_true,beq_iff_eq,List.any_eq_true] at check
  rcases check with (hz | ho) | ⟨v,hv,he⟩
  · exact Or.inr ⟨false,masked_zero dom hz⟩
  · exact Or.inr ⟨true,masked_one dom ho⟩
  · exact masked_eq dom he ▸ supplyB v hv

abbrev Choice := Nat × Sig × Sig
def choiceVal (c : Choice) :=
  if c.1=2 then neg c.2.1 else bin (c.1==1) c.2.1 c.2.2
def choiceOK (d : Sig) (pool : List Sig) (c : Choice) :=
  availableB d pool c.2.1 && (c.1==2 || availableB d pool c.2.2)

theorem pay_choice {f : Row → Row} {d : Sig} {roots bank pool q}
    (dom : ∀ r, bit (f r) d = true) (hp : Reach roots q bank) (hs : poolSupply f bank pool)
    (c : Choice) (valid : choiceOK d pool c = true) :
    ∃ next, Reach roots (q+1) next ∧ poolSupply f next (choiceVal c :: pool) := by
  have ok : availableB d pool c.2.1 = true ∧ (c.1==2 || availableB d pool c.2.2) = true := by simpa only [choiceOK,Bool.and_eq_true] using valid
  have ha := availableB_sound dom hs ok.1
  let z := restrictRows f (observe (choiceVal c))
  have hz : Reach roots (q+1) (z::bank) := by
    by_cases unary : c.1=2
    · change Reach _ _ (restrictRows f (observe (choiceVal c)) :: _)
      rw [choiceVal,if_pos unary,obs_neg]
      exact Reach.one hp ha
    · have hb : availableB d pool c.2.2 = true := by simpa [unary] using ok.2
      have hz' := Reach.two (c.1==1) hp ha (availableB_sound dom hs hb)
      change Reach _ _ (restrictRows f (observe (choiceVal c)) :: _)
      rw [choiceVal,if_neg unary,obs_bin]
      have comm (b : Bool) (v w : Wire Row) : restrictRows f (combine b v w) = combine b (restrictRows f v) (restrictRows f w) := by cases b <;> rfl
      rw [comm]
      exact hz'
  refine ⟨_,hz,?_⟩
  intro a hm
  rcases List.mem_cons.mp hm with rfl | hm
  · exact Or.inl (by simp [z])
  · exact available_cons _ (hs _ hm)

def makePool (d : Sig) (pool : List Sig) : List Choice → Option (List Sig)
  | [] => some pool
  | c::cs => if choiceOK d pool c then makePool d (choiceVal c::pool) cs else none

theorem makePool_sound {d : Sig} {f : Row → Row} (dom : ∀ r, bit (f r) d = true)
    {roots bank q pool} (hp : Reach roots q bank) (hs : poolSupply f bank pool)
    (cs : List Choice) {result} (ok : makePool d pool cs = some result) :
    ∃ next, Reach roots (q+cs.length) next ∧ poolSupply f next result := by
  induction cs generalizing bank q pool with
  | nil => cases ok; exact ⟨_,hp,hs⟩
  | cons c cs ih =>
    simp only [makePool] at ok
    split at ok
    next h =>
      obtain ⟨next,hr,sh⟩ := pay_choice dom hp hs c h
      obtain ⟨out,hr',sh'⟩ := ih hr sh ok
      exact ⟨out,by simpa [Nat.add_assoc,Nat.add_comm 1] using hr',sh'⟩
    next => contradiction

def isMaskedConstant (d a : Sig) := masked d a == zero || masked d a == d
theorem count_constants {d : Sig} {f : Row → Row} (dom : ∀ r, bit (f r) d = true)
    (ws : List Sig) : ws.countP (isMaskedConstant d) ≤ mass ((ws.map observe).map (restrictRows f)) := by
  classical
  induction ws with
  | nil => simp [mass]
  | cons a ws ih =>
    simp only [List.countP_cons,List.map_cons,mass_cons]
    cases h : isMaskedConstant d a
    · simpa using (Nat.le_add_left _ _ |> ih.trans)
    · have hc : Constant (restrictRows f (observe a)) := by
        have hh : masked d a = zero ∨ masked d a = d := by simpa only [isMaskedConstant,Bool.or_eq_true,beq_iff_eq] using h
        rcases hh with hz | ho
        · exact ⟨false,masked_zero dom hz⟩
        · exact ⟨true,masked_one dom ho⟩
      simpa [cost,hc,Nat.add_comm] using Nat.succ_le_succ ih

def poolCut (d : Sig) (L k p : Nat) (pool ws : List Sig) :=
  decide (k+p < L+ws.countP (isMaskedConstant d)) && ws.all (availableB d pool)

theorem poolCut_sound {raw T d L} (slice : Slice raw T d L) (cs : List Choice)
    {pool ws cap} (built : makePool d raw cs = some pool)
    (nd : ws.Nodup) (cut : poolCut d L cap cs.length pool ws = true) :
    Impossible T cap ws.toFinset := by
  intro k t hk h
  obtain ⟨f,roots,dom,base,nc,lo⟩ := slice
  obtain ⟨bank,hr,hs⟩ := makePool_sound dom (Reach.start (roots:=roots.map observe)) base cs built
  simp only [poolCut,Bool.and_eq_true,decide_eq_true_eq] at cut
  obtain ⟨ineq,all⟩ := cut
  have coveredS : supply bank ((ws.map observe).map (restrictRows f)) := by
    intro v hv
    obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
    exact availableB_sound dom hs (List.all_eq_true.mp all a ha)
  have b := projected_bound f (list_run h ws nd rfl) nc hr coveredS lo
  have massLo := count_constants dom ws
  have hu := ineq
  simp only [Nat.zero_add] at b
  omega

abbrev Move := Sig × Sig × Row
def shifted (d r : Row) : Row :=
  if h : r.val < 512-d.val then ⟨d.val+r.val,by omega⟩ else ⟨r.val-(512-d.val),by omega⟩
def backwards (d : Row) : Row := Fin.ofNat 512 (512-d.val)
def rowMove (m : Move) (r : Row) : Row :=
  if bit r m.1 then shifted m.2.2 r else if bit r m.2.1 then shifted (backwards m.2.2) r else r
def mux (m a b : Sig) := (m &&& a) ||| (~~~m &&& b)
def wordMove (m : Move) (a : Sig) :=
  mux m.1 (a.rotateRight m.2.2.val) (mux m.2.1 (a.rotateRight (backwards m.2.2).val) a)

theorem bit_shift (d r : Row) (a : Sig) : bit r (a.rotateRight d.val) = bit (shifted d r) a := by
  unfold bit
  rw [BitVec.getLsbD_rotateRight_of_lt d.isLt]
  by_cases h : r.val < 512-d.val <;> simp [shifted,h,r.isLt]

theorem bool_mux (p x y : Bool) : (p && x || !p && y) = (if p then x else y) := by cases p <;> simp

theorem bit_mux (r : Row) (m a b : Sig) :
    bit r (mux m a b) = if bit r m then bit r a else bit r b := by
  simp only [bit,mux,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,r.isLt,
    decide_true,Bool.true_and]
  exact bool_mux _ _ _

theorem bit_move (r : Row) (m : Move) (a : Sig) : bit r (wordMove m a) = bit (rowMove m r) a := by
  simp only [wordMove,bit_mux,bit_shift,rowMove]
  cases bit r m.1 <;> cases bit r m.2.1 <;> rfl

def movedRow (ms : List Move) (r : Row) := ms.foldl (fun j m => rowMove m j) r
def movedWord (ms : List Move) (a : Sig) := ms.foldr wordMove a
theorem bit_moved (ms : List Move) (a : Sig) (r : Row) :
    bit r (movedWord ms a) = bit (movedRow ms r) a := by
  induction ms generalizing r with
  | nil => rfl
  | cons m ms ih => exact (bit_move r m _).trans (ih _)
theorem moved_eq_rename (ms : List Move) (a : Sig) : movedWord ms a = rename (movedRow ms) a := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact (bit_moved ms a ⟨j,hj⟩).trans (bit_rename _ _ ⟨j,hj⟩).symm

def freeWord (roots : List Sig) (w : Sig) := w==zero || w==one || roots.contains w
theorem freeWord_ok {roots w} (ok : freeWord roots w = true) :
    Available (roots.map observe) (observe w) := by
  simp only [freeWord,Bool.or_eq_true,beq_iff_eq,List.contains_eq_mem,decide_eq_true_eq] at ok
  rcases ok with (rfl | rfl) | hm
  · exact Or.inr ⟨false,funext bit_zero⟩
  · exact Or.inr ⟨true,funext bit_one⟩
  · exact Or.inl (List.mem_map_of_mem hm)

def checkMap (ms : List Move) (raw : List Sig) (T : Sig) (base : List Sig) (G : Sig) :=
  movedWord ms T == G && raw.all (fun a => freeWord base (movedWord ms a))

theorem map_correct {ms raw T base G} (ok : checkMap ms raw T base G = true) :
    rename (movedRow ms) T = G ∧
    ∀ a ∈ raw, Available (base.map observe) (observe (rename (movedRow ms) a)) := by
  simp only [checkMap,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,moved_eq_rename] at ok
  exact ⟨ok.1,fun a ha => freeWord_ok (ok.2 a ha)⟩

theorem lower_map {ms raw T base G L} (ok : checkMap ms raw T base G = true)
    (pT : proper T) (pG : proper G) (hL : Lower base G L) : Lower raw T L := by
  obtain ⟨eq,supp⟩ := map_correct ok
  simpa using lower_slice pT pG (movedRow ms) eq supp ∅ (by simp) (by simp) L hL

theorem slice_correct {ms raw T base G L d} (ok : checkMap ms raw T base G = true)
    (all : movedWord ms d = one) (properG : proper G) (hL : Lower base G L) :
    Slice raw T d L := by
  obtain ⟨eq,supp⟩ := map_correct ok
  have obs : restrictRows (movedRow ms) (observe T) = observe G :=
    (observe_rename _ _).symm.trans (congrArg observe eq)
  refine ⟨movedRow ms,base,?_,?_,?_,?_⟩
  · intro r
    rw [←bit_moved,all,bit_one]
  · intro a ha
    rw [←observe_rename]
    exact supp a ha
  · rw [obs]
    exact observe_proper properG
  · rw [obs]
    exact hL

def witnessB (T : Sig) (roots : List Sig) (a : Sig) (rs : Row × Row) :=
  (bit rs.1 T != bit rs.2 T) &&
  roots.all (fun w => w == a || bit rs.1 w == bit rs.2 w)
theorem witnessB_sound {T roots a rs} (ok : witnessB T roots a rs = true) : Essential T roots a := by
  simp only [witnessB,Bool.and_eq_true,bne_iff_ne,List.all_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
  exact ⟨rs.1,rs.2,ok.1,fun w hw hne => (ok.2 w hw).resolve_left hne⟩

def checkEssential (T : Sig) (raw : List Sig) (xs : List (Sig × Row × Row)) :=
  xs.all (fun a => witnessB T raw a.1 a.2)
theorem essential_ok {T raw xs} (ok : checkEssential T raw xs = true) :
    ∀ a ∈ (xs.map Prod.fst).toFinset, Essential T raw a := by
  intro a ha
  obtain ⟨⟨a,r,s⟩,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  exact witnessB_sound (List.all_eq_true.mp ok _ hm)

theorem lower_count {raw T} (properT : proper T) (xs : List (Sig × Row × Row))
    (ok : checkEssential T raw xs = true) :
    Lower raw T ((xs.map Prod.fst).toFinset.card-1) := by
  intro p bank hr hit
  obtain ⟨k,t,S,hk,run,sub⟩ := reach_live properT hr hit
  have le : (xs.map Prod.fst).toFinset.card ≤ S.card := by
    apply Finset.card_le_card
    intro a ha
    obtain ⟨r,s,hd,iso⟩ := essential_ok ok a ha
    exact raw_required run raw a sub r s hd iso
  have bound := (live_size run).2
  omega

def checkLift (ms : List Move) (T : Sig) (raw : List Sig) (base : List Sig) (G : Sig)
    (xs : List (Sig × Row × Row)) :=
  checkMap ms raw T base G && checkEssential T raw xs &&
    xs.all (fun a => movedWord ms a.1 == zero || movedWord ms a.1 == one)

theorem lift_ok {ms T raw base G xs L} (ok : checkLift ms T raw base G xs = true)
    (properT : proper T) (properG : proper G) (low : Lower base G L) :
    Lower raw T (L+(xs.map Prod.fst).toFinset.card) := by
  simp only [checkLift,Bool.and_eq_true] at ok
  obtain ⟨eq,supp⟩ := map_correct ok.1.1
  apply lower_slice properT properG _ eq supp _ (essential_ok ok.1.2) _ L low
  intro a ha
  obtain ⟨⟨v,r,s⟩,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  have hh := List.all_eq_true.mp ok.2 _ hm
  simp only [Bool.or_eq_true,beq_iff_eq,moved_eq_rename] at hh
  rcases hh with h | h
  · rw [h]
    exact ⟨false,funext bit_zero⟩
  · rw [h]
    exact ⟨true,funext bit_one⟩

def selected (m : Nat) : List (Nat × Sig) :=
  (List.range 9).filterMap fun i => if m.testBit i then some (i,inputs.getD i zero) else none
def negInput : Sig := neg (inputs.getD 0 zero)
def vars (m : Nat) := (selected m).map Prod.snd ++ (if m.testBit 9 then [negInput] else [])
def vertex (m j : Nat) := if m.testBit j then inputs.getD j zero else zero
def graphGoal (m : Nat) : Sig :=
  let x := vertex m
  (x 0 &&& x 1) ||| (x 0 &&& x 2) ||| (x 0 &&& x 3) ||| (x 1 &&& x 2) ||| (x 1 &&& x 4) ||| (x 2 &&& x 5) ||| (x 3 &&& x 6) ||| (x 4 &&& x 6) ||| (x 5 &&& x 7) ||| (x 6 &&& x 7)
def cube0 : Nat → Nat
  | 0 => 0xff
  | 1 => 0x55
  | 2 => 0x33
  | 3 => 0x11
  | 4 => 0xf
  | 5 => 0x5
  | 6 => 0x3
  | _ => 0x1
def cube3 : Nat → Nat
  | 0 => 0x101010101010101
  | 1 => 0x1000100010001
  | 2 => 0x10100000101
  | 3 => 0x100000001
  | 4 => 0x1010101
  | 5 => 0x10001
  | 6 => 0x101
  | _ => 0x1
def cube6 : Nat → Nat
  | 0 => 0x10000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001
  | 1 => 0x1000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001
  | 2 => 0x100000000000000010000000000000000000000000000000000000000000000010000000000000001
  | 3 => 0x10000000000000000000000000000000000000000000000000000000000000001
  | 4 => 0x1000000000000000100000000000000010000000000000001
  | 5 => 0x100000000000000000000000000000001
  | 6 => 0x10000000000000001
  | _ => 0x1
def subcube (z o : Nat) : Sig :=
  let fixed := z ||| o
  if z &&& o != 0 then zero else
    BitVec.ofNat 512 ((cube0 (fixed &&& 7)*cube3 ((fixed >>> 3) &&& 7)*cube6 ((fixed >>> 6) &&& 7)) <<< o)
def fixRows (z o : Nat) : List Move :=
  (List.range 9).filterMap fun j =>
    let x := inputs.getD j zero
    let step := Fin.ofNat 512 (1 <<< j)
    if z.testBit j then some (zero,x,step)
    else if o.testBit j then some (~~~x,zero,step) else none
def swapRows (v : Nat) : Move :=
  let i := v &&& 15
  let j := v >>> 4
  let a := inputs.getD i zero
  let b := inputs.getD j zero
  let d := (1 <<< j)-(1 <<< i)
  (a &&& ~~~b,b &&& ~~~a,Fin.ofNat 512 d)

def supportPairs (mask : Nat) : List (Sig × Row × Row) :=
  (selected mask).map fun (i,a) => (a,0,Fin.ofNat 512 (1 <<< i))

def graphPairs (m hints : Nat) : List (Sig × Row × Row) :=
  (selected m).map fun (i,a) =>
    let r := 1 <<< ((hints >>> (4*i)) &&& 15)
    (a,Fin.ofNat 512 r,Fin.ofNat 512 (r ||| (1 <<< i)))

def properB (T : Sig) := T != zero && T != one
theorem proper_of (T : Sig) (h : properB T = true) : proper T := by
  simpa only [properB,proper,Bool.and_eq_true,bne_iff_ne] using h
abbrev ColumnInfo := Nat × Nat × Nat × Nat × Nat
def colFree (m z o : Nat) :=
  let f := m ^^^ (m &&& (z ||| o))
  if (z ||| o).testBit 0 then f &&& 511 else f
def chartGoal (m : Nat) : Sig := graphGoal m
def colCheck (m : Nat) (c : ColumnInfo) (prior : Nat → Nat) : Bool :=
  let (z,o,q,s,L) := c
  let ms := fixRows z o
  let free := colFree m z o
  let G := movedWord ms (chartGoal m)
  let xs := supportPairs s
  let count := (xs.map Prod.fst).toFinset.card
  properB G && checkMap ms (vars m) (chartGoal m) (vars free) G &&
    (movedWord ms (subcube z o)==one) &&
    (if q=0 then checkEssential G (vars free) xs && decide (L ≤ count-1)
     else properB (graphGoal q) &&
       checkLift (fixRows (colFree free q 0) 0) G (vars free) (vars q) (graphGoal q) xs &&
       decide (L ≤ prior q+count))

theorem col_sound {m : Nat} (c : ColumnInfo) (prior : Nat → Nat)
    (valid : ∀ q, Lower (vars q) (graphGoal q) (prior q))
    (ok : colCheck m c prior = true) : Slice (vars m) (chartGoal m) (subcube c.1 c.2.1) c.2.2.2.2 := by
  obtain ⟨z,o,q,s,L⟩ := c
  let ms := fixRows z o
  let free := colFree m z o
  let G := movedWord ms (chartGoal m)
  let xs := supportPairs s
  change (((properB G && checkMap ms (vars m) (chartGoal m) (vars free) G) &&
    (movedWord ms (subcube z o)==one)) && _) = true at ok
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  apply slice_correct ok.1.1.2 ok.1.2 (proper_of _ ok.1.1.1)
  intro p bank hr ha
  have hh := ok.2
  by_cases hq : q=0
  · simp only [colCheck,hq,if_true,Bool.and_eq_true,decide_eq_true_eq] at hh
    exact hh.2.trans (lower_count (proper_of _ ok.1.1.1) xs hh.1 p bank hr ha)
  · simp only [colCheck,hq,if_false,Bool.and_eq_true,decide_eq_true_eq] at hh
    exact hh.2.trans (lift_ok hh.1.2 (proper_of _ ok.1.1.1) (proper_of _ hh.1.1) (valid q) p bank hr ha)

def remapOK (old rep : Nat) (swaps : List Nat) :=
  properB (graphGoal old) && properB (graphGoal rep) &&
    checkMap (swaps.map swapRows) (vars old) (graphGoal old) (vars rep) (graphGoal rep)
theorem remap_of {old rep L swaps} (ok : remapOK old rep swaps = true)
    (h : Lower (vars rep) (graphGoal rep) L) : Lower (vars old) (graphGoal old) L := by
  simp only [remapOK,Bool.and_eq_true] at ok
  exact lower_map ok.2 (proper_of _ ok.1.1) (proper_of _ ok.1.2) h

def boundsBefore (entries : List (Nat × Nat)) (q : Nat) :=
  ((entries.find? (fun a => a.1 == q)).map Prod.snd).getD 0
theorem before_sound (entries : List (Nat × Nat))
    (sound : ∀ e ∈ entries, Lower (vars e.1) (graphGoal e.1) e.2) (q : Nat) :
    Lower (vars q) (graphGoal q) (boundsBefore entries q) := by
  unfold boundsBefore
  cases h : entries.find? (fun a => a.1 == q) with
  | none => exact fun _ _ _ _ => Nat.zero_le _
  | some e =>
    have he := List.mem_of_find?_eq_some h
    have hit : (fun a : Nat × Nat => a.1 == q) e = true := List.find?_some (p:=fun a : Nat × Nat => a.1 == q) (a:=e) h
    have eq : e.1=q := beq_iff_eq.mp hit
    simpa only [Option.map_some,Option.getD_some,eq] using sound e he

abbrev BoundPool := Sig × Nat × Nat × List Sig
abbrev BoundPool.domain (c : BoundPool) : Sig := c.1
abbrev BoundPool.bound (c : BoundPool) : Nat := c.2.1
abbrev BoundPool.paid (c : BoundPool) : Nat := c.2.2.1
abbrev BoundPool.wires (c : BoundPool) : List Sig := c.2.2.2

def ValidPool (raw : List Sig) (T : Sig) (c : BoundPool) :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)),
    (∀ r, bit (f r) c.domain = true) ∧ ¬Constant (restrictRows f (observe T)) ∧
    (∀ q ws, Reach (roots.map observe) q ws → Available ws (restrictRows f (observe T)) → c.bound ≤ q) ∧
    Reach (roots.map observe) c.paid bank ∧ poolSupply f bank c.wires ∧ True

theorem build_valid {raw T d lb} (h : Slice raw T d lb) (cs : List Choice) {ws}
    (build : makePool d raw cs = some ws) : ValidPool raw T ⟨d,lb,cs.length,ws⟩ := by
  obtain ⟨f,roots,dom,sup,nc,prior⟩ := h
  obtain ⟨bank,hr,hs⟩ := makePool_sound dom (Reach.start (roots:=roots.map observe)) sup cs build
  exact ⟨f,roots,bank,dom,nc,prior,by simpa using hr,hs,trivial⟩

theorem valid_exclude {raw T c} (valid : ValidPool raw T c) (k : Nat) (rest : List Sig)
    (choice : Choice) (paid : Bool)
    (known : ∀ a ∈ rest, availableB c.domain c.wires a = true)
    (buy : if paid then choiceOK c.domain c.wires choice = true
       else availableB c.domain c.wires (choiceVal choice) = true)
    (bound : k+c.paid+paid.toNat <
      c.bound+(choiceVal choice :: rest).countP (isMaskedConstant c.domain))
    (nd : (choiceVal choice :: rest).Nodup) :
    Impossible T k (choiceVal choice :: rest).toFinset := by
  intro t num ht run
  obtain ⟨f,roots,bank,dom,nc,lo,hp,hs,_⟩ := valid
  let ws := choiceVal choice::rest
  have done (n : Nat) (out : List (Wire Row)) (reach : Reach (roots.map observe) n out)
      (zs : poolSupply f out (choiceVal choice::rest)) (le : n = c.paid+paid.toNat) : False := by
    have covered : supply out ((ws.map observe).map (restrictRows f)) := by
      intro v hv
      obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
      exact zs _ ha
    have b := projected_bound f (list_run run ws nd rfl) nc reach covered lo
    have cm := count_constants dom ws
    change k+c.paid+paid.toNat < c.bound+ws.countP (isMaskedConstant c.domain) at bound
    omega
  cases paid with
  | false =>
    apply done _ _ hp _ rfl
    intro a h
    rcases List.mem_cons.mp h with rfl | hm
    · exact availableB_sound dom hs buy
    · exact availableB_sound dom hs (known _ hm)
  | true =>
    obtain ⟨out,hr,hc⟩ := pay_choice dom hp hs choice buy
    apply done _ _ hr _ rfl
    intro a h
    rcases List.mem_cons.mp h with rfl | hm
    · exact hc _ (by simp)
    · have avail := availableB_sound dom hs (known _ hm)
      rcases avail with mem | con
      · have ha : availableB c.domain c.wires a = true := known _ hm
        have point : ∀ u ∈ c.wires, Available out (restrictRows f (observe u)) :=
          fun u hu => hc u (List.mem_cons_of_mem _ hu)
        exact availableB_sound dom point ha
      · exact Or.inr con

def scalarPoolCut (c : BoundPool) (k : Nat) (rest : List Sig) (op : Choice) :=
  let z := choiceVal op
  let extra := !(availableB c.domain c.wires z)
  ((k+c.paid+extra.toNat < c.bound+(z::rest).countP (isMaskedConstant c.domain)) &&
    rest.all (availableB c.domain c.wires)) && (!extra || choiceOK c.domain c.wires op)

theorem scalarPoolCut_sound {raw T c} (valid : ValidPool raw T c) {k rest op}
    (nd : (choiceVal op::rest).Nodup) (cut : scalarPoolCut c k rest op = true) :
    Impossible T k (choiceVal op::rest).toFinset := by
  let extra := !(availableB c.domain c.wires (choiceVal op))
  apply valid_exclude valid k rest op extra _ _ _ nd
  · simp only [scalarPoolCut,Bool.and_eq_true,List.all_eq_true] at cut
    exact cut.1.2
  · simp only [scalarPoolCut,Bool.and_eq_true,Bool.or_eq_true] at cut
    cases he : availableB c.domain c.wires (choiceVal op) <;> simp_all [extra]
  · simp only [scalarPoolCut,Bool.and_eq_true,decide_eq_true_eq] at cut
    exact cut.1.1

def materialize (raw : List Sig) (cs : List Choice) (d : Sig) (lb : Nat) : Option BoundPool :=
  (makePool d raw cs).map (fun pool => ⟨d,lb,cs.length,pool⟩)
theorem materialize_sound {raw T d L cs c} (slice : Slice raw T d L)
    (h : materialize raw cs d L = some c) : ValidPool raw T c := by
  unfold materialize at h
  cases he : makePool d raw cs with
  | none => simp [he] at h
  | some pool =>
    simp only [he,Option.map_some,Option.some.injEq] at h
    subst c
    exact build_valid slice cs he

abbrev Bits := BitVec 70
-- Repeats the same 64-bit sample pattern across the packed word.
abbrev Signals := Bits × Bits
abbrev Decor := Sig × Signals

def ofRows {n : Nat} (r : Fin n → Row) (v : Sig) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn (fun i => bit (r i) v))).cast List.length_ofFn
theorem ofRows_bit {n : Nat} (r : Fin n → Row) (v : Sig) (i : Fin n) :
    (ofRows r v).getLsbD i.val = bit (r i) v := by
  simp only [ofRows,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp [i.isLt]
def pairSig (r s : Fin 70 → Row) (a : Sig) : Signals := (ofRows r a,ofRows s a)
def properPairs (T : Sig) (r s : Fin 70 → Row) :=
  ∀ i, bit (r i) T = true ∧ bit (s i) T = false
theorem pair_sep {T r s} (h : properPairs T r s) : Sep T 70 r s (pairSig r s) := by
  exact ⟨h,fun a i => ⟨ofRows_bit _ _ _,ofRows_bit _ _ _⟩⟩
def faithful (r s : Fin 70 → Row) (x : Decor) := x.2 = pairSig r s x.1
def dneg (x : Decor) : Decor := (neg x.1,~~~x.2.1,~~~x.2.2)
def dbin (d : Bool) (x y : Decor) : Decor :=
  if d then (bin d x.1 y.1,x.2.1 ||| y.2.1,x.2.2 ||| y.2.2)
  else (bin d x.1 y.1,x.2.1 &&& y.2.1,x.2.2 &&& y.2.2)

theorem ofRows_neg (r : Fin 70 → Row) (a : Sig) : ofRows r (neg a) = ~~~ofRows r a := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have h := ofRows_bit r (neg a) ⟨j,hj⟩
  rw [bit_neg,←ofRows_bit r a ⟨j,hj⟩] at h
  simpa only [BitVec.getLsbD_not,hj,decide_true,Bool.true_and] using h
theorem ofRows_bin (r : Fin 70 → Row) (d : Bool) (a b : Sig) :
    ofRows r (bin d a b) = if d then ofRows r a ||| ofRows r b else ofRows r a &&& ofRows r b := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have h := ofRows_bit r (bin d a b) ⟨j,hj⟩
  rw [bit_bin,←ofRows_bit r a ⟨j,hj⟩,←ofRows_bit r b ⟨j,hj⟩] at h
  cases d <;> simpa only [Bool.false_eq_true,ite_false,ite_true,BitVec.getLsbD_and,BitVec.getLsbD_or] using h
theorem faithful_neg {r s x} (h : faithful r s x) : faithful r s (dneg x) := by
  change x.2 = _ at h
  simp only [faithful,dneg,pairSig,ofRows_neg, h]
theorem faithful_bin {r s x y} (d) (hx : faithful r s x) (hy : faithful r s y) :
    faithful r s (dbin d x y) := by
  change x.2 = _ at hx
  change y.2 = _ at hy
  cases d <;> simp only [faithful,dbin,Bool.false_eq_true,ite_false,ite_true,pairSig,ofRows_bin,hx,hy]

def codeDecor (op : Nat) (x y : Decor) := if op=2 then dneg x else dbin (op==1) x y
def defaultDecor : Decor := (zero,0,0)
theorem faithful_default (r s) : faithful r s defaultDecor := by
  apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · change (0 : Bits).getLsbD j = (ofRows r zero).getLsbD j
    rw [show (ofRows r zero).getLsbD j = bit (r ⟨j,hj⟩) zero from ofRows_bit _ _ ⟨j,hj⟩,bit_zero]
    simp
  · change (0 : Bits).getLsbD j = (ofRows s zero).getLsbD j
    rw [show (ofRows s zero).getLsbD j = bit (s ⟨j,hj⟩) zero from ofRows_bit _ _ ⟨j,hj⟩,bit_zero]
    simp
theorem faithful_get {r s ws} (all : ∀ v ∈ ws, faithful r s v) (i : Nat) :
    faithful r s (List.getD ws i defaultDecor) := by
  simp only [List.getD_eq_getElem?_getD]
  cases e : ws[i]? with
  | none => exact faithful_default _ _
  | some v => exact all _ (List.mem_of_getElem? e)
def decodeBank (n : Nat) (bits : Nat) (ws : List Decor) : List Decor :=
  match n with
  | 0 => ws
  | k+1 =>
    let a := ws.getD (bits &&& 15) defaultDecor
    let b := ws.getD ((bits >>> 4) &&& 15) defaultDecor
    decodeBank k (bits >>> 10) (ws++[codeDecor ((bits >>> 8) &&& 3) a b])
theorem decode_faithful (n bits) (ws) (r s) (base : ∀ v ∈ ws, faithful r s v) :
    ∀ v ∈ decodeBank n bits ws, faithful r s v := by
  induction n generalizing ws bits with
  | zero => exact base
  | succ n ih =>
    apply ih
    intro v hv
    rcases List.mem_append.mp hv with hw | hz
    · exact base _ hw
    · obtain rfl := List.mem_singleton.mp hz
      unfold codeDecor
      split
      · exact faithful_neg (faithful_get base _)
      · exact faithful_bin _ (faithful_get base _) (faithful_get base _)

def asRow (cols : Nat → Bits) (i : Fin 70) : Row :=
  (BitVec.ofBoolListLE (List.ofFn (fun j : Fin 9 => (cols j.val).getLsbD i.val))).toFin.cast
    (by simp [List.length_ofFn])
theorem coordinate0 : ∀ r : Row, bit r (inputs.getD 0 zero) = r.val.testBit 0 := by decide +kernel
theorem coordinate1 : ∀ r : Row, bit r (inputs.getD 1 zero) = r.val.testBit 1 := by decide +kernel
theorem coordinate2 : ∀ r : Row, bit r (inputs.getD 2 zero) = r.val.testBit 2 := by decide +kernel
theorem coordinate3 : ∀ r : Row, bit r (inputs.getD 3 zero) = r.val.testBit 3 := by decide +kernel
theorem coordinate4 : ∀ r : Row, bit r (inputs.getD 4 zero) = r.val.testBit 4 := by decide +kernel
theorem coordinate5 : ∀ r : Row, bit r (inputs.getD 5 zero) = r.val.testBit 5 := by decide +kernel
theorem coordinate6 : ∀ r : Row, bit r (inputs.getD 6 zero) = r.val.testBit 6 := by decide +kernel
theorem coordinate7 : ∀ r : Row, bit r (inputs.getD 7 zero) = r.val.testBit 7 := by decide +kernel
theorem coordinate8 : ∀ r : Row, bit r (inputs.getD 8 zero) = r.val.testBit 8 := by decide +kernel
theorem input_coords : ∀ (j : Fin 9) (r : Row),
    bit r (inputs.getD j.val zero) = r.val.testBit j.val := by
  intro j r
  fin_cases j
  · exact coordinate0 r
  · exact coordinate1 r
  · exact coordinate2 r
  · exact coordinate3 r
  · exact coordinate4 r
  · exact coordinate5 r
  · exact coordinate6 r
  · exact coordinate7 r
  · exact coordinate8 r
theorem asRow_bit (cols : Nat → Bits) (i : Fin 70) (j : Fin 9) :
    bit (asRow cols i) (inputs.getD j.val zero) = (cols j.val).getLsbD i.val := by
  rw [input_coords]
  change (BitVec.ofBoolListLE (List.ofFn (fun h : Fin 9 => (cols h.val).getLsbD i.val))).getLsbD j.val = _
  simp only [BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp [j.isLt]
def rawDecor (m : Nat) (p q : Nat → Bits) : List Decor :=
  (selected m).map (fun (j,a) => (a,p j,q j))
theorem selected_entry {m j a} (h : (j,a) ∈ selected m) :
    j<9 ∧ a=inputs.getD j zero := by
  obtain ⟨v,hv,hh⟩ := List.mem_filterMap.mp h
  simp only [List.mem_range] at hv
  split at hh
  next =>
    cases hh
    exact ⟨hv,rfl⟩
  next => contradiction
theorem raw_faithful (m) (p q : Nat → Bits) :
    ∀ a ∈ rawDecor m p q, faithful (asRow p) (asRow q) a := by
  intro a ha
  obtain ⟨⟨j,v⟩,hv,rfl⟩ := List.mem_map.mp ha
  obtain ⟨hj,rfl⟩ := selected_entry hv
  apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
  · exact (asRow_bit p ⟨i,hi⟩ ⟨j,hj⟩).symm.trans (ofRows_bit _ _ ⟨i,hi⟩).symm
  · exact (asRow_bit q ⟨i,hi⟩ ⟨j,hj⟩).symm.trans (ofRows_bit _ _ ⟨i,hi⟩).symm

def liftGoal (m : Nat) (v : Nat → Bits) : Bits :=
  let x := fun j => if m.testBit j then v j else 0
  (x 0 &&& x 1) ||| (x 0 &&& x 2) ||| (x 0 &&& x 3) ||| (x 1 &&& x 2) ||| (x 1 &&& x 4) ||| (x 2 &&& x 5) ||| (x 3 &&& x 6) ||| (x 4 &&& x 6) ||| (x 5 &&& x 7) ||| (x 6 &&& x 7)
theorem bit_vertex (m : Nat) (v : Nat → Bits) (i : Fin 70) (j : Fin 9) :
    bit (asRow v i) (vertex m j.val) =
    ((if m.testBit j.val then v j.val else 0) : Bits).getLsbD i.val := by
  by_cases hh : m.testBit j.val = true
  · simpa [vertex,hh] using asRow_bit v i j
  · simp [vertex,hh,bit_zero]
theorem bit_liftGoal (m : Nat) (v : Nat → Bits) (i : Fin 70) :
    bit (asRow v i) (graphGoal m) = (liftGoal m v).getLsbD i.val := by
  have pos (j : Nat) (hj : j<9) : (vertex m j).getLsbD (asRow v i).val = ((if m.testBit j then v j else 0) : Bits).getLsbD i.val := bit_vertex m v i ⟨j,hj⟩
  simp only [bit,graphGoal,liftGoal,BitVec.getLsbD_and,BitVec.getLsbD_or]
  simp only [pos 0 (by decide),pos 1 (by decide),pos 2 (by decide),pos 3 (by decide),pos 4 (by decide),pos 5 (by decide),pos 6 (by decide),pos 7 (by decide)]
abbrev Cov := Bits × Bits × Bits

def addCov (z : Bits) (c : Cov) : Cov :=
  (z ||| c.1, (z &&& ~~~c.1) ||| (c.2.1 &&& ~~~z),
   (z &&& c.2.1) ||| (c.2.2 &&& ~~~z))

def coverage (d : Bool) (v : List Decor) : Cov :=
  v.foldr (fun a c => addCov (column d a.2) c) (0,0,0)

def takeOne (c : Cov) (a : Bits) : Bits := c.1 &&& ~~~(c.2.1 &&& a)
def takeTwo (c : Cov) (a b : Bits) : Bits :=
  c.1 &&& ~~~((c.2.1 &&& (a ||| b)) ||| (c.2.2 &&& (a &&& b)))

private theorem cov_one (c : Cov) (a : Bits) : takeOne (addCov a c) a=c.1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [takeOne,addCov,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and]
  cases a.getLsbD i <;> cases c.1.getLsbD i <;> cases c.2.1.getLsbD i <;> rfl

private theorem cov_two (c : Cov) (a b : Bits) : takeTwo (addCov a (addCov b c)) a b=c.1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [takeTwo,addCov,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.1.getLsbD i <;>
    cases c.2.1.getLsbD i <;> cases c.2.2.getLsbD i <;> rfl

private theorem add_swap (c : Cov) (a b : Bits) : addCov a (addCov b c)=addCov b (addCov a c) := by
  apply Prod.ext
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [addCov,BitVec.getLsbD_or]
    cases a.getLsbD i <;> cases b.getLsbD i <;> rfl
  · apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
      simp only [addCov,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and] <;>
      cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.1.getLsbD i <;>
      cases c.2.1.getLsbD i <;> cases c.2.2.getLsbD i <;> rfl

private theorem cov_perm (d : Bool) {l r : List Decor} (h : l.Perm r) : coverage d l=coverage d r := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact congrArg (addCov (column d a.2)) ih
  | swap a b t => exact add_swap _ _ _
  | trans _ _ h1 h2 => exact h1.trans h2

theorem cov_word (d : Bool) (v : List Decor) {r s} (good : ∀ a ∈ v, faithful r s a) :
    (coverage d v).1 = covered d (pairSig r s) (v.map Prod.fst) := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    change (column d a.2 ||| (coverage d v).1) = column d (pairSig r s a.1) ||| _
    rw [show a.2=pairSig r s a.1 from good _ (by simp),ih (fun a ha => good a (by simp [ha]))]

def delOne (ws : List Decor) (a : Decor) (keep : Bool) :=
  if keep then ws else ws.erase a
def delTwo (ws : List Decor) (a b : Decor) (ka kb : Bool) :=
  delOne (delOne ws a ka) b kb

theorem delOne_perm {ws : List Decor} (a : Decor) (ha : a ∈ ws) :
    ws.Perm (a::ws.erase a) := List.perm_cons_erase ha

theorem cover_one {ws : List Decor} (d : Bool) (a : Decor) (ha : a ∈ ws) (keep : Bool) :
    (coverage d (delOne ws a keep)).1 =
      (if keep then (coverage d ws).1 else takeOne (coverage d ws) (column d a.2)) := by
  cases keep
  · change (coverage d (ws.erase a)).1 = takeOne (coverage d ws) _
    rw [cov_perm d (delOne_perm a ha)]
    exact (cov_one _ _).symm
  · rfl
theorem delTwo_perm {ws : List Decor} (a b : Decor) (ha : a ∈ ws) (hb : b ∈ ws) (hne : a≠b) :
    ws.Perm (a::b::(ws.erase a).erase b) := by
  have hm : b ∈ ws.erase a := (List.mem_erase_of_ne (Ne.symm hne)).mpr hb
  exact (delOne_perm a ha).trans (List.Perm.cons _ (delOne_perm b hm))

theorem cover_two {ws : List Decor} (d : Bool) (a b : Decor) (ha : a ∈ ws) (hb : b ∈ ws)
    (ne : a ≠ b) (ka kb : Bool) :
    (coverage d (delTwo ws a b ka kb)).1 =
      (if ka then (if kb then (coverage d ws).1 else takeOne (coverage d ws) (column d b.2))
       else if kb then takeOne (coverage d ws) (column d a.2)
       else takeTwo (coverage d ws) (column d a.2) (column d b.2)) := by
  cases ka <;> cases kb
  · change (coverage d ((ws.erase a).erase b)).1 = takeTwo (coverage d ws) _ _
    rw [cov_perm d (delTwo_perm a b ha hb ne)]
    exact (cov_two _ _ _).symm
  · exact cover_one d a ha false
  · exact cover_one d b hb false
  · rfl

def sameWords (a b : List Sig) := (a.all (fun x => b.contains x)) && (b.all (fun x => a.contains x))
theorem sameWords_sound {xs ys} (h : sameWords xs ys = true) : xs.toFinset=ys.toFinset := by
  simp only [sameWords,Bool.and_eq_true,List.all_eq_true,List.contains_eq_mem,decide_eq_true_eq] at h
  ext a
  simp only [List.mem_toFinset]
  exact ⟨h.1 a,h.2 a⟩

def keyWord (v : Sig) :=
  let n := v.toNat % 18446744073709551557
  let b := n*0x9e3779b97f4a7c15
  let y := (b ^^^ (b >>> 27))*0x517cc1b727220a95
  (y ^^^ (y >>> 41)) % 18446744073709551557
def keySet (xs : List Sig) := xs.foldl (fun v x => v+keyWord x) 0

def closeChild (pools : List BoundPool) (links : Nat → List (List Sig)) (k : Nat)
    (rest : List Sig) (op : Choice) :=
  let ws := choiceVal op::rest
  (links (keySet ws)).any (sameWords ws) || pools.any (fun p => scalarPoolCut p k rest op)

theorem closeChild_sound {raw T pools links k rest op}
    (pValid : ∀ p ∈ pools, ValidPool raw T p)
    (lValid : ∀ tag xs, xs ∈ links tag → Impossible T k (List.toFinset xs))
    (nd : (choiceVal op :: rest).Nodup)
    (h : closeChild pools links k rest op = true) :
    Impossible T k (choiceVal op :: rest).toFinset := by
  simp only [closeChild,Bool.or_eq_true,List.any_eq_true] at h
  rcases h with ⟨xs,hx,ok⟩ | ⟨p,hp,ok⟩
  · rw [sameWords_sound ok]
    exact lValid _ _ hx
  · exact scalarPoolCut_sound (pValid _ hp) nd ok

abbrev CovPair := Cov × Cov
def preCov (ws : List Decor) : CovPair := (coverage false ws,coverage true ws)
def getCov (c : CovPair) (d : Bool) := if d then c.2 else c.1
theorem get_preCov (ws) (d : Bool) : getCov (preCov ws) d = coverage d ws := by cases d <;> rfl
def restCov (v : Cov) (a b : Bits) (un ka kb : Bool) :=
  if un then (if ka then v.1 else takeOne v a) else
    if ka then (if kb then v.1 else takeOne v b)
    else if kb then takeOne v a else takeTwo v a b
def opKeep (un ka kb : Bool) (a b : Decor) (ws : List Decor) :=
  if un then delOne ws a ka else delTwo ws a b ka kb

theorem rest_coverage {ws : List Decor} {a b : Decor} (ha : a ∈ ws) (hb : b ∈ ws)
    (un ka kb d : Bool) (ne : un=false → a≠b) :
    (coverage d (opKeep un ka kb a b ws)).1 =
      restCov (getCov (preCov ws) d) (column d a.2) (column d b.2) un ka kb := by
  rw [get_preCov]
  cases un
  · exact cover_two d a b ha hb (ne rfl) ka kb
  · exact cover_one d a ha ka

theorem delOne_sub (ws : List Decor) (a : Decor) (k : Bool) : (delOne ws a k).Sublist ws := by
  cases k
  · exact List.erase_sublist
  · exact List.Sublist.refl _
theorem keep_sub (ws : List Decor) (a b : Decor) (un ka kb : Bool) :
    (opKeep un ka kb a b ws).Sublist ws := by
  cases un
  · exact (delOne_sub _ _ _).trans (delOne_sub _ _ _)
  · exact delOne_sub _ _ _
theorem len_keep (ws : List Decor) (a b : Decor) (un ka kb : Bool) (ha : a ∈ ws) (hb : b ∈ ws)
    (ne : un=false → a≠b) :
    (opKeep un ka kb a b ws).length =
      ws.length - (if ka then 0 else 1) - (if un || kb then 0 else 1) := by
  cases un
  · have hm : b ∈ ws.erase a := (List.mem_erase_of_ne (Ne.symm (ne rfl))).mpr hb
    cases ka <;> cases kb <;> simp [opKeep,delTwo,delOne,List.length_erase_of_mem ha,List.length_erase_of_mem hb,List.length_erase_of_mem hm]
  · cases ka <;> cases kb <;> simp [opKeep,delOne,List.length_erase_of_mem ha]

def movedDecor (op : Nat) (a b : Decor) := codeDecor op a b
def movedChoice (op : Nat) (a b : Decor) : Choice := (op,a.1,b.1)
theorem moved_full (op) (a b : Decor) :
    (movedDecor op a b).1 = choiceVal (movedChoice op a b) := by
  by_cases h : op=2
  · simp [movedDecor,codeDecor,h,dneg,choiceVal,movedChoice]
  · cases hh : op==1 <;> simp [movedDecor,codeDecor,h,hh,dbin,choiceVal,movedChoice]
theorem moved_faithful {r s a b} (ha : faithful r s a) (hb : faithful r s b) (op : Nat) :
    faithful r s (movedDecor op a b) := by
  unfold movedDecor codeDecor
  split
  · exact faithful_neg ha
  · exact faithful_bin _ ha hb

abbrev NodeContext := Nat × Nat × List Decor × CovPair × List BoundPool × (Nat → List (List Sig))
def evalMove (c : NodeContext) (op : Nat) (a b z : Decor) (ka kb : Bool) :=
  let (cap,n,ws,cov,pools,links) := c
  let un := op==2
  let len := 1+(n - (if ka then 0 else 1) - (if un || kb then 0 else 1))
  if len>cap then true else
    let d := len==cap
    let rs := restCov (getCov cov d) (column d a.2) (column d b.2) un ka kb
    if (rs ||| column d z.2) != BitVec.allOnes 70 then true else
    if !properB z.1 || ws.any (fun v => v.1==z.1) then true else
      let rest := (opKeep un ka kb a b ws).map Prod.fst
      closeChild pools links (cap-1) rest (movedChoice op a b)

def moveFront (ws : List Decor) (op : Nat) (a b : Decor) (ka kb : Bool) :=
  (movedDecor op a b).1 :: (opKeep (op==2) ka kb a b ws).map Prod.fst
theorem evalMove_sound {raw T r s ws pools links cap a b op ka kb}
    (pairs : properPairs T r s) (faith : ∀ w ∈ ws, faithful r s w)
    (nd : (ws.map Prod.fst).Nodup) (ha : a ∈ ws) (hb : b ∈ ws)
    (ne : (op==2)=false → a≠b) (hcap : 0<cap)
    (pv : ∀ p ∈ pools, ValidPool raw T p)
    (lv : ∀ tag xs, xs ∈ links tag → Impossible T (cap-1) (List.toFinset xs))
    (pro : proper (movedDecor op a b).1) (fresh : (movedDecor op a b).1 ∉ ws.map Prod.fst)
    (test : evalMove (cap,ws.length,ws,preCov ws,pools,links) op a b (movedDecor op a b) ka kb = true) :
    Impossible T (cap-1) (moveFront ws op a b ka kb).toFinset := by
  let z := movedDecor op a b
  let rest := opKeep (op==2) ka kb a b ws
  let child := z.1 :: rest.map Prod.fst
  have sub : rest.Sublist ws := keep_sub _ _ _ _ _ _
  have ndc : child.Nodup := List.nodup_cons.mpr ⟨fun hm => fresh ((sub.map _).subset hm),
    nd.sublist (sub.map _)⟩
  have fr : ws.any (fun v => v.1==z.1) = false := by
    apply Bool.eq_false_iff.mpr
    intro hh
    obtain ⟨x,hx,he⟩ := List.any_eq_true.mp hh
    exact fresh (beq_iff_eq.mp he ▸ List.mem_map_of_mem hx)
  have pp : properB z.1 = true := by simpa [properB,proper] using pro
  have leq : 1+(ws.length-(if ka then 0 else 1)-(if (op==2) || kb then 0 else 1)) = child.length := by
    change _ = (z.1::rest.map Prod.fst).length
    rw [List.length_cons,List.length_map,len_keep _ _ _ _ _ _ ha hb ne,Nat.add_comm 1]
  intro k t hk h
  have hsz := (live_size h).2
  change child.toFinset.card + t ≤ k+1 at hsz
  rw [List.toFinset_card_of_nodup ndc] at hsz
  have len : child.length ≤ cap := by omega
  unfold evalMove at test
  change (if 1+(ws.length-_ - _) > cap then true else _) = true at test
  rw [leq,if_neg (by omega)] at test
  have sep := cover_required h hk ndc (pair_sep pairs)
  have ce : cap-1+1=cap := by omega
  rw [ce] at sep
  let d := child.length==cap
  have g : (coverage d rest).1 = covered d (pairSig r s) (rest.map Prod.fst) :=
    cov_word _ _ (fun v hv => faith _ (sub.subset hv))
  have rz := rest_coverage ha hb (op==2) ka kb d ne
  have hf := moved_faithful (faith _ ha) (faith _ hb) op
  have deq : decide (child.length=cap) = (child.length==cap) := by by_cases he : child.length=cap <;> simp [he]
  change covered (decide (child.length = cap)) (pairSig r s) child = BitVec.allOnes 70 at sep
  rw [deq] at sep
  change column d (pairSig r s z.1) ||| covered d (pairSig r s) (rest.map Prod.fst) = _ at sep
  change z.2 = pairSig r s z.1 at hf
  rw [←hf,←g,rz,BitVec.or_comm] at sep
  have be : ((restCov (getCov (preCov ws) d) (column d a.2) (column d b.2) (op==2) ka kb ||| column d z.2) != BitVec.allOnes 70) = false := by simp [sep]
  change (if (_ != _) then true else if !properB z.1 || ws.any (fun v => v.1==z.1) then true else _) = true at test
  rw [be,pp,fr] at test
  have val := moved_full op a b
  change z.1 = _ at val
  change Live T k t child.toFinset at h
  have nd' := ndc
  change (z.1::rest.map Prod.fst).Nodup at nd'
  change Live T k t (z.1::rest.map Prod.fst).toFinset at h
  rw [val] at nd' h
  exact closeChild_sound pv lv nd' test k t hk h

def testPair (ctx : NodeContext) (a b : Decor) (d : Bool) :=
  let op := if d then 1 else 0
  let z := movedDecor op a b
  let attempt := evalMove ctx op a b z
  attempt false false && attempt true false && attempt false true && attempt true true
def testRow (ctx : NodeContext) (a : Decor) (bs : List Decor) :=
  let z := movedDecor 2 a a
  evalMove ctx 2 a a z false false && evalMove ctx 2 a a z true true &&
    bs.all (fun b => testPair ctx a b false && testPair ctx a b true)
def testAll (ctx : NodeContext) : List Decor → Bool
  | [] => true
  | a::bs => testRow ctx a bs && testAll ctx bs

theorem all_unary {ctx ws} (h : testAll ctx ws=true) {a : Decor} (ha : a∈ws) (keep : Bool) :
    evalMove ctx 2 a a (movedDecor 2 a a) keep keep=true := by
  induction ws with
  | nil => simp at ha
  | cons w ws ih =>
    simp only [testAll,Bool.and_eq_true,testRow] at h
    rcases List.mem_cons.mp ha with rfl | hm
    · cases keep
      · exact h.1.1.1
      · exact h.1.1.2
    · exact ih h.2 hm

theorem all_binary {ctx ws} (h : testAll ctx ws=true) {a b : Decor} (ha : a∈ws) (hb : b∈ws)
    (ne : a≠b) (d : Bool) : testPair ctx a b d=true ∨ testPair ctx b a d=true := by
  induction ws with
  | nil => simp at ha
  | cons w ws ih =>
    simp only [testAll,Bool.and_eq_true,testRow,List.all_eq_true] at h
    rcases List.mem_cons.mp ha with rfl | haTail
    · have bm := (List.mem_cons.mp hb).resolve_left (Ne.symm ne)
      left
      cases d <;> first | exact (h.1.2 b bm).1 | exact (h.1.2 b bm).2
    · rcases List.mem_cons.mp hb with rfl | hbTail
      · right
        cases d <;> first | exact (h.1.2 a haTail).1 | exact (h.1.2 a haTail).2
      · exact ih h.2 haTail hbTail

theorem testPair_at {ctx a b d} (h : testPair ctx a b d = true) (ka kb : Bool) :
    evalMove ctx (if d then 1 else 0) a b (movedDecor (if d then 1 else 0) a b) ka kb = true := by
  simp only [testPair,Bool.and_eq_true] at h
  cases ka <;> cases kb <;> first | exact h.1.1.1 | exact h.1.2 | exact h.1.1.2 | exact h.2

theorem keep_mem {v : List Sig} {w : Sig} (a : Sig) (k : Bool) :
    w ∈ kept k a v ↔ (w=a ∧ k=true) ∨ w∈v := by cases k <;> simp [kept]
theorem mem_delone {v : List Decor} (nd : v.Nodup) (a w : Decor) (k : Bool) :
    w ∈ delOne v a k ↔ w∈v ∧ (w≠a ∨ k=true) := by
  cases k <;> simp [delOne,nd.mem_erase_iff,and_comm]

theorem unique_value {ws : List Decor} (nd : (ws.map Prod.fst).Nodup) {a b : Decor}
    (ha : a∈ws) (hb : b∈ws) (eq : a.1=b.1) : a=b := by
  induction ws with
  | nil => simp at ha
  | cons w ws ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp ha with rfl | haTail <;> rcases List.mem_cons.mp hb with rfl | hbTail
    · rfl
    · exact False.elim (hn (eq ▸ List.mem_map_of_mem hbTail))
    · exact False.elim (hn (eq.symm ▸ List.mem_map_of_mem haTail))
    · exact ih ht haTail hbTail

theorem kept_value {ws : List Decor} (nd : (ws.map Prod.fst).Nodup) {a b : Decor}
    (ha : a ∈ ws) (hb : b ∈ ws) (un ka kb : Bool) (v : Sig) :
    v ∈ (opKeep un ka kb a b ws).map Prod.fst ↔
    v ∈ ws.map Prod.fst ∧ (v≠a.1 ∨ ka=true) ∧ (un=true ∨ v≠b.1 ∨ kb=true) := by
  have wn := nd.of_map
  have dn := wn.sublist (delOne_sub ws a ka)
  cases un <;> simp only [opKeep,Bool.false_eq_true,ite_false,ite_true,delTwo,List.mem_map,
    mem_delone wn,mem_delone dn,or_false,false_or,true_or,and_true] <;> constructor
  all_goals
    first
    | rintro ⟨w,hw,rfl⟩
      first
      | exact ⟨⟨_,hw.1.1,rfl⟩,hw.1.2.imp (fun ne eq => ne (unique_value nd hw.1.1 ha eq)) id,
          hw.2.imp (fun ne eq => ne (unique_value nd hw.1.1 hb eq)) id⟩
      | exact ⟨⟨_,hw.1,rfl⟩,hw.2.imp (fun ne eq => ne (unique_value nd hw.1 ha eq)) id⟩
    | rintro ⟨⟨w,hm,rfl⟩,h1,h2⟩
      exact ⟨w,⟨⟨hm,h1.imp (fun ne eq => ne (congrArg Prod.fst eq)) id⟩,
        h2.imp (fun ne eq => ne (congrArg Prod.fst eq)) id⟩,rfl⟩
    | rintro ⟨⟨w,hm,rfl⟩,h1⟩
      exact ⟨w,⟨hm,h1.imp (fun ne eq => ne (congrArg Prod.fst eq)) id⟩,rfl⟩

theorem unary_front {ws : List Decor} (nd : (ws.map Prod.fst).Nodup) {a : Decor} (ha : a∈ws)
    (keep : Bool) :
    (moveFront ws 2 a a keep keep).toFinset = (childOne (ws.map Prod.fst) a.1 keep).toFinset := by
  ext v
  simp only [moveFront,childOne,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,
    kept_value nd ha ha,keep_mem,nd.mem_erase_iff,movedDecor,codeDecor,dneg,ite_true,
    Nat.reduceBEq,true_or,and_true]
  have av := List.mem_map_of_mem (f:=Prod.fst) ha
  by_cases e : v=a.1 <;> cases keep <;> simp_all

private theorem binary_front {ws : List Decor} (nd : (ws.map Prod.fst).Nodup) {a b : Decor}
    (ha : a∈ws) (hb : b∈ws) (ne : a.1≠b.1) (d ka kb : Bool) :
    (moveFront ws (if d then 1 else 0) a b ka kb).toFinset =
      (childTwo (ws.map Prod.fst) a.1 b.1 d ka kb).toFinset := by
  ext v
  have av := List.mem_map_of_mem (f:=Prod.fst) ha
  have bv := List.mem_map_of_mem (f:=Prod.fst) hb
  cases d <;> simp only [moveFront,childTwo,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,
    kept_value nd ha hb,keep_mem,(nd.erase _).mem_erase_iff,nd.mem_erase_iff,movedDecor,codeDecor,dbin,
    Bool.false_eq_true,Nat.reduceBEq,ite_true,ite_false,false_or]
  all_goals by_cases va : v=a.1 <;> by_cases vb : v=b.1 <;> cases ka <;> cases kb <;> simp_all

theorem childTwo_swap (v : List Sig) (nd : v.Nodup) (a b : Sig) (d ka kb : Bool) :
    (childTwo v a b d ka kb).toFinset = (childTwo v b a d kb ka).toFinset := by
  ext x
  simp only [childTwo,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,
    keep_mem,(nd.erase _).mem_erase_iff,nd.mem_erase_iff,bin_comm d b a]
  tauto

theorem node_sound {raw T r s ws pools links cap}
    (pairs : properPairs T r s) (faith : ∀ w ∈ ws, faithful r s w)
    (nd : (ws.map Prod.fst).Nodup) (out : T ∉ ws.map Prod.fst)
    (pv : ∀ p ∈ pools, ValidPool raw T p)
    (lv : ∀ tag xs, xs ∈ links tag → Impossible T (cap-1) (List.toFinset xs))
    (checks : testAll (cap,ws.length,ws,preCov ws,pools,links) ws = true) :
    Impossible T cap (ws.map Prod.fst).toFinset := by
  by_cases hc : cap=0
  · intro k t hk h
    have ke : k=0 := by omega
    subst k
    generalize he : (ws.map Prod.fst).toFinset = S at h
    obtain ⟨_,_,rfl⟩ := h
    exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  have hc' : 0<cap := by omega
  apply enum_step nd out
  · intro v hv keep fresh pro len
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
    have hf := unary_front nd ha keep
    rw [←hf]
    exact evalMove_sound pairs faith nd ha ha (by simp) hc' pv lv pro fresh (all_unary checks ha keep)
  · intro a ha b hb d ka kb ne fresh pro len
    obtain ⟨a,haW,rfl⟩ := List.mem_map.mp ha
    obtain ⟨b,hbW,rfl⟩ := List.mem_map.mp hb
    have ab : a≠b := fun e => ne (congrArg Prod.fst e)
    have one (a b : Decor) (aa : a∈ws) (bb : b∈ws) (ne' : a.1≠b.1) (ka kb : Bool)
        (pr : proper (bin d a.1 b.1)) (fr : bin d a.1 b.1 ∉ ws.map Prod.fst)
        (test : testPair (cap,ws.length,ws,preCov ws,pools,links) a b d = true) :
        Impossible T (cap-1) (childTwo (ws.map Prod.fst) a.1 b.1 d ka kb).toFinset := by
      rw [←binary_front nd aa bb ne']
      have eq : (movedDecor (if d then 1 else 0) a b).1 = bin d a.1 b.1 := by cases d <;> rfl
      exact evalMove_sound pairs faith nd aa bb (fun _ e => ne' (congrArg Prod.fst e)) hc' pv lv
        (eq ▸ pr) (eq ▸ fr) (testPair_at test ka kb)
    rcases all_binary checks haW hbW ab d with hh | hh
    · exact one a b haW hbW ne ka kb pro fresh hh
    · rw [childTwo_swap _ nd]
      exact one b a hbW haW (Ne.symm ne) kb ka (bin_comm d a.1 b.1 ▸ pro)
        (bin_comm d a.1 b.1 ▸ fresh) hh

theorem agree_inputs (r s : Row) (h : ∀ a ∈ inputs, bit r a = bit s a) : r=s := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j<9
  · let i : Fin 9 := ⟨j,hj⟩
    have hm : inputs.getD i.val zero ∈ inputs := by
      rw [← input_list]
      exact List.mem_ofFn.mpr ⟨i,rfl⟩
    exact (input_coords i r).symm.trans ((h _ hm).trans (input_coords i s))
  · have le : 512 ≤ 2^j := by
      change 2^9 ≤ 2^j
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le r.isLt le)).trans
      (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le s.isLt le)).symm

def composedOK (p q : List Move) := inputs.all (fun a => movedWord p (movedWord q a) == a)
theorem composed_id {p q} (h : composedOK p q = true) (r : Row) :
    movedRow q (movedRow p r) = r := by
  apply agree_inputs
  intro a ha
  rw [←bit_moved,←bit_moved]
  have eq := beq_iff_eq.mp (List.all_eq_true.mp h a ha)
  rw [eq]

def autoOK (T : Sig) (p : List Move) :=
  (movedWord p T == T) && composedOK p p.reverse && composedOK p.reverse p
theorem rotate_excluded {T n} {ws : List Sig} (hi : Impossible T n ws.toFinset)
    (p : List Move) (ok : autoOK T p = true) : Impossible T n (ws.map (movedWord p.reverse)).toFinset := by
  simp only [autoOK,Bool.and_eq_true,beq_iff_eq] at ok
  have onto : Function.Surjective (movedRow p) := fun r => ⟨movedRow p.reverse r,composed_id ok.2 r⟩
  intro k t hk h
  have run := live_rename h (movedRow p) onto
  have goal : rename (movedRow p) T = T := (moved_eq_rename p T).symm.trans ok.1.1
  have inv (x : Sig) : rename (movedRow p) (movedWord p.reverse x) = x := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    change bit ⟨j,hj⟩ _ = bit ⟨j,hj⟩ _
    rw [bit_rename,bit_moved,composed_id ok.1.2]
  have back : (ws.map (movedWord p.reverse)).toFinset.image (rename (movedRow p)) = ws.toFinset := by
    ext a
    simp only [Finset.mem_image,List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨v,⟨w,hw,rfl⟩,rfl⟩
      simpa only [inv] using hw
    · intro ha
      exact ⟨_,⟨a,ha,rfl⟩,inv a⟩
  rw [goal,back] at run
  exact hi k t hk run

abbrev Packing := Nat × Nat × Nat × Nat × Nat × Nat × Nat × (Nat → Nat)
def emptyPacking : Packing := (0,0,0,0,0,0,0,fun _ => 0)
def packedAt (word : Nat → Nat) (pos len : Nat) :=
  let i := pos/8192
  let shift := pos % 8192
  let lo := word i >>> shift
  if shift+len ≤ 8192 then lo &&& ((1 <<< len)-1)
  else (lo ||| (word (i+1) <<< (8192-shift))) &&& ((1 <<< len)-1)

def lookupWord (nb slots sw vw iw pw : Nat) (data : Nat → Nat) (h : Nat) : Option (Nat × Nat) :=
  let a := h % nb
  let sh := packedAt data (a*sw) sw
  let row := (h/nb+sh)%slots
  let word := packedAt data (nb*sw+row*vw) vw
  if (word >>> (iw+pw)) == h/(nb*slots)%16 then
    some (word &&& ((1 <<< iw)-1),(word >>> iw) &&& ((1 <<< pw)-1))
  else none

abbrev IndexTree (α : Type) := List α
abbrev IndexTree.read {α} (xs : IndexTree α) (i : Nat) : Option α := xs[i]?
abbrev IndexTree.values {α} (xs : IndexTree α) : List α := xs
theorem IndexTree.read_mem {α} (tree : IndexTree α) {i x} (e : IndexTree.read tree i=some x) :
    x ∈ IndexTree.values tree := List.mem_of_getElem? e

abbrev Forest := Nat × Nat × (Nat → Bits × Bits) × List ColumnInfo × Array (List Nat) ×
  (Nat → Packing) × (Nat → Nat → Option (Nat × Nat))
abbrev Forest.mask (g : Forest) : Nat := g.1
abbrev Forest.cap (g : Forest) : Nat := g.2.1
abbrev Forest.samples (g : Forest) : Nat → Bits × Bits := g.2.2.1
abbrev Forest.cols (g : Forest) : List ColumnInfo := g.2.2.2.1
abbrev Forest.autos (g : Forest) : Array (List Nat) := g.2.2.2.2.1
abbrev Forest.levels (g : Forest) : Nat → Packing := g.2.2.2.2.2.1
abbrev Forest.index (g : Forest) : Nat → Nat → Option (Nat × Nat) := g.2.2.2.2.2.2

def wiresOf (g : Forest) :=
  let ws := rawDecor g.mask (fun j => (g.samples j).1) (fun j => (g.samples j).2)
  if g.mask.testBit 9 then ws ++ [dneg (ws.getD 0 defaultDecor)] else ws
theorem wires_faithful (g : Forest) : ∀ a ∈ wiresOf g,
    faithful (asRow fun j => (g.samples j).1) (asRow fun j => (g.samples j).2) a := by
  have base := raw_faithful g.mask (fun j => (g.samples j).1) (fun j => (g.samples j).2)
  intro a ha
  unfold wiresOf at ha
  split at ha
  · rcases List.mem_append.mp ha with hm | hm
    · exact base _ hm
    · obtain rfl := List.mem_singleton.mp hm
      exact faithful_neg (faithful_get base 0)
  · exact base _ ha

def targetOf (g : Forest) := chartGoal g.mask
def chartSamples (m : Nat) (v : Nat → Bits) := liftGoal m v
theorem chart_bit (m : Nat) (v : Nat → Bits) (i : Fin 70) :
    bit (asRow v i) (chartGoal m) = (chartSamples m v).getLsbD i.val := bit_liftGoal m v i
theorem chart_pairs {m : Nat} {p q : Nat → Bits}
    (hp : chartSamples m p = BitVec.allOnes 70) (hq : chartSamples m q = 0) :
    properPairs (chartGoal m) (asRow p) (asRow q) := by
  intro i
  simp only [chart_bit,hp,hq,BitVec.getLsbD_allOnes,i.isLt,decide_true,BitVec.getLsbD_zero]
  simp
def selectLive {α : Type} (bits : Nat) : List α → List α
  | [] => []
  | w::ws => if bits &&& 1 == 1 then w::selectLive (bits >>> 1) ws else selectLive (bits >>> 1) ws
theorem selectLive_sub {α : Type} (bits : Nat) (ws : List α) : (selectLive bits ws).Sublist ws := by
  induction ws generalizing bits with
  | nil => exact List.Sublist.slnil
  | cons a ws ih =>
    unfold selectLive
    split
    · exact List.Sublist.cons₂ _ (ih _)
    · exact List.Sublist.cons _ (ih _)

def storedDepth (_g : Forest) (depth : Nat) := depth
def readNode (g : Forest) (k i : Nat) : Nat × List Decor × List Decor :=
  let raw := wiresOf g
  let (_,depth,_,_,_,_,_,data) := g.levels k
  let len := 10*storedDepth g depth
  let width := len+raw.length+depth
  let recp := packedAt data (i*width) width
  let stored := recp &&& ((1 <<< len)-1)
  let ops := stored
  let bank := decodeBank depth ops raw
  (ops,bank,selectLive (recp >>> len) bank)

def getFieldV (x pos width : Nat) := (x >>> pos) &&& ((1 <<< width)-1)
def chosenSteps (bank : List Decor) (ops paid : Nat) : Nat → List Choice
  | 0 => []
  | n+1 =>
    let more := chosenSteps bank (ops >>> 10) (paid >>> 1) n
    if paid &&& 1 == 0 then more else
      (getFieldV ops 8 2,(bank.getD (ops &&& 15) defaultDecor).1,
        (bank.getD (getFieldV ops 4 4) defaultDecor).1) :: more

def buildRule (g : Forest) (ops d : Nat) (bank : List Decor) (idx paid : Nat) : Option BoundPool :=
  (IndexTree.read g.cols idx).bind fun ci =>
    materialize (vars g.mask) (chosenSteps bank ops paid d) (subcube ci.1 ci.2.1) ci.2.2.2.2

theorem buildRule_sound (g : Forest)
    (cols : ∀ ci ∈ (IndexTree.values g.cols), Slice (vars g.mask) (targetOf g) (subcube ci.1 ci.2.1) ci.2.2.2.2)
    {i ops depth bank paid c} (h : buildRule g ops depth bank i paid = some c) :
    ValidPool (vars g.mask) (targetOf g) c := by
  unfold buildRule at h
  cases e : IndexTree.read g.cols i with
  | none => simp [e] at h
  | some ci =>
    simp only [e,Option.bind_some] at h
    apply materialize_sound _ h
    exact cols ci (IndexTree.read_mem g.cols e)

def getPairs (data : Nat → Nat) (w v : Nat) : Nat → Nat → List (Nat × Nat)
  | 0,_ => []
  | n+1,pos =>
    let x := packedAt data pos (w+v)
    (x &&& ((1 <<< w)-1),x >>> w) :: getPairs data w v n (pos+w+v)

def stateSet (g : Forest) (k i : Nat) := (readNode g k i).2.2.map Prod.fst
def linkedSet (g : Forest) (k : Nat) (pair : Nat × Nat) : Option (List Sig) :=
  if pair.1 ≥ (g.levels k).1 then none else
    (g.autos[pair.2]?).map fun perm => (stateSet g k pair.1).map (movedWord (perm.map swapRows).reverse)

theorem linkedSet_sound (g : Forest) (k : Nat)
    (names : ∀ x ∈ g.autos.toList, autoOK (targetOf g) (x.map swapRows) = true)
    (earlier : ∀ i < (g.levels k).1, Impossible (targetOf g) k (stateSet g k i).toFinset)
    {pair out} (h : linkedSet g k pair = some out) :
    Impossible (targetOf g) k out.toFinset := by
  unfold linkedSet at h
  split at h
  · contradiction
  next valid =>
    cases e : g.autos[pair.2]? with
    | none => simp [e] at h
    | some perm =>
      simp only [e,Option.map_some,Option.some.injEq] at h
      subst out
      exact rotate_excluded (earlier _ (by omega)) _ (names _ (by simpa using Array.mem_of_getElem? e))

def nodeVerified (g : Forest) (k i : Nat) :=
  let raw := wiresOf g
  let (num,depth,cw,iw,pw,offw,lw,data) := g.levels k
  let (ops,bank,ws) := readNode g k i
  let values := ws.map Prod.fst
  let start := num*(10*storedDepth g depth+raw.length+depth)
  let pos := start+num*offw+packedAt data (start+i*offw) offw
  let nr := packedAt data pos 5
  let nl := packedAt data (pos+5) lw
  let st := pos+5+lw
  let rules := (getPairs data cw depth nr st).filterMap (fun (a,b) => buildRule g ops depth bank a b)
  let ls := fun tag => ((g.index k tag).bind (linkedSet g (k-1))).toList
  decide values.Nodup && !(values.contains (targetOf g)) &&
    (if k=0 then true else testAll (k,ws.length,ws,preCov ws,rules,ls) ws)

theorem nodeVerified_sound (g : Forest) (k i : Nat)
    (samples : properPairs (targetOf g) (asRow fun j => (g.samples j).1) (asRow fun j => (g.samples j).2))
    (cols : ∀ ci ∈ (IndexTree.values g.cols), Slice (vars g.mask) (targetOf g) (subcube ci.1 ci.2.1) ci.2.2.2.2)
    (names : ∀ x ∈ g.autos.toList, autoOK (targetOf g) (x.map swapRows) = true)
    (prior : k>0 → ∀ j < (g.levels (k-1)).1, Impossible (targetOf g) (k-1) (stateSet g (k-1) j).toFinset)
    (checked : nodeVerified g k i = true) : Impossible (targetOf g) k (stateSet g k i).toFinset := by
  simp only [nodeVerified,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',List.contains_eq_mem] at checked
  have hN := checked.1.1
  have hT : targetOf g ∉ stateSet g k i := by simpa [stateSet] using checked.1.2
  by_cases h0 : k=0
  · subst k
    intro t u lo h
    have ht : t=0 := by omega
    subst t
    generalize he : (stateSet g 0 i).toFinset = S at h
    obtain ⟨_,_,rfl⟩ := h
    exact hT (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  apply node_sound (raw:=vars g.mask) samples _ hN hT _ _ (by simpa only [h0,if_false] using checked.2)
  · intro v hv
    apply decode_faithful _ _ _ _ _ (wires_faithful g) v
    exact (selectLive_sub _ _).subset hv
  · intro p hp
    obtain ⟨⟨a,b⟩,_,h⟩ := List.mem_filterMap.mp hp
    exact buildRule_sound g cols h
  · intro tag xs hx
    have e : ((g.index k tag).bind (linkedSet g (k-1)))=some xs := by simpa using hx
    obtain ⟨pair,_,h⟩ := Option.bind_eq_some_iff.mp e
    exact linkedSet_sound g _ names (prior (by omega)) h

def block (g : Forest) (k start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => nodeVerified g k (start+n) && block g k start n
theorem block_at {g k start n} (h : block g k start n=true) (j : Nat) (lo : start≤j) (hi : j<start+n) :
    nodeVerified g k j=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [block,Bool.and_eq_true] at h
    by_cases eq : j=start+n
    · simpa [eq] using h.1
    · exact ih h.2 (by omega)
theorem block_merge {g k start a b} (h : block g k start a=true)
    (h' : block g k (start+a) b=true) : block g k start (a+b)=true := by
  induction b with
  | zero => simpa using h
  | succ b ih =>
    simp only [block,Bool.and_eq_true] at h'
    simp only [Nat.add_succ,block,Bool.and_eq_true]
    exact ⟨by simpa [Nat.add_assoc] using h'.1,ih h'.2⟩

def checkedTables (g : Forest) (top : Nat) :=
  ∀ k ≤ top, block g k 0 (g.levels k).1 = true
def graphValid (g : Forest) (prior : Nat → Nat) :=
  (chartSamples g.mask (fun j => (g.samples j).1) == BitVec.allOnes 70) &&
  (chartSamples g.mask (fun j => (g.samples j).2) == 0) &&
  (IndexTree.values g.cols).all (fun c => colCheck g.mask c prior) &&
  g.autos.toList.all (fun p => autoOK (targetOf g) (p.map swapRows))

theorem forest_all (g : Forest) (top : Nat) (prior : Nat → Nat)
    (lower : ∀ q, Lower (vars q) (graphGoal q) (prior q))
    (geometry : graphValid g prior = true) (rows : checkedTables g top) :
    ∀ k ≤ top, ∀ i < (g.levels k).1, Impossible (targetOf g) k (stateSet g k i).toFinset := by
  simp only [graphValid,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at geometry
  intro k
  induction k with
  | zero =>
    intro hk i hi
    apply nodeVerified_sound g 0 i (chart_pairs geometry.1.1.1 geometry.1.1.2)
      (fun x hx => col_sound _ prior lower (geometry.1.2 x hx)) geometry.2 (by omega)
    exact block_at (rows 0 hk) i (by omega) (by omega)
  | succ k ih =>
    intro hk i hi
    apply nodeVerified_sound g _ i (chart_pairs geometry.1.1.1 geometry.1.1.2)
      (fun x hx => col_sound _ prior lower (geometry.1.2 x hx)) geometry.2
      (fun _ => by simpa using ih (by omega))
    exact block_at (rows _ hk) i (by omega) (by omega)

def indexedRoot (g : Forest) (k i : Nat) (ws : List Sig) :=
  decide (i < (g.levels k).1) && sameWords (stateSet g k i) ws
theorem root_index {g top prior k i ws} (low : ∀ q, Lower (vars q) (graphGoal q) (prior q))
    (geom : graphValid g prior = true) (blocks : checkedTables g top) (le : k ≤ top)
    (idx : indexedRoot g k i ws = true) : Impossible (targetOf g) k ws.toFinset := by
  simp only [indexedRoot,Bool.and_eq_true,decide_eq_true_eq] at idx
  rw [←sameWords_sound idx.2]
  exact forest_all g top prior low geom blocks _ le i idx.1

theorem lower_forest {g prior i hints} (low : ∀ q, Lower (vars q) (graphGoal q) (prior q))
    (geom : graphValid g prior = true) (blocks : checkedTables g g.cap)
    (idx : indexedRoot g g.cap i (vars g.mask) = true) (hp : properB (targetOf g) = true)
    (ess : checkEssential (targetOf g) (vars g.mask) (graphPairs g.mask hints) = true)
    (all : (graphPairs g.mask hints).map Prod.fst = vars g.mask) :
    Lower (vars g.mask) (targetOf g) (g.cap+1) := by
  apply lower_impossible (proper_of _ hp) _ (root_index low geom blocks (Nat.le_refl _) idx)
  intro a ha
  apply essential_ok ess a
  rw [all]
  exact List.mem_toFinset.mpr ha

theorem lower_discard {g prior ci hints} (low : ∀ q, Lower (vars q) (graphGoal q) (prior q))
    (ok : colCheck g.mask ci prior = true)
    (hp : properB (targetOf g) = true)
    (ess : checkEssential (targetOf g) (vars g.mask) (graphPairs g.mask hints) = true)
    (all : (graphPairs g.mask hints).map Prod.fst = vars g.mask)
    (nd : (vars g.mask).Nodup)
    (cut : poolCut (subcube ci.1 ci.2.1) ci.2.2.2.2 g.cap 0 (vars g.mask) (vars g.mask)=true) :
    Lower (vars g.mask) (targetOf g) (g.cap+1) := by
  apply lower_impossible (proper_of _ hp) _ (poolCut_sound (col_sound ci prior low ok) [] rfl nd cut)
  intro a ha
  apply essential_ok ess a
  rw [all]
  exact List.mem_toFinset.mpr ha

def Known (entries : List (Nat × Nat)) := ∀ e ∈ entries, Lower (vars e.1) (graphGoal e.1) e.2
theorem baseKnown : Known [] := by simp [Known]
def lanePlace (v : Nat) (upper : Nat) := 2^71*upper+v
def combineLanes {α : Type} (f : α → Bits) : List α → Nat
  | [] => 0
  | x::xs => lanePlace (f x).toNat (combineLanes f xs)
def units : Nat → Nat
  | 0 => 0
  | n+1 => lanePlace 1 (units n)
theorem laneSmall (x : Bits) : x.toNat < 2^71 :=
  lt_trans x.isLt (by decide +kernel)
theorem place_and (a b : Bits) (u v : Nat) :
    lanePlace a.toNat u &&& lanePlace b.toNat v = lanePlace (a &&& b).toNat (u &&& v) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [lanePlace,Nat.testBit_and,Nat.testBit_two_pow_mul_add _ (laneSmall _)]
  by_cases h : i<71 <;> simp only [h,ite_true,ite_false,BitVec.toNat_and,Nat.testBit_and]
theorem place_or (a b : Bits) (u v : Nat) :
    lanePlace a.toNat u ||| lanePlace b.toNat v = lanePlace (a ||| b).toNat (u ||| v) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [lanePlace,Nat.testBit_or,Nat.testBit_two_pow_mul_add _ (laneSmall _)]
  by_cases h : i<71 <;> simp only [h,ite_true,ite_false,BitVec.toNat_or,Nat.testBit_or]
theorem place_xor (a b : Bits) (u v : Nat) :
    lanePlace a.toNat u ^^^ lanePlace b.toNat v = lanePlace (a ^^^ b).toNat (u ^^^ v) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [lanePlace,Nat.testBit_xor,Nat.testBit_two_pow_mul_add _ (laneSmall _)]
  by_cases h : i<71 <;> simp only [h,ite_true,ite_false,BitVec.toNat_xor,Nat.testBit_xor]
theorem lanes_and {α} (f g : α → Bits) (xs) :
    combineLanes f xs &&& combineLanes g xs = combineLanes (fun x => f x &&& g x) xs := by
  induction xs with
  | nil => simp [combineLanes]
  | cons a xs ih => simp only [combineLanes,place_and,ih]
theorem lanes_or {α} (f g : α → Bits) (xs) :
    combineLanes f xs ||| combineLanes g xs = combineLanes (fun x => f x ||| g x) xs := by
  induction xs with
  | nil => simp [combineLanes]
  | cons a xs ih => simp only [combineLanes,place_or,ih]
theorem lanes_xor {α} (f g : α → Bits) (xs) :
    combineLanes f xs ^^^ combineLanes g xs = combineLanes (fun x => f x ^^^ g x) xs := by
  induction xs with
  | nil => simp [combineLanes]
  | cons a xs ih => simp only [combineLanes,place_xor,ih]
theorem broadcast {α} (a : Bits) (xs : List α) :
    units xs.length * a.toNat = combineLanes (fun _ => a) xs := by
  induction xs with
  | nil => simp [units,combineLanes]
  | cons v xs ih => simp only [List.length_cons,units,combineLanes,lanePlace,Nat.add_mul,Nat.mul_assoc,ih,Nat.one_mul]

def fullMarks (r packed : Nat) := ((packed+r) >>> 70) &&& r
theorem unit_bit (n i : Nat) (hi : i<n) : (units n).testBit (71*i) = true := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [units,lanePlace,Nat.testBit_two_pow_mul_add _ (by decide +kernel : 1 < 2^71)]
    cases i with
    | zero => simp
    | succ i =>
      have di : 71*(i+1)-71=71*i := by omega
      have ge : ¬71*(i+1)<71 := by omega
      simp only [ge,ite_false,di]
      exact ih _ (by omega)
set_option maxRecDepth 8192 in
theorem guardBit (a : Bits) : (a.toNat+1).testBit 70 = (a==BitVec.allOnes 70) := by
  by_cases h : a=BitVec.allOnes 70
  · subst a
    decide +kernel
  · have lim := a.isLt
    have ne : a.toNat ≠ 2^70-1 := by
      intro eq
      apply h
      apply BitVec.eq_of_toNat_eq
      simpa only [BitVec.toNat_allOnes] using eq
    have lt : a.toNat+1<2^70 := by omega
    rw [Nat.testBit_eq_false_of_lt lt]
    exact (beq_eq_false_iff_ne.mpr h).symm

set_option maxRecDepth 8192 in
theorem mark_at {α} (f : α → Bits) (xs : List α) (i : Nat) (hi : i<xs.length) :
    (fullMarks (units xs.length) (combineLanes f xs)).testBit (71*i) =
      (f xs[i]==BitVec.allOnes 70) := by
  simp only [fullMarks,Nat.testBit_and,Nat.testBit_shiftRight,unit_bit _ _ hi,Bool.and_true]
  induction xs generalizing i with
  | nil => simp at hi
  | cons a xs ih =>
    simp only [combineLanes,List.length_cons,units,lanePlace]
    have sum (u v x : Nat) : 2^71*u+x+(2^71*v+1)=2^71*(u+v)+(x+1) := by omega
    rw [sum,Nat.testBit_two_pow_mul_add _ (show (f a).toNat+1<2^71 from by have := (f a).isLt; omega)]
    have hi' : i < xs.length+1 := hi
    cases i with
    | zero => simpa using guardBit (f a)
    | succ i =>
      have ge : ¬71*(i+1)+70<71 := by omega
      have di : 71*(i+1)+70-71=71*i+70 := by omega
      simp only [ge,ite_false,di,List.getElem_cons_succ]
      apply ih i (by omega)

abbrev PackedSig := Nat × Nat
abbrev PackedCov := Nat × Nat × Nat

def packedSig {α} (s : α → Signals) (xs : List α) : PackedSig :=
  (combineLanes (fun x => (s x).1) xs,combineLanes (fun x => (s x).2) xs)
def packedCov {α} (c : α → Cov) (xs : List α) : PackedCov :=
  (combineLanes (fun x => (c x).1) xs,combineLanes (fun x => (c x).2.1) xs,
   combineLanes (fun x => (c x).2.2) xs)
def packedColumn (d : Bool) (a : PackedSig) :=
  if d then a.1 ^^^ (a.1 &&& a.2) else a.1 ^^^ a.2

theorem xor_meet (a b : Bits) : a ^^^ (a &&& b) = a &&& ~~~b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> rfl

theorem packed_column {α} (s : α → Signals) (xs : List α) (d : Bool) :
    packedColumn d (packedSig s xs) = combineLanes (fun x => column d (s x)) xs := by
  cases d <;> simp only [packedColumn,packedSig,column,Bool.false_eq_true,ite_false,ite_true,lanes_and,lanes_xor,xor_meet]

def packedOp (full : Nat) (op : Nat) (a b : PackedSig) : PackedSig :=
  if op=2 then (full ^^^ a.1,full ^^^ a.2) else if op=1 then (a.1 ||| b.1,a.2 ||| b.2)
  else (a.1 &&& b.1,a.2 &&& b.2)
theorem top_xor (a : Bits) : BitVec.allOnes 70 ^^^ a = ~~~a := BitVec.allOnes_xor
theorem packed_op {α} (a b : α → Decor) (xs : List α) (op : Nat) :
    packedOp (units xs.length*(BitVec.allOnes 70).toNat) op
      (packedSig (fun x => (a x).2) xs) (packedSig (fun x => (b x).2) xs) =
    packedSig (fun x => (movedDecor op (a x) (b x)).2) xs := by
  by_cases un : op=2
  · simp only [packedOp,un,ite_true,packedSig,broadcast,lanes_xor,top_xor,movedDecor,codeDecor,dneg]
  · by_cases one : op=1 <;> simp [packedOp,un,one,packedSig,lanes_or,lanes_and,movedDecor,codeDecor,dbin]

def takePacked (c : PackedCov) (a b : Nat) (un ka kb : Bool) :=
  let without1 := fun w => c.1 ^^^ (c.1 &&& (c.2.1 &&& w))
  let without2 := c.1 ^^^ (c.1 &&& ((c.2.1 &&& (a ||| b)) ||| (c.2.2 &&& (a &&& b))))
  if un then (if ka then c.1 else without1 a)
  else if ka then (if kb then c.1 else without1 b)
  else if kb then without1 a else without2

theorem takePacked_ok {α} (c : α → Cov) (a b : α → Bits) (xs : List α) (un ka kb : Bool) :
    takePacked (packedCov c xs) (combineLanes a xs) (combineLanes b xs) un ka kb =
    combineLanes (fun x => restCov (c x) (a x) (b x) un ka kb) xs := by
  cases un <;> cases ka <;> cases kb <;>
    simp only [takePacked,packedCov,lanes_and,lanes_or,lanes_xor,xor_meet,restCov,takeOne,takeTwo,
      Bool.false_eq_true,ite_false,ite_true]

def contextWire (c : NodeContext) (i : Nat) := c.2.2.1.getD i defaultDecor
def checkAt (c : NodeContext) (i j op : Nat) (ka kb : Bool) :=
  let a := contextWire c i
  let b := contextWire c j
  evalMove c op a b (movedDecor op a b) ka kb
def combField (c : NodeContext) (d un ka kb : Bool) (op i j : Nat) :=
  let a := contextWire c i
  let b := contextWire c j
  restCov (getCov c.2.2.2.1 d) (column d a.2) (column d b.2) un ka kb |||
    column d (movedDecor op a b).2

def onMarks {α : Type} (f : α → Bool) (mask : Nat) : List α → Bool
  | [] => true
  | x::xs => if mask=0 then true else
    ((mask &&& 1 == 0) || f x) && onMarks f (mask >>> 71) xs
theorem marked_ok {α} (f : α → Bool) (mask : Nat) (xs : List α) (i : Nat) (hi : i<xs.length)
    (bitOn : mask.testBit (71*i)=true) (ok : onMarks f mask xs=true) : f xs[i]=true := by
  induction xs generalizing mask i with
  | nil => simp at hi
  | cons x xs ih =>
    have ne : mask≠0 := by intro e; simp [e] at bitOn
    simp only [onMarks,ne,ite_false,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
    cases i with
    | zero =>
      have nonzero : mask &&& 1 ≠ 0 := by
        intro he
        have at0 := congrArg (fun n : Nat => n.testBit 0) he
        simp only [Nat.testBit_and] at at0
        change mask.testBit 0=true at bitOn
        simp [bitOn] at at0
      exact ok.1.resolve_left nonzero
    | succ i =>
      apply ih (mask:=mask >>> 71) (i:=i) (by simpa using hi) _ ok.2
      simpa only [Nat.testBit_shiftRight,Nat.mul_succ,Nat.add_comm] using bitOn

abbrev Batch := Nat × Nat × Nat × List PackedSig × PackedCov × PackedCov
def makeBatch (k n : Nat) (xs : List NodeContext) : Batch :=
  (k,n,units xs.length,(List.range n).map (fun i => packedSig (fun c => (contextWire c i).2) xs),
    packedCov (fun c => c.2.2.2.1.1) xs,packedCov (fun c => c.2.2.2.1.2) xs)
def laneWire (b : Batch) (i : Nat) := b.2.2.2.1.getD i (0,0)
theorem laneWire_at (k n) (xs) {i : Nat} (h : i<n) :
    laneWire (makeBatch k n xs) i = packedSig (fun c => (contextWire c i).2) xs := by
  simp [laneWire,makeBatch,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range,h]

def availableMasked (p : BoundPool) (m : Sig) :=
  m==zero || m==p.domain || (p.wires.map (masked p.domain)).any (fun v => v==m)
theorem available_mask (p : BoundPool) (x : Sig) :
    availableB p.domain p.wires x = availableMasked p (masked p.domain x) := rfl

def constantLoss (p : Decor → Bool) (a : Decor) (keep : Bool) :=
  if keep then 0 else (p a).toNat
theorem lossBound (p : Decor → Bool) (ws : List Decor) (a : Decor) (keep : Bool) :
    ws.countP p ≤ (delOne ws a keep).countP p + constantLoss p a keep := by
  cases keep
  · simp only [delOne,Bool.false_eq_true,ite_false,constantLoss,List.countP_erase]
    split
    next h => simp [h.2]; omega
    next => omega
  · simp [delOne,constantLoss]

theorem keptCount (p : Decor → Bool) (ws : List Decor) (a b : Decor) (un ka kb : Bool) :
    ws.countP p - constantLoss p a ka - constantLoss p b (un || kb) ≤
    (opKeep un ka kb a b ws).countP p := by
  have h1 := lossBound p ws a ka
  have h2 := lossBound p (delOne ws a ka) b kb
  cases un <;> simp only [opKeep,delTwo,Bool.false_eq_true,ite_false,ite_true,
    Bool.false_or,Bool.true_or] <;> first | omega | simp [constantLoss]; omega

abbrev QuickPool := BoundPool × Nat × Bool
def summarizePool (ws : List Decor) (p : BoundPool) : QuickPool :=
  (p,ws.countP (fun w => isMaskedConstant p.domain w.1),
     ws.all (fun w => availableB p.domain p.wires w.1))
def fastCost (s : QuickPool) (k : Nat) (a b : Decor) (op : Nat) (ka kb : Bool) :=
  if !s.2.2 then false else
  let p := s.1
  let un := op==2
  let const := fun w : Decor => isMaskedConstant p.domain w.1
  let z := choiceVal (movedChoice op a b)
  let zm := masked p.domain z
  let zc := isMaskedConstant p.domain z
  let cm := s.2.1 - constantLoss const a ka - constantLoss const b (un || kb) + zc.toNat
  let free := zc || zm==masked p.domain a.1 || zm==masked p.domain b.1
  decide (k+p.paid+(!free).toNat < p.bound+cm)

theorem fastCost_good {p k ws a b op ka kb} (ha : a∈ws) (hb : b∈ws)
    (h : fastCost (summarizePool ws p) k a b op ka kb=true) :
    scalarPoolCut p k ((opKeep (op==2) ka kb a b ws).map Prod.fst) (movedChoice op a b)=true := by
  let z := choiceVal (movedChoice op a b)
  let const := fun w : Decor => isMaskedConstant p.domain w.1
  let free := isMaskedConstant p.domain z || masked p.domain z==masked p.domain a.1 ||
      masked p.domain z==masked p.domain b.1
  let rest := opKeep (op==2) ka kb a b ws
  have ck := keptCount const ws a b (op==2) ka kb
  change ws.countP const - constantLoss const a ka - constantLoss const b ((op==2) || kb) ≤ rest.countP const at ck
  by_cases all : ws.all (fun w => availableB p.domain p.wires w.1)=true
  · have hav := List.all_eq_true.mp all
    have ready : free=true → availableB p.domain p.wires z=true := by
      intro f
      simp only [free,Bool.or_eq_true,beq_iff_eq] at f
      rcases f with (zc|za)|zb
      · simp only [availableB,isMaskedConstant,Bool.or_eq_true] at zc ⊢
        exact Or.inl zc
      · rw [available_mask,za,←available_mask]
        exact hav _ ha
      · rw [available_mask,zb,←available_mask]
        exact hav _ hb
    have extra : (!availableB p.domain p.wires z).toNat ≤ (!free).toNat := by
      cases hf : free <;> cases he : availableB p.domain p.wires z <;> simp_all
    have hs : (rest.map Prod.fst).all (availableB p.domain p.wires)=true := by
      apply List.all_eq_true.mpr
      intro _ hm
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hm
      exact hav w ((keep_sub ws a b (op==2) ka kb).subset hw)
    have opOK : choiceOK p.domain p.wires (movedChoice op a b)=true := by
      simp [choiceOK,movedChoice,hav _ ha,hav _ hb]
    simp only [fastCost,summarizePool,all,Bool.not_true,Bool.false_eq_true,ite_false,decide_eq_true_eq] at h
    change k+p.paid+(!free).toNat < p.bound+(ws.countP const - constantLoss const a ka -
        constantLoss const b ((op==2)||kb)+(isMaskedConstant p.domain z).toNat) at h
    dsimp only [rest] at hs
    simp only [scalarPoolCut,hs,opOK,Bool.or_true,Bool.and_true,decide_eq_true_eq,List.countP_cons,
      List.countP_map,Function.comp_def]
    change k+p.paid+(!availableB p.domain p.wires z).toNat <
      p.bound+(rest.countP const + if isMaskedConstant p.domain z then 1 else 0)
    cases hc : isMaskedConstant p.domain z <;> simp [hc] at h ⊢ <;> omega
  · simp [fastCost,summarizePool,all] at h

def quickAt (c : NodeContext) (i j op : Nat) (ka kb : Bool) :=
  let a := contextWire c i
  let b := contextWire c j
  (c.2.2.2.2.1.map (summarizePool c.2.2.1)).any (fun s => fastCost s (c.1-1) a b op ka kb)

theorem quickAt_good {c i j op ka kb} (hi : i<c.2.2.1.length) (hj : j<c.2.2.1.length)
    (h : quickAt c i j op ka kb=true) : checkAt c i j op ka kb=true := by
  have mem (t) (ht : t<c.2.2.1.length) : contextWire c t ∈ c.2.2.1 := by
    simp [contextWire,List.getD_eq_getElem?_getD,ht]
  obtain ⟨_,hm,ok⟩ := List.any_eq_true.mp h
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
  have closed := fastCost_good (mem _ hi) (mem _ hj) ok
  have cut : c.2.2.2.2.1.any (fun p => scalarPoolCut p (c.1-1)
      ((opKeep (op==2) ka kb (contextWire c i) (contextWire c j) c.2.2.1).map Prod.fst)
      (movedChoice op (contextWire c i) (contextWire c j)))=true :=
    List.any_eq_true.mpr ⟨p,hp,closed⟩
  simp only [checkAt,evalMove,closeChild,cut,Bool.or_true]
  repeat' split
  all_goals rfl

def fallbackAt (c : NodeContext) (i j op : Nat) (ka kb : Bool) :=
  (if i<c.2.2.1.length ∧ j<c.2.2.1.length then quickAt c i j op ka kb else false) ||
    checkAt c i j op ka kb
theorem fallback_sound {c i j op ka kb} (h : fallbackAt c i j op ka kb=true) :
    checkAt c i j op ka kb=true := by
  simp only [fallbackAt,Bool.or_eq_true] at h
  rcases h with h | h
  · split at h
    next yes => exact quickAt_good yes.1 yes.2 h
    next => contradiction
  · exact h
def batchMove (b : Batch) (xs : List NodeContext) (i j op : Nat) (ka kb : Bool) :=
  let (k,n,r,_,u,v) := b
  let un := op==2
  let len := 1+(n-(if ka then 0 else 1)-(if un || kb then 0 else 1))
  if len>k then true else
    let d := len==k
    let a := laneWire b i
    let b' := laneWire b j
    let z := packedOp (r*(BitVec.allOnes 70).toNat) op a b'
    let cov := if d then v else u
    let mask := fullMarks r (takePacked cov (packedColumn d a) (packedColumn d b') un ka kb ||| packedColumn d z)
    onMarks (fun c => fallbackAt c i j op ka kb) mask xs

theorem batchMove_at (k n) (xs : List NodeContext) {i j op : Nat} {ka kb}
    (hi : i<n) (hj : j<n) {q : Nat} (hq : q<xs.length)
    (budget : xs[q].1=k) (arity : xs[q].2.1=n)
    (pass : batchMove (makeBatch k n xs) xs i j op ka kb=true) :
    checkAt xs[q] i j op ka kb=true := by
  let len := 1+(n-(if ka then 0 else 1)-(if (op==2) || kb then 0 else 1))
  let d := len==k
  have eval : checkAt xs[q] i j op ka kb =
      if len>k then true else if combField xs[q] d (op==2) ka kb op i j != BitVec.allOnes 70 then true
      else if !properB (movedDecor op (contextWire xs[q] i) (contextWire xs[q] j)).1 ||
        xs[q].2.2.1.any (fun v => v.1==(movedDecor op (contextWire xs[q] i) (contextWire xs[q] j)).1)
      then true else closeChild xs[q].2.2.2.2.1 xs[q].2.2.2.2.2 (k-1)
        ((opKeep (op==2) ka kb (contextWire xs[q] i) (contextWire xs[q] j) xs[q].2.2.1).map Prod.fst)
        (movedChoice op (contextWire xs[q] i) (contextWire xs[q] j)) := by
    simp only [checkAt,evalMove,budget,arity,len,d,combField] <;> rfl
  by_cases small : len>k
  · simp [eval,small]
  · let r := units xs.length
    let a := laneWire (makeBatch k n xs) i
    let b := laneWire (makeBatch k n xs) j
    let cov := if d then packedCov (fun c : NodeContext => c.2.2.2.1.2) xs
            else packedCov (fun c : NodeContext => c.2.2.2.1.1) xs
    change (if len>k then true else onMarks _ (fullMarks r
       (takePacked cov (packedColumn d a) (packedColumn d b) (op==2) ka kb |||
        packedColumn d (packedOp (r*(BitVec.allOnes 70).toNat) op a b))) xs) = true at pass
    rw [if_neg small] at pass
    have chosen : cov = packedCov (fun c => getCov c.2.2.2.1 d) xs := by
      dsimp only [cov]
      cases d <;> rfl
    have ca : a = _ := laneWire_at k n xs hi
    have cb : b = _ := laneWire_at k n xs hj
    dsimp only [r] at pass
    rw [ca,cb,packed_op,packed_column,packed_column,packed_column,chosen,takePacked_ok,lanes_or] at pass
    by_cases hit : combField xs[q] d (op==2) ka kb op i j = BitVec.allOnes 70
    · apply fallback_sound
      apply marked_ok _ _ _ q hq _ pass
      rw [mark_at _ _ _ hq]
      exact beq_iff_eq.mpr hit
    · rw [eval,if_neg small,if_pos (bne_iff_ne.mpr hit)]

def batchPair (b : Batch) (xs : List NodeContext) (i j op : Nat) :=
  let f := batchMove b xs i j op
  f false false && f true false && f false true && f true true
def batchRow (b : Batch) (xs : List NodeContext) (i : Nat) (js : List Nat) :=
  batchMove b xs i i 2 false false && batchMove b xs i i 2 true true &&
    js.all (fun j => batchPair b xs i j 0 && batchPair b xs i j 1)
def batchRows (b : Batch) (xs : List NodeContext) : List Nat → Bool
  | [] => true
  | i::js => batchRow b xs i js && batchRows b xs js

theorem batchRows_at (k n) (xs : List NodeContext) {q : Nat} (hq : q<xs.length)
    (budget : xs[q].1=k) (arity : xs[q].2.1=n) (js : List Nat)
    (bounds : ∀ j ∈ js, j<n) (allRows : batchRows (makeBatch k n xs) xs js=true) :
    testAll xs[q] (js.map (contextWire xs[q])) = true := by
  induction js with
  | nil => rfl
  | cons i js ih =>
    simp only [batchRows,Bool.and_eq_true,batchRow,List.all_eq_true] at allRows
    simp only [List.map_cons,testAll,testRow,Bool.and_eq_true,List.all_eq_true,List.mem_map]
    have hi := bounds i List.mem_cons_self
    have check := @batchMove_at k n xs
    refine ⟨⟨⟨check hi hi hq budget arity allRows.1.1.1,check hi hi hq budget arity allRows.1.1.2⟩,?_⟩,
      ih (fun j hj => bounds j (List.mem_cons_of_mem _ hj)) allRows.2⟩
    rintro _ ⟨j,hj,rfl⟩
    have hj' := bounds j (List.mem_cons_of_mem _ hj)
    have both := allRows.1.2 j hj
    have opCheck (d : Bool) (pass : batchPair (makeBatch k n xs) xs i j (if d then 1 else 0)=true) :
        testPair xs[q] (contextWire xs[q] i) (contextWire xs[q] j) d=true := by
      simp only [batchPair,Bool.and_eq_true] at pass
      simp only [testPair,Bool.and_eq_true]
      exact ⟨⟨⟨check hi hj' hq budget arity pass.1.1.1,check hi hj' hq budget arity pass.1.1.2⟩,
        check hi hj' hq budget arity pass.1.2⟩,check hi hj' hq budget arity pass.2⟩
    exact ⟨opCheck false both.1,opCheck true both.2⟩

def runBatch (k n : Nat) (xs : List NodeContext) :=
    batchRows (makeBatch k n xs) xs (List.range n)
theorem runBatch_at {k n} {xs : List NodeContext} {q} (hq : q<xs.length)
    (hb : xs[q].1=k) (ha : xs[q].2.1=n) (hn : xs[q].2.2.1.length=n)
    (pass : runBatch k n xs=true) : testAll xs[q] xs[q].2.2.1=true := by
  have all := batchRows_at k n xs hq hb ha (List.range n) (fun _ => List.mem_range.mp) pass
  have eq : (List.range n).map (contextWire xs[q]) = xs[q].2.2.1 := by
    apply List.ext_getElem
    · simp [hn]
    · intro i h1 h2
      simp [contextWire,List.getD_eq_getElem?_getD,h2]
  rwa [eq] at all

def contextOf (g : Forest) (k i : Nat) : NodeContext :=
  let raw := wiresOf g
  let (num,depth,cw,iw,pw,offw,lw,data) := g.levels k
  let (ops,bank,ws) := readNode g k i
  let start := num*(10*storedDepth g depth+raw.length+depth)
  let pos := start+num*offw+packedAt data (start+i*offw) offw
  let nr := packedAt data pos 5
  let nl := packedAt data (pos+5) lw
  let st := pos+5+lw
  let rules := (getPairs data cw depth nr st).filterMap (fun (a,b) => buildRule g ops depth bank a b)
  let ls := fun tag => ((g.index k tag).bind (linkedSet g (k-1))).toList
  (k,ws.length,ws,preCov ws,rules,ls)

def prelim (T : Sig) (c : NodeContext) :=
  let ws := c.2.2.1.map Prod.fst
  decide ws.Nodup && !(ws.contains T)
theorem from_context (g : Forest) (k i : Nat) :
    nodeVerified g k i = (prelim (targetOf g) (contextOf g k i) &&
      (if k=0 then true else testAll (contextOf g k i) (contextOf g k i).2.2.1)) := rfl

theorem makeBlock {g k start n} (h : ∀ (i : Nat), start ≤ i → i < start + n → nodeVerified g k i = true) :
    block g k start n=true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [block,Bool.and_eq_true]
    exact ⟨h _ (by omega) (by omega),ih (fun i le lt => h i le (by omega))⟩

def contexts (g : Forest) (k start n : Nat) :=
  ((List.range n).map (start+·)).map (contextOf g k)
def header (g : Forest) (k start n ar : Nat) :=
  (contexts g k start n).all (fun c => c.2.1==ar && prelim (targetOf g) c)
def rowCut (g : Forest) (k start n ar lo len : Nat) :=
  let xs := contexts g k start n
  let b := makeBatch k ar xs
  (List.range len).all (fun d =>
    let i := lo+d
    batchRow b xs i (List.range' (i+1) (ar-(i+1))))
theorem rowCut_at {g k start n ar lo len} (h : rowCut g k start n ar lo len=true)
    (i : Nat) (l : lo ≤ i) (r : i < lo+len) :
    batchRow (makeBatch k ar (contexts g k start n)) (contexts g k start n)
      i (List.range' (i+1) (ar-(i+1)))=true := by
  have ha := List.all_eq_true.mp h (i-lo) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le l] using ha

theorem cutsRun {g k start n ar} (h : rowCut g k start n ar 0 ar=true) :
    runBatch k ar (contexts g k start n)=true := by
  let xs := contexts g k start n
  have go (lo num : Nat) (eq : lo+num=ar) :
      batchRows (makeBatch k ar xs) xs (List.range' lo num)=true := by
    induction num generalizing lo with
    | zero => rfl
    | succ num ih =>
      simp only [List.range'_succ,batchRows,Bool.and_eq_true]
      refine ⟨?_,ih (lo+1) (by omega)⟩
      have ok := rowCut_at h lo (by omega) (by omega)
      simpa only [show ar-(lo+1)=num by omega] using ok
  unfold runBatch
  rw [List.range_eq_range']
  exact go 0 ar (by omega)

theorem cutsBlock {g k start n ar} (hd : header g k start n ar=true)
    (h : rowCut g k start n ar 0 ar=true) : block g k start n=true := by
  apply makeBlock
  intro i lo hi
  let xs := contexts g k start n
  have hm : contextOf g k i ∈ xs := by
    apply List.mem_map.mpr
    exact ⟨i,List.mem_map.mpr ⟨i-start,List.mem_range.mpr (by omega),by omega⟩,rfl⟩
  obtain ⟨q,hq,e⟩ := List.getElem_of_mem hm
  have one := List.all_eq_true.mp hd _ hm
  simp only [Bool.and_eq_true,beq_iff_eq] at one
  have hb : xs[q].1=k := by rw [e]; rfl
  have ha : xs[q].2.1=ar := e ▸ one.1
  have hn : xs[q].2.2.1.length=ar := by rw [e]; exact one.1
  rw [from_context,Bool.and_eq_true]
  refine ⟨one.2,?_⟩
  split
  · rfl
  · exact e ▸ runBatch_at hq hb ha hn (cutsRun h)

-- Contiguous blocks with their individual arities. Keep decisions separated by block.
def cutParts (g : Forest) (k start : Nat) : List (Nat × Nat) → Prop
  | [] => True
  | (n, ar)::ps =>
    (header g k start n ar = true ∧ rowCut g k start n ar 0 ar = true) ∧ cutParts g k (start+n) ps

theorem cutParts_ok (g : Forest) (k : Nat) (ps : List (Nat × Nat)) (start : Nat)
    (h : cutParts g k start ps) : block g k start ((ps.map Prod.fst).sum) = true := by
  induction ps generalizing start with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨n, ar⟩
    change (header g k start n ar = true ∧ rowCut g k start n ar 0 ar = true) ∧
      cutParts g k (start+n) ps at h
    change block g k start (n + (ps.map Prod.fst).sum) = true
    exact block_merge (cutsBlock h.1.1 h.1.2) (ih _ h.2)

def blankForest (m k : Nat) : Forest := (m,k,fun _ => (0,0),[],#[[]],fun _ => emptyPacking,fun _ _ => none)

theorem knownAdd {old m L} (h : Known old) (e : Lower (vars m) (graphGoal m) L) : Known ((m,L)::old) := by
  intro v hv
  rcases List.mem_cons.mp hv with rfl | prior
  · exact e
  · exact h _ prior

def g7 : Forest := (7,3,(fun | 0 => (0x3fffffffffffffffdb,0x3fffffffffffffffd1) | 1 => (0x3fffffffffffffffed,0xc) | 2 => (0x36,0x22) | _ => (0,0)),[],#[[]],(fun | 3 => (1,0,1,0,0,0,0,(fun _ => 0x7)) | _ => emptyPacking),(fun | _ => fun _ => none))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem geom7 : graphValid g7 (boundsBefore []) = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem table7 : checkedTables g7 3 := by
  intro k hk
  interval_cases k
  · rfl
  · rfl
  · rfl
  · exact cutParts_ok g7 3 [(1,3)] 0
      ⟨⟨by decide +kernel, by decide +kernel⟩, True.intro⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem low7 : Lower (vars 7) (graphGoal 7) 4 :=
  lower_forest (g:=g7) (i:=0) (hints:=1) (before_sound [] baseKnown) geom7 table7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def known7 : List (Nat × Nat) := (7,4) :: []

theorem valid7 : Known known7 := knownAdd baseKnown low7

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem low15 : Lower (vars 15) (graphGoal 15) 5 :=
  lower_discard (g:=blankForest 15 4) (ci:=(8,0,7,0,4)) (hints:=1) (before_sound known7 valid7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def known15 : List (Nat × Nat) := (15,5) :: known7

theorem valid15 : Known known15 := knownAdd valid7 low15

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem low23 : Lower (vars 23) (graphGoal 23) 5 := remap_of (old:=23) (rep:=15) (swaps:=[67,16]) (by decide +kernel) low15

def known23 : List (Nat × Nat) := (23,5) :: known15

theorem valid23 : Known known23 := knownAdd valid15 low23

def g27 : Forest := (27,3,(fun | 0 => (0x3ffffffffffffffffd,0xc) | 1 => (0x3fffffffffffffffeb,0x3fffffffffffffffe1) | 3 => (0x14,0x3ffffffffffffffff3) | 4 => (0x2,0x16) | _ => (0,0)),[],#[[]],(fun | 3 => (1,0,1,0,0,0,0,(fun _ => 0xf)) | _ => emptyPacking),(fun | _ => fun _ => none))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem geom27 : graphValid g27 (boundsBefore known23) = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem table27 : checkedTables g27 3 := by
  intro k hk
  interval_cases k
  · rfl
  · rfl
  · rfl
  · exact cutParts_ok g27 3 [(1,4)] 0
      ⟨⟨by decide +kernel, by decide +kernel⟩, True.intro⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem low27 : Lower (vars 27) (graphGoal 27) 4 :=
  lower_forest (g:=g27) (i:=0) (hints:=65537) (before_sound known23 valid23) geom27 table27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def known27 : List (Nat × Nat) := (27,4) :: known23

theorem valid27 : Known known27 := knownAdd valid23 low27

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem low39 : Lower (vars 39) (graphGoal 39) 5 := remap_of (old:=39) (rep:=15) (swaps:=[83,67,32,16]) (by decide +kernel) low15

def known39 : List (Nat × Nat) := (39,5) :: known27

theorem valid39 : Known known39 := knownAdd valid27 low39

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem low45 : Lower (vars 45) (graphGoal 45) 4 := remap_of (old:=45) (rep:=27) (swaps:=[84,33]) (by decide +kernel) low27

def known45 : List (Nat × Nat) := (45,4) :: known39

theorem valid45 : Known known45 := knownAdd valid39 low45

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem low54 : Lower (vars 54) (graphGoal 54) 4 := remap_of (old:=54) (rep:=27) (swaps:=[67,83,16,32]) (by decide +kernel) low27

def known54 : List (Nat × Nat) := (54,4) :: known45

theorem valid54 : Known known54 := knownAdd valid45 low54

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem low75 : Lower (vars 75) (graphGoal 75) 4 := remap_of (old:=75) (rep:=27) (swaps:=[100,84,49]) (by decide +kernel) low27

def known75 : List (Nat × Nat) := (75,4) :: known54

theorem valid75 : Known known75 := knownAdd valid54 low75

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem low77 : Lower (vars 77) (graphGoal 77) 4 := remap_of (old:=77) (rep:=27) (swaps:=[100,84,49,33]) (by decide +kernel) low27

def known77 : List (Nat × Nat) := (77,4) :: known75

theorem valid77 : Known known77 := knownAdd valid75 low77

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem low83 : Lower (vars 83) (graphGoal 83) 4 := remap_of (old:=83) (rep:=27) (swaps:=[100,65,81,16,48]) (by decide +kernel) low27

def known83 : List (Nat × Nat) := (83,4) :: known77

theorem valid83 : Known known83 := knownAdd valid77 low83

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem low89 : Lower (vars 89) (graphGoal 89) 4 := remap_of (old:=89) (rep:=27) (swaps:=[97,81,33,48]) (by decide +kernel) low27

def known89 : List (Nat × Nat) := (89,4) :: known83

theorem valid89 : Known known89 := knownAdd valid83 low89

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem low90 : Lower (vars 90) (graphGoal 90) 4 := remap_of (old:=90) (rep:=27) (swaps:=[97,16,65,80,49,32]) (by decide +kernel) low27

def known90 : List (Nat × Nat) := (90,4) :: known89

theorem valid90 : Known known90 := knownAdd valid89 low90

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem low165 : Lower (vars 165) (graphGoal 165) 4 := remap_of (old:=165) (rep:=27) (swaps:=[116,100,81,16,33,48]) (by decide +kernel) low27

def known165 : List (Nat × Nat) := (165,4) :: known90

theorem valid165 : Known known165 := knownAdd valid90 low165

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem low166 : Lower (vars 166) (graphGoal 166) 4 := remap_of (old:=166) (rep:=27) (swaps:=[116,100,81,49,32]) (by decide +kernel) low27

def known166 : List (Nat × Nat) := (166,4) :: known165

theorem valid166 : Known known166 := knownAdd valid165 low166

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem low201 : Lower (vars 201) (graphGoal 201) 4 := remap_of (old:=201) (rep:=27) (swaps:=[65,113,100,81,33,48]) (by decide +kernel) low27

def known201 : List (Nat × Nat) := (201,4) :: known166

theorem valid201 : Known known201 := knownAdd valid166 low201

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem low228 : Lower (vars 228) (graphGoal 228) 4 := remap_of (old:=228) (rep:=27) (swaps:=[65,16,116,96,48,81,32]) (by decide +kernel) low27

def known228 : List (Nat × Nat) := (228,4) :: known201

theorem valid228 : Known known228 := knownAdd valid201 low228

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem low232 : Lower (vars 232) (graphGoal 232) 4 := remap_of (old:=232) (rep:=27) (swaps:=[65,116,96,81,32]) (by decide +kernel) low27

def known232 : List (Nat × Nat) := (232,4) :: known228

theorem valid232 : Known known232 := knownAdd valid228 low232

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem low240 : Lower (vars 240) (graphGoal 240) 4 := remap_of (old:=240) (rep:=27) (swaps:=[65,67,115,96,81,32]) (by decide +kernel) low27

def known240 : List (Nat × Nat) := (240,4) :: known232

theorem valid240 : Known known240 := knownAdd valid232 low240

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem low31 : Lower (vars 31) (graphGoal 31) 6 :=
  lower_discard (g:=blankForest 31 5) (ci:=(8,0,23,0,5)) (hints:=65537) (before_sound known240 valid240) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def known31 : List (Nat × Nat) := (31,6) :: known240

theorem valid31 : Known known31 := knownAdd valid240 low31

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem low47 : Lower (vars 47) (graphGoal 47) 6 := remap_of (old:=47) (rep:=31) (swaps:=[84,33]) (by decide +kernel) low31

def known47 : List (Nat × Nat) := (47,6) :: known31

theorem valid47 : Known known47 := knownAdd valid31 low47

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem low55 : Lower (vars 55) (graphGoal 55) 6 := remap_of (old:=55) (rep:=31) (swaps:=[67,83,16,32]) (by decide +kernel) low31

def known55 : List (Nat × Nat) := (55,6) :: known47

theorem valid55 : Known known55 := knownAdd valid47 low55

def g79 : Forest := (79,6,(fun | 0 => (0x3fffffffffffffe573,0x422) | 1 => (0x3fffffffffffffeac7,0x3fffffffffffffeb4d) | 2 => (0x12b4,0x1090) | 3 => (0x1d1c,0x11c) | 6 => (0x1828,0x1a60) | _ => (0,0)),[(0,64,7,8,5),(64,0,15,0,5),(2,0,77,0,4),(4,0,75,0,4),(8,0,7,0,4),(8,64,7,0,4)],#[[],[33]],(fun | 4 => (1,2,3,0,0,0,0,(fun _ => 0x5b14910)) | 5 => (5,1,3,0,0,6,0,(fun _ => 0x10412180c0606d2240fd21fd10fe00f611fa00)) | 6 => (1,0,3,0,0,0,0,(fun _ => 0xb1a20df)) | _ => emptyPacking),(fun | 5 => (lookupWord 1 4 0 5 0 1 (fun _ => 0x3be)) | 6 => (lookupWord 3 10 2 8 3 1 (fun _ => 0x84011003830a2d4c660)) | _ => fun _ => none))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem geom79 : graphValid g79 (boundsBefore known55) = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem table79 : checkedTables g79 6 := by
  intro k hk
  interval_cases k
  · rfl
  · rfl
  · rfl
  · rfl
  · exact cutParts_ok g79 4 [(1,5)] 0
      ⟨⟨by decide +kernel, by decide +kernel⟩, True.intro⟩
  · exact cutParts_ok g79 5 [(2,5),(3,6)] 0
      ⟨⟨by decide +kernel, by decide +kernel⟩,
      ⟨by decide +kernel, by decide +kernel⟩, True.intro⟩
  · exact cutParts_ok g79 6 [(1,5)] 0
      ⟨⟨by decide +kernel, by decide +kernel⟩, True.intro⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem low79 : Lower (vars 79) (graphGoal 79) 7 :=
  lower_forest (g:=g79) (i:=0) (hints:=50331649) (before_sound known55 valid55) geom79 table79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def known79 : List (Nat × Nat) := (79,7) :: known55

theorem valid79 : Known known79 := knownAdd valid55 low79

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem low87 : Lower (vars 87) (graphGoal 87) 7 := remap_of (old:=87) (rep:=79) (swaps:=[67,16]) (by decide +kernel) low79

def known87 : List (Nat × Nat) := (87,7) :: known79

theorem valid87 : Known known87 := knownAdd valid79 low87

def g91 : Forest := (91,6,(fun | 0 => (0x3fffffffffffffda35,0x934) | 1 => (0x2658,0x3608) | 3 => (0x3ffffffffffffff4eb,0x3ffffffffffffff0c9) | 4 => (0x3fffffffffffffc96d,0x3fffffffffffffc065) | 6 => (0x2f96,0xf12) | _ => (0,0)),[(1,0,90,0,4),(2,0,89,0,4),(8,0,83,0,4),(16,0,75,0,4),(64,0,27,0,4)],#[[],[49, 100],[16, 67],[16, 64, 48, 99],[48, 16, 97, 65],[48, 97],[64, 99],[64, 97, 49, 48],[96, 49, 65, 16],[96, 65]],(fun | 4 => (1,2,3,0,0,0,0,(fun _ => 0x5d14530)) | 5 => (3,1,3,0,0,4,0,(fun _ => 0x1e90fd30fd10fa00)) | 6 => (1,0,3,0,0,0,0,(fun _ => 0x11a20bf)) | _ => emptyPacking),(fun | 5 => (lookupWord 2 11 1 7 0 3 (fun _ => 0x696a00000002118000c9)) | 6 => (lookupWord 5 20 4 10 2 4 (fun _ => 0xd0b1d2171505800003060000003658d0400620d0b838a4380014080)) | _ => fun _ => none))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem geom91 : graphValid g91 (boundsBefore known87) = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem table91 : checkedTables g91 6 := by
  intro k hk
  interval_cases k
  · rfl
  · rfl
  · rfl
  · rfl
  · exact cutParts_ok g91 4 [(1,5)] 0
      ⟨⟨by decide +kernel, by decide +kernel⟩, True.intro⟩
  · exact cutParts_ok g91 5 [(1,5),(2,6)] 0
      ⟨⟨by decide +kernel, by decide +kernel⟩,
      ⟨by decide +kernel, by decide +kernel⟩, True.intro⟩
  · exact cutParts_ok g91 6 [(1,5)] 0
      ⟨⟨by decide +kernel, by decide +kernel⟩, True.intro⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem low91 : Lower (vars 91) (graphGoal 91) 7 :=
  lower_forest (g:=g91) (i:=0) (hints:=50397185) (before_sound known87 valid87) geom91 table91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def known91 : List (Nat × Nat) := (91,7) :: known87

theorem valid91 : Known known91 := knownAdd valid87 low91

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem low93 : Lower (vars 93) (graphGoal 93) 5 :=
  lower_discard (g:=blankForest 93 4) (ci:=(4,0,89,0,4)) (hints:=50724866) (before_sound known91 valid91) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def known93 : List (Nat × Nat) := (93,5) :: known91

theorem valid93 : Known known93 := knownAdd valid91 low93

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem low94 : Lower (vars 94) (graphGoal 94) 5 := remap_of (old:=94) (rep:=93) (swaps:=[67,16]) (by decide +kernel) low93

def known94 : List (Nat × Nat) := (94,5) :: known93

theorem valid94 : Known known94 := knownAdd valid93 low94

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem low109 : Lower (vars 109) (graphGoal 109) 5 := remap_of (old:=109) (rep:=93) (swaps:=[66,84,98,32,48]) (by decide +kernel) low93

def known109 : List (Nat × Nat) := (109,5) :: known94

theorem valid109 : Known known109 := knownAdd valid94 low109

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem low118 : Lower (vars 118) (graphGoal 118) 5 := remap_of (old:=118) (rep:=93) (swaps:=[100,82,32,48,16]) (by decide +kernel) low93

def known118 : List (Nat × Nat) := (118,5) :: known109

theorem valid118 : Known known118 := knownAdd valid109 low118

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem low167 : Lower (vars 167) (graphGoal 167) 7 := remap_of (old:=167) (rep:=79) (swaps:=[118,83,67,32,16]) (by decide +kernel) low79

def known167 : List (Nat × Nat) := (167,7) :: known118

theorem valid167 : Known known167 := knownAdd valid118 low167

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem low173 : Lower (vars 173) (graphGoal 173) 5 := remap_of (old:=173) (rep:=93) (swaps:=[116,100,84,50]) (by decide +kernel) low93

def known173 : List (Nat × Nat) := (173,5) :: known167

theorem valid173 : Known known173 := knownAdd valid167 low173

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem low199 : Lower (vars 199) (graphGoal 199) 6 :=
  lower_discard (g:=blankForest 199 5) (ci:=(0,64,7,128,5)) (hints:=1728053249) (before_sound known173 valid173) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def known199 : List (Nat × Nat) := (199,6) :: known173

theorem valid199 : Known known199 := knownAdd valid173 low199

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem low203 : Lower (vars 203) (graphGoal 203) 5 := remap_of (old:=203) (rep:=93) (swaps:=[116,84,33]) (by decide +kernel) low93

def known203 : List (Nat × Nat) := (203,5) :: known199

theorem valid203 : Known known203 := knownAdd valid199 low203

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem low205 : Lower (vars 205) (graphGoal 205) 5 := remap_of (old:=205) (rep:=93) (swaps:=[116,84]) (by decide +kernel) low93

def known205 : List (Nat × Nat) := (205,5) :: known203

theorem valid205 : Known known205 := knownAdd valid203 low205

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem low217 : Lower (vars 217) (graphGoal 217) 5 :=
  lower_discard (g:=blankForest 217 4) (ci:=(16,0,201,0,4)) (hints:=1661337603) (before_sound known205 valid205) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def known217 : List (Nat × Nat) := (217,5) :: known205

theorem valid217 : Known known217 := knownAdd valid205 low217

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem low229 : Lower (vars 229) (graphGoal 229) 5 := remap_of (old:=229) (rep:=93) (swaps:=[100,116,83,32]) (by decide +kernel) low93

def known229 : List (Nat × Nat) := (229,5) :: known217

theorem valid229 : Known known229 := knownAdd valid217 low229

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem low230 : Lower (vars 230) (graphGoal 230) 5 := remap_of (old:=230) (rep:=93) (swaps:=[100,116,83,32,16]) (by decide +kernel) low93

def known230 : List (Nat × Nat) := (230,5) :: known229

theorem valid230 : Known known230 := knownAdd valid229 low230

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem low233 : Lower (vars 233) (graphGoal 233) 5 := remap_of (old:=233) (rep:=93) (swaps:=[99,67,116,48,80,32]) (by decide +kernel) low93

def known233 : List (Nat × Nat) := (233,5) :: known230

theorem valid233 : Known known233 := knownAdd valid230 low233

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem low236 : Lower (vars 236) (graphGoal 236) 5 := remap_of (old:=236) (rep:=93) (swaps:=[115,67,80,16]) (by decide +kernel) low93

def known236 : List (Nat × Nat) := (236,5) :: known233

theorem valid236 : Known known236 := knownAdd valid233 low236

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem low242 : Lower (vars 242) (graphGoal 242) 5 := remap_of (old:=242) (rep:=93) (swaps:=[99,64,115,80,32,16]) (by decide +kernel) low93

def known242 : List (Nat × Nat) := (242,5) :: known236

theorem valid242 : Known known242 := knownAdd valid236 low242

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem low248 : Lower (vars 248) (graphGoal 248) 5 := remap_of (old:=248) (rep:=217) (swaps:=[115,67,80,32,16]) (by decide +kernel) low217

def known248 : List (Nat × Nat) := (248,5) :: known242

theorem valid248 : Known known248 := knownAdd valid242 low248

def g63 : Forest := (63,7,(fun | 0 => (0x3fffffffffffffe533,0x412) | 1 => (0x3fffffffffffffe89d,0x3fffffffffffffe00d) | 2 => (0x13ca,0x11c0) | 3 => (0x3fffffffffffffc4ed,0x3fffffffffffffc8ed) | 4 => (0xb64,0xb60) | 5 => (0x3fffffffffffffd273,0x3fffffffffffffca33) | _ => (0,0)),[(8,0,55,0,6),(16,0,47,0,6),(32,0,31,0,6),(1,8,54,0,4),(2,16,45,0,4),(4,32,27,0,4)],#[[],[33, 84],[16, 67],[16, 32, 67, 83],[32, 16, 83, 67],[32, 83]],(fun | 4 => (1,3,3,0,0,0,0,(fun _ => 0x46c7259510)) | 5 => (1,2,3,0,0,0,0,(fun _ => 0x9f59510)) | 6 => (3,1,3,0,0,5,0,(fun _ => 0x8730443a82407c907f4437a81fa00)) | 7 => (1,0,3,0,0,0,0,(fun _ => 0x163441bf)) | _ => emptyPacking),(fun | 5 => (lookupWord 1 7 0 6 0 2 (fun _ => 0x180000391c0)) | 6 => (lookupWord 1 6 0 6 0 2 (fun _ => 0x8c0615000)) | 7 => (lookupWord 4 17 4 9 2 3 (fun _ => 0x12e12a36a2c29408000c10000001b55300360e9e017)) | _ => fun _ => none))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem geom63 : graphValid g63 (boundsBefore known248) = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem table63 : checkedTables g63 7 := by
  intro k hk
  interval_cases k
  · rfl
  · rfl
  · rfl
  · rfl
  · exact cutParts_ok g63 4 [(1,5)] 0
      ⟨⟨by decide +kernel, by decide +kernel⟩, True.intro⟩
  · exact cutParts_ok g63 5 [(1,6)] 0
      ⟨⟨by decide +kernel, by decide +kernel⟩, True.intro⟩
  · exact cutParts_ok g63 6 [(2,6),(1,7)] 0
      ⟨⟨by decide +kernel, by decide +kernel⟩,
      ⟨by decide +kernel, by decide +kernel⟩, True.intro⟩
  · exact cutParts_ok g63 7 [(1,6)] 0
      ⟨⟨by decide +kernel, by decide +kernel⟩, True.intro⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem low63 : Lower (vars 63) (graphGoal 63) 8 :=
  lower_forest (g:=g63) (i:=0) (hints:=2162689) (before_sound known248 valid248) geom63 table63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def known63 : List (Nat × Nat) := (63,8) :: known248

theorem valid63 : Known known63 := knownAdd valid248 low63

def g95 : Forest := (95,8,(fun | 0 => (0x3fffffffffffe64dc3,0x3fffffffffffe051c3) | 1 => (0x1a321e,0x2260c) | 2 => (0x1c4a70,0x1d8830) | 3 => (0xa72c,0xc2628) | 4 => (0x3fffffffffffe111c9,0x3fffffffffffec1141) | 6 => (0x3fffffffffffe1e8a7,0x11c886) | _ => (0,0)),[(4,0,91,0,7),(8,0,87,0,7),(16,0,79,0,7),(0,64,7,24,6),(64,0,31,0,6),(1,0,94,0,5),(2,0,93,0,5)],#[[],[16, 67]],(fun | 5 => (1,3,3,0,0,0,0,(fun _ => 0x4ed7299910)) | 6 => (7,2,3,0,0,5,0,(fun _ => 0x7b347a8a0bf99910bf186009f59410b758c10bb58810de95600fc84600)) | 7 => (5,1,3,0,0,7,0,(fun _ => 0x19753055cba9832e5d4c1aa6075303b8fd11101fd10fe087f802fcabfa00)) | 8 => (1,0,3,0,0,0,0,(fun _ => 0x234417f)) | _ => emptyPacking),(fun | 6 => (fun h => if h=43572872871594923930 then some (0, 0) else none) | 7 => (lookupWord 4 19 0 8 3 1 (fun _ => 0x314654a28d00000000800000836b0900350000)) | 8 => (lookupWord 3 10 3 8 3 1 (fun _ => 0x185c00002a9c694700101)) | _ => fun _ => none))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem geom95 : graphValid g95 (boundsBefore known63) = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem table95 : checkedTables g95 8 := by
  intro k hk
  interval_cases k
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact cutParts_ok g95 5 [(1,6)] 0
      ⟨⟨by decide +kernel, by decide +kernel⟩, True.intro⟩
  · exact cutParts_ok g95 6 [(5,6),(2,7)] 0
      ⟨⟨by decide +kernel, by decide +kernel⟩,
      ⟨by decide +kernel, by decide +kernel⟩, True.intro⟩
  · exact cutParts_ok g95 7 [(2,6),(3,7)] 0
      ⟨⟨by decide +kernel, by decide +kernel⟩,
      ⟨by decide +kernel, by decide +kernel⟩, True.intro⟩
  · exact cutParts_ok g95 8 [(1,6)] 0
      ⟨⟨by decide +kernel, by decide +kernel⟩, True.intro⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem low95 : Lower (vars 95) (graphGoal 95) 9 :=
  lower_forest (g:=g95) (i:=0) (hints:=50397185) (before_sound known63 valid63) geom95 table95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def known95 : List (Nat × Nat) := (95,9) :: known63

theorem valid95 : Known known95 := knownAdd valid63 low95

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem low111 : Lower (vars 111) (graphGoal 111) 8 :=
  lower_discard (g:=blankForest 111 7) (ci:=(32,0,79,0,7)) (hints:=52428801) (before_sound known95 valid95) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def known111 : List (Nat × Nat) := (111,8) :: known95

theorem valid111 : Known known111 := knownAdd valid95 low111

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem low119 : Lower (vars 119) (graphGoal 119) 8 := remap_of (old:=119) (rep:=111) (swaps:=[67,16]) (by decide +kernel) low111

def known119 : List (Nat × Nat) := (119,8) :: known111

theorem valid119 : Known known119 := knownAdd valid111 low119

def g125 : Forest := (125,6,(fun | 0 => (0x3ffffffffffffffe53,0x3fffffffffffffff11) | 2 => (0x3ffffffffffffffea7,0xe) | 3 => (0x54,0xc8) | 4 => (0x108,0x188) | 5 => (0xa0,0x1a0) | 6 => (0x12c,0x26) | _ => (0,0)),[(0,16,45,64,5),(0,32,89,4,5),(16,0,109,0,5),(32,0,93,0,5)],#[[]],(fun | 6 => (1,0,2,0,0,0,0,(fun _ => 0x7213f)) | _ => emptyPacking),(fun | _ => fun _ => none))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem geom125 : graphValid g125 (boundsBefore known119) = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem table125 : checkedTables g125 6 := by
  intro k hk
  interval_cases k
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact cutParts_ok g125 6 [(1,6)] 0
      ⟨⟨by decide +kernel, by decide +kernel⟩, True.intro⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem low125 : Lower (vars 125) (graphGoal 125) 7 :=
  lower_forest (g:=g125) (i:=0) (hints:=52822018) (before_sound known119 valid119) geom125 table125 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def known125 : List (Nat × Nat) := (125,7) :: known119

theorem valid125 : Known known125 := knownAdd valid119 low125

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem low126 : Lower (vars 126) (graphGoal 126) 7 := remap_of (old:=126) (rep:=125) (swaps:=[67,16]) (by decide +kernel) low125

def known126 : List (Nat × Nat) := (126,7) :: known125

theorem valid126 : Known known126 := knownAdd valid125 low126

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem low175 : Lower (vars 175) (graphGoal 175) 8 := remap_of (old:=175) (rep:=111) (swaps:=[118,83,32]) (by decide +kernel) low111

def known175 : List (Nat × Nat) := (175,8) :: known126

theorem valid175 : Known known175 := knownAdd valid126 low175

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem low183 : Lower (vars 183) (graphGoal 183) 8 := remap_of (old:=183) (rep:=111) (swaps:=[118,83,67,32,16]) (by decide +kernel) low111

def known183 : List (Nat × Nat) := (183,8) :: known175

theorem valid183 : Known known183 := knownAdd valid175 low183

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem low187 : Lower (vars 187) (graphGoal 187) 6 :=
  lower_discard (g:=blankForest 187 5) (ci:=(0,32,27,128,5)) (hints:=1349582849) (before_sound known183 valid183) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def known187 : List (Nat × Nat) := (187,6) :: known183

theorem valid187 : Known known187 := knownAdd valid183 low187

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem low207 : Lower (vars 207) (graphGoal 207) 8 :=
  lower_discard (g:=blankForest 207 7) (ci:=(128,0,79,0,7)) (hints:=1660944385) (before_sound known187 valid187) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def known207 : List (Nat × Nat) := (207,8) :: known187

theorem valid207 : Known known207 := knownAdd valid187 low207

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem low219 : Lower (vars 219) (graphGoal 219) 8 :=
  lower_discard (g:=blankForest 219 7) (ci:=(128,0,91,0,7)) (hints:=1661009921) (before_sound known207 valid207) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def known219 : List (Nat × Nat) := (219,8) :: known207

theorem valid219 : Known known219 := knownAdd valid207 low219

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem low231 : Lower (vars 231) (graphGoal 231) 8 := remap_of (old:=231) (rep:=207) (swaps:=[118,83,67,32,16]) (by decide +kernel) low207

def known231 : List (Nat × Nat) := (231,8) :: known219

theorem valid231 : Known known231 := knownAdd valid219 low231

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem low235 : Lower (vars 235) (graphGoal 235) 7 := remap_of (old:=235) (rep:=125) (swaps:=[99,67,116,48,16,81,32]) (by decide +kernel) low125

def known235 : List (Nat × Nat) := (235,7) :: known231

theorem valid235 : Known known235 := knownAdd valid231 low235

def g237 : Forest := (237,7,(fun | 0 => (0x3ffffffffffffb28d7,0x160d6) | 2 => (0x3fffffffffffff85a9,0x3ffffffffffffe8521) | 3 => (0xbe2a,0x9a28) | 5 => (0x9b0e,0x5a0a) | 6 => (0x75572,0x74512) | 7 => (0x3ffffffffffffc62d5,0x3ffffffffffff820c5) | _ => (0,0)),[(1,0,236,0,5),(4,0,233,0,5),(8,0,229,0,5),(32,0,205,0,5),(64,0,173,0,5),(128,0,109,0,5),(5,0,232,0,4),(9,0,228,0,4),(36,0,201,0,4),(72,0,165,0,4),(160,0,77,0,4),(192,0,45,0,4)],#[[],[50, 101],[32, 83, 118],[32, 80, 48, 115, 99],[48, 32, 98, 82, 117],[48, 98, 117],[80, 115],[80, 114, 50, 96],[96, 50, 114, 80],[96, 114],[112, 82, 99],[112, 98, 83]],(fun | 6 => (3,1,4,0,0,5,0,(fun _ => 0xc10068a07f543fa61fa00)) | 7 => (1,0,4,0,0,0,0,(fun _ => 0x5d4c3b2a190833f)) | _ => emptyPacking),(fun | 7 => (lookupWord 5 22 3 10 2 4 (fun _ => 0xa1e4000000012100029000006812e800a579354682668aacc28b705084)) | _ => fun _ => none))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem geom237 : graphValid g237 (boundsBefore known235) = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem table237 : checkedTables g237 7 := by
  intro k hk
  interval_cases k
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact cutParts_ok g237 6 [(1,6),(2,7)] 0
      ⟨⟨by decide +kernel, by decide +kernel⟩,
      ⟨by decide +kernel, by decide +kernel⟩, True.intro⟩
  · exact cutParts_ok g237 7 [(1,6)] 0
      ⟨⟨by decide +kernel, by decide +kernel⟩, True.intro⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem low237 : Lower (vars 237) (graphGoal 237) 8 :=
  lower_forest (g:=g237) (i:=0) (hints:=1394606082) (before_sound known235 valid235) geom237 table237 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def known237 : List (Nat × Nat) := (237,8) :: known235

theorem valid237 : Known known237 := knownAdd valid235 low237

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem low238 : Lower (vars 238) (graphGoal 238) 7 := remap_of (old:=238) (rep:=125) (swaps:=[112,83,98,64,16]) (by decide +kernel) low125

def known238 : List (Nat × Nat) := (238,7) :: known237

theorem valid238 : Known known238 := knownAdd valid237 low238

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem low243 : Lower (vars 243) (graphGoal 243) 7 := remap_of (old:=243) (rep:=125) (swaps:=[32,48,115,33,97,64]) (by decide +kernel) low125

def known243 : List (Nat × Nat) := (243,7) :: known238

theorem valid243 : Known known243 := knownAdd valid238 low243

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem low245 : Lower (vars 245) (graphGoal 245) 7 := remap_of (old:=245) (rep:=125) (swaps:=[48,80,115,98,64]) (by decide +kernel) low125

def known245 : List (Nat × Nat) := (245,7) :: known243

theorem valid245 : Known known245 := knownAdd valid243 low245

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem low246 : Lower (vars 246) (graphGoal 246) 8 := remap_of (old:=246) (rep:=237) (swaps:=[67,16]) (by decide +kernel) low237

def known246 : List (Nat × Nat) := (246,8) :: known245

theorem valid246 : Known known246 := knownAdd valid245 low246

def g249 : Forest := (249,6,(fun | 0 => (0x6,0x16) | 3 => (0x3fffffffffffffffc7,0x3fffffffffffffffc1) | 4 => (0x3fffffffffffffffeb,0x3fffffffffffffffe3) | 5 => (0x30,0x34) | 6 => (0x3fffffffffffffffc9,0x1c) | 7 => (0x3ffffffffffffffff3,0x3fffffffffffffffc3) | _ => (0,0)),[(0,1,240,8,5),(0,32,89,128,5),(1,0,248,0,5),(16,0,233,0,5),(32,0,217,0,5),(8,1,240,0,4),(128,32,89,0,4)],#[[]],(fun | 6 => (1,0,3,0,0,0,0,(fun _ => 0xd63441ff)) | _ => emptyPacking),(fun | _ => fun _ => none))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem geom249 : graphValid g249 (boundsBefore known246) = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem table249 : checkedTables g249 6 := by
  intro k hk
  interval_cases k
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact cutParts_ok g249 6 [(1,6)] 0
      ⟨⟨by decide +kernel, by decide +kernel⟩, True.intro⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem low249 : Lower (vars 249) (graphGoal 249) 7 :=
  lower_forest (g:=g249) (i:=0) (hints:=1400242179) (before_sound known246 valid246) geom249 table249 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def known249 : List (Nat × Nat) := (249,7) :: known246

theorem valid249 : Known known249 := knownAdd valid246 low249

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem low250 : Lower (vars 250) (graphGoal 250) 7 := remap_of (old:=250) (rep:=249) (swaps:=[67,16]) (by decide +kernel) low249

def known250 : List (Nat × Nat) := (250,7) :: known249

theorem valid250 : Known known250 := knownAdd valid249 low250

def g127 : Forest := (127,10,(fun | 0 => (0x3ff20f80c0604330c7,0x202840052621046) | 1 => (0x1c198a48c61c85d0,0xd1900468c0d0190) | 2 => (0x186004b0a950eb2a,0x10a402a12110aa28) | 3 => (0x3fe3ce5214202d1d39,0x3fe06d621d2c058d31) | 4 => (0x3fe4502b0b57c27615,0x3fe0646a1943c0f405) | 5 => (0x3fe8606c3c0b8f44f7,0x3fe9416c1c0a8f44d7) | 6 => (0x78075a790be0ace,0xf8015e2903a02ca) | _ => (0,0)),[(32,0,95,0,9),(0,32,91,4,8),(8,0,119,0,8),(16,0,111,0,8),(64,0,63,0,8),(0,64,39,24,7),(1,0,126,0,7),(2,0,125,0,7),(4,0,91,0,7),(4,32,91,0,7),(0,8,54,65,6),(0,16,45,66,6),(8,64,39,16,6),(16,64,39,8,6),(72,0,55,0,6),(80,0,47,0,6),(1,8,54,64,5),(2,16,45,64,5),(9,0,118,0,5),(18,0,109,0,5),(24,0,39,0,5),(24,64,39,0,5),(88,0,39,0,5)],#[[],[16, 67]],(fun | 4 => (5,6,5,0,0,5,0,(fun _ => 0x28f51414586c0a86487154540816b7443122ba28690406dba218925d5434420a6dc944ba906b02210592e9756488150110)) | 5 => (12,5,5,0,0,6,0,(fun _ => 0xdf2b688de6543ca140c592a1921c5515030b596650815d120c3565993205744831d193640815d120c7864990205744830b4862457450d2086d6a4841c56148294ca35d8825d510c1b218925d54344294ca25d48358110a592897520540443165756488150110)) | 6 => (51,4,5,0,0,9,0,(fun _ => 0x100800000000000000019210000000000c48400000000000000000003461080400000011e18b401b006c01a5d1a833c9bcca5b2891c7a331487c29f8f7793b5d0e36f365a8c660af16eb256aa1469e4ca511e8a42a00f67634168aa5025918822a0e038013f191201325028fb2c38aa0a055764c7154140ab6c90e2a828117d95205744c2ae922ba2a29846f251869dd208fac8d10ba2411f49160d744821fb2c40ae89047764c815d120c7acb102ba2419b594205744833ab2640ae890679648815d120cf8c8102ba2418bc865d143482b6922ba2869056d6507158520cda420e2b0a415d5931c56148237930ba2829046f650874c5208f64bb0690a4155c935d9754432dcee412ea8865b5d8825d510ab6492eab9a2156c925d5634430f90cbaa868855b2497550d108ee49b0cb922156c925d5604432baea41ac08854f2517654110aae49aeca822156c925d5404432eaea40a80884f564c81501109f2c9102a0221768925d5404427e13098a808855b249754c1108fc4bb08902217e19348520442adb2b442e40846f251861c600ab2c90e2a8a8186e6620975442a9924bac66884da2498544200)) | 7 => (177,3,5,0,0,12,0,(fun | 0 => 0x8c68767266565864b63e63962c61f60a5fd5f05eb5e65d95d45bf5ba5ad5a059355e52950c4df4d24cd4c84bb49e49946445f45a42d3f03bb39637936433f31a2fd2e02bb29e28126424722a2151e81db1ce1b91ac19f19218517816b15e15114413712a11d1000e30d60d10cc0c70ba0b50a80a309e09909408f08207506806305e05905404f04a0450009fd811c1629fd849dd329fd819dd329fc815d1329fd841c5329fd801c5329fd841c1329fd811c1329fd821c560b7c81581509fd839dd409fd829dd409fc874c940bf8804c9409fd831c5409fd821c5409fc874c540d7e7754140d7c71541409fc815d1309fc8750930dbd74509309fd841c5309fd821c530d7e7754530d7d74545309fd87505309fc8750530f5d514c5309fd869dd209fd849dd209fd839dd209fd819dd209fc819dd20bdc835d9209fc815d920bf4815d1209fe885d1209fd835d120df4815d1209fc815d1209fc815cd20afc8650d20dbd7450d20afd861c520bbd841c520bdd831c5209fd861c5209fd841c5209fd831c5209fc8758520bbc8458520df471585209fc8750520dbd74505209fc874c520bec8748520bed8348520bdc83581209fd869dd109fd839dd109fd829dd10bdc835d910d7e775d510d7d765d510d7d755cd10d7d7558d10afc8650d10d7d7550d109fe885c9109fd865c9109fd835c9109fc87589109fc874c910d7d7558110bdc8358110d7e7754110d7d7654110d7d7454110d7d7550110bf48150110f795050110f797550110ff13150110d7d754c110bf98448110fe93248110ff13148110fe921481109fe885c8109fd865c810dee885c810ded865c810ddd7358810ded72588109fc8758a009fc8750a009fd861c6009fd841c6009fd821c6009fc8758600bbc84586009fc87506009fc8748600df471486009fc8784600adc8650d328fd861c1329bd841c1329f5811c132aec8650e22ece668ce22f8e448ce22dcc738896097d851c560e3e6691150a7c8650d50e5e668cd50f1e448cd50b3c8458550b5c8358150abc8650d408fd861c54097d851c5409dd831c5409ed821c540d74715454097d851c5309dc874c5309dc835d9209f4815d1208fd861c5209bd841c5209dd831c5209ec87485209dc835d910b6c825d510c7e665d510d5d758cd10fe121481108fe885d810c7e665d4109de885cc10cde665cc10cdd768cc10d5d758cc10d9d748cc109ee885c810cee665c810dce335c810ced7688810dcd738881097d851c60097c8754600bd88358200e7a6654200f3a4454200f5a3354200b798544200eba6691200af88650e00eda668ce00f9a448ce00eea6688a00faa4488a00fca3388a00b79851c600bb88458600b788754600e7a6654600f3a4454600f5a3354600f715184600ef26684600fd23384600fe2228460096c825d510 | 1 => 0x1921064842b2440c908324985c0125c1103802215229510101a49f80620104361d08c28352116a91038020560cb0404e10001921c90e4f00b2494593c02c909b700b80392110c910864d1701288393c02c9e0164f0080c61012872780400004324513c02890e4f00b803c01e0082802000044428e8880a90f007803524a2a9080140100000a30d18440200081488402521a90f0041c01e00d2700b803c010038020a4e0103803521e008864b251c170195443249b0b80d924dc0310c926c2e02f00400e00b4b0b00c02192c9474582600324958f8b04a5b930c4bc6c582711106483a2e030893e1f011a5858064fc021127c3e0208d493e191a5858064e8dc03c92562e0264d1f00f249f807924fc03c927e0193a3700d8b80453c9c7c5405a00b004a7805c01a00f007803c01600f007803c01e00f007802d2c2c032921a01f00400030041c01000000300780340100000000052d18f8dc9c7c5408ad0acbabeaa9aa4a97a92a7da70a5ba56a49a34a1fa1a9fd9f09eb9ce9c19b499f99a98d98897b96e96995c95795294d94093391e9098f48e78d28c58b88a387e87185c84783282d82081b80e7f97f47ef7ea7d57c07b379e79178477777276576075b75673172c71f7127056f06e36de6d96cc6c76c26bd6b86ab69e6916 | _ => 0)) | 8 => (148,2,5,0,0,13,0,(fun | 0 => 0x4e4478b01a4e01105927263c0693804416094580b253c6c98f160389c02d31e364c78b01d6acd2971e2c07c0153931e242520b34e4c780d802a7263c580aa7008829c98f1203115a8f0114e01690e192a4c78b02126011059a4386c98d1604a2c0222414870d931e2c0953805803803802a70088270d931e2c07529e364c78909f0070070070070070070070070070070070070070070054e016009121a52438580e57008ae0149918072646018dd3182c4c68b0224c1803930600e4c1803531e364c7890a041121a43864b8f16049120a4386c98f12140a22434870d931e0411201c364c78b021486403c01c01c0152a300d4a1403c018dfc6b23411948c7c60e2c514f89e446e2110e785fc2b213307f836414a07101e7febf8dfbcfd97e33e79f16f717abbd2de7ef2c78cbbe1dbcec47553a41cece5c724b815b90dbc6c335e9a88d0e668b315972cad63830e9808bb95be2cfd604af655caab54fca7251e27fd3929854bca50d26e90847e231912e86f41ca00cfa87c13c91dfcea073d38a9b7cd986963301950c585fd2f89724b6c5872b3154ca2c50325f92b08d045522490f486241e1f40ec874c39a1c70e086ec36a1af0d4868c33a1970c8862c30a17f0bac5be2a914b0a0c4d224f10907e03bc1c40c3850c1f00bb03f01900b004c0200098018000ff8e2997fd32503fe98a81ff50930ffa82987fd404c3ff3ba41ff5d920ffae8907fd64483feb9a41ff58d20ffa86907fd71483fe38a41ff58520ffa82907fd31483feb0241ff50120ffa60907fe77443febb221ff5cd10ffac6887fd43443feb9221ff58910ffa64887fd60443fea0221ff4c110ffa40887fd62043feb2401ff58a00ffa85007fd61803fea0c01ff48600ffc23005fc7058aff3ba65bf99932bfae8997be444cbeea1a657f1c532bf8e0997ed6388bf6a1c45fb88960bf8e2b077d64543beb1aa1df50d50efac2a877d60542ff3ba81bf99940f7a86a07de33503dea1281fb88940bf8e2a077d51503bea82817f9dd30dfccc985fd744c3df22261f74c930fdc44985fc714c3bea8a61f74c530efaa0985fe77482febb241bf99920bfae8907be44482feb9a41f78cd20fda64905fc71483f690a417f9dd10bfaec886fe66443bebaa217f5cd10fbc66885fd72443f711221df54110ff280887f920442febb021bf99810bfae6087de33042feb9021fb88810dfccd007be44803ef19c01fb88a00bf8e30077d51803fcb0401fe50200ff261007f920803fc88401fe59200ff2c7007f943803fcb1401fe50a00ff265007f871803fcb0c01fe50600ff263007f921803fd08c013f1d943dbccd19f9e448cf7733445f38ce22bb8e6b067e665439f222a1d78cd50afaea884fd76042beba821775cc10bdae408779508037d33401ee91200fb467007ea22803bca8c01fc84600 | 1 => 0x24e0110c02201c010420c9911b0124e0149c025f252e0249c025d252e023521251602c9c0293805252e01c9c02212700e4a4c03928f00c849458091e3601800b9289a91208d1154e01294b806414e01a40a309044253804a6325c045e9700d2a4c038c8f00d2a4c038c8f00d4c6c038d804346494c16263c58124260a93931c2c08c012c4260a939301f00480c1527223c0799253e4c70b01c84c929b26385811803803802346270b131e2c085eb24c64b8a09d72d93192e38276a416ac931b22345054b56498c971e28285ab24864b8f1404119a2f4e4878b0230048901ab05e4458118024468b539301b0048cd4f921e2c0723354a7c90f1214109aa7243c480e4884c15a7263858138025884c15a72603e009018294e4c06c0125313e4c70b01e6294f931a1310182b26029221314e4c680f26446c98f1603ac92971e2c0693804b6 | _ => 0)) | 9 => (16,1,5,0,0,10,0,(fun _ => 0x40e3691448c2812aa88a0698553206140c34c2481448e2812818512449185024d3291851238a04a269748d207140948c2a91a48c28124903491c501e91c69238a03a285238d24714094291a48e280ead224714063299230a03124491c501891a48e204d48d2471406c26bca064682dd0655664dcfc334a41ec520a400ff58ffd43ff58bfd32ff583fd40ff4c3fd20ff443fc10ff802fe66f78cfee22df543fa00)) | 10 => (1,0,5,0,0,0,0,(fun _ => 0x920c402ff)) | _ => emptyPacking),(fun | 5 => (lookupWord 3 15 1 8 3 1 (fun _ => 0x506600115980120000547580388044d)) | 6 => (lookupWord 8 37 5 9 4 1 (fun _ => 0x40269acc6040008e856b80001ca007d40000007ec0099718000061ea6880000d22c800d195dc392380962000001)) | 7 => (lookupWord 32 121 5 11 6 1 (fun _ => 0xdcc363a66f00000000315a2700000288316adbb03579d021361c27132ac1c4f461c4f1788904326bba10eccc0e430b5ac8a9c6916c092a4c7be0008bef2001080ca095000192160001afebb47acd5ce60e74000253e90000005c21ac00081cb4ec7f3000bd472c6080058f449781ca9e22b4cfe21000c1a0680000000000028e4633c005513a4000a9800dcaf18000007554128166c000877cd61e001b6fc50004dfc16318622b2672606e08c41004060b4082040100444083c0)) | 8 => (lookupWord 107 401 6 13 8 1 (fun _ => 0x5ac28bc0132900000001316e9a0001ab8280000719000180c000206c000000186d88b4c4a61000211c00148e0c0800284341aeccbaad618000947b5430f4000d251622b6093ccbd0001a2000062cc8ec104460000624b09a1130007678ca8b4140c0dd1d171589bcd1be0be000b1b569d67e27e139c902f3174d8d4e90f0e00000000003e300000004a2842eb04000000000105af54800106a000f3f8000001d2d0000001c8bd8d000000145c00000008000013aacb3020592957ef07ec6fb27dab74424c454c0a0d0fc88e2dc80a13619ae42823222108e1a9dd07a31ce1f69ee77e95c2b7a16000d99000263366a02200003442337429419ab20000000001d387170007568001c4f7a4f625a5841dd460001492208629000087a231e16de9000134a0ad81eeaa6f1eb4d7a60001184c4690e732000061d101cb286a1000066af5f289ba430178ba00060964dbc32e51801200fe6b7a8326259354600095638590ae00000055ef54a0008c104df0d2428d544a5428b92909985f204878a000159c6fad97029f0d000101100079da72218368fc1e609de3c832b99eabfe9df9ec02755c58fb14919b50e000f13c0a80017054b0326c71600dc0764c20b8d8522a8c4400017fa104d940585a1e9780015325763135811e5c30a1d74e6ccb6c84a485c8a2c280bd3a19f0f3fa6e953d12053e4aa223000000000000000000fa000f4880000000006280d18c5e000a49ed0c001d62f034eb3ea2a100002454e88f390b1c8af483b7203c10c3f0db800007e4b93da250000c08339b0e58444526120001388001145468f2c70f9aef6a43a6444a31d49643ac8070e574b2bc31b6277d3ed4362bc000000a87e694000969590c4e3275a15a4bee994acda34258870c6f0830b7bd7a03c38c41fdc9803954d918400568020418259108120307d3823000c110001601700400200624000200510220404080d8400040091000c0007ccc1c30002c844204000a240003341302017100100340100006100000180)) | 9 => (lookupWord 89 341 6 13 8 1 (fun _ => 0x3d04000000800b9cd0510191092a0c00000093e800311a000a938002ae8e0dca30183e8067ef92f189cbf01b20480006b93130000000001f1c40e8000001d23121ea1ee3ae5b311fe0525e2906a9a08ae54000d44bddc8f43104a8000061b227c1fd463e0d55f20a8002e2d338000488746c00000038624d1a40f0590deb06121f22911c000708b318d8029a1564a64c3a6d2253000324b6ba84f11c4a2864c0000000001a9217381a7879489d7f39598c451d14fa1d000250a00000075ed038c524970003096d1ecb2e858001c2ae2e1202aaa0000005c6c0000000000003203a002b56d9ae50e756c3f80f85a435682000000014be37000149000000000002a2a06e8280004ce0724a44d2b104922a382da2c40255b993817117a796287e3bb2651f1baf031a85061cc2f099011a69f35615e85ec0eaadd99047a824009f80a918357007a0f086543b83598528bda6d52cf510b11a56b8bc219b1915e4b7340bc724469be3206b17010e0b800129d6662b8a2233246510005e0800167600049ec000b24bc4f46867e80752c012989a0004b10002e1801160d64cc00064138a80004f8e420000634a1ff58594d1bc0001630002e036a4000bad6950001937b1700000000000000829d08000812ccf800004c60f80000000005148000001590cbb524fe32000f1f0001ea989100019b16de630d9009c4e8ba2bcacb12470d8777a1fe12408c4ec9a6e29cb4e741b805b400000052e91fc00162c83c10cd2c836caa3a23c000000f81d99790400002c0ac11410c801100c2013850410025890c000274000f90b48900800e01100c1471850025430011062400c50811c224914fc412c21010cc00b040185043000)) | 10 => (lookupWord 9 34 5 9 4 1 (fun _ => 0x29e004333432040022001a2a65e001d392d1e7f3a9852fc7116767000ea6dda401f50018400018055190a6)) | _ => fun _ => none))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem geom127 : graphValid g127 (boundsBefore known250) = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem table127 : checkedTables g127 10 := by
  intro k hk
  interval_cases k
  · rfl
  · rfl
  · rfl
  · rfl
  · exact cutParts_ok g127 4 [(5,5)] 0
      ⟨⟨by decide +kernel, by decide +kernel⟩, True.intro⟩
  · exact cutParts_ok g127 5 [(12,6)] 0
      ⟨⟨by decide +kernel, by decide +kernel⟩, True.intro⟩
  · exact cutParts_ok g127 6 [(4,6),(24,7),(23,7)] 0
      ⟨⟨by decide +kernel, by decide +kernel⟩,
      ⟨by decide +kernel, by decide +kernel⟩,
      ⟨by decide +kernel, by decide +kernel⟩, True.intro⟩
  · exact cutParts_ok g127 7 [(1,6),(24,7),(24,7),(22,7),(24,8),(24,8),(24,8),(24,8),(10,8)] 0
      ⟨⟨by decide +kernel, by decide +kernel⟩,
      ⟨by decide +kernel, by decide +kernel⟩,
      ⟨by decide +kernel, by decide +kernel⟩,
      ⟨by decide +kernel, by decide +kernel⟩,
      ⟨by decide +kernel, by decide +kernel⟩,
      ⟨by decide +kernel, by decide +kernel⟩,
      ⟨by decide +kernel, by decide +kernel⟩,
      ⟨by decide +kernel, by decide +kernel⟩,
      ⟨by decide +kernel, by decide +kernel⟩, True.intro⟩
  · exact cutParts_ok g127 8 [(21,7),(24,8),(24,8),(24,8),(14,8),(24,9),(17,9)] 0
      ⟨⟨by decide +kernel, by decide +kernel⟩,
      ⟨by decide +kernel, by decide +kernel⟩,
      ⟨by decide +kernel, by decide +kernel⟩,
      ⟨by decide +kernel, by decide +kernel⟩,
      ⟨by decide +kernel, by decide +kernel⟩,
      ⟨by decide +kernel, by decide +kernel⟩,
      ⟨by decide +kernel, by decide +kernel⟩, True.intro⟩
  · exact cutParts_ok g127 9 [(5,7),(11,8)] 0
      ⟨⟨by decide +kernel, by decide +kernel⟩,
      ⟨by decide +kernel, by decide +kernel⟩, True.intro⟩
  · exact cutParts_ok g127 10 [(1,7)] 0
      ⟨⟨by decide +kernel, by decide +kernel⟩, True.intro⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem low127 : Lower (vars 127) (graphGoal 127) 11 :=
  lower_forest (g:=g127) (i:=0) (hints:=52494337) (before_sound known250 valid250) geom127 table127 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def known127 : List (Nat × Nat) := (127,11) :: known250

theorem valid127 : Known known127 := knownAdd valid250 low127

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem low191 : Lower (vars 191) (graphGoal 191) 9 :=
  lower_discard (g:=blankForest 191 8) (ci:=(8,0,183,0,8)) (hints:=1344339969) (before_sound known127 valid127) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def known191 : List (Nat × Nat) := (191,9) :: known127

theorem valid191 : Known known191 := knownAdd valid127 low191

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem low223 : Lower (vars 223) (graphGoal 223) 10 :=
  lower_discard (g:=blankForest 223 9) (ci:=(128,0,95,0,9)) (hints:=1661009921) (before_sound known191 valid191) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def known223 : List (Nat × Nat) := (223,10) :: known191

theorem valid223 : Known known223 := knownAdd valid191 low223

def g239 : Forest := (239,10,(fun | 0 => (0x3fff208cd6083398c9,0x8889539129888) | 1 => (0x183800bc2768,0x604028802c2560) | 2 => (0x3fffd5360812cb42b1,0x3fff95164046814211) | 3 => (0x3fff21c066c1646e33,0x3fffa0506200606631) | 5 => (0xc621a33254add0,0x406983905c2cc0) | 6 => (0x59c208cf8d54ce,0x418a89d78d10ca) | 7 => (0x3fffbe03f52c22b325,0x3fffbe147428228325) | _ => (0,0)),[(2,0,237,0,8),(8,0,231,0,8),(32,0,207,0,8),(64,0,175,0,8),(128,0,111,0,8),(0,64,39,136,7),(0,128,15,96,7),(1,0,238,0,7),(4,0,235,0,7),(72,0,167,0,7),(160,0,79,0,7),(0,2,232,5,6),(0,8,166,65,6),(0,32,75,132,6),(8,128,7,96,6),(32,64,7,136,6),(40,0,199,0,6),(64,128,15,32,6),(128,64,39,8,6),(192,0,47,0,6),(1,2,232,4,5),(1,8,166,64,5),(3,0,236,0,5),(4,2,232,1,5),(4,32,75,128,5),(6,0,233,0,5),(9,0,230,0,5),(10,0,229,0,5),(34,0,205,0,5),(36,0,203,0,5),(40,64,7,128,5),(40,128,7,64,5),(96,128,15,0,5),(136,64,39,0,5)],#[[],[32, 83, 118]],(fun | 4 => (1,6,6,0,0,0,0,(fun _ => 0x10782dda12613250120)) | 5 => (2,5,6,0,0,3,0,(fun _ => 0x288796a4821c5404823e1a12613250120)) | 6 => (14,4,6,0,0,8,0,(fun _ => 0xa0400000009282052820002c0ac17a0921de1cdb9a5917d692d18dcc8b4023eb2243a64a04fa648804c5408fa48b0ea12610fd9621d3148279b2641280904f96448250120cf2410e2a02413e8984c940482b5924ba2a88855b6547258910ad6ca0e4b12211bd9421d524423eb2243c45004f8648804c510)) | 7 => (120,3,6,0,0,11,0,(fun _ => 0x1800e0020c00401723e00600000060042a10a50451f0a0a3e0c1000000180160040000180160040c90800c90828010b8528030524200054342080002550c40030820230694122842e10a842a1650400000000013e1410570220a842a1423e07005000000c608400c043048c10c0003002c00d003400808a1a1860e16205861a086821a0860e16185821a0068010b82e85802002e10b923003005c2c1505a1e830038116801300200000c00800000000ad7576ac54aa8b4969051ba2d446864fe9e1366614ab94d2864e4979252123b4718d919e3145488d10619c2e85306e0b4087d0f8deabd0796ef5d7baa74ae81c4b846fedc5b635e6a0d099a326630c2982b005f6bd978aec5ceb8965ab454c9d137a6a4ca98124a4446c85908a0c40e7e4f59dd39e728de1ae340648c21762d0568a613e2604888a0eb1cc3605c0b30de1a8298450800ec1b0310460780c81401e028028009fd801c9519fd821c1519fd841c9319fd801c9319fd841c1319fd821c1319fd811c9609fd811c9509fd839dd409fd819dd409fd831c9409fd811c9409fc874c9409fc874c540bf8804c5409fc825d1309fd841c9309fd811c9309fd87509309fc87509309fc8750530bf5819dd209fe889dd209fd859dd209fd839dd20df5819dd209fd819dd20bf4815d520bf4815cd20df6771c520df5751c520df5731c520df5651c520df5631c520df5431c5209fc87545209fc874c520df47158120df47154120bec8250120df47150120fe93250120ff07150120df4714c120ddd655cc20df5655c420dbd74551109fd861c9109fd851c9109fd841c9109fd831c9109fc8758910dec72589109fc87549109fc87509109fc874c910fe932481109fd861ca009fd851ca009fd841ca009fc8758a009fc8754a009fc8750a009fc8788a009bd841c1518fd861c9318fd861c13197d851c1319bd841c1319ed821c131e766695611ed6668ce11f96448ce119dd831c9608fd861c94097d851c9409dd831c9409f5811c9408fd861c9309dc874c9309f5819dd209f4815d5209f4815cd20d76551c520dd6331c5209f4878452097e885d420c7d76954209de885cc20cde665cc20d5e555cc20cdd768cc20d5d758cc20d9d748cc209f6885c420d76555c420dd6335c420d757584420dd573844209ec825d1108fd861c91097d851c9109bd841c9109dd831c910bf0804c5109f48748510fe12148110bf08148200e7a6695600f3a5591200eda668ce00f9a448ce00dea7788a00f6a5588a00fca3388a00ef26684600f725584600fb24484600fd23384600fe22284600)) | 8 => (142,2,6,0,0,13,0,(fun | 0 => 0x86805400c443e261e160e01d2517130b0700c861154e49c4c3c2c03a087130f0b0500a801184a421a2e221e160e0190c22a289c92100f8987848380b4108a0403e261e160a0210022c17898785830071746c3c2c12c0045d2517130b04d001170b4ac4c342c180440045c542d27130f08f0010bc4c3c2c128ba46261e160c01c5c54502d261d04e2e2816910e51780122050c28414108a8a2403e261e160e0250028814943121050420e1400a1852908492822410838529104861420a085202801400a0050028014a89831a544c08d2a2604693002498016564c443e261e160a024545328201d17130b07014302a2994100f89878580a181514cac90807c4c3c2c15a403a221a120a01d29104928624a42124a08808018c4c5f22ef1628aac50226711e88cc3b219f0c2856c2220f706682cc11204f0127fabf21f66f9e7c8be11eeef6a7aabd21e66f1e784bb71d7eeaa74aba21c86dfe6d4b671aaed4a686b341926c3e618b07181ebba5d6ad61686af6574aab14dea6250aa7813a69864bca51126e8f2466a281126856410a050fae7ca3ce9e40ee673e3989b50d8e68233a98e0c165fe2e496f0aee56a29694809e64b623c913086e42a20e90408063b61d48e7070e37a1b68d806a63461988c7061e3021768b805a62c615c8ab053e29214289e04b623e11088303ee1aa0aa840014606602880f004e0120068003fe99281ff4c540ffa84987fd414c3fea0261ff9dd20ffaea907fd65483feb9a41ff58d20ffa86907fd71483fea8a41ff4c520ffac0907fd50483fea0241ff4c120ffaca107fd65443feaa221ff58d10ffa86887fd62443fea9221ff50910ffa64887fd60443fea8221ff50110ffa60887fd20443feb2c01ff55200ffac5007fd52803fea1401ff88a00bf8e4a8dfc70546ff3ba63bf99931bfae898fbe444c7eeb1a637f1c931fea8298dfc704c7fab2c23fd58e11fea8708dfc72583fb08ac17f1c950fec22a85fe77503bf2aa81ef55140f7a86a07de33502fe39281ef50540fec22a05fe774c37f332617f5d130f7c88985fc724c3ee99261f74c530fec22985fe77482febaa41df95520bfae6907de33483fa38a41fd84520ff280905fd75083bf2a8417f5cc20fbc66105fd71083fb088417f9dd10bfaec886fe66442febaa21df95510bfae8887be44442feb9a21f78cd10bfae4885fc72443fa98a21fd48510ff240886fe66803bf2ac01ef91200fbc67005fc72803fb08c01fe58200ff2a1007f940803fc98401fe48200ff221007f965803fcaa401fe58e00ff287007f872803fcb1401fe54a00ff285007f932803fd11401fe58600ff2a3007f941803fc98c01fe48600cfccd2aede668cfcf22467dd95611fac6708df471482beba841775cc20beae2105fa778037d33401de95600f7489007da33803f511401fc84600 | 1 => 0x54228100a200a043110e2490a9a2880c22a928c8251815501a005150042e2a28804440a4a1890822a8228746451a9a2898129146c22a928c825155012523091422e1150c00526005001148010a40094d144c0948a868454a46441a2a18a1d0850e1910f8948c4c2c18044887c4a3e26160c0206c5c52382e27130f0a01500117140c0b4a89c4c3440045528251b0f0a00f1d129189878500717140b4a89428138a8a4744a3e261e140c02a0029300280088874524034261e160e029003221f12900b8907858380a894010c4786c56261c160e0260823014928b888782718150d0a49c4413a084623e2923130e0b0701230281a15888064008d470644e261e140e0260421895138987806810c744a46261e140e0205430270c8281813 | _ => 0)) | 9 => (17,1,6,0,0,11,0,(fun _ => 0x4c5090c142038506029095142430487080c05182a4060a1312182030165ca12223e5090b101c28201a5ca0e17284c487080805911c2a4870c121c2830164888f9424385880e14180c303c68a921e243050602cd0e1928487890e10180b9524407890e1418093054a4a92203c4870a0c06172c2e5490f121c28201654a4a921e24385060288ca13101c2830103a509890e1018089526243850401e5490f121c2830113163d428790dd9922cb4f289cf198a2703b45807307a003fd65ff58ffd43ff547fd31ff583fd50ff503fd30ff483fc20ff443fe00df957de33fd847fa00)) | 10 => (1,0,6,0,0,0,0,(fun _ => 0xa2440c20403ff)) | _ => emptyPacking),(fun | 5 => (fun h => if h=45135833649769865432 then some (0, 0) else none) | 6 => (lookupWord 1 5 0 6 1 1 (fun _ => 0xb0026f)) | 7 => (lookupWord 8 37 4 9 4 1 (fun _ => 0x862ac7806717d14aa8080000000448021543490000159668ea7000bb800011382101c20000000cef503d10021)) | 8 => (lookupWord 73 276 6 12 7 1 (fun _ => 0x53b5840685a09c4e586795bb91674dfa4d4854f452ee7c7c002f67620f61cc4c57d7238091c72c41d9b6b13a243d0512676835990c8b9de4df2d0c4271cdc81c339bc09332caf7c5d2389493c43fe09ced68d8c3ef599fd68211974000588001b6c000002560000000f700013d618233400000000220dd9800000224984c0030a1daa0e00005526aab51d643b9b40003bdde4f556d0ab4b8d7c5c0000000b8a3c000000063b04001fcc7cb0b0000128e7c0ab3db0bc00282c0000000036c291870e2606572ceb080003224eb5313b40030d3ec88163bf867a04c70f3e424d6e10317b86cc180015340000000000031bd0ca8e40036ee300f14001081b9ee196f8002aa46847a9e80b7e8300f80036b972412507400112eeaf2b090f078447dadc87a5eaa0fb3652ddb0f18f73c00000000000014b6a40000000002c9aad4e1fc200000029cd9d402bb180035a5b58a96f8c9d29b0001afd2dc0ff67061400222b90662ca6a848000001c8e15c4062b4194a6c000e4480f49c000002090002adbe9800000203a630292ef398e17e946810c011400cfc5aaeb0a50dad5a34413030000dd2440442cc10d44b410a445017c700408b0500906d10c10472807813c44801c008000220108a002081500089141144080004)) | 9 => (lookupWord 87 327 7 13 8 1 (fun _ => 0x2af887eaf01e5c6106eee6000c2b08138cf549899694fc8fe1722d95a4220579aaadd2f02020c00010eb279f47ab90000e220008820dda0bb46b5048000c22a618840001aa4000332800000000000065f8001f3d4bc000000000059360a52042360005db600587ca3480000000003368001ecaf50e225cec000000f418003464000409ac8ec4597c000785483800000058d550cb1772900026dd41840eb54ec9e3587c4917347f800324800010092debae4baab2970d2188b2ac100b140f1be05a28a88dadb1e0a00033071dae51e5402f2c84446c4de1ef516cbe2774ae7478a86685f92fcf8a3e03453524684af967e3a41f4c4ea7bf420e11a133127129a34ec92204b5bdfe86e81673d403f834a42a0379b3849185e0564ae4814680000000695b48a2531338b21664c3b55062c7340007538896000000447521dc7ea8a485000094f6315190248000420900400036af98098c4f0a2652c0000001a3e000740c00127528051c147702f9287544000000386587c0012390000000000000e0938e2a38e30f01d9fccb41710007558862f19d158df4d17c82ab14cdcc0bb153a62d3608a6790003607c1c2510ba00000005360389ddc0000000006d78001f200b78001a53c87b06cde808c6489040000ac29187c50000001938f85ed6800000000041b889da726445488e63135e1524a9a67742d1e481ef0042e293fc4c0000190000000ce6144a14099bd1200039f9233c6618280101c0841c98381310950014082801c30081009400000940860e18100267c1830868180021c6020008301042c0150474020100c027120008400001000228200001000000281970c00380)) | 10 => (lookupWord 10 40 4 10 5 1 (fun _ => 0x7ac0060400032e80012d415620034759400cb0001a62ae370a002060014020b0b0930302760910cf5400043b23dbc00a20001410069010)) | _ => fun _ => none))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem geom239 : graphValid g239 (boundsBefore known223) = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem table239 : checkedTables g239 10 := by
  intro k hk
  interval_cases k
  · rfl
  · rfl
  · rfl
  · rfl
  · exact cutParts_ok g239 4 [(1,5)] 0
      ⟨⟨by decide +kernel, by decide +kernel⟩, True.intro⟩
  · exact cutParts_ok g239 5 [(2,6)] 0
      ⟨⟨by decide +kernel, by decide +kernel⟩, True.intro⟩
  · exact cutParts_ok g239 6 [(1,6),(13,7)] 0
      ⟨⟨by decide +kernel, by decide +kernel⟩,
      ⟨by decide +kernel, by decide +kernel⟩, True.intro⟩
  · exact cutParts_ok g239 7 [(24,7),(24,7),(8,7),(24,8),(24,8),(16,8)] 0
      ⟨⟨by decide +kernel, by decide +kernel⟩,
      ⟨by decide +kernel, by decide +kernel⟩,
      ⟨by decide +kernel, by decide +kernel⟩,
      ⟨by decide +kernel, by decide +kernel⟩,
      ⟨by decide +kernel, by decide +kernel⟩,
      ⟨by decide +kernel, by decide +kernel⟩, True.intro⟩
  · exact cutParts_ok g239 8 [(16,7),(24,8),(24,8),(24,8),(16,8),(24,9),(14,9)] 0
      ⟨⟨by decide +kernel, by decide +kernel⟩,
      ⟨by decide +kernel, by decide +kernel⟩,
      ⟨by decide +kernel, by decide +kernel⟩,
      ⟨by decide +kernel, by decide +kernel⟩,
      ⟨by decide +kernel, by decide +kernel⟩,
      ⟨by decide +kernel, by decide +kernel⟩,
      ⟨by decide +kernel, by decide +kernel⟩, True.intro⟩
  · exact cutParts_ok g239 9 [(4,7),(13,8)] 0
      ⟨⟨by decide +kernel, by decide +kernel⟩,
      ⟨by decide +kernel, by decide +kernel⟩, True.intro⟩
  · exact cutParts_ok g239 10 [(1,7)] 0
      ⟨⟨by decide +kernel, by decide +kernel⟩, True.intro⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem low239 : Lower (vars 239) (graphGoal 239) 11 :=
  lower_forest (g:=g239) (i:=0) (hints:=1394606081) (before_sound known223 valid223) geom239 table239 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def known239 : List (Nat × Nat) := (239,11) :: known223

theorem valid239 : Known known239 := knownAdd valid223 low239

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem low247 : Lower (vars 247) (graphGoal 247) 11 := remap_of (old:=247) (rep:=239) (swaps:=[67,16]) (by decide +kernel) low239

def known247 : List (Nat × Nat) := (247,11) :: known239

theorem valid247 : Known known247 := knownAdd valid239 low247

def g251 : Forest := (251,9,(fun | 0 => (0x3ffffffffffe0475f1,0x3ffffffffffb0834f1) | 1 => (0x7ab1a,0x4078b02) | 3 => (0x780d60e,0x490420e) | 4 => (0x3ffffffffff80944af,0x3ffffffffffa18442d) | 5 => (0x1e00bb4,0x1280b94) | 6 => (0x3ffffffffff91a83d1,0x10091d0) | 7 => (0x3ffffffffff8f30c6d,0x3ffffffffff8d30429) | _ => (0,0)),[(0,32,91,128,8),(32,0,219,0,8),(1,0,250,0,7),(2,0,249,0,7),(8,0,243,0,7),(16,0,235,0,7),(128,0,91,0,7),(128,32,91,0,7),(0,1,240,10,6),(0,2,232,17,6),(64,0,187,0,6),(1,2,232,16,5),(3,0,248,0,5),(8,1,240,2,5),(9,0,242,0,5),(16,2,232,1,5),(18,0,233,0,5),(10,1,240,0,4),(11,0,240,0,4),(17,2,232,0,4),(19,0,232,0,4)],#[[],[16, 67]],(fun | 6 => (3,3,5,0,0,5,0,(fun _ => 0x1c01048a09dc835c5528fd861d5329f9801d532)) | 7 => (14,2,5,0,0,8,0,(fun _ => 0x4820045898071420008490b0e028d119e2a3858702000002fecebaa63e0df9e544503c281402ff3baa57f5c552bfcee995fd754cafe3aa65fb54932edcab117ce3388af6392a17d1c530ef4ab007da33803f511401fc84600)) | 8 => (10,1,5,0,0,9,0,(fun _ => 0xa9e69648e286049b3cd2c7143020f3679a38a181069644f34b24614302d334b2279859230a181871644f34b1c3024c2489e69648604cf0c039e18073c300f7384a7c217680228b82e00ff957fd52ff4cbfd50ff4c3fd20ff4437e55fb88bfa00)) | 9 => (1,0,5,0,0,0,0,(fun _ => 0x398a41882047f)) | _ => emptyPacking),(fun | 7 => (lookupWord 2 8 1 7 2 1 (fun _ => 0x2c760003e225202)) | 8 => (lookupWord 8 30 5 9 4 1 (fun _ => 0x1a62a3c969998006fe5b322ec460ca0a89ae73900371dc0038cebdde88000000da40101401)) | 9 => (lookupWord 6 22 4 9 4 1 (fun _ => 0x1b1a18190000000049d8870d16d9100088c986bd40052401e511d030)) | _ => fun _ => none))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem geom251 : graphValid g251 (boundsBefore known247) = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem table251 : checkedTables g251 9 := by
  intro k hk
  interval_cases k
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact cutParts_ok g251 6 [(3,7)] 0
      ⟨⟨by decide +kernel, by decide +kernel⟩, True.intro⟩
  · exact cutParts_ok g251 7 [(8,7),(6,8)] 0
      ⟨⟨by decide +kernel, by decide +kernel⟩,
      ⟨by decide +kernel, by decide +kernel⟩, True.intro⟩
  · exact cutParts_ok g251 8 [(3,7),(7,8)] 0
      ⟨⟨by decide +kernel, by decide +kernel⟩,
      ⟨by decide +kernel, by decide +kernel⟩, True.intro⟩
  · exact cutParts_ok g251 9 [(1,7)] 0
      ⟨⟨by decide +kernel, by decide +kernel⟩, True.intro⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem low251 : Lower (vars 251) (graphGoal 251) 10 :=
  lower_forest (g:=g251) (i:=0) (hints:=1399914497) (before_sound known247 valid247) geom251 table251 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def known251 : List (Nat × Nat) := (251,10) :: known247

theorem valid251 : Known known251 := knownAdd valid247 low251

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem low253 : Lower (vars 253) (graphGoal 253) 9 :=
  lower_discard (g:=blankForest 253 8) (ci:=(16,0,237,0,8)) (hints:=1394999298) (before_sound known251 valid251) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def known253 : List (Nat × Nat) := (253,9) :: known251

theorem valid253 : Known known253 := knownAdd valid251 low253

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem low254 : Lower (vars 254) (graphGoal 254) 9 := remap_of (old:=254) (rep:=253) (swaps:=[67,16]) (by decide +kernel) low253

def known254 : List (Nat × Nat) := (254,9) :: known253

theorem valid254 : Known known254 := knownAdd valid253 low254

def g255 : Forest := (255,12,(fun | 0 => (0x17058c54a124b1800d,0x3288c44012490a20c) | 1 => (0x308ae1181d0162e9d1,0xc461120c506249c1) | 2 => (0x31334204c2498c5490,0x30131089e209041410) | 3 => (0x14c400e030a06b4d58,0x14c400813080694950) | 4 => (0x20080589382e192830,0x202804893026092010) | 5 => (0x5302e825cc64b91eb,0xd6cae101cc20b81e9) | 6 => (0x2fc0176186999696e5,0x902f370c4499694a5) | 7 => (0x1a00388e2736644b16,0x1200008f2334604a12) | _ => (0,0)),[(8,0,247,0,11),(16,0,239,0,11),(128,0,127,0,11),(4,0,251,0,10),(32,0,223,0,10),(0,32,91,132,9),(1,0,254,0,9),(2,0,253,0,9),(64,0,191,0,9),(0,64,39,152,8),(0,128,31,96,8),(4,32,91,128,8),(9,0,246,0,8),(18,0,237,0,8),(36,0,219,0,8),(0,1,240,14,7),(0,2,232,21,7),(5,0,250,0,7),(6,0,249,0,7),(8,64,39,144,7),(10,0,245,0,7),(16,64,39,136,7),(17,0,238,0,7),(32,64,7,152,7),(32,128,31,64,7),(64,128,31,32,7),(129,0,126,0,7),(130,0,125,0,7)],#[[],[16, 67]],(fun | 7 => (10,5,5,0,0,6,0,(fun _ => 0x2da2379950f285021eed9942c8510b1437db56a4812016287bb6650b25442c10f76cca9a22664821eed9953444cc88437cb5aa89858910bec36a43242902210df6d4a1648868021beda9424c2c50043bdb4aa99620600)) | 8 => (213,4,5,0,0,11,0,(fun | 0 => 0x95219108ffaa992219108ff68192219108ff68898999108ff2a68899910cfb2189261510cfb99892615108ffaa898595108ff2a68859510adf69486609108ff69a99609108ff2a666609108ff6a29958910adf69498589109df69498589108ffaa89858910cdf69498589108ff6a688589108ff2a68858910abf29a88589108ff2a19058910adf6948648110bde6948648110ff82192148110ff899921481108ff68a9961810abf68a9961810adf2a66661410afbaa99660810afb6959660810afb2999560810ebb65965608108ff6a29958810c7fa658758810cdfa658558810cf7a658358810cfba6582588108ff2859521a008ffaa99221a008ff2859221a008ffaa99121a008ff6959121a008ff6889899a009f768c9199a008ff68498596008ff28498596008ffaa89858a008ff6849858a008ff2849858a00abf6848658a009df6949158a008ffaa996206008ff69596206008ff29995206008ff6a56220600cbf65962206009ef69299586008ffaa898586008ff69498586008ff6889858600abf68886586008ff2a19558600abf2a16258600cbf26162586008ff2a19518600cdf2a195186008ff69898546008ff2989854600afd68486546008ff2a299486008ff69898486008ff2a196486008ff6a48648600cbf65886486008ff69898846008ff29898846008ff69498846008ff6889884600c9f99995201629eb6909099a22bab6909099a22af368e88889608dfaa99520560c9f9999520560cdb6562220560cbb26222585608df69496a21208fd68496a21208f768e99619208df69491619208ef6909899920aaf690989992087faa997205208bfaa996205208bf6a66620520c3f65e6620520c9f9999520520c5f65e5520520c9f65a5520520caf9999420520ccf95594205208f7aa99320520cb79999320520cd795593205208bf2a58658520a7d69c8158520aed6908158520af568c8158520cbb2626648520cdb26255485208f768e99619108fb28995619108dfaa99521910cbb99892615108df6949858910adb6948688910df8a652148110ef8a212148110fb89992148110fd89552148110a5f2959261c10a3faa98799810c9fa66666141087f2a58759410a5faa98795410a9faa98695410a9f6a26695410e1f61e6695410e9799a5560c10cbba666660810cdba665560810e9b99a5560810a7baa98788810abbaa98688810abb6a26688810e3b61e6688810e9b9998588810e5b61e5588810e9b61a5588810eb39998388810ed395583888108f768c9899a00ab768c9899a009de69491582009de69496442009fa28995442009f668c9899a009f668c9199a00bb668c9899a00bb668c9199a009de6949158a00f9a99a5588a009ee69299586009deaa99518600dda6562218600f9c99a5584600fb899a2284600fd89562284600 | 1 => 0x70c2cbe188000000000000f08400f00400019c2033878610000a70801270824e1000a210787c0200000061820f10400000000000004943a4080000000000346100000068c2000dc2370801e2082c8100000019420b184000001250801a308000f17844650f843630800000000019420f0864ba4169020f084000000007803e0081c01f007c01f007c010000007803e00f802a70f803e00f803e00f803e00d803600d802028f0fc23288b786e1214787e11f803e0081c61f007c01d1f885e00f803e00f803e008e5c963f0f80a001694ba4f1d88a00000000000000000000003803e00f803e00b802e00801e0083c0100000079ff35e57c8782ed7d9bb0f5ceafd4ba6f48e87cfb9cf2be4dc8789f0ee13c137b6f1dc7b57686cbd8dae359eaed41a6f46e88d079d738659ca993f25645c818cb16e1fc358570860bc0d806fe5f7be57b6f45dab9971ee15bdb716ced75a9b4967ec8d8cb0f60abed78ad5596b0552a894fe9d52ca4f4668a50fa15416804f29db37e6d4d59a132e634b89672ba5049b92d2463d46c8bd14225c468830f21bc3285b0a20d41580efc1f13dd79ef29e2bc0776ed9d8bac73ce41c5b7d6ded85a9b45680ced9b331658c79883025e8b996c2ca578ab9502925089d938a51450820fd1ec3ce764e59bd34c660c517c2dc580971292483c8768e81c63786c8d419e328628c01762d8588ac14e2884e8981141f0370600a41101f83a05809c0c81401e028028008ffaa991202668ffaa991201658ffaa990a21628ff28590a21628ff6a48120162cdf65481201628ffaa991201628ff28592a21608ffaa991a2160cdf2a195205608ff69699604608ff68a99604608ffaa991219508ff68191219508ffaa898585508ff68496a21208ff69891a21209df69491619208ff6869961920adf69491619208ffaa991219208ff68498999208ff2a688999208ff6a091999209f768c91999209fb68891999209fe6809199920c7f69997205208ffaa99620520cbfaa99620520c7f65e6620520cbf65a6620520cdf9999520520cef9999420520cf76999320520cf799993205208ff6a299585209ef69299585208ff2a68858520abf29a88585208ff6a581585208ff2a581585208ffaa99818520cdfa219518520cfb26266485209df69491581209fb68891581208ffaa996a21108ff69596a21108ff69496a21108ff68896a21108ff29995a21108ff29992a21108ff68a9961910cdf2a19521910cdfa21 | _ => 0)) | 9 => (404,3,5,0,0,14,0,(fun | 0 => 0xa48aa0885fea65204437f51090221efa6648110fbd2aa40887fa485204433fb2cc38219fd9561c10cfec930e084ffa65860427fb2ac3021afe9961810d7ecab0c086bf649860433fb0f33021afd86998109fe4b30a086bf999850436f92cc2821b7e6661410cfec3aca086bf619650436fb0d2a821e7e6695410def33306086f7595830435fcccc1021b7e5560810df6cb304086fb999820437db2ac1021bed65608109fecc2c40867f61d620435fb0cb1021b7d8558810deec1ac4086fb609620433fb0ea9021afd8654810deec1aa4086fb609520437db0d11021eee6688810fb72ac44084ff654868027fb24434013fd9121a009fe4c4cd006bf262668027f930b2c01b7c8695600f3f334ab004ff261628035f90cb1401bec8688a00f7733445007db956228027fb2c40c01afe66206009feca903006df954818027fb2440c01bee22206009fe4c2c3006bf21961802efb2a30c017f990186009fe4c2a3004ff261218037e90290c013fc9884600f7d332c1005fe65560803ef4aab0401ef96258200ff5112c1005fe24560803df2c2b04017f89654200f7d332a1005fe24550802ff32c90401efa6648200fbd2aa41007fa48520802ff32c884017f89644200f7d33221005fe65510803ef4aa884017f99244200ff511221007fc48510803fe422884017f99521a00bfcc910d005fe64486802ff131334017f89199a00f7c4c4cd007be24666802ff130b2c01efa6659600bfc48acb007de21a55803ef4cd2ac017fa9958a00bfc4c2c5007be21962803df4ccb1401f7a5558a00bfc48ac5007be99952803fd10d11401fea6688a00bfccb103007be99881802ff32a40c01f7a5520600bfcc9103007fa88881802ff532b0c017f89858600f7c432c3007be99961802ff32ab0c01f7a5558600f7cb12c3007fa88961802ff32a30c01f7a5518600bfcc90c3007fa88861802ff130a8c017f89654600f7d332a3005fea6521802ff13090c017f99648600bfc4b243007be99921803ef4aa90c01ff08148600bfc4c423005fe25a11803df4cd08c01f7a5584600ff511423007fc58611803fe2a308c01ff12184600ff84c423007fc21a11803fe4cd08c01ff16584600ff8b1423007fc54a1180277b28404cd6bd94202669beca900b179b99a5588a7bb27442c137d952056097e4c2c2b04dfa65851836db0b110c11fd972052097ecb102904df6548148277b2840a413dd93205209f64c242904df654864427d924c2a21fe121481108ff4cb0e084bfa65860425fb31330218fd87998109bf4cb0a0869f999850432fb0f2a821a7d8695410d6f33306086d7955830427dd32c1021aee6660810db72ab040867b61e220435db0d11021b6d8588810de6c1c440879e99a55803dd4cd11401f6a5588a00bbcca8c3007bc99a11803ee4ab08c01fe22284600 | 1 => 0xcb02306ff655811837fb24c08c1bfd5260460dff33102a85ff64061542ff922b02a1bfc8158150bfe48b0c906ff245864837fd11332417fc9199920bfe4b302906ff99881482ffd32b0a417fd9858520dfe4c2c2906ffa2161483dfb0cb0a41bfd8158520bfec82c2905ff660614837fd1030a417fd9018520ff6c3242907fb99921483fdb2090a417fc9158120f7eb0ac0907fb48560482ffb2d442217fd95a2110bfec9510886ff65a884437fb2b44221bfd92a2110dff4410c885ff65486442ffb24432217fc9899910dff444cc885ff259854437f90cc2a21bfe6661510bfe4c2ca886ffa2165442ff92cc1221bfc8660910dfe4b304886ff99982442ffd32b12217fd9858910dfe4c2c4885ff261624437fd10b1221efd8658910bfec82c4886ffa21524437fb0ca9221bfc8654910f7eb12c0887bf58560442ff92ca8221bfc8654110dfe43240887fb48520443ff10c90221ffa6648110ffcb0a40886ff999850437fcccc10217fe9958810dfec32a4085ff24666802ff922b2c017fe9958a00dfe4c2c5005ff245628037f90ca9401bfe6620600dfeb2903006ff588818037faa440c017fe9958600dfe4c2c3005ff65561803dfac4b0c017fd9518600bfec90c3005ff259518037f90ca8c017fe9948600bfecb243005ff259218037f90c90c01bfc86846009fec9101334ff6448099adfb24404cd6fd9120266d7f33100b2cff644805967fb21442c577d9520162d7f33100b16df9548058a7fb22402c57ec9099a22f76484cd117db99a5588a7fb25442c13fd91a21609fe48b0ab06fba2222583ddccd112c1f6e5588960bbeca902b06bf998815827fb2a40ac1b7e55205609fec9102b06fb88881583ddc44b0ac13fc9161460dbe48b0a306df95582183edcab110c13fe99604609fecab02306df955811837dc44c08c13fd91219509fecb102a86bf998815427f930b0aa1afc86581509fe4b510904ff246884827fd32c32413fc91619209fec890c904ff262664835fb0d33241afc9899920d7f444cc906dfa22554836fb0d2aa41b7c8695520f3f334aa904ff658814835fccc40a41b7e55205209fe4c2c2906bf619614837e902b0a413fd9818520bbeca8c2905fb64861482ff32030a41bee8848520f7733242907db955214827fb2d442213fc96a21109fecad10884ff64a884427fd32c32213fd9561910d7ec310c885df654864427fb2a432213fd92219109fe4c4cc886bf61a664435f93133221afe8899910bf64930a884ff259854435fcccc2a213fc9859510dbf444aa886df61a554436f90d2aa21e7e66955109ff4cb04884ff259824435fcccc1221b7e55609109fecc2c4884ff261624435fb0cb1221bee8888910df6c3444886fb21a22443ddccd11221f6e55889109fecc2c0884ff261604435f90cb02217f49158110bf | 2 => 0x84000001c410005c56209b938f89878122e2a4dc5c054b89c82665c3e2e1e04f170f00c5c4c3c27231b938f8b8581713904f8ccbc7c5c3c0917092746e4e3e2e1e0495c4437170f018ad211b8b8780c7623964f8dc986c5c3c0a11cb27c6e4c3e2e1e0488a593e332e1f170f02444b72c9f1b930f89878146823964f8dc987c5c2c0a118b2746e483e2e1e049463e332f1f170f020403f1f1896918f8b878142422a11e57c847c5c3c0a8786e1e0243c37170f0151d1b8b8780a8e8dc3c042b8786e2e1e0343c37170f0151d1b878088e8dc5c3c058c8786e2e1a034643c37170d01a1e1b8b8780b0f0dc5c3c058786e2e1e02a3a370f0111d1b8b8780a568e8dc5c3c064c4746e2e16037170f00f8b87807c5c3c032827e2e1e02f170f00f8b87807c5c3c03ca1f272c937230c88f21ec867204c79f1dac6f7198c5ef166c56714cc4ff122c457100c38f0cec3070b4c25f092c1f7070c14f04ec0e701cbffefe2bf36fb8be2ef7ebdc6f64bd5ef42bcd6f30bc8ef0ebc06ee4bb5eebabab6ea8ba8ee96ba26e74b99ee5ab956e48b8cee16b7c6ddcb71edbab696d90b5eed6eb586d54b4ded1ab3f6ce8b34ecbeb286c8cb1fec62b136c38b06ec0eafe6be4af3ebaaae76b88adaeb4eace6b2cac5eb02abd6ae0aa6ea4ea906a34a87e9d2a636950a50e926a3668cca31e8c2a1b68109ece7a69e6678c9d3e7429bf66e09a2e67e99c662c979e5da9736590952e53e94c64ec927e48a9136448900e3be8e2633c8bbe2aa8a762908a0e27689a625c895e20a87d61d8860e15e84a60ec82be07a811603880ae01e7f45f8c7d5df027b15e907a2de567845dcc75fdd6a7575d50744dcae7285c64715dc4270b5c286fadb8e6e05b746d1db026b55ac86acdaa66a85a9c699da2a6895a20686da0e68059ec675d992653590862ed87660c57ec5e9d76a5c956e05a6d68e592560456dd56a5575550542d4c652e54ac51dd4324ff53b84ded3364bc52b449dd23a47f51c0460d13e44c5124443d0d24255060406d00e3f44fc43efcf823d54f483d0cf3e3c24efc3afceb239b4e6038ace063704db435dcd323434cd8332ccb632a4c94321cc723174c48310cc2e3084c1c305cc022fb4be02f6cbce2f24bbc2edcba22e74b902e0cb762da4b5c2d5cb522d14b382c8cb1e2c64b0c2bfcaf22bb4ae82b4cace2b24ac42abcaaa2a74a982a2ca8629e4a6c297ca5228d4a28284ca0627e49ec277c9da27349b826cc9a6266498425dc97225b4960254c946250493c24dc92a2494920246c916244490423fc8fa22b488020cc8161ee476c1c7c6ea1ad4660184c5c615c451c133c48a10d43e00eec38e0d8433c0c1c2da0ad4288094c21e07c41c4065c1720514110036c0be0284084015c03a0074000bfec8900b16ff2048058affb2440ac1bfd5220560dff4 | 3 => 0xf00f2e27209b930f8b87813c010003dac27231b918f8b878142e1e1390cf8dc9c7c5c3c0b0f2b0967c625a4e3e2e1e05f007803c01892765e3e2e1e03f007231995938f8b878102ec9c03326b89c8c6e463e2e1e05700780256ce4b49c7c5c3c082b886786e3e2e1e0470059034f0dc9c7c5c3c076b888665e3e2e1e047007803178d0b89c7c5c3c08578bc685c4e3e2e1e04c2f0092d17138f8b8780e00fcb68e4c3e2e1e0407e5b3f261f170f0232ca7938b8780d9652cf8dc987c5c3c0911cb28c6e4c3e2e1e04e594947261f170f023803c01e00f007803c01008e593e37261f170f0270f804c987c0351cb29a8a7e4c3e2e1e0514f170f011449f0f8b8780d96504fc9c5c3c074b282765e2e1e03a593a1f170f01b2c9f0f8b8780dc01e00f004403f1f1b938f8b87812201ed1c9c7c5c3c086564e3e2e1e030807b5e3e37231f170f028dca7938f8b8780e52cbc7c5c3c0601432f1f170f01b1f1995938f8b87810d78f8dc8c7c5c3c083728c7c6e4e3e2e1e04f0f00b803c010f25a463e2e1e03880795b463e312d271f170f033802564b49c7c5c3c07e00f0f00a938040100fabe4e2e1e038807d5b463e37251f170f02f803c0129e4e2e1e02d5e3e37251f170f020a68f8b8780bc01e1e0170040029e4e3e2e1e0307c37271f170f01c000700780347c02a3e012815a3f211f170f020e0aa1e1b938f8781072550f0ccbc7c3c0839382a8786e4a2e1e049bc3c37271f170f020a61e19978f8b878106f0f0dc9c7c5c3c0829878665e3e2e1e0414c3c3727170f01ce6a11d1b938f87810508e8dc9c7c5c3c082b6825a4e3e2e1e047004ada21e1b8f8b87810d10f0d4bc7c5c3c085a38ab4746a5e3e1e0494a3a352d271f170f0278034818c688786e4e3e2e144635c3c332f1f170a3803c018786e4e2e1e0348b443c3727170f0221e19978b8780d230f0ccac9c5c3c08294746e4e2e1e03ad1cd5a3a37270f020a51d1b928f8b87810568e8ccbc5c3c074cab4746e4e2e1395a3a3727170f01ce2b91d1a978780f5c8e8d4bc5c3c07ae4c4746a5e2e139723a352d27170f02380346164a3135b2b271f170f01dae1b918f8b8780f0dc9c7c5c3c06372946e4e3e2e1e047004ac96938f8b8780fc01055a37251f170f01ead1b8b8780bc010021b938f8b8780dc016b6564e3e2e1e03f004c9ae1b918f8b87811c0146e4e3e2e1e03237170f010a09f19978f8b87811c012b25a4e3e2e1e039955a37251f170f022ad1b878088dc9c7c5c3c06e00f1700b802c7c02e00c3700a1b8044bc02012f00b8020043700b87805c01070041c01031f0081c01e00f007803c01003803c4125e01001c01e00f00400a3e010000e1e01038020e0083803c01e00f0878b87807c2163e017087802c81e00838024bc0207007803c3c02e00801c01e00f0040007 | 4 => 0x890d36188ca258f8082f4eca3860800dcca268a7851e2059e1b1472e8b89c04910f67194f00aa02ce1680b453e18ca43c3c025129e11a8f089443c21c3e1e0181469c5861114fe01811a0c41ecf0c39186c31c7c3700c3da04cac82100fc7c66328785902c61a80b2b2098c20a8092d20a9426f4b483250d2d2710e8c2003404a43c3c02a30d184146129e015752d20eba9787808d14a229631430496904d14a20f68143068c346150a3e119bd2d20e45a28c6538c2aea5133e3099f18946538c2a30b3e3518da2944d14e2a765e21d3869d944538c246e1132b27170918c2cac8232c6631b463128da29458c1c6e11346309a02d14e2316b88e463e2e1e040bc433937271f170f027803c0185e0145c4e442e271f170f0272c259b930f8b8781097124ccbc5c3c07e00b261 | _ => 0)) | 10 => (122,2,5,0,0,13,0,(fun | 0 => 0x5870148cb4f1b243c587024911169e364c58702480f8f1b263c58702480f52a23c6c98f161c0b511e364c78b0e04288f1b263c58702080f571e325498f161c0b8f19263c58701c80f571e364478b0e052b8f1b223c58702088f571f223c5870254a80e1b263c5870254478d931e2c3810ac3864a931e2c38131e324c78b0e0391561c364478b0e04ab8f1b223c587021406c98f161c07511b263c58701e324c78b0e032b8d911e2c380e9c364c78b0e03a80d931e2c380eac325498f161c0822ac364478b0e04270d931e2c380ea0364c78b0e03a88d931e2c380ead2a4c78b0e03ab8d911e2c380eb92a4478b0e03a70d931e2c380ea13c6c98f161c08509e364c78b0e042b4a931e2c380eae364478b0e03a78d931e2c380e5d444c78b0e03cb51921e2c380e921e2c380a20325c78b0e039a0e1b2634587020386c98f161c070e192e3c58701c6070d931e2c281044386c98b0e03a88d931e2c380f19263c5870195c6c88f161c074f1b263c58701fb87d7fe9a73a794bc5ae046ef76d7b2ed756a9b4a9a10ce66623297900c61e21b0697febd9ddbee496d9b475946c0d5c2abf5522a094c7a4551368213cc9c44d4a62b2d894dc9424351d68ccc5aa24d0f085d41be056fd97ce3d61e36ed7749b93dc32dd56cc356da2ecda64b314981cbca5ca2db1650ae455029394229d44c125312028c444020f0ffe7bb3c29d04e086ce34c19a4c665fd2e39628a9a51727092ac8ea43f2048f4c72c3591918bb456e281125888c3da1b00bd051020e0d104d81b006c000ffc8058bff99952ffd52583ff20560ffd52183ff99950ffd61543ff18550ffd60543ff61920ffe66483ff60520ffd61483ff18520ffd60483ffa2110ffd86443ff21910ffe66443ff61510ffd65443ff60910ffd62443ff54910ffd60443ff54110ffd20443ff99810ffd65043ff58810ffd52043ff99a00ffd65803ff58a00ffd52803ff58600ffc61803ff54600ffd21803ff84600bfc8099bbf20266efe66596ff20165f7e66956ffa2162efe6658bdf95562bfc8058bbf99952fee6688affa2160efe66582ff61560f7e55583bf58960fee22582ff20560efd61582ff61460f7e55182ff60860fee22182ff60460bfc86543bf99950bfc81542ffa2120bfd86482ff21920efe66483df95520bfc81483fb48520bfe88442ff61910bfc86443bf99910bfd85443df95510bfd82443fb88910ff920442ff61810efe66042ff61410f7e55042ff60810fee22042ff21a00efe66803df95600fee22802ff20600ff960803fe54200ff920803fe44200ff886803fe99a00ff965803fe58a00ff952803fe20600ff961803fe18600ff951803fe48600ffa118039f99a55eee6688bdb95622b7d851827f61c10afd86042df61410bdd83042fb60810efa66803de95600fea22803fc84600 | 1 => 0x25894d921e2c38105e7288b121e2c38125d7488c95223c587028b8f129e364c78b0e052e91192a4478b0e049796a2345898f161c0a2f2d4278d16263c58702e5a84f1a2c4c78b0e05171f2d4068b131e2c3816447cb5193161c08a32d446c90f161c09223e5a7c90f161c09a32d4a84f1b243c58702e5a84f1b243c58702488f96a3243c58702480f8f1b263c58702480f51931e2c3810407a88f1b263c5870294478d931e2c38103d5a5498f161c0856a54478c95263c58702c7abc88f161c0756a54478d911e2c3814ba3c64a911e2c38123d4a88e1b263c5870287ab8e192a4c78b0e05111eae386c88f161c0a511e364c78b0e042b531e325498f161c0a56a63c6c88f161c095d1e325488f161c09511b263c58701d5a88c95263c5870255a88d911e2c3810ba325488f161c08509e364c78b0e04284f1b263c5870215a78c95263c58702592b4f1b223c5870253c6c98f161c072e21364c78b0e0417109b263c5870225888b131e2c38102c4c84c16263c587028ba8898f161c072f2c4c8c90f161c092e24464878b0e0417490f161c069626426c90f161c099d16243c58701e5a8c90f161c072e3c4c88d931e2c38145c4888d931e2c38123d58991192a4c78b0e05979119263c587020bab131b223c5870255c88d911e2c3810264278d931e2c38125c4a78d931e2c3812ac4064a931e2c381322324c78b0e03915620364478b0e04ab911b223c5870204270d931e2c38102d4460b131e2c38125e5c5898f161c08169e305898f161c09223e5c6c90f161c0996a5446c90f161c09232d446c90f161c0996a3243c58701d243c | _ => 0)) | 11 => (15,1,5,0,0,10,0,(fun _ => 0x89238a180c59240a247143024b2489038a181070a20714301c92069238a181040d24714301cb1851238a18108963481c50c081c69238a180e38d24714301c69238a180c4491c50c061238a180a5c81c50c061a48e286035252bc44f9b7cc7ab4929ec6393c3a8a414801ff99bfeb2ffd62ffaa5ff583fe307fd50ffa41ff443fe087fe00dfccddf957f7117fa00)) | 12 => (1,0,5,0,0,0,0,(fun _ => 0x8310405ff)) | _ => emptyPacking),(fun | 8 => (lookupWord 6 23 3 9 4 1 (fun _ => 0x1b232f4510a4c15da0295930026047000009200bba8c00004cc018a05)) | 9 => (lookupWord 115 433 6 13 8 1 (fun _ => 0x7e9ec2bd700e454d70df15cd1709d615e000d2a8000001c5d800bf2f11b90f4a3b98bcbeca10006018001daf0000000000000e333cdc000e5853c514afa2f113540d93c144bae01e9d800020ba185308d9ea209a5d5d9f8c987b280000980e6b5658ddda0830a7e4cce3c0913d26550a41a60570000000001221fb2bd7c000542fa542f225e625dea0002540000000555c0003078dcfa9b98e000000120c418a14000000000074de078002c64000154f1a0001c5c8b980028503ad000658976c000add64f0000000ee5173a4dc618a6280000007453de8002c841b252252f7ec008a00006ec89276c0005b1180e000d6770b29a84963270003384e3d000756c00000070c8ae176f99b2c4c967667ac8000695ada503894a6afffa60000003224000b1d94c000035d88b00044ea475c27b30a02279b8b131b0000e9fe1a00020461493a6000000368116a54800016b4d083e667058130c9c0dd181d1e3bc00010fb6d1470d006c2c2ce60e943394f2ac00085804340000004bd00035733aac9b1878001c515d8800078956eaa21b348b4000ae929a875200000078bdf7dc2200000014fc000aac8000e25c7929fb30c000265c53b0c40009bfee292c88e8572a8336d253fe63f3f812aad3f036198a75d5a10e9466cd303e7292b8e24d5364b7916c1cf934a24534c136221c4100015048f856bf82d153e9842b3b7ab334b60000007a47f87295215497842c6b5651fdb6876c13000000000024f000127883a46cfa7511a982b7544178d227ceaef866aed761a846aef19e50024c00299b4af0864baa625d569d432e78002c04000caa89c7d385090096ed682e00049de216ae862600006200ee23f125ad86da0549da30296820e1c420758c18c000955e915d6627234088d4c1bc3900002ab672db313d62b38fa000d24390df80823c23dd7af70000f1b8001924c3cfb30af9b56087d996a881a2a9905b7238001a7bb44000090743004c00081cc016006dcd0800470030023c7000d800151440c06610021810de09410402e0060432990810401070c61c81ce50418a0040ca0061420c200100214058000200000000732a002081043085102045055)) | 10 => (lookupWord 222 848 8 14 9 1 (fun | 0 => 0x1b568c10b8c2417e5e7540b50c45b2a0c901ecf0b42417812675340ca09d26073d0c813107c0008351457b0a92c6b0ec000b5b8a7100006630002f2cc2cc000a10ed4fc61a899e183e51b90e0070000822b979cd20002e8860c704200000000002a460000000000000084d20410000000000000000030ab90b7946591ea6ff3bed540001b50e0d000063d800000000d5154c49585b6344a32e127000074b0000000000000070f669600018643e0b432145a6282c4cd227a2d566c24f81500f8390be268215220000b32494800000003a50a212bf7f450001a3798cc0000003192d07404b32c64280000000000390760d4811345d5650000e3ee21c0006c84000d6391026c95f1c000398b401bc1b00000810002b28000233213e800013780003c392a300021698e28e60b6044000c8c00049a8ca3000388be96dc121cd746bd1b8a6e0d34a66731b58cac044cee20152bd28210412d8000632052589858fc0000000e2ee8141260000c2a17367ca88770000000839bd766cfbb0ab2e0d30b5cdb7de248c1c81abf1d38f4494e3c896ab8cb52861cef10f4bc15eee02efb0001b160000000000058a6a4b4dab588f72000000021e8000c910924000000045f3a1f4068a6bb216337520c0006448000dcc72240003620d11796f54e2b8304f951c647c295592e92e9819b19e39505d8e3e15c42094d8257f6f5000010fba083082ce52f00002a53000033b00000000000000202cc034390188d5e38743027741aca5514000000072d3af12bccd0d000000045854e2000361d0002048d21aa98a3ab0a1000302bd51c000000054a00000001c784bd035b686c47b856d47643f41550d3118bb8bcbdacc7136c334607908ea2e5e3fde314f1e3fbc5ab9540000003627b8e40000000a8d15c88705c9800000030f41416b12f14c000f400515bbf0d7da03070c20340002e20000b879a5ac0138336c53afa2df00000000000012800075eeb7fcb080000003cc3dcaf3110000000000000064d40000002450b504120c23df2ff02278d080c000938265d0001c763a41d5590c138773dc00063fcc7ea914f174ab802738eb707d423a9161f50180000d0b227727db46ed09000040a00000008c001411005403034f0000240b000f1611010003030d030704070201081117001c121d300209041d0901030326001404010b0100021311000000001b1c0c020b02050000030c0500065e0701070715010f020020012d0100040006001001010c021d060000010c3a270c020e032c0106070600060800090a0015070600020023000108030603020a0200000200030600020a020f020006050000030201010e0000001800020b0a00020301150001030203000305000201010a050a000000070214013300000e050000000700010601000609000902051300020501050002 | 1 => 0x8d3cc05a1d400075a33274c2fefe94b41602958000000253c00000000000cb5d29573fd9dd7056310ce3c48c00071c88ae50800002c3569321a400024a40009c0dc68ddd28b70000000b560000b27990369c118744b213a00027840000000113400081b2ce80000052c19660e3941ef25de820400004d7d1fe4aa0003d910127944b9eb0cc49ffcb0f4fe95623161777bfd64fb8b80908636b799c118585e180000000000bcc2e4c000000079904790002c91539c00045b0000c4ec04fc33e4a4859ce873e05e492486933a922b787b0d585b2348ec61710f8441ae8a258dcd1c110000f8f10cd8039975d2ebec88816d57b948000f3c2c2cf610c54595d0ddda24c36b300cf56c3e57e6c0ae4220f0000000214ec8880000001171c29a939183c0003a3327214638596531b388a11cac71180a715c2497522b0a9c4d818030e40d0ca16373337f4fb69958bf1934f8ed9b3ec41cb694be3730f90cba42e2928c84e058000bbd2634211de75003f58fac6c0c200000000000000c3a5f85410167eb2f00ed0001a79000217ab9a115b008c2ca0000377d19ee58489718375749520000000000109ad3aeec5f0644019468c78f2b4000000346dea5c000f624000000348c58e2e5cf99fa29000000000000000000000dbdc720b0eaef813640001abd0610000e9f00034b2e0a400018d546fd1c6254da393460000ef9813952a718f8e1297cf570000000000147b0095164287000029b65193a69b18396727b227f0f3b9da3090003c9c900bc245cf490c7a67681b5d133a90bf5455c90f93f8c7d5089cc07cfd330a2726ca6273bb8be79f318204434893d4cf40a904c38000213195ac0affb1d911425844c4dee678430568f517ee3bcccd751a3f6d901c02240309b6c910dc451e42b993fc1ad59f4f4d0e4199f1f944cd32393a77e55fd151ec69a3624df542f52479 | _ => 0)) | 11 => (lookupWord 66 250 6 12 7 1 (fun _ => 0x9d10639e314c81d5a974a611c44eb52a240f82a26230f2d8d6a5326654bc3a491005a0b00001baf6155d7273e000801fe1160352fd430400099b85e36b245a923f92779b6f8db8fe32d0c000b02000000e3d000939000000000000000000def0007f786d7c5d570be000d1f938a2b51171a0310008670000000000005df00089cf997591a70000006da296597c6a000a0700000047000000085b0000004f38250000000003ce210a98212b0e576e16d41db316f56c25d2240780b47d369f618335eecf541755c6db99f14f586270995f82c3a034a7d5000f2200038e2835ee42f80a40d6d72933c02653b18493900000000000640436693d00003580002c10000d9c9513341c81df19e032f45c3000048e130000005370008426f03d1c71000e4e000000b1eae0eba089000a4f815e5c017034e7996e3218b5000dbc000868ec900049a829220036556173fbbb47650dc2a08000623e85e4db4673c2b8bb2e2ee63a4c1bdab700f328a270edb3bcd83f2a3ff445518940052785c801019f1c008d0406811aa0050051120cc0803030000ce0c018a0003811c00c53460005c534425614500314c040)) | 12 => (lookupWord 7 41 4 9 4 1 (fun _ => 0x2539a000052d900043803340081900000000288000005000dcd00039652000000000665091001587b833b200d031000)) | _ => fun _ => none))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem geom255 : graphValid g255 (boundsBefore known254) = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem cut7_0 : rowCut g255 7 0 10 8 0 8 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem cut8_0 : rowCut g255 8 0 24 8 0 8 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem cut8_1 : rowCut g255 8 24 24 8 0 8 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem cut8_2 : rowCut g255 8 48 24 8 0 8 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem cut8_3 : rowCut g255 8 72 8 8 0 8 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem cut8_4 : rowCut g255 8 80 24 9 0 9 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem cut8_5 : rowCut g255 8 104 24 9 0 9 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem cut8_6 : rowCut g255 8 128 24 9 0 9 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem cut8_7 : rowCut g255 8 152 24 9 0 9 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem cut8_8 : rowCut g255 8 176 24 9 0 9 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem cut8_9 : rowCut g255 8 200 13 9 0 9 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem cut9_0 : rowCut g255 9 0 24 8 0 8 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem cut9_1 : rowCut g255 9 24 18 8 0 8 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem cut9_2 : rowCut g255 9 42 24 9 0 9 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem cut9_3 : rowCut g255 9 66 24 9 0 9 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem cut9_4 : rowCut g255 9 90 24 9 0 9 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem cut9_5 : rowCut g255 9 114 24 9 0 9 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem cut9_6 : rowCut g255 9 138 24 9 0 9 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem cut9_7 : rowCut g255 9 162 24 9 0 9 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem cut9_8 : rowCut g255 9 186 24 9 0 9 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem cut9_9 : rowCut g255 9 210 24 9 0 9 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem cut9_10 : rowCut g255 9 234 24 9 0 9 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem cut9_11 : rowCut g255 9 258 24 9 0 9 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem cut9_12 : rowCut g255 9 282 22 9 0 9 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem cut9_13 : rowCut g255 9 304 24 10 0 10 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem cut9_14 : rowCut g255 9 328 24 10 0 10 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem cut9_15 : rowCut g255 9 352 24 10 0 10 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem cut9_16 : rowCut g255 9 376 24 10 0 10 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem cut9_17 : rowCut g255 9 400 4 10 0 10 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem cut10_0 : rowCut g255 10 0 13 8 0 8 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem cut10_1 : rowCut g255 10 13 24 9 0 9 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem cut10_2 : rowCut g255 10 37 24 9 0 9 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem cut10_3 : rowCut g255 10 61 21 9 0 9 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem cut10_4 : rowCut g255 10 82 24 10 0 10 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem cut10_5 : rowCut g255 10 106 16 10 0 10 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem cut11_0 : rowCut g255 11 0 4 8 0 8 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem cut11_1 : rowCut g255 11 4 11 9 0 9 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem cut12_0 : rowCut g255 12 0 1 8 0 8 = true := by decide +kernel

-- Compose separately checked block lemmas.

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem table255 : checkedTables g255 12 := by
  intro k hk
  interval_cases k
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact cutParts_ok g255 7 [(10,8)] 0
      ⟨⟨by decide +kernel, cut7_0⟩, True.intro⟩
  · exact cutParts_ok g255 8 [(24,8),(24,8),(24,8),(8,8),(24,9),(24,9),(24,9),(24,9),(24,9),(13,9)] 0
      ⟨⟨by decide +kernel, cut8_0⟩, ⟨by decide +kernel, cut8_1⟩,
      ⟨by decide +kernel, cut8_2⟩, ⟨by decide +kernel, cut8_3⟩,
      ⟨by decide +kernel, cut8_4⟩, ⟨by decide +kernel, cut8_5⟩,
      ⟨by decide +kernel, cut8_6⟩, ⟨by decide +kernel, cut8_7⟩,
      ⟨by decide +kernel, cut8_8⟩, ⟨by decide +kernel, cut8_9⟩, True.intro⟩
  · exact cutParts_ok g255 9 [(24,8),(18,8),(24,9),(24,9),(24,9),(24,9),(24,9),(24,9),(24,9),(24,9),(24,9),(24,9),(22,9),(24,10),(24,10),(24,10),(24,10),(4,10)] 0
      ⟨⟨by decide +kernel, cut9_0⟩, ⟨by decide +kernel, cut9_1⟩,
      ⟨by decide +kernel, cut9_2⟩, ⟨by decide +kernel, cut9_3⟩,
      ⟨by decide +kernel, cut9_4⟩, ⟨by decide +kernel, cut9_5⟩,
      ⟨by decide +kernel, cut9_6⟩, ⟨by decide +kernel, cut9_7⟩,
      ⟨by decide +kernel, cut9_8⟩, ⟨by decide +kernel, cut9_9⟩,
      ⟨by decide +kernel, cut9_10⟩, ⟨by decide +kernel, cut9_11⟩,
      ⟨by decide +kernel, cut9_12⟩, ⟨by decide +kernel, cut9_13⟩,
      ⟨by decide +kernel, cut9_14⟩, ⟨by decide +kernel, cut9_15⟩,
      ⟨by decide +kernel, cut9_16⟩, ⟨by decide +kernel, cut9_17⟩, True.intro⟩
  · exact cutParts_ok g255 10 [(13,8),(24,9),(24,9),(21,9),(24,10),(16,10)] 0
      ⟨⟨by decide +kernel, cut10_0⟩, ⟨by decide +kernel, cut10_1⟩,
      ⟨by decide +kernel, cut10_2⟩, ⟨by decide +kernel, cut10_3⟩,
      ⟨by decide +kernel, cut10_4⟩, ⟨by decide +kernel, cut10_5⟩, True.intro⟩
  · exact cutParts_ok g255 11 [(4,8),(11,9)] 0
      ⟨⟨by decide +kernel, cut11_0⟩, ⟨by decide +kernel, cut11_1⟩, True.intro⟩
  · exact cutParts_ok g255 12 [(1,8)] 0
      ⟨⟨by decide +kernel, cut12_0⟩, True.intro⟩

def edgeEight (x : Fin 8 → Bool) : Bool := (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 1 && x 2) || (x 1 && x 4) || (x 2 && x 5) || (x 3 && x 6) || (x 4 && x 6) || (x 5 && x 7) || (x 6 && x 7)
def sampleEight (r : Row) (j : Fin 8) := bit r ((vars 255).getD j.val zero)
theorem rowEight : ∀ r : Row, bit r (graphGoal 255) = edgeEight (sampleEight r) := by decide +kernel
theorem inputsEight : List.ofFn (fun j : Fin 8 => (vars 255).getD j.val zero) = vars 255 := rfl
theorem sampledEight (r : Row) : List.ofFn (sampleEight r) = (vars 255).map (bit r) := by
  rw [← inputsEight, List.map_ofFn]
  rfl
theorem exactLower (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : PEqualNP.MetaComplexity.circuitFun 8 C = edgeEight) : 13 ≤ C.size := by
  by_contra! short
  have goalEq : (execute C.gates (vars 255)).getD C.output zero = graphGoal 255 := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let r : Row := ⟨j,hj⟩
    have sampleEval : bit r ((execute C.gates (vars 255)).getD C.output zero) =
        (C.wires (List.ofFn (sampleEight r))).getD C.output false := by
      rw [←b_read,execute_bits _ _ _ (fun g hg => (legal g hg).1),sampledEight]
      rfl
    exact sampleEval.trans ((congrFun computes (sampleEight r)).trans (rowEight r).symm)
  have hp : proper (graphGoal 255) := by unfold proper; decide +kernel
  have out := get_rep (execute C.gates (vars 255)) C.output
  rw [goalEq] at out
  obtain ⟨k,t,S,hk,run,sub⟩ := extract C.gates (vars 255) legal hp (out.resolve_right (fun h => h hp))
  have mem : ∀ a ∈ vars 255, Essential (graphGoal 255) (vars 255) a := by
    intro a ha
    apply essential_ok (xs:=graphPairs 255 1394671617) (by decide +kernel) a
    exact List.mem_toFinset.mpr (show a ∈ vars 255 from ha)
  have eq : (vars 255).toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun ha => ?_,sub a⟩
    obtain ⟨r,s,diff,isolated⟩ := mem a ha
    exact raw_required run (vars 255) a sub r s diff isolated
  have impossible : Impossible (graphGoal 255) 12 (vars 255).toFinset :=
    root_index (g:=g255) (before_sound known254 valid254) geom255 table255
      (k:=12) (i:=0) (ws:=vars 255) (by decide) (by decide +kernel)
  change  C.gates.length < 13 at short
  exact impossible k t (by omega) (eq.symm ▸ run)
end HCert

end PartH

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
open Lib.Helpers.PermInputs Twin TriangleProof

private theorem Hbound : HLower := by
  intro y hy s hs
  let π : Fin 10 → Fin 8 := ![0,0,4,3,7,6,0,1,2,5]
  have hr := relabel_size π _ s hs
  have e : (fun x : Fin 8 → Bool => OOState.ff F y (other y) (x ∘ π)) =
      (fun x : Fin 8 → Bool => (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 1 && x 2) ||
        (x 1 && x 4) || (x 2 && x 5) || (x 3 && x 6) || (x 4 && x 6) || (x 5 && x 7) || (x 6 && x 7)) := by
    funext x
    rcases pairCases hy with ⟨rfl,_⟩|⟨rfl,_⟩ <;> revert x <;> decide +kernel
  rw [e] at hr
  obtain ⟨C,ok,sz,ev⟩ := hr
  exact (HCert.exactLower C ok (funext ev)).trans sz

private theorem Tbound (reject : SignedCore.search 8 SignedCore.sample = false) : TLower := by
  intro y hy C ok ev
  have hy' : y = 0 ∨ y = 1 := by simpa [marked] using hy
  exact TrueBranch.binary_lower reject y hy' C ok ev

private def coreEligible (xs : List SignedCore.W) : Bool :=
  decide (xs.length ≤ 9) && (SignedCore.cuts xs == -1)

private theorem coreFilterAny {α : Type} (xs : List α) (p f : α → Bool) :
    (xs.filter p).any f = xs.any (fun x => p x && f x) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hx : p x <;> simp [List.filter_cons, List.any_cons, hx, ih]

private theorem corePrune : SignedCore.sample.sublists.filter coreEligible = [SignedCore.sample] :=
  by decide +kernel

private abbrev RootPair := SignedCore.W × SignedCore.W × List SignedCore.W
private def coreRoot (p : RootPair) : Bool :=
  SignedCore.dispatch 3 (SignedCore.optimized 7) p.1 p.2.1 p.2.2
private def corePairs := SignedCore.pairs SignedCore.sample

private def coreParts (xs : List RootPair) : Nat → Prop
  | 0 => xs = []
  | k+1 => (xs.take 1).any coreRoot = false ∧ coreParts (xs.drop 1) k

private theorem coreParts_ok (xs : List RootPair) (k : Nat) (h : coreParts xs k) :
    xs.any coreRoot = false := by
  induction k generalizing xs with
  | zero =>
    change xs = [] at h
    cases h
    rfl
  | succ k ih =>
    change (xs.take 1).any coreRoot = false ∧ coreParts (xs.drop 1) k at h
    calc
      xs.any coreRoot = ((xs.take 1 ++ xs.drop 1).any coreRoot) :=
        congrArg (fun ys => ys.any coreRoot) (List.take_append_drop 1 xs).symm
      _ = false := by simp only [List.any_append, h.1, ih _ h.2, Bool.false_or]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem corePair0 : ((corePairs.drop 0).take 1).any coreRoot = false := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem corePair1 : ((corePairs.drop 1).take 1).any coreRoot = false := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem corePair2 : ((corePairs.drop 2).take 1).any coreRoot = false := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem corePair3 : ((corePairs.drop 3).take 1).any coreRoot = false := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem corePair4 : ((corePairs.drop 4).take 1).any coreRoot = false := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem corePair5 : ((corePairs.drop 5).take 1).any coreRoot = false := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem corePair6 : ((corePairs.drop 6).take 1).any coreRoot = false := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem corePair7 : ((corePairs.drop 7).take 1).any coreRoot = false := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem corePair8 : ((corePairs.drop 8).take 1).any coreRoot = false := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem corePair9 : ((corePairs.drop 9).take 1).any coreRoot = false := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem corePair10 : ((corePairs.drop 10).take 1).any coreRoot = false := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem corePair11 : ((corePairs.drop 11).take 1).any coreRoot = false := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem corePair12 : ((corePairs.drop 12).take 1).any coreRoot = false := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem corePair13 : ((corePairs.drop 13).take 1).any coreRoot = false := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem corePair14 : ((corePairs.drop 14).take 1).any coreRoot = false := by decide +kernel

private theorem coreReject : SignedCore.search 8 SignedCore.sample = false := by
  have children : corePairs.any coreRoot = false :=
    coreParts_ok corePairs 15 ⟨corePair0, corePair1, corePair2, corePair3, corePair4, corePair5,
      corePair6, corePair7, corePair8, corePair9, corePair10, corePair11, corePair12,
      corePair13, corePair14, rfl⟩
  have notGoal : (SignedCore.sample == [SignedCore.goal] ||
      SignedCore.sample == [~~~SignedCore.goal]) = false := by decide +kernel
  change SignedCore.sample.sublists.any
    (fun ws => coreEligible ws && SignedCore.optimized 8 (9 - ws.length) ws) = false
  rw [← coreFilterAny _ coreEligible, corePrune]
  simp only [List.any_cons, List.any_nil, Bool.or_false]
  change ((SignedCore.sample == [SignedCore.goal] || SignedCore.sample == [~~~SignedCore.goal]) ||
    corePairs.any coreRoot) = false
  simp only [notGoal, children, Bool.false_or]

end PEqualNP.Outside.L_meta_136364

theorem PEqualNP.Outside.L_meta_136364 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 10 (fun x : Fin 10 → Bool => (x 0 && x 1) || (x 0 && x 9) || (x 1 && x 9) || (x 2 && x 5) || (x 2 && x 7) || (x 3 && x 5) || (x 3 && x 6) || (x 4 && x 5) || (x 4 && x 9) || (x 6 && x 7) || (x 6 && x 8) || (x 7 && x 8) || (x 8 && x 9)) t → 17 ≤ t := by
  exact PEqualNP.Outside.L_meta_136364.TriangleProof.lower
    PEqualNP.Outside.L_meta_136364.Hbound
    (PEqualNP.Outside.L_meta_136364.Tbound PEqualNP.Outside.L_meta_136364.coreReject)
