import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_70609__k7

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers
open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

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


abbrev Stat := Sum Bool ℕ

abbrev Stat.const (c : Bool) : Stat := Sum.inl c

abbrev Stat.wire (j : ℕ) : Stat := Sum.inr j

def Stat.val (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def Stat.Valid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const true)
  | Sum.inl c :: _ => (none, Stat.const (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Stat.wire m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const true)
  | [Sum.inl c] => (none, Stat.const c)
  | [Sum.inr j] => (none, Stat.wire j)
  | [Sum.inl c, Sum.inl d] => (none, Stat.const (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Stat.wire j else Stat.const false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Stat.wire j else Stat.const false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Stat.wire m)
  | _ => (none, Stat.const false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const false)
  | [Sum.inl c] => (none, Stat.const c)
  | [Sum.inr j] => (none, Stat.wire j)
  | [Sum.inl c, Sum.inl d] => (none, Stat.const (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Stat.const true else Stat.wire j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Stat.const true else Stat.wire j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Stat.wire m)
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
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem Stat.val_append (w t : List Bool) : ∀ s : Stat, s.Valid w.length →
    s.val (w ++ t) = s.val w
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj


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
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | inr j =>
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

def fn (x : Fin 4 → Bool) : Bool := (887 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)


def rows : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]


def F : List (List ℕ) := enc2 4 4 (rowFun 4 fn) rows

def c_Kw_0 : List Nat := [
36116792321511425,
36204796222388230,
36292800123265035,
36363203243933712,
36416005584453632,
36504009485369367,
36538970414252060,
36592013386186752,
36029080486805504,
36028797018963968,
36028797018963968,
36028797165764642,
36028797169958912,
36028797018963968,
36029123591667712,
36028797018963968,
36028797018963968,
36750420407746560,
36820823528439850,
36890814336563246,
36961629769928704,
37014432110346240,
37084834987888697,
36029347039146045,
36028797291593728,
37207473483939906,
36028797304176640,
37260250042214400,
36029406904320000,
36028797018963968,
36029424084336640,
36029432674123776,
37383395663151179,
36028797019123712,
36028797018963968,
37453764424267776,
36028797018964050,
36028797367091200,
36028797018963968,
37542455515545600,
37612094136434775,
37700862537293915,
37736063698993152,
36029665021991010,
37859269558665216,
37947273459748969,
38017676580450304,
36029802528086130,
36028797513891840,
36028797018963968,
38122267158249472,
36028797018963968,
36029827811115008,
36028797018963968,
36028797018963968,
38175043716630528,
36028797018963968,
36028797018963968,
38210228088471675,
38264086978363517,
36028797018963968,
36028797018963968,
38316889843171328,
38404893744308355,
36028797019242496,
36028797018963968,
36028797018963968,
36028797018963968,
38510498425360521,
38545699394027520,
38633703886588048,
38685217740816533,
38721707153817600,
36030137049077914,
38808362414303232,
38878731833770143,
38950517929744384,
39038521830621351,
36028797018964140,
39108924225710080,
36028797019324416,
39160206877261824,
36028797769744384,
36028797018963968,
36030351797125300,
36028797782327296,
36028797786521600,
36028797018963968,
36030395522744504,
36028797018964155,
36030411926667264,
36028797019351040,
39406497540993024,
36028797019361473,
36028797018963968,
36028797018963968,
39459273297625088,
36030507246823620,
36028797018963968,
36030515005882368,
36028797018963968,
36028797018963968,
36028797018963968,
36030523595816960,
39617602972440778,
36028797887606989,
36028797900196048,
36028797912785107,
36028797921177600,
36028797018963968,
36028797929570304,
36028797019410432,
36028797018963968,
36028797937516544,
36028797941710848,
36028797019416576,
36028797018963968,
36028797018964190,
36028797018964191,
39969446692913152,
40039816389660897,
40129770201493733,
36028798005104640,
40215737298020588,
36030859605704704,
40340979563598065,
36028797018964214,
36028797018963968]

def c_Kw_1 : List Nat := [
36028797019469824,
36030927322742784,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018964217,
40444435716624384,
36028797018963968,
40462027902156800,
36028798080122880,
36028797018963968,
36028797018963968,
40497212274245632,
40567582096883967,
40585173204467712,
36031048676540676,
40710595947280384,
36028798143584256,
36031116301304077,
40831463809646863,
40921805309384978,
40954609111400727,
40972201297444864,
36028797018963968,
36031219380518912,
36028797018963968,
36028798205952000,
36028797018963968,
36028797018963968,
36028797019545600,
36028797018964253,
41060162227666944,
36028797018963968,
36031272123891712,
36028797018963968,
36028797018963968,
36028797018964257,
36028797018964258,
36028797018963968,
36028797018963968,
36028797018963968,
41185817011421184,
36028798256885760,
36031366659918120,
41361824813768704,
41432227934470144,
41464782506688820,
36028798323392822,
36028797018963968,
36028797019605304,
36028798335975424,
36028798340169728,
36028797018963968,
36028798344364032,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797019613184,
36028797018963968,
36028797018963968,
36028797018963968,
41623112181088256,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797019617280,
36028797018963968,
36028798361141248,
36028797018963968,
36028797018963968,
36031581513191745,
41746257483399168,
36028797019631616,
36031624483846144,
36031648877926730,
41925048381997389,
41995452899393872,
42065856020783104,
42118656918470656,
36028797019677019,
36028797018964317,
42224261573640542,
36028797019686912,
36031847930527744,
36028797018963968,
36028797018963968,
36028797018963968,
36028798512136192,
42326799623596032,
36028797018964327,
36028798533844992,
36031915165962240,
36028797018963968,
42432352739131392,
36028797018964333,
42485129298014208,
36028797018963968,
36028797018963968,
36028797018963968,
42523474765283328,
42555498041442674,
36028797019728244,
36032037002131830,
42717084886499328,
36028798621968384,
36032105755179008,
36032140131703170,
42945893389580678,
42977710506508682,
42995302692552704,
43033897268674560,
36032224402866176,
36032243260456960,
36028798705074176,
36028797019789312,
36028797018963968,
36028797018964372,
43171224552997269,
43206408925086103,
43259185484059033,
36028798747017216]

def c_Kw_2 : List Nat := [
36028797018963968,
43315509684338688,
36028797019813888,
36028797018964384,
43364738599485440,
36028797018963968,
36028797018963968,
43399924724793344,
43456317653778432,
43544321555513767,
43614724676214784,
36032535461726640,
43755530917617664,
36028798873749944,
43896337159020987,
36032672967821760,
44001939947520000,
36032696849268736,
36028798932498432,
36028797018963968,
36028797018964425,
36028797018963968,
36028797018963968,
44103610414288896,
44138794785440204,
36032776096448512,
44191571343572992,
44265953541751249,
36028797019924480,
36028797018963968,
36032844849479680,
44367495187923416,
44385085390061568,
36028797018963968,
36028797018963968,
44402677576105984,
36032922197619165,
44529963227875328,
36032954547306496,
36032982356535296,
36028799065784320,
36028799079371241,
44701744739868672,
44758775386603520,
44807299944908800,
36028797018964468,
36033111267475456,
36028797018963968,
36028799133923328,
36028797018963968,
44930443157438969,
36028797018963968,
36028797020004859,
45022784954302973,
36028797018963968,
36028799166447616,
36028799180083713,
36028797018964484,
36028797018963968,
45145990386155520,
36033263784952327,
36028799204196352,
36028797018963968,
36028797018963968,
36028797018963968,
36028799213654016,
45304399571976716,
36028797020047888,
36028797020051986,
36033366864166912,
36028797018963968,
36028797020055552,
36033412063083030,
36028797018963968,
36028797018964506,
36028799279693824,
45528577482948608,
36028797018963968,
36028799288082432,
45563761855037440,
36028797018963968,
36028797020076032,
36033469943382016,
36028797018963968,
36028797018963968,
36028797020080128,
36033487123251200,
36028797018963968,
36028797018963968,
45674013665525760,
45726815993463333,
45774868088703528,
36028799356330539,
36033618322225710,
45973229219713024,
46061233120590390,
46131636240122427,
46219640142168639,
46307644043045444,
36033850363761225,
46390594599124992,
46483651844799054,
46571655745675859,
36033979275725400,
36028797018963968,
36034002520566364,
46765261777470047,
46853268228481635,
46941272129358440,
36028797018964589,
46971136738590720,
47023915915245568,
36028797020248690,
36028797018963968,
47099676519825408,
47187683051813494,
36028797018964603,
36028797018963968,
36028799696235132,
36034297257263104,
36028797018963968,
36028799707512832,
47398892413917826,
36034363296580231,
36034400388141705,
47534086693349376,
36034423426121728,
36028797018963968]

def c_Kw_3 : List Nat := [
47569271064100864,
36028797018963968,
36028797020309504,
36028797018964626,
36028797018963968,
36028797020316307,
36028797018963968,
36028797018963968,
36028797018963968,
36034486328098816,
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
36028797018964631,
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

def c_Kw : List Nat := c_Kw_0 ++ c_Kw_1 ++ c_Kw_2 ++ c_Kw_3

noncomputable def c_K : List Nat := unpack 11 c_Kw

def c_P_0 : List Nat := [
63811411452484247,
45295749519444496,
38883548078304797,
45818163442233910,
63776286477232238,
45951290481304001,
50809598567825182,
42111615411171876,
47714593573724948,
45668725046642216,
70849428327832217,
47692418183909937,
36034752642389947,
52536007970380439,
47802520169660416,
45383788330484652,
63759785943462558,
47710012517448212,
36036925916759592,
52711972670620312,
47890558409293824,
45524525818839990,
63759785943485091,
47710012555207196,
36037011837087272,
52905529687753368,
47978562289188864,
45612486749062083,
63759785943509672,
47710012618132001,
69941724210861608,
69001409887262720,
46150207686636084,
47976643021638321,
41716941388597569,
69934774956874413,
70849432393172992,
47731322975507100,
62211832132462755,
45966889855552010,
43580777246615326,
46966078505318976,
43510837982491045,
36085164199442914,
48066049194897572,
53081475045407401,
47735660902996631,
43651938425041059,
45224702818728619,
68086612576282785,
46165583670893116,
43475649365098927,
36082941399222897,
43405434166403236,
48050144222718108,
47700742869354375,
38902039586334651,
48065574510365343,
62211831037778601,
45966889855552010,
43580777246615326,
47054039443929664,
38913941967933865,
47326582333088241,
48097098549502373,
47771111613532039,
38902039586333365,
45972104371079839,
48189955776841554,
46147991487705652,
48119552656138929,
48045645259244202,
48050147050218151,
44520764658245643,
57214058901805215,
47344191701588609,
48114690743937447,
45844200326955119,
69934832222460592,
48097039327005230,
36034726969048967,
47779787375917742,
47979287626900149,
47135335982123637,
48155253514945197,
36032501920405515,
48184407652922014,
37987434995464882,
39522548933010042,
51704822810764174,
41107459531836043,
37915198653056407,
36032501928796162,
48184407652928159,
37987434924147378,
39117799725277818,
51722492310424447,
40949155648211595,
37950228397942150,
36032501937186818,
48184407652928159,
37987434957710002,
39311382528991866,
51722492310424455,
41019524396583563,
37950288527484302,
36029761722888194,
46653440885775024,
42560696500805999,
46851215221041759,
43616495317561721,
48184407650992816,
69934834903255730,
48238747527225978,
47135413304142451,
36208406672157363,
42666375974605434,
42491110558964276,
47700493710918063,
52905530306697147,
45090184240528047,
57161208146824386,
37701028088105115,
37950061044554876,
42526300862372303,
47700510894981551,
52975907640809403,
45160552984705711]

def c_P_1 : List Nat := [
57196426895439046,
37824173390420129,
37950121190884478,
42561493824395733,
47700536668979631,
52676780348512187,
44826301449861807,
57214061968194743,
37982503064821930,
37914971107208321,
42596686786423235,
47700536668979631,
52817552196605883,
44984631124261551,
57214062001771711,
38000095250866346,
37914971140770945,
60382395467262410,
46146477249151789,
40537371289192702,
48360999191317061,
45774875949404735,
41645782349277509,
36119535006911058,
37089383656018234,
38011458811195767,
47698346315351423,
53081478977087419,
44544826473151151,
51634351092292783,
44403615663431882,
48063272561152107,
48138047846707882,
47309110508519854,
43475816810811811,
47379444809943684,
38917517665647019,
52659180612673536,
38889031081466521,
38865383067684020,
36030207535482883,
47735721042989724,
57211194205040803,
36082958628878817,
47780377985366722,
38902039649262506,
44501050268678287,
48466498998487199,
52536005605269929,
38563474759875238,
38830091467615407,
56213116098513409,
42702145406398840,
37632856013109337,
42626667214201203,
49898656523233286,
46553951713101650,
46219829120776767,
36196584472586841,
48524420507779654,
37049663796958019,
37034755900547072,
51645143959615489,
69934832222989070,
46936873259727535,
56213116538589561,
48138991443526058,
48173332444712371,
47735729637132959,
48046814171582627,
37987363474196776,
43617029818920065,
41560433330217410,
48117323634695608,
48397471701076463,
45364100405926053,
45266621031708672,
36174079531710689,
45218647358585546,
36459968836141062,
36084365344893976,
57127969889462615,
52536005606642090,
47762195187339954,
43436328872077745,
44547066391509135,
43616477022296229,
36193880174387207,
52975908697731072,
36442403791772313,
40726092209762575,
36681975662655507,
38937085965200427,
44641873715107997,
48642420858955935,
52040916605318291,
48133177381749623,
42521414720551291,
43436017885342167,
42591474243787898,
51721990584037382,
37595457941144439,
37914782120242299,
42526489840937406,
48114632553652336,
56295945045987439,
36064919564802469,
36188514719455952,
52975908710316032,
46101880382044677,
49857607179255583,
42118023571126467,
54785207060571160,
36382951546050586,
48712798619902217,
36767670192444487,
41641083653937467,
41576537577359405,
36029298760134710,
42881735484137530,
48747956375705657,
36036144919814573,
47735678084971174,
57158331827355811,
36082941411265025,
51075058808234708,
52659176677708091,
47762195187339954]

def c_P_2 : List Nat := [
38902039594723761,
38899923209060592,
43616475915717029,
48751601217518274,
68104267407309229,
45724421710194855,
40696355173671443,
36101479224334994,
45270299708522758,
36174081326873229,
49862405677781514,
38695542877358413,
38830121395061937,
38847223967426563,
41696189167251880,
70849431222980608,
47784099532053145,
59868162968316842,
48434890316544634,
43523129066133925,
46101837394571745,
49822371238154015,
40114747748153894,
40731563982617159,
36312522575866516,
45305490495005716,
36169613214517902,
36173205455639050,
36031564300287152,
38718471150395625,
45374982000292625,
47606734517319915,
40637985251959051,
47538616327498380,
48818387187536401,
36035973238565295,
48261287443815063,
61311294280850044,
41576592042619141,
36035969842561346,
47823639015164575,
37070096477508526,
37498397634215984,
37034896691467364,
43422448456163329,
57216011640499041,
44722988340033700,
38920145032528033,
38677960682998248,
43617275852677539,
48800804119597063,
50725491195587289,
52571202502582272,
47753313229042334,
37987439256844721,
44694471113538020,
43577121193299123,
38776777854507154,
43506895201575333,
48261287440642055,
51634346415905404,
40632496317784234,
37949996469708158,
36031120799092738,
36734760957524006,
48888720505522443,
68088532146096391,
54395176718772224,
46197159259820746,
49803533532809948,
36389600096158484,
36084369701522454,
36028841407301972,
68088532145035997,
36156660423669760,
46258868063344654,
36084367509041675,
46285075842615642,
45317545431544335,
68088529990119630,
54483234336094208,
46342330211392072,
45317540008350223,
49804888545622603,
36038211827546900,
47751122877536919,
38902039594723761,
48434924684659395,
43616476981494181,
36363110989756984,
45218055806065687,
40163031884794587,
50140843080326477,
43253396917594491,
43523130204265302,
48705488118190238,
48976672385345697,
50718739747975487,
70849431222980608,
47823750708431514,
37070095345044398,
36895841578555944,
55398313859593289,
46448312850751558,
59854716033319489,
40079975868645377,
50950429647581765,
40354544434163721,
36156661475785493,
47183663368534566,
43441165006406063,
48927523077962434,
40661856680341771,
36389600096698372,
36084368608257046,
36040471738329424,
43546814372904968,
38836366364991495,
38830155754359987,
50815632032598019,
48173332446189622,
47977613582260887,
38902039603114947,
45808568716351879,
55363086529434185,
46488159414020157,
46219794761030207,
36058022954527112]

def c_P_3 : List Nat := [
59975114738018360,
46026158073631134,
49787874090397471,
48943791754721829,
40732207808432397,
48434890316544634,
43511550947234213,
36259763197590239,
49880139655324691,
40215781656500549,
50791939678668111,
39498134191954636,
38865585014373574,
43582184216656361,
47973894947745956,
38902039603114947,
45134291564638405,
49029448943487137,
51147686507217060,
70849431222980608,
47806089786133146,
43616475907673004,
48452499686628032,
43582185987774887,
38695560094240775,
38830121394599089,
59948271201099779,
37109345675785548,
47823639013229379,
43651938437626798,
40222481387659508,
57161205035768594,
47474062316116460,
43401213270997421,
38917584095881372,
49064668790335911,
51147685641122057,
50725489262324289,
70849431222980608,
36262059004758682,
45234488279606291,
36174081339456144,
49788704038986252,
48857171552147796,
43405972094570661,
48470109056740033,
49082260994331049,
68084019833428754,
38902039603113984,
36459335988906655,
45374985253985304,
48873423013257929,
36190038711675952,
36082941430175901,
57654074078621856,
42069901289498791,
49099791263299589,
68084019833427976,
38902039716382720,
49091192807051932,
54377550155772690,
45731303001717286,
45234475332872723,
41981932472377344,
45301696691586330,
36170919673104596,
58953168444201484,
38586391283986913,
50786700888449768,
47698346315350875,
38902037468207035,
47191210931872413,
43441165006406063,
49015484008184514,
49862630768130477,
41887066810060958,
57158310215189265,
40661943484477443,
37109345675786014,
52571198568667976,
47964419461575326,
36156660012864447,
36653491491477516,
57161205035779111,
45099117200120300,
43617275887244482,
38776777855236825,
43506895201575333,
38702887983730695,
36119604581757713,
68088168083102055,
50725489262323773,
51249650434482176,
36968554786125903,
46167388668564554,
40280179983673578,
40801006347822416,
47624309900331749,
49175839064989963,
36035969842561346,
47762195187339954,
69018887744403889,
48845317462436394,
41682220860506427,
37076167966711813,
37034897801641036,
42826752736747521,
36139065062937415,
48860219346606652,
43405972094570661,
48470109056740033,
49187814110597545,
50725488168573093,
52571202502582272,
47753313229042334,
37987439256844721,
44694471113538020,
43581433340464307,
38811979431614614,
43506895201575339,
48261287440642055,
51634346415905404,
40632496317784234,
37949996469708158,
50332209019054082,
50725474474435451,
37987439038787584,
46948030910028464]

def c_P_4 : List Nat := [
37914920645849465,
44445474413043714,
42526491373106329,
38494907690358921,
47229765635027319,
47276122367945330,
41171136814491938,
49240617301650041,
51728899089459312,
37987430956669766,
49210733166844592,
37950465901032061,
44430150015864834,
42485998462131353,
38424538803574887,
49258174037123441,
37105606125128880,
47841428809711939,
42702149428523953,
45077110596657821,
56545309841026503,
41565329768020091,
42556456356942717,
41635853227501680,
42521418089286543,
38741206331280008,
55313103223470917,
43688132672733492,
38917603770705021,
36035970969234246,
47964419459979929,
53081479081966527,
48138150968390302,
49856740892346747,
36082941430175903,
62052061550704800,
45222477352032774,
51741322529168849,
39572653179951421,
51688517914993505,
49247504132415907,
56545310868902000,
43807784376242649,
42591646042520703,
36137520358717563,
41718274639221110,
48173332446190408,
47836876093905559,
38902039586333617,
45808568716351879,
46184636150362697,
36192119967324760,
55295470805897798,
42808560489887791,
38937936284206154,
48434890316544634,
43511550947234213,
38970351430757105,
38865387429072052,
43547145873455585,
47833157165674660,
38902039586333617,
44729636867121319,
49328516106225825,
36134422144686343,
54729595810775040,
36028824294533451,
36134422168754933,
36530389178647317,
36119747259706394,
68081829841186816,
45234529070299136,
46359939581504073,
50227970672968209,
36380640765035282,
36119648642608150,
50232219507104107,
36176287321587978,
40697246081102094,
36671083675922436,
36084691745004587,
51077900142102528,
36035518069814158,
48166368885045935,
47099533122015871,
37670310322092644,
37914782199979131,
46831326971791833,
47217519228785275,
52076088235905311,
49793509382452106,
42702145871771648,
38389354540537985,
56213116560525689,
44210091251161509,
42521383742133391,
38005676001949831,
36036420108530835,
48243265995815598,
47099575019137651,
46923800202426985,
49469315729285755,
49789572256182535,
52536005605595197,
47806167117566624,
52852746240723884,
47999724122151591,
42702148300280773,
39501829576521809,
52058016325838022,
43196136150139390,
57284464677639257,
37216967032725681,
50737183846247193,
44954778662488445,
61823231921350082,
41336571166454075,
68104222709922678,
36310334428977703,
54676810696289300,
41858711489108546,
36063986067859461,
42197410937221531,
45336949741192481,
36182241169144023,
59410723042355724,
43356776075708782,
62157665195146076]

def c_P_5 : List Nat := [
49437267204016447,
42521414720552082,
44001298420564731,
42556507942708355,
38832525925918841,
49909559075574189,
47858823385317699,
68104226656818098,
45724405401143943,
36156659333149203,
44888028151644645,
50842907233799354,
42987135264518323,
49839114384346191,
49352911143614529,
40662108045033739,
36600732128395268,
45269679049153566,
42238855872522576,
45301748567029027,
56635826801510614,
51130709957134710,
42702145871771648,
38371727986358399,
37893586377685369,
37756018526249389,
51917696740110709,
37987430956785776,
43884902594379885,
49539613530671213,
36036459712203121,
37973807721577135,
37950176858303616,
36029760674465794,
48243265995815598,
47134769042113139,
46941409572538986,
42505937348481661,
51130709957134702,
42667658408460288,
38318968613935870,
38863427128537461,
41717850827166125,
52905531376203776,
47929192131467943,
69934835117167546,
46004522871683761,
36192684411531039,
43336933809994245,
40697249461865566,
43266530685098497,
62122461872942170,
41565329769134398,
45374981992330109,
36105903460088358,
54729596028952838,
42351583183264322,
36099170800814083,
41958337535648231,
51653309471870235,
39903588546484918,
59217173045854735,
43145575311929699,
61964048031662931,
49542751625949500,
47099532061184369,
38039746229025380,
37950179073275008,
40709229049536522,
36171831258740097,
45374980866241301,
46258868061223461,
45304889199440395,
36033332537989461,
49630517259579396,
41717850827165857,
52905531409766400,
47698346317286047,
68104224488347579,
44721633675463303,
57478083532278965,
38899923207154435,
43542095672084901,
47185894486915253,
43559664641653167,
48173332446096142,
47185965210262167,
43441165006406063,
49314551170939586,
38935213228702123,
52536005606644552,
48131631094794911,
57125990665521263,
47486776248732281,
51722490980116593,
43517554633484565,
49680351018999917,
49792639318905260,
50813010780385288,
47823639013229379,
52975908710316974,
44615195805190810,
57214063260689585,
38776777856135687,
43506895201575333,
38706468640094983,
49704457306772241,
47727604240855880,
69018887744403619,
46006335599430187,
46184636150363935,
48506650198415960,
40801003931511572,
42643976893902857,
49803882457742407,
37040993582330610,
40732543252149011,
47467397694950149,
49715544199784613,
36036029015697731,
46571458181351979,
46255022091190849,
42947525516353599,
49797529135665213,
40044755601588808,
46251835224697409,
37108620555598055,
50826612158667074]

def c_P_6 : List Nat := [
55436375868852224,
37069442070526356,
41676499962691901,
42508185132099589,
48132224746488174,
69934834903255419,
43581233632627457,
42556337171559548,
40660946117175394,
42608328794718839,
42614994505027594,
51640883351351664,
42667658408460288,
38318968613935867,
38002346365563253,
48097040174670613,
37987433636532103,
46800620511009462,
56295977250925175,
36205657054239334,
60871352160096892,
52062651342684605,
48114632360714352,
61205703662547055,
36064902485600703,
42470699777112849,
48148776698773616,
42560705124632955,
38005873570458208,
36036022953638677,
47841231201194652,
52975907640808369,
48102528503741103,
57211242306439047,
44586271568153069,
61682348345370036,
49562576888770861,
42526491373105529,
41630932302281487,
51142182178923978,
36064903791110928,
47096624430577772,
36210142421965076,
42595919585612408,
37632864252318122,
50725498302016275,
52606395472996352,
47735660900881056,
52817553266112675,
39005134932775602,
57105507886789812,
44949392566069732,
57390061167699394,
41582930561765560,
50842908786398078,
44639022343893482,
61717566867176626,
41336571166441780,
46325001134142326,
49716026887776810,
37108625110894915,
49862975848862406,
56210715732463728,
44131125876222387,
42661980418552971,
38090235691382878,
49891492726294899,
51711195238408305,
36034713015274311,
48564322351962800,
56492465578678643,
37931923227804098,
42591723335121273,
42562275525769329,
36035973142636918,
48122903788360352,
52606395531731055,
47797379559940765,
52659177362082730,
39007368319963826,
57105507886789812,
44703101961447908,
48155202838713785,
41459733666566626,
50772419766340472,
44955681692692970,
49915795870442946,
48667598543620884,
52044405197404527,
39504965327016254,
37917872338010971,
40826011075698690,
42667659465624181,
45669376549165750,
40801005030799135,
44797007887725050,
69019080006659254,
45760069955111467,
56243056818706491,
43525845601744999,
60837573409215870,
40568108278233809,
47182334551011961,
40697479139193611,
40697015274236688,
42615060665219803,
47921118288955821,
52571202519364538,
47735660902996631,
48173336409471139,
48133177383721639,
47276130450108795,
38633825607458985,
38808388876838062,
44515902823975405,
48155202809327026,
44639005151437286,
61752785599003826,
41600591500923191,
38023486221360006,
49560343605381839,
36154908479959417,
45706813118151204,
47136213330063631,
39504965327016254,
37917872338010971,
40826011075698690,
42573143324797557]

def c_P_7 : List Nat := [
37868254615820380,
60767072565791871,
36216832539754930,
49858569222756986,
48908573792043273,
49944251644434697,
47727604242467245,
52536013906819235,
47929209315484317,
48173336409471930,
48120120693504686,
57211245740466287,
36082958628891108,
61682347511355550,
44659295336112614,
61805590595231158,
38833583755604269,
51899666983926598,
42104881965427002,
40801011548364807,
48238748102060766,
47099532061225587,
46835839251233380,
60871354383094395,
43576755373697471,
56263560989060220,
37882694274154595,
40732208219478802,
49810281937259228,
42098104511007507,
40767407724240903,
48890981604948518,
49979436024914183,
36035569189941511,
36372007905933657,
36189948587590679,
36028841407289678,
49898186001107738,
54377558762506240,
41808036399982609,
36119704310007817,
49898186023163904,
68104059492157440,
45709062910274270,
40662357052539151,
36277372563507994,
54448000579179539,
41803546199349829,
45304887009495049,
41979491421003776,
49788183357334810,
68104059462103825,
36354415729351207,
45269696229026837,
46285068632607048,
45317539986670095,
49792733562847564,
36154905850323729,
45724405304195620,
40697547866583571,
36242153831684892,
36189948587590675,
36033291979073879,
45266478278791170,
36174079460407504,
43565925244664606,
52536008500416512,
41556465673931423,
57231621066001848,
38548096582228109,
43612499865797031,
51675908865062919,
36035973143372151,
48120120693504686,
52659179572531311,
47753253085321881,
47976560355557809,
41400299154153781,
47169919271928491,
46765436138928740,
68104059492158067,
49946546359790302,
38020453952068013,
40924887980956262,
49880682331647364,
36064902345128041,
51724870388369516,
50051154355011898,
40661822312213262,
36389600096698372,
36119644180458518,
50071032387616768,
57125986302433439,
47361801071700610,
43612310863088041,
48104656611115015,
47780379094788774,
48082074796872618,
44549266086385969,
43475816810812591,
47379358889626244,
50120199978133931,
61736805251711088,
48097040149399927,
47276122833256327,
47698346317286047,
43651935157669819,
46818709638832797,
47099533138797177,
46834087651154530,
47217513695548027,
43904582726459670,
61786458344475516,
47183663666104815,
43441165006406063,
36085227265538754,
57143588177328286,
42633506976239767,
47833157358734100,
48173340746365873,
47784099532053145,
56313564315102122,
45669376548653172,
43582647335757599,
50090787537269048,
49839522506959997,
43946246172670259,
61786457287951228]

def c_P_8 : List Nat := [
40920809797855507,
61680784139082365,
50110157799914105,
43405975097270437,
48470109056740033,
49804286808299945,
38589956755378183,
36035572020370211,
48010478665697951,
38830167620383689,
45737753278691673,
40801009489299987,
44782465052672730,
57654069694568613,
48702155429089771,
36084726104819721,
43561912647622656,
70849431222980608,
48417400916118170,
43476357976820131,
51675165340027587,
36035973143372151,
47753270270464690,
61716044734577073,
41417874154539312,
61768840410370733,
44615195931007779,
43475816810812593,
38759185668459140,
47959961849837999,
50721956720542072,
52606395464605696,
47696138603432607,
38920822304636859,
44782449240406500,
43436449132186804,
36155593736403108,
38022308980574638,
47207498093672597,
60765653020039804,
42632800645636098,
48167408893578004,
38902039615699634,
42106178550778537,
45374988509847559,
48873423013257929,
43582647335756848,
50193745678960753,
47976500221813625,
38952762595408358,
38843573248953525,
39557544194501129,
36119930923694893,
36035560631966063,
43547406949048328,
38957220204905236,
36154906541788341,
45706813118151204,
49792735986112783,
48926131654511308,
54377559839744267,
41939798664982548,
49895110917226501,
52571202531948544,
42106427707562649,
45374988509847559,
48873423013257929,
38935781968262192,
44571324396899112,
57654069694568607,
42485173796301000,
49862405676597251,
49898398134147792,
52571198568667977,
47753313229042334,
43582641061331377,
50176585894705959,
57196428116574372,
38776777856098801,
43506895201575333,
48293706118033415,
42596688335327601,
49560417927924363,
36035973142631211,
47823639015150236,
43651938437626798,
48117887306422935,
43582642777051247,
44624085170594596,
57214063260689585,
38917532547881110,
43593498930522535,
48293706118564473,
42596688335327601,
48825936170420875,
42667659486411616,
36146428681820731,
41751016555759990,
43508253901081131,
37893590513780845,
49739836262963623,
55401169951274315,
37069442070555044,
41676628811753789,
49912700403802117,
52606395472996352,
45720161195268775,
57161204376873231,
47456624841169388,
49875207938424841,
49612278518591682,
49803550822744331,
38902035652323755,
38974838171077279,
38938483419477172,
39135400505438211,
45374988509897496,
49363736473401894,
40661925391507725,
36565521957142532,
45269679049153565,
42221280866343237,
45336924323984672,
50830817723709645,
47858943673762627,
38902039594724274,
50282156116511391,
68104267408956180]

def c_P_9 : List Nat := [
44721667106513063,
49792535808794785,
44800015625154563,
49822373050832054,
50338099810054316,
54485985270589448,
36319370231732573,
40726152322533639,
50725273180071969,
37070098189086720,
42571606484169481,
41751021987013702,
48713288721254955,
46181449283868994,
46624284735576293,
36029307247675975,
69021165399186223,
50423947096326144,
45790977641677125,
69021163830004531,
50401615430656555,
50478006809493331,
47735721041068459,
52817553270309027,
50320424352414268,
57211224673300645,
50332629326131955,
54485981549565960,
36461439789412850,
49928102574344455,
42300644737478839,
40761379652690979,
50471986792083460,
50513311440665003,
47790680075927711,
42609240129342378,
47982011645690017,
52536010635588547,
41336571170230962,
52058016325841782,
48667658730457583,
50549069383629167,
43547712796565878,
47735841331448479,
52975905413904547,
36084832049402546,
52058016325841056,
44744721514248706,
43565162699543993,
50531983165860334,
56545310868902000,
38002309189636569,
42486187440707957,
55809509444782208,
37491743620334381,
41641435841339707,
36119532867815510,
50471982449527611,
38902039716383147,
47790680076254007,
46327263906861994,
50426381217159984,
38843574126233925,
45219530081669603,
43565162800227793,
44480477459278345,
50314850899682456,
43394222192621662,
36999953970221113,
48722162118418433,
36030209241215298,
47834556803644215,
52975908769051569,
50497634109901481,
69934835117167791,
48121804846529201,
61805602262751343,
45224659182828034,
51741322512375249,
41736492063414589,
42615365012384661,
46783011143350841,
47169919062844021,
45724421708593701,
59467717951279635,
36210176063408955,
49791999851111036,
43875839716317606,
56633297631874177,
38252190399515102,
50332450248991523,
42522610256866014,
36169534520653829,
36653681933889898,
50612754721089799,
47799381704836273,
36039134192550828,
44692247081722684,
38921027998556991,
57269714486659743,
52676778142588928,
50595132136360436,
50704996304750756,
47887342635058363,
36039237292770230,
44991417348858684,
38921027998583620,
57463271541564069,
52905528100773888,
50595132190896643,
50793103326787748,
48010487937369292,
36032399725845449,
43442332110261053,
50842762745606144,
38924261296964007,
57216927252958027,
48167409111687333,
50725278193398450,
50845071927249562,
43547714563754407,
41343049427393352,
48152383402061234,
54384708268417031,
36259754640670990,
40761225033838857,
41693972352626692,
57199331515164672]

def c_P_10 : List Nat := [
50429645478542144,
50790019010711877,
42668361969719470,
55436367270507593,
36963888912316819,
41676499962691901,
37037023870744581,
50675815796441410,
43407143614422199,
50845037559110453,
43651936256940455,
50914581574687550,
51704819567573421,
38763274583161018,
60925628832910201,
40738032938940875,
51002190420558661,
42969543061682447,
55365895497489487,
37280582686332976,
50947015064004929,
41693972126003463,
57164137017997312,
50781506383498049,
47276130450109638,
50813856108477103,
43442333271304611,
47748847183412042,
46327266121755057,
50404408178113332,
43593498948695891,
43550513506832577,
47064340168382577,
46835822067173989,
37953623640003195,
38237838080430082,
56615687187477282,
45720161182363779,
36189948568299791,
39167980814219813,
55298437809494913,
36635968077425015,
36084696198751268,
37788049984750324,
49964826789360764,
38114674170661295,
61101625603284100,
42688068086155718,
50896611576442189,
43176233475364912,
55471568881233245,
37318018395187597,
46216787200708929,
46410901226651657,
37034776129456977,
50637487449571650,
69934837302695091,
50877558405986993,
43547714555364215,
50862646929206089,
57533648547926441,
50459418122922802,
43583119782677055,
37672687992926215,
47099530965769339,
46800654879136354,
47217515907199607,
44280442815474511,
68104243231595666,
41807996888054310,
51845718491605001,
42635275789916321,
54799981776797757,
37893596033618679,
60855133935764606,
38129475251655010,
55365896537635974,
40238286872795592,
50931802289842759,
43075182168496783,
46216795790648663,
46536314287947781,
41693972126004050,
43547714555363328,
50862646929206089,
57216929069584809,
48166368886635340,
68104240317692543,
46821769910712870,
47099533138797177,
36155630952880738,
36189947933577646,
43542974333966429,
47217515907199089,
43823045978319695,
40662829518523520,
36101462514223953,
39600013011630931,
45301642203390475,
42633185444530382,
70849428328157241,
50807645518658223,
43442333271304611,
47748847183412042,
43583117069007281,
47489179362095111,
47223400238925937,
44385995931741007,
36156665842748568,
48875656398273062,
49793192326491184,
41775045923576133,
36169537913378821,
36031563218725234,
50807645519207088,
43442333271304611,
47748847183412042,
43593498948694449,
48311315488012984,
38022307655309683,
36137574935022337,
50419205430448982,
37073748886124869,
36046914766125777,
36031575155714104,
50406555670170419,
68104226174762835,
46606676921551447]

def c_P_11 : List Nat := [
40801003931511365,
50899193607264807,
37089504789175315,
36838117602374007,
36119558281112334,
51070120681455616,
51111495166693699,
51055302035898422,
55299593721736026,
43583225160407855,
57463274447960064,
50419672656786246,
50807677761796421,
42844344005865663,
55700404742964300,
37350968597805116,
51158121296591163,
50809921981120942,
43442333271304611,
47748847183412042,
36034719095208369,
47181653047341916,
43600824362564446,
51158078566628024,
36031987510004142,
42598115635458908,
51269636303020032,
50598824342716529,
36036437108611236,
38765905845252956,
43600824363649892,
51957190791383873,
57445670425649152,
51158080760262844,
51353056404175278,
50634008714806139,
36036583157468339,
39434554977383260,
43600824363676521,
52150747871458118,
57639210241941504,
51175671872575690,
51445523803726513,
49558162381996409,
42598112707720045,
51214095655598942,
42702146962653553,
51457151827931142,
36028860836465014,
40803840885848942,
51532245036134400,
45737754662797843,
40803838581638002,
51509925114518234,
36039993413232911,
49811084354296689,
58959013313484800,
51552727922129775,
37987431430689840,
41754129530073965,
56190249701355523,
42538843936669696,
56735994438751021,
51597881707835867,
51635887915375375,
51474817391526157,
36086087018854175,
40803846227456000,
51615537671203703,
38024154495805449,
51377003752028847,
36986139308678026,
50424147856214835,
37109291888064837,
39927880871484209,
40695709603869999,
36106099368692042,
50161821314980102,
36074006369229269,
61119271816577132,
43301706860777761,
60203978617316706,
40466985349468568,
41606199921242695,
36189867202451705,
51673379945589316,
68106894140512783,
51617805417593711,
42615809102297097,
51387731800197986,
51728504015504270,
50437264841630571,
58988388926726729,
39910323069180115,
49841498863320363,
42368762889410895,
56313561577145123,
43832194801891453,
61189677964595307,
41125069655413203,
50808616290677594,
42866369492619677,
46287208567004496,
36192118465763577,
51263630147095418,
51957190509295729,
51425176123597670,
46327261239626364,
50402140603153204,
68106895505332051,
51635397604285271,
59252369284051213,
43832040106797398,
56527662763479147,
40908713605472704,
59957507384879944,
40288365339369859,
46287139864287811,
36189884318873660,
41552787717386816,
36101462036073103,
68106894141578107,
51635397603642230,
40730902557497613,
36089235816069698,
45237166180894720,
51690373223836536,
36028835124232721]

def c_P_12 : List Nat := [
51492409577577340,
36029719891673095,
51394561575740262,
36986139308678030,
43842505758354226,
61189666313766276,
41120275791233301,
55630001580284762,
37104660810756508,
41606199921236289,
51756211797489669,
38024153392314475,
51773808349806594,
51812702483060844,
51299745972356229,
36038687801097089,
43759423977644927,
56249915367000963,
49987131913515885,
42615812826859520,
51826583389612150,
51897860934560895,
51745366025962517,
36037846008223748,
42203692427430788,
49881586969131912,
40663317248746365,
51967459399053312,
36583203774923019,
54455581108882315,
40698517393268756,
51635363353475977,
17627684241677]

def c_P : List Nat := c_P_0 ++ c_P_1 ++ c_P_2 ++ c_P_3 ++ c_P_4 ++ c_P_5 ++ c_P_6 ++ c_P_7 ++ c_P_8 ++ c_P_9 ++ c_P_10 ++ c_P_11 ++ c_P_12

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 11 c_P (by decide +kernel)


theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 4 (fun x : Fin 4 → Bool => (887 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t →
    5 ≤ t :=
  size_of_unsat2 4 4 fn rows (by decide) unsat

def fn6 (x : Fin 6 → Bool) : Bool := (8793811286015 : ℕ).testBit (tableIndex x)

def wit : Circuit := ⟨[⟨.and,[0,1]⟩, ⟨.and,[2,5]⟩, ⟨.or,[6,7]⟩,
  ⟨.and,[3,8]⟩, ⟨.and,[4,5]⟩, ⟨.or,[9,10]⟩, ⟨.not,[11]⟩], 12⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem upper : HasCircuitSize 6 fn6 7 :=
  ⟨wit, by simp [wit, FanInTwo], by decide, by decide +kernel⟩

def renamed (x : Fin 6 → Bool) : Bool := fn6 (x ∘ (![5,0,4,1,2,3] : Fin 6 → Fin 6))
def firstFix (x : Fin 5 → Bool) : Bool := renamed (Fin.snoc x true)
def secondFix (x : Fin 4 → Bool) : Bool := firstFix (Fin.snoc x true)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem sixLower (t : ℕ) (h : HasCircuitSize 6 fn6 t) : 7 ≤ t := by
  by_contra ht
  obtain ⟨C, hc, hsz, hev⟩ := h
  have h6 : HasCircuitSize 6 fn6 6 := ⟨C, hc, by omega, hev⟩
  have hr : HasCircuitSize 6 renamed 6 := relabel_size (![5,0,4,1,2,3] : Fin 6 → Fin 6) fn6 6 h6
  have h5 : HasCircuitSize 5 firstFix 5 := gate_elim 5 renamed true 5
    ⟨fun i => (3 : ℕ).testBit i, by decide +kernel⟩
    ⟨fun _ => false, fun _ => true, by decide +kernel⟩ hr
  have h4 : HasCircuitSize 4 secondFix 4 := gate_elim 4 firstFix true 4
    ⟨fun i => (10 : ℕ).testBit i, by decide +kernel⟩
    ⟨fun _ => false, fun _ => true, by decide +kernel⟩ h5
  have he : secondFix = fn := funext (by decide +kernel : ∀ x, secondFix x = fn x)
  rw [he] at h4
  have := lower 4 h4
  omega

end PEqualNP.Outside.V_meta_70609__k7

theorem PEqualNP.Outside.V_meta_70609__k7 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8793811286015 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8793811286015 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_70609__k7.upper, PEqualNP.Outside.V_meta_70609__k7.sixLower⟩
