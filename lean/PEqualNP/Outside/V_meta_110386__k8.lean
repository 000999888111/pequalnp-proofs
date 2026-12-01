import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.V_meta_110386__k8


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

def target (x : Fin 8 → Bool) : Bool := (0xAAAA0000888000008080000080800000AAAA0000808000008080000080800000 : ℕ).testBit (tableIndex x)

def permute : Fin 8 → Fin 8 := ![7, 0, 1, 6, 5, 2, 3, 4]

def state8 (x : Fin 8 → Bool) : Bool := target (x ∘ permute)

def state7 (x : Fin 7 → Bool) : Bool := state8 (Fin.snoc x true)

def state6 (x : Fin 6 → Bool) : Bool := state7 (Fin.snoc x true)

def state5 (x : Fin 5 → Bool) : Bool := state6 (Fin.snoc x true)

def state4 (x : Fin 4 → Bool) : Bool := state5 (Fin.snoc x true)

def witnessCircuit : Circuit :=
  ⟨[⟨.and, [3, 6]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.or, [9, 2]⟩,
    ⟨.and, [10, 1]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.and, [13, 4]⟩,
    ⟨.and, [14, 0]⟩], 15⟩

set_option maxHeartbeats 1000000 in
theorem witness : HasCircuitSize 8 target 8 := by
  refine ⟨witnessCircuit, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [witnessCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

namespace CoreLower
open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN


def fn (x : Fin 4 → Bool) : Bool := (64136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)


def rows : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]


def F : List (List ℕ) := enc2 4 3 (rowFun 4 fn) rows

def c_Kw_0 : List Nat := [
36116792321511425,
36204796222388230,
36275087678136331,
36028797018963968,
36345456439099407,
36028797107085331,
36028797018963968,
36028797019009024,
36028797018963968,
36028797019011072,
36028797119627264,
36028797128015897,
36028797018963968,
36503786042163200,
36028797144852508,
36028797018963968,
36028797157441567,
36626931344474112,
36029123591741475,
36028797019043840,
36732484460740608,
36028797018963968,
36029175156527145,
36838037577007149,
36028797018963968,
36028797018963968,
36028797216096256,
36028797018963968,
36028797019064368,
36029226515693568,
36944028779937792,
36028797018964021,
36028797018964022,
36028797018963968,
36029269465366528,
36028797018963968,
36028797018963968,
36028797253844992,
36028797018963968,
37031551623495680,
37102436011331584,
36028797287528510,
36028797018964033,
36028797018964034,
37225065669984323,
36028797018963968,
36029415792193605,
37330618786250825,
36028797018963968,
36028797018963968,
36028797019117568,
36028797018963968,
36028797018964044,
36029458443927552,
36028797019123712,
36029484213893120,
36029492803665920,
37488948460818432,
36028797018963968,
36028797018963968,
36028797018963968,
37506540646694912,
36029527163404288,
36028797018963968,
36028797018963968,
36028797018963968,
36028797384044544,
36028797018963968,
36029561523142744,
36029587674812416,
36028797018963968,
36028797019154432,
36029613457014784,
36028797018963968,
36028797425811552,
36028797430005760,
36028797018963968,
36029647422488576,
36028797019168768,
36028797018963968,
36028797018963968,
36028797019172965,
36028797018963968,
36028797018963968,
36028797018963968,
36029707992645735,
36028797018964075,
36028797471948800,
37946345297805312,
37982474562699264,
36028797019195504,
36028797018963968,
36028797018963968,
38051898414071922,
36028797018963968,
36028797018963968,
38069490600116224,
36028797018963968,
36028797513891957,
36029819221180416,
36028797018963968,
38139859344293888,
38193683874447481,
36028797018963968,
36028797018963968,
36028797018963968,
36029888469395580,
36028797018963968,
38280596832649216,
36028797019228160,
36029913710460928,
36028797019232256,
36028797572612096,
36028797581273088,
36028797018964103,
36028797018964104,
36028797018964105,
38456518693093376,
36028797018963968,
36029991019872256,
36028797018963968,
36028797019250688,
36028797610360832,
38544479623606272,
38562071809359872,
36028797018963968,
38579663995404288,
36028797018963968,
36028797018963968,
36028797018964114,
36028797019265024,
36028797018963968,
36028797018963968,
38632440553537536,
36028797018963968,
36030076919218176,
36028797019271168,
36030111916800000,
36030119868891136,
36028797018963968,
36030137698877440,
38827311810013184,
36030179998760960,
36028797019295744,
36028797018963968,
38896323344203776,
36028797018964132,
38931507716292608,
36028797018963968,
36028797018963968,
36028797715218432,
36028797723949056,
36030258016681984,
36028797018963968,
36028797018964139,
36028797018963968,
36028797018963968,
39054653018603520,
36028797018964141,
36028797748772864,
36028797018963968,
36028797018963968,
36028797018964143,
36028797018964144,
36028797018963968,
39177798321279153,
36028797778501632,
36030369740357632,
36028797018963968,
36028797795287040,
36030404116873216,
36028797811687612,
39388904553447614,
36028797018963968,
39406496739491840,
36028797018963968,
36028797833054208,
36030472056209408,
36028797019365376,
36028797019367424,
36028797019371718,
39582419443400704,
39617602972440576,
36028797878796288,
36028797018963968,
36028797018963968,
39672149056684032,
36028797018963968,
36028797018963968,
36028797018963968,
36028797019389952,
36028797018963968,
39705563902246912,
36030600905228288,
36030627564656640,
36028797019404502,
36028797933766872,
39881485762691072,
36028797019416796,
36028797954748416,
39987038879416320,
40024164576264192,
36028797018963968,
36028797979926528,
36028797018963968,
36028797987848422,
36030799446802432,
36028798000431104,
40200172336054507,
36028797018964206,
36028797019455727,
36030875783135473,
36030884373069824,
36028797018963968,
36028797018963968,
36030902576349184,
36028798050762752,
36028797018963968,
36028797018963968,
36028797018963968,
40411381647802615,
36028797018964218,
40481785804488704,
36028798093228286,
40585173204996353,
40637949763135748,
40673134134690055,
40690726320734208,
40708318506778624,
36031090531500032,
36031099121434624,
36031107711369216,
40778687250956288,
36028797018963968,
40796279437000704,
36028797018963968,
40813871623045120,
36031142071107584,
40884240367786258,
36028798189744405,
36031229153823000,
41080212330962944,
41133013462941984,
36028798248493347,
36028797018963968,
36028797019568422,
41256218894794752,
41344224033593642,
41432227934470447,
36028797019597108,
41482374692732928,
41535152560125952,
36028797019609402,
41608234414374912,
36031555730798910,
36028797018963968,
36028798369529856,
41731439846227968,
41781441856155973,
36031631698053448,
36031650265563136,
36028797018963968,
36028797018963968,
36028797018963968,
41886994971754496,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797019650382,
36028797018963968,
36028797018963968,
36028797018963968,
36031693236207616,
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
2048]

def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 11 c_Kw

def c_P_0 : List Nat := [
57440738000959825,
40560357972232452,
37895996147498165,
40925455769755935,
57405490787315768,
40479672778383539,
57317500731571389,
41957368808509692,
36029717564394975,
41573257390782801,
42030178306263040,
41055482126795267,
57388614276217174,
41974958859663614,
36034871546086590,
48487029350461778,
42117940455837696,
40665971546915527,
57388614276237659,
41974958901616904,
36034948876487870,
48680586380177746,
42205952925667328,
40753932477137616,
57388614276258144,
41974958947764493,
36035069156553918,
48909327769399634,
42293956805562368,
62472747454654967,
42016378048612695,
48399042015303995,
41133203652333854,
55856440862310713,
41520197475600693,
37842888566425909,
37032479345438725,
61594582756275079,
48469433794594816,
42046245192499551,
44880725937922751,
41133203652333854,
55750861984633145,
39901733551970615,
37928770724132969,
37051747928912086,
61594599939909937,
48487034570573824,
42046245192481114,
44915918899946175,
41107390888655204,
55539666526998839,
39936917929898119,
37928770732494951,
41784045974859990,
42344436046354737,
42102526450861485,
37914075929965252,
41062869484566870,
45056089444128122,
42296005920143648,
44951112658921975,
38501229861527560,
37878012800595038,
41771598688247810,
41432416913078575,
37034644021553212,
42381978867808256,
40967091792118023,
61593327128967530,
42344393957136665,
45091708304264621,
41592249867944257,
44985953441933817,
55066669089814847,
38196614560481740,
44069501691748805,
36964318235744382,
40658642916370490,
39137504444447082,
40479907968813908,
36664323477076002,
44034128332665091,
36103108984457320,
42470184740468996,
45039114421811513,
42174553072269649,
48909329650875084,
42346652475967848,
47499443939444141,
40276391809018080,
37069583177733017,
37477086085290056,
36964321070334623,
39466652835885057,
55082924865112931,
36857820368857128,
44124330422018305,
40623511374929924,
42344394465302989,
37051793208886701,
44088251858518225,
42379578077753800,
40517580070981895,
36101391919876420,
47944147265284465,
47504136355510899,
42380067317219931,
54642296439951623,
38143751085940842,
44104557223176647,
42504964995659954,
51124482001078331,
36775194477146311,
40515235043432705,
40482798381295670,
46637771896922170,
42244921813369143,
45039114659775190,
38606929472653655,
46725451238271652,
40868461817878816,
51457611618398215,
41923958857427276,
39582444592457937,
36264393192878081,
47535644859206436,
38298267003394197,
51951572241876048,
50246470482452633,
36327865062944976,
42573116857159883,
42010144061538507,
41394913266489659,
42470140101109820,
60713109240686905,
37101981651491093,
43120959623809626,
38667659285371029,
43189591532030954,
40518008531896411,
36036554162446394,
42209892095156579,
48399044536093392,
42415251689953620,
41430107906818560,
37034206165567546,
41482418955972911,
38272480226496573,
46725451238271629,
40238982224847070,
52321251460676704,
38606929472491604,
47147809832944292,
42526172627820793,
39743124981481933,
36915759468787987,
39708450989175655,
39248630925863111,
51986787006159504,
38868081196595267,
39617629594034185,
38656956287227914,
42608274620862467,
36034459715358977,
42365962655983975,
44000612110651449,
39287278292318506,
36978785576302645,
37052365825710190,
42274026852399364,
48698189083773660,
42420800713007449,
40658644236935680,
37070714656614759,
41465299182145843,
36119448134449209,
55434784637315382,
37268050630961279,
47605611135169120,
40309454086013167,
55839697074824094,
37567324065439890,
48027943960038008,
42592857219819889,
40567616456863999,
41345546888030508,
42643521027013065,
42045328433821956,
40658645063260863,
42631476547844306,
40479907129958458,
36664323477076002,
45008570193813763,
37914074235445248,
42209737442720086,
48909329676045008,
42409651048808811,
41394913249708495,
39743402816411707,
41482418955972713,
36064919075082301,
52004404949586022,
40313319959208158,
52426849439425438,
37265859804356857,
47816792789496416,
37565124614262868,
44141967332123256,
41398306278482296,
44106249440694727,
41519801470537735,
61593329070723072,
42245024919200089,
41573258348944086,
41415915648985392,
44121264654752201,
39942062908494132,
52321252509447252,
38388804528740420,
41359943634420370,
36805516107372733,
51899192393740897,
44177095018579968,
42046245194000743,
48469430447553215,
42420938185521498,
37948184865710592,
41398306278590784,
44106249440694727,
42679142852747271,
55434799728300135,
39994830870038744,
47517589282710415,
37315646807701568,
51018887013232947,
37124683850166277,
42379577273264508,
40515097579292935,
36101390707722275,
42045328429537661,
48487028715330239,
42420946779660637,
40623614265608704,
39196327709157756,
37877802242144908,
40119702760140802,
47605611185536092,
39359476038684811,
51353338457236315,
36857820368857128,
42749047534100737,
46953598633918669,
50472191300497408,
36028823493421210,
39728346952190335,
36034030895077382,
38862934352754707,
39582445230354441,
38727505470365709,
42784196472952837,
39728416518524933,
50332639277953024,
42557276246411287,
46955351827827073,
39026487315137129,
39705779518878517,
46659736972300659,
46958930467131802,
50264165475093097,
36028875943188637,
53763099190433796,
37721109023389851,
43154424356598167,
44139269778577414,
48469427490076983,
37936535874568555,
47570856255607840,
44139269803745411,
48575006376147255,
37339741771792747,
55610852778572688,
36138310326560905,
48487028266055991,
42245024919216477,
45039117377649366,
40887771995035936,
47042230921697491,
40097918096294126,
52004402906686356,
42859780918935622,
54571882766930533,
39816735600951361,
37841249084116049,
42209737441280260,
45039117465750224,
38606929471748457,
47816794727479972,
39289004178448606,
51441316579916634,
36910631295125546,
42907377183338751,
36029682873383165,
42368221769507161,
48434236676069433,
38690397104126328,
37070008983760903,
41099308191297537,
52321249535763835,
37268050630905940,
39638050598367840,
39214779394849101,
39582447759497870,
36257573424496769,
51951575693841188,
36033994202028203,
44123429036935172,
42409651047759930,
44035829140120015,
36155886373062958,
42098102513121673,
48803759354739396,
42380067317864788,
48469433584924935,
42418739212605788,
52004403339260416,
40241233223917790,
40623608456256608,
37245295251270022,
41395103717404981,
42646062071345295,
37070010060909447,
37272302929500222,
47042229637909088,
40884301130215425,
44142137994422483,
42927108842326390,
51088044345794819,
41225973946581038,
39673250477326789,
39429724690614608,
50246474696905368,
38079060368330883,
51986782405069257,
37211407705217253,
54818242136529503,
36087312484297086,
50577762905516234,
39044955968936228,
36099168359577603,
38922566246586535,
43154424356606967,
36999751711635553,
42068956990668905,
48539816379990721,
42383975751514462,
47799185357367559,
39904756468201698,
55470029369777235,
42703993127073921,
51106876003559685,
36704765569853630,
40550376449063165,
39603403827451953,
48469427490087539,
42121871022754135,
62472748773581511,
42046245192073579,
37844169339306687,
39994796475105282,
52198044506147727,
37162471723214926,
41394984502876463,
38690397102911493,
50155402259728391,
38709913284321293,
36083042477197321,
40479646727036928,
42068991358795884,
48539816430334657,
41957854852798804,
48399042015305183,
41662696123670873,
37858401980270905,
42960626726484179,
52057211458816055,
37408882670803017,
41359782942523701,
36119378157918427,
40623619046965558,
38794722996209683,
54659879335506529,
38391811498221791,
37930926398773645,
48399041805631488,
42068991360282977,
62472750468100801,
42116613936251243,
41537901351838407,
39987932240755081,
52198044506147727,
37162471723214926,
41394984502876463,
42739177498456069,
36943599514701883,
38603072428795958,
47042230921702503,
40913885439875467,
50561412456030619,
37789776675344556,
39673782843156883,
41204397048758275,
39582463218954649,
42086635097030764,
48680588219693763,
41996947660142929,
41573259183575147,
36064867803318592,
41430229021296744,
39831363823384812,
51986792227931017,
41098009501075522,
46919039670855035,
37212739426093284,
50227017417036383,
36276865829781888,
43048105897140429,
42361984448456712,
48803759283417145,
42192119478491480,
45039120724691663,
42016249169008979,
37844169339306299,
37320852974551042,
41465456376635699,
39884088783161560,
41482418921804683,
42960626726484179,
51457608254490679,
40348564069886157,
39603406435951518,
38690397102287246,
43065671450126343,
48469427490087165,
42121871022754135,
37034645321851591,
42046245194103121,
48803758482348735,
42945216127619426,
51916353929482343,
36046863304087933,
41430229021296692,
39831363823384812,
51986792227931017,
41098009501075522,
51457608921949563,
39676195777513527,
55926826882863785,
37514530319560949,
39603406452730482,
39114534178275727,
39705813878629183,
36190571270137886,
48469427490087521,
41963541348354391,
37914075061771743,
41661003810093402,
37858401980270905,
40183190343416033,
51951582111232919,
37197673287743552,
60713109240686897,
38778392413640980,
39670511772699430,
39603465496201232,
48698186038206721,
42104141362874728,
48434237493920452,
42427672639732062,
48539813863397888,
42945216126769492,
52057211676921959,
37408882670803017,
41359782942523701,
36119378157918427,
37070012548553014,
36768115513735562,
55539685157882715,
43088486598467807,
47834866905094153,
37461667837315215,
43261570780299884,
37172349875968062,
43120959628012125,
38808379593861273,
43189619881495536,
36137829474814046,
42080509471754643,
48680588219693763,
42364691251870042,
37914079218272313,
42102500774771030,
41537903050554052,
39741641636133257,
36999751933881223,
37320852974444545,
41465456376635699,
39884088783161560,
41482418921804683,
37121326190418208,
46707829503212123,
39290833485879338,
55539685208242835,
40258722267859087,
46936650701484952,
43102618347653521,
36063981412839627,
36382418937659549,
44144173778999505,
42068991358795884,
48539816430334657,
41957854852798804,
48399042015305183,
41662696123707745,
37858401980270905,
42960626726484179,
52057211458816055,
37408882670803017,
41359782942523701,
36119378157918427,
54976624659177782,
38603072433500405,
42133286029891989,
48434237493920457,
42016249170262366,
62472747691491643,
42104141362977107,
48698189041822404,
42945216127172971,
51916353929482343,
36046863304087933,
41430229021296692,
39831363823384812,
51986792227931017,
41098009501075522,
39743120820710779,
40039876201207870,
46707832044802961,
36880600884504641,
47623638690317155,
38483637680003266,
52145244699294813,
43141331900629062,
52231898756026994,
39556855963416693,
37933986085108383,
48469430510483456,
42121871022754135,
48750972507955911,
41957854853618012,
37914075061771743,
42346652477290838,
41537901972641197,
39741641636133257,
40553451671509895,
36101392255412624,
37070010661288190,
36046863304898856,
47728790826594356,
38043455315443758,
47869579888136649,
38113892829446197,
47044977745738187,
39987083498379659,
52198044506147727,
37162471723214926,
41394984502876463,
39537124085182469,
52215674466237087,
40896293254684753,
36153241930690771,
43088460807075907,
36063984785029129,
41957364169750685,
48399042015305183,
42121767918373207,
48680588261647047,
42364691251894624,
61593328231860281,
42420843674761578,
37844169339306496,
39836466800705538,
52057215045393289,
40294001183742182,
37070009856154723,
37315646807701568,
41465455311081779,
42962781222537360,
40483056280143927,
36101392255420819,
51369642140201214,
39410406402173223,
44069409794712617,
43175175953209462,
54659879335506529,
38391811498221791,
37932249216987544,
52023608315607382,
48487028719663104,
43188820644778208,
43261310259630188,
37039301455773999,
51900453524965788,
43206410213582906,
36031453045316486,
41538716327227800,
43350294113599488,
42668800989987326,
41397952816198049,
43332210254248347,
41573257489213753,
43347152298905605,
36033969917594110,
37109670200586657,
41485956695476644,
46746056066818455,
52023608717674496,
43364741246955591,
43471034355863862,
40878701612630023,
60714224632371624,
43417516009933076,
43526267513651209,
43507290342425379,
39670474879291595,
36085241492178956,
46622895569195008,
43540660477583509,
36155575902216195,
43558256132319232,
43594934314151940,
43435143498564393,
36030576943495777,
39709274885716397,
43646491940448256,
39674085186039808,
42557312296454576]

def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 11 c_P (by decide +kernel)



theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 4 (fun x : Fin 4 → Bool => (64136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t →
    4 ≤ t :=
  size_of_unsat2 4 3 fn rows (by decide) unsat

end CoreLower

theorem core_agrees : ∀ x : Fin 4 → Bool, state4 x = CoreLower.fn x := by decide +kernel

theorem lower : ∀ t : ℕ, HasCircuitSize 8 target t → 8 ≤ t := by
  intro t ht
  by_contra hl
  obtain ⟨C, hfan, hsize, heval⟩ := ht
  have hbudget : HasCircuitSize 8 target 7 := ⟨C, hfan, by omega, heval⟩
  have h8 : HasCircuitSize 8 state8 7 := relabel_size permute target 7 hbudget
  have h7 : HasCircuitSize 7 state7 6 := by
    apply gate_elim 7 state8 true 6 _ _ h8
    · exact ⟨![true, true, false, false, false, true, false, false], by decide +kernel⟩
    · exact ⟨![false, false, false, false, false, false, false], ![true, true, false, false, false, true, false], by decide +kernel⟩
  have h6 : HasCircuitSize 6 state6 5 := by
    apply gate_elim 6 state7 true 5 _ _ h7
    · exact ⟨![true, false, false, true, true, true, false], by decide +kernel⟩
    · exact ⟨![false, false, false, false, false, false], ![true, true, false, false, false, true], by decide +kernel⟩
  have h5 : HasCircuitSize 5 state5 4 := by
    apply gate_elim 5 state6 true 4 _ _ h6
    · exact ⟨![true, true, false, false, false, false], by decide +kernel⟩
    · exact ⟨![false, false, false, false, false], ![true, true, false, false, false], by decide +kernel⟩
  have h4 : HasCircuitSize 4 state4 3 := by
    apply gate_elim 4 state5 true 3 _ _ h5
    · exact ⟨![true, false, false, true, false], by decide +kernel⟩
    · exact ⟨![false, false, false, false], ![true, true, false, false], by decide +kernel⟩
  rw [funext core_agrees] at h4
  exact (by omega : ¬ 4 ≤ 3) (CoreLower.lower 3 h4)

end PEqualNP.Outside.V_meta_110386__k8

theorem PEqualNP.Outside.V_meta_110386__k8 :
  (PEqualNP.MetaComplexity.HasCircuitSize 8 (fun x : Fin 8 → Bool => (0xAAAA0000888000008080000080800000AAAA0000808000008080000080800000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 8 (fun x : Fin 8 → Bool => (0xAAAA0000888000008080000080800000AAAA0000808000008080000080800000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_110386__k8.witness, PEqualNP.Outside.V_meta_110386__k8.lower⟩
