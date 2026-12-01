import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.V_meta_110385__k8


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

def target (x : Fin 8 → Bool) : Bool := (0xAA88AA88AA808080000000000000000000000000000000000000000000000000 : ℕ).testBit (tableIndex x)

def permute : Fin 8 → Fin 8 := ![7, 0, 6, 1, 2, 3, 5, 4]

def state8 (x : Fin 8 → Bool) : Bool := target (x ∘ permute)

def state7 (x : Fin 7 → Bool) : Bool := state8 (Fin.snoc x true)

def state6 (x : Fin 6 → Bool) : Bool := state7 (Fin.snoc x false)

def state5 (x : Fin 5 → Bool) : Bool := state6 (Fin.snoc x true)

def state4 (x : Fin 4 → Bool) : Bool := state5 (Fin.snoc x true)

def witnessCircuit : Circuit :=
  ⟨[⟨.or, [2, 5]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [10, 3]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.and, [12, 7]⟩,
    ⟨.and, [13, 6]⟩,
    ⟨.and, [14, 0]⟩], 15⟩

set_option maxHeartbeats 1000000 in
theorem witness : HasCircuitSize 8 target 8 := by
  refine ⟨witnessCircuit, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [witnessCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

namespace CoreLower
open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN


def fn (x : Fin 4 → Bool) : Bool := (61120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)


def rows : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]


def F : List (List ℕ) := enc2 4 3 (rowFun 4 fn) rows

def c_Kw_0 : List Nat := [
36116792321511425,
36204796222388230,
36275087678136331,
36028797018963968,
36310271995674639,
36345456367763473,
36398232925937683,
36433417298030592,
36486193856170008,
36028797018963995,
36521378228207616,
36574154786402333,
36028797019029504,
36028797018963968,
36028797019031552,
36028797018963968,
36028797018963968,
36626931344474112,
36029123591741475,
36028797019043840,
36732484460740608,
36028797018963968,
36028797019050025,
36785261018873856,
36802853204918272,
36028797019056128,
36891226649227264,
36029235105730560,
36028797018963968,
36029243695562752,
36979230331895808,
37013959437451319,
36028797019080704,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
37049143809540096,
37120036791506944,
36028797291724863,
36028797018964034,
36028797018964035,
37242657856028740,
36028797018963968,
36029398314385408,
37277842228117504,
36028797320953856,
36028797018963968,
36028797019113472,
37366447403434058,
36028797346119757,
37436850507350016,
36028797019129856,
36029509983703040,
37524854387245056,
37559317205004288,
36028797018963968,
36028797018964056,
36028797018963968,
36028797018963968,
37594501576916992,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36029578703011930,
36029587292946432,
36028797018963968,
36028797018963968,
36028797018963968,
36028797409034240,
36028797413228544,
36029613062750208,
36028797018963968,
36029621652684800,
36028797019162624,
36028797430005760,
36028797018963968,
36029647422488576,
36028797018963968,
36028797018963968,
36028797018963968,
36029682210252900,
36028797018964072,
36028797459365888,
37893568739672064,
36028797018963968,
36028797018963968,
36029716141965312,
36028797018963968,
36028797471948800,
36028797484757101,
36028797018963968,
37999121855938560,
38016714041982976,
36029785339592704,
36028797505503232,
36028797018964085,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36029836904609910,
36028797018963968,
38175043716382720,
36028797019215872,
36029862170853376,
36028797019219968,
36028797547446272,
36028797018963968,
36028797019224064,
36028797018964096,
36028797018964097,
38315781204738048,
38350965577095168,
36028797576806400,
36028797018963968,
36028797019238400,
36028797585195008,
38438926507327488,
38474110879137930,
36028797018963968,
36029999609806848,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36030008199741440,
36028797019254784,
36030043163752448,
36030051149414400,
36028797018963968,
36028797635526656,
36028797018963968,
36028797019267072,
36028797018963968,
38685217111978133,
38702809297715200,
36028797018964121,
36030137049077914,
36030145638694912,
36028797681664000,
36028797685858304,
36028797690052608,
36028797694246912,
36028797698441216,
36028797707163648,
36028797018963968,
36028797018963968,
36028797018963968,
36028797019301888,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
38984284274768038,
36028797732341760,
36030275204939776,
36028797018963968,
36028797749127168,
36028797018963968,
36028797018964143,
39125021762781184,
36028797018964145,
36030326027321344,
39177798320914432,
36028797778133172,
36028797782327296,
36028797019338752,
36028797019340800,
36028797019345081,
39353720970270720,
39371312367403008,
36028797019357375,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
39424088925536256,
36030463466274816,
36030490058561536,
36028797019371718,
36028797866625224,
39600010785980416,
36028797019384012,
36030566545489920,
36028797018963968,
39707351476862976,
36028797018963968,
36028797019394048,
39760152936579072,
36030626675032064,
36030653347049472,
36028797018963968,
39883358368432345,
36028797018964188,
36028797019418845,
39988963024306399,
40004631065001984,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018964195,
36028797018963968,
36028797018963968,
36028797018963968,
40039815437090816,
36028797018964197,
40112169420849152,
36028798005104873,
40215737298020588,
40233329483579392,
36030867193200880,
36030875783135232,
40340978543886579,
36030910142873600,
36030918732808192,
36030927322742784,
40409251344023552,
36028797018963968,
36028797018963968,
36028797018964218,
36028797018963968,
36030953092546560,
40497212274764028,
36028798097424639,
36031040082942210,
40692995167105024,
40745796391403786,
40816199495872781,
40904204529209617,
36028797019535638,
40954609111400448,
41045010770612505,
41133014671489310,
36028797019562275,
41183307529977856,
41236085326032896,
36028797019574569,
41326623252807680,
36031418224703790,
36028797018963968,
36028798302420992,
41449827430563840,
41499966879412533,
36031494259067192,
36031512759500800,
36028797018963968,
36028797018963968,
36028797018963968,
41605519995043840,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797019617598,
36028797018963968,
36028797018963968,
36028797018963968,
41696239636447232,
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
57440583382137154,
40190921981413618,
37895807168894133,
40538427609669897,
57405310398644280,
40110236779176104,
57317320342928573,
41693486017812711,
36029717501435359,
41573128449489218,
41766106537005056,
40668453970903555,
57388485427198279,
41711076068966633,
36034871483129022,
48504492599406915,
41853860096645120,
40261351204979399,
57388485427218764,
41711076106725617,
36034948813528254,
48680457443078467,
41941889746343936,
40384496507290320,
57388485427237201,
41711076161261816,
36035086273465534,
44880588228129091,
41811946063791533,
41573130347113153,
40679174230464836,
41537454658311546,
41175293668524154,
41467317825644849,
36117643597662409,
51915039686267182,
36041280312748230,
41945845996648770,
48398913166254800,
40677456298498373,
41537454658311546,
41210529605390460,
37877730196930867,
39512977577294045,
41394921840161670,
36041280321138693,
41945880364775746,
48398913166254800,
42014479621937477,
41502257682334199,
38448461867763980,
37877764556672097,
39512977577294045,
41397086503678854,
61593189710665788,
48592480463630336,
41782362338916687,
60695310917839551,
40712726272133388,
44880589320902967,
36173891039643989,
55698016744774140,
36064884252948691,
41361896053813356,
37104558786840887,
36029288088086837,
40658506556991831,
42117915688482816,
40597655818076623,
61593189690114395,
41398838949247298,
44915430062119224,
41363602934847789,
44130498368258559,
43999064262103040,
38143785444456566,
37049600539900363,
42117953990165133,
51018762963040719,
36629104738492582,
40585483520121087,
37809516650047587,
40602801675645385,
41538158949457927,
41697880427201415,
48627674260336095,
42086798273708368,
61593190792874041,
39781533552435504,
52233119767905171,
37383903473641701,
47833895386907289,
36046845936752730,
51282789316010038,
36847341283260604,
40480050662963455,
36103118593202230,
44141038231165188,
61593189690362539,
39424588364091449,
44054734776162656,
40658505477005770,
41449382042134834,
42238874139339009,
47838508040411597,
46642488421960301,
40658505715859456,
38043515126628462,
43998980832705582,
38003047939332204,
40623372874627527,
39160652815784288,
40480010284684128,
36963373531273264,
37051318547783937,
41505147042291972,
48627674260334592,
41803433543584088,
46866257479643841,
40714022779277523,
36154116460246395,
41595358292914214,
39708304960252109,
36048124384487602,
50173029635868726,
38514913783152665,
55451627012026371,
38587438720884736,
39688050514727516,
36030603485989070,
36440435938916508,
42291641872074957,
36030601769681712,
36083334623156249,
51919763731274085,
41430114852546560,
37051798355806267,
41482418955940143,
37119573747292426,
50243415559916122,
36028840585205901,
37843025808324966,
41998699882087303,
48698060217944796,
41752297580417357,
45038977220788539,
37090402646763850,
41465307772082483,
36119448067340346,
55434647198363958,
37356063054653561,
47711147096709734,
39921996252627164,
52250719507731552,
37602508349337687,
48027875240518264,
37408856809040225,
39742936002876008,
36757429794388221,
39673114782704474,
36046845252110656,
47570751293059126,
39644696152285310,
46743034830148493,
42309286236452932,
50155409167620299,
38597282544300046,
36171296949665797,
41573127353547364,
37104540545816636,
41538158998966581,
40526857254842373,
46619825623525787,
40799742314747914,
36099165776013717,
37673478033221784,
42362037250218391,
46853292299591886,
37087035374175111,
41465307772082483,
36119448067340346,
39742936002875702,
42279194465417469,
39582445230307337,
38516270363645961,
42379576202278915,
51915426870972673,
48909192195108864,
41893181135425873,
41573130300963530,
41873802287761752,
41430116513503945,
37051798355806267,
41482418955940143,
38166927043121214,
46831047329354381,
39904782221234387,
55733946364898200,
37567238065418378,
47147827012770414,
42244697617555684,
46866257479643597,
36767730026404106,
51352049945764700,
36046845252110657,
47641145823823926,
39715099268792449,
46813429360915345,
36224082103179335,
50349046014974755,
38773221612329101,
40603265125056521,
48909189193152615,
41893181135425873,
45038979930274506,
42065177432676677,
41430115473348013,
37051798355806267,
41482418955940143,
38166927043121214,
46831047329354381,
39904782221234387,
55733946364898200,
37567238065418378,
47147827012770414,
42244697617555684,
40517880718758349,
41009601889962345,
44070876081611205,
40605883567069470,
48398912718649447,
39443941712462171,
37052256104991823,
36629104738082985,
40585483520121087,
36033181673807876,
41782362338089285,
48698060184382143,
42139574831845713,
44176957369924096,
37086948359764026,
37877652887038259,
37122175455054174,
37823217633184346,
39748600357615810,
55733947623466074,
40047822210126048,
46831046234459244,
38461844810416260,
47147825712249502,
42418721994920076,
44035717470943492,
36155886318536993,
36031478173481325,
41899477586311514,
45038980001596106,
41099239044536645,
44106103411771847,
39723655525982215,
52215502638324626,
38353620177614921,
41430320968538776,
36893477037607093,
51899192339225191,
44176957579595776,
41782362340419927,
48469301598503615,
42139463145896267,
37948047426726400,
41099239044532528,
44106103411771847,
42450444362866695,
55434662289346663,
39678171454130376,
47517537743065999,
37262870253762625,
51018792523958579,
37142276036210693,
42098102296553839,
40515097579292935,
36101390707722275,
41781445638871408,
48592478752350911,
42139471740035406,
40623502596426240,
39002813595560303,
37877664803179148,
39820687090855938,
47711147121896540,
39218738529357957,
51353218198125409,
36910614132029486,
42520349115527421,
36033970765500623,
36369946317437071,
36188367087528746,
36028823459866772,
39724926487239026,
50350150720371309,
36523122078884000,
39654575606601933,
46953596974203492,
36190176121404009,
38685251471415666,
39600185978166061,
39708759370917904,
43261375917774202,
40887703265941516,
36188365351594389,
40482825300656134,
36029683087888439,
41945923325415757,
48504493751065296,
42585143022864716,
36153171567440081,
39798850950316252,
52109861533676436,
36792631351783499,
47676347358999390,
39644747708670078,
46743034855328653,
36224082149320776,
50472234275351331,
38843590369101968,
43178269868032003,
46955332122978712,
40500743806911866,
53974210615236819,
40782166577537027,
37001565734711699,
41799034474183117,
54571856611171009,
39535260578103362,
37001582919015505,
41816626660227533,
51967903838952131,
39081755111653481,
37001617282951824,
41851811032316365,
52038298352933575,
39134566046310506,
44139268817552020,
41886995404405338,
48698060192772810,
40499009133730058,
52215497995090131,
37408856809365589,
46831047329354344,
42666266826303863,
36190176989121123,
38579698355149170,
39600125840233253,
36964438477531150,
48592478303428711,
42102500707696976,
47816751777769735,
39165910407368915,
40480010284684128,
36963373531273264,
44123428986298625,
42128176003940410,
44035683111197135,
36155886301759773,
39688446092507517,
36031030834608134,
41945923325415757,
48469300789041872,
40509265069615434,
46936686370152659,
39728447817031894,
51088045855890322,
39056432470609961,
36190178880352912,
38254913452513650,
51986644944815188,
37247872233400525,
50262141634384481,
36083317397153806,
41781445638961534,
48592484607595199,
41752443647058254,
40658505715859771,
41855789193587031,
45038979972227783,
42468045462337871,
41537763048567045,
39906947228274898,
41465419432872856,
36119395412052051,
60712921491175734,
37529424560861259,
39742930147375724,
36046846061611380,
44142042842638390,
36101357795023228,
51193642953560320,
40993703083256088,
47676347367389641,
38307724383899655,
52057052511698008,
37283581082241233,
55698023229047395,
42281918125209969,
46919064568434697,
38658786549833728,
43224820565195763,
42610018441017436,
42766845647788852,
48434105680670775,
41734774130612553,
48680459362252907,
39514310456639835,
37858401980248173,
39693718950967515,
55505102089487447,
38202128624552061,
51071577471283855,
39273155920578732,
40515140528976741,
36101390770636842,
36036547719879040,
41928236624910665,
45038983285707471,
41857850695440708,
37948047426726599,
39671272891955582,
41537763878777743,
39549888859257050,
51986654788979593,
37139767641081923,
46672636541172315,
36422731475523593,
36118003527746351,
39638502282893465,
48592478304743677,
41822829573949784,
48680459370644163,
41733064802367810,
48539687514159211,
42749949221919045,
52057057058099303,
39866583501871174,
51951444672285591,
37215265406679105,
37069898391759153,
36996813932312959,
55786018770908009,
36825788697071841,
55645221119431521,
40713593043062996,
46637428094008699,
36209933254932623,
43120770657841955,
40796322999060624,
53868596526317973,
37738752744878243,
51899123703493015,
48434108644870144,
41741577321085263,
48539687514159211,
42133776646134085,
48733253146405376,
36046863257950576,
37844073994137652,
37268076340920322,
52197889912963379,
37180063842150481,
41394993092778287,
40713498502213637,
39742930995094907,
36825694138808463,
47729133408598881,
38483689211234494,
52250729121227875,
42789539765497931,
39652813974538443,
36581112714696715,
36118029297550135,
39673703834851490,
41822872527700870,
48680459370644163,
41733064802367810,
48539687514159211,
42749949221919045,
52057057058099303,
39866583501871174,
51951444672285591,
37215265406679105,
60712920262125873,
38549659618957567,
47059857471639559,
36369946318673991,
43120787921634090,
38632518467758353,
36063983098695685,
37761653802844166,
41816630012500356,
48680459370644163,
41733064802367810,
48539687514159211,
39513829596059973,
37858401980248173,
41379458981853391,
41465482146402617,
39602613810645192,
41482418921806731,
42585143022639167,
39600157700387025,
39603352283539474,
41817117296690054,
48680459370644163,
41731372492978498,
48539687514159211,
42139488924094797,
44176952378706432,
42749949224249687,
52057057058099303,
39866583501871174,
51951444672285591,
37215265406679105,
46778233877702961,
42819458772326788,
36999657444573437,
38549659618222081,
40623504030306311,
42791266103664653,
52126291515968103,
38888301234491392,
52267134847558255,
39996179321913522,
43998977506509922,
38478071297103980,
54889264793907872,
36103091846121528,
42892148072265982,
41699521020822406,
48434106128279007,
41928288177101129,
37034507882867407,
42102500707696976,
41537763048567047,
42749520438110574,
51951443812290663,
39871719877138635,
41394990559136663,
36119412579342406,
60712921491175734,
38549728372389956,
39708760243433479,
42819827513014655,
50299393664620797,
36083318965422230,
50472225660235980,
38843563965950098,
55733956217317997,
39326009833877642,
40550445168567342,
42716043936688241,
51900298906139015,
42889750856351802,
36031435777366918,
41468167194423686,
42978238276579328,
42193811891290425,
51900298906562956,
42924935249422700,
41468168212592945,
41748896242321803,
36040850366540091,
46622721522528652,
51900300206565376,
43012895332401214,
45004219820413238,
43012894917167402,
43103553502085430,
40491673435766791,
60714052833679763,
43030488789328126,
36036658508332411,
39782067256648080,
37932189087476118,
46851488447095118,
41485788735383552,
43171227141718092,
43224681017011093,
39744210018398416,
43100934801379727,
50387081436643335,
38509312431106205,
39635281908878114,
43083264500224003,
43262661702217737,
40905312635230483,
43259238738866583,
43225798127124686,
39656317808875932,
43259188898228235,
36028824525258958,
38514468067023260,
50352384102115743,
36032371083131287,
43083308313090462,
17592216227849]

def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 11 c_P (by decide +kernel)



theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 4 (fun x : Fin 4 → Bool => (61120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t →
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
    · exact ⟨![false, true, true, false, true, true, false, false], by decide +kernel⟩
    · exact ⟨![false, false, false, false, false, false, false], ![false, true, true, false, true, true, false], by decide +kernel⟩
  have h6 : HasCircuitSize 6 state6 5 := by
    apply gate_elim 6 state7 false 5 _ _ h7
    · exact ⟨![true, false, false, false, true, true, false], by decide +kernel⟩
    · exact ⟨![false, false, false, false, false, false], ![false, true, true, false, true, true], by decide +kernel⟩
  have h5 : HasCircuitSize 5 state5 4 := by
    apply gate_elim 5 state6 true 4 _ _ h6
    · exact ⟨![false, true, true, false, true, false], by decide +kernel⟩
    · exact ⟨![false, false, false, false, false], ![false, true, true, false, true], by decide +kernel⟩
  have h4 : HasCircuitSize 4 state4 3 := by
    apply gate_elim 4 state5 true 3 _ _ h5
    · exact ⟨![false, true, true, false, false], by decide +kernel⟩
    · exact ⟨![false, false, false, false], ![false, true, true, false], by decide +kernel⟩
  rw [funext core_agrees] at h4
  exact (by omega : ¬ 4 ≤ 3) (CoreLower.lower 3 h4)

end PEqualNP.Outside.V_meta_110385__k8

theorem PEqualNP.Outside.V_meta_110385__k8 :
  (PEqualNP.MetaComplexity.HasCircuitSize 8 (fun x : Fin 8 → Bool => (0xAA88AA88AA808080000000000000000000000000000000000000000000000000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 8 (fun x : Fin 8 → Bool => (0xAA88AA88AA808080000000000000000000000000000000000000000000000000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_110385__k8.witness, PEqualNP.Outside.V_meta_110385__k8.lower⟩
