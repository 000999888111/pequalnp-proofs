import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_127540__k13_aux

def readPacked : List Nat → Nat
  | [] => 0
  | w :: ws => w + (readPacked ws <<< 60)

namespace Core127540

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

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

section Support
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

end Support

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

theorem gate_elim_neutral (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∀ b : Bool, ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ (s' : ℕ), s' + 1 ≤ s ∧
      HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y true)) s' := by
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
  have hon : C.output ≠ n := by
    intro e
    apply hout true true
    rw [e, elim_getD n n _ gs _ (by simp [initStats])]
    exact initStats_last n true
  have hread : ∃ g ∈ gs, n ∈ g.inputs := by
    by_contra h
    push Not at h
    exact supp_noread n gs (inputSupps (n + 1)) h (inputSupps_noread n) C.output hon hsupp
  have hb := elim_len_lt n n gs (initStats n true, []) hnok (by simp [initStats])
    ⟨true, initStats_last n true⟩ hread
  have hsaved : (elim n gs (initStats n true, [])).2.length + 1 ≤ gs.length := by simpa using hb
  cases hst : (elim n gs (initStats n true, [])).1.getD C.output (Stat.const false) with
  | const c => exact absurd hst (hout true c)
  | wire j =>
    refine ⟨(elim n gs (initStats n true, [])).2.length, by omega,
      ⟨(elim n gs (initStats n true, [])).2, j⟩, elim_ok n gs _ (by simp), le_refl _, ?_⟩
    intro y
    have := hval true y
    rw [hst] at this
    exact this

def big (x : Fin 6 → Bool) : Bool := (4255921374638396912 : ℕ).testBit (tableIndex x)
def core (x : Fin 5 → Bool) : Bool := (990908912 : ℕ).testBit (tableIndex x)

theorem neutral_slice : ∀ y : Fin 5 → Bool, big (Fin.snoc y true) = core y := by decide +kernel

theorem shrink {s : ℕ} (h : HasCircuitSize 6 big s) :
    ∃ t, t + 1 ≤ s ∧ HasCircuitSize 5 core t := by
  have dep : ∃ x : Fin 6 → Bool,
      big (Function.update x (Fin.last 5) (!x (Fin.last 5))) ≠ big x :=
    ⟨fun i => (10 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∀ b : Bool, ∃ y z : Fin 5 → Bool, big (Fin.snoc y b) ≠ big (Fin.snoc z b) := by
    intro b
    cases b <;> exact ⟨fun i => (4 : ℕ).testBit i.val, fun _ => false, by decide +kernel⟩
  obtain ⟨t, ht, hc⟩ := gate_elim_neutral 5 big s dep nc h
  exact ⟨t, ht, funext neutral_slice ▸ hc⟩

end Core127540

namespace Upper127540
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def bigWitness : Circuit := ⟨[⟨.and, [1, 5]⟩,
  ⟨.or, [2, 3]⟩,
  ⟨.or, [0, 6]⟩,
  ⟨.or, [3, 4]⟩,
  ⟨.and, [6, 2]⟩,
  ⟨.and, [3, 4]⟩,
  ⟨.and, [0, 11]⟩,
  ⟨.not, [12]⟩,
  ⟨.or, [10, 13]⟩,
  ⟨.and, [9, 14]⟩,
  ⟨.and, [8, 15]⟩,
  ⟨.not, [16]⟩,
  ⟨.and, [7, 17]⟩], 18⟩
theorem bigUpper : HasCircuitSize 6 (fun x : Fin 6 → Bool => (4255921374638396912 : ℕ).testBit (tableIndex x)) 13 := by
  refine ⟨bigWitness, ?_, by decide +kernel, by decide +kernel⟩
  simp [FanInTwo, bigWitness]
end Upper127540

namespace Step127540Sens

namespace CircuitNormalization

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def gateOut (d : Nat) (conj : Bool) (a b : Nat) : Nat :=
  if conj then (a &&& b) &&& d else (a ||| b) &&& d

def inverter (d a : Nat) : Nat := d ^^^ (d &&& a)

def Valid (d a : Nat) : Prop := a &&& d = a

def Nonconstant (d a : Nat) : Prop := a ≠ 0 ∧ a ≠ d

def optional (s : Finset Nat) (keep : Bool) (a : Nat) : Finset Nat :=
  if keep then insert a s else s

inductive Run (d out : Nat) : Nat → Finset Nat → Prop
  | done : Run d out 0 {out}
  | unary {s : Nat} {tail : Finset Nat} (a : Nat) (keep : Bool)
      (notTail : a ∉ tail) (fresh : inverter d a ∉ insert a tail)
      (useful : Nonconstant d (inverter d a))
      (child : Run d out s (insert (inverter d a) (optional tail keep a))) :
      Run d out (s+1) (insert a tail)
  | binary {s : Nat} {tail : Finset Nat} (a b : Nat) (conj ka kb : Bool)
      (distinct : a ≠ b) (aNew : a ∉ tail) (bNew : b ∉ tail)
      (fresh : gateOut d conj a b ∉ insert a (insert b tail))
      (useful : Nonconstant d (gateOut d conj a b))
      (child : Run d out s (insert (gateOut d conj a b) (optional (optional tail kb b) ka a))) :
      Run d out (s+1) (insert a (insert b tail))

inductive Read (d : Nat) (bank : List Nat) : Nat → Prop
  | zero : Read d bank 0
  | full : Read d bank d
  | mem {a : Nat} : a ∈ bank → Read d bank a

theorem Read.old {d v : Nat} {bank : List Nat} (r : Read d bank v)
    (nc : Nonconstant d v) : v ∈ bank := by
  cases r with
  | zero => exact (nc.1 rfl).elim
  | full => exact (nc.2 rfl).elim
  | mem h => exact h

theorem Read.valid {d v : Nat} {bank : List Nat} (r : Read d bank v)
    (all : ∀ x ∈ bank, Valid d x) : Valid d v := by
  cases r with
  | zero => simp [Valid]
  | full => simp [Valid]
  | mem hv => exact all _ hv

theorem gate_valid (d a b : Nat) (conj : Bool) : Valid d (gateOut d conj a b) := by
  cases conj <;> simp [Valid, gateOut, Nat.and_assoc, Nat.and_self]

theorem not_valid (d a : Nat) : Valid d (inverter d a) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Valid, inverter, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> cases a.testBit i <;> decide

theorem inverter_const {d a : Nat} (nc : Nonconstant d (inverter d a)) : Nonconstant d a := by
  constructor
  · intro e
    apply nc.2
    simp [e, inverter]
  · intro e
    apply nc.1
    simp [e, inverter]

private theorem or_full (d a : Nat) : (d ||| a) &&& d = d := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem gate_simplify {d a b : Nat} (cmp : Bool) (ha : Valid d a) (hb : Valid d b) :
    Nonconstant d (gateOut d cmp a b) →
    a = 0 ∨ a = d ∨ b = 0 ∨ b = d ∨ a = b →
    gateOut d cmp a b = a ∨ gateOut d cmp a b = b := by
  unfold Valid at ha hb
  intro nc h
  rcases h with h | h | h | h | h
  · subst a
    cases cmp
    · exact Or.inr (by simpa [gateOut] using hb)
    · exact (nc.1 (by simp [gateOut])).elim
  · subst a
    cases cmp
    · exact (nc.2 (by simp [gateOut, or_full])).elim
    · exact Or.inr (by rw [gateOut, if_pos rfl, Nat.and_comm d b, hb, hb])
  · subst b
    cases cmp
    · exact Or.inl (by simpa [gateOut] using ha)
    · exact (nc.1 (by simp [gateOut])).elim
  · subst b
    cases cmp
    · exact (nc.2 (by simp [gateOut, Nat.or_comm a d, or_full])).elim
    · exact Or.inl (by simpa [gateOut] using ha)
  · subst b
    cases cmp <;> exact Or.inl (by simpa [gateOut] using ha)

inductive Step (d : Nat) (old : List Nat) : Nat → Prop
  | existing {a : Nat} : Read d old a → Step d old a
  | unary {a : Nat} : Read d old a → Step d old (inverter d a)
  | binary {a b : Nat} (conj : Bool) : Read d old a → Read d old b → Step d old (gateOut d conj a b)

theorem Step.valid {d z : Nat} {bank : List Nat} (h : Step d bank z)
    (all : ∀ x ∈ bank, Valid d x) : Valid d z := by
  cases h with
  | existing a => exact a.valid all
  | unary a => exact not_valid _ _
  | binary conj a b => exact gate_valid _ _ _ _

private theorem rebuild {S : Finset Nat} {a z : Nat} (hz : z ∈ S) (ha : a ≠ z) :
    optional ((S.erase z).erase a) (decide (a ∈ S)) a = S.erase z := by
  ext x
  by_cases i : a ∈ S
  · by_cases e : x = a
    · subst x
      simp [optional, i, ha]
    · simp [optional, i, e]
  · have no : a ∉ S.erase z := fun hm => i (Finset.mem_of_mem_erase hm)
    simp [optional, i, Finset.erase_eq_of_notMem no]

theorem pull {d target z s : Nat} {bank : List Nat} {S : Finset Nat}
    (all : ∀ a ∈ bank, Valid d a)
    (h : Step d bank z)
    (contains : ∀ x ∈ S, x ∈ z :: bank)
    (nz : ∀ x ∈ S, Nonconstant d x)
    (run : Run d target s S) :
    ∃ q R, q ≤ s+1 ∧ (∀ x ∈ R, x ∈ bank) ∧
      (∀ x ∈ R, Nonconstant d x) ∧ Run d target q R := by
  by_cases old : z ∈ bank
  · exact ⟨s, S, by omega, fun x hx => by
      rcases List.mem_cons.mp (contains x hx) with rfl | hm
      · exact old
      · exact hm, nz, run⟩
  by_cases active : z ∈ S
  · have useful := nz z active
    have prev (w : Nat) (hw : w ∈ S.erase z) : w ∈ bank := by
      rcases List.mem_cons.mp (contains w (Finset.mem_of_mem_erase hw)) with eq | hm
      · exact ((Finset.mem_erase.mp hw).1 eq).elim
      · exact hm
    cases h with
    | existing r => exact (old (r.old useful)).elim
    | unary r =>
      rename_i a
      have nna := inverter_const useful
      have ma := r.old nna
      have az : a ≠ inverter d a := fun eq => old ((congrArg (fun x : Nat => x ∈ bank) eq).mp ma)
      let R := (S.erase (inverter d a)).erase a
      refine ⟨s+1, insert a R, le_rfl, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hi
        · exact ma
        · exact prev x (Finset.mem_of_mem_erase hi)
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hi
        · exact nna
        · exact nz _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))
      · refine Run.unary a (decide (a ∈ S)) (by simp [R]) (by simp [R, Ne.symm az]) useful ?_
        rw [show optional R (decide (a ∈ S)) a = S.erase (inverter d a) from rebuild active az,
          Finset.insert_erase active]
        exact run
    | binary cmp ra rb =>
      rename_i a b
      have va := ra.valid all
      have vb := rb.valid all
      have clean : ¬ (a = 0 ∨ a = d ∨ b = 0 ∨ b = d ∨ a = b) := by
        intro hs
        rcases gate_simplify cmp va vb useful hs with eq | eq
        · have na : Nonconstant d a := eq ▸ useful
          exact old (eq.symm ▸ ra.old na)
        · have nb : Nonconstant d b := eq ▸ useful
          exact old (eq.symm ▸ rb.old nb)
      push Not at clean
      have ma := ra.old ⟨clean.1, clean.2.1⟩
      have mb := rb.old ⟨clean.2.2.1, clean.2.2.2.1⟩
      let r := gateOut d cmp a b
      have an : a ≠ r := fun eq => old ((congrArg (fun x : Nat => x ∈ bank) eq).mp ma)
      have bn : b ≠ r := fun eq => old ((congrArg (fun x : Nat => x ∈ bank) eq).mp mb)
      let R := ((S.erase r).erase a).erase b
      refine ⟨s+1, insert a (insert b R), le_rfl, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hm
        · exact ma
        rcases Finset.mem_insert.mp hm with rfl | hm
        · exact mb
        exact prev _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hm
        · exact ⟨clean.1, clean.2.1⟩
        rcases Finset.mem_insert.mp hm with rfl | hm
        · exact ⟨clean.2.2.1, clean.2.2.2.1⟩
        exact nz _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm)))
      · refine Run.binary a b cmp (decide (a ∈ S)) (decide (b ∈ S))
          clean.2.2.2.2 (by simp [R]) (by simp [R]) (by simp [R, r, Ne.symm an, Ne.symm bn]) useful ?_
        change Run d target s (insert r (optional (optional R (decide (b ∈ S)) b) (decide (a ∈ S)) a))
        have restoreB : optional R (decide (b ∈ S)) b = (S.erase r).erase a := by
          by_cases hb : b ∈ S
          · have hb' : b ∈ (S.erase r).erase a :=
              Finset.mem_erase.mpr ⟨Ne.symm clean.2.2.2.2, Finset.mem_erase.mpr ⟨bn, hb⟩⟩
            rw [optional, if_pos (by simpa only [decide_eq_true_eq] using hb)]
            exact Finset.insert_erase hb'
          · have absent : b ∉ (S.erase r).erase a := fun hm => hb (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
            simp [optional, hb, R, Finset.erase_eq_of_notMem absent]
        rw [restoreB, rebuild active an, Finset.insert_erase active]
        exact run
  · refine ⟨s, S, by omega, fun x hx => ?_, nz, run⟩
    rcases List.mem_cons.mp (contains x hx) with eq | h
    · exact (active (eq ▸ hx)).elim
    · exact h

end CircuitNormalization

namespace CircuitNormalization

theorem Run.card_le {d out s : Nat} {ws : Finset Nat} (h : Run d out s ws) :
    ws.card ≤ s + 1 := by
  induction h with
  | done => simp
  | unary a keep new fresh _ child ih =>
    have nt : inverter d a ∉ _ := fun hi => fresh (Finset.mem_insert_of_mem hi)
    have na : inverter d a ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    cases keep <;> simp [optional, Finset.card_insert_of_notMem, new, nt, na] at ih ⊢ <;> omega
  | binary a b conj ka kb ab an bn fresh _ child ih =>
    have nt : gateOut d conj a b ∉ _ := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have ha : gateOut d conj a b ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    have hb : gateOut d conj a b ≠ b := fun e => fresh (by rw [e]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    cases ka <;> cases kb <;>
      simp [optional, Finset.card_insert_of_notMem, an, bn, ab, nt, ha, hb] at ih ⊢ <;> omega

theorem Run.agree {d out s : Nat} {ws : Finset Nat} (run : Run d out s ws)
    (p n : Nat) (pd : d.testBit p = d.testBit n)
    (agree : ∀ w ∈ ws, w.testBit p = w.testBit n) :
    out.testBit p = out.testBit n := by
  induction run with
  | done => exact agree _ (Finset.mem_singleton_self _)
  | unary a keep an fresh good child ih =>
    apply ih
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · have h := agree a (Finset.mem_insert_self _ _)
      simp only [inverter, Nat.testBit_xor, Nat.testBit_and, pd, h]
    · apply agree
      cases keep
      · exact Finset.mem_insert_of_mem hz
      · exact hz
  | binary a b conj ka kb ab an bn fresh good child ih =>
    apply ih
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · have ha := agree a (Finset.mem_insert_self _ _)
      have hb := agree b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      cases conj <;> simp [gateOut, Nat.testBit_and, Nat.testBit_or, pd, ha, hb]
    · apply agree
      cases ka <;> cases kb <;> simp only [optional, Bool.false_eq_true, ite_false, ite_true] at hz
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
      · exact Finset.mem_insert_of_mem hz
      · rcases Finset.mem_insert.mp hz with rfl | ht
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht)
      · exact hz

inductive GateHistory (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | raw : GateHistory d roots 0 roots
  | step {p : Nat} {bank : List Nat} {z : Nat} :
      GateHistory d roots p bank → Step d bank z → GateHistory d roots (p + 1) (z :: bank)

theorem GateHistory.valid {d p : Nat} {roots bank : List Nat} (h : GateHistory d roots p bank)
    (raw : ∀ z ∈ roots, Valid d z) : ∀ x ∈ bank, Valid d x := by
  induction h with
  | raw => exact raw
  | step _ new ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | inBank
    · exact new.valid ih
    · exact ih _ inBank

theorem GateHistory.reduce {d p s target : Nat} {roots bank : List Nat} {S : Finset Nat}
    (h : GateHistory d roots p bank) (raw : ∀ z ∈ roots, Valid d z)
    (active : ∀ x ∈ S, x ∈ bank) (nontrivial : ∀ x ∈ S, Nonconstant d x)
    (run : Run d target s S) :
    ∃ q R, q ≤ p + s ∧ (∀ x ∈ R, x ∈ roots) ∧ Run d target q R := by
  induction h generalizing s S with
  | raw => exact ⟨s, S, by simp, active, run⟩
  | step prev new ih =>
    obtain ⟨q, R, cost, support, nt, short⟩ :=
      pull (prev.valid raw) new active nontrivial run
    obtain ⟨r, T, smaller, atRoot, final⟩ := ih support nt short
    exact ⟨r, T, by omega, atRoot, final⟩

end CircuitNormalization

namespace CircuitNormalization

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def maskGate (d : Nat) (w : List Nat) (g : Gate) : Nat :=
  match g.op, g.inputs with
  | .and, [] => d
  | .or, [] => 0
  | .not, l => inverter d (w.getD (l.headD w.length) 0)
  | .and, [i] => w.getD i 0
  | .or, [i] => w.getD i 0
  | .and, i :: j :: _ => gateOut d true (w.getD i 0) (w.getD j 0)
  | .or, i :: j :: _ => gateOut d false (w.getD i 0) (w.getD j 0)
  | _, _ => 0

private theorem read_masked (d : Nat) {w bank : List Nat}
    (inBank : ∀ x ∈ w, x ∈ bank) (i : Nat) : Read d bank (w.getD i 0) := by
  by_cases hi : i < w.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact .mem (inBank _ (List.getElem_mem _))
  · rw [List.getD_eq_default _ _ (by omega)]
    exact .zero

theorem maskGate_step (d : Nat) {w bank : List Nat} (inBank : ∀ x ∈ w, x ∈ bank) (g : Gate) :
    Step d bank (maskGate d w g) := by
  cases op : g.op
  all_goals try exact .existing .zero
  case and =>
    rcases h : g.inputs with _ | ⟨i, _ | ⟨j, js⟩⟩
    · simpa [maskGate, op, h] using (Step.existing Read.full : Step d bank d)
    · simpa [maskGate, op, h] using Step.existing (read_masked d inBank i)
    · simpa [maskGate, op, h] using Step.binary true (read_masked d inBank i) (read_masked d inBank j)
  case or =>
    rcases h : g.inputs with _ | ⟨i, _ | ⟨j, js⟩⟩
    · simpa [maskGate, op, h] using (Step.existing Read.zero : Step d bank 0)
    · simpa [maskGate, op, h] using Step.existing (read_masked d inBank i)
    · simpa [maskGate, op, h] using Step.binary false (read_masked d inBank i) (read_masked d inBank j)
  case not =>
    simpa [maskGate, op] using Step.unary (read_masked d inBank (g.inputs.headD w.length))
  all_goals simpa [maskGate, op] using (Step.existing Read.zero : Step d bank 0)

def maskWires (d : Nat) (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [maskGate d l g]) w

theorem maskWires_process (d : Nat) (raw : List Nat) (gs : List Gate) :
    ∀ {p : Nat} {w bank : List Nat}, GateHistory d raw p bank → (∀ x ∈ w, x ∈ bank) →
    ∃ finished, GateHistory d raw (p + gs.length) finished ∧ (∀ x ∈ maskWires d gs w, x ∈ finished) := by
  induction gs with
  | nil => intro p w bank prev supply; exact ⟨bank, by simpa using prev, supply⟩
  | cons g gs ih =>
    intro p w bank prev supply
    let out := maskGate d w g
    have step : GateHistory d raw (p+1) (out :: bank) := .step prev (maskGate_step d supply g)
    have kept : ∀ x ∈ w ++ [out], x ∈ out :: bank := by
      intro x hx
      rcases List.mem_append.mp hx with hm | h
      · exact List.mem_cons_of_mem _ (supply _ hm)
      · simpa only [List.mem_singleton.mp h] using List.mem_cons_self
    obtain ⟨fin, ready, values⟩ := ih step kept
    refine ⟨fin, ?_, values⟩
    rw [show p + (g :: gs).length = p + 1 + gs.length from by simp; omega]
    exact ready

private theorem readBits (w : Option Nat) (k : Nat) :
    (w.getD 0).testBit k = (w.map (·.testBit k)).getD false := by
  cases w <;> simp

theorem maskGate_bit (d : Nat) (g : Gate) (w : List Nat) (i : Nat) (hi : d.testBit i = true)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) (len : g.inputs.length ≤ 2) :
    (maskGate d w g).testBit i =
      g.op.eval (g.inputs.map fun j => (w.map (·.testBit i)).getD j false) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with op | op | op
  · rcases h : g.inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩
    · simp [maskGate, op, h, GateOp.eval, hi]
    · simp [maskGate, op, h, GateOp.eval, readBits]
    · simp [maskGate, gateOut, op, h, GateOp.eval, Nat.testBit_and, hi, readBits]
    · simp [h] at len
  · rcases h : g.inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩
    · simp [maskGate, op, h, GateOp.eval]
    · simp [maskGate, op, h, GateOp.eval, readBits]
    · simp [maskGate, gateOut, op, h, GateOp.eval, Nat.testBit_and, Nat.testBit_or, hi, readBits]
    · simp [h] at len
  · cases h : g.inputs with
    | nil => simp [maskGate, op, h, GateOp.eval, inverter, List.getD_eq_default, hi]
    | cons a rest => simp [maskGate, op, h, GateOp.eval, inverter, Nat.testBit_xor, Nat.testBit_and, hi, readBits]

theorem maskWires_bits (d : Nat) (gs : List Gate) (w : List Nat) (i : Nat) (hi : d.testBit i = true)
    (fan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (maskWires d gs w).map (·.testBit i) = (⟨gs, 0⟩ : Circuit).wires (w.map (·.testBit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    have good := fan g List.mem_cons_self
    change (maskWires d gs (w ++ [maskGate d w g])).map (·.testBit i) =
      (⟨gs, 0⟩ : Circuit).wires _
    rw [ih _ (fun t ht => fan t (List.mem_cons_of_mem _ ht))]
    simp [maskGate_bit _ _ _ _ hi good.1 good.2]

end CircuitNormalization

namespace CircuitNormalization

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem circuit_run
    {C : Circuit} (fan : FanInTwo C)
    {d out k : Nat} {raw : List Nat} {sample : Fin k → List Bool}
    (domain : ∀ i, d.testBit i = true ↔ i < k)
    (rawValid : ∀ v ∈ raw, Valid d v)
    (rawBits : ∀ i, raw.map (·.testBit i.val) = sample i)
    (target : ∀ i, C.eval (sample i) = out.testBit i.val)
    (masked : Valid d out) (nontrivial : Nonconstant d out) :
    ∃ p S, p ≤ C.size ∧ (∀ x ∈ S, x ∈ raw) ∧ Run d out p S := by
  obtain ⟨bank, arrived, supplies⟩ := maskWires_process d raw C.gates GateHistory.raw (fun _ h => h)
  let root := (maskWires d C.gates raw).getD C.output 0
  have target_eq : root = out := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < k
    · have step := maskWires_bits d C.gates raw i ((domain i).mpr hi) fan
      have output := congrArg (fun ws : List Bool => ws.getD C.output false) step
      rw [rawBits ⟨i, hi⟩] at output
      have bits : ((maskWires d C.gates raw).map (·.testBit i)).getD C.output false = root.testBit i := by
        simp [root, readBits]
      rw [bits] at output
      exact output.trans (target ⟨i, hi⟩)
    · have off : d.testBit i = false := by
        cases e : d.testBit i
        · rfl
        · exact (hi ((domain i).mp e)).elim
      have root_masked : Valid d root := by
        by_cases rvalid : C.output < (maskWires d C.gates raw).length
        · apply arrived.valid rawValid
          apply supplies
          dsimp [root]
          rw [List.getD_eq_getElem _ _ rvalid]
          exact List.getElem_mem _
        · have zero : root = 0 := List.getD_eq_default _ _ (by omega)
          simp [Valid, zero]
      have both (a : Nat) (m : Valid d a) : a.testBit i = false := by
        have h := congrArg (fun a => a.testBit i) m
        simpa [Nat.testBit_and, off] using h.symm
      exact (both _ root_masked).trans (both _ masked).symm
  have root_member : root ∈ bank := by
    by_cases rvalid : C.output < (maskWires d C.gates raw).length
    · apply supplies
      dsimp [root]
      rw [List.getD_eq_getElem _ _ rvalid]
      exact List.getElem_mem _
    · have zero : root = 0 := List.getD_eq_default _ _ (by omega)
      exact (nontrivial.1 (target_eq.symm.trans zero)).elim
  have active : ∀ x ∈ ({out} : Finset Nat), x ∈ bank := by
    intro x hx
    rw [Finset.mem_singleton.mp hx, ← target_eq]
    exact root_member
  have nc : ∀ x ∈ ({out} : Finset Nat), Nonconstant d x := by
    intro x hx
    exact (Finset.mem_singleton.mp hx).symm ▸ nontrivial
  obtain ⟨p, S, cost, atRoot, run⟩ := arrived.reduce rawValid active nc Run.done
  exact ⟨p, S, by simpa [Circuit.size] using cost, atRoot, run⟩

end CircuitNormalization
namespace Petersen1887.LiveSensitivity
open CircuitNormalization
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def Sense (d out : Nat) (src : Finset Nat) (wire row : Nat) : Prop :=
  d.testBit row = true ∧ ∃ q, d.testBit q = true ∧ out.testBit row ≠ out.testBit q ∧
    ∀ t ∈ src, t ≠ wire → t.testBit row = t.testBit q
def Clash (d out : Nat) (src : Finset Nat) (i j : Nat) : Prop :=
  i ≠ j ∧ ∃ x y, Sense d out src i x ∧ Sense d out src j x ∧
    Sense d out src i y ∧ Sense d out src j y ∧
    (i.testBit x ≠ i.testBit y ∨ j.testBit x ≠ j.testBit y)
def Palette (rel : Nat → Nat → Prop) (src : Finset Nat) (k : Nat) : Prop :=
  ∃ c : Nat → Nat, (∀ t ∈ src, c t < k) ∧ ∀ i ∈ src, ∀ j ∈ src, rel i j → c i ≠ c j
private theorem addColor {R : Nat → Nat → Prop} (ir : ∀ i, ¬R i i)
    {S k} (h : Palette R S k) (a : Nat) : Palette R (insert a S) (k+1) := by
  obtain ⟨c,lt,diff⟩ := h
  refine ⟨fun i => if i = a then k else c i, ?_, ?_⟩
  · intro t ht
    by_cases e : t = a
    · simp [e]
    · have mem := (Finset.mem_insert.mp ht).resolve_left e
      simpa [e] using Nat.lt_succ_of_lt (lt t mem)
  · intro i hi j hj hrel
    by_cases x : i = a <;> by_cases y : j = a
    · subst i; subst j; exact (ir a hrel).elim
    · have mem := (Finset.mem_insert.mp hj).resolve_left y
      simpa [x,y] using Nat.ne_of_gt (lt j mem)
    · have mem := (Finset.mem_insert.mp hi).resolve_left x
      simpa [x,y] using Nat.ne_of_lt (lt i mem)
    · simpa [x,y] using diff i ((Finset.mem_insert.mp hi).resolve_left x)
        j ((Finset.mem_insert.mp hj).resolve_left y) hrel
private theorem pullPalette {R Q : Nat → Nat → Prop} {A B : Finset Nat} {k : Nat}
    (mu : Nat → Nat) (mapMem : ∀ i ∈ A, mu i ∈ B)
    (mapEdge : ∀ i ∈ A, ∀ j ∈ A, R i j → Q (mu i) (mu j))
    (h : Palette Q B k) : Palette R A k := by
  obtain ⟨c,lt,diff⟩ := h
  exact ⟨fun i => c (mu i), fun i hi => lt _ (mapMem i hi),
    fun i hi j hj edge => diff _ (mapMem i hi) _ (mapMem j hj) (mapEdge i hi j hj edge)⟩
private theorem vary {d out s S t r q} (run : Run d out s S)
    (dr : d.testBit r = true) (dq : d.testBit q = true) (sep : out.testBit r ≠ out.testBit q)
    (others : ∀ z ∈ S, z ≠ t → z.testBit r = z.testBit q) : t.testBit r ≠ t.testBit q := by
  intro equ
  apply sep
  apply run.agree r q (dr.trans dq.symm)
  intro z hz
  by_cases e : z = t
  · simpa [e] using equ
  · exact others z hz e
private def bop (c a b : Bool) := if c then a && b else a || b
private theorem binary_bit {d a b row} (c) (dr : d.testBit row = true) :
    (gateOut d c a b).testBit row = bop c (a.testBit row) (b.testBit row) := by
  cases c <;> simp [gateOut,bop,dr,Nat.testBit_and,Nat.testBit_or]
private theorem inverter_bit {d a row} (dr : d.testBit row = true) :
    (inverter d a).testBit row = !(a.testBit row) := by
  simp [inverter,dr,Nat.testBit_and,Nat.testBit_xor]
private theorem changeLeft (c x y b : Bool) (h : bop c x b ≠ bop c y b) :
    b = c ∧ bop c x b = x := by
  cases c <;> cases x <;> cases y <;> cases b <;> simp_all [bop]
private theorem changeRight (c a x y : Bool) (h : bop c a x ≠ bop c a y) :
    a = c ∧ bop c a x = x := by
  cases c <;> cases a <;> cases x <;> cases y <;> simp_all [bop]
private theorem opt_mem {tail : Finset Nat} {keep : Bool} {a z : Nat} :
    z ∈ optional tail keep a ↔ z ∈ tail ∨ (keep = true ∧ z = a) := by
  cases keep <;> simp [CircuitNormalization.optional, or_comm]
private def Uold (a : Nat) (tail : Finset Nat) := insert a tail
private def Ukid (d a : Nat) (keep : Bool) (tail : Finset Nat) :=
  insert (inverter d a) (optional tail keep a)
private def Bold (a b : Nat) (tail : Finset Nat) := insert a (insert b tail)
private def Bkid (d a b : Nat) (c ka kb : Bool) (tail : Finset Nat) :=
  insert (gateOut d c a b) (optional (optional tail kb b) ka a)
private theorem binary_members {d a b c ka kb tail v} :
    v ∈ Bkid d a b c ka kb tail ↔
    v = gateOut d c a b ∨ v ∈ tail ∨ (kb = true ∧ v = b) ∨ (ka = true ∧ v = a) := by
  simp only [Bkid,Finset.mem_insert,opt_mem,or_assoc]
private theorem unary_members {d a keep tail v} :
    v ∈ Ukid d a keep tail ↔ v = inverter d a ∨ v ∈ tail ∨ (keep = true ∧ v = a) := by
  simp only [Ukid,Finset.mem_insert,opt_mem]
private theorem mapClash {d out : Nat} {S T K : Finset Nat} (mu : Nat → Nat)
    (inj : ∀ i ∈ K, ∀ j ∈ K, Clash d out S i j → mu i ≠ mu j)
    (forward : ∀ i ∈ K, ∀ p, Sense d out S i p → Sense d out T (mu i) p)
    (bits : ∀ i ∈ K, ∀ p q, Sense d out S i p → Sense d out S i q →
      i.testBit p ≠ i.testBit q → (mu i).testBit p ≠ (mu i).testBit q)
    {i j} (hi : i ∈ K) (hj : j ∈ K) (edge : Clash d out S i j) :
    Clash d out T (mu i) (mu j) := by
  have ne := inj i hi j hj edge
  obtain ⟨_,p,q,ip,jp,iq,jq,diff⟩ := edge
  exact ⟨ne,p,q,forward i hi p ip,forward j hj p jp,forward i hi q iq,forward j hj q jq,
    diff.imp (bits i hi p q ip iq) (bits j hj p q jp jq)⟩
private def umap (d a i : Nat) := if i = a then inverter d a else i
private theorem unarySense {d out a row i tail keep} (an : a ∉ tail)
    (gone : i = a → keep = false) (h : Sense d out (Uold a tail) i row) :
    Sense d out (Ukid d a keep tail) (umap d a i) row := by
  obtain ⟨dr,q,dq,sep,same⟩ := h
  refine ⟨dr,q,dq,sep,?_⟩
  intro z hz ne
  rcases unary_members.mp hz with gz | tz | ⟨kept,az⟩
  · subst z
    by_cases hit : i = a
    · exact (ne (by simp [umap,hit])).elim
    · have base := same a (by simp [Uold]) (Ne.symm hit)
      simp [inverter_bit dr,inverter_bit dq,base]
  · apply same z (Finset.mem_insert_of_mem tz)
    intro e
    subst z
    by_cases hit : i = a
    · exact an (hit ▸ tz)
    · exact ne (by simp [umap,hit])
  · subst z
    apply same a (Finset.mem_insert_self _ _)
    intro h
    have v := gone h.symm
    simp [kept] at v
private theorem unaryCore {d out a tail keep k} (an : a ∉ tail)
    (fresh : inverter d a ∉ Uold a tail)
    (pal : Palette (Clash d out (Ukid d a keep tail)) (Ukid d a keep tail) k) :
    Palette (Clash d out (Uold a tail)) (optional tail (!keep) a) k := by
  let K := optional tail (!keep) a
  have gone (i : Nat) (hi : i ∈ K) : i = a → keep = false := by
    intro eq
    subst i
    rcases opt_mem.mp hi with inT | ⟨dropped,_⟩
    · exact (an inT).elim
    · simpa using dropped
  have old (i : Nat) (hi : i ∈ K) : i ∈ Uold a tail := by
    rcases opt_mem.mp hi with it | ⟨_,it⟩
    · exact Finset.mem_insert_of_mem it
    · exact Finset.mem_insert.mpr (Or.inl it)
  apply pullPalette (umap d a) _ _ pal
  · intro i hi
    by_cases hit : i = a
    · simp [umap,hit,Ukid]
    · have it : i ∈ tail := (opt_mem.mp hi).resolve_right (fun h => hit h.2)
      exact unary_members.mpr (by simp [umap,hit,it])
  · intro i hi j hj edge
    apply mapClash (K:=K) (umap d a) _ _ _ hi hj edge
    · intro u hu v hv ev
      have ne := ev.1
      by_cases ua : u = a <;> by_cases va : v = a
      · exact (ne (ua.trans va.symm)).elim
      · simp [umap,ua,va]
        exact fun eq => fresh (eq ▸ old v hv)
      · simp [umap,ua,va]
        exact fun eq => fresh (eq.symm ▸ old u hu)
      · simpa [umap,ua,va] using ne
    · intro u hu p sp
      exact unarySense an (gone u hu) sp
    · intro u _ p q sp sq diff
      by_cases hit : u = a
      · subst u
        simpa [umap,inverter_bit sp.1,inverter_bit sq.1] using diff
      · simpa [umap,hit] using diff
private def bmap (d a b : Nat) (c : Bool) (i : Nat) :=
  if i = a ∨ i = b then gateOut d c a b else i
private def core (a b : Nat) (ka kb : Bool) (tail : Finset Nat) :=
  optional (optional tail (!kb) b) (!ka) a
private theorem core_mem {a b ka kb tail i} :
    i ∈ core a b ka kb tail ↔ i ∈ tail ∨ (kb = false ∧ i = b) ∨ (ka = false ∧ i = a) := by
  cases ka <;> cases kb <;> simp [core,opt_mem,or_assoc]
private theorem binaryLift {d out a b row i tail c ka kb s} (ab : a ≠ b)
    (an : a ∉ tail) (bn : b ∉ tail) (goneA : i = a → ka = false) (goneB : i = b → kb = false)
    (child : Run d out s (Bkid d a b c ka kb tail)) (h : Sense d out (Bold a b tail) i row) :
    Sense d out (Bkid d a b c ka kb tail) (bmap d a b c i) row ∧
      (bmap d a b c i).testBit row = i.testBit row ∧
      (i = a → b.testBit row = c) ∧ (i = b → a.testBit row = c) := by
  obtain ⟨dr,q,dq,different,same⟩ := h
  have others : ∀ z ∈ Bkid d a b c ka kb tail, z ≠ bmap d a b c i →
      z.testBit row = z.testBit q := by
    intro z hz ne
    rcases binary_members.mp hz with gz | zt | ⟨keep,zb⟩ | ⟨keep,za⟩
    · subst z
      by_cases inside : i = a ∨ i = b
      · exact (ne (by simp [bmap,inside])).elim
      · have ai : a ≠ i := fun e => inside (Or.inl e.symm)
        have bi : b ≠ i := fun e => inside (Or.inr e.symm)
        have ea := same a (by simp [Bold]) ai
        have eb := same b (by simp [Bold]) bi
        simp [binary_bit c dr,binary_bit c dq,ea,eb]
    · apply same z (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem zt))
      intro eq
      subst z
      by_cases inside : i = a ∨ i = b
      · rcases inside with rfl | rfl
        · exact an zt
        · exact bn zt
      · exact ne (by simp [bmap,inside])
    · subst z
      apply same b (by simp [Bold])
      intro bi
      have drop := goneB bi.symm
      simp [keep] at drop
    · subst z
      apply same a (by simp [Bold])
      intro ai
      have drop := goneA ai.symm
      simp [keep] at drop
  refine ⟨⟨dr,q,dq,different,others⟩,?_⟩
  have change := vary child dr dq different others
  by_cases ia : i = a
  · subst i
    have eb := same b (by simp [Bold]) ab.symm
    have g : bop c (a.testBit row) (b.testBit row) ≠ bop c (a.testBit q) (b.testBit row) := by
      simpa [bmap,binary_bit c dr,binary_bit c dq,←eb] using change
    have fact := changeLeft c _ _ _ g
    exact ⟨by simpa [bmap,binary_bit c dr] using fact.2, fun _ => fact.1, fun h => (ab h).elim⟩
  · by_cases ib : i = b
    · subst i
      have ea := same a (by simp [Bold]) ab
      have g : bop c (a.testBit row) (b.testBit row) ≠ bop c (a.testBit row) (b.testBit q) := by
        simpa [bmap,binary_bit c dr,binary_bit c dq,←ea] using change
      have fact := changeRight c _ _ _ g
      exact ⟨by simpa [bmap,binary_bit c dr] using fact.2, fun h => (ia h).elim, fun _ => fact.1⟩
    · exact ⟨by simp [bmap,ia,ib], fun h => (ia h).elim, fun h => (ib h).elim⟩
private theorem binaryCore {d out a b c ka kb tail k s} (ab : a ≠ b)
    (an : a ∉ tail) (bn : b ∉ tail) (fresh : gateOut d c a b ∉ Bold a b tail)
    (child : Run d out s (Bkid d a b c ka kb tail))
    (pal : Palette (Clash d out (Bkid d a b c ka kb tail)) (Bkid d a b c ka kb tail) k) :
    Palette (Clash d out (Bold a b tail)) (core a b ka kb tail) k := by
  let K := core a b ka kb tail
  have before (i : Nat) (hi : i ∈ K) : i ∈ Bold a b tail := by
    rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ti)
    · simp [Bold,eb]
    · simp [Bold,ea]
  have dropA (i : Nat) (hi : i ∈ K) : i = a → ka = false := by
    rintro rfl
    rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨dropped,_⟩
    · exact (an ti).elim
    · exact (ab eb).elim
    · exact dropped
  have dropB (i : Nat) (hi : i ∈ K) : i = b → kb = false := by
    rintro rfl
    rcases core_mem.mp hi with ti | ⟨dropped,_⟩ | ⟨_,ea⟩
    · exact (bn ti).elim
    · exact dropped
    · exact (ab ea.symm).elim
  have other (v w : Nat) (hv : v ∈ K) (ne : v ≠ w) (vi : v = a ∨ v = b)
      (wi : w = a ∨ w = b) {r} (sv : Sense d out (Bold a b tail) v r) : w.testBit r = c := by
    have tr := binaryLift ab an bn (dropA v hv) (dropB v hv) child sv
    rcases vi with va | vb <;> rcases wi with wa | wb
    · exact (ne (va.trans wa.symm)).elim
    · exact wb ▸ tr.2.2.1 va
    · exact wa ▸ tr.2.2.2 vb
    · exact (ne (vb.trans wb.symm)).elim
  apply pullPalette (bmap d a b c) _ _ pal
  · intro i hi
    by_cases inside : i = a ∨ i = b
    · simp [bmap,inside,Bkid]
    · have ti : i ∈ tail := by
        rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
        · exact ti
        · exact (inside (Or.inr eb)).elim
        · exact (inside (Or.inl ea)).elim
      exact binary_members.mpr (by simp [bmap,inside,ti])
  · intro i hi j hj edge
    apply mapClash (K:=K) (bmap d a b c) _ _ _ hi hj edge
    · intro v hv w hw oldEdge
      by_cases vi : v = a ∨ v = b <;> by_cases wi : w = a ∨ w = b
      · obtain ⟨ne,p,q,vp,wp,vq,wq,contr⟩ := oldEdge
        have sv := (other w v hw ne.symm wi vi wp).trans (other w v hw ne.symm wi vi wq).symm
        have sw := (other v w hv ne vi wi vp).trans (other v w hv ne vi wi vq).symm
        exact (contr.elim (fun h => h sv) (fun h => h sw)).elim
      · simp [bmap,vi,wi]
        exact fun eq => fresh (eq ▸ before w hw)
      · simp [bmap,vi,wi]
        exact fun eq => fresh (eq.symm ▸ before v hv)
      · simpa [bmap,vi,wi] using oldEdge.1
    · intro v hv p sp
      exact (binaryLift ab an bn (dropA v hv) (dropB v hv) child sp).1
    · intro v hv p q sp sq neq
      have ep := (binaryLift ab an bn (dropA v hv) (dropB v hv) child sp).2.1
      have eq := (binaryLift ab an bn (dropA v hv) (dropB v hv) child sq).2.1
      simpa [ep,eq] using neq
inductive BinRun (d out : Nat) : Nat → Finset Nat → Prop
  | done : BinRun d out 0 {out}
  | unary {b tail} (a : Nat) (keep : Bool) (an : a ∉ tail)
      (fresh : inverter d a ∉ insert a tail) (useful : Nonconstant d (inverter d a))
      (child : BinRun d out b (insert (inverter d a) (optional tail keep a))) :
      BinRun d out b (insert a tail)
  | binary {n tail} (a b : Nat) (c ka kb : Bool) (ab : a ≠ b) (an : a ∉ tail) (bn : b ∉ tail)
      (fresh : gateOut d c a b ∉ insert a (insert b tail)) (useful : Nonconstant d (gateOut d c a b))
      (child : BinRun d out n (insert (gateOut d c a b) (optional (optional tail kb b) ka a))) :
      BinRun d out (n+1) (insert a (insert b tail))
theorem BinRun.oldRun {d out n S} (h : BinRun d out n S) : ∃ s, Run d out s S := by
  induction h with
  | done => exact ⟨0,.done⟩
  | unary a keep an fresh u _ ih =>
    obtain ⟨s,run⟩ := ih
    exact ⟨s+1,.unary a keep an fresh u run⟩
  | binary a b c ka kb ab an bn fresh u _ ih =>
    obtain ⟨s,run⟩ := ih
    exact ⟨s+1,.binary a b c ka kb ab an bn fresh u run⟩
theorem binRun_of_run {d out s S} (h : Run d out s S) : ∃ b ≤ s, BinRun d out b S := by
  induction h with
  | done => exact ⟨0,le_rfl,.done⟩
  | unary a keep an fresh u _ ih =>
    obtain ⟨b,le,run⟩ := ih
    exact ⟨b,by omega,.unary a keep an fresh u run⟩
  | binary a b c ka kb ab an bn fresh u _ ih =>
    obtain ⟨m,le,run⟩ := ih
    exact ⟨m+1,by omega,.binary a b c ka kb ab an bn fresh u run⟩
private theorem noLoop (d out : Nat) (S : Finset Nat) : ∀ i, ¬Clash d out S i i :=
  fun _ h => h.1 rfl
theorem BinRun.color {d out b S} (h : BinRun d out b S) :
    ∃ k, Palette (Clash d out S) S k ∧ k + S.card ≤ b + 2 := by
  induction h with
  | done =>
    refine ⟨1,⟨fun _ => 0,by simp,?_⟩,by simp⟩
    intro i hi j hj e
    have eq := (Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm
    exact (e.1 eq).elim
  | @unary b tail a keep an fresh _ _ ih =>
    obtain ⟨k,pal,lb⟩ := ih
    have hcore := unaryCore (d:=d) (a:=a) (keep:=keep) an fresh pal
    have nt : inverter d a ∉ tail := fun hi => fresh (Finset.mem_insert_of_mem hi)
    have na : inverter d a ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    cases keep
    · refine ⟨k,?_,?_⟩
      · simpa [Uold,CircuitNormalization.optional] using hcore
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,nt] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore a
        simpa [Uold,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,nt,na] at lb ⊢
        omega
  | @binary n tail a b c ka kb ab an bn fresh _ child ih =>
    obtain ⟨k,pal,lb⟩ := ih
    obtain ⟨s,run⟩ := child.oldRun
    have hcore := binaryCore (d:=d) (a:=a) (b:=b) (ka:=ka) (kb:=kb) ab an bn fresh run pal
    have nt : gateOut d c a b ∉ tail := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have ha : gateOut d c a b ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    have hb : gateOut d c a b ≠ b := fun e => fresh (by rw [e]; simp)
    cases ka <;> cases kb
    · refine ⟨k,?_,?_⟩
      · simpa [Bold,core,CircuitNormalization.optional] using hcore
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore b
        simpa [Bold,core,CircuitNormalization.optional,Finset.insert_comm] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,hb] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore a
        simpa [Bold,core,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,ha] at lb ⊢
        omega
    · refine ⟨k+2,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) (addColor (noLoop _ _ _) hcore b) a
        simpa [Bold,core,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,ha,hb] at lb ⊢
        omega
theorem circuit_palette {C : Circuit} (fan : FanInTwo C)
    {d out k : Nat} {raw : List Nat} {sample : Fin k → List Bool}
    (domain : ∀ i, d.testBit i = true ↔ i < k) (rawValid : ∀ v ∈ raw, Valid d v)
    (rawBits : ∀ i, raw.map (·.testBit i.val) = sample i)
    (target : ∀ i, C.eval (sample i) = out.testBit i.val)
    (masked : Valid d out) (nontrivial : Nonconstant d out) :
    ∃ S : Finset Nat, (∀ x ∈ S, x ∈ raw) ∧ ∃ m,
      Palette (Clash d out S) S m ∧ m + S.card ≤ C.size + 2 := by
  obtain ⟨s,S,sc,sub,run⟩ := circuit_run fan domain rawValid rawBits target masked nontrivial
  obtain ⟨b,bs,count⟩ := binRun_of_run run
  obtain ⟨m,pal,le⟩ := count.color
  exact ⟨S,sub,m,pal,by omega⟩
end Petersen1887.LiveSensitivity
namespace SixInputPrefix
open CircuitNormalization
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Petersen1887.LiveSensitivity
inductive TwoRun (d out : Nat) : Nat → Nat → Finset Nat → Prop
  | done : TwoRun d out 0 0 {out}
  | unary {s u : Nat} {tail : Finset Nat} (a : Nat) (keep : Bool)
      (notTail : a ∉ tail) (fresh : inverter d a ∉ insert a tail)
      (useful : Nonconstant d (inverter d a))
      (child : TwoRun d out s u (insert (inverter d a) (optional tail keep a))) :
      TwoRun d out s (u+1) (insert a tail)
  | binary {s u : Nat} {tail : Finset Nat} (a b : Nat) (conj ka kb : Bool)
      (distinct : a ≠ b) (aNew : a ∉ tail) (bNew : b ∉ tail)
      (fresh : gateOut d conj a b ∉ insert a (insert b tail))
      (useful : Nonconstant d (gateOut d conj a b))
      (child : TwoRun d out s u (insert (gateOut d conj a b) (optional (optional tail kb b) ka a))) :
      TwoRun d out (s+1) u (insert a (insert b tail))
theorem TwoRun.binRun {d out b u : Nat} {S : Finset Nat} (r : TwoRun d out b u S) :
    BinRun d out b S := by
  induction r with
  | done => exact .done
  | unary a k na fresh useful _ ih => exact .unary a k na fresh useful ih
  | binary a b op ka kb ne na nb fresh useful _ ih =>
    exact .binary a b op ka kb ne na nb fresh useful ih
theorem countRun {d out s : Nat} {S : Finset Nat} (r : Run d out s S) :
    ∃ b u, b + u = s ∧ TwoRun d out b u S := by
  induction r with
  | done => exact ⟨0,0,rfl,.done⟩
  | unary a k na fresh useful _ ih =>
    obtain ⟨b,u,count,run⟩ := ih
    exact ⟨b,u+1,by omega,.unary a k na fresh useful run⟩
  | binary a b op ka kb ne na nb fresh useful _ ih =>
    obtain ⟨bb,u,count,run⟩ := ih
    exact ⟨bb+1,u,by omega,.binary a b op ka kb ne na nb fresh useful run⟩
theorem root_live {d out s : Nat} {raw : List Nat} {S : Finset Nat}
    (r : Run d out s S) (sub : ∀ w ∈ S, w ∈ raw)
    (essential : ∀ x ∈ raw, ∃ i j, d.testBit i = d.testBit j ∧ out.testBit i ≠ out.testBit j ∧
      ∀ w ∈ raw, w ≠ x → w.testBit i = w.testBit j) : S = raw.toFinset := by
  ext x
  simp only [List.mem_toFinset]
  refine ⟨sub x, fun xraw => ?_⟩
  by_contra missing
  obtain ⟨i,j,dom,diff,other⟩ := essential x xraw
  exact diff (r.agree i j dom (fun w hw => other w (sub w hw) (fun eq => missing (eq ▸ hw))))
def full : Nat := 18446744073709551615
def target : Nat := 4255921371345850864
def roots : List Nat := [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720]
def sample (r : Fin 64) : List Bool := List.ofFn (fun i : Fin 5 => r.val.testBit i.val)
private theorem dom : ∀ i, full.testBit i = true ↔ i < 64 := by
  intro i
  have mask : full = 2^64 - 1 := by decide
  rw [mask,Nat.testBit_two_pow_sub_one]
  simp
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem initial {C : Circuit} (fan : FanInTwo C)
    (rep : ∀ i : Fin 64, C.eval (sample i) = target.testBit i.val) :
    ∃ b u, b+u ≤ C.size ∧ TwoRun full target b u roots.toFinset := by
  have rawValid : ∀ x ∈ roots, Valid full x := by unfold Valid; decide
  have rawBits : ∀ i : Fin 64, roots.map (·.testBit i.val) = sample i := by decide
  obtain ⟨p,S,le,sub,run⟩ := circuit_run fan dom rawValid rawBits rep (by unfold Valid; decide) (by unfold Nonconstant; decide)
  have ess : ∀ x ∈ roots, ∃ i j : Fin 64, target.testBit i.val ≠ target.testBit j.val ∧
      ∀ w ∈ roots, w ≠ x → w.testBit i.val = w.testBit j.val := by decide
  have equal : S = roots.toFinset := root_live run sub (fun x hx => by
    obtain ⟨i,j,ne,other⟩ := ess x hx
    exact ⟨i.val,j.val,((dom i.val).2 i.isLt).trans ((dom j.val).2 j.isLt).symm,ne,other⟩)
  obtain ⟨b,u,c,r⟩ := countRun run
  exact ⟨b,u,by omega,equal ▸ r⟩
end SixInputPrefix
namespace SixInputPrefix
open CircuitNormalization
def insertWord (w : Nat) : List Nat → List Nat
  | [] => [w]
  | h :: t => if w ≤ h then w :: h :: t else h :: insertWord w t
private theorem memInsertWord {w x : Nat} (l : List Nat) :
    x ∈ insertWord w l ↔ x = w ∨ x ∈ l := by
  induction l with
  | nil => simp [insertWord]
  | cons h t ih =>
    by_cases le : w ≤ h
    · simp [insertWord, le]
    · simp [insertWord, le, ih, or_comm, or_left_comm]
def child (l : List Nat) (w a b : Nat) (ka kb : Bool) : List Nat :=
  insertWord w (l.filter (fun v => ((v != a) || ka) && ((v != b) || kb)))
theorem memChild {l w a b ka kb x} :
    x ∈ child l w a b ka kb ↔
      x = w ∨ (x ∈ l ∧ (x ≠ a ∨ ka = true) ∧ (x ≠ b ∨ kb = true)) := by
  simp [child,memInsertWord,Bool.and_eq_true, Bool.or_eq_true,and_assoc]
private theorem unarySet {S : Finset Nat} {l : List Nat} {a w : Nat} {keep : Bool}
    (eq : l.toFinset = insert a S) (missing : a ∉ S) :
    (child l w a a keep keep).toFinset = insert w (CircuitNormalization.optional S keep a) := by
  ext x
  rw [List.mem_toFinset, memChild, ← List.mem_toFinset, eq]
  cases keep <;> by_cases same : x=a <;> simp_all [CircuitNormalization.optional]
private theorem binarySet {S : Finset Nat} {l : List Nat} {a b w : Nat} {ka kb : Bool}
    (eq : l.toFinset = insert a (insert b S)) (ne : a ≠ b) (na : a ∉ S) (nb : b ∉ S) :
    (child l w a b ka kb).toFinset =
      insert w (CircuitNormalization.optional
        (CircuitNormalization.optional S kb b) ka a) := by
  ext x
  rw [List.mem_toFinset, memChild, ← List.mem_toFinset, eq]
  cases ka <;> cases kb <;> by_cases sa : x=a <;> by_cases sb : x=b <;>
    simp_all [CircuitNormalization.optional,or_comm,or_left_comm]
private theorem childSwap (l : List Nat) (w a b : Nat) (ka kb : Bool) :
    child l w b a kb ka = child l w a b ka kb := by
  simp only [child,Bool.and_comm]
private theorem gateSwap (d a b : Nat) (op : Bool) : gateOut d op b a = gateOut d op a b := by
  cases op <;> simp [gateOut, Nat.and_comm, Nat.or_comm]
def allowed (d : Nat) (l : List Nat) (z : Nat) := z != 0 && z != d && !l.contains z
private theorem accepted {d z} {l : List Nat} (nc : Nonconstant d z) (new : z ∉ l.toFinset) :
    allowed d l z = true := by
  have h : z ∉ l := by simpa using new
  simp [allowed,h,nc.1,nc.2]
def keepFlags := [false,true]
private theorem keepMem (b : Bool) : b ∈ keepFlags := by cases b <;> decide
def unaryChildren (d : Nat) (l : List Nat) : List (List Nat) :=
  l.flatMap fun a =>
    let z := inverter d a
    if allowed d l z then keepFlags.map (fun k => child l z a a k k) else []
def binaryChildren (d : Nat) (l : List Nat) : List (List Nat) :=
  l.flatMap fun a => l.flatMap fun b =>
    if b < a then keepFlags.flatMap (fun op =>
      let z := gateOut d op a b
      if allowed d l z then keepFlags.flatMap (fun ka => keepFlags.map (fun kb => child l z a b ka kb))
      else []) else []
private theorem uChild {d l a} (ha : a ∈ l) (k : Bool) (pass : allowed d l (inverter d a) = true) :
    child l (inverter d a) a a k k ∈ unaryChildren d l := by
  apply List.mem_flatMap.mpr
  refine ⟨a,ha,?_⟩
  simp only [pass,if_true]
  exact List.mem_map.mpr ⟨k,keepMem k,rfl⟩
private theorem bChildLt {d l a b} (ha : a ∈ l) (hb : b ∈ l) (lt : b<a) (op ka kb : Bool)
    (pass : allowed d l (gateOut d op a b) = true) :
    child l (gateOut d op a b) a b ka kb ∈ binaryChildren d l := by
  apply List.mem_flatMap.mpr
  refine ⟨a,ha,List.mem_flatMap.mpr ⟨b,hb,?_⟩⟩
  simp only [lt,if_true]
  apply List.mem_flatMap.mpr
  refine ⟨op,keepMem op,?_⟩
  simp only [pass,if_true]
  exact List.mem_flatMap.mpr ⟨ka,keepMem ka,List.mem_map.mpr ⟨kb,keepMem kb,rfl⟩⟩
private theorem bChild {d l a b} (ha : a ∈ l) (hb : b ∈ l) (ne : a ≠ b) (op ka kb : Bool)
    (pass : allowed d l (gateOut d op a b) = true) :
    child l (gateOut d op a b) a b ka kb ∈ binaryChildren d l := by
  rcases Nat.lt_or_gt_of_ne ne with lt|lt
  · have h := bChildLt (d := d) hb ha lt op kb ka (by simpa only [gateSwap d a b] using pass)
    rwa [gateSwap d a b, childSwap] at h
  · exact bChildLt ha hb lt op ka kb pass
theorem nextCase {d out b u : Nat} {S : Finset Nat} {l : List Nat}
    (r : TwoRun d out b u S) (repr : l.toFinset = S) :
    (b=0 ∧ u=0 ∧ l.toFinset={out}) ∨
    (∃ u', u=u'+1 ∧ ∃ t ∈ unaryChildren d l, TwoRun d out b u' t.toFinset) ∨
    (∃ b', b=b'+1 ∧ ∃ t ∈ binaryChildren d l, TwoRun d out b' u t.toFinset) := by
  cases r with
  | done => exact Or.inl ⟨rfl,rfl,repr⟩
  | unary a k na fresh nc run =>
    have ha : a ∈ l := by rw [←List.mem_toFinset,repr]; simp
    have pass := accepted nc (repr ▸ fresh)
    exact Or.inr (Or.inl ⟨_,rfl,_,uChild ha k pass,(unarySet repr na).symm ▸ run⟩)
  | binary a b op ka kb ne na nb fresh nc run =>
    have ha : a ∈ l := by rw [←List.mem_toFinset,repr]; simp
    have hb : b ∈ l := by rw [←List.mem_toFinset,repr]; simp
    have pass := accepted nc (repr ▸ fresh)
    exact Or.inr (Or.inr ⟨_,rfl,_,bChild ha hb ne op ka kb pass,(binarySet repr ne na nb).symm ▸ run⟩)
end SixInputPrefix
namespace SixInputPrefix
structure State where
  words : List Nat
  bin : Nat
  inv : Nat
deriving BEq, DecidableEq
def Possible (d out : Nat) (s : State) : Prop :=
  ∃ b u, b ≤ s.bin ∧ u ≤ s.inv ∧ TwoRun d out b u s.words.toFinset
def doneAt (out : Nat) (s : State) : Bool :=
  s.words.contains out && s.words.all (· == out)
def children (d : Nat) (s : State) : List State :=
  (if s.inv = 0 then [] else (unaryChildren d s.words).map fun t => ⟨t,s.bin,s.inv-1⟩) ++
  (if s.bin = 0 then [] else (binaryChildren d s.words).map fun t => ⟨t,s.bin-1,s.inv⟩)
theorem completeStep {d out : Nat} {s : State} (fits : Possible d out s) :
    doneAt out s = true ∨ ∃ t ∈ children d s, Possible d out t := by
  obtain ⟨b,u,bfit,ufit,run⟩ := fits
  rcases nextCase run rfl with term|⟨u',eq,t,mem,kid⟩|⟨b',eq,t,mem,kid⟩
  · left
    have has : out ∈ s.words := by rw [← List.mem_toFinset,term.2.2]; simp
    have all (x : Nat) (hx : x ∈ s.words) : (x == out) = true := by
      rw [← List.mem_toFinset,term.2.2] at hx
      exact beq_iff_eq.mpr (Finset.mem_singleton.mp hx)
    exact Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr has,List.all_eq_true.mpr all⟩
  · right
    have nz : s.inv ≠ 0 := by omega
    let z : State := ⟨t,s.bin,s.inv-1⟩
    refine ⟨z,List.mem_append_left _ ?_,b,u',bfit,?_,kid⟩
    · simp only [nz,ite_false]
      exact List.mem_map.mpr ⟨t,mem,rfl⟩
    · change u' ≤ s.inv-1
      omega
  · right
    have nz : s.bin ≠ 0 := by omega
    let z : State := ⟨t,s.bin-1,s.inv⟩
    refine ⟨z,List.mem_append_right _ ?_,b',u,?_,ufit,kid⟩
    · simp only [nz,ite_false]
      exact List.mem_map.mpr ⟨t,mem,rfl⟩
    · change b' ≤ s.bin-1
      omega
def covered (d out : Nat) (prune next : State → Bool) (s : State) : Bool :=
  prune s || (!doneAt out s && (children d s).all (fun t => prune t || next t))
theorem coveredSound {d out : Nat} {prune next : State → Bool}
    (cut : ∀ s, prune s = true → ¬ Possible d out s)
    (after : ∀ s, next s = true → ¬ Possible d out s)
    {s : State} (gate : covered d out prune next s = true) : ¬ Possible d out s := by
  rcases Bool.or_eq_true_iff.mp gate with first|rest
  · exact cut _ first
  obtain ⟨notDone,all⟩ := Bool.and_eq_true_iff.mp rest
  intro yes
  rcases completeStep yes with terminal|⟨t,mem,poss⟩
  · simp [terminal] at notDone
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp all t mem) with failed|listed
  · exact cut t failed poss
  · exact after t listed poss
theorem layerSound {d out : Nat} {prune next : State → Bool}
    (cut : ∀ s, prune s = true → ¬ Possible d out s)
    (after : ∀ s, next s = true → ¬ Possible d out s)
    {bank : List State} (checks : bank.all (covered d out prune next) = true) :
    ∀ s ∈ bank, ¬ Possible d out s := by
  intro s hs
  exact coveredSound cut after (List.all_eq_true.mp checks s hs)
end SixInputPrefix
namespace MorningSuffix
open CircuitNormalization
def RowLe (s : Finset Nat) (r q : Nat) : Prop :=
  ∀ w ∈ s, w.testBit r = true → w.testBit q = true
def Ranked (d out : Nat) (s : Finset Nat) (nots : Nat) : Prop :=
  ∃ h : Nat → Nat, (∀ r, h r < 2 ^ nots) ∧
    ∀ r q, d.testBit r = true → d.testBit q = true → RowLe s r q →
      h r ≤ h q ∧ (h r = h q → out.testBit r = true → out.testBit q = true)
theorem rank_done (d out : Nat) : Ranked d out {out} 0 := by
  refine ⟨fun _ => 0, by simp, ?_⟩
  intro r q dr dq sub
  exact ⟨le_rfl,fun _ => sub out (Finset.mem_singleton_self _)⟩
private theorem memOpt {s : Finset Nat} {b : Bool} {a w : Nat} :
    w ∈ optional s b a ↔ w ∈ s ∨ (b = true ∧ w = a) := by
  cases b <;> simp [CircuitNormalization.optional,or_comm]
theorem rank_binary {d out a b k : Nat} {ss : Finset Nat} {op ka kb : Bool}
    (prev : Ranked d out (insert (gateOut d op a b) (optional (optional ss kb b) ka a)) k) :
    Ranked d out (insert a (insert b ss)) k := by
  obtain ⟨h,rng,prior⟩ := prev
  refine ⟨h,rng,?_⟩
  intro r q dr dq sub
  apply prior r q dr dq
  intro w hw
  rcases Finset.mem_insert.mp hw with rfl | mem
  · have A := sub a (Finset.mem_insert_self _ _)
    have B := sub b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    cases op <;> simp [gateOut,Nat.testBit_and,Nat.testBit_or,dr,dq] <;> tauto
  · rcases memOpt.mp mem with mem | ⟨_,rfl⟩
    · rcases memOpt.mp mem with base | ⟨_,rfl⟩
      · exact sub w (by simp [base])
      · exact sub _ (by simp)
    · exact sub _ (by simp)
theorem rank_unary {d out a k : Nat} {ss : Finset Nat} {keep : Bool}
    (prev : Ranked d out (insert (inverter d a) (optional ss keep a)) k) :
    Ranked d out (insert a ss) (k+1) := by
  obtain ⟨h,rng,prior⟩ := prev
  let f (r : Nat) := (if a.testBit r then 2^k else 0) + h r
  refine ⟨f,?_,?_⟩
  · intro r
    have hr := rng r
    simp only [f,pow_succ]; split <;> omega
  · intro r q dr dq sub
    have mono := sub a (Finset.mem_insert_self _ _)
    by_cases same : a.testBit r = a.testBit q
    · have child : RowLe (insert (inverter d a) (optional ss keep a)) r q := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | mem
        · simp [inverter,Nat.testBit_xor,Nat.testBit_and,dr,dq,same]
        · rcases memOpt.mp mem with h | ⟨_,rfl⟩
          · exact sub w (by simp [h])
          · exact mono
      obtain ⟨le,stable⟩ := prior r q dr dq child
      simp only [f,same]
      exact ⟨by omega,fun eq => stable (by omega)⟩
    · have ar : a.testBit r = false := by cases e : a.testBit r <;> simp_all
      have aq : a.testBit q = true := by cases e : a.testBit q <;> simp_all
      have hr := rng r
      simp only [f,ar,aq,Bool.false_eq_true,if_false,if_true,zero_add]
      exact ⟨by omega,fun eq => False.elim (by omega)⟩
def successiveDrops (out r : Nat) : List Nat → Nat
  | [] => 0
  | q :: rest => (if out.testBit r && !out.testBit q then 1 else 0) + successiveDrops out q rest
def orderedChain (d : Nat) (s : Finset Nat) (r : Nat) : List Nat → Prop
  | [] => d.testBit r = true
  | q :: rest => d.testBit r = true ∧ RowLe s r q ∧ orderedChain d s q rest
theorem orderedChain_head {d r : Nat} {s : Finset Nat} {xs : List Nat} (hc : orderedChain d s r xs) :
    d.testBit r = true := by cases xs <;> simp_all [orderedChain]
theorem inversion_bound {d out k r : Nat} {s : Finset Nat} {xs : List Nat} (rank : Ranked d out s k)
    (chain : orderedChain d s r xs) : successiveDrops out r xs < 2^k := by
  obtain ⟨h,rng,stable⟩ := rank
  suffices h r + successiveDrops out r xs < 2^k by omega
  induction xs generalizing r with
  | nil => simpa [successiveDrops] using rng r
  | cons q rest ih =>
    obtain ⟨dr,sub,tail⟩ := chain
    have sum := ih tail
    obtain ⟨le,eq⟩ := stable r q dr (orderedChain_head tail) sub
    by_cases drop : out.testBit r = true ∧ out.testBit q = false
    · have ne : h r ≠ h q := by intro e; have := eq e drop.1; simp_all
      simp only [successiveDrops,drop.1,drop.2,Bool.not_false,Bool.and_self,if_true]
      omega
    · have zero : (out.testBit r && !out.testBit q) = false := by cases a : out.testBit r <;> cases b : out.testBit q <;> simp_all
      simp only [successiveDrops,zero,Bool.false_eq_true,if_false,zero_add]
      omega
end MorningSuffix
namespace MorningSuffix
def rowLeB (ws : List Nat) (r q : Nat) : Bool :=
  ws.all (fun w => !w.testBit r || w.testBit q)
def chainB (d : Nat) (ws : List Nat) (r : Nat) : List Nat → Bool
  | [] => d.testBit r
  | q :: xs => d.testBit r && rowLeB ws r q && chainB d ws q xs
theorem rowLeB_sound {ws : List Nat} {r q : Nat} (ok : rowLeB ws r q = true) :
    RowLe ws.toFinset r q := by
  intro w hw hr
  have val := List.all_eq_true.mp ok w (List.mem_toFinset.mp hw)
  simpa [hr] using val
theorem chainB_sound {d : Nat} {ws : List Nat} {r : Nat} {xs : List Nat} (ok : chainB d ws r xs = true) :
    orderedChain d ws.toFinset r xs := by
  induction xs generalizing r with
  | nil => exact ok
  | cons q xs ih =>
    simp only [chainB,Bool.and_eq_true_iff] at ok
    exact ⟨ok.1.1,rowLeB_sound ok.1.2,ih ok.2⟩
end MorningSuffix
namespace MorningSuffix
open SixInputPrefix
theorem ranked_of_run {d out b u : Nat} {s : Finset Nat} (run : TwoRun d out b u s) :
    Ranked d out s u := by
  induction run with
  | done => exact rank_done _ _
  | unary _ _ _ _ _ _ ih => exact rank_unary ih
  | binary _ _ _ _ _ _ _ _ _ _ _ ih => exact rank_binary ih
theorem checked_chain_bound {d out b u r : Nat} {ws xs : List Nat}
    (run : TwoRun d out b u ws.toFinset) (h : chainB d ws r xs = true) :
    successiveDrops out r xs < 2^u :=
  inversion_bound (ranked_of_run run) (chainB_sound h)
end MorningSuffix
namespace MorningSuffix
def varies (scope w : Nat) : Bool :=
  let yes := scope &&& w
  yes != 0 && yes != scope
private theorem bit_if_ne_zero {w : Nat} (nz : w ≠ 0) : ∃ r, w.testBit r = true := by
  by_contra! no
  apply nz
  exact Nat.eq_of_testBit_eq (fun i => by simpa using no i)
theorem varies_pair {scope w : Nat} (ok : varies scope w = true) :
    ∃ r q, scope.testBit r = true ∧ scope.testBit q = true ∧ w.testBit r ≠ w.testBit q := by
  obtain ⟨yes,ne⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨r,hr⟩ := bit_if_ne_zero (bne_iff_ne.mp yes)
  rw [Nat.testBit_and,Bool.and_eq_true_iff] at hr
  have neg : ∃ q, scope.testBit q = true ∧ w.testBit q = false := by
    by_contra! no
    apply (bne_iff_ne.mp ne)
    apply Nat.eq_of_testBit_eq
    intro i
    cases e : scope.testBit i <;> simp_all [Nat.testBit_and]
  obtain ⟨q,hq,hv⟩ := neg
  exact ⟨r,q,hr.1,hq,by simp [hr.2,hv]⟩
def sensorEdge (a b : Nat × Nat) : Bool :=
  let shared := a.2 &&& b.2
  varies shared a.1 || varies shared b.1
end MorningSuffix
namespace MorningSuffix
def failureMask (mono : Bool) (pos neg : Nat) := if mono then pos ^^^ (pos &&& neg) else pos ^^^ neg
end MorningSuffix
namespace MorningSuffix.Matrix
open SixInputPrefix
def tile (s : Nat) (f : Nat→Nat) : Nat→Nat
  | 0 => 0
  | n+1 => 2^s * tile s (fun x => f (x+1)) n + f 0
theorem tileBit (s : Nat) (f : Nat→Nat) (bounded : ∀ k, f k < 2^s) (n a p : Nat) (hp : p<s) :
    (tile s f n).testBit (s*a+p) = (decide (a<n) && (f a).testBit p) := by
  induction n generalizing f a with
  | zero => simp [tile]
  | succ n ih =>
    rw [tile,Nat.testBit_two_pow_mul_add _ (bounded 0)]
    cases a with
    | zero => simp [hp]
    | succ a =>
      have eq : s*(a+1)+p = s+(s*a+p) := by simp [Nat.mul_add,Nat.add_comm,Nat.add_left_comm]
      have ge : ¬ s+(s*a+p)<s := by omega
      simp only [eq,ge,ite_false,Nat.add_sub_cancel_left]
      simpa using ih (fun x=>f (x+1)) (fun k=>bounded _) a
theorem tileMul (s : Nat) (f : Nat→Nat) (n w : Nat) :
    tile s f n * w = tile s (fun x => f x * w) n := by
  induction n generalizing f with
  | zero => simp [tile]
  | succ n ih =>
    simp only [tile,Nat.add_mul,Nat.mul_assoc]
    rw [ih]
def grid (s : Nat) := tile s (fun _ => 1) 64
def clip (w : Nat) := w &&& full
def rows (w : Nat) := grid 128 * clip w
def diagonal (w : Nat) := (grid 127 * clip w) &&& grid 128
def cols (w : Nat) := diagonal w * full
private theorem clipBound (w : Nat) : clip w < 2^64 := Nat.and_lt_two_pow w (by decide)
private theorem clipBit (w r : Nat) (hr : r<64) : (clip w).testBit r = w.testBit r := by
  have f : full.testBit r = true := by rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one];simp [hr]
  simp [clip,Nat.testBit_and,f]
theorem diagonal_eq (w : Nat) : diagonal w = tile 128 (fun q=> if (clip w).testBit q then 1 else 0) 64 := by
  apply Nat.eq_of_testBit_eq
  intro j
  let q:=j/128
  let p:=j % 128
  have hp : p<128 := Nat.mod_lt _ (by decide)
  have pos : 128*q+p=j := by dsimp [q,p];omega
  simp only [diagonal,grid,tileMul,Nat.one_mul,Nat.testBit_and]
  rw [←pos,tileBit 128 (fun _=>1) (by intro; decide) 64 q p hp,
    tileBit 128 (fun t => if (clip w).testBit t then 1 else 0) (by intro t;split <;> decide) 64 q p hp]
  by_cases hq : q<64
  · by_cases z : p=0
    · rw [z]
      have align : 128*q+0 = 127*q+q := by omega
      rw [align,tileBit 127 (fun _=>clip w) (by intro; exact lt_trans (clipBound w) (by decide)) 64 q q (by omega)]
      cases h : (clip w).testBit q <;> simp [hq,h]
    · have one : (1 : Nat).testBit p = false := Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))
      cases h : (clip w).testBit q <;> simp [hq,h,one]
  · simp [hq]
theorem rows_eq (w : Nat) : rows w = tile 128 (fun _=>clip w) 64 := by simp [rows,grid,tileMul]
theorem cols_eq (w : Nat) : cols w = tile 128 (fun q=> if (clip w).testBit q then full else 0) 64 := by
  rw [cols,diagonal_eq,tileMul]
  congr 1
  funext q
  split <;> simp
end MorningSuffix.Matrix
namespace MorningSuffix.Matrix
open SixInputPrefix
def sparseTarget := rows target &&& cols (full ^^^ target)
def bad (mono : Bool) : List Nat → Nat
  | [] => 0
  | w::ws => failureMask mono (rows w) (cols w) ||| bad mono ws
def cuts (mono : Bool) (ws : List Nat) : Bool := (sparseTarget &&& bad mono ws) != sparseTarget
private theorem rbit (w q p : Nat) (hq : q<64) (hp : p<128) :
    (rows w).testBit (128*q+p) = (clip w).testBit p := by
  rw [rows_eq,tileBit 128 (fun _=>clip w) (by intro;exact lt_trans (clipBound _) (by decide)) 64 q p hp]
  simp [hq]
private theorem cbit (w q p : Nat) (hq : q<64) (hp : p<64) :
    (cols w).testBit (128*q+p) = w.testBit q := by
  rw [cols_eq,tileBit 128 (fun t=>if (clip w).testBit t then full else 0) (by intro;split <;> decide) 64 q p (by omega),clipBit _ _ hq]
  have f : full.testBit p = true := by rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one];simp [hp]
  cases h : w.testBit q <;> simp [hq,h,f]
theorem witness {mono : Bool} {ws : List Nat} (ok : cuts mono ws = true) :
    ∃ p q, full.testBit p = true ∧ full.testBit q = true ∧ target.testBit p = true ∧ target.testBit q = false ∧
      ∀ w∈ws, (if mono then w.testBit p && !(w.testBit q) else xor (w.testBit p) (w.testBit q)) = false := by
  have ne := bne_iff_ne.mp ok
  obtain ⟨j,hj⟩ : ∃ j, (sparseTarget &&& bad mono ws).testBit j ≠ sparseTarget.testBit j := by
    by_contra! no
    exact ne (Nat.eq_of_testBit_eq no)
  rw [Nat.testBit_and] at hj
  have h : sparseTarget.testBit j=true ∧ (bad mono ws).testBit j=false := by
    cases h1 : sparseTarget.testBit j <;> cases h2 : (bad mono ws).testBit j <;> simp_all
  let q:=j/128
  let p:=j % 128
  have hp0 : p<128 := Nat.mod_lt _ (by decide)
  have eq : 128*q+p=j := by dsimp [q,p];omega
  have hit := h.1
  rw [←eq,sparseTarget,Nat.testBit_and,Bool.and_eq_true_iff] at hit
  have raw := hit.1
  rw [rows_eq,tileBit 128 _ (by intro; exact lt_trans (clipBound _) (by decide)) 64 q p hp0,Bool.and_eq_true_iff,decide_eq_true_eq] at raw
  have hq := raw.1
  have hp : p<64 := by
    by_contra! ge
    have no := Nat.testBit_lt_two_pow (x:=clip target) (i:=p) (lt_of_lt_of_le (clipBound target) (Nat.pow_le_pow_right (by decide) ge))
    exact Bool.noConfusion (no.symm.trans raw.2)
  have dom (r : Nat) (hr : r<64) : full.testBit r=true := by
    rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one];simp [hr]
  have neg := hit.2
  rw [cbit _ _ _ hq hp,Nat.testBit_xor,dom _ hq] at neg
  refine ⟨p,q,dom _ hp,dom _ hq,by simpa [clipBit _ _ hp] using raw.2,by simpa using neg,?_⟩
  intro w hw
  have clear {vs : List Nat} (h : (bad mono vs).testBit j=false) (inc : w∈vs) :
      (failureMask mono (rows w) (cols w)).testBit j = false := by
    induction vs with
    | nil => simp at inc
    | cons x xs ih =>
      simp only [bad,Nat.testBit_or,Bool.or_eq_false_iff] at h
      rcases List.mem_cons.mp inc with same|rest
      · exact same ▸ h.1
      · exact ih h.2 rest
  have result := clear h.2 hw
  rw [←eq] at result
  cases mono <;> simp only [failureMask,Bool.false_eq_true,ite_false,ite_true,Nat.testBit_and,Nat.testBit_xor,rbit _ _ _ hq hp0,cbit _ _ _ hq hp,clipBit _ _ hp] at result ⊢ <;>
    cases a : w.testBit p <;> cases b : w.testBit q <;> simp_all
theorem cutsSound {s : State} (ok : cuts (s.inv==0) s.words = true) : ¬ Possible full target s := by
  obtain ⟨p,q,dp,dq,op,oq,agree⟩ := witness ok
  rintro ⟨b,u,_,fit,run⟩
  by_cases h : s.inv=0
  · have eu : u=0 := by omega
    subst u
    obtain ⟨rank,bound,stable⟩ := ranked_of_run run
    have le : RowLe s.words.toFinset p q := by
      intro w hw wp
      have f := agree w (List.mem_toFinset.mp hw)
      simpa [h,wp] using f
    have eq : rank p = rank q := by have bp := bound p; have bq := bound q; simp at bp bq; omega
    have cq := (stable p q dp dq le).2 eq op
    simp_all
  · obtain ⟨_,path⟩ := run.binRun.oldRun
    have eo := path.agree p q (dp.trans dq.symm) (by
      intro w hw
      have f := agree w (List.mem_toFinset.mp hw)
      cases a : w.testBit p <;> cases b : w.testBit q <;> simp_all)
    simp_all
end MorningSuffix.Matrix
namespace MorningSuffix.Matrix
open SixInputPrefix Petersen1887.LiveSensitivity
def collapse (stride : Nat) : Nat → Nat → Nat
  | 0, x => x
  | n+1,x =>
    let a := collapse stride n x
    a ||| (a >>> (stride*2^n))
theorem collapse_witness {stride n x j : Nat} (hit : (collapse stride n x).testBit j = true) :
    ∃ q < 2^n, x.testBit (stride*q+j)=true := by
  induction n generalizing j with
  | zero => exact ⟨0,by decide,by simpa [collapse] using hit⟩
  | succ n ih =>
    simp only [collapse,Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_true] at hit
    rcases hit with h|h
    · obtain ⟨q,hq,yes⟩ := ih h
      exact ⟨q,by rw [Nat.pow_succ];omega,yes⟩
    · obtain ⟨q,hq,yes⟩ := ih h
      refine ⟨q+2^n,by rw [Nat.pow_succ];omega,?_⟩
      simpa [Nat.mul_add,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using yes
def pairTargets := rows full &&& (rows target ^^^ cols target)
def difTable (ws : List Nat) := ws.map (fun w => (w,rows w ^^^ cols w))
def except (i : Nat) (ds : List (Nat × Nat)) : Nat :=
  ds.foldr (fun p acc => if p.1 = i then acc else p.2 ||| acc) 0
def sensitive (ds : List (Nat × Nat)) (i : Nat) :=
  collapse 128 6 (pairTargets ^^^ (pairTargets &&& except i ds)) &&& full
private theorem inExcept {w i p val : Nat} {ds : List (Nat × Nat)} (mem : (w,val) ∈ ds)
    (ne : w ≠ i) (h : val.testBit p=true) : (except i ds).testBit p=true := by
  induction ds with
  | nil => simp at mem
  | cons cur tail ih =>
    rcases List.mem_cons.mp mem with eq|later
    · subst cur; simp [except,ne,Nat.testBit_or,h]
    · by_cases same : cur.1=i
      · simpa [except,same] using ih later
      · simp only [except,List.foldr_cons,same,ite_false,Nat.testBit_or,Bool.or_eq_true]; exact Or.inr (ih later)
theorem sens_sound {w r : Nat} {ws : List Nat}
    (hit : (sensitive (difTable ws) w).testBit r=true) : Sense full target ws.toFinset w r := by
  simp only [sensitive,Nat.testBit_and,Bool.and_eq_true_iff] at hit
  obtain ⟨q,hq,yes⟩ := collapse_witness hit.1
  have dom (i : Nat) : full.testBit i = true ↔ i<64 := by
    rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one]
    simp
  have hr := (dom r).mp hit.2
  change q<64 at hq
  have atBit (v : Nat) : (rows v).testBit (128*q+r)=v.testBit r ∧ (cols v).testBit (128*q+r)=v.testBit q := by
    have bound (n : Nat) : clip n < 2^64 := Nat.and_lt_two_pow _ (by decide)
    constructor
    · rw [rows_eq,tileBit 128 _ (by intro;exact lt_trans (bound _) (by decide)) 64 q r (by omega)]
      simp [hq,clip,Nat.testBit_and,hit.2]
    · rw [cols_eq,tileBit 128 _ (by intro;split <;> decide) 64 q r (by omega)]
      cases e : v.testBit q <;> simp [hq,clip,Nat.testBit_and,e,(dom q).mpr hq,hit.2]
  have good : pairTargets.testBit (128*q+r) = true ∧ (except w (difTable ws)).testBit (128*q+r) = false := by
    rw [Nat.testBit_xor,Nat.testBit_and] at yes
    cases a : pairTargets.testBit (128*q+r) <;> cases b : (except w (difTable ws)).testBit (128*q+r) <;> simp_all
  have yesPair := good.1
  simp only [pairTargets,Nat.testBit_and,Nat.testBit_xor,(atBit full).1,(atBit target).1,(atBit target).2,hit.2,Bool.true_and] at yesPair
  refine ⟨hit.2,q,(dom q).mpr hq,?_,?_⟩
  · intro eq; simp [eq] at yesPair
  · intro v hv ne
    have inside : (v,rows v ^^^ cols v)∈difTable ws :=
      List.mem_map.mpr ⟨v,List.mem_toFinset.mp hv,rfl⟩
    by_contra diff
    have d : (rows v ^^^ cols v).testBit (128*q+r) = true := by
      rw [Nat.testBit_xor,(atBit v).1,(atBit v).2]
      cases a : v.testBit r <;> cases b : v.testBit q <;> simp_all
    have falseBit := inExcept inside ne d
    rw [good.2] at falseBit
    contradiction
theorem matrixEdge_sound {i j : Nat} {ws : List Nat} (ne : i ≠ j)
    (pass : sensorEdge (i,sensitive (difTable ws) i) (j,sensitive (difTable ws) j) = true) :
    Clash full target ws.toFinset i j := by
  let shared := sensitive (difTable ws) i &&& sensitive (difTable ws) j
  have both (r : Nat) (h : shared.testBit r = true) : Sense full target ws.toFinset i r ∧ Sense full target ws.toFinset j r := by
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp (by simpa only [shared,Nat.testBit_and] using h)
    exact ⟨sens_sound x,sens_sound y⟩
  change varies shared i || varies shared j = true at pass
  rcases Bool.or_eq_true_iff.mp pass with l | h
  · obtain ⟨r,q,hr,hq,diff⟩ := varies_pair l
    exact ⟨ne,r,q,(both r hr).1,(both r hr).2,(both q hq).1,(both q hq).2,Or.inl diff⟩
  · obtain ⟨r,q,hr,hq,diff⟩ := varies_pair h
    exact ⟨ne,r,q,(both r hr).1,(both r hr).2,(both q hq).1,(both q hq).2,Or.inr diff⟩
def matrixClique (ws vs : List Nat) (budget : Nat) : Bool :=
  decide (ws.Nodup ∧ vs.Nodup ∧ budget+2 < ws.length+vs.length) &&
    vs.all (fun i => ws.contains i) &&
    (let diffs := difTable ws
     let sensors := vs.map (fun w => (w,sensitive diffs w))
     sensors.all (fun a => sensors.all (fun b => decide (b.1 ≤ a.1) || sensorEdge a b)))
theorem matrixClique_sound {s : State} {vs : List Nat}
    (pass : matrixClique s.words vs s.bin = true) : ¬Possible full target s := by
  simp only [matrixClique,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem,
    Bool.or_eq_true] at pass
  obtain ⟨⟨⟨nd,nv,high⟩,included⟩,covered⟩ := pass
  rintro ⟨b,u,hb,hu,run⟩
  obtain ⟨m,⟨c,small,proper⟩,fit⟩ := run.binRun.color
  have distinct {i j : Nat} (hi : i ∈ vs) (hj : j ∈ vs) (lt : i < j) : c i ≠ c j := by
    have get (k : Nat) (hk : k ∈ vs) :
        (k,sensitive (difTable s.words) k) ∈ vs.map (fun w => (w,sensitive (difTable s.words) w)) :=
      List.mem_map.mpr ⟨k,hk,rfl⟩
    have clause := covered _ (get i hi) _ (get j hj)
    have edge := matrixEdge_sound (Nat.ne_of_lt lt) (clause.resolve_left (Nat.not_le.mpr lt))
    exact proper _ (List.mem_toFinset.mpr (included i hi)) _ (List.mem_toFinset.mpr (included j hj)) edge
  let color (i : vs.toFinset) : Fin m := ⟨c i.val,small i.val (List.mem_toFinset.mpr (included _ (List.mem_toFinset.mp i.property)))⟩
  have injection : Function.Injective color := by
    intro i j equal
    apply Subtype.ext
    have eq := congrArg Fin.val equal
    change c i.val = c j.val at eq
    rcases lt_trichotomy i.val j.val with lt|e|gt
    · exact False.elim (distinct (List.mem_toFinset.mp i.property) (List.mem_toFinset.mp j.property) lt eq)
    · exact e
    · exact False.elim (distinct (List.mem_toFinset.mp j.property) (List.mem_toFinset.mp i.property) gt eq.symm)
  have count := Fintype.card_le_of_injective _ injection
  simp only [Fintype.card_coe,Fintype.card_fin,List.toFinset_card_of_nodup nv] at count
  rw [List.toFinset_card_of_nodup nd] at fit
  omega
end MorningSuffix.Matrix
namespace MorningSuffix
open SixInputPrefix PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def rootState (b u : Nat) : State := ⟨roots,b,u⟩
end MorningSuffix
namespace Petersen1887.LiveSensitivity
def Binate (d out : Nat) (S : Finset Nat) (w : Nat) : Prop :=
  ∃ r q, Sense d out S w r ∧ Sense d out S w q ∧ out.testBit r = out.testBit q ∧ w.testBit r ≠ w.testBit q
namespace MarkedProof
open CircuitNormalization
def MColor (R : Nat → Nat → Prop) (P : Nat → Prop) (S : Finset Nat) (k : Nat) :=
  ∃ c : Nat → Nat, (∀ t∈S, c t<k) ∧ (∀ i∈S, ∀ j∈S, R i j → c i≠c j) ∧ (∀ i∈S, P i → 0<c i) ∧ 0<k
private theorem addColor {R : Nat → Nat → Prop} (ir : ∀ i, ¬R i i)
    {P S k} (h : MColor R P S k) (a : Nat) : MColor R P (insert a S) (k+1) := by
  obtain ⟨c,lt,diff,positive,nonzero⟩ := h
  refine ⟨fun i => if i = a then k else c i, ?_, ?_, ?_, by omega⟩
  · intro t ht
    by_cases e : t = a
    · simp [e]
    · have mem := (Finset.mem_insert.mp ht).resolve_left e
      simpa [e] using Nat.lt_succ_of_lt (lt t mem)
  · intro i hi j hj hrel
    by_cases x : i = a <;> by_cases y : j = a
    · subst i; subst j; exact (ir a hrel).elim
    · have mem := (Finset.mem_insert.mp hj).resolve_left y
      simpa [x,y] using Nat.ne_of_gt (lt j mem)
    · have mem := (Finset.mem_insert.mp hi).resolve_left x
      simpa [x,y] using Nat.ne_of_lt (lt i mem)
    · simpa [x,y] using diff i ((Finset.mem_insert.mp hi).resolve_left x)
        j ((Finset.mem_insert.mp hj).resolve_left y) hrel
  · intro i hi mark
    by_cases eq : i=a
    · simpa [eq] using nonzero
    · simpa [eq] using positive _ ((Finset.mem_insert.mp hi).resolve_left eq) mark
private theorem pullPalette {R Q : Nat → Nat → Prop} {P V : Nat → Prop} {A B : Finset Nat} {k : Nat}
    (mu : Nat → Nat) (mapMem : ∀ i ∈ A, mu i ∈ B)
    (mapEdge : ∀ i ∈ A, ∀ j ∈ A, R i j → Q (mu i) (mu j))
    (forward : ∀ i∈A, P i → V (mu i)) (h : MColor Q V B k) : MColor R P A k := by
  obtain ⟨c,lt,diff,positive,nonzero⟩ := h
  exact ⟨fun i => c (mu i), fun i hi => lt _ (mapMem i hi),
    fun i hi j hj edge => diff _ (mapMem i hi) _ (mapMem j hj) (mapEdge i hi j hj edge),
    fun i hi hp => positive _ (mapMem i hi) (forward i hi hp),nonzero⟩
private theorem vary {d out s S t r q} (run : Run d out s S)
    (dr : d.testBit r = true) (dq : d.testBit q = true) (sep : out.testBit r ≠ out.testBit q)
    (others : ∀ z ∈ S, z ≠ t → z.testBit r = z.testBit q) : t.testBit r ≠ t.testBit q := by
  intro equ
  apply sep
  apply run.agree r q (dr.trans dq.symm)
  intro z hz
  by_cases e : z = t
  · simpa [e] using equ
  · exact others z hz e
private def bop (c a b : Bool) := if c then a && b else a || b
private theorem binary_bit {d a b row} (c) (dr : d.testBit row = true) :
    (gateOut d c a b).testBit row = bop c (a.testBit row) (b.testBit row) := by
  cases c <;> simp [gateOut,bop,dr,Nat.testBit_and,Nat.testBit_or]
private theorem inverter_bit {d a row} (dr : d.testBit row = true) :
    (inverter d a).testBit row = !(a.testBit row) := by
  simp [inverter,dr,Nat.testBit_and,Nat.testBit_xor]
private theorem changeLeft (c x y b : Bool) (h : bop c x b ≠ bop c y b) :
    b = c ∧ bop c x b = x := by
  cases c <;> cases x <;> cases y <;> cases b <;> simp_all [bop]
private theorem changeRight (c a x y : Bool) (h : bop c a x ≠ bop c a y) :
    a = c ∧ bop c a x = x := by
  cases c <;> cases a <;> cases x <;> cases y <;> simp_all [bop]
private theorem opt_mem {tail : Finset Nat} {keep : Bool} {a z : Nat} :
    z ∈ optional tail keep a ↔ z ∈ tail ∨ (keep = true ∧ z = a) := by
  cases keep <;> simp [CircuitNormalization.optional, or_comm]
private def Uold (a : Nat) (tail : Finset Nat) := insert a tail
private def Ukid (d a : Nat) (keep : Bool) (tail : Finset Nat) :=
  insert (inverter d a) (optional tail keep a)
private def Bold (a b : Nat) (tail : Finset Nat) := insert a (insert b tail)
private def Bkid (d a b : Nat) (c ka kb : Bool) (tail : Finset Nat) :=
  insert (gateOut d c a b) (optional (optional tail kb b) ka a)
private theorem binary_members {d a b c ka kb tail v} :
    v ∈ Bkid d a b c ka kb tail ↔
    v = gateOut d c a b ∨ v ∈ tail ∨ (kb = true ∧ v = b) ∨ (ka = true ∧ v = a) := by
  simp only [Bkid,Finset.mem_insert,opt_mem,or_assoc]
private theorem unary_members {d a keep tail v} :
    v ∈ Ukid d a keep tail ↔ v = inverter d a ∨ v ∈ tail ∨ (keep = true ∧ v = a) := by
  simp only [Ukid,Finset.mem_insert,opt_mem]
private theorem mapClash {d out : Nat} {S T K : Finset Nat} (mu : Nat → Nat)
    (inj : ∀ i ∈ K, ∀ j ∈ K, Clash d out S i j → mu i ≠ mu j)
    (forward : ∀ i ∈ K, ∀ p, Sense d out S i p → Sense d out T (mu i) p)
    (bits : ∀ i ∈ K, ∀ p q, Sense d out S i p → Sense d out S i q →
      i.testBit p ≠ i.testBit q → (mu i).testBit p ≠ (mu i).testBit q)
    {i j} (hi : i ∈ K) (hj : j ∈ K) (edge : Clash d out S i j) :
    Clash d out T (mu i) (mu j) := by
  have ne := inj i hi j hj edge
  obtain ⟨_,p,q,ip,jp,iq,jq,diff⟩ := edge
  exact ⟨ne,p,q,forward i hi p ip,forward j hj p jp,forward i hi q iq,forward j hj q jq,
    diff.imp (bits i hi p q ip iq) (bits j hj p q jp jq)⟩
private def umap (d a i : Nat) := if i = a then inverter d a else i
private theorem unarySense {d out a row i tail keep} (an : a ∉ tail)
    (gone : i = a → keep = false) (h : Sense d out (Uold a tail) i row) :
    Sense d out (Ukid d a keep tail) (umap d a i) row := by
  obtain ⟨dr,q,dq,sep,same⟩ := h
  refine ⟨dr,q,dq,sep,?_⟩
  intro z hz ne
  rcases unary_members.mp hz with gz | tz | ⟨kept,az⟩
  · subst z
    by_cases hit : i = a
    · exact (ne (by simp [umap,hit])).elim
    · have base := same a (by simp [Uold]) (Ne.symm hit)
      simp [inverter_bit dr,inverter_bit dq,base]
  · apply same z (Finset.mem_insert_of_mem tz)
    intro e
    subst z
    by_cases hit : i = a
    · exact an (hit ▸ tz)
    · exact ne (by simp [umap,hit])
  · subst z
    apply same a (Finset.mem_insert_self _ _)
    intro h
    have v := gone h.symm
    simp [kept] at v
private theorem unaryCore {d out a tail keep k} (an : a ∉ tail)
    (fresh : inverter d a ∉ Uold a tail)
    (pal : MColor (Clash d out (Ukid d a keep tail)) (Binate d out (Ukid d a keep tail)) (Ukid d a keep tail) k) :
    MColor (Clash d out (Uold a tail)) (Binate d out (Uold a tail)) (optional tail (!keep) a) k := by
  let K := optional tail (!keep) a
  have gone (i : Nat) (hi : i ∈ K) : i = a → keep = false := by
    intro eq
    subst i
    rcases opt_mem.mp hi with inT | ⟨dropped,_⟩
    · exact (an inT).elim
    · simpa using dropped
  have old (i : Nat) (hi : i ∈ K) : i ∈ Uold a tail := by
    rcases opt_mem.mp hi with it | ⟨_,it⟩
    · exact Finset.mem_insert_of_mem it
    · exact Finset.mem_insert.mpr (Or.inl it)
  apply pullPalette (umap d a) _ _ _ pal
  · intro i hi
    by_cases hit : i = a
    · simp [umap,hit,Ukid]
    · have it : i ∈ tail := (opt_mem.mp hi).resolve_right (fun h => hit h.2)
      exact unary_members.mpr (by simp [umap,hit,it])
  · intro i hi j hj edge
    apply mapClash (K:=K) (umap d a) _ _ _ hi hj edge
    · intro u hu v hv ev
      have ne := ev.1
      by_cases ua : u = a <;> by_cases va : v = a
      · exact (ne (ua.trans va.symm)).elim
      · simp [umap,ua,va]
        exact fun eq => fresh (eq ▸ old v hv)
      · simp [umap,ua,va]
        exact fun eq => fresh (eq.symm ▸ old u hu)
      · simpa [umap,ua,va] using ne
    · intro u hu p sp
      exact unarySense an (gone u hu) sp
    · intro u _ p q sp sq diff
      by_cases hit : u = a
      · subst u
        simpa [umap,inverter_bit sp.1,inverter_bit sq.1] using diff
      · simpa [umap,hit] using diff
  · intro i hi mark
    obtain ⟨r,q,sp,sq,yo,diff⟩ := mark
    refine ⟨r,q,unarySense an (gone i hi) sp,unarySense an (gone i hi) sq,yo,?_⟩
    by_cases hit : i=a
    · subst i
      simpa [umap,inverter_bit sp.1,inverter_bit sq.1] using diff
    · simpa [umap,hit] using diff
private def bmap (d a b : Nat) (c : Bool) (i : Nat) :=
  if i = a ∨ i = b then gateOut d c a b else i
private def core (a b : Nat) (ka kb : Bool) (tail : Finset Nat) :=
  optional (optional tail (!kb) b) (!ka) a
private theorem core_mem {a b ka kb tail i} :
    i ∈ core a b ka kb tail ↔ i ∈ tail ∨ (kb = false ∧ i = b) ∨ (ka = false ∧ i = a) := by
  cases ka <;> cases kb <;> simp [core,opt_mem,or_assoc]
private theorem binaryLift {d out a b row i tail c ka kb s} (ab : a ≠ b)
    (an : a ∉ tail) (bn : b ∉ tail) (goneA : i = a → ka = false) (goneB : i = b → kb = false)
    (child : Run d out s (Bkid d a b c ka kb tail)) (h : Sense d out (Bold a b tail) i row) :
    Sense d out (Bkid d a b c ka kb tail) (bmap d a b c i) row ∧
      (bmap d a b c i).testBit row = i.testBit row ∧
      (i = a → b.testBit row = c) ∧ (i = b → a.testBit row = c) := by
  obtain ⟨dr,q,dq,different,same⟩ := h
  have others : ∀ z ∈ Bkid d a b c ka kb tail, z ≠ bmap d a b c i →
      z.testBit row = z.testBit q := by
    intro z hz ne
    rcases binary_members.mp hz with gz | zt | ⟨keep,zb⟩ | ⟨keep,za⟩
    · subst z
      by_cases inside : i = a ∨ i = b
      · exact (ne (by simp [bmap,inside])).elim
      · have ai : a ≠ i := fun e => inside (Or.inl e.symm)
        have bi : b ≠ i := fun e => inside (Or.inr e.symm)
        have ea := same a (by simp [Bold]) ai
        have eb := same b (by simp [Bold]) bi
        simp [binary_bit c dr,binary_bit c dq,ea,eb]
    · apply same z (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem zt))
      intro eq
      subst z
      by_cases inside : i = a ∨ i = b
      · rcases inside with rfl | rfl
        · exact an zt
        · exact bn zt
      · exact ne (by simp [bmap,inside])
    · subst z
      apply same b (by simp [Bold])
      intro bi
      have drop := goneB bi.symm
      simp [keep] at drop
    · subst z
      apply same a (by simp [Bold])
      intro ai
      have drop := goneA ai.symm
      simp [keep] at drop
  refine ⟨⟨dr,q,dq,different,others⟩,?_⟩
  have change := vary child dr dq different others
  by_cases ia : i = a
  · subst i
    have eb := same b (by simp [Bold]) ab.symm
    have g : bop c (a.testBit row) (b.testBit row) ≠ bop c (a.testBit q) (b.testBit row) := by
      simpa [bmap,binary_bit c dr,binary_bit c dq,←eb] using change
    have fact := changeLeft c _ _ _ g
    exact ⟨by simpa [bmap,binary_bit c dr] using fact.2, fun _ => fact.1, fun h => (ab h).elim⟩
  · by_cases ib : i = b
    · subst i
      have ea := same a (by simp [Bold]) ab
      have g : bop c (a.testBit row) (b.testBit row) ≠ bop c (a.testBit row) (b.testBit q) := by
        simpa [bmap,binary_bit c dr,binary_bit c dq,←ea] using change
      have fact := changeRight c _ _ _ g
      exact ⟨by simpa [bmap,binary_bit c dr] using fact.2, fun h => (ia h).elim, fun _ => fact.1⟩
    · exact ⟨by simp [bmap,ia,ib], fun h => (ia h).elim, fun h => (ib h).elim⟩
private theorem binaryCore {d out a b c ka kb tail k s} (ab : a ≠ b)
    (an : a ∉ tail) (bn : b ∉ tail) (fresh : gateOut d c a b ∉ Bold a b tail)
    (child : Run d out s (Bkid d a b c ka kb tail))
    (pal : MColor (Clash d out (Bkid d a b c ka kb tail)) (Binate d out (Bkid d a b c ka kb tail)) (Bkid d a b c ka kb tail) k) :
    MColor (Clash d out (Bold a b tail)) (Binate d out (Bold a b tail)) (core a b ka kb tail) k := by
  let K := core a b ka kb tail
  have before (i : Nat) (hi : i ∈ K) : i ∈ Bold a b tail := by
    rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ti)
    · simp [Bold,eb]
    · simp [Bold,ea]
  have dropA (i : Nat) (hi : i ∈ K) : i = a → ka = false := by
    rintro rfl
    rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨dropped,_⟩
    · exact (an ti).elim
    · exact (ab eb).elim
    · exact dropped
  have dropB (i : Nat) (hi : i ∈ K) : i = b → kb = false := by
    rintro rfl
    rcases core_mem.mp hi with ti | ⟨dropped,_⟩ | ⟨_,ea⟩
    · exact (bn ti).elim
    · exact dropped
    · exact (ab ea.symm).elim
  have other (v w : Nat) (hv : v ∈ K) (ne : v ≠ w) (vi : v = a ∨ v = b)
      (wi : w = a ∨ w = b) {r} (sv : Sense d out (Bold a b tail) v r) : w.testBit r = c := by
    have tr := binaryLift ab an bn (dropA v hv) (dropB v hv) child sv
    rcases vi with va | vb <;> rcases wi with wa | wb
    · exact (ne (va.trans wa.symm)).elim
    · exact wb ▸ tr.2.2.1 va
    · exact wa ▸ tr.2.2.2 vb
    · exact (ne (vb.trans wb.symm)).elim
  apply pullPalette (bmap d a b c) _ _ _ pal
  · intro i hi
    by_cases inside : i = a ∨ i = b
    · simp [bmap,inside,Bkid]
    · have ti : i ∈ tail := by
        rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
        · exact ti
        · exact (inside (Or.inr eb)).elim
        · exact (inside (Or.inl ea)).elim
      exact binary_members.mpr (by simp [bmap,inside,ti])
  · intro i hi j hj edge
    apply mapClash (K:=K) (bmap d a b c) _ _ _ hi hj edge
    · intro v hv w hw oldEdge
      by_cases vi : v = a ∨ v = b <;> by_cases wi : w = a ∨ w = b
      · obtain ⟨ne,p,q,vp,wp,vq,wq,contr⟩ := oldEdge
        have sv := (other w v hw ne.symm wi vi wp).trans (other w v hw ne.symm wi vi wq).symm
        have sw := (other v w hv ne vi wi vp).trans (other v w hv ne vi wi vq).symm
        exact (contr.elim (fun h => h sv) (fun h => h sw)).elim
      · simp [bmap,vi,wi]
        exact fun eq => fresh (eq ▸ before w hw)
      · simp [bmap,vi,wi]
        exact fun eq => fresh (eq.symm ▸ before v hv)
      · simpa [bmap,vi,wi] using oldEdge.1
    · intro v hv p sp
      exact (binaryLift ab an bn (dropA v hv) (dropB v hv) child sp).1
    · intro v hv p q sp sq neq
      have ep := (binaryLift ab an bn (dropA v hv) (dropB v hv) child sp).2.1
      have eq := (binaryLift ab an bn (dropA v hv) (dropB v hv) child sq).2.1
      simpa [ep,eq] using neq
  · intro i hi mark
    obtain ⟨r,q,sp,sq,yo,diff⟩ := mark
    have vp := binaryLift ab an bn (dropA i hi) (dropB i hi) child sp
    have vq := binaryLift ab an bn (dropA i hi) (dropB i hi) child sq
    exact ⟨r,q,vp.1,vq.1,yo,by simpa [vp.2.1,vq.2.1] using diff⟩
private theorem noLoop (d out : Nat) (S : Finset Nat) : ∀ i, ¬Clash d out S i i :=
  fun _ h => h.1 rfl
theorem result {d out b S} (h : BinRun d out b S) :
    ∃ k, MColor (Clash d out S) (Binate d out S) S k ∧ k + S.card ≤ b + 2 := by
  induction h with
  | done =>
    refine ⟨1,⟨fun _=>0,by simp,?_,?_,by decide⟩,by simp⟩
    · intro i hi j hj e
      have eq := (Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm
      exact (e.1 eq).elim
    · intro i hi mark
      have eq := Finset.mem_singleton.mp hi
      obtain ⟨r,q,_,_,same,different⟩ := mark
      exact False.elim (different (eq ▸ same))
  | @unary b tail a keep an fresh _ _ ih =>
    obtain ⟨k,pal,lb⟩ := ih
    have hcore := unaryCore (d:=d) (a:=a) (keep:=keep) an fresh pal
    have nt : inverter d a ∉ tail := fun hi => fresh (Finset.mem_insert_of_mem hi)
    have na : inverter d a ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    cases keep
    · refine ⟨k,?_,?_⟩
      · simpa [Uold,CircuitNormalization.optional] using hcore
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,nt] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore a
        simpa [Uold,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,nt,na] at lb ⊢
        omega
  | @binary n tail a b c ka kb ab an bn fresh _ child ih =>
    obtain ⟨k,pal,lb⟩ := ih
    obtain ⟨s,run⟩ := child.oldRun
    have hcore := binaryCore (d:=d) (a:=a) (b:=b) (ka:=ka) (kb:=kb) ab an bn fresh run pal
    have nt : gateOut d c a b ∉ tail := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have ha : gateOut d c a b ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    have hb : gateOut d c a b ≠ b := fun e => fresh (by rw [e]; simp)
    cases ka <;> cases kb
    · refine ⟨k,?_,?_⟩
      · simpa [Bold,core,CircuitNormalization.optional] using hcore
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore b
        simpa [Bold,core,CircuitNormalization.optional,Finset.insert_comm] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,hb] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore a
        simpa [Bold,core,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,ha] at lb ⊢
        omega
    · refine ⟨k+2,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) (addColor (noLoop _ _ _) hcore b) a
        simpa [Bold,core,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,ha,hb] at lb ⊢
        omega
end MarkedProof
theorem BinRun.markedColor {d out b S} (run : BinRun d out b S) :
    ∃ (m : Nat) (c : Nat → Nat), (∀ t∈S,c t<m) ∧
      (∀ i∈S,∀ j∈S,Clash d out S i j → c i≠c j) ∧
      (∀ i∈S, Binate d out S i → 0<c i) ∧ m+S.card≤b+2 := by
  obtain ⟨m,⟨c,fit,apart,pos,_⟩,cost⟩ := MarkedProof.result run
  exact ⟨m,c,fit,apart,pos,cost⟩
end Petersen1887.LiveSensitivity
namespace MorningSuffix.Matrix
open SixInputPrefix Petersen1887.LiveSensitivity
def polarityPart (m : Nat) (pos : Bool) :=
  if pos then m &&& target else m ^^^ (m &&& target)
private theorem polarityBit {m i : Nat} {pos : Bool} (high : (polarityPart m pos).testBit i=true) :
    m.testBit i=true ∧ target.testBit i=pos := by
  cases pos <;> cases a : m.testBit i <;> cases b : target.testBit i <;>
    simp_all [polarityPart,Nat.testBit_and,Nat.testBit_xor]
def bothSigns (w m : Nat) :=
  varies (polarityPart m true) w || varies (polarityPart m false) w
theorem bothSigns_sound {ws : List Nat} {w : Nat}
    (hit : bothSigns w (sensitive (difTable ws) w)=true) :
    ∃ r q, Sense full target ws.toFinset w r ∧ Sense full target ws.toFinset w q ∧
      target.testBit r=target.testBit q ∧ w.testBit r ≠ w.testBit q := by
  have take (p : Bool) (pass : varies (polarityPart (sensitive (difTable ws) w) p) w = true) :
      ∃ r q, Sense full target ws.toFinset w r ∧ Sense full target ws.toFinset w q ∧
        target.testBit r=target.testBit q ∧ w.testBit r ≠ w.testBit q := by
    obtain ⟨r,q,hr,hq,diff⟩ := varies_pair pass
    have a:=polarityBit hr
    have b:=polarityBit hq
    exact ⟨r,q,sens_sound a.1,sens_sound b.1,a.2.trans b.2.symm,diff⟩
  exact (Bool.or_eq_true_iff.mp hit).elim (take true) (take false)
def binateClique (ws vs : List Nat) (budget : Nat) : Bool :=
  decide (vs ≠ [] ∧ ws.Nodup ∧ vs.Nodup ∧ budget+1 < ws.length+vs.length) &&
    vs.all (fun i => ws.contains i) &&
    (let ds := difTable ws
     let sensors := vs.map (fun w => (w,sensitive ds w))
     sensors.all (fun a => bothSigns a.1 a.2 &&
       sensors.all (fun b => decide (b.1 ≤ a.1) || sensorEdge a b)))
theorem binateClique_false {s : State} {vs : List Nat} {b m : Nat} {c : Nat → Nat}
    (bfit : b≤s.bin)
    (small : ∀ i∈s.words.toFinset, c i < m)
    (proper : ∀ i∈s.words.toFinset, ∀ j∈s.words.toFinset, Clash full target s.words.toFinset i j → c i ≠ c j)
    (marked : ∀ i∈s.words.toFinset, (∃ r q, Sense full target s.words.toFinset i r ∧
       Sense full target s.words.toFinset i q ∧ target.testBit r=target.testBit q ∧ i.testBit r ≠ i.testBit q) → 0<c i)
    (fit : m+s.words.toFinset.card≤b+2) (pass : binateClique s.words vs s.bin=true) : False := by
  simp only [binateClique,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem,
    Bool.or_eq_true] at pass
  obtain ⟨⟨⟨notEmpty,nd,nv,high⟩,included⟩,covered⟩ := pass
  have get (k : Nat) (hk : k∈vs) :
      (k,sensitive (difTable s.words) k) ∈ vs.map (fun w => (w,sensitive (difTable s.words) w)) :=
    List.mem_map.mpr ⟨k,hk,rfl⟩
  have used (i : Nat) (hi : i∈vs) : 0<c i :=
    marked _ (List.mem_toFinset.mpr (included _ hi)) (bothSigns_sound (covered _ (get _ hi)).1)
  have distinct {i j : Nat} (hi : i∈vs) (hj : j∈vs) (lt : i<j) : c i ≠ c j := by
    have clause := (covered _ (get i hi)).2 _ (get j hj)
    have edge := matrixEdge_sound (Nat.ne_of_lt lt) (clause.resolve_left (Nat.not_le.mpr lt))
    exact proper _ (List.mem_toFinset.mpr (included i hi)) _ (List.mem_toFinset.mpr (included j hj)) edge
  let color (v : vs.toFinset) : Fin (m-1) := ⟨c v.val - 1,by
    have h:=List.mem_toFinset.mp v.property
    have p:=used _ h
    have q:=small _ (List.mem_toFinset.mpr (included _ h))
    omega⟩
  have injection : Function.Injective color := by
    intro v w equal
    apply Subtype.ext
    have eq := congrArg Fin.val equal
    change c v.val - 1 = c w.val - 1 at eq
    have hv := List.mem_toFinset.mp v.property
    have hw := List.mem_toFinset.mp w.property
    have pv:=used _ hv
    have pw:=used _ hw
    rcases lt_trichotomy v.val w.val with l|e|r
    · exact False.elim (distinct hv hw l (by omega))
    · exact e
    · exact False.elim (distinct hw hv r (by omega))
  have count := Fintype.card_le_of_injective _ injection
  simp only [Fintype.card_coe,Fintype.card_fin,List.toFinset_card_of_nodup nv] at count
  rw [List.toFinset_card_of_nodup nd] at fit
  obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil vs notEmpty
  have positive := small w (List.mem_toFinset.mpr (included _ hw))
  omega
end MorningSuffix.Matrix
namespace MorningSuffix.Matrix
open SixInputPrefix Petersen1887.LiveSensitivity
theorem binateClique_sound {s : State} {vs : List Nat} (pass : binateClique s.words vs s.bin=true) : ¬Possible full target s := by
  rintro ⟨b,u,fit,_,run⟩
  obtain ⟨m,c,small,apart,pos,total⟩ := run.binRun.markedColor
  exact binateClique_false fit small apart pos total pass
end MorningSuffix.Matrix
namespace MorningSuffix.Fused
open SixInputPrefix
open CircuitNormalization
def mask (mode : Bool) (w : Nat) := failureMask mode (Matrix.rows w) (Matrix.cols w)
def bank (mode : Bool) (ws : List Nat) := ws.map (fun w => (w,mask mode w))
def rest (ds : List (Nat × Nat)) (a b : Nat) := ds.filter (fun p => p.1 != a && p.1 != b)
def combine (ds : List (Nat × Nat)) := ds.foldr (fun p r => p.2 ||| r) 0
def reserve (pred : Bool) (x : Nat) := if pred then x else 0
def count (n : Nat) (a b : Nat) (ka kb : Bool) := n+1+(ka && (a != b || kb)).toNat+(kb && a != b).toNat
theorem possibleCard {s : State} (pos : Possible full target s) : s.words.toFinset.card ≤ s.bin+1 := by
  obtain ⟨b,u,fit,_,run⟩ := pos
  obtain ⟨m,⟨c,bounds,_⟩,total⟩ := run.binRun.color
  by_cases em : s.words.toFinset = ∅
  · simp [em]
  · obtain ⟨w,hw⟩ := Finset.nonempty_iff_ne_empty.mpr em
    have h := bounds w hw
    omega
theorem restWords (mode : Bool) (ws : List Nat) (a b : Nat) :
    (rest (bank mode ws) a b).map Prod.fst = ws.filter (fun w => w != a && w != b) := by
  induction ws with
  | nil => simp [rest,bank]
  | cons w ws ih =>
    by_cases hit : w != a && w != b
    · simpa [bank,rest,hit] using congrArg (List.cons w) ih
    · simpa [bank,rest,hit] using ih
theorem childSize {ws : List Nat} {z a b : Nat} (nd : ws.Nodup)
    (ha : a∈ws) (hb : b∈ws) (fresh : z∉ws) (ka kb : Bool) (mode : Bool) :
    (child ws z a b ka kb).toFinset.card =
      count (rest (bank mode ws) a b).length a b ka kb := by
  let tail := ws.filter (fun v => v != a && v != b)
  let S := tail.toFinset
  have lengthEq : (rest (bank mode ws) a b).length = tail.length := by
    simpa [tail] using congrArg List.length (restWords mode ws a b)
  rw [lengthEq]
  have seteq : (child ws z a b ka kb).toFinset =
      insert z (CircuitNormalization.optional (CircuitNormalization.optional S (kb && a != b) b) (ka && (a != b || kb)) a) := by
    ext i
    by_cases ea : i=a <;> by_cases eb : i=b <;> cases ka <;> cases kb <;>
      by_cases eq : a=b <;> simp_all [List.mem_toFinset,memChild,CircuitNormalization.optional,S,tail]
  rw [seteq]
  have na : a∉S := by simp [S,tail]
  have nb : b∉S := by simp [S,tail]
  have nz : z∉S := by simp [S,tail,fresh]
  have nza : z≠a := by rintro rfl;exact fresh ha
  have nzb : z≠b := by rintro rfl;exact fresh hb
  have card : S.card = tail.length := List.toFinset_card_of_nodup (nd.filter _)
  by_cases eq : a=b
  · subst b
    cases ka <;> cases kb <;> simp_all [CircuitNormalization.optional,count,Finset.card_insert_of_notMem]
  · have neB : (a != b) = true := bne_iff_ne.mpr eq
    simp only [count,neB]
    cases ka <;> cases kb <;> simp_all [CircuitNormalization.optional,Finset.card_insert_of_notMem] <;> omega
private theorem inCombine {x : Nat × Nat} {ds : List (Nat × Nat)} {j : Nat} (mem : x∈ds)
    (high : x.2.testBit j = true) : (combine ds).testBit j = true := by
  induction ds with
  | nil => simp at mem
  | cons q ds ih =>
    rcases List.mem_cons.mp mem with same|tail
    · subst q; simp [combine,Nat.testBit_or,high]
    · simp only [combine,List.foldr_cons,Nat.testBit_or,Bool.or_eq_true]
      exact Or.inr (ih tail)
def flagsMask (base zmask amask bmask : Nat) (ka kb : Bool) :=
  base ||| zmask ||| reserve ka amask ||| reserve kb bmask
private theorem ifCovered {ws : List Nat} {z a b j : Nat} {ka kb mode : Bool}
    {v : Nat} (mem : v∈child ws z a b ka kb) (high : (mask mode v).testBit j=true) :
    (flagsMask (combine (rest (bank mode ws) a b)) (mask mode z) (mask mode a) (mask mode b) ka kb).testBit j=true := by
  simp only [flagsMask,Nat.testBit_or,Bool.or_eq_true]
  rcases (memChild.mp mem) with hz | ⟨hw,sa,sb⟩
  · exact Or.inl (Or.inl (Or.inr (hz ▸ high)))
  · by_cases ea : v=a
    · have k := sa.resolve_left (not_not.mpr ea)
      exact Or.inl (Or.inr (by simpa [reserve,k,←ea] using high))
    by_cases eb : v=b
    · have k := sb.resolve_left (not_not.mpr eb)
      exact Or.inr (by simpa [reserve,k,←eb] using high)
    have hm : (v,mask mode v) ∈ rest (bank mode ws) a b := by
      apply List.mem_filter.mpr
      exact ⟨List.mem_map.mpr ⟨v,hw,rfl⟩,by simp [ea,eb]⟩
    exact Or.inl (Or.inl (Or.inl (inCombine hm high)))
private theorem maskCut {ws : List Nat} {z a b maskAll : Nat} {ka kb mode : Bool}
    (cover : ∀ (v j : Nat), v∈child ws z a b ka kb → (mask mode v).testBit j=true → maskAll.testBit j=true)
    (cut : (Matrix.sparseTarget &&& maskAll)  !=  Matrix.sparseTarget) :
    Matrix.cuts mode (child ws z a b ka kb)=true := by
  apply bne_iff_ne.mpr
  intro bad
  apply bne_iff_ne.mp cut
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and]
  by_cases yes : Matrix.sparseTarget.testBit j=true
  · have eq := congrArg (fun n:Nat=>n.testBit j) bad
    simp only [Nat.testBit_and,yes,Bool.true_and] at eq
    have locate {xs : List Nat} (ok : (Matrix.bad mode xs).testBit j=true) :
        ∃ v∈xs,(mask mode v).testBit j=true := by
      induction xs with
      | nil => simp [Matrix.bad] at ok
      | cons v vs ih =>
        rw [Matrix.bad,Nat.testBit_or,Bool.or_eq_true] at ok
        rcases ok with first|t
        · exact ⟨v,by simp,first⟩
        · obtain ⟨u,hu,ok⟩ := ih t;exact ⟨u,List.mem_cons_of_mem _ hu,ok⟩
    obtain ⟨v,hv,on⟩ := locate eq
    simp [yes,cover v j hv on]
  · cases bx : Matrix.sparseTarget.testBit j <;> simp_all
def bothFlags : List (Bool × Bool) := keepFlags.flatMap (fun a => keepFlags.map (fun b => (a,b)))
def oneFlags : List (Bool × Bool) := keepFlags.map (fun k => (k,k))
def flags (ws : List Nat) (bin inv : Nat) (ds : List (Nat × Nat)) (a b : Nat × Nat) (z : Nat)
    (pairs : List (Bool × Bool)) : List State :=
  let tail := rest ds a.1 b.1
  let base := combine tail
  let zm := mask (inv==0) z
  let nd := decide ws.Nodup
  pairs.filterMap fun k =>
    if nd && decide (bin+1<count tail.length a.1 b.1 k.1 k.2) then none
    else if (Matrix.sparseTarget &&& flagsMask base zm a.2 b.2 k.1 k.2) != Matrix.sparseTarget then none
    else some ⟨child ws z a.1 b.1 k.1 k.2,bin,inv⟩
private theorem emit {ws : List Nat} {bin inv a b z : Nat} {ka kb : Bool} {ps : List (Bool × Bool)}
    (mem : (ka,kb)∈ps) (ha : a∈ws) (hb : b∈ws) (fresh : z∉ws)
    (pos : Possible full target ⟨child ws z a b ka kb,bin,inv⟩) :
    (⟨child ws z a b ka kb,bin,inv⟩ : State) ∈ flags ws bin inv (bank (inv==0) ws)
      (a,mask (inv==0) a) (b,mask (inv==0) b) z ps := by
  apply List.mem_filterMap.mpr
  refine ⟨(ka,kb),mem,?_⟩
  simp only [flags]
  split
  next denied =>
    obtain ⟨nd,large⟩ := Bool.and_eq_true_iff.mp denied
    have card := possibleCard pos
    change (child ws z a b ka kb).toFinset.card ≤ bin+1 at card
    rw [childSize (of_decide_eq_true nd) ha hb fresh ka kb (inv==0)] at card
    have greater := of_decide_eq_true large
    omega
  next good =>
    split
    next cut =>
      apply False.elim
      exact Matrix.cutsSound (s:=⟨child ws z a b ka kb,bin,inv⟩) (maskCut (fun _ _ m h => ifCovered m h) cut) pos
    next => rfl
def children (s : State) : List State :=
  (if s.inv=0 then [] else
    let u:=s.inv-1
    let ds:=bank (u==0) s.words
    ds.flatMap fun a =>
      let z:=inverter full a.1
      if allowed full s.words z then flags s.words s.bin u ds a a z oneFlags else []) ++
  (if s.bin=0 then [] else
    let ds:=bank (s.inv==0) s.words
    ds.flatMap fun a => ds.flatMap fun b =>
      if b.1<a.1 then keepFlags.flatMap (fun op =>
        let z:=gateOut full op a.1 b.1
        if allowed full s.words z then flags s.words (s.bin-1) s.inv ds a b z bothFlags else []) else [])
private theorem fresh_allowed {ws : List Nat} {z : Nat} (h : allowed full ws z=true) : z∉ws := by
  have := (Bool.and_eq_true_iff.mp h).2
  simpa [List.contains_iff_mem] using this
private theorem bank_mem {ws : List Nat} (mode : Bool) {a : Nat} (ha : a∈ws) : (a,mask mode a)∈bank mode ws :=
  List.mem_map.mpr ⟨a,ha,rfl⟩
theorem retain {s t : State} (member : t∈SixInputPrefix.children full s) (pos : Possible full target t) :
    t∈children s := by
  rcases List.mem_append.mp member with un|bi
  · apply List.mem_append_left
    by_cases zero : s.inv=0
    · simpa [zero] using un
    simp only [zero,ite_false] at un ⊢
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp un
    obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp hl
    apply List.mem_flatMap.mpr
    refine ⟨(a,mask ((s.inv-1)==0) a),bank_mem _ ha,?_⟩
    by_cases al : allowed full s.words (inverter full a)=true
    · simp only [al,ite_true] at h ⊢
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
      exact emit (List.mem_map.mpr ⟨k,hk,rfl⟩) ha ha (fresh_allowed al) pos
    · simp [al] at h
  · apply List.mem_append_right
    by_cases zero : s.bin=0
    · simpa [zero] using bi
    simp only [zero,ite_false] at bi ⊢
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp bi
    obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp hl
    obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp h
    apply List.mem_flatMap.mpr
    refine ⟨(a,mask (s.inv==0) a),bank_mem _ ha,List.mem_flatMap.mpr ⟨(b,mask (s.inv==0) b),bank_mem _ hb,?_⟩⟩
    by_cases ord : b<a
    · simp only [ord,ite_true] at h ⊢
      obtain ⟨op,hop,h⟩ := List.mem_flatMap.mp h
      apply List.mem_flatMap.mpr
      refine ⟨op,hop,?_⟩
      by_cases al : allowed full s.words (gateOut full op a b)=true
      · simp only [al,ite_true] at h ⊢
        obtain ⟨ka,hka,h⟩ := List.mem_flatMap.mp h
        obtain ⟨kb,hkb,rfl⟩ := List.mem_map.mp h
        exact emit (List.mem_flatMap.mpr ⟨ka,hka,List.mem_map.mpr ⟨kb,hkb,rfl⟩⟩) ha hb (fresh_allowed al) pos
      · simp [al] at h
    · simp [ord] at h
theorem complete {s : State} (pos : Possible full target s) :
    doneAt target s=true ∨ ∃ t∈children s, Possible full target t := by
  rcases completeStep pos with done|⟨t,h,p⟩
  · exact Or.inl done
  · exact Or.inr ⟨t,retain h p,p⟩
end MorningSuffix.Fused
namespace SixInputCompact
open SixInputPrefix MorningSuffix Petersen1887.LiveSensitivity
def wordsFor (words : List Nat) (mask : Nat) : List Nat :=
  words.zipIdx.filterMap fun p => if mask.testBit p.2 then some p.1 else none
structure Codebook where
  lengths : List Nat
  symbols : Array Nat
def extractRows : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, v => v % 64 :: extractRows k (v/64)
def packedHint (s : State) (code : Nat) : Bool :=
  if code % 4 == 1 then
    Matrix.matrixClique s.words (wordsFor s.words (code/4)) s.bin
  else if code % 4 == 3 then
    Matrix.binateClique s.words (wordsFor s.words (code/4)) s.bin
  else
    let rs := extractRows (2*(2^s.inv)) (code/4)
    chainB full s.words (rs.headD 0) rs.tail && decide (2^s.inv ≤ successiveDrops target (rs.headD 0) rs.tail)
theorem packedHint_sound {s : State} {code : Nat} (pass : packedHint s code = true) : ¬Possible full target s := by
  unfold packedHint at pass
  split at pass
  · exact Matrix.matrixClique_sound pass
  · split at pass
    · exact Matrix.binateClique_sound pass
    · rintro ⟨b,u,_,ufit,run⟩
      obtain ⟨chain,high⟩ := Bool.and_eq_true_iff.mp pass
      have lo := of_decide_eq_true high
      have hi := checked_chain_bound run chain
      have le : 2^u ≤ 2^s.inv := Nat.pow_le_pow_right (by decide) ufit
      omega
def edges (book : Codebook) (next : Nat → Option State) (width : Nat) : List State → Nat → Bool
  | [], _ => true
  | t :: ts, s =>
    let code := s % 1024
    let tail := s >>> 10
    if code < 768 then
      decide (next code = some t) && edges book next width ts tail
    else packedHint t (book.symbols[code-768]?.getD 0) && edges book next width ts tail
theorem edges_sound {book next width ts s} (later : ∀ i t, next i = some t → ¬Possible full target t)
    (ok : edges book next width ts s = true) : ∀ t ∈ ts, ¬Possible full target t := by
  induction ts generalizing s with
  | nil => simp
  | cons t ts ih =>
    simp only [edges] at ok
    split at ok
    · obtain ⟨found,rest⟩ := Bool.and_eq_true_iff.mp ok
      intro z hz
      rcases List.mem_cons.mp hz with rfl|tail
      · exact later _ _ (of_decide_eq_true found)
      · exact ih rest _ tail
    · obtain ⟨cut,rest⟩ := Bool.and_eq_true_iff.mp ok
      intro z hz
      rcases List.mem_cons.mp hz with rfl|tail
      · exact packedHint_sound cut
      · exact ih rest _ tail
def rowOK (book : Codebook) (next : Nat → Option State) (width : Nat) (s : State) (data : Nat) :=
  !doneAt target s && edges book next width (Fused.children s) data
theorem rowOK_sound {book next width s data} (past : ∀ i t, next i = some t → ¬Possible full target t) (ok : rowOK book next width s data = true) : ¬Possible full target s := by
  obtain ⟨fresh,steps⟩ := Bool.and_eq_true_iff.mp ok
  intro run
  rcases Fused.complete run with terminal | ⟨t,mem,r⟩
  · simp [terminal] at fresh
  · exact edges_sound past steps t mem r
end SixInputCompact
namespace SixInputCompact
open SixInputPrefix
def extras (dictionary : Array Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, v => if v == 0 then [] else dictionary[v % 256-1]?.getD 0 :: extras dictionary k (v/256)
def decodeState (dict : Array Nat) (total code : Nat) : State :=
  let u := code % 4
  let xs := wordsFor roots ((code/4) % 64) ++ extras dict 5 (code/256)
  ⟨xs.foldr insertWord [],total-u,u⟩
def SafeN (bank : Nat → Option State) (first len : Nat) :=
  ∀ i, first ≤ i → i < first+len → ∀ t, bank i = some t → ¬Possible full target t
theorem appendSafe {bank start a b} (x : SafeN bank start a) (y : SafeN bank (start+a) b) : SafeN bank start (a+b) := by
  intro i lo hi
  by_cases cut : i < start+a
  · exact x i lo cut
  · exact y i (by omega) (by omega)
theorem noNext (i : Nat) (t : State) (h : (none : Option State) = some t) : ¬Possible full target t := by contradiction
end SixInputCompact
namespace SixInputCompact
open SixInputPrefix
def fieldsAt (pages : Array Nat) (width i : Nat) :=
  let word := pages[i / 16]?.getD 0
  (word >>> (width * (i % 16))) % (2^width)
def pageBank (dict : Array Nat) (total n width : Nat) (pages : Array Nat) (i : Nat) : Option State :=
  if i < n then some (decodeState dict total (fieldsAt pages width i)) else none
def chunk (book : Codebook) (bank next : Nat → Option State) (width : Nat) : Nat → Nat → Nat → Bool
  | _, 0, _ => true
  | start, len+1, code =>
    match bank start with
    | none => false
    | some s =>
      let n := code % 2048
      let bits := code / 2048
      rowOK book next width s (bits % (2^n)) && chunk book bank next width (start+1) len (bits >>> n)
theorem chunkSafe {book bank next width len start code}
    (later : ∀ i t, next i = some t → ¬Possible full target t)
    (pass : chunk book bank next width start len code = true) : SafeN bank start len := by
  induction len generalizing start code with
  | zero => intro i lo hi; omega
  | succ n ih =>
    cases e : bank start with
    | none => simp [chunk,e] at pass
    | some t =>
       obtain ⟨ok,tail⟩ := Bool.and_eq_true_iff.mp (by simpa only [chunk,e] using pass)
       intro i lo hi z get
       by_cases eq : i=start
       · subst i
         rw [e] at get
         exact Option.some.inj get ▸ rowOK_sound later ok
       · exact ih tail _ (by omega) (by omega) _ get
theorem pageAfter {dict total n width pages} (safe : SafeN (pageBank dict total n width pages) 0 n) :
    ∀ i t, pageBank dict total n width pages i = some t → ¬Possible full target t := by
  intro i t get
  by_cases h : i<n
  · exact safe i (by omega) (by omega) _ get
  · simp [pageBank,h] at get
end SixInputCompact
namespace MorningSuffix
open SixInputPrefix PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
private theorem rootCert : Matrix.binateClique roots [12297829382473034410, 17361641481138401520, 18374966859414961920, 18446462603027742720] 7 = true := by decide +kernel
theorem rootLimits {b u : Nat} (run : TwoRun full target b u roots.toFinset) : 8 ≤ b ∧ 2 ≤ u := by
  constructor
  · by_contra! small
    have cert : Matrix.binateClique (rootState 7 u).words [12297829382473034410, 17361641481138401520, 18374966859414961920, 18446462603027742720] (rootState 7 u).bin = true := rootCert
    exact Matrix.binateClique_sound cert ⟨b,u,by change b ≤ 7; omega,by rfl,run⟩
  · have bound := checked_chain_bound (r := 8) (xs := [9, 25, 31]) run (by decide)
    have drops : successiveDrops target 8 [9, 25, 31] = 2 := by decide
    rw [drops] at bound
    by_contra! small
    have power : (2 : Nat)^u ≤ 2^(1 : Nat) := Nat.pow_le_pow_right (by decide) (by omega)
    omega

theorem exactLower
    (case0 : ¬Possible full target (rootState 8 3))
    (case1 : ¬Possible full target (rootState 9 2))
    (s : Nat) (ok : HasCircuitSize 5 (fun x : Fin 5 → Bool => (990908912 : Nat).testBit (tableIndex x)) s) : 12 ≤ s := by
  obtain ⟨C,fan,size,eval⟩ := ok
  have eq : ∀ r : Fin 64, (990908912 : Nat).testBit (tableIndex (fun i : Fin 5 => r.val.testBit i.val)) = target.testBit r.val := by decide
  have rep (i : Fin 64) : C.eval (sample i) = target.testBit i.val := (eval _).trans (eq i)
  obtain ⟨b,u,total,run⟩ := initial fan rep
  obtain ⟨binMin,notMin⟩ := rootLimits run
  by_contra! low
  have fit : (b ≤ 8 ∧ u ≤ 3) ∨ (b ≤ 9 ∧ u ≤ 2) := by omega
  rcases fit with fit | fit
  · exact case0 ⟨b,u,fit.1,fit.2,run⟩
  · exact case1 ⟨b,u,fit.1,fit.2,run⟩
end MorningSuffix
end Step127540Sens
namespace Step127540Sens.B8
open Step127540Sens Step127540Sens.SixInputPrefix Step127540Sens.SixInputCompact Step127540Sens.MorningSuffix
def book0 : Codebook := ⟨[], #[0x37,0x57,0x67,0x97,0xa7,0xb3,0xc7,0xcb,0xd3,0xe3,0xeb]⟩
def words0 : Array Nat := #[]
def page0 := pageBank words0 11 1 7 #[0x7f]
def book1 : Codebook := ⟨[], #[0x7,0xb,0x13,0x17,0x23,0x27,0x2b,0x2f,0x37,0x3b,0x43,0x47,0x4b,0x4f,0x53,0x57,0x5b,0x63,0x67,0x6b,0x73,0x83,0x87,0x8b,0x8f,0x93,0x97,0x9b,0xa3,0xa7,0xab,0xb3,0xc3,0xc7,0xcb,0xd3,0xd7,0xe3,0xeb,0x103,0x10b,0x113,0x123,0x143,0x153,0x183,0x193,0x1c3,0x114d30,0x115550,0x920010,0xa20010,0xa20964,0xb6da60,0xd15550,0xd30e18,0xe19650,0xe30d14,0x1164920,0x136da60,0x1551618,0x1610020,0x1651514,0x1f64920,0x1f6da60,0x1f74d10,0x1f74d14,0x1f74d30,0x1f75550]⟩
def words1 : Array Nat := #[0xffff0000ffff,0xff00ff00ff00ff,0xf0f0f0f0f0f0f0f,0x3333333333333333,0x5555555555555555,0xaa00aa00aa00aa00,0xaaaa0000aaaa0000,0xf000f000f000f000,0xf0f00000f0f00000,0xffffff00ffffff00]
def page1 := pageBank words1 10 14 12 #[(readPacked [0x37e25e27e17e13e,0x67f57a57e47636e,0xa7f97f87f77f])]
def book2 : Codebook := ⟨[], #[0x7,0xb,0xf,0x13,0x17,0x1b,0x23,0x27,0x2b,0x2f,0x33,0x37,0x3b,0x43,0x47,0x4b,0x4f,0x53,0x57,0x5b,0x63,0x67,0x6b,0x73,0x83,0x87,0x8b,0x93,0xa3,0xa7,0xab,0xb3,0xc3,0xc7,0xcb,0xd3,0xe3,0x103,0x107,0x10b,0x113,0x123,0x143,0x183,0x203,0x114d30,0x115550,0x218e30,0x219650,0x920010,0xa20010,0xa20964,0xb6da60,0xd15550,0xd30e18,0xd75550,0xe19650,0xe30d14,0x1051514,0x1051618,0x1164920,0x136da60,0x1510020,0x1551060,0x1551618,0x1574d30,0x1610020,0x1618e30,0x1651020,0x1651060,0x1651164,0x1651514,0x1a60010,0x1a61050,0x1f64920,0x1f6da60,0x1f74d10,0x1f74d14,0x1f74d20,0x1f74d30,0x1f75510,0x1f75514,0x1f75550]⟩
def words2 : Array Nat := #[0xff000000ff,0xff000000ff00,0xffff0000ffff,0xaa00aa00aa00aa,0xf000f000f000f0,0xff00ff00ff00ff,0xa0a0a0a0a0a0a0a,0xf0f0f0f0f0f0f0f,0xf0fffff0f0fffff,0xfff0fff0fff0fff,0x3333333333333333,0x5555555555555555,0x5555ffff5555ffff,0x55ff55ff55ff55ff,0xaa00aa00aa00aa00,0xaaaa0000aaaa0000,0xf000f000f000f000,0xf0f00000f0f00000,0xf0f0f000f0f0f000,0xf5f5f5f5f5f5f5f5,0xff0fff0fff0fff0f,0xff55ff55ff55ff55,0xfff0ff00fff0ff00,0xffff00ffffff00ff,0xffffff00ffffff00]
def page2 := pageBank words2 9 64 21 #[(readPacked [0x009f86047c0017e,0x067cf033e601be8,0x33e881bf440cfa0,0x3f18117b2067d20,0xf400afc6055e002,0x7832f3019]),(readPacked [0x4197a00cbd0067e,0x0cbd2065e9033f4,0x77e403b764197b0,0x3f3c21b9e10fc00,0xba210dd0086e804,0xc843f4821]),(readPacked [0x025fb210dd5086e,0x16e2c0b750053f0,0xb76805bb3c2dd98,0x3d642dda416ed10,0xfa218fd00c7a786,0xc863f4831]),(readPacked [0x031ea418f510c7a,0x1afd90c7ab063d5,0x03f8883f8039f80,0x3f004dff2207f21,0xfc02cfc0157e00a,0xc3f005d])]
def book3 : Codebook := ⟨[], #[0x7,0xb,0xd,0xf,0x13,0x17,0x1b,0x23,0x27,0x2b,0x33,0x37,0x3b,0x43,0x45,0x47,0x4b,0x53,0x63,0x67,0x6b,0x83,0x87,0x8b,0x93,0xa3,0xc3,0x103,0x114d30,0x219650,0x920010,0x920218,0x960010,0x961010,0xa20010,0xa20114,0xa20964,0xa20b6c,0xb20010,0xb6da60,0xd15550,0xd30010,0xd30218,0xd30e18,0xd51618,0xd75550,0xe19650,0xe30010,0xe30114,0xe30d14,0xf6da60,0x1051514,0x1051618,0x1114d30,0x1164920,0x1164960,0x1164d30,0x1219650,0x136cb20,0x136da60,0x1515164,0x1551020,0x1551618,0x1564920,0x1574d30,0x1574d70,0x1610020,0x1610030,0x1611060,0x1618e30,0x1651060,0x1651164,0x1651514,0x1a60964,0x1a61010,0x1a61050,0x1e70d14,0x1f64920,0x1f64960,0x1f64d30,0x1f6cb20,0x1f6da60,0x1f74d10,0x1f74d14,0x1f74d20,0x1f74d30,0x1f74d50,0x1f75510,0x1f75514,0x1f75550]⟩
def words3 : Array Nat := #[0xff000000ff,0xff000000ff00,0xffff0000ffff,0xf00ff000f00ff,0xaa00aa00aa00aa,0xf000f000f000f0,0xff00ff00ff00ff,0xa0a0a0a0a0a0a0a,0xf0f0f0f0f0f0f0f,0xf0f0fff0f0f0fff,0xf0fffff0f0fffff,0xfff0fff0fff0fff,0x3333333333333333,0x5500ff005500ff00,0x5555555555555555,0x5555ffff5555ffff,0x55ff55ff55ff55ff,0xaa00aa00aa00aa00,0xaaaa0000aaaa0000,0xaaff00ffaaff00ff,0xc4c4c4c4c4c4c4c4,0xf000f000f000f000,0xf0f00000f0f00000,0xf0f0f000f0f0f000,0xf500f500f500f500,0xf5f50000f5f50000,0xf5f5f5f5f5f5f5f5,0xff0fff0fff0fff0f,0xff55ff55ff55ff55,0xfff0ff00fff0ff00,0xffff00ffffff00ff,0xffffff00ffffff00]
def page3 := pageBank words3 8 88 30 #[(readPacked [0x003c05f400d0175,0x004c04f800f0179,0x00300df4017023e,0x5c3c0cf560f037d,0x584c0cfa00f033d,0x00780cf8018033e,0x003c15e4000047e,0x5c1c1939307065e]),(readPacked [0x004c19f800f067d,0x002c1df4017066e,0x5c3c1df530f0779,0x584c1d78010077d,0x5c4c1cf9713071e,0x00501d7a013071e,0x00601d79f17071e,0x802421b801e075e]),(readPacked [0x007021b8020087e,0x004425f4010097d,0x5c4c24b9613096e,0x704c25ba013093e,0x006025ba013092e,0x000029f801e096e,0x004c2cf800f0b7d,0x4c31f800f0c7d]),(readPacked [0x4c3c35c520f0d71,0x5c3c35d560f0d75,0x583c35c600f0d75,0x6c3c35c570f0d71,0x803c35c5d0f0d71,0x5c4c34d96130d76,0x006035da0130d36,0x39f801e0d76]),(readPacked [0x5c4c3ce96130f7a,0x00603dfa0130f3a,0x00603de80150f72,0x00683de80190f7a,0x00783dea01b0f7a,0x005c40f8016107e,0x008040f8000107d,0x604cfc000117d]),(readPacked [0x000051f801c137e,0x007c5cf80001576,0x000065f801c176e,0x806df80001a7e])]
def book4 : Codebook := ⟨[], #[0x7,0xb,0xf,0x13,0x17,0x1b,0x23,0x27,0x2b,0x33,0x43,0x45,0x49,0x4b,0x53,0x63,0x83,0x961010,0x961218,0xa20010,0xa20964,0xa20b6c,0xb20010,0xd30e18,0xd51618,0xd61010,0xd61218,0xd75550,0xe30d14,0x1114d30,0x1164960,0x1164d60,0x1164d70,0x1219650,0x136cb20,0x1515164,0x1551020,0x1551618,0x1611060,0x1651164,0x165136c,0x1651514,0x1a60114,0x1a60964,0x1f64960,0x1f64d60,0x1f6cb20,0x1f74d10,0x1f74d20,0x1f74d30,0x1f75510,0x1f75550]⟩
def words4 : Array Nat := #[0xff000000ff,0xffff0000ffff,0xf00ff000f00ff,0xf000f000f000f0,0xff00ff00ff00ff,0xf0f0f0f0f0f0f0f,0xf0f0fff0f0f0fff,0xf0fffff0f0fffff,0xfff0fff0fff0fff,0x3333333333333333,0x3b3b3b3b3b3b3b3b,0x5500ff005500ff00,0x5555555555555555,0x5555ffff5555ffff,0xaaaa0000aaaa0000,0xaaff00ffaaff00ff,0xc4c4c4c4c4c4c4c4,0xf000f000f000f000,0xf0f00000f0f00000,0xf0f0f000f0f0f000,0xf500f500f500f500,0xf5f50000f5f50000,0xf5f5f500f5f5f500,0xf5f5f5f5f5f5f5f5,0xff0fff0fff0fff0f,0xfff0ff00fff0ff00,0xffffff00ffffff00]
def page4 := pageBank words4 7 52 37 #[(readPacked [0x1a027200f0a0135,0x9e80603405e401e,0x0f09023d0000700,0x80dd40281a047a0,0xe0000681bc80002,0x01008db30f05040,0x236803c3411e400,0x0000e047d009868,0x2014f40261e085c,0x602ae803c]),(readPacked [0x1c0a7b30f0d0539,0x8f00503c1478026,0x1b0e063d0098802,0x81dd40281e0c5c0,0x90000683be80002,0x01e0e7c0000d077,0x4be803c3425e400,0x20f0d0a71000070,0x3428c661e1a1463,0xa06853aec3c]),(readPacked [0x1a14e20140d0a71,0x3880583429c402a,0x1a0d0a71d8c0685,0x42dc40281e146c0,0xa00009861f00003,0x6221ae40140f0d3,0x73e80005c35e803,0x000130e3d000090,0x6439f4000281c7c,0xd871e8000]),(readPacked [0x26207c019130f2e,0xbf00006c45d8000,0xb])]
def book5 : Codebook := ⟨[], #[0x7,0xb,0x23]⟩
def words5 : Array Nat := #[0xff000000ff,0xf000f000f000f0,0xa0a0aff0a0a0aff,0xf0f0fff0f0f0fff,0xf0fffff0f0fffff,0x3333333333333333,0x3b3b3b3b3b3b3b3b,0x5555555555555555,0x5555ffff5555ffff,0xaaaa0000aaaa0000,0xc4c4c4c4c4c4c4c4,0xf0f00000f0f00000,0xf0f0f000f0f0f000,0xf5f5f500f5f5f500,0xffffff00ffffff00]
def page5 := pageBank words5 6 13 36 #[(readPacked [0x05022d00b080171,0x22dc0a08022900a,0x00008037900c090,0x060435008060474,0x43d00a08043900a,0xd0a080631000090,0x08077100e080671,0xd093d00f])]
def book6 : Codebook := ⟨[], #[]⟩
def words6 : Array Nat := #[0xff000000ff,0xa0a0aff0a0a0aff,0xf0f0fff0f0f0fff,0x3333333333333333,0x3b3b3b3b3b3b3b3b,0x5555555555555555,0xaaaa0000aaaa0000]
def page6 := pageBank words6 5 3 35 #[(readPacked [0x020138006050170,0x1c18100cc003])]
end Step127540Sens.B8
namespace Step127540Sens.B8
open Step127540Sens Step127540Sens.SixInputPrefix Step127540Sens.SixInputCompact Step127540Sens.MorningSuffix
namespace Layer6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book6 page6 (fun _ => none) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 3 0x0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (chunkSafe noNext c0)
end Layer6
end Step127540Sens.B8
namespace Step127540Sens.B8
open Step127540Sens Step127540Sens.SixInputPrefix Step127540Sens.SixInputCompact Step127540Sens.MorningSuffix
namespace Layer5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book5 page5 page6 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0x00001816040001e,0x200580002050000]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 6 (readPacked [0x07a004002005002,0x020000f60380802,0xc0b]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 1 0x0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (chunkSafe Layer6.safe c0) (appendSafe (chunkSafe Layer6.safe c6) (chunkSafe Layer6.safe c12)))
end Layer5
end Step127540Sens.B8
namespace Step127540Sens.B8
open Step127540Sens Step127540Sens.SixInputPrefix Step127540Sens.SixInputCompact Step127540Sens.MorningSuffix
namespace Layer4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book4 page4 page5 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0x8561581e158408c,0x806158560385611,0x01c284660d8560d,0x03c2b01c070ac2b,0x0ac0f06c030ac2b,0x0580e15856140a3,0x2b03c0f00c2b071,0x2b06c030ac2b01c,0x0601806140a301c,0x0c0300c040c0798,0xc030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 6 (readPacked [0x8460781e07828dc,0x8060780e0783607,0x80e0781e0180603,0x6e60181e0985607,0x01c1f01c1b01c10,0x00c0301c0301c03,0x01c0301c0700c03,0x3e0f300c0702c07,0x199063f9364d96e,0x0700c0f10c07031,0x0f03c0303c0f00c,0x0e1783034c0c01c,0x710c18155856038,0xb01c0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 6 (readPacked [0x856218360383034,0x072500803c641e7,0x0e0399e141431f0,0x016980601806000,0x0c0301c0301c030,0x1c0f00c2b07c2b0,0xac8f00c070ac070,0x00160d856538085,0x3100a1806158060,0x30ac032300f0ac0,0xc0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c18 : R 18 6 (readPacked [0x8f63d9364d9603c,0x1ec8f23cb01e63d,0x2380e0c07b1dc7b,0x8712cab11cb01e6,0x0e078180a25b1ec,0x1e0780e0780e158,0xfe078000d81e038,0x1c2b00c1b010141,0x1f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c24 : R 24 6 (readPacked [0x80e038060d8008c,0x80e0180e0380603,0x08cb01e60380603,0x000a31ec840601c,0x1b0105188621856,0x860381828c4303c,0x3c0701c404b60d8,0x3c4306c2706c070,0xc2b06c4303c0f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c30 : R 30 6 (readPacked [0x8360780e0383068,0x04e0d8361b83607,0x1c0703c0f0a0142,0x81e1581e021e270,0x80e0380e0380e03,0x0ac0f1014180e03,0x10c2b09c1b0ac0f,0x0ac0706c0f01c07,0x1581e1585082c1b,0x1580e0d80e15836,0x2b010598860780e,0xac070ac]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c36 : R 36 6 (readPacked [0x8460380e03818d2,0x80e0d8460380e07,0x80e0386e0380e03,0x2c07980e0384603,0xdcc7b1201809c63,0x15856158561f850,0x1d8560d8860d856,0x158361583621836,0xb02361405e15836,0x0f23c4733c972bc,0x500e04e579603cc,0x8c700bcb82864d9,0x306c1800c572]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c42 : R 42 6 (readPacked [0x938098e01597850,0x01c281460d80629,0x2180e0223306c07,0x07806018060381e,0x798560d80665886,0x9b1102318caf2c0,0xce0d866018803cc,0x6c1b01c043e60d8,0x7c1b00c1b0ac030,0x3306c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c48 : R 48 4 (readPacked [0x8fe438d6558c83c,0x33c9732ca41e65b,0x2d8be381431ecc7,0x8d8360d97637916,0x6f24cc313c5f1c0,0x306c]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (chunkSafe Layer5.safe c0) (chunkSafe Layer5.safe c6)) (appendSafe (chunkSafe Layer5.safe c12) (chunkSafe Layer5.safe c18))) (appendSafe (appendSafe (chunkSafe Layer5.safe c24) (chunkSafe Layer5.safe c30)) (appendSafe (chunkSafe Layer5.safe c36) (appendSafe (chunkSafe Layer5.safe c42) (chunkSafe Layer5.safe c48)))))
end Layer4
end Step127540Sens.B8
namespace Step127540Sens.B8
open Step127540Sens Step127540Sens.SixInputPrefix Step127540Sens.SixInputCompact Step127540Sens.MorningSuffix
namespace Layer3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book3 page3 page4 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0x8560f85615861c2,0x8561b896158660f,0x856098861b86e0f,0x82e0f83e0f8260f,0x86e0983e098260d,0x826098361582609,0x82609868018260f,0x123718260b85609,0x12c3704c270dc37,0x12c3704c270dc37,0x0dc370dc370dc37,0x07c1354c3715c37,0x01c3701c1f00c07,0x01c3709c1f0dc37,0x0dc371500701c37,0x1b89613859c2c03,0x038461385e0984e,0x0387e1b86e0984e,0x0380e080160984e,0x0386e0380e0b81e,0x0382e1380e0380e,0x0380e0386e0384e,0xf580e0784e0380e,0x5401c5403c374e1,0x5737d5b1dc5400c,0x3700c3708c370dc,0x3707c030dc3701c,0xc64980e9a32304c,0x2695826b38267da,0x2e0180e03826778,0x02f980e03806038,0xbc1304c2704c131,0x1c1301c5701c131,0x1c1307c1301c130,0x3c1301c1304c130,0x0c1307c6301c030,0x4c1300c03000130,0xc130]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 6 (readPacked [0x8ae038de02158a0,0x80e0383e098ae1b,0xd260186e5d80601,0x17c6f04c6f1b0b0,0x1bc6f1bc6f1bc13,0x05c6f00c5b07c03,0x03c6f00c2304c03,0x15c1f00c0301c03,0x01d6301c6f04c6f,0x15c030dc6f01c6f,0x1b8261b8685e677,0x1b86e1b86e0984e,0x1b80e0f8265b86e,0x2b86e0386e0386e,0x0187e038060786e,0x0187e038060786e,0x0186e0187e0186e,0x995e5d9769a1bae,0x1806018ae8d8e80,0xc05c9301d347860,0xf04c7b04cb704ca,0x300c0700c0704c9,0x301c0704c0300c0,0xe4980e9a4db01c0,0x64f8265b8265786,0xe0380e038264f82,0x6038260180e0386,0x607806038060780,0x6038060380]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 6 (readPacked [0x0361a03e03a6954,0x93e099b609aae08,0x8460383e0384609,0x806038060380603,0x8060380e0180601,0xd260180e0786e03,0x0fc5f13c3712c5c,0x0fc370dc1309c07,0x01c1315c1310c07,0x0fc0701c5b08c07,0x01c0701c070dc5f,0x0dc1f04c4301c17,0x01c0701c0701c07,0x6da1685a6e6c1f3,0x0f8060381677a2e,0x34fc13381c1180e,0xf38c1f38d0f43c1,0x301c1309c1f32c1,0x301c1304c1f00c1,0x2186e378919e8c1,0x2186e378961b826,0x378de1b86e1b826,0x098de37aae378de,0x018de038de2f8de,0x018de038de0386e,0x038de0386e0f8de,0x80a0334d0f96056,0xf01c3b51cdb55cf,0xdc3704c1]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c18 : R 18 6 (readPacked [0x9f017a4603948fa,0x996099c60804e09,0x80e098060382e09,0x8060380e0180601,0x04c13103ad8081b,0x01c1315c1304d37,0x01c1301c1301c6f,0x03c1304c1307027,0x00c1307c6301c03,0x04c0305c0300c03,0x04c1301c1359c13,0x05c1301c040ec13,0x1b86e2475b00c13,0x098861b86e9186e,0x1b86e1b80e0386e,0x038d8158ae1b80e,0x1b8be1b8061f806,0x018061b8061f80e,0x1b8ae3583e85806,0x1ba30218260f80e,0x5701c546e60186e,0x1f04c6f0dc6f01c,0x0300c030002f01c,0x4301d6300c030dc,0xbe1b86e247ab000,0x6e1b86e2586e098,0x6e0386e1b826098,0x1e098d8198ae1b8,0x061b8a81f80e018,0x06018061b8061f8,0x261b8ae3583e858,0x302380e0380e1b8,0x2d343760186e1ba,0x7d1b36cdb36d0b4,0xc3715c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c24 : R 24 6 (readPacked [0xa2601a269da70fa,0x8e6019be019be01,0x846038060009e01,0x046018060180601,0x3e0401111980600,0x07c37000c75503b,0xe1c030dc0300037,0x2ba362ba361ba70,0x2b9be6fa0e2b9be,0x0186e0386e0186e,0x91d961b8060786e,0x62a07e2ba161ba6,0xe2b9de6d8e62b9b,0x6018061b8060180,0xe0980e0980e0d80,0x68aa9e018ae0b80,0xb6099b6799e603a,0x0e099de099ae099,0xd1e180e01806098,0x6c1336d0b42c074,0x0c1327c1336c133,0x4c0300c0300c070,0xc0700c0412c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c30 : R 30 6 (readPacked [0x9fe1ba4603a6954,0x93e099b609a0609,0x80e0380e0180e09,0x81e0180e0181e01,0x80e0380e0180e01,0x3c60180e0780e1b,0x2dd032bcc752c88,0x0dc370dc0300d2f,0x6d9165798ea41e3,0x1b86e01806a996e,0x6f33c6f2f16986e,0x6f55c6f55c6f34c,0x5715c5715cbf1dc,0xae09881c7c5700c,0x262b86e2b8ae358,0xae2b80e2b86e098,0x262b88e2b8ae358,0xa85d8ae018ae018,0x963d86e2babe038,0x0e2b8262b83e2b8,0xae3790e0180e038,0x8d62b826206e298,0x8ae1b80e2d8ae2b,0x8ae038ae1b82609,0x8ae238ae2b8d62b,0x806038ae2f80609,0x80e2b80e378de2b,0x80e2b83e378de03,0x18ae018ae2b]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c36 : R 36 6 (readPacked [0x8f66991e3da686e,0x80609806018ee6d,0x31c6f21c6f4e21d,0x1cc6f39c6f2bc6f,0x07c0315c3715d57,0x01c0700c5700c23,0x2812f00c13150c3,0x0383ead9be59a60,0xe5798e3da6878ae,0x60180e2b8eeabaa,0xc8352d386960180,0xd0700cd300d3300,0xc0300c0301c7701,0xc0300c0f00c0300,0x8fe4591e03a6904,0x8f6099b6098f609,0x806098060180609,0x0ae0180e0180603,0x60380e00]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c42 : R 42 6 (readPacked [0x95e0198e03a694a,0x96e03aae03a0601,0x826018060180e03,0x81e018060181e01,0x8060187e0180601,0x4d2098060184601,0x1ec101605c18c07,0x00c132dc1336c13,0x00c0701c0700c37,0x0006701c0301c07,0x258ae09881b8c07,0x3586e0387e1b8ae,0x2b8ae2b86e2b8ae,0x098ae1b80e2b8ae,0x2b80e3783e038ae,0x218ae0386e2b80e,0x37976038ae038ae,0x3882637806018ae,0xaf1bcbb1bcbb1bd,0x000ecdf1bce71bc,0x0715c0704c0301c,0x1315c1f00c070dc,0x962b826205df0dc,0xd61b80e1186e378,0xde378ae1b8ae378,0x26378de378de378,0xde038ae0380e378,0xae0f86e018de038,0xa686ed6038de038,0x0266d8f67c0d037,0x18ae2b86e00]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c48 : R 48 6 (readPacked [0x86e2586e2586990,0x8ae0f8be2f86e15,0x8ae3586e318ae1b,0x83e2f86e0f8ae21,0x86e0f8de3786e21,0x8960f8361b8960f,0xd260f83e2b83e1b,0x11c3712c3712c34,0x0dc5707c1b06c37,0x15c4315c6b0dc57,0x17c3712c1f0dc1f,0x110730dc3712c1f,0x0dc4b07c1b0dc1f,0x07c1c1ec541dc1f,0x2b8de378de36553,0x1b856378ae3586e,0x2b8863783e23826,0x0380e378263780e,0x0386e0f8de038de,0x218ae0e0e6038de,0x3715c5715c57153,0x130dc4715c571ac,0x0715c4315c1f11c,0x5701c0715c1315c,0x430dc5707c5701c,0x6c1dc0715c0715c,0x398bc6f07c1f15c,0x260995e0f83e0f8,0x360f80e0f80e038,0x683d80e0f80e0f8,0x6e2583e0f83e0f8,0x6e2580e0f8360f8,0x6e2580e0f8360f8,0x8de3652bf83e0f8,0x8de358261580e21,0x826378260382615,0x84e0d8de0382603,0x8363780e0980e03,0x80e0380e0388603,0x603]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c54 : R 54 6 (readPacked [0x88e038862b8a968,0x80e0988e2b8d609,0x80e0980e098ae09,0x84e03886021262b,0x80e218260380e03,0x8be0380e0d8362b,0x15c571ac54b9603,0x15c6b15c4711c57,0x15c3715c6b0ac33,0x06c6f0dc6715c37,0x0dc570dc6c21c37,0x22c3706c570dc57,0x0f8395ec5423c54,0x0980e0986e0980e,0x0d80e0383e2f84e,0x0d8262f88e2980e,0x098260380e2180e,0x0d80e0380e0383e,0x1f072f980e1380e,0x1301c1023c1301c,0x1301c0701c1f01c,0x1b01c0707c0706c,0x2b0cc0706c0706c,0x4b0cc0706c1306c,0x0420c0706c1f06c,0xa67c0e657a686ec,0x3e2b8260995e6d9,0xdc6f2bc6f4e1f58,0x7c6f2bc6f2bc6c1,0x5c1f0ac0715cfb3,0x4c5704c0701c071,0x30dc1f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c60 : R 60 6 (readPacked [0x0f61b9661ba70c4,0x0061b9be599a61a,0x83e038260f83e1a,0x301d34784b83e03,0xb04c7f040581f08,0x304c0704caf04cd,0x425c0701c0704c1,0xe9a52b01c0701c0,0x67f826578384980,0xe09826578200d82,0xe038261380e0383,0xe0380e0383e0d80,0xe1380e0380e2183,0xd230dd348c60380,0x03f57c7b0dcfb0d,0xc0301c030dd670d,0xc070dc1f0ac1f07,0xc1c27c1f00c1f00,0x0d03998e9a1bb00,0x8ae018265da1646,0x1bd271bd388760f,0x1bcc71bcbb1b077,0x00c5700c0010d13,0x01c0715c1f0ac13,0xc3707c5701c13]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c66 : R 66 6 (readPacked [0x0f61ba4e1ba70ec,0x00e1ba3699a661a,0x83e0383e018061a,0x83e0384e0f8261f,0x742c881707c3551,0x300c0304c070d01,0x8e3413635a8140a,0x966392e91a16359,0x6e1b86e1b86e1b8,0x3e2386e2b86e0f8,0x3e1b83e1b83e2b8,0x3d347861a14e1b8,0x1c8f01063010835,0x1c3701c9301d0b0,0x0c0300c0300c030,0xe46300c0300c030,0x18de678d8438dea,0xb98e498de8f8de9,0x586e0183e1b8262,0xf826018062b86e1,0x74d1f583e1b8060,0x731c5731c5422c5,0x70dc5724d2342c5,0xf00c370dc0307c3,0x315c1300c3700c1]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c72 : R 72 6 (readPacked [0xa3e6398847a9074,0x8061b8685201649,0x70109307d34a555,0x30101f01d2301cc,0x300c0300c0301c9,0x300c1700c0307c2,0x300c3f00c0300c0,0x86ec0300c2300c0,0x6858f03795e63a6,0x20983e0380e1b97,0xc6f2bc6f49c6f4e,0x04744c6f21c6f2e,0xc0301c1315c0701,0xc0027c5704c0300,0x86e13849c2c3707,0x86e2586e2586e1f,0x83e2b8862b8d61b,0xabe0f8462b83e2b,0x86e0f86e2583e1b,0x8461b8962015e1b,0x86e2d83e1b83e0b,0x83e0e17e2a1660f,0x2cc3749c374e1ed,0x03c374605320c37,0x00c1f07c0701c34,0x00c2307c0307c37,0x2dc1f]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c78 : R 78 6 (readPacked [0x86e1186e2f8b9ae,0x8d61b86e2586e25,0x8ae2d83e2b8862b,0x8461b8961f8ae0f,0x8de1b83e1b83e2d,0x83e1b8960f82e37,0x8ae0f86e0f86e25,0x250a02d06f83e0f,0xf310b8414815064,0x301cbb4dcdb1eca,0x136c1c30c1f07c0,0xe1b9f61babe1ba4,0xe1ba8e1b9b6abaa,0xe0983e0183e0f83,0x60f8260980e0181,0xe0e18e0f86e1380,0xc6b2bc6b3128180,0xd6728d433ac6b26,0xc370dc370dc3712,0xc470dc570dc1f0d,0xc3707c3707c5707,0xa40bec3432c3707,0xa5603ace039f6b1,0x8060393e039b603,0x80601806018ae01,0x1]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c84 : R 84 4 (readPacked [0x94e039565f980dc,0x94e03a7e039c603,0x806018060180e03,0x8c6018060018601,0x1bc8b1bcfb1bd20,0x59ca31bd531bd53,0x0dc0301c0307c57,0x04c3700c570dc2b,0x623eb07c3700c1f,0xb38ae3d8ae578ae,0x1b8aeb3a6e6d8ae,0x0186e1b80603806,0x2b8262b86e0183e,0xf752c8b2bcc43a6,0x030dc3432d532dc,0x33c]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (chunkSafe Layer4.safe c0) (appendSafe (chunkSafe Layer4.safe c6) (chunkSafe Layer4.safe c12))) (appendSafe (appendSafe (chunkSafe Layer4.safe c18) (chunkSafe Layer4.safe c24)) (appendSafe (chunkSafe Layer4.safe c30) (chunkSafe Layer4.safe c36)))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer4.safe c42) (chunkSafe Layer4.safe c48)) (appendSafe (chunkSafe Layer4.safe c54) (chunkSafe Layer4.safe c60))) (appendSafe (appendSafe (chunkSafe Layer4.safe c66) (chunkSafe Layer4.safe c72)) (appendSafe (chunkSafe Layer4.safe c78) (chunkSafe Layer4.safe c84)))))
end Layer3
end Step127540Sens.B8
namespace Step127540Sens.B8
open Step127540Sens Step127540Sens.SixInputPrefix Step127540Sens.SixInputCompact Step127540Sens.MorningSuffix
namespace Layer2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book2 page2 page3 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0x0000201611a523a,0x9a6239e69fa4e22,0x8461b8a61185e23,0x8460383e1185e07,0x846038761b86e07,0x8160380e0783607,0x80e0386e0380e09,0x80e038261180e03,0x80e0380e0386807,0x4b3c180e0584603,0x35ce333c474bc47,0x0ec733dd4b2ec73,0x0ec1b18c1b11c63,0x18c1b03c1b05c0f,0x05c0f02c4710c63,0x06c3706c4703c1b,0x03c0f08c1303c0f,0x08c0f03c0f03c63,0x23a06a3a3e11a52,0x23a5e239eea198e,0x0383e078461b8a6,0x1185e1b86e07846,0x078360784603876,0x0380e1b80e0380e,0x0380e098460380e,0x020260380e0386e,0x31ae60381603846,0x8311c5b18c83201,0x5b18c8320c9318c,0x8318c8318c8311c,0x8318c8318c8318c,0x8325caf18c8318c,0x7318c6f25d4b18c,0x5325c3725c6b0dc,0x830dc5318d470dc,0x3718c830dc5318c,0x2320c5806c6318c,0x5718c8319c870dc,0x832bce30dc230ec,0x6718c9b0dc3b18c,0xab0d0232501f0dc,0xce71906947830dc,0xc65d8ce6b8ce718,0xc6238c6418ce7f9,0x7603806318061d8,0x060187601876018,0x0609806338c6018,0x6e0180601826018,0x060180605816318,0x8c834a42d806018,0x0caf36caf38caf3,0x8c3b0ed2f45ce33,0xac6318c4718c3b1,0x0c6319c630ec631,0x9c6320c9718c632,0xdc970dc9704c971,0xdc0b18c3714c970,0xdc6320c3718c830,0x2718c630]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 6 (readPacked [0x9ae7199e97a51c2,0x9a609976099a609,0x806038060780609,0x83e0382e038d601,0x816018160182601,0x806018060780601,0x806018060780e01,0x393718060581601,0x31c0c05c0f3601b,0x00c0725c0f3dc0f,0x03c2300c070ec07,0x00c0701c0f06c07,0x00c0701c0700c07,0x01c0708c0300027,0x01c0700c0700c0b,0x0f99e35a5208c07,0x5198e51a96519b0,0x0381e3592e699a6,0x038260592e4b81e,0x03816078264b83e,0x0788e0382603816,0x0980e0380e0792e,0x1780e0392e03818,0x0380e1f80e05808,0xd808ccf08d290e6,0xd311cd337cdf11c,0x0f01c0f08c3711c,0x0f06c0f01c370dc,0x0f08c0708c0701c,0x0701c0701c3701c,0x2701c0b03c2311c,0x2701c0b0dc230ec,0x2b01c0b01c2302c,0x469587e8475b010,0x4e5f8d6798d6859,0x86318761f8de699,0x1e0782e038161f8,0x2e038160380e0d8,0x0e0380e0d81e078,0x1e0782e03816038,0x0e0380e0380e078,0x003727d28ff6038,0x8cf328cc728cdb2,0x1c3b1ac5720cd32,0x1c3b0dc3703c230,0x1c0703c1b03c3f0,0xac0707c0719c1f0,0x4c0701c0701c371,0x1c3706c0f0fc070,0xc0701c0701c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 6 (readPacked [0xa1651a56519e1e0,0x9a653a7e539e685,0x92e0d82e4b8767b,0x81e0d82e078160d,0x81e058de4b92e0d,0x81e3781e0d8e64b,0x836078360b81e11,0x07e0781e0607607,0x10d1f27d2904606,0x28cf328d3f28d00,0x03c3f25c534bcd3,0x25c9703c2301c3b,0x01c6b01c0f1bc97,0x01c9701c0707c0b,0x04c071ac0702c07,0x0104701c0f0fc07,0x01c070104b01c07,0x498c6419509cd73,0x41956498c641946,0x418c6419401b8c6,0x558c6558c6418c6,0x578c6558c6558c6,0x519669d96021966,0x1b9664f86e538c6,0x4386e4f87685966,0x4f8763b8c6558ce,0x1d8c6558ce8586e,0x859664d8c63386e,0x118c64186ea3966,0x2986e118c65586e,0x880ae1b8c61b8c0,0xab4a41186e1d86e,0x673ec6742c673ec,0x3b0ec6b3fd0f2fc,0x6301c3f18c3b18c,0x3b00c3b00c3b18c,0x0319c9725c0300c,0x0300c6f00c0304c,0x3b00c0b01c3700c,0x0300c030ec0300c,0xa6300b226c0300c,0x5e9fa7e31a06300,0x1e1f86e1a28e31a,0x6e1b86e1b8a61b8,0x8e3186e1b80e1b8,0x760386e3581e4a0,0x6e018760186e018,0x060c0be01806018,0xce0380e0386e319,0xa3e98061b868340,0xcc6742c6742d2b4,0xbc6b45d0f2dc673,0x1c030ec0705c601,0x0c3b00c0b01c030,0x903b00c0300c3b0,0x0c0300c0304c031,0x2c0b01c6b0dc030,0x8c0300c0b00c030,0xc001]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c18 : R 18 6 (readPacked [0x9e685a164fa51ea,0x9a6519e6519e651,0x92e0780e0792e7b,0x92e0f80e098164b,0x80e0580e0581e09,0x81e4b81e3780e09,0x0be0381e0380e03,0x80e0580e1180e02,0x400574742580e03,0x34c0f4fc0c13c0f,0x19c0700c0718c0f,0x06c0703c3f00c07,0x0304b00c0701c0f,0x1ec0300c0300c07,0x02c0700c0b01c04,0x00c0453c0701c03,0x02c0701c0419c07,0x85a569478300c07,0x5b8267982679a16,0x0180e0182e69826,0x0b80e358060180e,0x05806098060f80e,0x0607e0180605806,0x020e60180601806,0x01806000c60180e,0x234a3c180605816,0xf32dc473cd0b42c,0x0f0dc473dc473dc,0x0f01c370dc0f01c,0x230fc0701c0f06c,0x0701c070dc0703c,0x370ec0702c041cc,0x0702c0702c0702c,0x521cc0708c6b16c,0x0e239e689a3611a,0x6e239e6239a679a,0x0e1b86e0780e078,0x460380e07836078,0x683580e07846038,0x460b80e0380e038,0x461d84e03816078,0x460584e038161b8,0x56020ee03816038,0xbce72bd332bcc8f,0x2cc34fcbf2bcdb2,0x2c8309c630ec3b3,0x0c6318c6320c630,0x8c8325c0b18c632,0xdc630dc63250871,0xdc6320c3702c630,0xfc630dc630dc630,0xc601]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c24 : R 24 6 (readPacked [0x9b6579ce57a6212,0x9ae9d9e65799657,0x9063183e4185ea5,0x88e1d8c63190631,0x8c6318763187631,0x86e319064b82631,0x92e1b8e63186e31,0x8c61b8c64186e09,0x8c0418c61b8c61b,0x40c9747c94233e9,0x0ec9738cb343c97,0x19c6318c8318c07,0x01c630dc630dc07,0x11c6318c8318c63,0x03c631bc0303c63,0x01c0725c9718c03,0x18c0718c1b25c97,0xa1a51e0c6300c63,0x339de339d633996,0x3187e359764f97e,0x018c6018ce31906,0x1d8061d806058c6,0x0f8164b92e01806,0x058c60180601806,0x01876018061d806,0x890260180601806,0x0f25cdb25ce7250,0x6301c3b25ce34fd,0x3718c3718c6320c,0x6320c6318c0718c,0x6300c0f18c4718c,0x6301c6050c6300c,0x1b18c5024c3718c,0x9700c0701c0718c,0xa66947d26c63250,0x8ce6d8ce738ce63,0x8c61f8d661a7e5b,0x8c6018c6018c641,0x8061d8061d8061d,0x876018ce3013e01,0x806018061d80601,0x80605816318061d,0x80600146018ce01,0x3bccb3ac9f4a3d5,0x2eca33cca331ca3,0x25c0f01c9701cc7,0x25c3b01c671ac97,0x01c3f01c0b03c47,0x25c0703c4701c67,0x24c0703c0701c07,0x01c3f01c0b01c04,0x301c07]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c30 : R 30 6 (readPacked [0x9b6659ce35a5208,0x98e9f96e3798e37,0x8c60780e3180e37,0x8c61d80e0981631,0x80e1f80e1d81e23,0x80e3180e07808a9,0x8260387e0215603,0x8c04b80e0788e03,0xf56038d60380e03,0x03cf303cdb4dce4,0x20c0303d3f03cdf,0x01c0303c0301c00,0x01c0301c0701c03,0x04c0701c070009b,0x01c0703c3f00c07,0x01c3f01c0718c3f,0x010a700c0702c07,0x65a3e4fa51e0c07,0x51a7e51a7e51a06,0x039284380e63976,0x3588e4b92e078d6,0x0f80e0392e0381e,0x0580e0f92e1d80e,0x4f80e078d60380e,0x038160380e03808,0xe74cd28fa60383e,0xdf05d0704cdb32c,0x001fc0305d2705c,0x0303c0700c0303c,0x0303c0300c0300c,0x0b02c0300c0028c,0x0b03c4700c0b00c,0x0b00c0b0ec2700c,0x9b00c0b02c2700c,0xde6c166738d6948,0xdea409e798de638,0x0e1d8c64180e1d8,0x460b8c63181e1f8,0x3e0380e078c6078,0x0e3180e078d6038,0x7e0b80e03846038,0x0e038c05b80e078,0xd60380e03816058,0xed1f27d29046038,0x8cf328cc728d002,0x5c8301c1c05cd32,0x5c9703c3f01c1f2,0x1c0f25c0f1ac6f2,0x5c0703c3f05c070,0x1c0708c0b01c072,0xfc0703c3f01c130,0x1c0701c0701c042,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c36 : R 36 6 (readPacked [0x9264192641921b8,0x9b64195e4192641,0x9163991e4191e57,0x926299b6418a657,0x95640186298fe41,0x92629866418a065,0x8a64018e2986641,0x24c90646381a067,0x1fc33230df23c8b,0x17c3035c7b240e3,0x130e436c3324c33,0x619068190694783,0x6b9567da0677900,0x1b86e1586e29906,0x319061b8c61b8a6,0x0d8c6378363188e,0x4b92e0d8d61186e,0x1b8a60d82e1b836,0x0d8c60d86e29836,0x8336c834a3e9836,0x033ccdb36c8031c,0x3711c3714c8336d,0x830dc630dc530dc,0x1b18c1b18c4718c,0x1b0dc5306c6b0dc,0x1b0f0eb0dc3714c,0xef06c1b05c230dc,0x51c2c1b060f3180,0xde51a00641ae4fa,0x2e6d9ae519e6519,0x8e078560387e4b9,0x2e0780e0788e4b8,0x2e4b80e0780e079,0xd60381e0380e118,0x0e0380e1f80e0a1,0x6c6b4a3c180e038,0xcc6f36c6f360cc3,0xfc6318c6f36d033,0x1c6311c0f11c070,0x1c0f18c0f01c0f1,0xfc043ec6301c0f0,0x3c0701c0708c070,0x1c1705c603bc070,0xc071ac070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c42 : R 42 6 (readPacked [0x9b0681ce11a51f4,0x006159b6159e66d,0x81e0780e0d83614,0x80e0d80e0780e07,0x8307980e0780e03,0x82e0382e0b80e03,0x82e0782e1586603,0x82e0d82e2986603,0x20d29046021ee03,0x47ceb200c320d1f,0x19c6720ce32ad0b,0x0dc1f0dc3714c1b,0x20c371ac630dc53,0x19c6306c630ec63,0x25c3706c370ec1b,0x06c130dc5306c97,0x18c1b0dc1b0dc53,0x739069487306c1b,0x859ce7390063906,0x0d82609906700a6,0x2986e1d86e1b8a6,0x1d8c64186e3186e,0x1b8a60d8c60d8c6,0x1b8361b8a60d8ce,0x1b88e0d8208186e,0x3020e0d86e35836,0xb0323718360c216,0xb342cb332cb02ec,0x9725c972501b38c,0x070dc2325c6320c,0x0318c3b25c1b11c,0x0325c0725c6306c,0x3706c9700c9700c,0x630610300c9700c,0x964a1664a199f4c,0xc64a0382ba164b9,0xc631906318c6318,0xc60d88e0386e1f8,0xc631836018c61d8,0x0631806018c6038,0xc61d86e31836318,0xc64a20e018c6018,0xd0d0f8e4b8360d8,0xd0230dd134dccb0,0x6c1b06c1b0d0070,0x6c0300c0f0115f0,0x6c0306c1306c030,0x6c1b06c3442c030,0x6c3714c0306c130,0x6c3714c0306c130,0x3c1b06c3714c1b0,0x4]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c48 : R 48 6 (readPacked [0xa3e4e1aea3a51c2,0x99e4fa164f9d64f,0x8464b9064b92e73,0x92e018760182603,0x8064b8060180603,0x92e018060f82601,0x8061d8060980601,0x4a3c18060180601,0x39c6b39c6836d37,0x18c6b33d1f42c6b,0x0ec070fc6320c63,0x00c0718c030ec03,0x49c0300c6300c03,0x00c0307c030ec00,0x04c0300c6300c3b,0xeac0319c0300c13,0x579ce561be57a61,0x7399e8fa16579ce,0x3188e1f8c631906,0x4022631826318c6,0x3186e3186e31906,0x8d86e0992e1b8e6,0x1b8c61b8c61b928,0x918c08f86e098c6,0x9c38c534a3ad8c0,0x9c0dc9f42c9f39c,0x070dc1b06c5333c,0x0306c6707c0300c,0x2f00c1f00c0300c,0x3b00c1300c6707c,0x0300c0306c0f00c,0x1f00c1300c0300c,0x4073a6e947d300c,0x46678468d9ce738,0x08918360d840058,0x060183601806018,0x060d80609806018,0x060982601806018,0x36098a617806098,0x060983e17806098,0xa4758008b806098,0x1c8336c8339c834,0x8c833805b4208b3,0xdc530dc3b0dc230,0xfc6320c370dc530,0x7c6306c6306c630,0xdc5306c343fc1b0,0x4c3c4ac370dc1b0,0x6c3706c1307c371,0xdc604bc1b0dc670,0x306c184]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c54 : R 54 6 (readPacked [0xa0641a3e41a5226,0x9c6559f04799641,0x86e0f86e358d641,0x9061b86e2986e29,0x8c6338363187e31,0x83e1b8a61d8c60d,0x92e1b8361b83633,0x8361b8a60d8264b,0x8c60d86e0d86e29,0x3a1004a0dd8360d,0x01c0c0905c240bc,0x83928963eb06c63,0x4b9285b92877928,0x0d856300c831928,0x0780601806018c6,0x3467e1b836038c6,0xa30d0f30d10b0d1,0x1b0d00f0d068260,0x0307c1b00c0706c,0x3d10c451e13f06c,0x1dc0429c042bc04,0x00c0703c040ac04,0x0013f00c0300c03,0x579ca12c0300c03,0x57a6657996579b6,0x31906a59ae9d9f6,0x318c6298c6238c6,0x31826318a61f8c6,0x3186e3190640296,0x0992e1b8e63186e,0x1b8c61b928ab86e,0xad86e098c61b8c6,0x18c0af8c0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c60 : R 60 4 (readPacked [0x98e4fa06a3a3a08,0x9a64fa564f9e64f,0x80e3592e4b92e97,0x8064b806018ce01,0x83e018ce0183e01,0x83e0183e4b8a601,0x28601806338ce01,0x806002a60180600,0xff60183e0182601,0x27cc727cdb14ce4,0x14cd327d2b27d0b,0x00c0301c0f06c1b,0x00c0306c6700c67,0x07c1b19c5300c03,0x04c0319c1f0bc03,0x00c1b03c030ec03,0x04c0300c0300c03,0x0c2494ac0307c03,0x020f602156021f6,0x018360205e02066,0x018060d82601806,0x0d8060180601826,0x0183e0180601876,0x2340d4747411806,0x234bc233cd3f48c,0x0703c1b06c234bc,0x0300c1b00c0300c,0x0300c1b00c0300c,0x1300c130014f00c,0x1306c5300c1300c,0x4b00c1300c1f00c,0x0304c1300c1319c,0xc]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (chunkSafe Layer3.safe c0) (chunkSafe Layer3.safe c6)) (appendSafe (chunkSafe Layer3.safe c12) (appendSafe (chunkSafe Layer3.safe c18) (chunkSafe Layer3.safe c24)))) (appendSafe (appendSafe (chunkSafe Layer3.safe c30) (appendSafe (chunkSafe Layer3.safe c36) (chunkSafe Layer3.safe c42))) (appendSafe (chunkSafe Layer3.safe c48) (appendSafe (chunkSafe Layer3.safe c54) (chunkSafe Layer3.safe c60)))))
end Layer2
end Step127540Sens.B8
namespace Step127540Sens.B8
open Step127540Sens Step127540Sens.SixInputPrefix Step127540Sens.SixInputCompact Step127540Sens.MorningSuffix
namespace Layer1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book1 page1 page2 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0x9b6719a6819f925,0x90e6b9ae6d98e49,0x8c64390e3790e47,0x89e318c6358ee47,0x86e1b8380989003,0x96479b8079ca08d,0x9e4192e819de899,0x061d89e198961d8,0xe61d89e2f90e419,0x160d8462f8be338,0x66198364188e1c0,0x964002e0d8900f8,0x460d86e198c60d8,0x460d8f60c04e2e0,0x3d0f2ccf00ecf90,0x902f2bc9740cd74,0xbcaf0ec4f0cc772,0x9cab2903728c872,0xb03f28c7728ca32,0x8c630cc3706c772,0xec4f060ff2804b2,0x3c1b0cc1810c1b0,0xe49f06c1f060581,0x1926759ee7b9fe7,0x2056439de6b9d66,0xa0663190e438864,0xf8802b8c6318d63,0x08a60f86e0e08e0,0x879d65d9be859ca,0x5a0c62f90e899b6,0x5b96e339162f90e,0x2f90e3391e5b90e,0x33916501e62f916,0x198f62f94033946,0x3391619846500ee,0x1983e2f86037866,0xfc9662e0fe2e0f6,0xc324cdf33ce741c,0x8417c8732cc743c,0x772308321c8723c,0x1f23c1f0dc601ac,0x30d0870dc1c1cc]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 6 (readPacked [0x9b84812e4d9f92c,0x92e6f9b6799d66f,0x84e4791e479164b,0x848518f04d8fe3f,0x150538484f84e29,0x42ccf2f09104620,0x20c9403ce00ecf7,0x20c9720c9720c97,0x1cc8f20c8b2d0ef,0x110f72dc732dc87,0x200af11c7f20c97,0x11c202dcaf20c47,0x200b311c2320c97,0x1c0bc2ec4720c47,0x739304ba167e4b3,0x4b9ce699f67b9ce,0x6790e439106592e,0x101863b89635928,0x6818e118961192e,0x802bc80363c1878,0xac0f0641ac8026c,0x2b11c2b05c8004c,0x3315c830ac2b11c,0x5704c5717c1315c,0x9f0ac1304c5b05c,0x130ac4704c0f27c,0x5704c2b04c2b11c,0x66401a9f4c1304c,0x88360e64013e401,0x8e1585e40028200,0xae418561588e158,0xae098ae098ae198,0x8e09856238262d8,0x286f85615826158,0x26158b609826078,0x1609820738a8718,0x808f280a02d0c0e,0x701b2804b280772,0x1c3327c3b27c9c0,0x1c9f00c2f00c0f0,0x0c0327c0300c030,0x00df00c0305c0f0,0x0c030bc0303c030,0xc0300c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 2 (readPacked [0x1162e1485c189e0,0x040260a62e0f62e,0x8662b8762b8ae2e,0x8ae0185e0185e03,0x8062b8060180603,0x82e0185e001f601,0x8062a1c60180601,0x8b6018060781e01,0x060a82f0d0fa601,0x06027060581f087,0x01c0b04c1306003,0x00c0304c0300c03,0x00c1039c0300c03,0x00c0f03c0300c03,0x04c0f11c2300c0f,0x00c0f05c2300c0f,0x3000eb00c0f]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (chunkSafe Layer2.safe c0) (appendSafe (chunkSafe Layer2.safe c6) (chunkSafe Layer2.safe c12)))
end Layer1
end Step127540Sens.B8
namespace Step127540Sens.B8
open Step127540Sens Step127540Sens.SixInputPrefix Step127540Sens.SixInputCompact Step127540Sens.MorningSuffix
namespace Layer0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book0 page0 page1 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 1 (readPacked [0x02e140300e0412c,0x848020000401808,0x82e0d8360f84613,0x800178260581813,0x068198060580015,0x602]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (chunkSafe Layer1.safe c0)
end Layer0
theorem final : ¬Possible full target (MorningSuffix.rootState 8 3) := Layer0.safe 0 _ (by decide +kernel)
end Step127540Sens.B8
namespace Step127540Sens.B9
open Step127540Sens Step127540Sens.SixInputPrefix Step127540Sens.SixInputCompact Step127540Sens.MorningSuffix
def book0 : Codebook := ⟨[], #[0xe7,0x920010,0xb6da60,0xd30e18,0xe30d14,0x1164920,0x1f64920,0x1f6da60,0x1f74d10,0x1f74d14]⟩
def words0 : Array Nat := #[]
def page0 := pageBank words0 11 1 7 #[0x7e]
def book1 : Codebook := ⟨[], #[0x17,0x27,0x33,0x37,0x47,0x4b,0x53,0x57,0x63,0x67,0x6b,0x77,0x7b,0x87,0x8b,0x93,0x97,0xa3,0xa7,0xab,0xb3,0xb7,0xc3,0xc7,0xcb,0xd3,0xe3,0xeb,0x107,0x10b,0x113,0x123,0x12b,0x143,0x14b,0x153,0x163,0x183,0x18b,0x193,0x1a3,0x1c3,0x920010,0xa20010,0xb6da60,0xd15550,0xd30e18,0xe19650,0xe30d14,0x1164920,0x1364920,0x1510020,0x1551618,0x1564920,0x1651514,0x1a61010,0x1f64920,0x1f6c920,0x1f6ca20,0x1f6da60,0x1f74d10,0x1f74d14,0x1f74d30,0x1f75510,0x1f75514,0x1f75550]⟩
def words1 : Array Nat := #[0x3333333333333333,0x8888888888888888,0xa0a0a0a0a0a0a0a0,0xaa00aa00aa00aa00,0xaaaa0000aaaa0000,0xc0c0c0c0c0c0c0c0,0xcccc0000cccc0000,0xeeeeeeeeeeeeeeee,0xf000f000f000f000,0xf0f00000f0f00000,0xfafafafafafafafa,0xfcfcfcfcfcfcfcfc,0xff000000ff000000,0xffaaffaaffaaffaa,0xffccffccffccffcc,0xfff0fff0fff0fff0,0xffffaaaaffffaaaa,0xffffccccffffcccc,0xfffff0f0fffff0f0,0xffffff00ffffff00]
def page1 := pageBank words1 10 20 13 #[(readPacked [0x7e23f0df84fc17d,0xc97e43f1df8cfc5,0xcfcd7e63f2df94f,0x83f3df9]),0xa3f4dfa4fd17e]
def book2 : Codebook := ⟨[], #[0x7,0xb,0x13,0x17,0x1b,0x23,0x27,0x2b,0x33,0x37,0x3b,0x43,0x47,0x4b,0x4f,0x53,0x57,0x5b,0x63,0x67,0x6b,0x73,0x77,0x7b,0x83,0x87,0x89,0x8b,0x93,0x97,0x9b,0xa3,0xa7,0xab,0xb3,0xc3,0xc7,0xcb,0xd3,0xe3,0x103,0x107,0x10b,0x113,0x123,0x143,0x183,0x203,0x920010,0x920110,0x920114,0x920218,0x921010,0x930e18,0x960010,0x961010,0x961050,0xa20010,0xb6da60,0xd15550,0xd30e18,0xd30e1c,0xd51618,0xd70e18,0xd75550,0xe19650,0xe1d650,0xe30d14,0xe30d1c,0xe70d14,0xf1d550,0xf1d650,0xf6da60,0x1164920,0x1164960,0x1164a20,0x1364920,0x136ca20,0x1510020,0x1510120,0x1511020,0x1514120,0x1514920,0x1514d30,0x1551020,0x1551618,0x1564920,0x1610020,0x1618a20,0x1618e30,0x1651514,0x1a61010,0x1e70d14,0x1f64910,0x1f64920,0x1f64960,0x1f64a20,0x1f64d10,0x1f64d14,0x1f64d30,0x1f6c920,0x1f6ca20,0x1f6cb20,0x1f6d650,0x1f6da60,0x1f74920,0x1f74d10,0x1f74d14,0x1f74d18,0x1f74d1c,0x1f74d30,0x1f74e18,0x1f74f1c,0x1f75510,0x1f75514,0x1f75550]⟩
def words2 : Array Nat := #[0x3300330033003300,0x3333333333333333,0x3333ffff3333ffff,0x3f3f3f3f3f3f3f3f,0x5555ffff5555ffff,0x55ff55ff55ff55ff,0x7777777777777777,0x8888000088880000,0x8888888888888888,0xa000a000a000a000,0xa0a00000a0a00000,0xa0a0a0a0a0a0a0a0,0xaa000000aa000000,0xaa00aa00aa00aa00,0xaaaa0000aaaa0000,0xaaaaa0a0aaaaa0a0,0xaaaaaa00aaaaaa00,0xc0c0c0c0c0c0c0c0,0xcccc0000cccc0000,0xcccccc00cccccc00,0xee00ee00ee00ee00,0xeeee0000eeee0000,0xeeeeeeeeeeeeeeee,0xf000f000f000f000,0xf0f00000f0f00000,0xf0f0f000f0f0f000,0xfa00fa00fa00fa00,0xfaaafaaafaaafaaa,0xfaf0faf0faf0faf0,0xfafa0000fafa0000,0xfafaaaaafafaaaaa,0xfafaf0f0fafaf0f0,0xfafafafafafafafa,0xfcfc0000fcfc0000,0xfcfcfcfcfcfcfcfc,0xff000000ff000000,0xff00aa00ff00aa00,0xff00f000ff00f000,0xffa0ffa0ffa0ffa0,0xffaa0000ffaa0000,0xffaaff00ffaaff00,0xffaaffaaffaaffaa,0xffccffccffccffcc,0xfff00000fff00000,0xfff0ff00fff0ff00,0xfff0fff0fff0fff0,0xffffaaaaffffaaaa,0xffffccccffffcccc,0xfffff000fffff000,0xfffff0f0fffff0f0,0xffffff00ffffff00]
def page2 := pageBank words2 9 102 22 #[(readPacked [0x027d3809f40017d,0x9f58027d4809d4f,0xd5c09d73027d640,0xf057d0011f40037,0x19f4e067d0015f4,0x21f80077d00]),(readPacked [0x097e6425f98097e,0x1f8f0b7e3829fb3,0xe3c31f8e0c7a383,0xe0c6ecc31fa40c7,0x39f8f0e7a0035fa,0x6439f980e7e48]),(readPacked [0x0e7eb839f9d0e7e,0xdf970e7acc39fb2,0xe603df930f3e483,0x00f7e643df990f3,0x3dfae0f7ea43dfa,0x5c3deb30f3ecc]),(readPacked [0x117acc45f80107e,0xdd971276cc49fb3,0xe0055fb314765c4,0x8177e0059f80163,0x61fb3177e645df9,0x8461f9c187e64]),(readPacked [0x187ebc61fa4187e,0x5fb3187ec461fb0,0xe9064fa1197e7c6,0xd197eac65faa197,0x69fae196ecc65fa,0x6dfb31a7e00]),(readPacked [0x1e7e0078f801d7e,0x5fa4217e0081f80,0xecc8df80227ecc8,0x3243eb891faa247,0x9df80267e0095fb,0xa5f80287e00]),(readPacked [0x2c7e00b0fb32a7e,0x5fb32e7e00b5f80,0xc])]
def book3 : Codebook := ⟨[], #[0x7,0xb,0xf,0x13,0x17,0x1b,0x23,0x27,0x2b,0x33,0x37,0x3b,0x43,0x47,0x4b,0x4f,0x53,0x57,0x5b,0x63,0x67,0x6b,0x83,0x85,0x87,0x89,0x8b,0x91,0x93,0xa3,0xc3,0x103,0x920010,0x920114,0x920218,0x92031c,0x921010,0x960010,0x960114,0x960218,0x961010,0x961014,0x961050,0xa20010,0xa20210,0xa20218,0xb20010,0xb6da60,0xd15550,0xd30e18,0xd30e1c,0xd51618,0xd5161c,0xd61a18,0xd70e18,0xd70e1c,0xd75510,0xd75550,0xe19650,0xe1d650,0xe30d14,0xe30d1c,0xe31514,0xe70d14,0xf1d650,0xf6da60,0x1120010,0x1164920,0x1164960,0x1364920,0x136ca20,0x136cb20,0x136da60,0x1510020,0x1510220,0x1511020,0x1511060,0x1514120,0x1514920,0x1514d30,0x1515060,0x1551060,0x1551618,0x155161c,0x1564920,0x1564960,0x1610020,0x1618e30,0x1619a60,0x161ca20,0x1651020,0x1651514,0x1a19650,0x1a60d14,0x1e70d14,0x1e70d1c,0x1e71514,0x1f64920,0x1f64960,0x1f64d10,0x1f64d14,0x1f64d20,0x1f64d60,0x1f65120,0x1f6ca20,0x1f6cb20,0x1f6da60,0x1f74920,0x1f74960,0x1f74d10,0x1f74d14,0x1f74d18,0x1f74d1c,0x1f74d30,0x1f74d50,0x1f74d70,0x1f75510,0x1f75514,0x1f75550]⟩
def words3 : Array Nat := #[0xaa00aa00aa00aa,0x1111ffff1111ffff,0x11ff11ff11ff11ff,0x2a2a2a2a2a2a2a2a,0x3300330033003300,0x3300ff003300ff00,0x3333333333333333,0x333333ff333333ff,0x3333ffff3333ffff,0x3f003f003f003f00,0x3f3f00003f3f0000,0x3f3f3f3f3f3f3f3f,0x5050f0f05050f0f0,0x50f050f050f050f0,0x5500ff005500ff00,0x555555ff555555ff,0x5555ffff5555ffff,0x55ff55ff55ff55ff,0x55ffffff55ffffff,0x5f5fffff5f5fffff,0x5fff5fff5fff5fff,0x7777777777777777,0x7777ffff7777ffff,0xa000a000a000a000,0xa0a00000a0a00000,0xa0a0a0a0a0a0a0a0,0xaa000000aa000000,0xaa00aa00aa00aa00,0xaaa0aa00aaa0aa00,0xaaaa0000aaaa0000,0xaaaaaa00aaaaaa00,0xc0c0c0c0c0c0c0c0,0xccc0cc00ccc0cc00,0xcccc0000cccc0000,0xcccccc00cccccc00,0xee00ee00ee00ee00,0xeeee0000eeee0000,0xeeeeee00eeeeee00,0xeeeeeeeeeeeeeeee,0xf000f000f000f000,0xf0a0f000f0a0f000,0xf0f00000f0f00000,0xf0f0f000f0f0f000,0xf5f5fffff5f5ffff,0xf5fff5fff5fff5ff,0xfa00f000fa00f000,0xfa00fa00fa00fa00,0xfaaa0000faaa0000,0xfaaaf000faaaf000,0xfaf0faf0faf0faf0,0xfafa0000fafa0000,0xfafaf0f0fafaf0f0,0xfafafa00fafafa00,0xfafafaaafafafaaa,0xfafafaf0fafafaf0,0xfafafafafafafafa,0xfcfcfc00fcfcfc00,0xff000000ff000000,0xffaa0000ffaa0000,0xffaaff00ffaaff00,0xffaaffaaffaaffaa,0xffeeff00ffeeff00,0xfff00000fff00000,0xfff0ff00fff0ff00,0xfff0fff0fff0fff0,0xfffaff00fffaff00,0xfffcff00fffcff00,0xfffff000fffff000,0xfffff0f0fffff0f0,0xffffff00ffffff00]
def page3 := pageBank words3 8 161 31 #[(readPacked [0x012811e80120179,0x00004fa000008f4,0x00023e8000037d0,0x400aea000011e40,0x0033e802a057d00,0x80ee280701dd400,0x03bea01e07754e3,0x0e7aa8781cf540f,0x8c3c]),(readPacked [0x31003baa71e0771,0x0800efa00ac1df6,0x1383baa82707750,0x8c10eb189c1dd55,0x384ba801e093d00,0x016fa000029f401,0x063e801c0c7d000,0x18ea011831f400f,0x4e]),(readPacked [0x009073e80110d7d,0xc3e20f200443df4,0x23083c8046107d8,0x3422fa006445f40,0xf08be801c117900,0xc227aa87844f540,0x089e8020117d8c3,0x227a00a045f4011,0x54]),(readPacked [0x01608be802a117d,0x07822fa00d045f4,0x2308be8041117d0,0x4e22f2011844f40,0xd093c8018127d00,0x424f2006849f4e0,0x093e801e1279003,0x24fa00a049f4010,0x54]),(readPacked [0x019093e802d127d,0x08a24fa010449f4,0x13893c8046127d0,0x3c28fa00004df40,0x40b3e801c157d00,0xc2cfa00a859f401,0x0c9f0000177d008,0x36fd187868fa30f,0x50]),(readPacked [0x0208dbf002a1b3e,0x03c38f401186cf8,0x8f0e3d2a1e1c3a5,0x5638fd04a871ba0,0x00e3946411c5e00,0x03af4009470e939,0x0f1f461f1e3a008,0x3c7d188c78da310,0x5450]),(readPacked [0x3140f1f44281e3e,0x0523cfcd0a079ba,0x150f1f3c2a1e3e0,0x543c5d18a878fa0,0x58f3f002b1e3e82,0x83c7d18ac78f801,0x8f1f00401e3e8c6,0x3c7c011078fa320,0x8c]),(readPacked [0x4138f3d27201e72,0xc4e3c74a89c78e9,0x158fbf00231f768,0x563ef4008c7dc80,0x2103b46371f7a00,0x042ed189c81d801,0x129f002b2376008,0x4cfc011894f801f]),(readPacked [0x018143f002b277e,0x06650fc00cca0f8,0x17953f0034286e0,0x6454dc00cca8f80,0xb15bf413a2a2e00,0x4567c00e0adf801,0x173f00002b7e007,0x64fc0000c5f8000,0x8c]),(readPacked [0x023199f0042333e,0x0006afc0118d1f8,0x001cbf0046377e0,0x7a743c0100e8f80,0x09d0f00403a1e8c,0x07cfc0118ecfa32,0x1f9f00403f3e000,0x84fc000101f8023]),0x437e]
def book4 : Codebook := ⟨[], #[0x7,0xb,0xf,0x13,0x15,0x17,0x1b,0x23,0x27,0x2b,0x33,0x35,0x43,0x47,0x4b,0x53,0x63,0x83,0x961010,0x961014,0x961018,0x961050,0xa20114,0xa20210,0xb6da60,0xd15550,0xd30e1c,0xd51618,0xd5161c,0xd61a18,0xd75510,0x1114120,0x1164920,0x1164960,0x136ca20,0x136da60,0x1511060,0x1514d60,0x1551618,0x1571e18,0x1651514,0x1a60010,0x1a60d14,0x1e70d14,0x1e70d1c,0x1e71514,0x1f64960,0x1f64d10,0x1f6da60,0x1f74d14,0x1f74d1c,0x1f74d30,0x1f74d50,0x1f75510,0x1f75550]⟩
def words4 : Array Nat := #[0x555ffff0555ffff,0x1100ff001100ff00,0x111111ff111111ff,0x1111ffff1111ffff,0x11ff11ff11ff11ff,0x2a002a002a002a00,0x2a2a00002a2a0000,0x2a2a2a2a2a2a2a2a,0x3300ff003300ff00,0x3333333333333333,0x333333ff333333ff,0x333f33ff333f33ff,0x3f003f003f003f00,0x3f3f00003f3f0000,0x3f3f3f3f3f3f3f3f,0x5050f0f05050f0f0,0x5500ff005500ff00,0x5550fff05550fff0,0x5555550055555500,0x555555ff555555ff,0x5555ff005555ff00,0x5555ffff5555ffff,0x555f55ff555f55ff,0x55ff55ff55ff55ff,0x55ffffff55ffffff,0x5f5fffff5f5fffff,0x7700ff007700ff00,0xa0a00000a0a00000,0xa0a0a0a0a0a0a0a0,0xa0a0aaaaa0a0aaaa,0xaa000000aa000000,0xaa00aa00aa00aa00,0xaaaa0000aaaa0000,0xaaaaaa00aaaaaa00,0xc0c0c0c0c0c0c0c0,0xc4c4ccccc4c4cccc,0xc4ccc4ccc4ccc4cc,0xcccccc00cccccc00,0xcceecceecceeccee,0xd5d5ffffd5d5ffff,0xd5ffd5ffd5ffd5ff,0xeeee0000eeee0000,0xeeeeee00eeeeee00,0xeeeeeeeeeeeeeeee,0xf000f000f000f000,0xf0a0f000f0a0f000,0xf0f00000f0f00000,0xf0f0f000f0f0f000,0xf500f500f500f500,0xf500ff00f500ff00,0xf5f50000f5f50000,0xf5f5f5fff5f5f5ff,0xf5f5fffff5f5ffff,0xfafaf0f0fafaf0f0,0xfafafaf0fafafaf0,0xff50fff0ff50fff0,0xffaaff00ffaaff00,0xffeeff00ffeeff00,0xfff0ff00fff0ff00,0xfff0fff0fff0fff0,0xfffff000fffff000,0xffffff00ffffff00]
def page4 := pageBank words4 7 124 38 #[(readPacked [0x1008f40002d017d,0xe400000037d0000,0x03a043d00008010,0x5750000f810f400,0x0002019e4000230,0x01de400000067d0,0x400000077d00002,0x21087900008021e,0x790000f821f4000,0xb021c40003e08]),(readPacked [0x8428d40002c0975,0xc4030210a3df88c,0xc210a31b4b08429,0xa75f8b08428c6f2,0x0c0b029d40002b0,0x82dd403e210b350,0x4000220b7100008,0x3b0c750000c02dd,0x5d00008435f4000,0xb035d40003e0d]),(readPacked [0xb039d40003e0e3d,0xf402c200f710000,0xc210f7100f8843c,0x07d00f8b03dd402,0x0b45841b4000111,0x840f402f16102d0,0x402f16113d00f85,0x14137900000049f,0x7100f88450e4000,0xc08851e40262214]),(readPacked [0xc051f4000261475,0xe40002614710000,0xe3414790000c051,0x53d00f8dc51e403,0x0f87058f4000161,0x859e403e1d163d0,0x402d20167900007,0x20167900bc8058e,0x3900c08458f403c,0xf88c58f403e2216]),(readPacked [0x9858d4000241675,0xf402f2d163d00f8,0xe2d163d00f4b458,0x67d00d8b459b403,0x0e4bc58f40002e1,0xc58f403b2f163d0,0x403c2f162d00f8b,0x30167d0000c058f,0x7d00f8c058f4000,0xcc58f40003216]),(readPacked [0xd858f403e35163d,0xf400038167d00f8,0xe3c163d0000ec58,0x63d0000f458f403,0x0b08c59c40003e1,0x058e402d2c16790,0x403e2c163900bcb,0x2118790000ec5de,0x7900bc8460e402d,0x9461d403c2118]),(readPacked [0xc061f403c2f186d,0x7400031185d0000,0xc23187100f8f061,0x8710000a860e402,0x000b465f4000271,0x065f40002f193d0,0x40003e193d0000f,0x001b7d00f88468f,0x3e00f0bc7cb8000,0xf8f07c78000301f]),(readPacked [0x8884e8026222132,0xf803026213600c0,0xc2321320000c084,0x13a0000ac84ebe2,0x0dc9889c80302c2,0xc8dd803730226a0,0x400000287d0000a,0xa5f])]
def book5 : Codebook := ⟨[], #[0x7,0xb,0x13,0x23,0x25,0x43,0x136da60,0x1a61050,0x1f75710]⟩
def words5 : Array Nat := #[0x111111ff111111ff,0x2a002a002a002a00,0x2a2a00002a2a0000,0x2a2a2a2a2a2a2a2a,0x3333333333333333,0x333333ff333333ff,0x3f003f003f003f00,0x3f3f00003f3f0000,0x3f3f3f3f3f3f3f3f,0x5050f0f05050f0f0,0x5500ff005500ff00,0x5550fff05550fff0,0x555555ff555555ff,0x5555ff005555ff00,0x5555ffff5555ffff,0x55ffffff55ffffff,0xaa00aa00aa00aa00,0xaaaa0000aaaa0000,0xaaaaaa00aaaaaa00,0xc0c0c0c0c0c0c0c0,0xc4c4c4ccc4c4c4cc,0xc4c4ccccc4c4cccc,0xcccccc00cccccc00,0xd5d5ffffd5d5ffff,0xd5ffd5ffd5ffd5ff,0xeeeeee00eeeeee00,0xeeeeeeeeeeeeeeee,0xf0f00000f0f00000,0xf0f0f000f0f0f000,0xf5f0ff00f5f0ff00,0xf5f5f500f5f5f500,0xf5f5f5fff5f5f5ff,0xf5f5ff00f5f5ff00,0xfafafaf0fafafaf0,0xff50fff0ff50fff0,0xfff0fff0fff0fff0,0xffffff00ffffff00]
def page5 := pageBank words5 6 51 38 #[(readPacked [0x5005d4000120139,0xe40001b02710000,0x025033d0094100c,0x43900006c0dc400,0x0946c11c4025120,0x814c401a1205310,0x4013120631746c4,0x13067100744818d,0x710094481c74022,0x946c1d5401b1207]),(readPacked [0x4824c40251b0835,0xb40001a0975946c,0x00e0a3d00702c28,0xb5d00743c28b400,0x0004431e4000230,0x834c4000250c3d0,0x401d120d39005c4,0x170d7100945435c,0x6900885c35c4020,0x7c35e40221d0d]),(readPacked [0x4c3ce4017130f31,0xd4025160f350074,0x31c0f2d00745c3c,0xf3d0000743cf402,0x000843cf40001e0,0x03cc4025230f1d0,0x40001a0f39946c5,0x1c102d00746c3ce,0x1d00007440f4024,0x685048c80252410]),(readPacked [0x6c61c400025183d,0x1b19710000])]
def book6 : Codebook := ⟨[], #[]⟩
def words6 : Array Nat := #[0x111111ff111111ff,0x2a2a00002a2a0000,0x2a2a2a2a2a2a2a2a,0x3f003f003f003f00,0x3f3f00003f3f0000,0x3f3f3f3f3f3f3f3f,0x5500ff005500ff00,0x5555ffff5555ffff,0xaaaa0000aaaa0000,0xc0c0c0c0c0c0c0c0,0xd5d5ffffd5d5ffff,0xeeeeee00eeeeee00,0xeeeeeeeeeeeeeeee,0xf0f00000f0f00000,0xff50fff0ff50fff0,0xffffff00ffffff00]
def page6 := pageBank words6 5 11 37 #[(readPacked [0x120262000060174,0xb880403408c4014,0x0d0904110000601,0x014d40001808ab0,0xd00604831880003,0x814106200f0e070,0x40342cc401])]
def book7 : Codebook := ⟨[], #[]⟩
def words7 : Array Nat := #[0x111111ff111111ff,0x2a2a00002a2a0000,0x2a2a2a2a2a2a2a2a,0x3f003f003f003f00,0x3f3f00003f3f0000,0x3f3f3f3f3f3f3f3f,0xaaaa0000aaaa0000,0xd5d5ffffd5d5ffff,0xeeeeee00eeeeee00]
def page7 := pageBank words7 4 7 28 #[(readPacked [0x400401540030170,0x317060130005013,0x831907041100902,0x90])]
def book8 : Codebook := ⟨[], #[]⟩
def words8 : Array Nat := #[0x111111ff111111ff,0x2a2a00002a2a0000,0x3f003f003f003f00,0xaaaa0000aaaa0000]
def page8 := pageBank words8 3 2 27 #[0x20180880020130]
end Step127540Sens.B9
namespace Step127540Sens.B9
open Step127540Sens Step127540Sens.SixInputPrefix Step127540Sens.SixInputCompact Step127540Sens.MorningSuffix
namespace Layer8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book8 page8 (fun _ => none) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 2 0x0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page8 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (chunkSafe noNext c0)
end Layer8
end Step127540Sens.B9
namespace Step127540Sens.B9
open Step127540Sens Step127540Sens.SixInputPrefix Step127540Sens.SixInputCompact Step127540Sens.MorningSuffix
namespace Layer7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book7 page7 page8 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0x080002c00400800,0x40080]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 1 0x0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page7 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (chunkSafe Layer8.safe c0) (chunkSafe Layer8.safe c6))
end Layer7
end Step127540Sens.B9
namespace Step127540Sens.B9
open Step127540Sens Step127540Sens.SixInputPrefix Step127540Sens.SixInputCompact Step127540Sens.MorningSuffix
namespace Layer6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book6 page6 page7 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0x3c0160100200020,0x80da00e00003600,0xa00]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 5 (readPacked [0x28080181780100d,0x1801e00600]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (chunkSafe Layer7.safe c0) (chunkSafe Layer7.safe c6))
end Layer6
end Step127540Sens.B9
namespace Step127540Sens.B9
open Step127540Sens Step127540Sens.SixInputPrefix Step127540Sens.SixInputCompact Step127540Sens.MorningSuffix
namespace Layer5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book5 page5 page6 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0x00e0781e0781846,0x0c1440001781e06,0x000405301c0f05c,0x781834c00020298,0x582e0b8160]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 6 (readPacked [0xcbc0c0202d8080a,0x060781e0781e060,0x60581e060780]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 6 (readPacked [0x17c00040298100a,0x03680803660b818,0xe0200405f004]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c18 : R 18 6 (readPacked [0x7b80c028060002b,0x800000602046000,0x60180014800]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c24 : R 24 6 (readPacked [0x00065806018001e,0x2800303c0703c03,0x20158200ac13030,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c30 : R 30 6 (readPacked [0x020cb04c000a000,0x280060181e0780e,0x6000]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c36 : R 36 6 (readPacked [0x000500060004014,0xc60002b00015806,0x27000280]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c42 : R 42 6 (readPacked [0x04e0781e0781846,0x0002b0001581e06,0x90658180ac0c056,0x306c1c0101c0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c48 : R 48 3 (readPacked [0x03c0c2f60405014,0x05c0f01c0b08c0f,0x181e0781850ac17,0x60381e0b81e0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (chunkSafe Layer6.safe c0) (chunkSafe Layer6.safe c6)) (appendSafe (chunkSafe Layer6.safe c12) (chunkSafe Layer6.safe c18))) (appendSafe (appendSafe (chunkSafe Layer6.safe c24) (chunkSafe Layer6.safe c30)) (appendSafe (chunkSafe Layer6.safe c36) (appendSafe (chunkSafe Layer6.safe c42) (chunkSafe Layer6.safe c48)))))
end Layer5
end Step127540Sens.B9
namespace Step127540Sens.B9
open Step127540Sens Step127540Sens.SixInputPrefix Step127540Sens.SixInputCompact Step127540Sens.MorningSuffix
namespace Layer4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book4 page4 page5 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0x4b60f80e0386028,0x03c3701c030cc00,0x0dc0700c0f01c03,0x0f838f0c0f03c03,0x0f83e0383e0f80e,0x038000381e03806,0x0180e0183e0f83e,0x306460f83e0f860,0x0300c0301c030cc,0x0700c0300c0303c,0x0300c0b00c0f0dc,0x160380e0e2fb00c,0x060381e0380e198,0x060580603806058,0x1c0450603806038,0x2c0301c0f00c030,0x1c0302c0301c030,0x301c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 6 (readPacked [0x81e0181e018608c,0x8060580e0180e03,0x0cc405a60380e03,0x08c330c00b0cc03,0x00c0301c070cc33,0x1825b0cc3300c47,0x198661801619806,0x0188e0180603866,0x030cc2060619866,0x3308c330c0170cc,0x1f0cc3300c070cc,0x828fc4700c0300c,0x98661802e198061,0xf86619806038661,0x828d2988e018060,0x8860f8661983e19,0x8061180e1980601,0x866018060380619,0x186601]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 6 (readPacked [0x8661983e19828df,0x84619806018460f,0x866018660186601,0x4362380e0180e01,0x06198000c0200e1,0x3c000712d866198,0x0c3308c0300c000,0x0c0300c0308c030,0xf86619866183730,0xf87e2383e180160,0xd83e1802e0f88e0,0xd8600f8660f8661,0xf07c1f07c1f0712,0xf00c3307c0308c0,0xe0e0a300c0f07c1,0x180e0f83]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c18 : R 18 6 (readPacked [0x146038001398028,0x222d307c4703c1c,0x0f8562380e2388e,0x0780e2388e0388e,0xf98660f80e2388e,0x1f07c1f07c1f070,0x1f0c02307c0701c,0xe0f80e0f839049c,0xe0f83e0f8360f83,0xe0383e0f80e0381,0x60383e180460f80,0xc1c1e60f80e1983,0x30102701c0703]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c24 : R 24 6 (readPacked [0x83e1981e0f83868,0x95e0383e1805603,0x3c3307c1f07c1c6,0x7c0707c0703c0f0,0xac0707c3309c070,0xf838dcc1f07c300,0x780e060660780e0,0x780e0380e0f80e0,0x380e038381580e0,0xf03c04416038360,0xf01c0701c0f03c0,0x8c8c0701c070102,0xe0381e1380e0f81,0xe0380e0383e0d80,0xe1380e0380e1d83,0xc330cc002a60380,0x3707c071103b01]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c30 : R 30 6 (readPacked [0x06e0381e0207864,0x4860380e0181602,0x07c470cc3311008,0x0cc4711c4711c47,0x6080081bbf0303b,0x18160380e0380e0,0x30c01443e0380e0,0x70cc330cc1f0cc3,0x2d0c4711c3307c0,0x070cc330cc30021,0x4711c330cc4307c,0x30080f303c330cc,0x180e00068220]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c36 : R 36 6 (readPacked [0x8661986618028b9,0x076198662183e03,0x88e1980e0f80e18,0x20801e038418e23,0x038603796198602,0x60e05278082d866,0xc4711c47110c986,0xc441309311c1f07,0xae220a6021402d]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c42 : R 42 6 (readPacked [0x800278884d80832,0x07c0301c07001ff,0x0cc070cc330ac33,0x00c3017c1f00c33,0x0dc0300c0307c07,0xf07c1c69630cc47,0x301c3301c3307c1,0x307c1707c0307c0,0x307c1f00c1f07c0,0xe0383e0180073c0,0xe180ce0f8661b83,0x3e0f83e0e34b583,0x3e018003b80e658,0x3e0183e0b83e018,0x5e0f83e180ce018,0xec0700c0f01c302,0x1ac001]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c48 : R 48 6 (readPacked [0x83e0f83e03808dc,0x8060181e038660f,0x83e0183e0f8060f,0x20e0f83e180ce01,0x00c0700c0f01c30,0x30107307c1c6e6b,0x300c0307c0300c0,0x300c1f00c1700c0,0xb00c1700c0300c0,0x6038060180e1820,0x601806018060180,0x0730c06c11e0180,0x00781dc3303079f,0xc0f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c54 : R 54 6 (readPacked [0x80e19866198006e,0x8660f8002980e19,0x0180014c4735029,0x3307c3301c30506,0x3301c1f00cd70cc,0x7b04c4700c0300c,0x0c044160180e180,0x0c4700c0300c070,0xc0300c0302c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c60 : R 60 6 (readPacked [0x83e018060e0b832,0x00cbb07c0701065,0x0183e0f80e021d3,0x0f8604183e1985e,0xc1c29c1c300790e,0x86619860c4c0300,0x866198861986619,0x8660383e199ae0f,0x43f4588e0183e01,0xf0cc0307c1f01c0,0xf00c1f0c08300c1,0x8]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c66 : R 66 6 (readPacked [0x010298604b8181e,0x070c0298000ac03,0x960f80e0386028c,0xc0307c4735c001]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c72 : R 72 6 (readPacked [0x88e239ae198003c,0x82c4711cd40f619,0x018060786603808,0x198662386e019ae,0x042bc07010dd866,0x1f00c7815c0300c,0x3e0380e180cb0cc,0x8c21c780d6238]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c78 : R 78 6 (readPacked [0x83e0183e1988850,0x01c044b60f80e01,0x00c0707c4707c47,0x0cc0335c4700c03,0x4f8004582024c1f,0x88864c1f00c000f,0x83e0f83e198002d,0x01c045860e14049,0x00c3302c1f07c1f,0x07c0307c330cc1f,0x25c1f00c23]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c84 : R 84 6 (readPacked [0x8060f8383180046,0x00c070110583e19,0x07c0700c1f01c1f,0x021fb0709700c03,0x0f8660183e0f80e,0x4b83e018460f806,0xc330cc330c0c45d,0xc1f00c3335c330c,0xc470cc030dc3301,0xf8061986028a711,0x703c4711c445a60,0xf11c0311c030dc0,0xf00c4735c4711c0,0x30cc1]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c90 : R 90 6 (readPacked [0x8385383e0f8389c,0x8061183e198060f,0x0645783e181560f,0x300c1f08c0300c0,0x300c0300c0305c0,0x308c0300c030fc0,0x12d80e0605300c0,0xc0707c0f00c0300,0xc0b00c0700c0703,0x8660011b01c0700,0x5a60f8060383e0f,0x0cc330cc330cc30,0x0cc030cc330cc43,0x0cc3307c4707c03,0x3]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c96 : R 96 6 (readPacked [0x80e018660183832,0x07c0700c070c08d,0x1980e0220b01c03,0x018060f8661983e,0x001460186623806,0x606423307c0300c,0x061986619866198,0x1e198662388e198,0x0c3307c1f071cd8,0x0c0300c0703c030,0x5c0307c170dc030,0x0c0300c0305c030,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c102 : R 102 6 (readPacked [0x806038660f838d2,0x8060183e1b84601,0x8060183e0780601,0x0c0518060180601,0x238887ec1f01c07,0x0188e078660788e,0x08d660f88e219ae,0x0b82cc1f07c3307,0x8660f83e0e22307,0x866201760f83e0f,0x70103d6e0f83e0f,0x311c0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c108 : R 108 6 (readPacked [0x83e0f80603800a0,0x806038660f8560f,0x1e60183e0180601,0x2fc9719c772a0b0,0x259b64d9405a11b,0x9f2d0b82360f926,0x0082c1f2ecbb35c,0xae18056180ce181,0x0e0f83e1990e698,0x3cd31c068210798,0xc871]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c114 : R 114 6 (readPacked [0x8a66805e581183c,0x34c6f2b0941e643,0x620885213321c4b,0x12d7e019864794e,0xc3000c3008c302a,0xc1f07c3321cd315,0x0485611b07c1c2f,0x2360190e259a662,0x18c8332cc80c074,0xc0f]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c120 : R 120 4 (readPacked [0x8fe2d99e340f03c,0x1700412cc421631,0x618188e2bf18c8b,0x6198860181e0386,0x619806198461986,0x60f83e0383e6b80,0xcc30321a5862386,0xcc3310c0303c070,0x1c030cc170cc0f0,0xcc030cc470cc0f0,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe Layer5.safe c0) (chunkSafe Layer5.safe c6)) (appendSafe (chunkSafe Layer5.safe c12) (appendSafe (chunkSafe Layer5.safe c18) (chunkSafe Layer5.safe c24)))) (appendSafe (appendSafe (chunkSafe Layer5.safe c30) (chunkSafe Layer5.safe c36)) (appendSafe (chunkSafe Layer5.safe c42) (appendSafe (chunkSafe Layer5.safe c48) (chunkSafe Layer5.safe c54))))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer5.safe c60) (chunkSafe Layer5.safe c66)) (appendSafe (chunkSafe Layer5.safe c72) (appendSafe (chunkSafe Layer5.safe c78) (chunkSafe Layer5.safe c84)))) (appendSafe (appendSafe (chunkSafe Layer5.safe c90) (appendSafe (chunkSafe Layer5.safe c96) (chunkSafe Layer5.safe c102))) (appendSafe (chunkSafe Layer5.safe c108) (appendSafe (chunkSafe Layer5.safe c114) (chunkSafe Layer5.safe c120))))))
end Layer4
end Step127540Sens.B9
namespace Step127540Sens.B9
open Step127540Sens Step127540Sens.SixInputPrefix Step127540Sens.SixInputCompact Step127540Sens.MorningSuffix
namespace Layer3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book3 page3 page4 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0x81e038c6343315e,0x8b6078d60386619,0x80e3183e0380e07,0x80e0380e198d61d,0x8660d81e3580e03,0x80e0380e0380e03,0x18c5b1ec5b13399,0x0dc5b16c0f1ac07,0x18c070dc5b1ec5b,0x0cc0f1ac0718c07,0x1ac0718c0701c0f,0x01c0f76c070dc07,0x04c071ac0716c7b,0xdcc0701c071ac04,0x1b86e3586e3d868,0x058160983e398c6,0x058680781003876,0x4cf56058160587e,0x2301c370cc230cc,0x3b01c370cc3303c,0x1f01c0703c1b03c,0x3313c0703c2301c,0x1701c0701c3b01c,0x331ec1b02c0f0ec,0x070dc0718c0707c,0x071ac0405c071ac,0x3e198d619899c2c,0x6e1986607846038,0x0e3f836078d6038,0x16078460b8080d8,0xc60380e0f8660d8,0x1e1180e0980e038,0x0e1180e19846038,0xe3c180e0380e038,0xe03f16c7b16c4f1,0x6c4316c7b16c7b1,0x6c3716c7b16c3b1,0x60230cc6316c5b1,0x6c331602f0cc631,0xac3304c7f0cc771,0xcc580cc3307c580,0xc580dc5b0cc5b0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 6 (readPacked [0x8763d8f63c078dc,0x86e3003e3186e1b,0x8381383e3183e23,0xb961a0761b83e1b,0x01c631ac0f16c78,0x14c0f16c7313c4b,0x03c5b03c070dc6b,0x08c0701c171fc07,0x16c0703c0701c07,0x01c0701c071ac07,0x0180e038b168c07,0x078460180e1b8b6,0x038d60381e0d80e,0x0380e0180e1b80e,0x0380e0389e0180e,0x0380e3f80e0180e,0x230cc4cd760380e,0x4303c2301c1303c,0x070dc230ac330c0,0x0701c0f06c0f08c,0x0702c070cc3701c,0x2301c1301c0702c,0x0701c070cc0703c,0xf168c0702c0701c,0xb62d8b6078b62d8,0xb6218b6198ee2d8,0xb62d8b61989e078,0x1e078b62d8f6198,0xfe3f8360380e3f8,0x362d8362d8b6038,0x3c4f0cc4f0cc4cc,0x6c7b0cc7716c331,0xdc1b16c6b06c5b1,0xfc7f0cc1b1ac331,0xcc4f06c3313c1b1,0x6c3313c4337c1b0,0xc1b06c5b0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 6 (readPacked [0x8b6078b62d8f18b,0x8b61989e2d8b62d,0x8b61989e078b621,0x8b62d8f6198b62d,0x8362d8b6038b607,0x8360380e038662d,0xe28238fe2d80e35,0xc09e3f80ed380e3,0xf8b60d81e0d8662,0xf1f30d866038063,0xf1fc7f1fdab1fc7,0x718c7f1fc7c14c7,0x71fc3313c7f1fc0,0xf1fc071ac7f01c0,0xb1fc7f06c071fc7,0x31fc5b03c7f1fc5,0x6198661851716c3,0x02b8661986619b5,0xe0d866c58661986,0x60d81e198660c08,0x6038660d80e0f86,0x425866038760d86,0x9e2786627866266,0xb63d866278b6198,0x66278362d8362d8,0x66118361989e0d8,0x66278361009e198,0xa60d8663d8360b8,0x92f98360c0ae2c0,0x3c0f06c1700c076,0x1c0705c0703c030,0x1c070504701c070,0x3c3b01c0701c070,0x5c0716c3b01c070,0x1c0701c3b01c070,0xc070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c18 : R 18 6 (readPacked [0x86e360bed18b97c,0x8360381e1d80603,0x80e1d80e0387607,0x8060380e0380603,0x80e0380e0380e03,0x80e038082580e01,0x06c18f060380e03,0x01c0701c0306c1b,0x10c3301c0f13c03,0x01c1301c0701c07,0x08c0701c0f0ec03,0x08c0701c2301c33,0x01c0301c0701c07,0x01c071ac0701c33,0x3e5a301c070ec07,0x1989e2d8fe3f8fe,0x358b63f836218fe,0x3f80e3f8d603836,0x038fe3f80e038fe,0x0209e3f8660d80e,0x218b60d80e0782e,0x4f16c5b16c5b163,0x5b16c1b10c5b0cc,0x0716c3b01c1b0ec,0x5b16c0701c5b16c,0x5b0cc5b06c0701c,0x7f1ac0716c7c14c,0x3177c7f06c1b01c,0x0e078360d8360d8,0x360380e0d836038,0x666d80e0d8602b8,0x66278360d836038,0x2e0d866278360d8,0x360d8602d80e0d8,0x81e038360c5a2f8,0x8360381e0381e07,0x0c60381e0380e03,0x80e0b82e0380e0c,0x80e0b81e0b84e17,0x80e0b8360a0c835,0x180837]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c24 : R 24 6 (readPacked [0x86e2d8c603869a4,0x81e358e60788603,0x8d62b81e2d86e35,0x81e3580e0780e1d,0x80e0381e038fe03,0x80e2d8660780e0f,0x80e038d60381e3d,0x0cc4f0cc4cd2603,0x16c7b16c3313c4f,0x06c5b06c5b06c43,0x06c3313c1b0c043,0x13c631fc330cc23,0x0cc4f1ac5706c33,0x16c1b0cc7306c17,0x1180e3069306c1b,0x3f81e1d80e098f8,0x1180e0f8d63f8f8,0x0380e0381e3f81e,0x038d603816038fe,0x0787603826038d6,0x0380e038083b80e,0x070734980e020f6,0x0f0ec0704c580ac,0x3b01c1316c5821c,0x1301c0703c5b03c,0x0716c0703c3b01c,0x0701c0708c070ec,0x6b01c0702c0716c,0x3986c070108301c,0x662d8b011866038,0xf62d8b62d8b0178,0xb62c1162d80e2d8,0x1e2d8b63d866038,0x0e3f8362d806078,0x0e2d8363f8fe038,0xcc07073558b62d8,0x60330cc5b1602b0,0x1c5b0ec5b16c5b1,0xcc0716c5824c5b0,0x6c0303c5b16c7b0,0x6c5b16c041dc1b1,0x1c5b06c0707c331,0x23c7f01c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c30 : R 30 6 (readPacked [0x8181b8001d80190,0x80e0180e0212e03,0x80e0380e060f601,0x8084780e0610601,0x81e1d8060382603,0x80e038b61d80e03,0xd260380e0380e1d,0x1ec5b1ec780fc58,0x1ec5b13c3b16c7b,0x0cc5b16c3b16c5b,0x0cc5822c331f07f,0x0cc7f0cc771fd4b,0x0cc5824c3316087,0x1609716c3316c73,0x198b62d8660c51b,0x2d8f62d8b603866,0x03860a58b62d8b6,0x3f8760c13e2c136,0x3f866078b63f866,0xc189b538b63e146,0xc3303c0f0cc0f1a,0xc5b1ec5b16c070c,0xc7f16c0716c6b16,0xc7f01c0f1fc070c,0xc5b16c5b01c3306,0x86619866118315e,0x866198661986619,0x136e98662d86627,0x8660186e0d80604,0x8662d8660d860ad,0x806181562d83607,0x6ec1b06c1b06265,0x00c1b00c0035c07,0x00c1b00c1b04c1b,0x6ec1b06c1b0c0b7,0x06c302ec1b06c33,0x2fc1b]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c36 : R 36 6 (readPacked [0x8360d8360380982,0x8060181e03b6e0d,0x8060d8260d8060d,0x8360d8605b8060d,0x836098361989e0d,0x1860d8361989e01,0xb062d18e0d83618,0xb00c0300c0434c1,0x304c0300c0300c1,0x300c0300c0306c0,0xb040b30ac0304c1,0x304c1c32c0304c1,0x10ac0033c0304c0,0x6038b62d8b62d8f,0x6218b62d8b6198b,0x62d836e980e078b,0xe1981e2d8fe198b,0x6c5b1e2c9be3f8f,0x1c5b16c0f0cc231,0x0c5b16c5b0cc5b0,0x4c0716c0703c5b1,0x6c070cc5b16c1b7,0xcc0316c1b00c371,0x0d8c19ae31fc030,0x0f8661989e19846,0x2d8b6358b619866,0x1b836318b60d8b6,0x1c1d0798660d866,0x198360983e1989e,0x2c1de0d8663d836,0x5b010b58360d83e,0x0445d8716c1b0cc,0x30cc]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c42 : R 42 6 (readPacked [0x8fe3f8fe3f8d154,0x8b61d8fe3f8fe3f,0x81e3f8fe198ee3f,0x8fe3fb163f8fe0d,0xba62d8fe3f8fe31,0x8062d8663f8f88f,0x0cc330cc330cc20,0x3714762db30cc33,0x74c330cc1b0cc18,0x16c7b0cc0f0cc5b,0x0f580e026abdc33,0x62780e198462d8b,0x62d8f6018b62d86,0x61d8b62d8b0af8b,0x6e98062d81e038b,0x6038662d8b60d8b,0x6018c60d806018b,0x8c38d27f8fe018b,0xdc070ec5b18c5b1,0xac5b18c0300c370,0x0c030dc6314c071,0x8c0300c031fc030,0x0c5b0cc0300c031,0x0c0300c1f00c7b0,0x256f00c0300c630,0xd8f0b18fe0180e0,0xd83603866118fe2,0x213e358fe2d8362,0x38660c1d6e98060,0x62ae01806018fe0,0xd197882162d8308,0xf8b38fe3f8fe358,0x3e3f8763f8e63f8,0xfe318fe3f8fe318,0xfe3f8f8518fe398,0xb055ba62d8fe3f8,0x40a78fe2d8f8778,0x2162c2563e2]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c48 : R 48 6 (readPacked [0x8b62d806038097c,0x80e198762d8b63d,0x8b60d8b62d83621,0xba60180e2d8762d,0x8b63f8662d8362d,0x8b63f8b63f8062d,0x16c5899e3e24e0d,0x16c5b1ec5b16c5b,0x1610306c5b160e7,0x06c3316dd30cc5b,0x00c3300c5b0113b,0x2df4316c7c4fc7f,0xc7b16c5b16c5b16,0xc3b16c5b16c5b16,0xc3306c3306c5b16,0xc1b0c11716dd30c,0xc6300c3300c5b01,0xc1b1fc7706c5b1f,0xb06c0306c18b951,0xb00c1b0dc071fc1,0xb0cdd306c3313c1,0x306c1b0cc4f06c1,0xf01c1b0c11b0cc3,0x856c1b0611f0cc0,0x603809aec1b06c1,0xe198663b8661980,0x079ba6018661980,0x0578060d8261983,0x61986627836198b,0x61980e198662783,0x6198b0958060180,0x2a38361989e0c2a,0xdaf06c1b00c0701,0xc1b0cc1b06c0301,0xc1b0cc1b0cc0306,0xc1b0cdd306c1849,0xc4f06c1b0cc4f06,0x13306c1b0c]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c54 : R 54 6 (readPacked [0x866198661184183,0x8305228619860b5,0x866718307f83071,0x2a6198361983e0d,0x8360f866701b088,0x20e1b8a60d8607d,0x6266e2689783618,0x61989e278662786,0x62c2be0d8b62d8f,0xe0d866e98362d83,0x6198660f8361989,0xe298361989e1c2c,0x63d836098662786,0x60c2d62c2ce0d86,0xc0716c5b1e1f583,0xc5b16c3316c0703,0xc0300c0f16c4316,0xc5b01c7f00c0f1f,0x8d62c50316c5b06,0x806198b62781e19,0x8b62d8b6198b62d,0x8b62d8c6078b639,0x836038fe018e601,0x8b6198b62d8663f,0x0cc3b16c5b1e2d1,0x0cc5b16c0f01c0f,0x16c4316c5b16c5b,0x18c5b00c5b01c0f,0x16c0300c5b06c03,0x0cc5b06c5b0cc7f,0x038d62d8e97cc5b,0x3b806018c62d8b6,0x358060180e358b6,0x01806318c63f8c6,0x19806018c601806,0x01806018c6018b6,0x60180601806]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c60 : R 60 6 (readPacked [0x83e198d60d8219a,0x8b6198662786619,0x8b60d8b6318b62d,0x8363189e1989e1b,0x820b82f61983619,0x8663d836198860d,0x8360d8462c2ee0d,0x16c587bc070130d,0x16c3313c070cc23,0x64c5b16c7b00c5b,0x01c5b0ec5b16c58,0x00c5b00c5b03c03,0x00c7f1fc7f06c03,0x0255316c1b16c5b,0x2d8f63f8fe0180e,0x0d88603866118fe,0x358fe3f8362d8fe,0x3f8fe3f806038fe,0xc38063f8fe3f806,0x07013358b60c2e6,0x5b16c7b16c5b00c,0x5b18c1b01c330ec,0x5b0ec5b16c1b00c,0x0300c5b00c0301c,0x3460c5b06c5b13c,0x5b1f17716c0316c,0xb62c48b1fc1b06c,0xb62d8f62d8b62d8,0xfe0d8b62d8c62d8,0x66018b6018b62c2,0xb6198fe183163f8,0x6c58b962d8362d8,0x6c5b1ec5b16c5b1,0xec5b16c5b18c5b1,0x6c3313c1b16c5b0,0xcc0316c030cc1b1,0x6c5b0cc1b1fc7f0,0xc1b0cc4f06c5b1]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c66 : R 66 6 (readPacked [0x8fe198060380990,0x8fe3180e198fe3b,0x80601866038fe01,0x8fe3f8f63f8fe01,0x8ee0d8fe1989e0d,0x300bdb0e018fe19,0x9b60d8b627830c6,0x0cc1b06c0301c04,0x00c0306c0300c07,0x04c1b06c1b06c03,0x06c1b0cd8700c1b,0x06c3306c1b0cc4f,0x0d8060380965c1b,0x0d8660180edb836,0x0d820c783601836,0x0d836198460d806,0x278360d86627836,0x0d8663b8360d866,0x89e19899a4c3836,0x8b63d8662789e19,0x8c60d8b0c98362d,0x8ee0d8662786e2d,0x8fe3f8660d8c619,0x866278361989e0d,0x8361989e2032e0d,0x13c4cc860d8362d,0x13c3313c3307c33,0x16c3b16c7b0cc33,0x74c3716c1b16c1b,0x69c3306c3306c33,0x0cc1b0cc4f1e19c,0x6ac5868c1b0cc1b,0x2d8b63c4cf06c18,0x038b6198b62dba6,0x2d8762d8b62d8b6,0x2d80ee9836078b6,0x078b63f8d6198b6,0xd78fe3f866]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c72 : R 72 6 (readPacked [0x8b6db8b62d8f122,0x8b62d80e2d8662d,0x81e2d8b61d8b62d,0x80e078fe018d607,0x8b62d80e2d8363f,0x1fc7f1fc7f1f209,0x0cc231fc5b1ec7f,0x1fc5b06c5b06c07,0x00c3306c7f00c07,0x2d8b122c5b06c7f,0x2d8f62d8b62d8b6,0x2d836038661d8b6,0x2d806038b62d836,0x3f8b6018662d836,0x1b0626d8fe0d836,0x0761c1b06c1b06c,0x1b0cc1b00c1b00c,0x3313c0306c1306c,0x1b06c3313c1b06c,0x1b19c1b06c3313c,0x662789e1989e266,0xb63d8661989e278,0xb60d8b60d8b61d8,0x660d860d9836098,0x9e318fe198660d8,0x361983619836198,0x71ac2860d8362d8,0x6d8b44c9733d783,0x31]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c78 : R 78 6 (readPacked [0x92e67b7071b705a,0x670dd80e01b1689,0x30d2720dc752d6c,0xd036706c5b01c0f,0x618fe638fe798f8,0x2db16998fe518fe,0x2781e2d8b60d84e,0x9e0d220b6e0d8b6,0x80e61b0e9db6e63,0x5de0c378db8360d,0x0cd4b0cd6f0c1a8,0x0cd8b0cd4774c97,0x06c186fc1b06c1b,0xdc7530e85c0c9bb,0xc0703c033bd3721]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c84 : R 84 6 (readPacked [0x9963e1de062e8fa,0xa860794e079de07,0x8360180e018b607,0x806058060380e03,0x320f05e11980e03,0x01c033bd8759dbb,0x6ec1b00c0706c1b,0xc7abeed98eb6300,0x19808db80e03a0e,0x272bddb52d6c611,0x1b0cc0701c0f2fd,0x8ec031878c046ec,0x7e03b0e5fb0edb9,0x61906e60d806003,0x6caf16dd71608b1,0xcc3316cbf1fd271,0xcc5b16c330cc4f0,0x303c330]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c90 : R 90 6 (readPacked [0x01e119be263292c,0x83611a8e119563c,0x81e01806198660d,0x806018060180603,0x806018060980609,0x01ccb0616c91601,0x01d8701d5301c87,0x00c0300c1b01cbf,0x06c0300c0300c13,0x00c1f00c0300c43,0x1816e181f0bbc03,0x19a26dd936199a6,0xe180e0d83619b16,0xaf07e20b8e0d860,0x836c5a264a08847,0x67e018060c3a60d,0x0c0630cd7f0c104,0x0cd8b0cd136fc9f,0x0c1c300c0706c1b,0xcf0420ddcb00c1b,0xc0f44ca33adc731,0x30c1cf0c]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c96 : R 96 6 (readPacked [0x906e7a96bc21850,0x5e11028603b5687,0x00d8b44c9773d4b,0x41b8e639e08a143,0xf0460dd80e75ab6,0x0f3ad0f20dc731c,0xe08e20b06c5b01c,0x1ec5a26519d6639,0xb6018362d8062d8,0x5ca376cc73c1204,0x6c3300c5b03d8b5,0xc3316c5b1]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c102 : R 102 6 (readPacked [0x92eed98e7824864,0x6e62d8b607b1689,0x16cd716d7716128,0x16d8f66d6316d73,0x011b700c030cc33,0x9634b0cc330cc03,0xe409667b76bc1e8,0xedb1689b6e51b96,0x023760180601830,0xc73c1303c619836,0x0703dab43c8371c,0xf09a15f16c1b16c,0x8ec5a264bb9667a,0xdb99ebc28864e43,0x0d80601b1689b6e,0x6]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c108 : R 108 6 (readPacked [0x99e19af6182991f,0xb1619aaedb94619,0x8160d8662783619,0x8360d8660d80e19,0xb9e0d8060f83601,0x6abb6e67af0a825,0x60d8360037ec5b1,0x1546960d8660183,0xc830cccf0cd7b0c,0xc030cdab0cd0f6d,0xc0300c0706c0706,0xaf6182b0cfc1873,0xa26db92e1999e19,0x80e0d83619b1619,0xf9e0d8060f83601,0x6dd8b0498b0ae42,0x681b4e8f8b65d8b,0x61986627866198b,0x60186e0d8061986,0x62c078e98b62d86,0x7a0687906e3b702,0x60d8062d8660]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c114 : R 114 6 (readPacked [0xb763e0a63e2c922,0xa263f9463fa063f,0x86e2d836138b6c5,0x81e018b6018b601,0x8660d8062d8b62d,0x6ec3015c305a1db,0x62c3344db725c33,0x00c1b061d306c33,0x06c3075c1b00c1f,0xc3370c3030295db,0xc3343dbf2dc3019,0xc1b06c1b06c332f,0xc1b00c0703c070c,0xc1b0cc1f00c1b00,0x22706c1b0c1c300,0xa1e57b8e63b7062,0x8660381e0381e5f,0x0341706450388e7,0x65f84687b864784,0x601808ef8360d84,0x601806018360180,0x6018060c3860180,0x1f5806098060180,0xc0771c07320bc33,0xc072fc0743c0721,0xc0078c0300c0703,0xc0300c0071c0300,0x300]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c120 : R 120 6 (readPacked [0xa1eddb76641a878,0x800f03be07b0e5f,0x01d4b1fd6c78607,0x01d2b01cb30101b,0x00c030cc0701cbf,0x00c0304c0300c03,0xdc12edc1af00c03,0x183a6d197e8d95e,0x0e60d9e922f3866,0xb0e03aa60391602,0x806018360397e03,0x806018060d82601,0x83e018060186e0d,0x1bdc33d1f580601,0x43c0722c0771c04,0x00c0703c072fc07,0x72c0300c0300c03,0x7e4b300c0300c00,0x558080980e6d866,0x0d80ec580e8980e,0x0186e0180619826,0x018060d82601806,0x18060180601826]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c126 : R 126 6 (readPacked [0x02e039b6199f904,0xb1603a260392e02,0x806018060183603,0x806098060183609,0x0cdb8c360180601,0x6dc830c00b0c05b,0x06c1b0ccbf0cd0f,0x04c1b06c1b04c1b,0x00c0079c0f06c03,0x0c1d700c0306c1b,0x00c3304c0306c1b,0xe3b702fb7082c1b,0x018660797e87906,0xc73c0f1800ed806,0x1b3ad0c00c8371c,0xd8dcc0f16c0303c,0x462db8e2da962da,0x662da26ed9862d9,0x660786607866078,0x1cf03c60d81e0d8,0x3dab43ddb20dc73,0x30cc0f16c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c132 : R 132 6 (readPacked [0xb8e3fa963fad8b4,0x9863fa4e3f9063f,0x86601866038b633,0x2bddb31cf03c60d,0x0cc0303cbf49dc7,0x638fe783c316c0f,0xed8fe518feed8fe,0x1981e2db16898fe,0x07836078b61981e,0x5b3c1b98b619866,0x5b2bc5b76c5b31c,0x070cc5b41d9749c,0x0316c030cc330cc,0x8ec99e0aac5b16c,0x7e03a0e03986039,0x060036e03b1e03a,0x1cc73c0b5806018,0x7c0f2fd0f6ecaf7,0x31]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c138 : R 138 6 (readPacked [0xb6edbb8e639e05a,0x5b1b98be0797e87,0x24c0776c0752dd7,0x6ec074bc072fc07,0x00c3700c0300c00,0xdd9e0f0c0300c03,0x0390603b8e0398e,0x0381e0397e03a1e,0xe78060180601806,0x6c7d60180601800,0xc71fc8306d4b06d,0x0f06cc306d2706d,0x030cc1b00c1b03c,0x0f00c0f03c0f03c,0x060d98e0d9e104c,0xce0da1e0db8e3f9,0x36018360781e0d9,0x0e0780607806198,0x1cf046607806078,0x0d872fd536ddb73,0x3c030cc330cc0f0,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c144 : R 144 6 (readPacked [0x9460d98e0d9e118,0xb160da260d9cedb,0x81e218360d81e0d,0x81e078361381e07,0x7d62f8360783613,0x19c9706cc706cf0,0x06d8b06d1306ce7,0x06c2703c0f06c0f,0x03c0f06c2703c0f,0xdbb6e639e082c5f,0x1986607b0e73a1e,0x1b3c25981e018b6,0x1b71db72bc1b31c,0x0f03c1b2fc1b43c,0x1b00c0f06c1303c,0x0306c0f00c030cc,0xe08cc0f03c0f09c,0x0e5fa1edbb6e639,0x06198661981e01b,0x1cc706cf0876078,0x1d0f01dc701c830,0x0c1b00c0301cbf0,0x0c0300c0300c130,0xc0300c0306c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c150 : R 150 6 (readPacked [0x92603a960dad8dc,0xb0e03b0e0397e03,0x806018360183603,0x5f6018060180601,0x01d0b01d4b06cf8,0x01d9f01d6b01d23,0x00c0300c0300c1b,0x35a963bad936c03,0xc3b0e3597e35926,0x018060381e0d836,0x01806018362781e,0x1b8060d88601806,0xd75b21d80601806,0x072fc0774c0752d,0x0301c0761c0761c,0x0300c0300c006fc,0x030dc0300c0300c,0x0e678367834b00c,0x0e5f80e8780e418,0x06018360180ec38,0x56018060183e018,0x1c8301cc706cf0a,0x1cbf01d8701d0f0,0x6c1300c0300c1b0,0x0c0300c1300c030,0x0c0300c3706c030,0xc0300c1f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c156 : R 156 5 (readPacked [0x9260398e0d9e122,0xb0e0397e03aa603,0x86e0d8060183603,0x8060d83e0180601,0x806018060183e01,0x20c0731c1b3c1f5,0x61c072fc0754c07,0x07c0300c1b00c07,0x00c0307c0300c1b,0x638367852b00c03,0xc380ea980e4180e,0x018060d80e5f80e,0x098060183609806,0x1b8360180601806,0x018060f80601806,0x8301cc706cf09b6,0xbf01d8701d0f01c,0x0306c1300c1b01c,0x0300c0300c1300c,0x1f00c0300c3706c,0x8e0d9e136c0300c,0x0e03a2e03906039,0x26018360397e03b,0x0601826018060d8,0x060186e0d806018,0x18060183e018]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe Layer4.safe c0) (appendSafe (chunkSafe Layer4.safe c6) (chunkSafe Layer4.safe c12))) (appendSafe (chunkSafe Layer4.safe c18) (appendSafe (chunkSafe Layer4.safe c24) (chunkSafe Layer4.safe c30)))) (appendSafe (appendSafe (chunkSafe Layer4.safe c36) (appendSafe (chunkSafe Layer4.safe c42) (chunkSafe Layer4.safe c48))) (appendSafe (appendSafe (chunkSafe Layer4.safe c54) (chunkSafe Layer4.safe c60)) (appendSafe (chunkSafe Layer4.safe c66) (chunkSafe Layer4.safe c72))))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer4.safe c78) (appendSafe (chunkSafe Layer4.safe c84) (chunkSafe Layer4.safe c90))) (appendSafe (appendSafe (chunkSafe Layer4.safe c96) (chunkSafe Layer4.safe c102)) (appendSafe (chunkSafe Layer4.safe c108) (chunkSafe Layer4.safe c114)))) (appendSafe (appendSafe (chunkSafe Layer4.safe c120) (appendSafe (chunkSafe Layer4.safe c126) (chunkSafe Layer4.safe c132))) (appendSafe (appendSafe (chunkSafe Layer4.safe c138) (chunkSafe Layer4.safe c144)) (appendSafe (chunkSafe Layer4.safe c150) (chunkSafe Layer4.safe c156))))))
end Layer3
end Step127540Sens.B9
namespace Step127540Sens.B9
open Step127540Sens Step127540Sens.SixInputPrefix Step127540Sens.SixInputCompact Step127540Sens.MorningSuffix
namespace Layer2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book2 page2 page3 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0x8f61f93e47939a4,0x8b64791e4f83e3b,0x8fe1f8a65592643,0x96e559500f95657,0x9565586e1d83e3d,0x91e0f87e2983e13,0x8381183e1b9e60f,0x18c8f23c9d7760f,0x18c8f18c8f0fc9f,0x23c9f18c8f23d97,0x18c8f23c9f18c37,0x18c8f18c8f2302f,0x28cbb18cb728d7b,0x2cca32bc2f28c73,0x2dc2f2cca00ac2f,0x0bcb30bcab0dc63,0x0bc4b2fcbf18cb7,0x18c8f0bc1f18c8f,0x23c2f12c6323c2f,0x20c2f0bca30bc63,0x3993e3191e47af3,0x47b363191e3191e,0x318de4793e3191e,0x460863191e479e6,0x51af63191e3191e,0x518e6519763191e,0x50066178fe5185e,0x179563191e17896,0x258c64785e3191e,0xbe06e318c64785e,0x1b8c64785e258de,0x559fe178961783e,0x1f9401d85e3191e,0xbb2ed98d2617858,0x9b27c5f1bc9325c,0x9b1bc931cc9b2ec,0xac07c371ccbb1cc,0x6f25cab1e02b2ac,0x371cc372ac3721c,0x371bc970dc280cc,0x7ebcacb1b0471bc,0x7eab9782997ecb9,0x7e2980e538de499,0x163997e3f816558,0xde4b80e5583e238,0x165580e5380e558,0x0e5580e558165f8,0x7e038165580e538,0x6e0f80e5580e559,0x0e05b26038ce038,0x3e0395603aa81b8,0x0e0380e038de038,0x8d9728d79686038,0xbc9328cf3280572,0x2c6f1cc9701c671,0xbc9702c7328c7f0,0x1c6f1bc9701c6f1,0x2ca302c6f01c670,0x1c3301c6f01c6f0,0x1cf328c07020230,0x1c6f0104f01c6f0,0xbc070cc0701c370,0x1c372803b01c0b1,0x1c0707c1f01c6f0,0x301cab0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 6 (readPacked [0x0b617b2e17af2d0,0xaf603af6179e616,0x08e039e60582e05,0x80e0583e0381e02,0x80e0383e0382617,0x80e0583e0381e03,0x80e0f80e098581f,0x84e0383e0f80e03,0x83e1f8a60381e0f,0x83e478a60383e05,0x8a6038260f85617,0x0960383e0383e1b,0x23c9f23c9ce1602,0x23c9f2ec8f27c9f,0x25c7f25cbb1fc9b,0x0bc4b23c9f12cbb,0x2dcb755c4b22c8c,0x10c4b23c9f12053,0x3cc9b3fc4b0ac8c,0xaec7c1605712c8f,0x298ae47b2e47939,0x37926479183387e,0x378de398fe3992e,0x478961e04e0f84e,0x3b9561b86e2983e,0x279183183e1f8a6,0x0f8de0f86e0f856,0x9006c6f1338583e,0x7f1cc9726cb805c,0xbb1cc9725cbb2e0,0x271bc6f25c931cc,0xa81ccab2b06b0dc,0x272ac3721c6f25c,0x341dc371c06f0dc,0x131b07b1bc371bc,0xc6478c64791e289,0xc6478c6478c6478,0xf651b4e318c6478,0x5e501365019651a,0x8e178965185e518,0x5e3191e1619e31b,0x4e318c6178c6478,0x96398c6479764a1,0x56178c65d85e178,0x438585e1615e501,0x3d7b23c9f23c531,0x50c769c8f230df2,0x00b31f09f1f0832,0x30a31208b71c4b2,0x7c942e0d323c4b2,0x2c8f12c2713c8f2,0x60c02fc4b230b71,0x31f0d43]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 6 (readPacked [0x91e3191e47af230,0x91e3191e3191e31,0x946e38c63191e31,0x9407194083946bd,0x92e5185e501ce17,0x85e2587e3196e33,0x85e2597e5f8c617,0x8c64785e258c647,0x85e3185e3191e17,0x5e000d761785e51,0x45c8f27c8f27c8f,0x21c9440dab23c8c,0x250f72c0e83bcb0,0x23cb322c832dc9f,0x12c243e10b2dcb3,0x12c8c3cc4b23d7b,0x90c7c440fc43c8f,0x4793e4f91e4f939,0x5daf64791e4f93e,0x5d8fe5d8fe4792e,0x478964793e2584e,0x258489396e47896,0x47896478964793e,0x30d263e25895896,0xc323cf323d0f231,0x4b23cef5ed272ec,0x3718c8f0bc2f12c,0x0f18c1718c1718c,0x170bc170bc4b05c,0x170bc1728c2f0bc,0xa305c1718c170bc,0x7eab97eb5978925,0x7e9397e6197edd9,0x2e1f94651b46759,0xc60b80e3186e518,0x460180e518c60b8,0xc60b9460185e0b9,0xcca343ca04a30d8,0x9ca330ca373ca33,0xfc6318ca33ad7b4,0x5c0718c3718c170,0x0c0718c6305c630,0x8c030bc6305c630,0x328c1705ca31]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c18 : R 18 6 (readPacked [0x9e617a1e162599a,0xa0617a4ed598617,0x8160b82e17af617,0x85e0b8060b80603,0x8960182e0782e0b,0x82e178960b82e17,0x8d60b82e178960b,0x5aca038ca04826d,0x4eca339ca355ca3,0x01c630bca341cbf,0x02c6318c3718c63,0x01c6305ca301c0b,0x4d9408e51f18c63,0x619467994687940,0x1794683af693946,0x3186e318c6038c6,0x318c6038c60b8c6,0x9b9465185e0585e,0xb96501d651b91c2,0xabe519ce51aae51,0x85e3189651a0e5f,0x8c63185e318161b,0x8c6318de318c631,0x82e038ce3180605,0x8c60b9460380e31,0x5a3c18c6178c617,0x31caf550e43bcaf,0x09da33acaf4fcaf,0x01c6702c6312c6f,0x18c731bc6318c0b,0x01c6719c0701c0b,0x01c071bc0701c0b,0x01c630bc0b1bc07,0xc9c0701c0701c07,0x51b5e5013e51b59,0xbda4e51986519e6,0x1b85e3189651a0e,0x3180e3185e31816,0x01816318c61b8c6,0x318c6038c60b8c6,0x038c60b80e1985e,0x9d9460385e]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c24 : R 24 6 (readPacked [0x9e651b5e05b599a,0xabe05b460598605,0x8060380605a0e05,0x8161b8060384605,0x8fe0380e3185e03,0x80e038060380e03,0x80e0380e0380603,0x3cdaf6bc0b6b35d,0x3ac0b49c0b30c0b,0x00c0700c0b5ec0b,0x00c0701c0700c0b,0x01c0f01c044ec07,0x0dc0701c0b0dc03,0x01c070dc0701c63,0xd795ed66e301c07,0xbb95eb395e6b96e,0x0583e03b3e8395e,0x038160f80e1785e,0x038360380e518de,0x0380e3780e178de,0x0380e1782e058de,0x5d80e1b80e0380e,0x8f3cc8f43c8c463,0x8f3bd7b4edab30c,0x2f12c2f12c2f06c,0x1718c3718c8f0bc,0x170bc1718c1718c,0x170bc144f1470bc,0x1452c6050c170bc,0x1851918787fb05c,0xf6a3b5e6591e7b9,0x5e258961391e85a,0x5e2585e17836178,0xc6378c6318c6178,0x5e0b8ce258c60b8,0x1e0e298ab85e0b8,0x2e1791e0b85e0b8,0x560b82e0f8c0a98,0x807328d6b280f4f,0xfd3b28ce72802b2,0xdc630bc7f28ceb2,0x8c630bc4b01c630,0x816718c0318c8f1,0x1c0718c6323c631,0x8c1700c0318c0b0,0x5c6318c0328ca32,0xc630]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c30 : R 30 6 (readPacked [0xaae5fad65e1f1b8,0xa765f9ce5fb765f,0x94651806d19d65f,0x80e3186e5182e39,0x9460b8c65182e1f,0x9460380e5194647,0x27e019465194601,0x280fcff631828a6,0x28dcf28cf328d6b,0x28ceb5ed3b28ce7,0x18c170fc6318c03,0x18c6f05c0718c37,0x18c6087c6305c07,0x18c4b00c0301c07,0x281430015b18c17,0x05c1718ca054c63,0x51ad650209aeca3,0x51b8e51b8e51aae,0x318c651a0e5fa76,0x318de318c61b8c6,0x3185e2582e318c6,0x51946178061782e,0x0b8c6318c61782e,0xbc423ad82e17896,0xbf71cbf55cbf5ac,0xa341cbf5ecbf58c,0xa307c2f28c2f00d,0x0328c0728c6f01c,0x4b05ca328c0300c,0xa30bc7f05ca30bc,0x14581585514700c,0x588666b05c6312c,0xc6b785eab85eb58,0x5ed185e8385e9d8,0x0e0385e0b82e018,0x2e0b82e01806018,0x5e258060b81e0b8,0x2e0b85e2582e0b8,0xb110d5e0b82e178,0x1ce70bd570bd6b0,0xbd7b0bceb0bd537,0x1c048fc1705c030,0x2c0058c1700c170,0x5c170bc1f05c2c5,0x5c170bc4b05c170,0x15f05c170bc7f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c36 : R 36 6 (readPacked [0xb964605e46229e0,0x9d65ba76e398647,0x91e178962585e47,0x82e302ce0b8c631,0x8ce178fe0b8c633,0x8960b9465185e0b,0x2d60b85e2582e17,0x82e3182e178961e,0x28d0f280b107e0b,0x28cc32803328077,0x0bc4b28d075ed27,0x0bc4b01c630dc63,0x18c0318c3318c63,0x18c6323c63181c3,0x18c6300c6302c07,0x00c030bc6318c17,0x28c0318c0319c17,0xcab45cb82d41177,0xcab38cab3fca818,0xc6319c8f10d7f4a,0xc6701c030cc3301,0xc3319c4f01c6319,0xc0700ca300c0700,0xc2f00c0300c6700,0xc0306c0723c0318,0xc0300c0319c0300,0x9e6d7a1852171bf,0xa4ed5986ddb701b,0x38e51806d1a0ebd,0x80e3186e518291c,0x311098c60b8c60b,0x828a627e0180e50,0x300dd8060180617,0x05e7ef08bf8c60a,0xe8207679b5e8615,0x651afe95b566fb9,0x63f8ae51940e594,0x6518ce0d9465043,0x6398ce518ce5194,0x651946519465194,0x6502a631940a032,0x0cf940ca366518c,0x1a1e50181d6bf8c,0x198651b9e519e65,0x180651b46bda4e5,0x186e3182e1f8c63,0xb8c63182e1f80e3,0x180e318c6478c60,0x185e3182e318c60,0xd82e31946318063,0x1940c]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c42 : R 42 6 (readPacked [0x9e651a1e50191ab,0xa4e51b5651b5651,0x8c6318c651a0ebd,0x82e318c6318c61b,0x8c6319461782e17,0x806178060b858c5,0x9463f82e3194633,0xe87858666bb5e0b,0xe93b566185e7985,0xe0185e8385ebd85,0xe17896039460b82,0xe2582e0b85e2582,0x8c785e1782e0b85,0xe0b828c985e0580,0x0d10960b82e0a37,0xdab18cf318d0f18,0xd0718d7b5ed6318,0xc6f0bc2f0bc0318,0x14700c2f0bc070b,0xc030bc1b0bc1455,0xc2f12c170bc2f12,0xc030bc2f12c170b,0x1b70bc6067c0300,0x1a98dc170bc4b05,0x986179e617a1e16,0xaf617b4617a4ed5,0x8092582e0b80617,0x82e0182e0b82e01,0x82e0b828cd82e17,0x85e2582e0b85e25,0x0561b1bfd382e0b,0x6d59b01f9f6d7ae,0xe1785ebfafebfa5,0x60a268d785e1639,0xe162960a2ee0a27,0x8db85e0b85e0f82,0xe0b858b982e0c30,0x0d182e162f61989,0x7918219186e7d35,0xfaf693b566191ed,0x785e258961791e8,0xb8c0e182e318c64,0x582e178960b8c60,0x385e178360b85e2,0x785e2586627828e,0x03960b85e4782e0,0x182e0a39e3]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c48 : R 48 6 (readPacked [0x9e647b5e47b5a12,0xa0ebda4e5d98647,0x896178961786647,0x8c61b8c64785e17,0x8ce3182e318c61f,0x85e2582e178960b,0x82e079461785e0b,0x82e1782e0785e25,0x82e0b8c63f82e17,0x3cc2f6bc2c2437f,0x3ac2f49dab39c2f,0x05c1705c2f5ec2f,0x00c0702c0494c17,0x0b1bf00c1700c17,0x05c170b17300c17,0x74c1700c1703c17,0x094dc75c1705c2c,0xd276bccb07cf423,0xc1707d7b07ceb07,0xc0300c03011e305,0xc0300c0300c0305,0xc0300c0300c145c,0x1db00c0f00c0f03,0x1df00c0f00c0f06,0x8083db5e867d300,0x80e9380e6180823,0x82e0980ebd80e75,0x81e01800f580e05,0x2ee018060180601,0x806018060180606,0x806078063186601,0x866018060186601,0x6b3ad8060180601,0x39cbb6bcb81fcbb,0x23da33ad974dcbb,0x18c6323c6323c63,0x181670bc6318c33,0x281e70bc6323ca3,0x181c30bca30bc7f,0x18c730bc6323c2f,0xe0783181eb18c2f,0x7391edf9183391e,0x1791e8db0697976,0x3182e1f85e25896,0x0b8c60b8c6478c6,0x0b85e2582e17896,0x2782e5185e17836,0x3982e0785e258ce,0x182e0b8c60b85e]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c54 : R 54 6 (readPacked [0x99e0e0bedba21b8,0xaf60f9d60fa4ed9,0x806038160b82e0f,0x806018060b80601,0x80601828bd80601,0x81e0181e0780601,0x81e0b818e83b601,0x2dd690e6003e601,0x71cc30d0130dd57,0x0bc2f0dceb0dd3b,0x00c1b0bc4b0bc4b,0x79c0328c1700c1b,0x03c0319c030cc00,0x1cc0300c1b0bc17,0x00c2f06c0300c03,0x00c1b00c0f00c1b,0x8a50300c0300c03,0x700080590e7f93e,0x1f8961fafe9590e,0x0783e118ce3391e,0x242d6078ce33836,0x078c8fb8362181e,0x6f3cc8f4348981e,0x7b49c6f30c6c03c,0x2f12c2f0bc6f68d,0x0306c030cc2f12c,0x030cc0300c0705c,0x030bc4b00c030cc,0x0306c009bc030cc,0x2f23c1703c0300c,0x030cc0319c030cc,0x0319c007ec0319c,0x965e0a65fb91e0c,0x4e5f9865fb765fb,0x7e51946d19d65fa,0xc64782e319460b8,0x46338060b8ce518,0x460180651946019,0x8e1782e01806519,0x2e0181607806503,0x805728dad046318,0x8cc328dcf28daf2,0x8c6328ceb5ed272,0x3c1718c6305c3f1,0xcc0305c3318c632,0x0c0318c6300c630,0x8c1700c0318c630,0x0c6318ca072c2f1,0x8c1705c0328c670,0x32]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c60 : R 60 6 (readPacked [0xb5e160b617b59f2,0x9d617a4ed598617,0x8160b82e17af617,0x8060b82e01800f5,0x8060b82e1639e01,0x82e0b82e01858fd,0x85e2582e0b85e25,0x858ff8060b81e0b,0xdaf433490182e0b,0xc0773c076ec073c,0xc073ac0749c0730,0xc0728c0300c0718,0xc3300c008cc0300,0xc0300c0306c0300,0xc0300c185fc0300,0xa195cc0300c0300,0x9ce5fb765faae5f,0x9d65fa4e5fb965f,0x8161794611946d1,0x806519460185e31,0x82e518061781651,0xd68a940e018c605,0xdc72fdbb2fd572f,0xceb2fd272fdc72f,0xc6302c6302ca368,0xc2f02ca300c2f28,0xc0318c6302ca300,0xee5ad1ae83c2c82,0x60398603b7603aa,0x6039de03a7603b4,0x09f946018060381,0x6198060181e0180,0x601806018ce0180,0x60181e018060180,0x2f9806018060180,0xc076ec0755ca35a,0xc073ac0749c0739,0xc0705c0b04c0768,0xc0300c0300c0300,0xc0303c0300c0300,0xc0300c0300c3300,0xc0300]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c66 : R 66 6 (readPacked [0xb7603aae51ad17c,0x9d603a4e0398603,0x8060381603b4603,0x81e018060180601,0x81e518060180601,0x806018061980601,0x72d68af60180601,0x01cc301dbb01d57,0x01da301d0301d27,0x00c0300c0301c0b,0x00c0300c1b00183,0x00c0300ca300c03,0xe5ad15ec0300c03,0x0398603b7603aae,0x03af6039d603a4e,0x018060180603816,0x01806018060030e,0x018ce01806518ce,0xa35a33580601806,0xa339ca373ca33cc,0xa33ad7b49ca36bc,0x6302c2f18c3f18c,0x1700c6318c030bc,0x6718c030bc6302c,0x1b00c2f02c6328c,0x46865a328c63282,0x46d5946e7946799,0x4675af693946d59,0xc63181631816319,0x5e3181631806178,0x06178165042e018,0x33c1946319410d8,0x4cab3bcab3cdaf4,0x8d7b50cab3acab3,0x8c0300c0728ca32,0x814318c0300c072,0x0c330cc4f00c032,0x0c0300c3303c030,0x6c6498c0300ca30,0xc030022300c009]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c72 : R 72 6 (readPacked [0xb9e039e631a19ae,0xaf603a4e0398603,0x82e0583e039d603,0x806018060180603,0x8060d8060180601,0x806018060186601,0x866018060180631,0x3cc634335d80601,0x4cc0730c0773c07,0x02c073ac075ec07,0x0fc0300c0300c07,0x18c0300c0300c03,0x00c030cc0300c1b,0x00c0300c6300c03,0x8675b00c030cc03,0x6180ee780e79b5e,0x7580ebd80ead80e,0x318060180e0580e,0x01806018060d806,0x19806018c619806,0x018060183601806,0x01806338060032e,0x0cbe60180619806,0xc301dcf01cf36bd,0x7b01ceb01d2701c,0x0300c0301c0b01d,0x0300c0066c0300c,0x0300c630cc0300c,0x0300c0f00c030cc,0x6e79b168670b00c,0x6ec3b1ea786ee78,0xde1785e1786e918,0xb6018060d806038,0x060183601806002,0x06018360185e0d8,0x460180601858cf8,0x46018360181e004,0xedb812cf36bd0d0,0x8ceb5ed276acc36,0x1c3489c3f1a2036,0x122b00c3300c330,0x0c0057c0300c030,0x0c1b00c670027b0,0x0c00691a300c030,0x0c0f00c3300c0f0,0x30022f00c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c78 : R 78 6 (readPacked [0xb76039e6d7a197c,0x9d603a4e0398603,0x8060381603af603,0x800d58060180601,0x3be018060180601,0x806003e601800ea,0x2cd690960180607,0x2cdbb71ce72cd57,0x05c7368ceb2cd3b,0x28c0b28c7302c17,0x02c0f05c4b02c3f,0x28c6728c8f05c4b,0x05c0b08c1702c23,0x02c1702ca328c73,0x0fc0b0321702c17,0x5da1a44c0b02c0b,0x5db565db565d9e6,0x3191ed19d6bda76,0x318c6398de318c6,0x2584e3187e3191e,0x31896318663191e,0x4785e319463185e,0x179463985e0d946,0x3043e178c6178c6,0x3187e3f8ae1781e,0xf327d0c9b63047e,0x2b73cef6acdf27c,0x8f08c4b12c575fd,0x7f08c7f08c8f08c,0x4b08c4b0821b1fc,0x1a3ac709020b12c,0x9ed59863f9e63fa,0x7e3fb46bda4e3fb,0xc6058c60582e0b8,0x161982e258161f8,0xc6198c64782e258,0x1e1782e0582e058,0x16118161f8113e4,0x2e3f8161182e3f8,0x11238c10d85e1f8,0xccbb43461816398,0x9cbb6acbb6acbb3,0x8c6323da33bd7b4,0x8c8f18c630dc631,0x8c3318c4b18c3f1,0x8c2f18c2f18c4b1,0xdc2f06ca084c2f1,0xbc630bc630bca08,0x5c2f03c6323c730,0xc6092c630fc7f1]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c84 : R 84 6 (readPacked [0xb560b9e60ba19a4,0xa760bb460bb5651,0x816018160b9de0b,0x82e038160f82e01,0x8160d8c61782e05,0x816018160587e01,0x816058163980651,0x05cf305d0cdc605,0x05d2705dab6adab,0x00c0b05d7b05ceb,0x05c0b00c1700c0b,0x02c0b02c0891c03,0x0fc0b02c170fc0b,0x02c0c8ac2f02c17,0x8682302c0893c03,0xe78de618de798fe,0x0b8ded1af6938de,0x198060180e0582e,0x0d8061982e25806,0x018061980619806,0x41806018060182e,0x0b8fe0180607801,0x018060780601866,0x174333580633806,0x076ac076ac073cc,0x075ec073ac0749c,0x0300c1700c0300c,0x0300c0300c0305c,0x030cc0300c170cc,0x0300c0f00c0300c,0x2e8652b00c0095c,0x0ed180e6180e798,0x0e7780ebd80ea58,0x06018060182e058,0x060180601806038,0x06018012f806018,0x1cf36bd0cdc6018,0x1d4b01da301dab0,0x0c0701cef01d7b0,0x6c0300c0051c170,0x3c0300c0300c030,0x0c0303c0300c170,0x0c0099c03002230,0x300c030cc030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c90 : R 90 6 (readPacked [0x9860faaee5ad1ae,0xaf60faa60f9d6e3,0x806038160b82e0f,0x80601828a581601,0x81e0b8012f80601,0x806018013380601,0x8060181e0182e07,0x55c7f5a3fd80117,0x4ec1f68dc739c1f,0x02c1705c1f41c1f,0x12c0b08c0300c63,0x06c0306c0303c17,0x05c0b03c030cc03,0x03c0300c0300c03,0x03c0300c0300c17,0x00c0303c0303c03,0x6183eabb96b484b,0x7783e9d83ed1956,0x0180e0582e0b83e,0x0782e2580633806,0x338060d8060d806,0x0181e0b80611806,0x0b806018060d806,0x078060780601806,0x018060780607806,0xc32acf32cd0d096,0xeb2ad7b2ad5b2ac,0x0301c2f05c1768c,0x0305c6719c0300c,0x0319c0319c0300c,0x0319c1719c4b09c,0x030cc0306c0306c,0x0300c0300c1702c,0x0306c0303c0300c,0x861b9e625a1a12c,0x0e1bb46bda4e1b9,0x06038160b82e1ba,0x060182e11806018,0x2e2581611806018,0x060d8060d8060d8,0x060780633806198,0x06198060b816118,0x06004d601866018,0x0cab3ccb3434258,0xacab5ecab49cab3,0x0c0702c1705da33,0x0c1719c4b00c030,0x9c0319c0300c030,0x6c0319c1719c4b0,0x2c0319c0306c030,0x0c0300c0300c170,0x0c1b00c0f00c330,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c96 : R 96 6 (readPacked [0x986039e60ba19b8,0x9d603af603a4e03,0x8060182e03af603,0x8012f82e0180601,0x806018013580601,0x806338060182e0d,0x8060181e0180601,0x27d0c9660180633,0x5ed4325cd325cf3,0x1bc7312c4b68ceb,0x0cc6712c670cc33,0x0cc1b12c2319c1b,0x868c30c2730cc1b,0x9d86e6186e79896,0x0b86ed186ed1af6,0x018060180e0582e,0x0d806018060182e,0x0d8060d82e25806,0x3d806198060d806,0x258061180607801,0x0d806198060d82e,0x198013b80619806,0x4f3cdaf434c5806,0x7b5ed7b56dab300,0x0702c1705da33ad,0x3f05c4b00c0300c,0x1b00c1b00c0300c,0x1b0516f12c2700c,0x1b001ef06c2700c,0x146cc030023300c,0x6300c0300c0300c,0x4f00c0f00c30962,0x5e8689b00c189cc,0x0ead80ed580e79b,0x0ebd80e7580ebd8,0x0601800b1806038,0x1e018060b81e018,0x0133800db806018,0x06018013b806018,0x060d8060185e338,0x1e018060d806018,0x46018013d806018,0xacc307cf36bd0d0,0x7da307d0307d276,0x0c0301c0b05c170,0x0c0300c0305c030,0x0c0303c146ec030,0x0c0f00c0306c030,0x0c0f05c4b00c0f0,0x023300c0f00c1b0,0x300c0f00c0f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe Layer3.safe c0) (chunkSafe Layer3.safe c6)) (appendSafe (chunkSafe Layer3.safe c12) (chunkSafe Layer3.safe c18))) (appendSafe (appendSafe (chunkSafe Layer3.safe c24) (chunkSafe Layer3.safe c30)) (appendSafe (chunkSafe Layer3.safe c36) (chunkSafe Layer3.safe c42)))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer3.safe c48) (chunkSafe Layer3.safe c54)) (appendSafe (chunkSafe Layer3.safe c60) (chunkSafe Layer3.safe c66))) (appendSafe (appendSafe (chunkSafe Layer3.safe c72) (chunkSafe Layer3.safe c78)) (appendSafe (chunkSafe Layer3.safe c84) (appendSafe (chunkSafe Layer3.safe c90) (chunkSafe Layer3.safe c96))))))
end Layer2
end Step127540Sens.B9
namespace Step127540Sens.B9
open Step127540Sens Step127540Sens.SixInputPrefix Step127540Sens.SixInputCompact Step127540Sens.MorningSuffix
namespace Layer1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book1 page1 page2 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0x03e539d6539c1b8,0x9c64d9c65397652,0x01e4d9764f9464f,0x92646006158ae4c,0x916318de4197003,0x856339ce159c009,0x85631976159a005,0x29038e16260300b,0x3ccab29cbb29cc3,0x1ac6b41cb738cc7,0x11c9718c4719c5b,0x1ac2310c9711c97,0x21c5b08c5b08c5b,0x08c580fc2303043,0x1204708c5b08c5b,0x7b9ee4f9e9d1c44,0x7198e4f9564f976,0x1f8c61d8be77966,0x1d92e338be4b92e,0x3b87e318e8bb876,0x3a0d63b8e82a0b6,0x2d87e3182e078ee,0x338760b8760a0be,0x6819b018069e0c0,0xe7199e7f958039a,0x62d8d62d8d67797,0xe30100a18b62c12,0x03b8f82a0b63e09,0x04390e3f8fe2989,0x6118b037846060f,0x83e1162d8462c0e,0xcc00a02cfa62211,0xcc73cca802cbb3d,0x03f16c6b3bcbf38,0x0a853c5b160bf16,0x0971105f1105318,0x07308c581b0ac5f,0xc24270b316c2316,0xc231609b08c2303,0x7d3110b42e0a428,0x93007930139ee60,0x9de599c66393655,0x8763192e338d619,0x8be1d92e4b92869,0x8e6200ee3986e2f,0x8961b8be3986e2f,0x8260612e098e609,0x86e0986e0986e2f,0x186867]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 6 (readPacked [0x976300467b981e0,0x96e7198e4d95631,0x1ae2c07e2d8d631,0x86e2f876238b62c,0x8b61186e1b86e2f,0x84e038261380e21,0x8b04d80e3982609,0x80e1b80e0381e13,0x2901f29cf509603,0x38cc73ccab29cf7,0x19c5b1ac6b3bcb3,0x17c9434c4725c47,0x1609308c9717c47,0x37c2314c5b1ac23,0x160bf080eb21c84,0x38c2303c5835c23,0x3c0ef08c5839c64,0x099a6819b1bfc44,0x7198e7f9567d9f0,0x7d8c8201d677966,0x398be3983e3b8c0,0x3d8e6398e63a1fe,0x838e625886398e0,0x2e218cb8e084138,0x78200881ee1b8e6,0xa0e8202e5d9ee60,0x9de599c6639e655,0x8763022e3208877,0x8708d86e2f86e2f,0x868920f89186e1b,0x8209986e2e250c7,0x86e08148518207b,0x8688e25e0981e0f,0x3cca32eca3303bb,0x2cce331ca33ccf3,0x19c5f11c4719cef,0x1ac3f17c970fc97,0x21c7f06c7f06c47,0x06c784fc1b120ff,0x0311b16c4706c47,0x55c3c52c5051c1b,0xc9b2eca33038550,0xce331c9b3cc9b3c,0xc3b0fc4711cef2c,0xc6b0dc5f0dc5f17,0xc130dc731fc7311,0xc131cc4304c4b1c,0xc0f0dc130dc1311,0x30d15f0d15b04]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 6 (readPacked [0x956279767b981cc,0x96e7199e279de79,0x868302a62388e27,0x81e220de0d8a61b,0x8be098960384e01,0x2ce03806222c61b,0x806038062380080,0xe1601880b58688f,0x3ccab24cbb24cc0,0x3bcb324ce338cc7,0x1cc731dc1b08c23,0x1cc731cc7f14c4b,0x12c7309c7314c73,0x02c2302c7317c73,0x031606012311c23,0x49981c2c085ec37,0x419967f95641976,0x1184677966419c6,0x3f8e6398e63b836,0x298e63980e0781e,0x2f8e625846358e6,0x0180e01846018e6,0x07806078060024e,0x8b2ecf730439806,0x8b38ce335c8b3cc,0x6b21c8721cef2cc,0x871cc1312c131d0,0x4b1cc4b10c131c0,0x4b21c4b1ac2f01c,0x4704c4b09c2f01c,0x104cc0704c042cc,0x2461c070316464c,0x76359b1c2c0462c,0x667198e7995e159,0x3611846159de159,0x0611816098262d8,0x46078488388e038,0x06018260180e018,0x060780e13806078,0x00b7806078262f8,0xac2b34c6b303858,0xbc2b2cce331cf32,0x4c1706c2308c2b3,0x1c0700c2302c130,0x1c0f09c230010b0,0x0c0f00c0304c030,0x4c5f00c0f08c6b0,0x300c1f00c0f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c18 : R 18 2 (readPacked [0x9be159767b981c2,0x9de1596e7198e31,0x8260b8b61184615,0x80e038004588e09,0x83e03806118061b,0x806078060182607,0x80e138060784061,0x303e3800b980607,0x31cf32a01b2ecf7,0x3cce338cef2cce3,0x600cc5706455048,0x0011064c070008c,0x4bc0301c002d0bb,0x0bc0303c0310168,0x0bc03030c432c6b,0x4dc0303c0436c27,0x138]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (chunkSafe Layer2.safe c0) (chunkSafe Layer2.safe c6)) (appendSafe (chunkSafe Layer2.safe c12) (chunkSafe Layer2.safe c18)))
end Layer1
end Step127540Sens.B9
namespace Step127540Sens.B9
open Step127540Sens Step127540Sens.SixInputPrefix Step127540Sens.SixInputCompact Step127540Sens.MorningSuffix
namespace Layer0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book0 page0 page1 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 1 (readPacked [0x8080181e1382126,0x03e0f8160d82e11,0x0680a0580405002,0x0801007e0007006,0x098120900c08808,0x18]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (chunkSafe Layer1.safe c0)
end Layer0
theorem final : ¬Possible full target (MorningSuffix.rootState 9 2) := Layer0.safe 0 _ (by decide +kernel)
end Step127540Sens.B9
namespace Step127540Sens
theorem coreLower : ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 5 (fun x : Fin 5 → Bool => (990908912 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  MorningSuffix.exactLower B8.final B9.final
end Step127540Sens

end PEqualNP.Outside.V_meta_127540__k13_aux

theorem PEqualNP.Outside.V_meta_127540__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4255921374638396912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4255921374638396912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) := by
  refine ⟨PEqualNP.Outside.V_meta_127540__k13_aux.Upper127540.bigUpper, ?_⟩
  intro s hs
  obtain ⟨t, ht, hc⟩ := PEqualNP.Outside.V_meta_127540__k13_aux.Core127540.shrink hs
  have bound := PEqualNP.Outside.V_meta_127540__k13_aux.Step127540Sens.coreLower t hc
  omega
