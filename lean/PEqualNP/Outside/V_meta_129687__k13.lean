import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_129687__k13_aux

def readPacked : List Nat → Nat
  | [] => 0
  | w :: ws => w + (readPacked ws <<< 60)

namespace Step112792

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

theorem gate_elim_at (v : Bool) (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∀ b : Bool, ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ (s' : ℕ), s' + 1 ≤ s ∧
      HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y v)) s' := by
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
    apply hout v v
    rw [e, elim_getD n n _ gs _ (by simp [initStats])]
    exact initStats_last n v
  have hread : ∃ g ∈ gs, n ∈ g.inputs := by
    by_contra h
    push Not at h
    exact supp_noread n gs (inputSupps (n + 1)) h (inputSupps_noread n) C.output hon hsupp
  have hb := elim_len_lt n n gs (initStats n v, []) hnok (by simp [initStats])
    ⟨v, initStats_last n v⟩ hread
  have hsaved : (elim n gs (initStats n v, [])).2.length + 1 ≤ gs.length := by simpa using hb
  cases hst : (elim n gs (initStats n v, [])).1.getD C.output (Stat.const false) with
  | const c => exact absurd hst (hout v c)
  | wire j =>
    refine ⟨(elim n gs (initStats n v, [])).2.length, by omega,
      ⟨(elim n gs (initStats n v, [])).2, j⟩, elim_ok n gs _ (by simp), le_refl _, ?_⟩
    intro y
    have := hval v y
    rw [hst] at this
    exact this

namespace PermInputs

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

end PermInputs
end Step112792

namespace Step129687Sens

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
def target : Nat := 12696193260036681856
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
private theorem rootCert : Matrix.binateClique roots [12297829382473034410, 14757395258967641292, 18374966859414961920, 18446462603027742720] 7 = true := by decide +kernel
theorem rootLimits {b u : Nat} (run : TwoRun full target b u roots.toFinset) : 8 ≤ b ∧ 2 ≤ u := by
  constructor
  · by_contra! small
    have cert : Matrix.binateClique (rootState 7 u).words [12297829382473034410, 14757395258967641292, 18374966859414961920, 18446462603027742720] (rootState 7 u).bin = true := rootCert
    exact Matrix.binateClique_sound cert ⟨b,u,by change b ≤ 7; omega,by rfl,run⟩
  · have bound := checked_chain_bound (r := 16) (xs := [17,21,23]) run (by decide)
    have drops : successiveDrops target 16 [17,21,23] = 2 := by decide
    rw [drops] at bound
    by_contra! small
    have power : (2 : Nat)^u ≤ 2^(1 : Nat) := Nat.pow_le_pow_right (by decide) (by omega)
    omega

theorem exactLower
    (case0 : ¬Possible full target (rootState 8 3))
    (case1 : ¬Possible full target (rootState 9 2))
    (s : Nat) (ok : HasCircuitSize 5 (fun x : Fin 5 → Bool => (2956062848 : Nat).testBit (tableIndex x)) s) : 12 ≤ s := by
  obtain ⟨C,fan,size,eval⟩ := ok
  have eq : ∀ r : Fin 64, (2956062848 : Nat).testBit (tableIndex (fun i : Fin 5 => r.val.testBit i.val)) = target.testBit r.val := by decide
  have rep (i : Fin 64) : C.eval (sample i) = target.testBit i.val := (eval _).trans (eq i)
  obtain ⟨b,u,total,run⟩ := initial fan rep
  obtain ⟨binMin,notMin⟩ := rootLimits run
  by_contra! low
  have fit : (b ≤ 8 ∧ u ≤ 3) ∨ (b ≤ 9 ∧ u ≤ 2) := by omega
  rcases fit with fit | fit
  · exact case0 ⟨b,u,fit.1,fit.2,run⟩
  · exact case1 ⟨b,u,fit.1,fit.2,run⟩
end MorningSuffix
end Step129687Sens
namespace Step129687Sens.B8
open Step129687Sens Step129687Sens.SixInputPrefix Step129687Sens.SixInputCompact Step129687Sens.MorningSuffix
def book0 : Codebook := ⟨[], #[0x2f,0x4f,0x8f,0x97,0x9b,0xc7,0xcb,0xd3,0xdb]⟩
def words0 : Array Nat := #[]
def page0 := pageBank words0 11 1 7 #[0x7f]
def book1 : Codebook := ⟨[], #[0x7,0xb,0xf,0x13,0x17,0x1b,0x1f,0x27,0x2b,0x2d,0x2f,0x33,0x37,0x3b,0x43,0x47,0x4b,0x4f,0x53,0x57,0x5b,0x67,0x73,0x83,0x87,0x8b,0x8f,0x93,0x97,0x9b,0xa3,0xa7,0xab,0xb3,0xb7,0xc3,0xc7,0xcb,0xd3,0xdb,0xe3,0x103,0x10b,0x113,0x123,0x133,0x183,0x193,0x1a3,0x51c638,0x555140,0x61c534,0x61c554,0x830450,0x93451c,0xa3861c,0x1650430,0x171c638,0x1755140,0x1b7d650,0x1b7d71c,0x1b7de30,0x1e3861c,0x1e71840]⟩
def words1 : Array Nat := #[0xffff0000ffff,0xff00ff00ff00ff,0xf0f0f0f0f0f0f0f,0x3333333333333333,0x5555555555555555,0x8888888888888888,0xcccc0000cccc0000,0xffaaffaaffaaffaa,0xffccffccffccffcc,0xffffccccffffcccc]
def page1 := pageBank words1 10 14 12 #[(readPacked [0x36e25e27e17e13e,0x67f57a57e47647e,0xa7f97f87f77f])]
def book2 : Codebook := ⟨[], #[0x7,0xb,0xf,0x13,0x17,0x1b,0x1d,0x1f,0x23,0x25,0x27,0x2b,0x2d,0x2f,0x33,0x39,0x43,0x47,0x49,0x4b,0x4d,0x4f,0x53,0x57,0x59,0x5b,0x63,0x6b,0x6d,0x79,0x83,0x87,0x8b,0x8d,0x8f,0x93,0x97,0x9b,0xa3,0xa5,0xa9,0xab,0xb3,0xc3,0xc5,0xc7,0xc9,0xcb,0xd1,0xd3,0x103,0x107,0x10b,0x113,0x123,0x143,0x183,0x203,0x31c430,0x31c530,0x31c630,0x31d650,0x51c638,0x555140,0x61c534,0x61c554,0x61d754,0x639e70,0x830450,0x93451c,0xa3861c,0x1150430,0x115571c,0x1241154,0x1650430,0x1650434,0x1654534,0x171c430,0x171c534,0x171c630,0x171c638,0x1755140,0x177de38,0x177de70,0x1871e38,0x1b7d650,0x1b7d71c,0x1b7d754,0x1b7de30,0x1e3861c,0x1e71840,0x1e7d71c]⟩
def words2 : Array Nat := #[0x333300003333,0xcccc0000cccc,0xffff0000ffff,0x33003300330033,0x55005500550055,0xaa00aa00aa00aa,0xcc00cc00cc00cc,0xff000000ff0000,0xff00ff00ff00ff,0xf0f0f0f0f0f0f0f,0x2222222222222222,0x3333000033330000,0x3333333333333333,0x3333ffff3333ffff,0x5555555555555555,0x7777777777777777,0x8888888888888888,0xcccc0000cccc0000,0xccccffffccccffff,0xdddddddddddddddd,0xff00ffffff00ffff,0xff33ff33ff33ff33,0xff55ff55ff55ff55,0xff88ff88ff88ff88,0xffaaffaaffaaffaa,0xffccffccffccffcc,0xffff3333ffff3333,0xffffccccffffcccc]
def page2 := pageBank words2 9 79 21 #[(readPacked [0x009f86047c0017e,0x067cd0375681be8,0x33e9019f440dfa2,0xbf640cfaa067d30,0xfb406fda033ec81,0x23f700c]),(readPacked [0x019f920cbc0057e,0x10bc0077e483af0,0x975684be8021f92,0xbf3c25e5e12fad0,0x7a412fd1095e884,0xe04bf4825]),(readPacked [0x0257b412bd9095e,0x14dd20a6e885377,0xb76e05376829bb2,0x3f3431d8016fcd0,0xd9e1aeaf0d7d006,0x906bb4435]),(readPacked [0x835d801afb90d7e,0x1aeda0d76c86bb5,0xf7a0073f7035db6,0xbf683dfa41efd10,0xea81ef520f7ae07,0xc87bd5c3d]),(readPacked [0x041fb81ef5a0f7a,0x24ff9117b908bb8,0x47e009bf6849df2,0xbf0059f802afc01,0xfb832fe0187f00b,0x6d])]
def book3 : Codebook := ⟨[], #[0x7,0xb,0xd,0xf,0x13,0x17,0x1b,0x23,0x25,0x27,0x29,0x2b,0x2f,0x33,0x43,0x45,0x47,0x49,0x4b,0x51,0x53,0x55,0x57,0x59,0x5d,0x63,0x65,0x69,0x6b,0x6d,0x83,0x85,0x87,0x89,0x8b,0x8d,0x91,0x93,0x95,0xa1,0xa3,0xa5,0xa9,0xb1,0xc1,0xc3,0xc5,0xc9,0xd1,0x103,0x121,0x141,0x181,0x31c438,0x31c450,0x31c470,0x31c530,0x31c638,0x31d650,0x51c638,0x555140,0x61c534,0x61c53c,0x61c554,0x61c574,0x639e70,0x830450,0x934450,0x93451c,0xa3861c,0xa38650,0xa39650,0xb3c51c,0x115451c,0x1154534,0x115571c,0x1241154,0x1650430,0x1650438,0x1650470,0x165061c,0x1650638,0x165451c,0x1654534,0x171c530,0x171c534,0x171c638,0x1754530,0x1755140,0x177de30,0x177de38,0x1870450,0x1871e38,0x1975e38,0x1b7d650,0x1b7d71c,0x1b7de30,0x1b7de38,0x1b7de70,0x1e3861c,0x1e3c51c,0x1e55140,0x1e70040,0x1e71840,0x1e7d71c]⟩
def words3 : Array Nat := #[0x333300003333,0xcccc0000cccc,0xffff0000ffff,0x33003300330033,0x55005500550055,0x77007700770077,0xaa00aa00aa00aa,0xcc00cc00cc00cc,0xff000000ff0000,0xff00cc00ff00cc,0xff00ff00ff00ff,0xf0f0f0f0f0f0f0f,0x2222222222222222,0x3333000033330000,0x3333333333333333,0x3333ffff3333ffff,0x5555555555555555,0x7777777777777777,0x8888888888888888,0xcccc0000cccc0000,0xccccffffccccffff,0xdddd0000dddd0000,0xdddddddddddddddd,0xff00ff33ff00ff33,0xff00ffccff00ffcc,0xff00ffffff00ffff,0xff22ff22ff22ff22,0xff33ff33ff33ff33,0xff55ff55ff55ff55,0xff88ff88ff88ff88,0xffaaffaaffaaffaa,0xffccffccffccffcc,0xffff3333ffff3333,0xffffccccffffcccc]
def page3 := pageBank words3 8 151 30 #[(readPacked [0x007c05f800f0175,0x003c09d5f03023e,0x007c09f801a023e,0x00140cf4004037d,0x3c340dd4005037d,0x00380cf4f0e0335,0x7c3c0df530f0375,0x7c3c0dd5c0f0375]),(readPacked [0x883c0cd600f0375,0x684c0cf94130336,0x7c4c0ce95130336,0x7c500cf9f13037a,0x7c540cfa0140336,0x00780cf8019033e,0x003c11d621f033e,0x5011d8011047d]),(readPacked [0x003c15f4000047d,0x004c15e800f0575,0x000015f4014057e,0x000019f8022057e,0x502c215800f0775,0x005021d800f0875,0x502c247930b095e,0x3c25d400f097d]),(readPacked [0x004c25f8011097d,0x002c2978014093e,0x3c342dd40000a7e,0x3c382dd400d0b7d,0x4c3c2dd400e0b7d,0x843c2dd540f0b75,0x703c2d5620f0b75,0x402d740100b7d]),(readPacked [0x50442df53110b79,0x80442d762110b7d,0x5c442de54110b79,0x80442d662110b79,0x504c2dd80120b7d,0x7c4c2d694130b56,0x80502d59f140b5e,0x702d740170b7d]),(readPacked [0x887c2d7801e0b5e,0x504c31980100c6d,0x7c5031b9f130c6a,0x007831ba0140c66,0x003c35d621f0c6e,0x443c39d40140d76,0x003c39d5f0f0e76,0x4c39d80110e7d]),(readPacked [0x000039f401f0e7e,0x00403dd401c0e76,0x50443dd53110f71,0x84443dd60110f75,0x00483dd62110f75,0x7c4c3dc80130f75,0x00503dd5f140f76,0x7c3df401a0f7d]),(readPacked [0x005c3dd40150f75,0x006c3dd801a0f75,0x00743dd401c0f75,0x847c3dd801e0f76,0x00803dd621f0f76,0x00883dd40210f75,0x004441e4011107d,0x7c41f80131076]),(readPacked [0x008041d8000107d,0x805045d94131172,0x5c5045c9f14117a,0x005845ea0141172,0x887c45e801e117a,0x007c49e80141276,0x00544dd801a137e,0x5c51d801a143e]),(readPacked [0x007c55f801c1476,0x000061f8000167e,0x00006df8000197e,0x211f7e])]
def book4 : Codebook := ⟨[], #[0x7,0xb,0xd,0xf,0x13,0x15,0x17,0x23,0x25,0x29,0x2b,0x31,0x33,0x43,0x45,0x49,0x4d,0x51,0x65,0x69,0x83,0x89,0x91,0xc1,0x51c240,0x555140,0xb3c51c,0x165061c,0x1650670,0x1654574,0x1755140,0x1870650,0x1b7de70,0x1e74554]⟩
def words4 : Array Nat := #[0x333300003333,0xcccc0000cccc,0xffff0000ffff,0x33003300330033,0x55005500550055,0x77007700770077,0xcc00cc00cc00cc,0xdd00dd00dd00dd,0xff000000ff0000,0xff003300ff0033,0xff00cc00ff00cc,0xff00ff00ff00ff,0xf0f0f0f0f0f0f0f,0x2222222222222222,0x2222ffff2222ffff,0x3333000033330000,0x3333333333333333,0x3333ffff3333ffff,0x5555555555555555,0x7777777777777777,0x8888888888888888,0xcccc0000cccc0000,0xccccffffccccffff,0xdddd0000dddd0000,0xdddddddddddddddd,0xff00ff33ff00ff33,0xff00ffccff00ffcc,0xff00ffffff00ffff,0xff22ff22ff22ff22,0xff33ff33ff33ff33,0xff88ff88ff88ff88,0xffaaffaaffaaffaa,0xffccffccffccffcc,0xffff3333ffff3333,0xffffccccffffcccc]
def page4 := pageBank words4 7 113 38 #[(readPacked [0x4405d400005017d,0xf400503023d0080,0x011027500001409,0x3390044140df002,0x054140de4015050,0x40cf401605033d0,0x402305033d005c1,0x1003358044400cd,0x350080400cf4015,0x54440dc401e1003,0x80]),(readPacked [0x440cd401d110375,0xd40001204758c80,0x016047500584c11,0x57d00444015d400,0x0544415c4000100,0x415d40161105750,0x402311057500884,0x15057900004815f,0x7d00005815f4000,0x8815f40001705]),(readPacked [0x4419d400023057d,0x5400000067d0000,0x01007750048301d,0x8750000481dd400,0x0004c21e4000110,0x0247400000087d0,0x56150c091600483,0x0e097d00443825d,0x3500544425d4000,0x884424d40161109]),(readPacked [0x4c25e400012093d,0xf401613093d0054,0x615093600005025,0xa7500006425f401,0x000442dd4000110,0xc2de4000130b7d0,0x40160e0c7500004,0x100c5500544031d,0x7c007444315401e,0x544831d4013120c]),(readPacked [0x483174015120c55,0xc4021120c550080,0x6130c5558544c31,0xc5984584c314611,0x0585031d401f130,0x831d4020140c590,0x401e160c5500645,0x120d65000074317,0x6500804835b4015,0x704439d4021120d]),(readPacked [0x443dd4000120e75,0xc40201110750000,0x014107500544c41,0x07d00005441d400,0x0007841d4000201,0x445d40201211750,0x402015117100705,0x17117500805845d,0x7500006045d4020,0x6c45d40001a11]),(readPacked [0x7c45d40001d1175,0xd40222011750000,0x5131271008c8045,0x27900844c49d401,0x0644c49c4020131,0x049d40211312710,0x400015127500005,0x19127500008049f,0x7500007849d4000,0x705854d80002112]),0x1d1676]
def book5 : Codebook := ⟨[], #[0x7,0xd,0x15,0x23,0x25,0x45,0x49,0x51]⟩
def words5 : Array Nat := #[0xcccc0000cccc,0xffff0000ffff,0x55005500550055,0xdd00dd00dd00dd,0xff000000ff0000,0xff00ff00ff00ff,0x2222222222222222,0x3333000033330000,0x3333333333333333,0x3333ffff3333ffff,0x5555555555555555,0x7777777777777777,0x8888888888888888,0xcccc0000cccc0000,0xdddddddddddddddd,0xff22ff22ff22ff22,0xffffccccffffcccc]
def page5 := pageBank words5 6 18 37 #[(readPacked [0x060478009030174,0x1a34240c09c0010,0x090402748848181,0x811d40001406f80,0x568503028a80003,0x6140a7800e07053,0x29880342814d401,0x00e0c0535706858,0x2819c001e1c0a6a,0x785033a342c]),0x2014ea0100e0655]
def book6 : Codebook := ⟨[], #[0x45]⟩
def words6 : Array Nat := #[0xdd00dd00dd00dd,0xff000000ff0000,0x3333ffff3333ffff,0x5555555555555555,0x8888888888888888,0xdddddddddddddddd]
def page6 := pageBank words6 5 3 35 #[(readPacked [0x018118000030174,0x180c08d282])]
end Step129687Sens.B8
namespace Step129687Sens.B8
open Step129687Sens Step129687Sens.SixInputPrefix Step129687Sens.SixInputCompact Step129687Sens.MorningSuffix
namespace Layer6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book6 page6 (fun _ => none) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 3 0xc0005000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (chunkSafe noNext c0)
end Layer6
end Step129687Sens.B8
namespace Step129687Sens.B8
open Step129687Sens Step129687Sens.SixInputPrefix Step129687Sens.SixInputCompact Step129687Sens.MorningSuffix
namespace Layer5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book5 page5 page6 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0x02c081460f83814,0x0f83e0e0a302c13,0x0014c0b02029826,0xc1b07c180f6080]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 6 (readPacked [0x00c040560000014,0x0c140103d008058,0x180601838020a30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 6 (readPacked [0x00338380b801000,0x6060001400100]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (chunkSafe Layer6.safe c0) (appendSafe (chunkSafe Layer6.safe c6) (chunkSafe Layer6.safe c12)))
end Layer5
end Step129687Sens.B8
namespace Step129687Sens.B8
open Step129687Sens Step129687Sens.SixInputPrefix Step129687Sens.SixInputCompact Step129687Sens.MorningSuffix
namespace Layer4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book4 page4 page5 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0x80e1f826038a032,0x11c1304c0300065,0x018b60180e2c0cb,0x3f04c070f0001e6,0x0629800000f314c,0x001716091826098,0xc01c5802c580]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 6 (readPacked [0x82e01806038b08c,0x806018060188601,0x0f0082860180601,0x16c0300c3f0fc03,0x2d8ae01806080f3,0x1702c08010b58ae,0xf300c0b00c0300c,0x060180605810060,0x0c0307c070008d8,0x307c230]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 6 (readPacked [0x8a62983e298a082,0x8a6298a62980629,0x05c00010b582e09,0x04c1300c0304c13,0x01826018260816b,0x08236098a60f806,0x4700c1714c03090,0x2601868220205ac,0x30798060186e0b8,0xc0300c0304c100]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c18 : R 18 6 (readPacked [0x806018260186882,0x83e0f80e0180603,0x00c370d05182609,0x018060386882c03,0x01806018060180e,0x070008d80e09806,0x6b04c0711c0704c,0x8e1f82609808021,0x4008556038261f8,0x4c4f01c0714c531,0x4c0307c0314c531,0xc0311c531]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c24 : R 24 6 (readPacked [0x87e0180e0180832,0x14c0701c2400079,0x0380e120183cc07,0x0304c041e62980e,0xa6282330fc470fc,0x06298a629896298,0x7e018a6298060f8,0xec0301c040508d8,0x30ec3f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c30 : R 30 6 (readPacked [0x8260380e1f87050,0x00c201960183e1d,0x0184032c1314c13,0x13041558a609806,0x0304c0300c3700c,0x0701c1300c0301c,0x6e002ab04c1304c,0x06038060180e018,0x0e0180e01806018,0x1c004160380e038,0x0c0700c0700c030,0xc0701c3700c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c36 : R 36 6 (readPacked [0x82601826098206e,0x826038060382601,0x04c0304c130012d,0x04c0300c0704c03,0x082fb04c1307c07,0x0180e0980603800,0x0983e018a609806,0x018b60380e29806,0x0301c5304c345a6,0x1f00c5301c0704c,0x6f04c0314c5300c,0x0e2980e002d300c,0x062980e038a6018,0x26018a6298060f8,0x0c1f001198000d8,0xdc3704c1f00c070,0xc1f07c1c07c1f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c42 : R 42 6 (readPacked [0x03e3b8e63d8c850,0x01c101460184638,0x29826020b304c53,0x30dc0717065180e,0x811826082ab04c1,0x60180e0980e0381,0x60180e038060382,0xc0700c102360980,0xc0304c0304]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c48 : R 48 6 (readPacked [0x8260182600048b4,0x826080560983e03,0x826018060d80e01,0x01c0717c5020609,0x1820120daf01c03,0x01c341b581b8060,0x98c85acc1304c37,0x188e39900140581,0x704c03140658060,0x30403]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c54 : R 54 6 (readPacked [0x8061b8060982096,0x826298060380609,0x001418060980e03,0x00c1300c3700c07,0x04c0701c1304c07,0x0980828c0304c13,0x0304c005061b806,0x0700c0301c0301c,0x0701c0701c0301c,0x00100861a0a300c,0xc1704c37040518]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c60 : R 60 6 (readPacked [0x8060f806018205a,0x141698060180601,0x01c5314c0701c37,0x01c0301c5300c37,0x22c0700c5b07c03,0x00e0a120701e028,0x30402b05c130dc1,0x60380e0180896c0,0x60003e018060180,0x079806018060d80,0xc0300c1f00c1704]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c66 : R 66 6 (readPacked [0x80e098260382096,0x83e018060983e09,0x0e0b5806098260f,0x0bc0700c0701c3c,0x0186e080a300c04,0x0701c13010dd806,0x0704c0300c0701c,0x0e1b80e1a2ab00c,0x06038260180e038,0x060380e03806038,0x2c030dc041e6038,0x3000330]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c72 : R 72 6 (readPacked [0x8a6298260982096,0x8a6298a62986e03,0x0f0658160582629,0x0220b0003700018,0x018060980601806,0x018060980601806,0x5314c3701c345a6,0x1300c130dc0714c,0x0010c1f00c1300c,0x6e0f80e1a25b04c,0x6e2985e0986e038,0xe61b86e0986e198,0x4c1f01c470bc101,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c78 : R 78 6 (readPacked [0x826098260382082,0x8260983e1b8260f,0x0dc130005182609,0x2386e0980050c07,0x105061b86e29808,0x0700c0701c030dc,0x5301c0701c0301c,0x060011b01c0700c,0x16238262380e018,0xdc370dc3704c344,0x1c3701c1f0dc370,0xc530]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c84 : R 84 6 (readPacked [0x86e1b86e1b8006e,0x8a61b80e1380e1b,0x0dc3700c370d0dd,0x14c3701c2701c37,0x098060384e02143,0x070708d87e0380e,0xcb01c0701c3701c,0x960980e0188e000,0xc0714c3700c041]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c90 : R 90 6 (readPacked [0x8a6018a6018006e,0x84e0184e298a629,0x01c0300c3f00065,0x018061f8060011b,0x0701c004661f80e,0x0300c0300c0300c,0x3300c0300c5300c,0x26018260380e022,0x0e0380e0380e018,0x1c5301105806038,0x1c030dc0301c030,0x300c0701c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c96 : R 96 6 (readPacked [0x826038a601800a0,0x8061b8062980e29,0x4b60180e0f8ae03,0x01c0301c3701c34,0x01c0701c030dc03,0x2980832c0301c07,0x270106584e01806,0x681c2d314c0314c,0x6e1b86e0980e098,0x6e1b8a60383e1b8,0xd05186e0386e158,0xc3707c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c102 : R 102 6 (readPacked [0x80e038260180832,0x01c370dc37040c9,0x82c3701c3714c1f,0x038260380e03868,0x0380e038260383e,0x030dc130315580e,0x070dc370dc370dc,0x3714c070dc5309c,0x6e018260025b0dc,0x6e2984e0386e1b8,0x361b86e0386e158,0x1c1300c27010142,0xc070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c108 : R 108 5 (readPacked [0x86e1b86e0007882,0x86e2983e0386e1b,0x00c070011986e03,0x01c3701c1303c07,0x82c0701c0701c13,0x038260380e03800,0x0380e038260386e,0x7f19c87190a180e,0xd846c0300c7b19c,0x3e30030218d0238,0x18]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe Layer5.safe c0) (chunkSafe Layer5.safe c6)) (appendSafe (chunkSafe Layer5.safe c12) (chunkSafe Layer5.safe c18))) (appendSafe (appendSafe (chunkSafe Layer5.safe c24) (chunkSafe Layer5.safe c30)) (appendSafe (chunkSafe Layer5.safe c36) (appendSafe (chunkSafe Layer5.safe c42) (chunkSafe Layer5.safe c48))))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer5.safe c54) (chunkSafe Layer5.safe c60)) (appendSafe (chunkSafe Layer5.safe c66) (appendSafe (chunkSafe Layer5.safe c72) (chunkSafe Layer5.safe c78)))) (appendSafe (appendSafe (chunkSafe Layer5.safe c84) (chunkSafe Layer5.safe c90)) (appendSafe (chunkSafe Layer5.safe c96) (appendSafe (chunkSafe Layer5.safe c102) (chunkSafe Layer5.safe c108))))))
end Layer4
end Step129687Sens.B8
namespace Step129687Sens.B8
open Step129687Sens Step129687Sens.SixInputPrefix Step129687Sens.SixInputCompact Step129687Sens.MorningSuffix
namespace Layer3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book3 page3 page4 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0x8a63d8862986190,0x8a60981e3d8f60f,0x2f63d8f60f8260f,0x00e0f8260f83608,0x826178a6098260e,0x8f60983e2982629,0x3c6098260992e09,0x00d635e00767d60,0x11c0701c0701d60,0x859e6cfac6781e3,0x0980601800059e6,0x4307c5314335826,0x0f1ec7b07c531ec,0x7b07c1307c5304c,0x1307c1b0417f1ec,0x5304c130701307c,0x1f14ca304c130bc,0x1314c1304c7b04c,0x367f80e782ab04c,0x2679826b782679b,0x0e0380e09826b18,0xe01367d603c6038,0x1c7b01cf003d5f5,0x301c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 6 (readPacked [0x8262582609831c2,0x97e3d83e0998e09,0x80e0380e0980e09,0x80e098260382603,0x8260380e0380e09,0x8260f86e0382625,0x826099e60980601,0x2b3998060982601,0x01c0309c070bc3b,0x2300809c0303c0f,0x0001b00c0309c03,0x00c1709c630ec03,0x00c0309c0300c27,0x00c1703c0707c03,0x00c0300c0f03c03,0x2e029e0c0309c03,0x4b83e098360f83e,0x3d80e0383e0f83e,0x0f8200f82642018,0x0983e098260f8be,0x0f80e038260383e,0x0f8061380e0f836,0x100560f80613806,0x44c360183e0f800,0x431ec1f14c7b041,0x131ec7b1ec7b1e1,0x7b07c071ec7b01c,0x7b14c1010c784fc,0xa71ec1300c1704c,0xc700c0300c7b31c,0x76519419ac031ec,0x766387651876518,0x4e6398e0b98e078,0x3e078765183e639,0x8e1d9460f8760b8,0x2e0f8361d83e639,0x70178760e0761d8,0x7c972537183e0f8,0x1c2731c2707cc70,0x2c5307c9728c133,0x5c133103331c131,0x1c1f05c1303c1f2,0x7c1304c9704cc73,0x703707c1704c1b0,0xc1304c1304c570]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 6 (readPacked [0x82e3d8f63c351cc,0x80e3d83e298f603,0x80e3d8f63d96e03,0x8f63d80e3d8f63d,0x8f01f80e098f0b3,0x8263d8a63d98819,0x806418060380607,0x6e6018f6638063d,0x5cc1331d606b014,0x24c0704cc40f010,0x000373cc1304c07,0xda64324c033c047,0x1d8261d82609820,0x03826038260980e,0x0f8a60380e07826,0x09826038f603826,0x01806018260e076,0x098062180609826,0x045835d80e09836,0x0301c0700c07200,0x0701c0700c0701c,0x1306c0301c8301c,0x0706c0727c0701c,0x0303c000bcf301c,0x0f00c0701c0301c,0xbb01c0717c0700c,0x266382609820dc6,0x26038260980e3d8,0x0e0381e09826098,0x0e098260983e298,0x3e2b8260980e3d8,0x260980601806098,0x260d826098a6018,0x7c1f14c50d76038,0x4c131ec7b07c7b0,0x4c7b1ec1f04c1f1,0x4c1c11c1f04c1f0,0x4ca307c5328c130,0x4c8316c1303c1f1,0x4c1305c1303c7b1,0xc1303c131]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c18 : R 18 6 (readPacked [0xb3e639e63db390e,0x9e663a36639e663,0x8f63d8f6098f679,0x8f63d806038060b,0x5810588e0237e3d,0x58cf342cf367cf3,0x00c0301c0701c07,0xcf98ecf8f6ce34b,0x8398e8f9881998e,0x3d8f6018f6099e6,0x606960580e3d8f6,0x0f00cf300cf358d,0x130001b00cf300d,0x0300c0300c0302c,0xf01fb286ec0300c,0x063d8460203eb1a,0xcd9f5810588e238,0x1c0008cf342cf33,0x301c0701c031]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c24 : R 24 6 (readPacked [0x9e6cf9fe03ac0e6,0x9e6099e6099b609,0x806038060180e09,0x80e3d8260180e01,0x420373cd9f5812d,0x01c0300c0809cf3,0xb03eb01c0300c07,0x85806798067f80e,0x038067980679806,0x0980e0180601826,0x018060180601806,0xf300d9f01d60876,0xf300cf300d0b00c,0x0301c0301c0300c,0x0300c1301c0300c,0xc078c0300c0300c,0xc015ac67408ecfa,0xd6018060180e03a,0x1c8331cb731c80c,0x4c1f14c1303cc73,0x2c8331cc707c970,0x1c1f05c1320c132,0x4c2f04c9704c1f3,0x4c1f30c1307c1b0,0xc1304c1304cc70]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c30 : R 30 6 (readPacked [0x98e4b8f663969bd,0x98e5b83e6392e0f,0x8064198e098063d,0x8266398e0190663,0x98e6398e6398e3d,0x80e638266387601,0x80e0f8766380601,0x3ac0fa9e6380e63,0x9a4e0809027b1e0,0x3876099e6099de0,0x18060180e018060,0x180e09806018060,0xf03cc72dcc72537,0x703cc731c8301c0,0xb01cc731c1312c0,0x331c0720c8301c8,0xb01c0703c8301c1,0x704c1b01c2701c8,0x701c0414c0731c0,0xe24029dbc0701c0,0xe0198e0f92e0998,0xe5f98e0f98e4b80,0xe03826098966398,0x66398e5f98e620b,0x66380e6398e0982,0xe018060f98e1d80,0x03f98e0398e0398,0x8e2873300d6620b,0x160381e07826459,0x0e419163b98e039,0x160398e038260d8,0x266380e41906039,0x160380e07906038,0xce099160381e039,0x0e0380e458082a0,0x8cc75820980e038,0x3cc74ccc417cc76,0xec7b1e01c06cc75,0x7c031ec7b1ec6b1,0xc4700c7b1ec030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c36 : R 36 6 (readPacked [0xaf8300ded1ac082,0x87e0180e020469b,0x07c170539987e23,0x1cc1307c4b31cbb,0x06c1322c971dcc4,0x31c1307c9704c1f,0x05c8304c1322c83,0x04c9704c1f31c1f,0x25c1307c9704c0f,0x04c130407420c1f,0xbe0d6d1ac078c13,0x018061000015a6e,0xa301d609163d826,0x3704d7f0408731d,0x030ec0304cf304d,0x0300c0700c0301c,0x0701c0301c0300c,0x6e0390190c0701c,0x0e218f6039163d9,0x16038f6038260d8,0x261d80e41916039,0x0e0380e0780e458,0xf61d8264580e078,0x0e0380e03916038,0x4d9f01128786038,0x1cd70108f01cfb0,0x0c0703c0704cf30,0x1c0301c0300c030,0x307c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c42 : R 42 6 (readPacked [0x8f62183e0b829ae,0x81e3d8f64183e5b,0x83e4b8260f92e09,0x826099164b8f63d,0x8260f98e0f82e45,0x8260f8360985e09,0x826098f60983849,0x67c076720982609,0x4ec1361c1025c7b,0x01c0f01c133cc13,0x00c0700c0700c03,0x7ec0700c0700c03,0x9bab6a7a6eb1ac0,0x0980e0980e3fa0e,0xc1358c133c20956,0xc1f3bc1c29d3f40,0xc0f01c1306c1f37,0xc1f01c1300c0300,0x969aec1304c102a,0x98e098260d82609,0x80e099785983e3d,0x8085b80e098260d,0x8060980e0980e09,0x826038260980e03,0x8260182603826b1,0x80601826098205d,0x20c1306c1f2d335,0x030af01c1322c07,0x01c1f01c1306c07,0x04c1301c0f03c07,0x2fc0706c0701c07,0x01c0701c0f07c10,0x01c0f01c0f01c1b,0x3]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c48 : R 48 6 (readPacked [0x83e4b83e0f929ae,0x83e4b83e0f92e0f,0x8260e1ae0f9a60f,0x8260f8260f82063,0x82609826098060f,0x83e0184e0383e03,0x8386583e038060b,0x310cf580fd80601,0x01cb358d37600b4,0xe7843b4c0701c3b,0x05d82060196c780,0xe078269f826c582,0x869806038060180,0xe01806018060380,0xd6304d608260380,0xd3707d6b4dcf704,0xc0701c0707d0707,0xc0304c0701c0701,0x46304c1304c0304,0x8206e1c07380eb0,0x826b18269b826c1,0x80e0180e0187601,0x80e0180e0380601,0x062d18060380e03,0x1ec7b31cb731c13,0x31c0704c7b31cc7,0x310f731c1f01cc7,0x31c0304c0305cc7,0x2bc3b31cc700cc7,0xcc700ccb04c10]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c54 : R 54 6 (readPacked [0x98e5b98e098317c,0x80e3d98e3d98e3d,0x8266398e6380e09,0x82e639889798e09,0x806638066382601,0x83e021661d98e63,0x01c14cd66380075,0x30c1f07c1306c1f,0x04c071ec1307c1f,0x07c1301c1f04ccb,0x04c3b0dc0707c1b,0x00d6b0ec13000f3,0x04c1f07c1307c1f,0x09831aec1f00c1f,0x3d80e098260d826,0x098384980e0f83e,0x03826021de03826,0x1b80e0983609826,0x0993601aa60983e,0x0980e0982601826,0x5d8260182609826,0xb731c0705cc71e3,0xb731c0701c7b07c,0xc731cc701c7b31c,0x6b31c0331cc701c,0x6b01c0320c1331d,0x3b31cc700cc731d,0x0331c07040ec2dc,0x26080a60873331c,0x0e03818758f6038,0x0e03826098260d8,0x0e038260980e038,0x06b583e03800958,0x0e01906038260d8,0x260e17603826098,0x26018260b83e038,0x1c3b01c13042f98,0x4c035ac1f00c130,0x7c13070bf01c130,0x3c1300c1305c130,0x1c13070db01c070,0x0c1305c1301cc70,0xc1301c1b0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c60 : R 60 6 (readPacked [0x80e1d80e0982186,0x82601ad60f80609,0x826098260980e09,0x1be0380e0782601,0x92e038260f8260e,0x8260b8260382663,0x203218260383601,0x20c0704c1f20c03,0x20c0307c1300c03,0x07c8328c0300c03,0x00c0f00c8300c0f,0x3cc0307c1300c83,0x05c0300c0300c00,0x0c1f1eac0306c03,0x038260983609826,0x0e12e0383e038f6,0x098087f8260f826,0x03806418260980e,0x85800838260f86e,0x038260980609820,0x098260f8260e186,0x71826018260b826,0x0704c1f0dc03203,0x8f04c0320c0309c,0x0300c0706c2f010,0x1700c0f07c13001,0x0305c0300c0300c,0x0305c27070a700c,0x0300c1705c0300c,0x88398f1aec0300c,0x265b98e0382e639,0x8e3d98e6398e3d8,0x8e0398e6398e0f9,0x888d98e63806419,0x066380e01906039,0x0e6218e1d98e638,0xe1cd98e0021e038,0x7c131ec001dc043,0x9c7b01c1304c130,0x7c0355c130010c4,0x3000c844c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c66 : R 66 6 (readPacked [0x8061d80041808a0,0x8087182601aae09,0xd760f8066380e0f,0x1ec7b31c0731c10,0x1ecb731c7b2dcc7,0x31cc731cc731cc7,0x00c831ec0731cc7,0x07c9731c3b28cc7,0x00c1f31c0320cc7,0x0011331c0731c07,0x0381ed1801b8c1f,0x09826038260d806,0x01a8603826cf806,0x098060380e0380e,0x038064180e03836,0x0380e0180e0222e,0x0380e03826c7806,0x78b46038060381e,0x0f04c131ecc731c,0xc731cc427c7b01c,0xc700c0704cc731c,0x1b31c0320c0331c,0x8f0ecc731c0731c,0xcb31c0304c0750d,0x0e0180e01b46005,0x0e0380603826018,0x060380e0380e018,0x20738060381e038,0x0e0383e0d80e038,0x0e0d8060381e038,0x1c4b31c04cd6038,0x1cc72dcc704c8b0,0x2c0731cc704c8b0,0x1c8304c8b22c072,0x1c0f01c1b31ca33,0x5c0731c0704c070,0x6c0703c0701c044,0xc070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c72 : R 72 6 (readPacked [0x820458f609831c2,0x98e3d98e5b98e63,0x80e0f8263d98e63,0x98e6380e6398e63,0x8266386e0380641,0x806638066398891,0x8260219e1d98e63,0x4710598e0023e63,0x0ec073cd843f10c,0x00c0434c0b01c07,0xa7806a3ac6ce413,0x79806a380081806,0x018060780e0380e,0x061560180601806,0xc7581cd80601806,0xc74acc75acc448c,0x7b04d633ccc753c,0x7b1ec7b0ec071ec,0xaeb020b02c0b04c,0x2679a6e71ad083a,0x360180601826058,0x41084411701d607,0x4cf304cef04ce70,0x1c0701c070ec070,0xc0301c1300c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c78 : R 78 6 (readPacked [0x8263d98e3d9897c,0x988518f60381e63,0x98e6398e6398e63,0x806638066380e09,0x80e638366380641,0x808921ae1d98e63,0x01c04d766380609,0x00c8301c0703c0f,0x00c0300c1301c03,0x03c1320c9700c83,0x00c8320c0320c03,0x04c0700c8300c0f,0x00c004ac0300c03,0x22c0306c0303c03,0x09ad66223603ac1,0x099e609a6e09ace,0x0380e0387603876,0x0180e0180e01826,0xf180e0180e0380e,0x634dce35ad57580,0x7b00c7b02c0358d,0xf60f86e0f869b8c,0xa63d946099163d8,0xf60f8a63383e098,0x260d83e098f0998,0x209d8389b83e1b8,0x3e299460f826098,0x260986e298f6098,0xed9c82609826298,0xe1331ed331ed131,0xec3b1ed1b61d471,0x1c3b01c070ec1b0,0xec3b01c3b0bc2b0,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c84 : R 84 6 (readPacked [0xaee63afe63ac0dc,0xa1e63a6663a5663,0x8f6378263d8f6bd,0x41615856098f63d,0x5fce3441375fd60,0x01c1311c2b04d0b,0xbfa2e03ac0d2c07,0x09a4e099ce08276,0x0380e1d80e099b6,0x1d80e0380e1d80e,0x135ccc74cc07582,0x1342c135fc1359c,0x1301c070ec070ec,0x0701c0701c3b04c,0xfeb01e301c0701c,0x56bd9d6bf9c697a,0x22bd8f6038f6158,0xec531ec431ec431,0x0c7b2dc7b1ec7b1,0x1cc70ec7b06cc46,0x2c3b0bcc731c7b3,0xec3b1ecc30ec7b2,0x331c3b1ec3b1]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c90 : R 90 6 (readPacked [0x2863da863db38c8,0xb38759de3da263c,0x876038061d8763d,0x1ec80cd61d800e1,0x1e15301c7b12c03,0x22c031ec431ec7b,0x1ec7b30c7b01c7b,0x1ec7b1ec7b01c03,0x07c3b0ec0700c7b,0x1ec130ec7b04da3,0xac2e08ccc71ec13,0x000582bad689b40,0x278262780e01806,0x7b1ec8b1ec40b96,0x1f06c1303c7b30c,0x0f1ec7b07c5304c,0x1f0415f07c1b04c,0x2f14c1304c1c52c,0x1325c131ec1304c,0x3e3d929aec1304c,0x3e3d8a60f8f6298,0x7e1d8760f8f64b8,0xf0a78f63d8f63d9,0xf63d8f60f8263d8,0x261d83e098f63d8,0x0e3d80e6780ed18,0x71cd98e638763d8,0xcc7853c7854c7b6,0xec780c0ef56c7b5,0x1c3b0ec3b00c3b0,0x31ec3b01c2b0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c96 : R 96 6 (readPacked [0xaa6be296d1ac096,0x80603856020682d,0x1433588e0380e09,0x01c270bc7b25c7b,0x06c0703c7855c7b,0x01c4b01c7b1ec13,0x0415b04c1b01c0f,0x01c0701c0701cab,0x01c0722c070bc7b,0xce2fb01c0701c8b,0x7982691876c980e,0x0f8201d82049820,0x0380e038760380e,0x1310c7850c78cd6,0x0f07c5304c7b22c,0xb71ec7b07c1b04c,0x1f06c1303c1f041,0x130bc1304c1c58c,0x1307c5328c1f28c,0x1304c5304c131ec,0x863d8a65b8f1b8c,0xf63d96e5b8f6258,0xf6078f63d96e3d8,0x765198e1d8f65b8,0x8e3d81e63b46638,0x6e1d8f0a7876639,0x763d81e1d85e3d9,0xed9cd76638763d8,0xec7b50c7b1ec7b1,0x0c7b00c830ec3b1,0x3c7b00c4304c031,0xec7b1ec7b01c030,0x4c3b0ec0300c7b1,0x1c3b00c0301da30,0xc7b1ec071ec073]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c102 : R 102 6 (readPacked [0x96e3d98e5b989ae,0x98e6398e638f663,0x826638f63d98e63,0x9463d80e6380e63,0x906638064198e1d,0x806638f65b98e01,0x98e0398e0399e3d,0x0ec3b0e2bd8061d,0x07c3b0ec3b0ec3b,0x01c3b1ec0768c13,0x0ec2f0ec3b01c3b,0x00c0f0ec0310c07,0x1ec030ec7b2dc07,0x1d8761c5cb00c3b,0x0f8761d8761d876,0x038761d80ed1826,0x1d8f63d87603876,0x1d8062180e1d85e,0x1d8f65b80e0181e,0x40cd6018763d806,0x7b2dcb71ecb71ec,0x7b2dc7b03c7b1ec,0xa331c3b1ec7b2dc,0x7b31da331c170ec,0x2f1e1530ecc731c,0x7b2dc3b1ec170ec,0x819acc70ec7b0ec,0xf65b8f6218f6218,0xf65b8f6078f63d8,0x0e638763d8f65b8,0xf6622d63d82e623,0x5e3c2ae1d98e638,0xf65b8763d82e1d8,0x81cd98e1d8f61d8,0xacc75dcc768cc75,0x003f3ccc417cc75,0xec7b1ec031ec030,0x30ac030ac7b1]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c108 : R 108 6 (readPacked [0xad6882c6d1ac078,0x8060188e019e031,0x0bc7b67c78cd603,0x04c171ec4301c27,0x03c7b1ec1312c07,0x04c0767c0703c07,0x01c0f01c0f0416f,0x04c9701c2701c07,0x01c4b01c071ec07,0xb3806cf821aec07,0x038060380603800,0x0180e0780e0180e,0x078f66380e0997e,0x0380e0396e0180e,0x0380e0180e7980e,0x0380e0380e7980e,0xc72235d80e0380e,0xc73116b00cc704c,0xc731c0331cc701c,0xc700cc71ec7b04c,0xc731cbf01c0709c,0xc701c4b00cc720c,0x5b58cc701c4b31c,0xe311c045b18f311,0x26258a63d97e3c6,0x96038f6418f6218,0x1e0381e3d8f6098,0x20b982603b3e038,0x0e0380e0780e078,0xf6038260384e258,0x0e4580e03896458,0xec431034980e038,0xdcb71ec5312c7b1,0xecb71ec7b1ec7b2,0x1c3b1ec4b1ec431,0x1c0f0eca31ecc73,0xec7b2fc3b31cc73,0xec785dc3b0bc7b0,0xcc70ec7b0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c114 : R 114 6 (readPacked [0x806098009f8019a,0x806018060380e01,0x826618060780607,0x806078064180641,0x81e0980e7980607,0x81e0181e0180601,0x8060781e0181e01,0x44cc763cc767231,0x3ccc426cc43dcc7,0x04c071ec0300043,0x00c3b00c7b01c7b,0x68c0301c1f21c07,0x09916038761d941,0x63826179061d876,0x5b80e1380e03826,0x0380e4580e07876,0x0380e1d80e082be,0x0381e0385e0380e,0x3b00c3b00c80c86,0x8301c1f00c8300c,0xa300c0300c4300c,0x0310c1701c8b07c,0x3b07c0303c0309c,0x0300c0300c8300c,0x3b00c8300c0f00c,0x26b998ed180eb04,0x267982043826b58,0x0e0180e1d80e1d8,0x0e0380e01876018,0x8d603c60180e038,0x10133c0675ad136,0x30ac0300c7b0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c120 : R 120 6 (readPacked [0x0d6b5a5ed1ac078,0x8063d8560200822,0x01cc731cb4cd63d,0x01c8b31cc704c8b,0x22c0704cc704c4b,0x31c8304c4b06c07,0x01c4b01c0f31cb7,0x01cc701c132ac07,0x03c070bc0701c07,0x0980e1d87154c07,0x083160980e1d876,0x03826178a60380e,0x0380e1780e03876,0x0381e1d96e0381e,0x0381e0385e03896,0x3b04c070ec38c86,0x070418f04c070ec,0x0704c2f01c2f01c,0x0701c0712c070ec,0x7301c0f04c2f14c,0x4b01c0f0ec2f2dc,0x3301c0f01c2f01c,0xf62983e098307c7,0xf64b83e039060f8,0xf63c3663d8f60f8,0x263d8f0c98f63d8,0xf63d8f63d8f60f8,0x08cd8261d83e098,0x0e3d80e3d988cb8,0x53718f61d8f63d8,0x4c4b14c7b14c070,0x6c0703c7b1e19f0,0x1c4b01c7b1ec130,0x4c3b04c1b01c0f0,0x5c0701c07011a30,0xbc4b1ec0704c4b2,0x1c4b01c0701c070,0xc070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c126 : R 126 6 (readPacked [0x3263c34e3db390e,0x9e07e2063c2663c,0x8761d806098063d,0x85e1d8f61580e1d,0x581058761d80e1d,0x3c06c411345819b,0x01c0704c030ac07,0x298f64b80e406e3,0x078f0d58f609896,0x038f63d8260d80e,0x098360381e03896,0x0380e023760835e,0x3d80e098964b80e,0x0380e0380e17896,0x07581f580e03896,0x1042c104e19468c,0x0700c133cc1012c,0x070ec0704c0701c,0x6301c0701c0704c,0xf0c98f6a58f6ce4,0xf6ce21ea78f6998,0x76078261d8761d8,0x760183e1d876018,0x50b587601876138,0xec076704c44d7c6,0x30ec1f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c132 : R 132 6 (readPacked [0xaaebfb40cdac078,0x8060180e03b3ed1,0x1e19f1ed9c5a601,0x50cf71ed171ed43,0x07c030ec071ecff,0xd1b3eb034b0ec03,0xc78088b80e8b808,0x018060380e7f80e,0x01806018060f806,0x9f1ed8f04d9c826,0xff04cf704d1704d,0x030ec1301c0704c,0x0700c0700c0701c,0x8eb043b01c070ec,0x088d80e9980ed19,0x761d80ecf80ed18,0x060180e0f806018,0x060180601806018,0x5d7f68d603c6018,0x1c2300d9f67da35,0x31ec030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c138 : R 138 6 (readPacked [0x34e3da963db3904,0x9e08fa8e3da263c,0x806038061d8763d,0x806118061d8761d,0x31d607d61d8763d,0x3112331d7f31da3,0x01c0765cf331da3,0x1ec7b1ec7b01c7b,0x7fc2308c071ec7b,0xb1ac6bc2cecfb38,0x018f61d806019e6,0x8f6cf8f6ce39b7e,0xac6b18f6bd8f0ab,0x8761d876018f6cf,0x8763d8760184601,0x01cf366cfc7863d,0x01cf301d6f01cf3,0x00c006fc0701d63,0x00c0300c0300c03,0xd98f6a032300c03,0xa38f6bd8f6cf8f0,0x1d876038f6ce24e,0x18760183e01876]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c144 : R 144 6 (readPacked [0xa460236e1db20e6,0x9e603b3e0225603,0x876018060183e03,0x806018060180601,0x58d78561736712d,0x00c1301c233c07b,0xc64130fc0300c07,0xbd826cf8f0bb826,0x1d826cf8269b826,0x0380e0187603806,0x038760980603806,0x045ed9f6320980e,0x0758c0758c075ec,0x0701c0300c0758c,0x0300c0300c0300c,0x18fac0300c0300c,0xc603af6022fe63b,0xf6039e603ac603a,0x060187603806018,0x060180601806018,0xecc460cc7632318,0xccc428cc44bcc75,0xec071ec7b0ed9f3,0x1c0301c3b01c7b1,0xc0700c1c70c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c150 : R 150 1 (readPacked [0x0feafaf0c5b3878,0x806038f601ac678,0x611]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe Layer4.safe c0) (appendSafe (chunkSafe Layer4.safe c6) (chunkSafe Layer4.safe c12))) (appendSafe (chunkSafe Layer4.safe c18) (appendSafe (chunkSafe Layer4.safe c24) (chunkSafe Layer4.safe c30)))) (appendSafe (appendSafe (chunkSafe Layer4.safe c36) (appendSafe (chunkSafe Layer4.safe c42) (chunkSafe Layer4.safe c48))) (appendSafe (appendSafe (chunkSafe Layer4.safe c54) (chunkSafe Layer4.safe c60)) (appendSafe (chunkSafe Layer4.safe c66) (chunkSafe Layer4.safe c72))))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer4.safe c78) (appendSafe (chunkSafe Layer4.safe c84) (chunkSafe Layer4.safe c90))) (appendSafe (chunkSafe Layer4.safe c96) (appendSafe (chunkSafe Layer4.safe c102) (chunkSafe Layer4.safe c108)))) (appendSafe (appendSafe (chunkSafe Layer4.safe c114) (appendSafe (chunkSafe Layer4.safe c120) (chunkSafe Layer4.safe c126))) (appendSafe (appendSafe (chunkSafe Layer4.safe c132) (chunkSafe Layer4.safe c138)) (appendSafe (chunkSafe Layer4.safe c144) (chunkSafe Layer4.safe c150))))))
end Layer3
end Step129687Sens.B8
namespace Step129687Sens.B8
open Step129687Sens Step129687Sens.SixInputPrefix Step129687Sens.SixInputCompact Step129687Sens.MorningSuffix
namespace Layer2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book2 page2 page3 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0x006b5ace27a8a26,0xa8ea3a8647aae46,0x89e3d8b62786e47,0x8f63d80e2389e07,0x8f63d81e2780e05,0x81e0b8092780e03,0x80e0380e0381803,0x80e3d80e0385627,0x80e4180e0389e41,0x51c8f3f39980e03,0x44cdb3fd6b5ac8f,0x20ccb0acff3fcdb,0x03c8323c2332c23,0x08c8f03c0b32ccb,0x03c0f32ccb08c0f,0x0301308c170306b,0x03c0f03c2002c23,0xb5ad627a89f4c0f,0xa3a5647aae4601e,0x0789e3d8b6479fe,0x0789e038163d8f6,0x024a60380e3d8f6,0x0380e0602e0782e,0x0380e1589e0380e,0x0380e2780e278f6,0x01ae60380e2780e,0x8f23d4708c8f232,0x9b08c8f32ce308c,0x83231c332d6b32c,0x8308c8f2600f03c,0x8f03c833203332c,0xcb08c8f03c1708c,0xbb03c8f03c1732c,0x3b03d6b08c8f031,0x17030430803708c,0x4f23cff03c0f03c,0x7f08c8f3602f03c,0x5b2304732ccf03c,0x1303c8f35cff03c,0x1303c8f03cd703c,0x3001930c66e303c,0x4e41876339065b9,0x360b8763382e2a0,0x7633828e5906419,0x2e0b8581f8701d8,0x2e2b930158b67f8,0x2e4b82e0f906458,0xa3d582e0f82e338,0xfccf5accf3fd6b5,0xecff3fccf44ccf3,0x1c031fc0720ccb0,0x0c7f02ccb320530,0x0c7f00c0b32c030,0x3c0300c0300c7f0,0x5c0304c001bc041,0x0c0300c0300c001,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 6 (readPacked [0x06665ad665ad21c,0x82ea3a8e65aae64,0x95e3d81e278f607,0x8f63c46e3d8f63d,0x80e3d8f63d80e3d,0x81e038f1198f63d,0x8061580e3d8982d,0x8f63d8063f80607,0x8f6658063d99025,0x5ad0720d4509601,0x35d1335cff35cff,0x1fc8303ccb3fcff,0x1fc0f0accb04c07,0x3204b32c0f23c07,0x01c0b32ccb03c07,0x8ec0720c0701c2f,0x01c130305f03c04,0x01c070106301c0b,0xb5a0e41a89eac07,0x6ba266a05e6b9fe,0x4191e079967f9fe,0x65826640a66581e,0x6581e4180e65856,0x038160390603996,0x060ce0780e03816,0x0580e0b80e038a6,0x17513d580e0380e,0x3b44cff3fd6b42c,0x2323c3b51c3b51c,0x4f03c0c04c0703c,0x0708c0f03c17010,0x0f03c0f05c3b01c,0x1301c1701c0701c,0x7f01c1708c2b03c,0xfb01c1301c0b01c,0xfe7f856b5a8ea27,0x500f8567f856899,0x00040ce03806098,0x2601846018002b8,0x560381e01806018,0x260180601806098,0x261187601826018,0xbe01826018fe018,0x8d6909601826098,0x8d4708d540d03f0,0x3c0f03c83080230,0x3c0f01058052470,0x0c0f03c2303c070,0x3c0f03c1701c0f2,0x0c0f01c1703c070,0x005c1cc0f00c130,0x1c0304c0303c0f0,0xc0f03c630]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 6 (readPacked [0x9feb5a0ea3a89ea,0x9fe099fe09a2609,0x81e038a60380609,0x80607806018063f,0x80e038060580601,0x806018160580601,0x81e4780e0b80605,0x806058063f80609,0x10d6b5a3fd80605,0x06c0f51c0f55c0c,0x00c0727c0732c0c,0x00c0701c031ec07,0x01c0b01c0701c07,0x1ec0f01c0f13c03,0x18c0700c0301c07,0x00c0701c0301c04,0x01c0705c0701c4f,0x23ad68589ea2823,0xa3a8e8791e7b918,0x2780e2781e3d91e,0x0789e038f63d81e,0x0780e0380e3d8f6,0x0380e0380e060e6,0x2b80e0581e2791e,0x0580e058f6278fe,0x6180e0580e2780e,0xd41d07b59cd3514,0x1b3fcd74fcd756c,0x0b02ccb2bccb230,0x0702ccb32c7f01c,0x8301ccb32c0f13c,0x0f32c071fc7f01c,0x8301c0702c7f01c,0x0703c1701c2b01c,0x0701c041fc0732c,0xde6ba8a44c0701c,0x566dab0421166da,0x46098201003e6da,0x1e0784627996598,0x2e07906478e6641,0x96078464781e118,0x263f81e079063f9,0x1e4781e11996118,0x1e078464781e058,0x1e0781848136119,0x6d6b34d28f06078,0x4d2b34cfb34d2f3,0xfc430bc2b53d0f3,0x1c0f08c0f20c071,0x3c8301c1301c830,0x1c0720c0710c230,0x8c0f20c0702c070,0x1c0701c8301c430,0x301c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c18 : R 18 6 (readPacked [0x1466dad66bad208,0xad66da566daae70,0x81e3d95e07906b5,0x8460b81e278f657,0x91e3d81e1191e07,0x8460981e4781e41,0x81e0581e0784665,0x8861191e0784647,0xf060781e0781e3d,0x34d0335d6b3413c,0x51cff34d1f34d4b,0x03c0f03c8301c2b,0x01c071fc0f05c13,0x08c0f03c8301c0b,0x02c0720c0701c07,0x01c2303c0f20c07,0x01c07010a701c07,0x559c6b59a6b4823,0x7f9ae959aeb19a8,0x3f81e578f62dad6,0x07906038163d8f6,0x4180e4180e3d8f6,0x0390607996038fe,0x038560380e03816,0x5780e3d80e0782e,0xd580e0380e03808,0x2b40c3b51c3b513,0x6b43c6b3ad433ed,0x4303c4320c4326c,0x2303c2320c0f21c,0x2320c0f050b308c,0x0f10c2308c3b03c,0x0f0ac0f02c1303c,0x3b03c0c2dc0f10c,0x86b382ea284b03c,0x7695876b01705e1,0x464784647876a38,0x8e0781e0b80e598,0x460781e0b80e041,0x1e038160580e038,0x0e0b80e0380e078,0x086580e1180e098,0x16038160382e038,0x8cd70ec95ae6038,0x3cd308cd7350830,0x90db39cdb39ce30,0x60ab03cd305c8b3,0x90e739cd308cd73,0x3c1708cd703cd33,0x3c1739ce708cd70,0x3cd33313f03cd70,0x9d4b08c3b36cab0,0x3cd735d4308ccf3,0x3cd703c1733c970,0x80bb03c4f03cd70,0x9c0f080e303d470,0x3c0f030eb030f33,0x303cd703c130]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c24 : R 24 6 (readPacked [0x9166c0ee17921b8,0x9106b9a66a1460b,0x9a66d82e1d92e0b,0xa961d9566a1ee69,0x92e0b92e1794e69,0x1de1c17e0b86e0b,0x83e0b82e698286e,0x0ec95ae60b92e0b,0x10cdb3609710cdb,0x36d6b10cdb0bc93,0x39ce308cd710cdb,0x08cd710cdb3913b,0x10cdb08cd739103,0x08cd710cdb08cd7,0x33d2b39c2310cdb,0x10c3b37cab08cd7,0x33ca708cd736d3b,0x10ccf3910f10c2f,0x08c5b08cdb08cdb,0x10cdb08c17100c3,0x4110b10cdb08c17,0x08cdb08c2b08c20,0x459b6b785e486e3,0x459b08b9aeb582e,0x0b9b66b8764b82e,0x8f876559ae979a6,0x4b82e4b85e539a0,0x0b876b382e1b82e,0x0f82e0a2208d9b6,0xe4483fd82e4b82e,0xe758ce439ce440c,0xaf32c0f05d473fc,0x7b32caf32c7b03c,0xcb32ccb01c7b32c,0x073214332ccb01c,0xcb3212f03c031fc,0x4332ccb00ccb00c,0x0049ccb03c0431c,0x9e95a8eb47ab32c,0x9e9599ea199e999,0x0e419961da8e7f9,0x160399603906658,0x0605996658063f8,0x06018063f8063f8,0xfe0181059806018,0x56018063f806018,0x11110e601806002,0x3d63030eb030f84,0x1c0b1ec0303cff0,0x3c0f01c0f05c030,0x012701c0c2bc030,0x013301c0701c070,0x1c031fc0701c170,0x1c0700c07011370,0x1c0701c0c32c030,0x301c0301c0b0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c30 : R 30 6 (readPacked [0x1fe95a06a3a89ea,0x9fe099d6099f608,0x9060382e0380e0b,0x80e018fe0182603,0x80e002560180853,0x816018160180607,0x16e018060580601,0x806058160180606,0x3c108463ad80601,0x51c0f51c0f58c0c,0x00c0700c4300c0f,0x01c0301c0051c07,0x01c0701c0700c07,0x34c0301c0b01c03,0x01ccb20c0701c0c,0x05c0301c0b01c07,0x9d9aea289b01c07,0x959b677a96a59b6,0x478462da8e7f9b6,0x6425e0799607846,0x1191e078464781e,0x47846479066581e,0x0f81e479960581e,0x078460781e47816,0x078189828e1191e,0x450960783607816,0xf335d404311f34d,0x0751cff35d3f35c,0xaf03c8301c4f32c,0xcb03c8301ccb32c,0x8320c0720c0732c,0x1732c7f32c8f03c,0x0703c0701c0b01c,0x0701c044dc0732c,0x89e0c0705c0702c,0x5609a8695a06a3a,0x0e0ba860ba1e09a,0x0e018060380e038,0x060180601806078,0x060581601806078,0x9e0181601816018,0x163f8ae01816061,0x560181601816018,0x8d2738d5b38d68f,0x5d1358d2b38d533,0xbc7b1ec3b1ecaf5,0xecaf13c7b1ec7b2,0xec3b3215f32ccb1,0x0c7b32c7b321531,0x0c7b0ec430bc7b1,0x0c7853c431ecaf1,0xccb1]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c36 : R 36 6 (readPacked [0x296ada3641a89ea,0xa26b19d647a2e46,0x8760382e3d8f647,0x89e078763d8b607,0x80e3c29e3d81e03,0x85e0382e062ae07,0x81e0380e022b603,0x89e0385e278f603,0x56cd7513fd80e03,0x56cdb3bd5b45cdb,0x08c2323d5744cdb,0x23cc854c0f08ccb,0x32c2316c9b08c0f,0x23c9b1dc0f05c23,0x03ccb13c0f23c23,0x5516308c8f03c23,0x03c3f03c1703c0c,0xa9abe8d9a6a27ab,0x899aead9ae799ae,0x0780e4199665aae,0x0780e419966595e,0x1780e2790607996,0x579964781e1d80e,0x039960381e03996,0x0385e0380e022b6,0x1b13d44f060382e,0xf758d2b16d2356d,0x0710c4316d5716c,0x6303c0710c4303c,0x0f01c2f01c07031,0x0701c2f13c4301c,0x1703c3b01c2f01c,0x2f10c2f2bc6f01c,0xc0e275b01c1701c,0xc6a99c6b39c6b59,0x8e2604e7e1aea19,0xf63d8b63d88e3d8,0x90e78f6578f63d8,0xf665996218f60b9,0xf64188617996658,0x863d8863d986218,0x8d68ff6658863d8,0x8d573816738d673,0x3c475ad6836d2b3,0x3c7b2bc7b11c7b1,0xecaf1ec7b13c7b1,0xec17322571ec7b1,0x2ccb1eccb1eccb1,0xec431ec8f10c2b3,0x0c7b10c785ac431,0xccb1]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c42 : R 42 6 (readPacked [0xace4630e46381ea,0x0506f9f64da28b7,0x8f63d9063d88e4c,0x8460b81e058f661,0x8163d8f6118b607,0x846063161182e07,0x85e2d81e07840b9,0x81e4781e3d81e07,0x59c835142581e07,0x4dc8f56c8c5d17b,0x23c7b16c8c0b0e3,0x5fc7b01c2b0bc7b,0x1ec0f05c0702c78,0x01c0b01c4f01c7b,0x01ca30318303c17,0x0bc7b01c0701c07,0x01c8301c0720c07,0x719c6b4d7301c07,0x639964d9c663996,0x719c6b39964d9c6,0x5b996719c0e3996,0x718fe5b996718fe,0x47996719c0c9996,0x719967199671996,0x3f9967199671996,0x6d8f66f99671996,0xb79ce6b8f66f9ce,0x679c8cd996699ce,0xbd8f6b59ce73996,0x27996718f627990,0xcb8f0d1996718f6,0x719ce3d9963d990,0x7f2dc832fce0693,0x7f2dce31fce359c,0x7f2dc7f2dc7f2dc,0xcf24ccc75cd337c,0xcf33ccf22ccf5bc,0x7f2dc470d16c67c,0x7f11c7f2dc470dc,0x4e71ad212ccf11c,0x8671aa670326703,0xf623888199f873a,0xf63d8f6578f6238,0xf6578f6578f6058,0x26643b6658863d8,0x96658f66435e3d8,0x262185e3c2fe219,0xf6218f6578863d8,0x9c8351425996218,0xec8f45c8c631975,0xe16b1ec8f3f0eb3,0x4c7b11c070ac2f1,0xec7b03c4f01c0f0,0x124301c0b01c0b1,0x2c0702c0c6cc0f0,0x3c070ac0701c070,0x3c0701c7b01c0f2,0x301c071]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c48 : R 48 6 (readPacked [0xa9673ab673ada12,0x9001b9fe7210e73,0x990d78066581e65,0x996019966580e65,0x806658f63d81e65,0x9965d80e0385665,0x80e27806658fe65,0x4b66580e2799665,0x89602360f1990c0,0x2dce35ace331371,0x2fc8315ce06ace3,0x2fc8315ce338c8f,0x6fcd725cd35ac83,0x34cd322cd079cd4,0x13c8c61c4f51cd3,0x13c806dc4c7bce3,0x69ad1e0cd313c83,0x6a1ee6ba2e6face,0x219301d9fe6a156,0x218860790603886,0x0381e6581e178fe,0x058865780e1580e,0x063160380e4180e,0x0380e0380e2180e,0x44ff6038160385e,0x4b34d1733d6c6fd,0x7c0fcff3408b34d,0x7f00ccb00ccb00c,0x0311c7f01ccb00c,0xc300c2b00c7f00c,0x7f02c3700c7f32c,0x031fc005c1df00c,0x0302c0300c0300c,0xce69a8a12c030cc,0xee6ba866baa0cda,0x9665958219fe6a0,0x066599607906039,0x0e079960789e039,0xfe0789e0b80e418,0x9e038166595e658,0x960381e5180e038,0x0e1780e0380e039,0x9c4f5139980e058,0xf0ef3ec5b4519f5,0x1c4310c5803c5b3,0x7c0f01c4310c0f0,0x3c2f16c0701c0c7,0x1c2f01c0710c070,0x2c432bc0702c070,0x2c070bc0713c070,0xc070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c54 : R 54 6 (readPacked [0xa40d1ace27a8a08,0x0062c08879a862d,0x8860780e218862c,0x80e063c60780e21,0x80e0785e0385e03,0x80e0380e2780e21,0x8de038160785e2d,0x89e038162185e57,0x186038160385e03,0x2318c7c1f720d45,0x23cfc3e0ff2314b,0x13c5b1ec8f01c7f,0x01c0b1e1fb1ec0f,0x13c071ec7b03c17,0x7fc0f05c0702c07,0x01c0701c0481c0c,0x13c7b01c0f13c8f,0x13c0701c0701c2f,0xb79c6b484b01c07,0x999c6939c0c99c6,0x3d95e57ad6b4206,0x3d95e3d8b63d95e,0x3d8f6578f6058f6,0x64446658864d8f6,0x659963d9963d826,0x09886158f657886,0x3d8863c416218f6,0x97321f0ff665886,0x6841d2b32d5b321,0x2320c7b03c8332d,0x2304c7b03c4f01c,0x7b1ec7b1e23f00c,0x7b1ec7b1ec7882c,0x0710c7b08c0f1ec,0x0083c2303c0084c,0x7b10c7b1ec031ec,0x1e73abe72331fec,0x96b5ad6720f6722,0x963d95e658f6579,0x966599665996659,0xf63d8066580e659,0x464799621936658,0xf65799607906658,0x06658063d81e658,0x838581e2041e658,0xa10b4ac7b56c786,0x0c4310c7b5ac7b5,0x8c4310c4310c431,0x0c4300c0089c070,0x0c2b1ec431ec430,0x3c0b10c2316c031,0xec0f10c7b2bc030,0x303c431]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c60 : R 60 6 (readPacked [0xace403eeb5a89ea,0xa0889a0641a3641,0x42e039063d90641,0x806058f63d8f63c,0x8860188e0180609,0x436018260181603,0x8f6018060180600,0x88e018060185623,0x59ce35a3ad80601,0x40ce346ce359ce3,0x1ec4f13d6b41117,0x13c7b1ec7b2bc7b,0x32ccb10c7b11c7b,0x32ccb02c4326c7b,0x1e21710c7b10ccb,0x1ec431e21f10c2b,0xb39aeb478332c43,0xb59ae979ae8d9be,0x0790621ad6839ae,0x3f8860381e4180e,0x0380e079960785e,0x0385e0791e11936,0x1181e4180e03816,0x0580e0380e03886,0xd75144d80e4180e,0xd74ecd756d6f5bc,0x8332d6b5acd75bc,0xcb01c0f20c0703c,0x0f32c0f13c0720c,0x0f13c1701c8301c,0x0720ccb11c0720c,0x8301c0720c0b0dc,0x0701c048422703c,0xab01c3301c0b01c,0xa68d9a6b3ad6a27,0xd6839a6b39a08f9,0x06659966595e65a,0x8e3f80e658063f8,0x964d8063f806018,0x062380605996479,0x060043601996018,0x160185601806018,0x3d675ad44f06018,0x3d0846d0313d1b1,0x0c4310c4313d671,0x0c0301c2300c031,0xac4710c0300c030,0x0c0300c4700c030,0x0c2b16c3700c2b0,0x0c2b00c4700c0b1,0x300c0b0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c66 : R 66 6 (readPacked [0x34e71ade71ad230,0x9f891a5671ab670,0x8b6278f65795eb5,0x8163d8f65788e3d,0x8f63d95e3d95e3d,0x9960b8864d8f63d,0x9963d9963d99117,0x8863d82e2185665,0x8863c456218f657,0x1e228826658863d,0x1e14f1e1fb1e20b,0x10c0b1e0484912b,0x00c4310c4300c03,0x10c4300c430ac27,0xa9990d79911634b,0x2b9904799097990,0x3d8f63d80e3c0b0,0x104161384e038f6,0x5c24130551b07f2,0x0300c0301c27010,0xb60240906430d2c,0xc6020fe0226e022,0x860180601886020,0xa42580601806018,0x5c8061c8070d6b5,0xec833fd4751c835,0xec8f1ec4f1e2371,0x2c0311c031ec7b1,0x7c0491c0304c030,0x0c1300c0b00c032,0x0c2b1ec0300c030,0x0c0311c7f00c7f0,0x300c0300c7f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c72 : R 72 6 (readPacked [0xad67038e71ac9fe,0xad09da5671aae71,0x95e3d95e3d89eb5,0x8f63d95e3d8f657,0x9963d88e3d89e3d,0x816219363d9963d,0x8863d8866599665,0x8f125886158f11f,0x59425996218f621,0x51c17551b872d6b,0x01c1751c1751c17,0x01c0300c0f01233,0x00c0b00c0300c07,0x00c0b03c8f01c83,0x00c0b00c0b00caf,0x0023b00c0f00c0b,0x02c0302c0302c03,0xb282300c0b02c03,0x9f9a6ad9a0e99be,0x4dad67f9a6b59a0,0x3f8062188621886,0x238063f80e65806,0x578061580601806,0x018160188e09886,0x2180621806018fe,0x158060180601801,0xd75941180605806,0xd74acd755cdc75c,0x9b01d6b5acd75ac,0x4301c0f20c0710c,0x0f32c0f13c0720c,0x9b03c4f05c0701c,0x0b01c2f03c8f08c,0x4308c0f20c0701c,0x0702c0701c0701c,0xb6644410ec0720c,0x3e02286022be023,0x0621886020de021,0x06018062180e018,0x060180601806018,0x6144581e0890f18,0x0c7b09c00010702,0xc7b0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c78 : R 78 1 (readPacked [0xaae263d6b5ac9f4,0xa8e279fea3a5627,0x806218862188627,0x80601806024b601,0x856018562180601,0x806018560180601,0x856238865780605,0x8560188e0181601,0x60181601]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (chunkSafe Layer3.safe c0) (appendSafe (chunkSafe Layer3.safe c6) (chunkSafe Layer3.safe c12))) (appendSafe (appendSafe (chunkSafe Layer3.safe c18) (chunkSafe Layer3.safe c24)) (appendSafe (chunkSafe Layer3.safe c30) (chunkSafe Layer3.safe c36)))) (appendSafe (appendSafe (chunkSafe Layer3.safe c42) (appendSafe (chunkSafe Layer3.safe c48) (chunkSafe Layer3.safe c54))) (appendSafe (appendSafe (chunkSafe Layer3.safe c60) (chunkSafe Layer3.safe c66)) (appendSafe (chunkSafe Layer3.safe c72) (chunkSafe Layer3.safe c78)))))
end Layer2
end Step129687Sens.B8
namespace Step129687Sens.B8
open Step129687Sens Step129687Sens.SixInputPrefix Step129687Sens.SixInputCompact Step129687Sens.MorningSuffix
namespace Layer1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book1 page1 page2 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0x9967f9a6759d12c,0x8fe65996459ae65,0x8300b8e00204641,0x04e358363f8e643,0x83614066180561a,0x030133fcfd0460d,0x1ec9b3aceb21cec,0x1b00b1911f0bc53,0x0bc5305c4406c6f,0x0512719c171ec6f,0x080370b02f0bc53,0x1ec7f05c4f05c17,0x05c1b1901f1003b,0x05c1b05c5305c77,0x7a0b8300c834823,0x25846399d66596e,0x579582982e35960,0x5785e3b82e340de,0x43958419560b966,0x3b846419504385e,0x2d82e1582e3b82e,0x0a0e83f9660b858,0x5982e3b82e0d82e,0xe731ce333ceb3a2,0x4720ceb32c8b38c,0x871d0731c04f1d0,0x5706c6b06c7f1cc,0x1b0607822c7f060,0xb6799be4f9d12cc,0x46779ae7b9c6799,0xe8479362d92e519,0x6e401364212e438,0x684813e5186e2d8,0xfcf02ccf90463b8,0xec9803cc817ce72,0xe0bb2ec932e0a72,0xecbb1bc9719c472,0xa12b19c9719c472,0xa0d32b0c32bc772,0x013b2acab2ac6b2,0x00db2ec431b0af1,0xac4319c43190bf1,0x32]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 6 (readPacked [0x9b05b9f0639d12c,0x920099903198e4f,0x196499264d88851,0x1ae358d63819e3a,0x856238564985054,0x30cf02c0b504635,0x2e1233fcfc19ce3,0x2e0e31bc971ec9b,0x1bc971ec9b1bc97,0x2b12f2ec6f1ec9b,0x2cc732b0ff2cc77,0x12c2b2bcaf2c0eb,0x1ec9b12c2b1ec9b,0x2bc4b1bc48390ef,0x6f9f67d9fe744b3,0x7b9fe680d66793e,0x7d926239364b930,0x158d6358e0818e8,0x1588e141e083936,0xb838cb8423d58d6,0x6c1ccb823cb82ec,0x0b17c8f0f018050,0x5f17c8f17c8f17c,0x5f05ca44cc5f17c,0xa717ca717ca444c,0x3b17c170ec1f29c,0x3b1710f0ec5f23c,0xc8787ab29c3b17c,0xc8498c85f8c86e1,0xbe218c80e0e83d8,0xbe2e21e2f80e0b8,0x0601826018162f8,0x06058088b8061f8,0x06018008d806098,0x060f87e2f806018,0xf6018061f806018,0xb094300cf2b0fcf,0xb02b2b0432b0832,0x3c6701ca444c040,0x9c0f10c6f29c070,0x1c6701c6701c0f2,0x2c2b01c6729c3f0,0xdc0f19c0701c670,0x2c0701c07011144,0xc0709c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 2 (readPacked [0x136541a074201ea,0x0665407e5410e54,0x94e5394e539181a,0x8c60394e018c601,0x8ce018c6018061f,0x87e018165391e53,0x8008d8065380601,0x8060f8060180601,0x360ec413c180605,0x0e07c22c4027c40,0x0ec3b0ec4000c40,0x00c044dc0300c3b,0x0fc3b00c0300c03,0x00c030fc0300c1f,0x07c8f15c0302c03,0x07c030fc0302c3b,0xc0302c03]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (chunkSafe Layer2.safe c0) (appendSafe (chunkSafe Layer2.safe c6) (chunkSafe Layer2.safe c12)))
end Layer1
end Step129687Sens.B8
namespace Step129687Sens.B8
open Step129687Sens Step129687Sens.SixInputPrefix Step129687Sens.SixInputCompact Step129687Sens.MorningSuffix
namespace Layer0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book0 page0 page1 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 1 (readPacked [0x0200a0300e0412c,0x830020000401e10,0x05e0b80e0f83013,0x806058160606608,0x806038001406e0f,0x605]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (chunkSafe Layer1.safe c0)
end Layer0
theorem final : ¬Possible full target (MorningSuffix.rootState 8 3) := Layer0.safe 0 _ (by decide +kernel)
end Step129687Sens.B8
namespace Step129687Sens.B9
open Step129687Sens Step129687Sens.SixInputPrefix Step129687Sens.SixInputCompact Step129687Sens.MorningSuffix
def book0 : Codebook := ⟨[], #[0x6f,0xcf,0x555140,0x1650430,0x1755140,0x1b7d650,0x1e3861c,0x1e71840]⟩
def words0 : Array Nat := #[]
def page0 := pageBank words0 11 1 7 #[0x7e]
def book1 : Codebook := ⟨[], #[0xf,0x17,0x1b,0x1f,0x27,0x2b,0x2f,0x33,0x47,0x4b,0x4f,0x53,0x57,0x5b,0x6f,0x7b,0x87,0x8b,0x8f,0x93,0x97,0x9b,0xa3,0xa5,0xad,0xb3,0xc3,0xc5,0xc7,0xcb,0xcf,0xd3,0xdb,0x107,0x10b,0x113,0x11b,0x123,0x125,0x12b,0x133,0x145,0x183,0x18b,0x193,0x1a3,0x555140,0x1650430,0x171c530,0x1755140,0x1b7d650,0x1e3861c,0x1e71840]⟩
def words1 : Array Nat := #[0xf0f0f0f0f0f0f0f,0x3333333333333333,0x8888888888888888,0xa0a0a0a0a0a0a0a0,0xaa00aa00aa00aa00,0xaaaa0000aaaa0000,0xc0c0c0c0c0c0c0c0,0xcc00cc00cc00cc00,0xcccc0000cccc0000,0xeeeeeeeeeeeeeeee,0xf000f000f000f000,0xf0f00000f0f00000,0xfafafafafafafafa,0xff000000ff000000,0xffaaffaaffaaffaa,0xffccffccffccffcc,0xfff0fff0fff0fff0,0xffffaaaaffffaaaa,0xffffccccffffcccc,0xffffff00ffffff00]
def page1 := pageBank words1 10 21 13 #[(readPacked [0x7e1bf09d44fa17d,0xc87e3bf19f8afc4,0xafcc7e5bf29f92f,0x7bf39f9]),0x147e9bf49fa2fd07e]
def book2 : Codebook := ⟨[], #[0x7,0xb,0xf,0x13,0x17,0x1b,0x1d,0x1f,0x23,0x25,0x27,0x2b,0x2d,0x2f,0x33,0x3b,0x43,0x45,0x47,0x4b,0x4d,0x4f,0x53,0x55,0x57,0x59,0x5b,0x5d,0x63,0x65,0x67,0x6f,0x73,0x83,0x87,0x8b,0x8f,0x93,0x97,0x9b,0xa3,0xa5,0xa7,0xa9,0xab,0xad,0xb3,0xb9,0xc3,0xc7,0xc9,0xcb,0xcd,0xd1,0xd3,0xd9,0xe3,0x103,0x107,0x10b,0x113,0x123,0x129,0x143,0x149,0x151,0x183,0x189,0x191,0x1a1,0x203,0x31c530,0x31c630,0x31c650,0x555140,0x555150,0x555840,0x650430,0x1650430,0x1650534,0x165061c,0x1650638,0x1654534,0x1655140,0x1671840,0x171c530,0x171c534,0x171c630,0x171c638,0x171d240,0x175451c,0x1754530,0x1754534,0x1755140,0x1755150,0x1755840,0x1b7d650,0x1b7d654,0x1b7d71c,0x1e3861c,0x1e39240,0x1e55140,0x1e71140,0x1e71240,0x1e71840,0x1e71850,0x1e71a40,0x1e75840]⟩
def words2 : Array Nat := #[0xf000f000f000f,0x33003300330033,0x55005500550055,0x505050505050505,0xf0f0f0f0f0f0f0f,0xf0fffff0f0fffff,0x1111111111111111,0x2222222222222222,0x3030303030303030,0x3300330033003300,0x3333000033330000,0x3333333333333333,0x3333ffff3333ffff,0x3f3f3f3f3f3f3f3f,0x8080808080808080,0x8888000088880000,0x8888888888888888,0xa0a0a0a0a0a0a0a0,0xaa00aa00aa00aa00,0xaa88aa88aa88aa88,0xaaaa0000aaaa0000,0xaaaa8888aaaa8888,0xbbbbbbbbbbbbbbbb,0xc0c00000c0c00000,0xc0c0c0c0c0c0c0c0,0xcc000000cc000000,0xcc00cc00cc00cc00,0xcc88cc88cc88cc88,0xcccc0000cccc0000,0xcccc8888cccc8888,0xcccccc00cccccc00,0xcfcfcfcfcfcfcfcf,0xeeee0000eeee0000,0xeeeeaaaaeeeeaaaa,0xeeeecccceeeecccc,0xeeeeeeeeeeeeeeee,0xf000f000f000f000,0xf0a0f0a0f0a0f0a0,0xf0f00000f0f00000,0xfafa0000fafa0000,0xfafafafafafafafa,0xff000000ff000000,0xff00cc00ff00cc00,0xff33ff33ff33ff33,0xff88ff88ff88ff88,0xffa0ffa0ffa0ffa0,0xffaa0000ffaa0000,0xffaaaaaaffaaaaaa,0xffaaff00ffaaff00,0xffaaffaaffaaffaa,0xffc0ffc0ffc0ffc0,0xffcc0000ffcc0000,0xffccccccffcccccc,0xffccff00ffccff00,0xffccffccffccffcc,0xfff00000fff00000,0xfff0ff00fff0ff00,0xfff0fff0fff0fff0,0xffff3333ffff3333,0xffff8888ffff8888,0xffffaaaaffffaaaa,0xffffc0c0ffffc0c0,0xffffccccffffcccc,0xffffff00ffffff00,0xffffffccffffffcc]
def page2 := pageBank words2 9 171 23 #[(readPacked [0x09f5b813e80017d,0xe80037d6406fa00,0x40ada4415f40023,0x5b4e82be99056d2,0xb2057d4e0ada941,0xcfafc15f5b82be]),(readPacked [0x21d46043e80077d,0xe80097d1812ea30,0x816fa3029d46053,0x1f4005be8c0b751,0x920c7d2218ea443,0x18ea4c31f49063a,0x26]),(readPacked [0x31f4a863a950c7d,0xe990c752e18ea5c,0xa18fa6c31d4d863,0x1f52063e9d0c753,0xa90c7d4e18fa943,0x18fab031f55063e,0x64]),(readPacked [0x31f5d063eb70c7d,0xebf0c7d7a18faec,0xa18ea9031d60063,0x1d54863aa70c754,0xb20c755818eaa83,0x18eae831d5b863a,0x76]),(readPacked [0x31d5f863abd0c75,0xe800d7d3a1afb00,0xa20fc003df80073,0x5f8a88bd00107e3,0x25117e3a22ec744,0x22fca845f9388bf,0x5a]),(readPacked [0x45f9b88bf32117e,0xf3f117e7822fce8,0x222f49045ea008b,0x9b8e893f32117a5,0x3f127e6e24fc944,0x26fc744df99093d,0x7e]),(readPacked [0x51f9b8a3f32135e,0xf2a157e3a2afc00,0x42af4fc55f9b8ab,0x9e9f8b3f00167e6,0x00187e7e2cf4005,0x32ecc865f8e8cbb,0x6e]),(readPacked [0x6df8e8dbf1d1a7e,0xf321c7e6e36bcfc,0x83afc8875f800e3,0x5f948ebf251d7e4,0x361d7e643afca87,0x3a7ce875f9b8ebf,0x7e]),(readPacked [0x75d9b8ebb401d3e,0xf001e76003cfcfc,0x042fc0081f400fb,0x5fa0123f00237e0,0x37255e644abcfc9,0x4efc0099b991337,0x64]),(readPacked [0xa1f9f939f37277e,0xf3f2b7e7e54fc00,0x45efc00b9f8016b,0x5f80183f002f7e6,0x3f327e6e64fc00c,0x68fc00cdfa0193f,0x6e]),(readPacked [0xd9f801abf00347e,0xf40377e7a6efc00,0x078fc00e5f801c3,0x1d8020bf003e7e0,0xdc9])]
def book3 : Codebook := ⟨[], #[0x7,0xb,0xd,0xf,0x13,0x15,0x17,0x1b,0x1d,0x23,0x25,0x27,0x29,0x2b,0x2d,0x2f,0x33,0x39,0x3b,0x43,0x45,0x47,0x49,0x4b,0x4d,0x4f,0x51,0x53,0x57,0x59,0x5d,0x63,0x65,0x67,0x69,0x6b,0x6d,0x79,0x83,0x85,0x87,0x89,0x8b,0x91,0x93,0x95,0x99,0xa1,0xa3,0xa5,0xa9,0xb1,0xc1,0xc3,0xc5,0xc9,0xd1,0x103,0x109,0x111,0x141,0x181,0x31c650,0x31d650,0x555140,0x555150,0x555840,0x555940,0x655140,0x1650430,0x1650534,0x165061c,0x1650638,0x165451c,0x1654534,0x165461c,0x1654638,0x1655140,0x171c530,0x171c534,0x171c538,0x171c630,0x171c638,0x171d240,0x175451c,0x1754530,0x1754534,0x1755140,0x1755150,0x1755840,0x1755940,0x1871650,0x1b7d650,0x1b7d654,0x1b7d71c,0x1b7d754,0x1e3061c,0x1e3851c,0x1e3861c,0x1e39240,0x1e55140,0x1e55150,0x1e55940,0x1e7061c,0x1e71140,0x1e71240,0x1e71840,0x1e71850,0x1e75840,0x1e75854,0x1e75940]⟩
def words3 : Array Nat := #[0xcccc0000cccc,0xf000f000f000f,0xf00ff000f00ff,0xfffff000fffff,0x33000000330000,0x33003300330033,0x3300ff003300ff,0x33333300333333,0x33ffff0033ffff,0x3f003f003f003f,0x55005500550055,0x5500ff005500ff,0x55555500555555,0x55ffff0055ffff,0x5f005f005f005f,0x77007700770077,0x505050505050505,0x505ffff0505ffff,0xf0f0f0f0f0f0f0f,0xf0fffff0f0fffff,0x1111111111111111,0x1111333311113333,0x1111555511115555,0x1111ffff1111ffff,0x2222000022220000,0x2222222222222222,0x2222aaaa2222aaaa,0x3030303030303030,0x3030f0f03030f0f0,0x3232323232323232,0x3300330033003300,0x3300ff003300ff00,0x3322332233223322,0x3330333033303330,0x3333000033330000,0x3333330033333300,0x3333333333333333,0x333333ff333333ff,0x3333777733337777,0x3333ffff3333ffff,0x3377337733773377,0x3f3f00003f3f0000,0x3f3f3f3f3f3f3f3f,0x3f3fffff3f3fffff,0x8080808080808080,0x8888000088880000,0x8888888888888888,0x8f8f8f8f8f8f8f8f,0xa0a0a0a0a0a0a0a0,0xaa00aa00aa00aa00,0xaa22aa22aa22aa22,0xaa88aa88aa88aa88,0xaaaa0000aaaa0000,0xaaaa2222aaaa2222,0xaaaa8888aaaa8888,0xaabbaabbaabbaabb,0xbb33bb33bb33bb33,0xbbaabbaabbaabbaa,0xbbbb0000bbbb0000,0xbbbb3333bbbb3333,0xbbbbaaaabbbbaaaa,0xbbbbbbbbbbbbbbbb,0xbbbbffffbbbbffff,0xc0c00000c0c00000,0xc0c0c0c0c0c0c0c0,0xcc000000cc000000,0xcc00cc00cc00cc00,0xcc88cc88cc88cc88,0xcccc0000cccc0000,0xcccc8888cccc8888,0xcccccc00cccccc00,0xcccfcccfcccfcccf,0xccddccddccddccdd,0xcdcdcdcdcdcdcdcd,0xcfcf0000cfcf0000,0xcfcf0f0fcfcf0f0f,0xcfcfcfcfcfcfcfcf,0xeeee0000eeee0000,0xeeeeaaaaeeeeaaaa,0xeeeecccceeeecccc,0xeeeeeeeeeeeeeeee,0xf000f000f000f000,0xf030f030f030f030,0xf0a0f0a0f0a0f0a0,0xf0f00000f0f00000,0xf0f03030f0f03030,0xf0f5f0f5f0f5f0f5,0xf333f333f333f333,0xf3f33333f3f33333,0xfafa0000fafa0000,0xfafafafafafafafa,0xff000000ff000000,0xff003300ff003300,0xff00cc00ff00cc00,0xff22ff22ff22ff22,0xff30ff30ff30ff30,0xff330000ff330000,0xff333333ff333333,0xff33ff00ff33ff00,0xff33ff33ff33ff33,0xff33ffffff33ffff,0xff80ff80ff80ff80,0xff880000ff880000,0xff888888ff888888,0xff88ff88ff88ff88,0xffa0ffa0ffa0ffa0,0xffaa0000ffaa0000,0xffaaaaaaffaaaaaa,0xffaacc88ffaacc88,0xffaaeeaaffaaeeaa,0xffaaff00ffaaff00,0xffaaff88ffaaff88,0xffaaffaaffaaffaa,0xffc0ffc0ffc0ffc0,0xffcc0000ffcc0000,0xffccaa88ffccaa88,0xffccccccffcccccc,0xffccff00ffccff00,0xffccff88ffccff88,0xffccffccffccffcc,0xffeeff00ffeeff00,0xffeeffaaffeeffaa,0xfff00000fff00000,0xfff0ff00fff0ff00,0xfff0fff0fff0fff0,0xffff0033ffff0033,0xffff0055ffff0055,0xffff2222ffff2222,0xffff3030ffff3030,0xffff3333ffff3333,0xffff8888ffff8888,0xffffaaaaffffaaaa,0xffffc0c0ffffc0c0,0xffffcc88ffffcc88,0xffffccccffffcccc,0xffffff00ffffff00,0xffffff33ffffff33,0xffffffccffffffcc]
def page3 := pageBank words3 8 516 32 #[(readPacked [0x02f027d00280175,0x00037d0045027d0,0x0057d0000047d00,0x067d002f067d000,0x67d0034067d0031,0x750038067d00350,0x50045067d004106,0x004506757845067,0x52065d]),(readPacked [0x071067d0055067d,0x7e067d0073067d0,0x8067d0084067d00,0x06750064065d008,0x77d0045077d0051,0x7d0000087d00000,0xd0000097d007809,0x002f0b7d00000a7,0x712f0b79]),(readPacked [0x0310b79002f0b79,0x410b7d00350b790,0x50b7d00440b7d00,0x0b7d00450b7d714,0xb6d00520b5d0049,0x7d00550b7d00540,0xd87710b7d006b0b,0x007f0b7d00780b7,0x870b7d]),(readPacked [0x0570b6d00880b7d,0x000d7d00000c7d0,0x00e7d00710e7d00,0x107d00000f7d000,0x07d0069107d002f,0x7d002f117900001,0xd0000127d004511,0x452f1375002d136,0x522f136d]),(readPacked [0x12f1379552f136d,0x31136d4531136d7,0x113698731136d78,0x13650040136d713,0x3657141136d4541,0x7d5245136d78411,0xd78451375714513,0x7152134d8752136,0x7852134d]),(readPacked [0x855136d7155136d,0x69137d8755132d7,0xf147d8771137d00,0x147d0071147d002,0x5790087143d0078,0x7d0045157d002f1,0xd00781575008815,0x0045177d0000167,0x187d]),(readPacked [0x0231a7500251975,0x251a712f251a710,0x51a7545251a7531,0x1a7555251a75522,0xa755f251a755c25,0x7500251a7571251,0x582251a7580251a,0x00281b7d88251a7,0x231c75]),(readPacked [0x0451c7571251c75,0x641c7500711c7d0,0x01d7d00781c7500,0x1e7d00251e75000,0xf752f251f750000,0x7545251f7535251,0x50028207d82251f,0x002521757125217,0x71217d]),(readPacked [0x02522750000217d,0x2523750000227d0,0x52375312523752f,0x237535252375322,0x3753e2523753d25,0x7d4525233543252,0x552252375712523,0x5c2523755525233,0x63252375]),(readPacked [0x125237564252375,0x252335002523757,0xf237d0028233d82,0x237d002f2375002,0x37d0032237d0031,0x7d003d237d00352,0xd00412375003e23,0x0045233d0043237,0x52237d]),(readPacked [0x05c237d0055233d,0x64237d0063237d0,0x0237d0071237d00,0x23750082233d000,0x375007823750064,0x750087237500822,0x50000247d002524,0x452e2575002d257,0x2e2575]),(readPacked [0x52f2575352f2571,0x2f2575522f25754,0xf25755c2f257555,0x2575712f2575692,0x5757d2f2575782f,0x75822f2575002f2,0x5872f2575832f25,0x712f2579882f257,0x512f2571]),(readPacked [0x12f25715b2f2571,0x31256d453125757,0x125755231256552,0x257582312575783,0x571713125798731,0x754532257571312,0x587322575823225,0x003325757132255,0x78342575]),(readPacked [0x535257500342575,0x3525755c35257d4,0x52575783525755c,0x257187352575823,0x571713525793e35,0x750036257571352,0x500372575823625,0x003725718737257,0x87372571]),(readPacked [0x03a257d00392575,0x3b257d003a25750,0xc2575003b257500,0x2575453e2575003,0x575823e2575783e,0x75883e2575873e2,0x571412575004025,0x454325754542257,0x82432575]),(readPacked [0x843255587432575,0x442575714425757,0x525757145257d00,0x2575514525754f4,0x5755b4525755245,0x75644525755c452,0x576452575714525,0x7d4525757845257,0x452575]),(readPacked [0x845253587452535,0x472575004625758,0x2255d004e257d00,0x256d7154256d715,0x57d7155257d0054,0x7d005f257d005a2,0xd0063257d006125,0x006a257d0069257,0x716b257d]),(readPacked [0x06c257d006b257d,0x71257d006f257d0,0x1257d8771257d82,0x257d0073257d887,0x57d007b257d0076,0x75004e2575007c2,0x582512575005025,0x825225758851257,0x87522575]),(readPacked [0x852255571522555,0x542565005325757,0x525750054256571,0x257571552575645,0x575875525357855,0x750058257500562,0x5005a2575005925,0x825c2575825b257,0x875c2575]),(readPacked [0x75e2575825d2575,0x602575005f25758,0x125756461257500,0x257500622575006,0x575716425750063,0x758264257500642,0x587642575846425,0x006925758864257,0x6a2575]),(readPacked [0x06b2575716b2575,0x6f2575006c25750,0x125757871257500,0x257587712575827,0x575007225758871,0x750073257578732,0x500762575007525,0x827825750078257,0x84782575]),(readPacked [0x07b257588782575,0x7d2575007c25750,0x125750080257582,0x257500822575008,0x575008525750083,0x750089257500872,0x587822535008a25,0x786425558882253,0x3a2579]),(readPacked [0x13e2579003a2571,0x00267d713e25717,0x0277d0046277500,0x287d00002775000,0x87d452f2875002e,0x7d002f2875002f2,0xd0032287d003128,0x003f287d0035287,0x412875]),(readPacked [0x043287d0042287d,0x4528757145287d0,0x1287d004f287d78,0x287d0052287d005,0x87d005c287d005b,0x7d0071287d00652,0xd0078287d007628,0x0087283d007d287,0x88283d]),(readPacked [0x087287500782875,0x00297d0071297d0,0x52b7500002a7d00,0x2b7500712b7d004,0xd7600002c7d0078,0x7200712d7a00452,0x65c352f7a45352f,0x5c452f7652452f7,0x69452f76]),(readPacked [0x6452f7671452f76,0x452f7678452f767,0x52f3683452f367d,0x2f7e00672f7e884,0xf7e00732f7e006b,0x7271452f7a007b2,0x251452f724f452f,0x71452f725b452f7,0x4e2f7a]),(readPacked [0x1542f6a71522f5a,0x5a2f7a71552f7a7,0xb2f7a716b2f7a00,0x2f7a006c2f7a006,0xf7a00712f7a006f,0x7a87712f7a83712,0xe0000307d88712f,0x784531765245316,0x8752316e]),(readPacked [0x145317a7852314e,0x4534768771317a7,0x3347e0045347678,0x35760071347a007,0x57a875c353e7845,0x7a0069357a71453,0x200453776877135,0x0070377a0045377,0x8770377a]),(readPacked [0x771377a0071377a,0x0039750000397d8,0x5417600643e7500,0x447e71454476714,0x55e00784476006b,0x7e7154456e71524,0xe006f457e006c45,0x8871453e8771453,0x7a457e]),(readPacked [0x84f4576004d4575,0x694576005045767,0x145767871457600,0x457600724576877,0x536007845760075,0x760083453688784,0x600784676007746,0x0000487d0078477,0x71497d]),(readPacked [0x0004a7d0000497d,0x004c7d00004b7d0,0x84e3e00714d7d00,0x525e00764f7e008,0x46e8771525e0069,0x6e8771546e006b5,0xe8771553e007854,0x0000667e00695c5,0x687e]),(readPacked [0x7716b3e0000697e,0x006d7e00876c7e8,0x76e7e00876d7e00,0x707e00876f7e008,0x17e0087707e0000,0x7e0085717e00837,0xe008a717e008671,0x0000777e0000747,0x797e]),(readPacked [0x000576d0071576d,0x784e7600784d750])]
def book4 : Codebook := ⟨[], #[0x7,0xb,0xd,0xf,0x13,0x15,0x17,0x19,0x1b,0x23,0x25,0x27,0x29,0x2b,0x31,0x43,0x45,0x47,0x49,0x4b,0x4d,0x51,0x53,0x55,0x59,0x63,0x65,0x69,0x83,0x85,0x89,0x91,0x95,0xa1,0xc1,0x31d650,0x555140,0x1650430,0x165061c,0x1650630,0x171c534,0x171d240,0x171d650,0x1754538,0x1755140,0x1755150,0x1b7d650,0x1b7d71c,0x1e39650,0x1e5451c,0x1e55140,0x1e55150,0x1e71840,0x1e75854,0x1e75940]⟩
def words4 : Array Nat := #[0xcccc0000cccc,0xf000f000f000f,0xfffff000fffff,0x11005500110055,0x1100ff001100ff,0x33003300330033,0x33007700330077,0x3300ff003300ff,0x33333300333333,0x33557700335577,0x33ffff0033ffff,0x3f003f003f003f,0x55004400550044,0x55005500550055,0x55007700550077,0x5500ff005500ff,0x55115500551155,0x55337700553377,0x55555500555555,0x55ffff0055ffff,0x77007700770077,0x77777700777777,0x77ffff0077ffff,0x7f007f007f007f,0x505050505050505,0x505ffff0505ffff,0xf0affaa0f0affaa,0xf0f0f0f0f0f0f0f,0xf0fffff0f0fffff,0x1111111111111111,0x1111333311113333,0x1111555511115555,0x1111ffff1111ffff,0x2222222222222222,0x2222aaaa2222aaaa,0x3030303030303030,0x3030f0f03030f0f0,0x3232323232323232,0x3232fafa3232fafa,0x3300ff003300ff00,0x3300ffcc3300ffcc,0x3322332233223322,0x3322ffaa3322ffaa,0x3330333033303330,0x3333000033330000,0x3333330033333300,0x3333333333333333,0x333333ff333333ff,0x3333777733337777,0x3333ffff3333ffff,0x3377337733773377,0x3f3f3f3f3f3f3f3f,0x8080808080808080,0x8888888888888888,0x8888cccc8888cccc,0x888f888f888f888f,0x88dd88dd88dd88dd,0x8d8d8d8d8d8d8d8d,0x8f8f8f8f8f8f8f8f,0xa0a0a0a0a0a0a0a0,0xaa22aa22aa22aa22,0xaa22aaaaaa22aaaa,0xaa88aa88aa88aa88,0xaaaa0000aaaa0000,0xaaaa2222aaaa2222,0xaaaa8888aaaa8888,0xaabbaabbaabbaabb,0xb0b0f0f0b0b0f0f0,0xbb00ff00bb00ff00,0xbb330000bb330000,0xbb33aa00bb33aa00,0xbb33bb33bb33bb33,0xbb33ffffbb33ffff,0xbb88bb88bb88bb88,0xbbaa0000bbaa0000,0xbbaa3300bbaa3300,0xbbaabbaabbaabbaa,0xbbaaffaabbaaffaa,0xbbbb0000bbbb0000,0xbbbb3333bbbb3333,0xbbbb8888bbbb8888,0xbbbbaaaabbbbaaaa,0xbbbbbb00bbbbbb00,0xbbbbbbbbbbbbbbbb,0xc0c0c0c0c0c0c0c0,0xcc00cc00cc00cc00,0xcc00cccccc00cccc,0xcc88cc88cc88cc88,0xcccc0000cccc0000,0xcccc0044cccc0044,0xcccc8888cccc8888,0xcccccc00cccccc00,0xcccfcccfcccfcccf,0xccdd0000ccdd0000,0xccdd0055ccdd0055,0xccddccddccddccdd,0xccff0033ccff0033,0xcdcd0000cdcd0000,0xcdcd0505cdcd0505,0xcdcdcdcdcdcdcdcd,0xcf8acf8acf8acf8a,0xcfcf0f0fcfcf0f0f,0xcfcfcfcfcfcfcfcf,0xeeee0000eeee0000,0xeeee2222eeee2222,0xeeeeaaaaeeeeaaaa,0xeeeecccceeeecccc,0xeeeeeeeeeeeeeeee,0xf000f000f000f000,0xf030f030f030f030,0xf030f0f0f030f0f0,0xf0a0f0a0f0a0f0a0,0xf0f00000f0f00000,0xf0f03030f0f03030,0xf0f50055f0f50055,0xf0f5f0f5f0f5f0f5,0xf2f22222f2f22222,0xf333f333f333f333,0xf3f33333f3f33333,0xfafa0000fafa0000,0xfafa3232fafa3232,0xfafafafafafafafa,0xff000000ff000000,0xff003300ff003300,0xff00ffccff00ffcc,0xff222222ff222222,0xff22ff00ff22ff00,0xff22ff22ff22ff22,0xff22ffaaff22ffaa,0xff30ff30ff30ff30,0xff32ff32ff32ff32,0xff330000ff330000,0xff333333ff333333,0xff33aa22ff33aa22,0xff33ff00ff33ff00,0xff33ff33ff33ff33,0xff80ff80ff80ff80,0xff880000ff880000,0xff888888ff888888,0xff88ff88ff88ff88,0xffaa0000ffaa0000,0xffaa3322ffaa3322,0xffaaaaaaffaaaaaa,0xffaabbaaffaabbaa,0xffaacc88ffaacc88,0xffaaeeaaffaaeeaa,0xffaaff00ffaaff00,0xffaaff22ffaaff22,0xffaaff88ffaaff88,0xffaaffaaffaaffaa,0xffbb3333ffbb3333,0xffc0ffc0ffc0ffc0,0xffcc0000ffcc0000,0xffccaa88ffccaa88,0xffccccccffcccccc,0xffccff00ffccff00,0xffccff88ffccff88,0xffccffccffccffcc,0xffeeff00ffeeff00,0xffeeffaaffeeffaa,0xfff00000fff00000,0xfff03330fff03330,0xfff0ff00fff0ff00,0xfff0ff30fff0ff30,0xfff0fff0fff0fff0,0xffff0055ffff0055,0xffff2222ffff2222,0xffff3030ffff3030,0xffff3322ffff3322,0xffff3333ffff3333,0xffff8888ffff8888,0xffffaaaaffffaaaa,0xffffbb33ffffbb33,0xffffc0c0ffffc0c0,0xffffcc88ffffcc88,0xffffccccffffcccc,0xffffff00ffffff00,0xffffffccffffffcc]
def page4 := pageBank words4 7 511 40 #[(readPacked [0x602750096320175,0x000036037d00593,0x0057d000059047d,0x005936067500000,0xc064d00593c0675,0x00593f0675006d3,0x306750059400675,0x000058067500594,0x90675006a590675,0x000059067500965,0xb1590635]),(readPacked [0xb06750088590655,0x00005c067500005,0x10675000070066d,0x000068067500006,0x0077d00005b0775,0x005936087500000,0x9097500006a087d,0x0000000a7d00005,0xf0b7d0000360b7d,0x0000590c7500003,0xb00d7d]),(readPacked [0x20e7c0059320e7c,0x0000320e7c00963,0x60e750000350e79,0x0059360e7900593,0x60e590059360e71,0x0070360e69006d3,0x60e790071360e79,0x0000360e79008d3,0x60e7900a6360e79,0x00b0360e7900ab3,0xb1360e79]),(readPacked [0x90e790074360e69,0x00593c0e7900003,0xf0e7900b03c0e79,0x0059400e7900003,0x20e7900b0400e79,0x00b0420e7900004,0x80e750059550e75,0x006d590e5d00595,0x90e3d0070590e6d,0x00b1590e3d00b05,0x74590e6d]),(readPacked [0x90e750060590e75,0x00b0590e75009e5,0xd0e5d00005a0e7d,0x00b0700e6d00b06,0xd0e3d00b0710e3d,0x0000ab0e7d00b08,0xf0e7d0000ae0e7d,0x0000b20e7d0000a,0x40e6d00b0a60e3d,0x0000420f7900b07,0xb0420f79]),(readPacked [0x00f7d0000000f7d,0x00003610790000b,0x0107d000059107d,0x0000b0117d0000b,0x0127d000000127d,0x00003613790000b,0x0137d000059137d,0x00962f147c0000b,0x6147d00002f147c,0x009636147900003,0x361479]),(readPacked [0x0146d000058147d,0x00b096143d00007,0x015790059361575,0x000059157500004,0x0157d00006d155d,0x000000167d00000,0x0187d000036177d,0x005936197100000,0x01b7d0000361a79,0x0059351c6500000,0x96351c69]),(readPacked [0x61c496d59361c65,0x9671361c69966d3,0xc1c699e593c1c65,0xb0963c1c6996593,0x91c4d9659551c65,0x008c6d1c4d966d5,0x11c2db0966d1c4d,0x0096361d79b0967,0x61e7100b0961d3d,0x0000591f7500593,0x59362071]),(readPacked [0xc207d009e592075,0x000036217900009,0xe21750000b1213d,0x007b2d227500009,0xf226100962d2275,0x00363223716d3c2,0xd2475009e322375,0x009659247500962,0x9267500003c256d,0x000000277d00005,0x36322875]),(readPacked [0xd2a750000322975,0x00702f2a6500962,0x92a7500b12f2a75,0x0000592a7500965,0x12a7d0000702a6d,0x0000322b7d0000b,0x02b7d0000592b7d,0x0000592c7500000,0xf2d6596362f2d71,0x963c2f2d716d3c2,0x7b402f2d35]),(readPacked [0xf2d3596402f2d71,0x966d2f2d5596592,0xf2d3596702f2d65,0x968d2f2d3596712,0xf2d75008f2f2d75,0x00962f2d7500932,0xf2d55aa962f2d35,0x96522f2d7196872,0x22d3596542f2d71,0x0096322d3d00363,0x352d75]),(readPacked [0x62d350040362d71,0x006d362d7500593,0x62d750071362d35,0x0087362d75007b3,0x62d75008c362d75,0x0000362d7500963,0xc2d6d0096362d79,0x00963c2d79006d3,0xf2d7500003d2d75,0x007b402d3d00003,0x9e402d75]),(readPacked [0x12d750096402d79,0x0000422d7500004,0x82d750000422d71,0x0000502d7500004,0x42d350000512d75,0x0096552d7500aa5,0x82d7500aa562d35,0x0096592d3d00965,0xd2d5d0088592d35,0x0096702d6d00966,0x96712d3d]),(readPacked [0xf2d7d00968d2d3d,0x0000932d7d00008,0x62d3d0000962d7d,0x0096872d5d00aa9,0x12d3500006e2d75,0x0000762d7500887,0x02d7500aa7b2d35,0x0000822d7500008,0x82d750000852d75,0x0000882d7500968,0x8c2d75]),(readPacked [0x62d75009e962d75,0x00b0962d7500aa9,0x22d790000a72d35,0x0096542d7900965,0x62e7500962f2e75,0x0000962e7d00003,0xa2e350000882e75,0x0096352f710000a,0x62f757b40362f71,0x008a362f7500873,0x8d362f75]),(readPacked [0x62f750099362f75,0x004d362f7100a13,0x62f719659362f71,0x966d362f5100683,0x62f719670362f61,0x0078362f7196713,0x62f710080362f71,0x008d362f71968d3,0x62f71008f362f71,0x0096362f7100933,0xaa96362f71]),(readPacked [0x62f71ab96362f71,0xb196362f71b0963,0xc2f656d593c2f65,0xb06d3c2f65aa6d3,0xc2f719e6d3c2f45,0x00803c2f7196593,0xc2f71aa963c2f71,0x00b13d2f75b0963,0xd2f7100963d2f71,0x00993f2f7500ac3,0x963f2f71]),(readPacked [0x02f71b07b402f35,0x9659402f71004d4,0x02f71008c402f71,0xb096402f71aa964,0x12f75007b412f75,0x0096412f71007c4,0x22f71aa96412f71,0xb095422f7100954,0x22f710096422f71,0x0000462f75b0964,0x472f75]),(readPacked [0xb2f7500004a2f75,0x00004c2f7500004,0xd2f7500594d2f75,0x00594f2f3500aa4,0x12f7500aa4f2f35,0x0087522f7500005,0x42f750000532f75,0x0099542f7500875,0x92f55008d582f75,0x9670592f65966d5,0x80592f75]),(readPacked [0x92f350084592f35,0x008f592f7500875,0x92f750093592f75,0xb096592f3500965,0x92f75b196592f35,0x008d702f6d00a05,0x82f350096872f5d,0x0000692f7500b16,0xd2f55009c6a2f75,0x008c6d2f5500806,0xaa966d2f55]),(readPacked [0x02f65b0966d2f55,0xaa96702f65008d7,0x02f65b096702f65,0x0080712f75009e7,0x22f75b096712f35,0x0000752f7500967,0x92f750096772f75,0x008c7b2f5500007,0xe2f75aa967c2f55,0x0000802f7500007,0xa7802f75]),(readPacked [0x02f7500aa802f75,0x0000832f7500b18,0x62f7500aa842f35,0x00aa872f3500008,0x92f75008d882f75,0x00008b2f7500008,0xd2f3500008c2f75,0x00968e2f75b0968,0xf2f7500008e2f75,0x00b08f2f7500aa8,0xaa902f75]),(readPacked [0x12f750000912f75,0x00b0922f7500b09,0x32f7500aa932f75,0x0000942f7500b09,0x52f7500aa942f75,0x00b0952f7500009,0x62f750097962f75,0x00a8962f7500a79,0x62f7500a9962f75,0x00ab962f7500aa9,0xae962f75]),(readPacked [0x62f7500af962f75,0x00b2962f7500b09,0x62f35b0aa962f35,0x00009a2f75b1aa9,0xf2f7500009d2f75,0x0000a22f7500009,0xf2f550000a42f75,0x00b1802f5500007,0x82f550096872f55,0x00a3882f55b1968,0x4d4b2f71]),(readPacked [0xd2f7100594d2f71,0x00964f2f7100aa4,0x42f710096502f71,0x008d542f7196595,0x42f710093542f71,0xb096542f71aa965,0xd317500009e3075,0x00009e317500009,0x632710000353275,0x006d36327500403,0x7b363275]),(readPacked [0x63275008c363275,0x009c36327500963,0x63275009e363275,0x00ab36323500a53,0x6327900b1363235,0x006a36327100963,0x63271006c363271,0x0096363271007a3,0xc326d0000373275,0x009e3c3275006d3,0x963c3279]),(readPacked [0xf327500003e3279,0x00003f3275009e3,0x03279009e403275,0x000042327500964,0x4326d0000423271,0x000045325d00004,0xf323d00004e327d,0x009655327500004,0x832750000573275,0x00966d325d00965,0x6f326d]),(readPacked [0x1327d009670326d,0x000084323d00008,0xf327d000087323d,0x000093327d00008,0x6323d00b096323d,0x0000a0327d00b19,0xb3275009e6a3275,0x00007d327500006,0x6327500008c3275,0x00b0963275009e9,0x983275]),(readPacked [0xe327500009b3275,0x00b19e323500009,0xe32790000ab3235,0x009659337500004,0xe337500008d337d,0x009659347500009,0x4366d0000393679,0x009359367200007,0x93632ab96593632,0x008d70366ab1965,0x96743669]),(readPacked [0x0387d0000743669,0x000000397d00000,0x03a790000963979,0x0000593b7500000,0x63c6d0000963b79,0x009559427200006,0x0467d0000484675,0x000000477d00000,0xa48750000594875,0x0000ad48750000a,0xb04875]),(readPacked [0x84f75000000497d,0x000087527d00008,0x4586d000087547d,0x00005f597d00007,0x4596d009674596d,0x00005d597500007,0x059750096605975,0x000064597500006,0x159760096675975,0x000095597600009,0xab965936]),(readPacked [0x05e7d00af965936,0x0000005f7d00000,0x6607d000070606d,0x0000b1607d0000a,0x0637d000000627d,0x000000657d00000,0x0737d00b08d702e,0x0000ab8d3e00000,0x6746d00b096746d,0xb1746d0000a])]
def book5 : Codebook := ⟨[], #[0x7,0xb,0xd,0x13,0x15,0x19,0x23,0x25,0x29,0x31,0x43,0x45,0x49,0x51,0x55,0x85,0x89]⟩
def words5 : Array Nat := #[0xcccc0000cccc,0x11005500110055,0x3300ff003300ff,0x55004400550044,0x55005500550055,0x55007700550077,0x5500ff005500ff,0x55337700553377,0x55555500555555,0x55ccdd0055ccdd,0x55ffff0055ffff,0xdd005500dd0055,0xf0affaa0f0affaa,0x1111555511115555,0x3322332233223322,0x3322ffaa3322ffaa,0x3333000033330000,0x3333330033333300,0x3333333333333333,0x3333ffbb3333ffbb,0x3333ffff3333ffff,0x4455005544550055,0x8888888888888888,0x8888cc888888cc88,0x888f888f888f888f,0x88dd88dd88dd88dd,0xa0a0a0a0a0a0a0a0,0xaaaa2222aaaa2222,0xaaaa8888aaaa8888,0xb0a0f0a0b0a0f0a0,0xbb88ff88bb88ff88,0xbbaaffaabbaaffaa,0xbbbb8888bbbb8888,0xbbbbaaaabbbbaaaa,0xbbbbbbbbbbbbbbbb,0xc0c0c0c0c0c0c0c0,0xcc88cc88cc88cc88,0xcccc0000cccc0000,0xcccc0044cccc0044,0xccdd0055ccdd0055,0xccddccddccddccdd,0xcf8acf8acf8acf8a,0xf000f000f000f000,0xf0a0f0a0f0a0f0a0,0xf0f50055f0f50055,0xf0f5f0f5f0f5f0f5,0xff000000ff000000,0xff003300ff003300,0xff00ffccff00ffcc,0xff222222ff222222,0xff22ff22ff22ff22,0xff22ffaaff22ffaa,0xff33ff00ff33ff00,0xffaa0000ffaa0000,0xffaa3322ffaa3322,0xffaaaaaaffaaaaaa,0xffaacc88ffaacc88,0xffaaff00ffaaff00,0xffaaff22ffaaff22,0xffaaff88ffaaff88,0xffaaffaaffaaffaa,0xffccffccffccffcc,0xffff0055ffff0055,0xffff2222ffff2222,0xffff3333ffff3333,0xffff8888ffff8888,0xffffcc88ffffcc88,0xffffccccffffcccc,0xffffff00ffffff00]
def page5 := pageBank words5 6 125 39 #[(readPacked [0xa813e0015050174,0x20000380df00000,0x11053c00003a08f,0xd00000a02be0015,0xe2a0af0005c5415,0xbc0017150570002,0x905415d000d8a82,0x55c004a2a0ae800,0x160a82b6002b150,0x0ad801145414f00,0x5c2a]),(readPacked [0xa82ba0029150574,0x201105415d001f0,0x170531844c2e0a6,0xd402113029ac526,0x84e0a6a010c9814,0x3a80261d0671008,0x00541df00001303,0x875004c2e0ee200,0x000a84be0000260,0x14e800f44c29d00,0x26]),(readPacked [0x985ba003d110b3c,0x0f45c4c2dc000b8,0x130b74002e2616e,0xd00160985b60025,0x82e16d310f44c2c,0x9e80442c0b2d005,0x005431f00002105,0xd3d00002e1af200,0x160887b28000440,0x207a00b0983d940,0x22]),(readPacked [0x2081e8000171079,0x2d8b04c44940002,0x1c113500742e22e,0xd401e0e88b8802f,0xc58225a00d89444,0x9a8000321175006,0x00e445d40209c08,0x17500007622ea00,0x201e889a80003c1,0x246b04f48c44c40,0x827a]),(readPacked [0xb89a8b62c171361,0x2ccac6c4d05e9a8,0x2613157a603826a,0x9621b160992bd35,0x46c266a00dcb04d,0x8a8045371335008,0xf4844dc609e9a89,0x3517a6a4426a200,0x000b0abe3d35231,0x2a6a00805855e00,0x6a2e]),(readPacked [0xb8ab88020171571,0x200e85c55c401a0,0x171531847a2e2a6,0xc40100c0ab8c53d,0x03e2aea00f07455,0xbe0000211535000,0xf4d45474000140a,0x56c007a5c2ad800,0x1e948aba00002e1,0x2aea0000a455d00,0x72]),(readPacked [0xe8a9a80003c1575,0xa010cf454d40211,0x341555007a622aa,0xc40100f0ab4803e,0xc4c2eca0098685d,0xbc802e261761005,0x00b45de4000140b,0x769007e5c2ed200,0x22970bb480422e1,0x34ea00009865d40,0x4c]),(readPacked [0x312b28041352335,0xa0114b898b40171,0x2a26750058524cc,0xf40001713b68000,0x0885a7a000110a0,0x368000422e6d000,0x10fcb8b40002197,0x359007a6a44b201,0x3d352])]
def book6 : Codebook := ⟨[], #[0xd,0x13,0x15,0x19,0x29,0x49]⟩
def words6 : Array Nat := #[0x55005500550055,0x55007700550077,0x5500ff005500ff,0x55ccdd0055ccdd,0x55ffff0055ffff,0xdd005500dd0055,0x3333000033330000,0x3333333333333333,0x3333ffbb3333ffbb,0x3333ffff3333ffff,0x4455005544550055,0x8888888888888888,0x8888cc888888cc88,0x88dd88dd88dd88dd,0xaaaa8888aaaa8888,0xb0a0f0a0b0a0f0a0,0xbbaaffaabbaaffaa,0xbbbbbbbbbbbbbbbb,0xcc88cc88cc88cc88,0xcccc0000cccc0000,0xcccc0044cccc0044,0xccddccddccddccdd,0xf0a0f0a0f0a0f0a0,0xf0f5f0f5f0f5f0f5,0xf4f5f0f5f4f5f0f5,0xff33ff00ff33ff00,0xffaaffaaffaaffaa,0xffff3333ffff3333,0xffff8888ffff8888,0xffffcc88ffffcc88,0xffffccccffffcccc,0xffffff00ffffff00]
def page6 := pageBank words6 5 35 38 #[(readPacked [0x2804c001f090134,0x7200c0a01307430,0xd0a013400682804,0x27000782804d001,0x030280dc000f0a0,0x010d00170804640,0x001307053400802,0x080560005c1c14b,0x347c5c20149170c,0x302819c001d0805]),(readPacked [0x2c29c000018096c,0xa000d0b0a700030,0xe0c0a7000402c29,0xa60006030299000,0x0003829d00180c0,0x028b0018130a640,0x0017160a6400806,0x110a7000644429a,0x217460503084016,0x74605096018140c]),(readPacked [0x60549401e181425,0x1c1b1a1211007c])]
def book7 : Codebook := ⟨[], #[]⟩
def words7 : Array Nat := #[0x3333ffbb3333ffbb,0x3333ffff3333ffff,0x8888888888888888,0xf0f5f0f5f0f5f0f5,0xffff8888ffff8888,0xffffcc88ffffcc88,0xffffccccffffcccc,0xffffff00ffffff00]
def page7 := pageBank words7 4 5 36 #[(readPacked [0x030220007040124,0x224804030220504,0x6040224005040])]
end Step129687Sens.B9
namespace Step129687Sens.B9
open Step129687Sens Step129687Sens.SixInputPrefix Step129687Sens.SixInputCompact Step129687Sens.MorningSuffix
namespace Layer7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book7 page7 (fun _ => none) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 5 0x0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page7 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (chunkSafe noNext c0)
end Layer7
end Step129687Sens.B9
namespace Step129687Sens.B9
open Step129687Sens Step129687Sens.SixInputPrefix Step129687Sens.SixInputCompact Step129687Sens.MorningSuffix
namespace Layer6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book6 page6 page7 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0x181814801400800,0x2003c0160]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 6 (readPacked [0x140000060782014,0xc000560002b020]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 6 (readPacked [0x10050000018000a,0x3040158200ac]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c18 : R 18 6 (readPacked [0x04003030158200a,0x381e07826080fb0,0x58280]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c24 : R 24 6 (readPacked [0x00a00100298200d,0x20070301582]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c30 : R 30 5 0xc0405000800f005002 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (chunkSafe Layer7.safe c0) (appendSafe (chunkSafe Layer7.safe c6) (chunkSafe Layer7.safe c12))) (appendSafe (chunkSafe Layer7.safe c18) (appendSafe (chunkSafe Layer7.safe c24) (chunkSafe Layer7.safe c30))))
end Layer6
end Step129687Sens.B9
namespace Step129687Sens.B9
open Step129687Sens Step129687Sens.SixInputPrefix Step129687Sens.SixInputCompact Step129687Sens.MorningSuffix
namespace Layer5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book5 page5 page6 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0x0dc300f61b86814,0x8300c280a000c33,0x70c033e0b84e0a0,0x10c3]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 6 (readPacked [0x661805202a0b817,0xcc34160530d0cd8,0x200709c3709c370,0x03d86e1986e180a,0x86e180870cc370c,0x2831]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 6 (readPacked [0x0f61b8461384028,0x320100fc330d068,0xc330d02986e1805,0x61b84014]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c18 : R 18 6 (readPacked [0x0101f86e0b8401e,0x7c0401fe00807f4,0x10800042001408]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c24 : R 24 6 (readPacked [0x0560b8060e03028,0x0a000e00f803c00,0x30dc30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c30 : R 30 6 (readPacked [0x9c1f09c34114004,0xec3c07581582018,0x09c341e60806014,0x307c3707c3b]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c36 : R 36 6 (readPacked [0x0c031820158681e,0x010300a6804d02c,0xe009a013]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c42 : R 42 6 (readPacked [0x000298601f8601e,0xa000c0005000c2b,0x300c000]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c48 : R 48 6 (readPacked [0x158000a0018000a,0x1c180f61002b0b0,0xc230]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c54 : R 54 6 (readPacked [0x0b03d806160501e,0x200560202b00c2c,0x18080ac]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c60 : R 60 6 (readPacked [0x0603d80e038301e,0x038304407b08c07,0x6014c2301c180f6,0xc18056160]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c66 : R 66 6 (readPacked [0x806118061580032,0x01ed00800301015,0xe0098060204]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c72 : R 72 6 (readPacked [0x040880a61004814,0x030002982602053,0x0f458060183024c,0xc3011c30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c78 : R 78 6 (readPacked [0x207a60d8240e023,0x3010440a6038160,0x400f0078301e05]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c84 : R 84 6 (readPacked [0x3028c0412029002,0x6c040560380e0c0,0x585615856078504,0xc330c02980e0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c90 : R 90 6 (readPacked [0x0801f806040181e,0x30c05416c343ee3,0x305c2308c330cc3,0xc34196802e710c2,0x80814c1708c330c,0x603]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c96 : R 96 6 (readPacked [0x0a60380e0383028,0x298080a05301010,0x0e038181ec07010,0xc0c130298]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c102 : R 102 6 (readPacked [0x010540ce020a014,0xf07c2b0c0582aff,0x50007b0b07704c1,0x307015836140]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c108 : R 108 6 (readPacked [0x0a0780a6140e814,0x0880a5c02e0002b,0x106038383009300]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c114 : R 114 6 (readPacked [0x0007b4017c0c80f,0x07070401260180e,0x01c000a60002a1c,0x3]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c120 : R 120 5 (readPacked [0x2003d80e140f81e,0x298084205301c28,0x0e018301ec07000,0x18]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe Layer6.safe c0) (chunkSafe Layer6.safe c6)) (appendSafe (chunkSafe Layer6.safe c12) (appendSafe (chunkSafe Layer6.safe c18) (chunkSafe Layer6.safe c24)))) (appendSafe (appendSafe (chunkSafe Layer6.safe c30) (chunkSafe Layer6.safe c36)) (appendSafe (chunkSafe Layer6.safe c42) (appendSafe (chunkSafe Layer6.safe c48) (chunkSafe Layer6.safe c54))))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer6.safe c60) (chunkSafe Layer6.safe c66)) (appendSafe (chunkSafe Layer6.safe c72) (appendSafe (chunkSafe Layer6.safe c78) (chunkSafe Layer6.safe c84)))) (appendSafe (appendSafe (chunkSafe Layer6.safe c90) (appendSafe (chunkSafe Layer6.safe c96) (chunkSafe Layer6.safe c102))) (appendSafe (chunkSafe Layer6.safe c108) (appendSafe (chunkSafe Layer6.safe c114) (chunkSafe Layer6.safe c120))))))
end Layer5
end Step129687Sens.B9
namespace Step129687Sens.B9
open Step129687Sens Step129687Sens.SixInputPrefix Step129687Sens.SixInputCompact Step129687Sens.MorningSuffix
namespace Layer4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book4 page4 page5 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0x14609820c600028,0x020a301c070f1b8,0x040107980e1f80e,0x00b4c4312c4300c,0x0e038e60380e038,0x060180e01826098,0x460980609806098,0x301c8701c3c1]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 6 (readPacked [0x806018061f80832,0x04c031cc2709155,0x1cc731cc0311c03,0x00c7309c031cc07,0x0390e3980e1e0cb,0x001ec0300c000f6,0x0c03040f180e018,0x1c0300c0301c030,0xc0301c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 6 (readPacked [0x00c3f0f0518780a,0x018060387882c07,0x01806018060180e,0x070f11980e09806,0x0301c0301c0300c,0x1300c0300c0300c,0x06018060180850c,0xfc1055601826018,0x1c0700c0300c030,0x1c0301c0300c030,0xc0701c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c18 : R 18 6 (readPacked [0x80e018060387878,0x806018060180601,0x00c030fc105f603,0x00c0301c0700c03,0x01c0301c0300c73,0x0380082c0701c07,0x098c6038060180e,0x1980e0180e0780e,0x0300c0301c03001,0x3b00c0309c0300c,0x061f820c8c0300c,0x060380e01806018,0x060380601806018,0x460380e0380e038,0x0c0700c030fc006,0x0c0300c0701c030,0x1c0700c0700c030,0x301c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c24 : R 24 6 (readPacked [0x80e4380e1f80832,0x01c1300c040208d,0x0180e1e1e300c03,0x018060180603806,0x3f0016980e09806,0x0700c0301c0300c,0x0301c0301c0301c,0x0828c0701c0701c,0x1c001e60387e038,0x301c4b01c3f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c30 : R 30 6 (readPacked [0x806038060187864,0x0b6038260180601,0xfe3c2c828f00c28,0xb16f151741663d8,0x8f0202f0022e340,0x078b80380c04001,0x8f8180881404e3c,0xcc731c105c09009,0x0c2700c731cc6b1,0x312c031cc730]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c36 : R 36 6 (readPacked [0x2a8cf820de0302d,0x788621800d20383,0x31019b12c7c0813,0x700c4b10c4868c7,0x70415013c4b0cc2,0x5f00c731cc731cc,0x3300c731cc731cc,0xd6398e6398a096c,0x26398e6398e6398,0xa051896098e6398,0xc2710c006]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c42 : R 42 6 (readPacked [0x1c1198e6018501e,0x1cc731cc6b1cc73,0x00c731cc0309c03,0x25800d781028c4b,0x731c04c6cc08196,0x01b41e63985014c,0x31cc031c0530]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c48 : R 48 6 (readPacked [0x8e6398e6398e096,0x35e39826398e639,0x040f184e2582638,0x1cc7300c731cc03,0x50c4b04c0b1cc03,0x218962180602048,0x1307c2814625826,0xe6398e6382831cc,0x06398e6398d6398,0x96018e639806138,0xc03010298]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c54 : R 54 6 (readPacked [0x00c005a60980014,0x1cc731ac7301c73,0x1cc0309c031cc07,0x1408312c1312c03,0x2c400a079e01806,0x005841c4304c071,0x50b0e3826038962,0x158661580602060,0x609896]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c60 : R 60 6 (readPacked [0x39e0980e0206846,0x02c047603d88624,0xe40a61f8081c0f3,0x1304c040f079800,0x960208028c4b10c,0x0c2b0f0441e6218,0x312c270]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c66 : R 66 6 (readPacked [0x8960183e1409032,0x10c0301c04050ab,0xf050657c1075c4b,0x6140cb1cc7304c1,0x1dc0f6398260180,0x826018501ec1305,0x1]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c72 : R 72 6 (readPacked [0x826000ae003c046,0x00c030a07982639,0x003c846c131cc13,0x8d82639826000b6,0x7304c0300c030a0,0x26080b8f40a31cc,0xc7304c3c7a0518]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c78 : R 78 6 (readPacked [0x8e6038e601800dc,0x8063980e398e635,0x8e6018060188e13,0x1e6380c63989601,0x1c00f00c0300c28,0x0380e038060039b,0x3980e038e6278e6,0x018060188e13806,0x380ce39826018e6,0x1300c0300c28236,0xe6398e082c731cc,0xe60180613806398,0xa079800378e6398,0xc001bc0701c041]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c84 : R 84 6 (readPacked [0x146098e63980028,0x002971cc1300c00,0x038e60380e03806,0x398060384e3980e,0x60007b98e609806,0xc731cc703c63982,0xc731cc0309c731c,0x8083a0f30fc4b00,0x18962180603]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c90 : R 90 6 (readPacked [0x2205d8e6098001e,0xe3e25a608025090,0xe3f8fe3e1084790,0xe2f8fe159062b8a,0xc07040841262b82,0x8c464f8084406a9,0x2712c731cc731f0,0x4b02c2b1cc070cc,0x30fc]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c96 : R 96 6 (readPacked [0x80e2580e021203c,0x01c13040946e605,0x04c070109f01c07,0x01c1304c2701c07,0x04c0028c1300c13,0x65800518084c0a3,0xe301c8700c070f0,0x060180e0180e381,0x0e0380601806018,0x0c0700c030f1198,0x4c0300c0300c030,0xc0701c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c102 : R 102 6 (readPacked [0x806038060180082,0x806038e60180601,0x00c3f0015580601,0x00c0301c0300c07,0x01c0700c0700c03,0x0187e0025b01c07,0x03806038060180e,0x0380e0380e0180e,0xab01c3f01c04146,0x060180e0187e002,0x0e0180601806038,0xc60380e0380e018,0xfc3f0fc3f0fc5c3,0xfc3f0fcdb0fc3f0,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c108 : R 108 6 (readPacked [0x84e1f87e1f87878,0x8061f87e1f87e03,0x04c1304c0c7861f,0x01c27010af01c73,0x04c0300c0701c13,0x2cc1300c1300c03,0x1f87e1e28304c10,0x1f80e0387e1187e,0x1f80e1f86e1980e,0x131cc731c0dd87e,0x3304c731cc731bc,0x7e0380e6a1430cc,0xc0dd87e03866038,0xcc731bc131cc731,0x30cc3304c731]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c114 : R 114 6 (readPacked [0x0f0518e6258201e,0x0980832c3f0fc07,0x330c05182625866,0x960986032c731cc,0xcc1301065826038,0x304c4b0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c120 : R 120 6 (readPacked [0x87e0180e1f8e082,0x80e0380e0982603,0x04c330c06580e03,0x0380e1807b1cc73,0x8085807abc04086,0x0fc3f0fc3c3c601,0x0fc270fc3f0fc3f,0x30fc3f]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c126 : R 126 6 (readPacked [0x8061f87e038008c,0x8060184e0180603,0x0fc3c3c61f80e39,0x0fc3f0fc3f0fc3f,0x120530fc3f0fc27,0x0700c04020a187e,0x7882c130fc0301c,0x4e1f87e1f87e1f8,0x7e1f87e1f87e038,0x1c3f01c07001058,0x4c070fc0704c130,0x30fc030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c132 : R 132 6 (readPacked [0x80e1f80e018a896,0x80e0982e0380e1f,0x0003d8161f8061f,0x1f806000f3010e3,0x03001058a87b87e,0x731c10b0fc730fc,0x931cc1701c731cc,0x78a387e1f80e1e1,0x005187e1f87e398,0xc3f041930]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c138 : R 138 6 (readPacked [0x806098060180046,0x01c030103d8ae09,0x1384e1380e0c25b,0x1f8260984e1f87e,0x3c3c61387e13826,0x3f01c030fc3f0fc,0x830fc0300cd300c,0x0e1f80e03826082,0x7e0380e0984e038,0x70518261f826018,0xc130f1405]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c144 : R 144 6 (readPacked [0x8060380e098206e,0x8260984e2f80e09,0x2dc0300c0300079,0x1f80639888c8c54,0x3980609806018e6,0x398e63984e038e6,0x001e63816e0380e,0x4315c0701c0709c,0x0cc3f120f176000,0x00cd31dc0700c2b,0xc3f00c77]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c150 : R 150 6 (readPacked [0x8061f82639898d8,0x8e60380e3980603,0x8e6398e6038e601,0x0235d8e60980639,0x304c030fc0309c0,0xe09806022c838c7,0x1c0301c00195f8a,0x982609818d2c4b0,0x980e021860380e0,0x987e018060380e0,0x182063826098060,0x700c0301c07010f,0x700c0700c0300c0,0xc0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c156 : R 156 6 (readPacked [0x8ae2b8e08225032,0x0ec0704c1701065,0x2b80e1d806000f3,0x5700c07000518ae,0x26018060380032c,0x4c130e113000658,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c162 : R 162 6 (readPacked [0x87603876018003c,0x01c0300c001c61d,0x6018060011b20b7,0xc001c6098261d80,0x011b2c5700c0300,0xa1ce2b80e018060,0x700c2700c002362,0xc5701c0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c168 : R 168 6 (readPacked [0x8ae038060180046,0x151243e0658ae09,0x15808960cb15c13,0x2b0112c1962b87e,0x0e1e2603cc5704c,0xc1603c62a1f6098,0xcc731cc7309c731,0x307c104fc731]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c174 : R 174 6 (readPacked [0x8205e2d60e0203c,0x0fc030fc3c32609,0x1cc3f01c3301c3f,0x1b87e0187e1e25b,0x6780e1f87e1f87e,0xb04661d8e603878,0x070fc3f1cc731cc,0x0734c731cc731cc,0x3e0387e020a307c,0xcc7300c731c0f18,0x1c731cc031cc071,0xc1f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c180 : R 180 6 (readPacked [0x1961d80e1980828,0x28c3f01c3301c78,0x000f6458661f960,0x061f8786ec8b0fc,0x0e1980e1f87e1f8,0xccdb2c0798e61f8,0xc4b07c331]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c186 : R 186 6 (readPacked [0x87e1984e0382032,0x04c3301c3301079,0x1f87e038188cc4b,0x1b80e3d87e09806,0x3c3763980e0387e,0x070fc3f0fc030fc,0x0028c730fc070cc,0xfc00146258261d8,0x30fc330]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c192 : R 192 6 (readPacked [0x80e038060380832,0x3bc3f04c3f010fd,0x01c3f01c3f0dc04,0xe1f80e1e20b4c73,0xe09860798261f87,0xc3c5f63987e0380,0xc070fc3f04c070f,0xc0701c07040d704,0xc0701c0713c070f,0x80e0187e0980882,0x80e0380e0380603,0x01c3f010f180e03,0x01c0701c0700c07,0xc0701c07]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c198 : R 198 6 (readPacked [0x87e1f86e1f8788c,0x80e198f61f87e1f,0x0fc3c2d63980e1f,0x01c3f010f870c3f,0x0180e1980846c73,0x03010a18960380e,0x0701c0700c070fc,0x0e0180e1980838c,0x01cd307c041e6d8,0x301c07]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c204 : R 204 6 (readPacked [0x80e0180e0180850,0x07c041e60380e39,0x0210b0cc130cc07,0x6f80e0980603866,0xc0301c0707c0428,0x8084013301c0701,0xdb86d8060380e19,0x704c0301c330108,0x312c0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c210 : R 210 6 (readPacked [0x826018086780846,0x01c33010a189619,0x28c4b01c0704c03,0xec1962580e039a0,0x2064c4b0fc130c1,0x0e0384e03826038,0x1c102360380e038,0xc0701c7301c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c216 : R 216 6 (readPacked [0x80e0387e038485a,0x010a180e0380e03,0x010d301c07010e7,0x3d8f61f8f078c07,0x0f80e1f80e3d826,0x0701c3c2d60384e,0x0701c0701c1301c,0x0e1f80e0384850c,0x1c241e60380e038,0x31ec7b01c270]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c222 : R 222 6 (readPacked [0x80e1f80e0384846,0x0fc070f0f180e03,0x01c0701c3f01c07,0x1387846c0701c07,0x51866038660387e,0x0824c3301c33010,0x0fc3c5f75866198,0x04c070fc3f04c07,0x0fc0701c07040f7,0xc0701c0713c07]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c228 : R 228 6 (readPacked [0x89603820f786032,0x01c130f1f30c079,0x0187e0180064c4b,0x1e1fe018262b80e,0x3f0fc030fc3c416,0x070fc3f0cc070fc,0x0e1980864c730fc,0x0e0380e098061f8,0xfc0701c242d61f8,0xc0701c0701c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c234 : R 234 6 (readPacked [0x87e0980e1f878be,0x80e081fe0980e1f,0x80e2780e1f80e03,0x00c03000c980e03,0x00c331cc731cc73,0x03866038083cc33,0x3c41c041e61d87e,0x06020cb0fc0301c,0x008426e03916398,0x7c8b0fc7300c730,0x4]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c240 : R 240 6 (readPacked [0x80e458e60180832,0x01c8b1cc0301065,0x018e60180600283,0x398060380e398e6,0x518e60180e458e6,0x008cc1f1cc4b000,0x7e1f87e1f87e018,0x7e1f8e62f8e61f8,0xcc0300c003261f8,0x7c0307c731cc731,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c246 : R 246 6 (readPacked [0x8e6018e60180057,0x60007a060186639,0xc3f00c004160f8e,0xc731bc730fc3f0f,0x80078c3f04c3f0f,0x8e63984e038e601,0x1463984e3d8e639,0x4625b0c10300088,0x3983e19806018a8,0x198ae378e6398e6,0x6138ae]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c252 : R 252 6 (readPacked [0x8e6018e60180078,0x84e01866398e639,0x0fc7300c0041619,0x33c731cc731cc3f,0x018006ec330fc70,0x398e6398e6018e6,0x030003d86601866,0xf6398662a07b0cc,0xc730cc400]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c258 : R 258 6 (readPacked [0x8e6018661380032,0x00c0700c030208d,0x39816020a300c33,0x731cc0b01065806,0x7e3987e1e25b00c,0x8e0187e038e6038,0x96018e61f8e6018,0xc031dc3300c001]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c264 : R 264 6 (readPacked [0x2160980e018008c,0x8e601806398e638,0x0fc081460184e3d,0x39886040a30cc03,0x0709c27000b58e6,0x8301c0301c3f01c,0x7e0387e3987e162,0xe6038ce0187e018,0x90b580e13806038,0x1c0301c0700c070,0x301c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c270 : R 270 6 (readPacked [0x80e458e60180832,0x1cc031cc03000dd,0x0cc030cc731cc73,0x0301c044161802b,0x0300c2700c0300c,0x0028c0300c0300c,0x1c3c32603806018,0x1c071cc0301c3f0,0x301c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c276 : R 276 6 (readPacked [0x01029806018081e,0x698e60186024c73,0x10f00c7300c301e,0x8061f87e1e1e30f,0x80e3980e1b8061f,0x0010f0103d80e01,0x3]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c282 : R 282 6 (readPacked [0x87e3387e398e0b4,0x86e398e6038e61f,0x80e398e06b8e603,0x35c3301c2423619,0x398008cc7301c70,0x1b8e63980e39806,0x1980e018663980e,0x7301c330cc04196,0x260180e07878aac,0x060180603806018,0x0e0180e018061f8,0x4c0301c0f0f1b98,0x0c0300c0700c030,0x0c0700c030fc3f0,0xc0701c0301c0f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c288 : R 288 6 (readPacked [0x80e0380639808dc,0x8063987e3980607,0x806038e6138061f,0x5560180e3991639,0x00c0303c0701c00,0x00c2700c0300c03,0xdcc0300c0300c03,0x018060780e03800,0x138060180601806,0x018060180601806,0x481e6018060181e,0xcb00c0300c0312c,0x063980639806440,0x0c0301c1300c705,0x1c0701c0303c270,0x300c071cc030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c294 : R 294 6 (readPacked [0x8060387e0382046,0x00c3f0f1cd80603,0x0fc3f0dc030fc13,0x4ac270fc030fc3f,0x01c3f0fc3f00c04,0x978060a1431cc03,0x9180e0180613800,0x0300c0304c07001,0x0300c0300c0300c,0x0300c0303c0301c,0x4e0026043c0300c,0x000a38603806018,0x180e01806]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c300 : R 300 6 (readPacked [0x80e01866021205a,0x000658606d80639,0x000a300c7700c33,0x031c08d80600176,0x5b0fc1f00c7312c,0x0e038060180e1e2,0x1e098060180e018,0x1c1c41603806038,0x4c0700c0701c030,0xc0704c0301c044]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c306 : R 306 6 (readPacked [0x1e6018062580028,0x01c0300c0300c24,0x0380601896000cb,0xcb01c0700cb0146,0xf6038061f87e120,0xc0712c000]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c312 : R 312 6 (readPacked [0x826002060212861,0x0438a1be018e603,0x66987e01890823e,0x180603806001ba2,0x18e60187e018060,0xf0fc070fc006460,0x700c3f0fc3f00c3,0xf1cc6300c7309c0,0x61211b0fc0301c3,0x60180e018060182,0x10b04c0700c0041,0xc7b00c031cc731c,0xc0309]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c318 : R 318 6 (readPacked [0x80e3987e038786e,0x8060380e0380601,0x32c1f00c3f02051,0x918e6398e621810,0x0700c0300c03001,0x0300c0303c0301c,0x03000cb00c0300c,0x06018e025c0300c,0x3980638228288d8,0x6]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c324 : R 324 6 (readPacked [0x8e60380e03878aa,0x8061f8060380e03,0x8060380e0380e03,0x0fc1f00c731c079,0x65806038081ec07,0x8301c0700c030f0,0x7e0187e0387e002,0xe6378063980e018,0xc07987e0180e1f8,0xc0312c0301c031]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c330 : R 330 6 (readPacked [0x8061f80e1f87896,0x8e6018e6038061f,0x0f0a187e0180e1f,0x01c0701c070fc07,0x55800878081ec07,0x7301c731cc03001,0x031cc0700c3f00c,0x8300c0709c2438c,0xe60980e39806002,0x0e0187e018e6038,0xe08d8060384e3d8,0xcc0700c7301c271,0x31]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c336 : R 336 6 (readPacked [0x1963980e0184828,0x96c0301c7b00c3c,0x038e6038e61f8e0,0x3d80e0187e018e6,0x07090b58060384e,0x070fc0701c1301c,0x0e0380e002fb01c,0x061f80603826078,0x0e0380e0180e038,0x11c03c60180e038,0x4c370112701c130,0x301c0701c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c342 : R 342 6 (readPacked [0x8060387e1384846,0x0fc070f12d8063d,0x00c3f00c0700c07,0x00c0701c0701c07,0x0180e0180e1e25b,0x038060380e0187e,0x3c4b60180e0380e,0x0301c0301c3f01c,0x0701c0701c030fc,0x008a1301ec0301c,0x11b00c701e04b8]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c348 : R 348 6 (readPacked [0x83e198062a0f8b4,0x80e0187e018e603,0x808918662b80639,0x0cc031c0e414601,0x3d8e6018e6180a3,0xe6382d30cc031c0,0x6e0180e018e61f8,0x063980e018e61f8,0x1051806038e0758,0xc703ac330]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c354 : R 354 6 (readPacked [0x146398063986028,0x180cb00c0700c04,0x004160180e018e6,0x031cc071cc131cc,0x03010ef01c030fc,0xc1b9866038001ec,0xcc3f0fc670fc731,0xcc3f0dc0301c031,0xc0f31cc070dc031,0xc0301c731]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c360 : R 360 6 (readPacked [0x1e61980e038485a,0x0108d8e6038e638,0x00c3300c031cc07,0x038787b80e12193,0x798660180639806,0x3300c031cc03010,0xe60180e1f80850c,0xcc0419619806018,0xc3300c031]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c366 : R 366 6 (readPacked [0x8e6018e08f80832,0x1cc031cc3301065,0x3980639866020cb,0x7300c730cc04196,0xe63984e0384846c,0x0c330103d8e6018,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c372 : R 372 6 (readPacked [0x8007e2460384832,0x00c0701c070f169,0x01c030fc0301c07,0x01c0701c0700c07,0x0380e03878b4c03,0x0180e038060387e,0x0380e0380e0187e,0x0300c005060180e,0x0301c0700c030fc,0x0300c0300c0300c,0x060980e0223300c,0x260180e03806098,0x10c98060380e038,0x1c0304c0304c070,0xc0301c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c378 : R 378 6 (readPacked [0x87e0187e1f858dc,0x8060384e0188e01,0x8061f84e0180601,0x506018060180601,0x09c2709c2700c00,0x04c270fc030fc3f,0x982d300c7311c3f,0x2b8060180601800,0x018062380601806,0x65806018060024e,0x0b0fc0309c27040,0x0e0180e1f80e122,0x0e0380e0180e078,0x0c0301c04416018,0x0c0300c2700c030,0xc0300c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c384 : R 384 6 (readPacked [0x806018060389096,0x806038060180603,0x000f180e0980603,0x00c0701c131bc07,0x82c0301c0700c73,0x018061380601878,0x018061f80601806,0x2f0fc3f0f0f1806,0x731cc3f0fc030fc,0x0e1f80032c0301c,0x9c03000dd8e6018,0x5c0300c0301c030,0x300c031]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c390 : R 390 6 (readPacked [0x84e1f8ce0180078,0x806018060380601,0x0f0fb01c2423601,0x0384832c0300c3f,0x07000c98e09582e,0x070fc0704c0701c,0x0e03878b4c0701c,0x060380e0387e038,0x0e0380e038061f8,0x1c004b60180e038,0xfc0301c0701c070,0x1c0700c0701c030,0xc030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c396 : R 396 6 (readPacked [0x87e1f8060980096,0x86e1f8e61980e1f,0x0014187e1f80e1f,0x0fc3f0dc3f00c13,0x0fc7052c070fc3f,0x1f8083cc3f01c3f,0x041461f80e0f80e,0x7e1e0cb01c070cc,0x001812e1f80e198,0x61c3f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c402 : R 402 6 (readPacked [0x0f61f80e1980828,0x198781ec070cc00,0x070fc130f10580e,0x7053c3f01c3f0fc,0x26002330fc3f0fc,0xa60387e1f87e018,0x7e0387e1b87e382,0xc3030c04070518]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c408 : R 408 6 (readPacked [0x87e1f87e1f80078,0x87e1f87e398661f,0x0fc3f0fc003c61f,0x0fc3f1cc330fc3f,0x1f87e0016b0fc3f,0x1f87e1f87e39866,0x1f0cc0315020416,0x4f0cc1f0cc3315c,0x060980082c30541,0x4e1f80e0987e018,0x108d82603826098,0xfc3309c0709c130,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c414 : R 414 6 (readPacked [0x87e1f87e1f80032,0x0cc130cc0409079,0x0382609800b4c13,0x118060380e0187e,0x0380e0980e03806,0x070cc000f60380e,0x7e1f8060980096c,0x6e1f8e61980e1f8,0x003d87e1f80e1f8,0x30fc330]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c420 : R 420 6 (readPacked [0x5a60380e0980828,0x04c3f0fc3f01c3c,0x0dc3f1cc130c183,0x0fc3f01c3f01c3f,0x1f8260387e0239b,0x03820ad8260387e,0x0386e0986e2d80e,0x0380e1b80e0387e,0x0309c0306c005f6,0x0304c3f01c1301c,0x0701c1301c3f01c,0x060d800bec0701c,0x0e0982603806098,0x260380e0180e138,0xd0b580e0380e038,0xf14304c0304c004,0x301c3f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c426 : R 426 6 (readPacked [0x826098060180096,0x80e0380e038e603,0x0a07980e038e603,0x78c0701c030cc04,0x018060387e09800,0x0380e0380e0980e,0x0700c330102c1ce,0x04c1f010301e62c,0x09826002d304c33,0x0180e038061f80e,0x038260380e01846,0x180e0380e]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c432 : R 432 6 (readPacked [0x82601866020683c,0x04147010a837603,0x01c0701c1300193,0x1f80e098208cc3f,0x0180e018060380e,0x104660380e03826,0x6b04c070113f01c,0x0704c0701c07131,0x06198083a0f301c,0x11481a08d80e098,0x301c3304c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c438 : R 438 6 (readPacked [0x2360b80e0418828,0x01c130f15301038,0x09866020083cc07,0x070fc040f60380e,0x7e1b87e1f820aac,0x660380e098261f8,0x7e0387e0387e398,0xfc130118f041058,0x1c070dc0704c070,0x301c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c444 : R 444 6 (readPacked [0x8260387e0387896,0x80e0380e0980e1f,0x1108d80e0386e03,0x01c3301c3f09c24,0x198e603808240e7,0x87e0980e00192fe,0x80e0380e0382603,0x04c0701c0700119,0x01c1301c070fc07,0x0380082c0701c07,0x0387e038260380e,0x180e0380e03826]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c450 : R 450 6 (readPacked [0x8260380e038008c,0x8260387e0382603,0x0fc3c7360380e03,0x04c070fc3f04c07,0x0dc5b01c070f187,0x01c070fc3701c13,0x00270c8c0701c37,0x03800ab80e09826,0x03826038060232e,0x0380e0380e0980e,0x0032c0700c480f6,0x00c98263980e098,0x0c0701c0701c070,0xc0300c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c456 : R 456 6 (readPacked [0x1c0af80e018901e,0x02c7309c731cc73,0xc071cc005a66c73,0xc131cc731cc731c,0xc3f041e31cc731c,0x2964c0f30919f1c,0x32079960379665c,0x3cc9013caf2e14f,0x480a659970a9988,0x6]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c462 : R 462 6 (readPacked [0x13e51978819983c,0x1cc071cc704165a,0x0ac071cc731cc73,0x358e0e6c2b0fc13,0x398e6398d6398e6,0xd98e62f8e6398e6,0x2f87e20346158e0,0x2f041778e0db886,0x7300c3f00c3f1cc,0x7301c031cc3f00c,0x5deec7301c031cc,0x00c071cc3f1cc00,0x01c271cc0701c73,0x0fc1300c7300c73,0xc7301c3f0f105bf,0xc731cc531cc731c,0x30fc2b01]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c468 : R 468 6 (readPacked [0x87e1f87e1f878d2,0x8e61f8e63984e1f,0x87e2f84e1f84e39,0x0b12d8e61387e13,0x0fc3f00c030fc3f,0x00c2b00c030fc3f,0x398e63825b0fc3f,0x398e6238e603806,0x15856038e6398e6,0x1301c130fc3c466,0x0704c3f01c0704c,0xb66816b04c3f04c,0x0613960319665c2,0x0c3f04c04416018,0x0c0300c3f00c030,0xc0300c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c474 : R 474 6 (readPacked [0x8060187e09820a0,0x8061f8060180603,0x696018060180601,0x01c0300c3f04c10,0x00c3f0fc0300c03,0x00c0300c0f00c03,0x23878c8c0300c03,0x038060180e0180e,0x278060180601806,0x018060180601806,0x0700c0300c24466,0x0300c0303c030fc,0x061219300c0300c,0x060187e03806018,0x0c0309119806018,0x0c030fc4700c030,0xc0300c0300c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c480 : R 480 6 (readPacked [0x87e0182607800e6,0x806018360180e03,0x806018360187e01,0x806018060180601,0x00c0309c03090dd,0x00c0300c0300c03,0x018261f800f60f3,0x130fc007c079806,0xe635808c8c0300c,0xe6038e63980e398,0xe639826398e6398,0x461238e083ce398,0x310c43011641]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c486 : R 486 6 (readPacked [0x82603856022d846,0x01c785c177800e3,0x01c431019c68c13,0x0ac2b04c0710c43,0xc043772c770ac0b,0xc0300c0300c3f0b,0x2e82fc0300c0300,0x0bc1e39e0180e14,0xe018862187e038f,0x0c987e018561380,0xc0301c3f0fc3f01,0xc3f00c2701]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c492 : R 492 6 (readPacked [0x286003a60385028,0x2c07327cb85fcd0,0x5c3066819300c03,0x018061396033966,0xb32e1873408d806,0x166811b00c9015c,0x06019202d9665c3,0x1c031cc0700c405,0x1c0301c3f00c070,0x301c0705c130]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c498 : R 498 6 (readPacked [0x8e60380e00348c8,0x80e098060380e01,0x3b60380e0180e1f,0x1cc045f60380e00,0x01c071cc730fc03,0x00c271cc731cc03,0x28c07001cf1cc73,0x3c1960380621808,0x788cc0700c7301c,0x0e038061f80e018,0x0e1f8060387e018,0xfc0700c3c506038,0xfc0301c0704c030,0x1c0700c3f00c070,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c504 : R 504 6 (readPacked [0x87e1780e39808f0,0x8e6018e63989e39,0x8e6098063980e39,0x800e98e63980639,0x2acbc45cc01e603,0x01808d43eb2a0a3,0x0389e018e60380e,0x0380e038260180e,0x01808ef80e03806,0xd01e60380e0386e,0xcb290a725c8c47c,0x463980e39856000,0x1c0704c07011ac6,0x1c07011eb01c070,0x1c0475c3f01c130,0x301c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c510 : R 510 1 (readPacked [0x8260980e02368aa,0x80e03808e580e03,0x80e038e61582603,0x1]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe Layer5.safe c0) (chunkSafe Layer5.safe c6)) (appendSafe (chunkSafe Layer5.safe c12) (appendSafe (chunkSafe Layer5.safe c18) (chunkSafe Layer5.safe c24)))) (appendSafe (appendSafe (chunkSafe Layer5.safe c30) (chunkSafe Layer5.safe c36)) (appendSafe (chunkSafe Layer5.safe c42) (appendSafe (chunkSafe Layer5.safe c48) (chunkSafe Layer5.safe c54))))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer5.safe c60) (chunkSafe Layer5.safe c66)) (appendSafe (chunkSafe Layer5.safe c72) (appendSafe (chunkSafe Layer5.safe c78) (chunkSafe Layer5.safe c84)))) (appendSafe (appendSafe (chunkSafe Layer5.safe c90) (appendSafe (chunkSafe Layer5.safe c96) (chunkSafe Layer5.safe c102))) (appendSafe (chunkSafe Layer5.safe c108) (appendSafe (chunkSafe Layer5.safe c114) (chunkSafe Layer5.safe c120)))))) (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe Layer5.safe c126) (chunkSafe Layer5.safe c132)) (appendSafe (chunkSafe Layer5.safe c138) (appendSafe (chunkSafe Layer5.safe c144) (chunkSafe Layer5.safe c150)))) (appendSafe (appendSafe (chunkSafe Layer5.safe c156) (appendSafe (chunkSafe Layer5.safe c162) (chunkSafe Layer5.safe c168))) (appendSafe (chunkSafe Layer5.safe c174) (appendSafe (chunkSafe Layer5.safe c180) (chunkSafe Layer5.safe c186))))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer5.safe c192) (chunkSafe Layer5.safe c198)) (appendSafe (chunkSafe Layer5.safe c204) (appendSafe (chunkSafe Layer5.safe c210) (chunkSafe Layer5.safe c216)))) (appendSafe (appendSafe (chunkSafe Layer5.safe c222) (appendSafe (chunkSafe Layer5.safe c228) (chunkSafe Layer5.safe c234))) (appendSafe (chunkSafe Layer5.safe c240) (appendSafe (chunkSafe Layer5.safe c246) (chunkSafe Layer5.safe c252))))))) (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe Layer5.safe c258) (chunkSafe Layer5.safe c264)) (appendSafe (chunkSafe Layer5.safe c270) (appendSafe (chunkSafe Layer5.safe c276) (chunkSafe Layer5.safe c282)))) (appendSafe (appendSafe (chunkSafe Layer5.safe c288) (chunkSafe Layer5.safe c294)) (appendSafe (chunkSafe Layer5.safe c300) (appendSafe (chunkSafe Layer5.safe c306) (chunkSafe Layer5.safe c312))))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer5.safe c318) (chunkSafe Layer5.safe c324)) (appendSafe (chunkSafe Layer5.safe c330) (appendSafe (chunkSafe Layer5.safe c336) (chunkSafe Layer5.safe c342)))) (appendSafe (appendSafe (chunkSafe Layer5.safe c348) (appendSafe (chunkSafe Layer5.safe c354) (chunkSafe Layer5.safe c360))) (appendSafe (chunkSafe Layer5.safe c366) (appendSafe (chunkSafe Layer5.safe c372) (chunkSafe Layer5.safe c378)))))) (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe Layer5.safe c384) (chunkSafe Layer5.safe c390)) (appendSafe (chunkSafe Layer5.safe c396) (appendSafe (chunkSafe Layer5.safe c402) (chunkSafe Layer5.safe c408)))) (appendSafe (appendSafe (chunkSafe Layer5.safe c414) (appendSafe (chunkSafe Layer5.safe c420) (chunkSafe Layer5.safe c426))) (appendSafe (chunkSafe Layer5.safe c432) (appendSafe (chunkSafe Layer5.safe c438) (chunkSafe Layer5.safe c444))))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer5.safe c450) (chunkSafe Layer5.safe c456)) (appendSafe (chunkSafe Layer5.safe c462) (appendSafe (chunkSafe Layer5.safe c468) (chunkSafe Layer5.safe c474)))) (appendSafe (appendSafe (chunkSafe Layer5.safe c480) (appendSafe (chunkSafe Layer5.safe c486) (chunkSafe Layer5.safe c492))) (appendSafe (chunkSafe Layer5.safe c498) (appendSafe (chunkSafe Layer5.safe c504) (chunkSafe Layer5.safe c510))))))))
end Layer4
end Step129687Sens.B9
namespace Step129687Sens.B9
open Step129687Sens Step129687Sens.SixInputPrefix Step129687Sens.SixInputCompact Step129687Sens.MorningSuffix
namespace Layer3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book3 page3 page4 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0x9360984e3793154,0x93613826138de09,0x84e0984e08dde4d,0x86e378260984801,0x9360984e3798609,0x9be098263782609,0x26c1307ce739744,0x26ce726ce735ce7,0x39c0739ce739c07,0x39c1301ce739ce7,0x04c0739c4f39ce7,0x0703c9b57281ce7,0x1304c0704c1f00c,0x0401c0700c05e8c,0x0301c0701c0700c,0x0301c0701c0701c,0x31b8c0701c0701c,0xbe0381e138de038,0x3e0381e73826098,0x460380e13826098,0x0e099460980e079,0x1e0383e0380e1b8,0x4e038360983e038,0x3e0380e0380e038,0x9c6f01c18dc6038,0x2c1304c5f01c0f0,0x9c1304c1f01c0c0,0x4c1f01c0f01c070,0x7c0701c0704c130,0x1c1b04c1f07c070,0x1c0f01c0718c270,0x85f301c0707c070,0x39b60f84e5984e5,0x983e0381e7b94e0,0xf80e0f80e138260,0x380e098260381e0,0x384e0380e0f80e0,0x380e0f80e039760,0x180e0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 6 (readPacked [0x9ae739ce739612f,0x9ce739ce7393673,0x9ce739ce0393673,0x806738260389e01,0x826039ee279ce73,0xbe139ce58676e73,0x36739ae13936098,0xce0380651826019,0x267396673806519,0x9e019ce739ce4d8,0x3e0180673826038,0x260384e279ce720,0xe739ce5858b6738,0x6739ce4d9ce6b9c,0xe739be7380e7395,0xe739ce03936739c,0x6738260389e019c,0x6039ee279ce7380,0xe701d5cb6467382,0x2739cb309ce72cc,0xe739cdf04c0326c,0xe726c1339c0304c,0xe713c0339ce704c,0x4f39c0300ce704c,0xe364ea701c0709c,0xe0194609806739c,0xe099ce03806079c,0xe739ce7380e739c,0xe019ce0980e739c,0x60380e7384eaf9c,0xa328ce739cb0be5,0x0703ce739ca301c,0x0728ca339ce704c,0x0703ca301c1339c,0x1307c0701cab01c,0x0701c0f01ce701c,0x301c0701c]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 6 (readPacked [0x80603abe4dab94a,0x02e538060382673,0x80e0380e0380e00,0x8060380e0380601,0x80e099760180e03,0x5721d80e0380e3b,0x00ce700c0757c5b,0x01c0301dab01c07,0x00c070102316c07,0x01c7701c0704c77,0x57b501461b01c07,0x080665180ea80a6,0x02036538262f80e,0x1b80ed40860381e,0x0780e0381e03820,0x038266780e1780e,0x038081f80e0204e,0x0f03ce739cb0c36,0xa32ace739ca301c,0x0f28c0704ce701c,0x1f39c1301c0f01c,0x1f01c072ac07390,0x0703c0739c0704c,0x2186c0701c0701c,0x0eaf806018064d8,0x267380e0983e018,0x0e078060381e038,0x06018060380e018,0x3e0180e0380e018,0x0e0380e0380e098,0x4ce72a33580e038,0x1ce700c0700ce70,0x5ce739ce739ce70,0xbce700ce726ce73,0x9ce739cd701c070,0x104f39ce70102f3,0x903739c1357ce70,0x316c073]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c18 : R 18 6 (readPacked [0x8b60180e2d8214a,0x80e0180e0380e01,0x9ce0180e1780e03,0x80e038081d80e09,0x8260f8060380e03,0x5724580e0380e03,0x01c0316c0301c4f,0x01c0701c0301c07,0x01c0701c0704cdf,0x01c040ec0739c07,0x0855301c0701c07,0x03806018060189e,0x03806018060180e,0x0380e0380e03806,0x099560180e0780e,0x0380e0208e0380e,0x4f0430d80e0380e,0x0701c0300c0300c,0x0700c0704c0301c,0x3f01c0700c070bc,0x2f01c0701c07010,0x0701c1307c0301c,0x0701c0412c0739c,0x1e0780e7255301c,0x260380601946038,0x060194601806018,0x460180651946018,0x06018060980e019,0x060180601800218,0x3ce728c03283218,0x9ca300ce728c030,0x0c0f00c0328c033,0x0c0300ce730ca30,0x0ca300c0303ca30,0x5c0300c032bc5b0,0xc0300c0300c001]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c24 : R 24 6 (readPacked [0x8060381e4d8015e,0x80e098be0182033,0x80e0380e0380031,0x8065180e0180601,0x9760180e0180e03,0x80e0380e0380e09,0x03c272cc0728371,0x03ce739c1317c07,0x01c2704c1307c07,0x04c0703ca301c1f,0x01c0728c0704ca3,0x04c1f01c0f01c1f,0x01c0701c0709c07,0x73961b8c0707c07,0x5180e0781e739ae,0x098be0381e739ce,0x5180e5580e739ce,0x03826738260f80e,0x1780e5580e0381e,0x039ce038260f80e,0x0380e0380e020d6,0x0301c5739c009b6,0x0301c0700c5b01c,0x1317c0701c0701c,0x1301c041dc1301c,0x0717c0701c0701c,0x6603941aec0701c,0x4e098be0381e139,0x260983e03818399,0x0e0780e0f80e138,0x0e03826098260f8,0x260f8860383e038,0x0e0380e3184e038,0xc35d80e0383e038,0x7c0703ce735ce72,0x1c0f39ce728c130,0x1c0739ce704c5f0,0x1c1339c0728ca30,0xbc072ac0701ca30,0x1ce701c1307c070,0x1c0701c070107b0,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c30 : R 30 6 (readPacked [0x9ce739ce72e913c,0x9cb959ce0393673,0x9ce739ce0993673,0x8067384e7389e01,0x848919ce279ce73,0x73974c85499ce4d,0x739ce5cfce739ce,0x704ce739cd739ce,0x7390a339ce739ce,0xb26c5b04ce757ce,0xce6d9cb9218990a,0xce739b060e86739,0x46739ce7211e739,0xce73836739ce619,0xb8599c84f9ce739,0x305d9ce0c16e739,0x2672178539304a1,0x9ce736c272ccb0d,0xacb324ce423c130,0xaca339c1309c132,0x9c2706ca304c132,0x4cb32cc9704c273,0x9c1b04c272cc130,0x4c1304c10320cf0,0xf9ce13966585f30,0x9966138367384e2,0x984e0d8261383e0,0xd82609956519ce0,0x98360984e7384e0,0x81a86d84e0981e0,0x300305826098260,0x709c1f39ce736c0,0xf39ce73908f04c0,0x736ce704c0709c5,0x304ce739c0739ce,0x709ce700c0313c0,0x449ce739c0339ce,0x39c2]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c36 : R 36 6 (readPacked [0x9ce739b6739c964,0x8be739ce7215e09,0x9cbc99ce0980e13,0x806738267380e73,0x9ce139ce7380627,0x848959ce7380673,0x304c07260843f75,0x704c99e6c59e9c1,0x0040111aaf03ac2,0x4e0ef2e08f96018,0x560184e0d826038,0x28481360393880f,0x206580e4e1fbce1,0x060189e001ce138,0x4e001d88384e098,0x39281f0841e86b9,0x39c1339c2707ce7,0x39cdb39ce42bc13,0x39ce704ce739ce7,0x09ce739ce739ce7,0x2610339ce5f4ce7,0x6384e0d831a4c13,0x599c84f826139ce,0x138365182609956,0x09956598f6139ce,0x139666192e0984e,0x0984e5982673826,0x098207622613836,0x272ccb0dc609826,0xa304c2717ce5f3c,0x1304cab2cc93390,0xab2cce704c272cc,0xe709cb330c1304c,0x1303c132cc1309c,0x1709cb304c272cc,0x304c1304c103c1]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c42 : R 42 6 (readPacked [0x14e0393e0180186,0x80e1383e03823f4,0x84e738061383609,0x8060980e0382631,0x826098260180603,0x826098261388601,0x042d1826098208d,0x04c382ac1314c13,0x09c0704c1304c07,0x04c0704c0f04c13,0x04c2739c1309cb3,0x09cb301c1304c13,0x6ec1047c1304c13,0x8fab88b89bf9898,0x359ce099ce09930,0x0739ce731c03003,0x0739ce731ce726c,0xe728ce739ce739c,0xe730ce726ce700c,0xd304c0709c5f39c,0xe700ce704ce7390,0x030412f3910739c,0xe85980be9826085,0x0e098260380e08f,0x261396609826138,0x660982099826098,0x260821e4d826139,0x4c03002e5826098,0x1c504dc802ec071,0x4c0300c27000cf0,0xd0db16c004cc2c4,0xcc0326c2c461083,0x8ce437c101fc272,0x30412f39c103]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c48 : R 48 6 (readPacked [0x17e02fae018019a,0x8260980e03823fc,0x826138061383603,0x826098260182607,0x82607826098207d,0x966098261396601,0x826099c89782613,0x39cdb09cb32c349,0x04ce430c1309cb3,0x2cce72cc1309cb3,0x09cb330c1304cab,0xfdc132cc1309ce7,0x09cb304c272cc11,0x04c1310c103f137,0x1383e13831ccc13,0xa5826738be09956,0x0984e0f826559c8,0x559467382613966,0x519ce1394609826,0x0981e099660984e,0xa984e0983613966,0x099660982608298,0xe736c2706c18e16,0xab3916304c2717c,0x272cc1309c1f04c,0x2707c132ace704c,0x1309ce709c1b04c,0x272cc1303c132cc,0x105916b09cb304c,0xd95ec1304c6f04c,0xbe03826098262e2,0x260382609808bda,0x261383e09826138,0x260830e08306098,0x20c582601826038,0xc39982609806078,0x4cab09c1f09c185,0xa1745fc132bc5f0,0x9c7704c2707c132,0x9c1f04cab29c130,0x1c1309c5b09c130,0x4c1b09cb30dc131,0x4c1329c5b18c270,0xc1304c6f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c54 : R 54 6 (readPacked [0x946138de13831b8,0x83e73826098be03,0x84e098260f80e07,0x8260381e5180e03,0x83e0380e0384e51,0x8260f80e0780e0f,0x80e0380e1383e03,0x39c1ca560380e03,0x39c9b39cd739ce7,0x01c9b39ce739c9b,0x28c0713c0339ce7,0x39c0300ce739c03,0x63ce739c073dc4f,0x03806739c904ce4,0x0180e6b80e019ce,0x039ce7380e039ce,0x0380e0180e0380e,0x18e660380e0380e,0x5f01c0f39cd739c,0x0703ce739ca304c,0x0701ce739c1317c,0xe728ce701cc328c,0x0466c0701ca301c,0x9301c1307c070bc,0x0701c0465c07391,0xaba85a301d1701c,0xae4d9366b9366b9,0x364d9ae4d9366b9,0x36739ce73b764d9,0xae279ce73936739,0x30d789e4d89e4d9,0x62a99ce27936279,0x9c1f26c11f7c9b2,0x6c99ebc2704c070,0x6c9b26c986bc072,0xac9b09c1326c9b2,0x6c0316c2704c076,0xc9b13c9b2]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c60 : R 60 6 (readPacked [0x9561383e13831c2,0x930d98264d8be09,0x8de0984e0f8262f,0x83e099564d82613,0x826138b61382613,0x8260d84e3786e09,0x8260d936278c613,0x352e5826098de09,0x26c9b35c9b26cd7,0x39c9b26cd717c9b,0x6fc9b10ce75cce7,0x26c4f26ce726ce4,0x35c4f26c4313c37,0x39c4f261bb13c9b,0x4d9364d933aa643,0x0f9364d9364db66,0xdd9364d80e03936,0x4d9364daee4d930,0x2d80eafb564d936,0x4d8be4d898e1ae6,0xf99364d89e4d80e,0x0739ce76dc13392,0x0726c5f39ce739c,0xe726cd704c9b10c,0xe339ce726c9b26c,0xe7391c704c07391,0x4c70ce704c0739c,0x36099315ece726c,0x362f89e27936039,0x366b8264d886039,0x26039364d9364d9,0xbe4d89e4d9c8e58,0x364d89e0980e4d8,0x9ce5d62e59364d9,0x91bf39ce739ce73,0x9ce76ece739ce73,0x9ce471ce704ce73,0x2ce739ce737ce73,0x4ce757ce739ce73,0x3161cb26c5b0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c66 : R 66 6 (readPacked [0xebe4d9364d9317c,0x80e138be2793612,0x936138de0989e21,0x9364c3760393627,0x3a60980eb19364d,0x93609808e789e12,0x39ce4c364d89e4d,0x01c9b2ace739ce7,0x39ce739c9b35ce7,0x13c9b26ce704c07,0x01c2707ce713cc3,0x39c272cce726cd7,0x131cf39c1301c9b,0x2789e2789936c27,0x0980e6989e2780e,0x4d89e0980e263ae,0x0384e0f89e2789e,0x4d9ae1389e4d9ae,0xb32c2f984e2789e,0xe46fc1309ce709c,0xc304c272cc132cc,0x9704c2739c271bc,0xe704cb309cb330c,0xd709c6f04c2704c,0x1311c1304c10741,0x0e0d83e2789954c,0x26038262184e378,0x2613826039364d8,0x0e2f80e1b80e0f8,0xbe2780e0980e038,0xd60380e1b80e038,0x6c0715c5f26c98c,0x4c4301c57261bb2,0x7c5f12c1326c6f0,0x41db04c0701c071,0x1c0707c0701d730,0xdc5f26c0704c070,0xc0701c5f01c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c72 : R 72 6 (readPacked [0x37e099ce739c972,0x9ce0984e739ce72,0x9ce139ce4d93673,0x9ce599ce739be03,0x9ce599ce038be09,0x3b613ae67380e09,0x2ace7392bd8b602,0x2ace739cd701ca3,0x2ac0704ce704c07,0x2cc1310c0701c5f,0x39c0704c0739ce7,0x01c0701c0717c07,0x0381ed666b01c1f,0xe180e0982609806,0x0383e0993601808,0x038be0380e1b80e,0x0e3be098060380e,0x0380e2f80e0380e,0x0380e038be0380e,0x1301d5c5f60380e,0x27041d3167b304c,0x1329c0077da876c,0xb97cc0716c0701c,0x3603806038ae2da,0x0e038be0239e2d9,0x0e0380e0180e2b8,0x060385e0380e2f8,0x0e038be03936038,0x0e0380e0380e018,0x3c0301ca4af6038,0x9c1300c0701c131,0x1c0701c0701c047,0x1c0704c1f01c070,0x1c070dc0739cab0,0x1c1f01c0701c1f0,0xc070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c78 : R 78 6 (readPacked [0x9ce13966139617c,0x956599c8e382613,0x9ce138de6182609,0x84e599864b82613,0x826138267382659,0x826083b8f384e37,0x32ce4b460988e09,0x39cd704c072ace7,0x04ce701ca32ace7,0x10c0701c5f2ac07,0x04c0739ce72cc13,0x01c0717c0739c07,0x085cb01c1f01c07,0x138de0980e08396,0x0984e0984e73826,0x0984e3b80e09826,0x0f8260996603826,0x098261380e0980e,0x0980e0983e083d6,0xe700c0726c04b96,0x0701c0717c0704c,0x1f01c0701c0701c,0x072ac9b04c0704c,0x1300c0701c1f01c,0x0717c0701c0701c,0x0e4d93140c0701c,0x0e1786e4d936098,0x0e038be038264d8,0x0e0380e083d6098,0x0e0f8262180e038,0xc60380e2f9362f8,0x9c9b01c0339ce4d,0x0c076ac0701ce73,0x11e301c0726c070,0x4c1f00c070bc070,0x7c0701c9b04c070,0x0c0701c5f01c070,0x1c0701c0701c070,0x301c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c84 : R 84 6 (readPacked [0x800f3b50ebab8b4,0x8b0f5abe038662d,0x80e73826738264d,0x17c9b04c1cb9673,0x26c9b35c9b26c13,0x26c9b26c0726c9b,0x01ce713c9b26c07,0x26c5f26c047bc13,0x26c9b26c0304c07,0x098b986c9b13c03,0x123deaf80e09826,0x0984e0980e09826,0x1236e0380e07826,0x0383e0980e09826,0xf98260182603826,0x038060d82609800,0x0715ce70030d826,0x0701c1326c0700c,0x0f01c0701c0700c,0x1301c1357c0301c,0x0701c0717c0726c,0x0700c0701c0301c,0x7b01c0701c5f01c,0x36098be03936025,0x364d8262f8de4d9,0x20f98260380e039,0xbe5980e0380e038,0x1e4d8be0381e098,0x960380e2f80e038,0x5cd726cd735c8cb,0x5c9b26c9b35c9b3,0x3cc326cd726c9b3,0x9c9b39c9b39ce71,0x6c4f26cd713ce73,0x3c9b13c987dc4f2,0xce71]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c90 : R 90 6 (readPacked [0x9364db564d9312c,0x3ee4d936d593609,0x8264d80e4d9364c,0x84e7380e279364d,0x89e4d8ee4d8062d,0x13c1304c10aa64d,0x04c1301c0713c07,0x00c1303c4f01c07,0x04c1304c9b04c13,0x04c271bc0304c0f,0x04c1326c4f09c13,0x2f9364d9ae6a643,0x4d9ae4d9ae4d936,0x6b89e4d9364d8be,0x279362f9ce61936,0x73966279ce5b956,0x27936279366b89e,0x998661993627936,0xa326c5f26c6f353,0x9b35cd726c9b2ac,0xd726c9b17c9b17c,0x4f30c9b35c9b26c,0xe732c9b39ce707c,0x6f13c2f39ce726c,0x987ec4f26c4f26c,0x0154ce713c9b13c,0x46099364d956018,0x0e4d936d58064d9,0x36039364d930ff8,0x060389e4d936099,0x364d80101849038,0x9ca0eb64d89e4d9,0x6c5f26cab09c1f0,0x4c5f2620b17c132,0x4c271bc1309c1f0,0x9c1f04cc326c6f0,0x4c271621309c130,0x4c1b09c6f0dc130,0x4c1326c4f18c270,0xc130420f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c96 : R 96 6 (readPacked [0x80e2b9364d8b940,0x95603936038260f,0x83e0394654bd603,0x80e0380e0989e09,0x80e0380e4d89e03,0x35c3cbd60380e03,0x26c5720c9b26c6f,0x26c9b26c6f26c9b,0x26cecdac9b38c9b,0x3bc6b2621b2fcef,0x13c9b13c373838f,0x85c4f26ccf13c9b,0x8be4d9ae6b87968,0x9364d9366b9362f,0x9c9f39366b9364d,0x9ce4d9ce7389e4d,0x9c6279366b89e73,0x89e4d89e4d89e4d,0x26c5735c3cb9673,0x35c9b26c5717c9b,0x08c9b26c9b26c57,0x26ce739c4f26ce5,0x26cab13ce487ce7,0x13c9b13c9b38c4f,0x4d93122ce713c9b,0x4d89e279364c9de,0x4d9364d8264d936,0x5789e0897e4d936,0x6789e4d80e4d9ce,0x030126d9364d9ce,0x0726c1f39c9b35c,0x1300c9b26c9b26c,0xe7394f739ce487c,0x0739ce739ce701c,0x339c9b13cef01c]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c102 : R 102 6 (readPacked [0x9364ca46018092c,0x9364d936039360f,0x80a8b936098064d,0x80e039362f93673,0x89e1384e4d9ce67,0x04c0300c047d64d,0x26c1f39ce54dce7,0x39c9b39ce713c07,0x01c0739c0739c9b,0x03808e6c4f26217,0x739360f9ce739ce,0x739ce279ce4d9ce,0x779ca9f93673936,0xe7281e19ce2789e,0x0739ce739c0300c,0xe713ce739c9b35c,0x056ace726cd739c,0xb95ec6b13ce486c,0x36379362b9362b8,0x764d9ae4d9364d9,0xce7389e4d83e72a,0x562786e739ce4d9,0x36279367189e4d9,0x12099ce27936279,0x453f13c1313c070,0x3c9b38c4f26c6f0,0x6cd713c4f26c9b1,0x3c9b13c9b13c4f2,0xce71]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c108 : R 108 6 (readPacked [0x89e0989e27898b4,0x89e4d89e03822a1,0x89e4d89e4d89e27,0x04c0300c04a5673,0x0dc0551c4d7bc4f,0x13c4f13c0701c4f,0x01c4f0dc4f26c9b,0x26ce313c0726cab,0x40c9b13c9b13c4f,0x4d8de4d93601831,0x4d931119364d826,0x4d9361382609936,0x138061382608d8e,0x4d9364d9ce4d809,0x6f1bc3cc364d89e,0x271bc9b1bc2709c,0x1303c5726c9b15c,0x270436f26c9b09c,0x130922b09c1303c,0x1309c130dc6f04c,0x1304c132cc1326c,0x46738067394168c,0xce7380603806739,0x46739364d9ce039,0x5e7384e37806739,0x26379ce73806098,0x267245602b5e738,0x4c5f26c5caf6358,0x4c9b15c0715c5f0,0xac0701c0f26c9b0,0x1c0f0422f04c076,0x4c070bc0701c070,0x1c5f01c0726c070,0xc070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c114 : R 114 6 (readPacked [0x806738267395172,0x9ce019ce7380603,0x9ce739364d82673,0x9ce098be039ce55,0x8be7380e019ce51,0x45e73826af9ce03,0x30cab212818b602,0x0dc0713c4f04c4f,0x0bc0701c1339c13,0x01c0701c0f13c07,0x01c0713c0704c5f,0x86c0703c0701c07,0x73826739ae55909,0x738262f80e559ce,0x0381e0395603826,0x079ce73946098be,0x098be0380e5580e,0x0380e0380e7380e,0x271b35d80e0780e,0x1317c0703c1307c,0x070923304c9b26c,0x1307c0703c0717c,0x0701c0717c1304c,0x1307c0703c0707c,0x0701c0717c2701c,0xe301c0707c0707c,0x366b9362b9ae1e6,0x362b9364d8ae6b9,0x364d9360d936379,0x360f9caa59366b9,0xce4d9ce7389e619,0x9e4d9562786e739,0x362793627936718,0xbcd70f3ad9ce279,0x6c5f15c9b35c9b1,0x6c5f26cd726c572,0x5c9b35c9b26c5f2,0x6c1f39dab26c9b1,0x9c9b39ccb26ce72,0x3c9b2cc4f0bce73,0x6c4f2623713c9b1,0x339c4f2]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c120 : R 120 6 (readPacked [0x80e039ce729012c,0x9ce03936739c9e5,0x806739ce0393673,0x9ae739ce0382627,0x80e099ee7389e73,0x07c030148896673,0x0144704c1301c13,0x01c0700c0701c03,0x01c0713c0301c07,0x01c0301c5701c07,0x478230048b01c07,0x0980e0981e57822,0x098260380e0380e,0x03826038060380e,0x03826038262f826,0x93046047360984e,0x1301c0304c07044,0x2738c1301c130dc,0x1301ce701c1304c,0x4e08e215ec0704c,0x0e08e0e1380e08d,0x260247e0984e098,0x0e0183e09826038,0x262f82601826018,0x260982613826038,0x0ce728245826098,0x9c0300ce728ce70,0x9ce739c0739ce73,0x2ce700ce703ce73,0x9247015b339ce49,0x31ac9b3]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c126 : R 126 6 (readPacked [0x9ae73946718c9b8,0x946739ce5195673,0x9ce739ce738de73,0x9ce0f9ca9d9ce71,0x9ce739ce739ce61,0x9ce558d61b9ce67,0x936739365f9c635,0x39ca89b67249e57,0x39c0301c0339c13,0x39c1339ce739c07,0x00ce728ce739ce7,0x57ce73925b39ce7,0xd6c5b2625339c13,0x739ae739666f8c9,0x6f9ce519ce55946,0x739ce2f9ce559ce,0x73b56739ce739be,0x73996739ce7383e,0x2d85e73996739ce,0x2b8b67393673966,0x5d9c92f94e4d949,0x271bce728cb3193,0x6f04c0f39ce728c,0xe739c2704c0f09c,0x132ac2707c132ac,0x132cc1309ce709c,0xe304c2707c130dc,0x1304c1339c1309c,0xce599563273304c,0x460381e078262f9,0x262f80e079ce739,0x460380e079ce738,0x56099ce0983e039,0x5e039560380e039,0x0e7380e0983e038,0x0e0380e03809378,0x6c9b26c99272958,0x8c9b26c9b35c9b2,0x6c9b26c9b26c9b3,0x3ce4edc9b26c132,0x3c989cc2704cf71,0x339c9b09c131]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c132 : R 132 6 (readPacked [0x84e0f8064d8a95e,0x8064d84e3793603,0x9364d9c60393655,0x8064d9364d80e01,0x4e93d84e0989e03,0x9ce4d84e0989e4c,0x09c1f04c111f259,0x00c2704c10c4c07,0x04c2701c0326c07,0x26c9b04c0700c27,0x09c1309c6f04c27,0x55806098a952c27,0x4d9360862e03936,0x4d936038064d8ae,0x4d84e4d93603806,0x418494f89e03806,0x3f9ce0993627931,0x26c8326c9b17231,0x00c9b09c6f26c9b,0x28c9b04c9b26c9b,0x26c13042af13c05,0xface704c1326c4f,0x4d9364d9362f800,0x4d8264d9364d806,0x098215989e02956,0x098264d89e4c63e,0x0f26c07002099ce,0x9b01c10dec0704c,0x1304c1301c0309c,0x10c9c0301c0701c,0xc1304c1301c]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c138 : R 138 6 (readPacked [0x9ce679ce739c968,0x8be378262f8de1f,0x82613826139ce09,0x966099ce7384e59,0x8219984e0898e09,0x826098261250e13,0x9c5c4e5ce44b609,0x1acaf01ce7014e4,0x54caca135304c13,0x01826079de03801,0x03821b180e1383e,0x0980e0184e4d84e,0x0380e1383e004ee,0x03826098214584e,0x2cbe60982609826,0x3f39ccf39ce739c,0xab2cc2704c0f2cc,0x0f28c2739c2704c,0xe709cb304c2704c,0x10d7c2704c0f39c,0x1304c130929309c,0x010b80e0052b04c,0x3e0182607826038,0x4e03821b980e138,0x2607826098494d8,0x21b38260380e018,0x7609826084fe038,0x4c1300cef014a08,0xac2701c1309c1f0,0x4c2701c10dec10a,0x4c0704c1304c9b0,0xc1304c130]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c144 : R 144 6 (readPacked [0x80e2789e27898d2,0x8060980e0980e09,0x826098264d82609,0x283218260982603,0x00218acc07002af,0x002a97c2788ac07,0x0b28b26c98ddc07,0x04c072fcab00c13,0x04c6f1a2472fce3,0x04290a0384a928f,0x4d8a972c68a5ce3,0x07936719364d956,0x138de0984e0f826,0x1383e0981e4d936,0x098495184e086f6,0x4d8260986e37826,0x458260982659826,0x1326c98c7c9b262,0x9b26c271bc1309c,0x2738c1309c1155c,0x9b04c1304c24a9c,0x7b04c1304cb304c,0xbe379ce099ce725,0x6e7384e59986098,0x4e5982613826725,0x9e09966099ce738,0x495d84e0984e08d,0xa609826098263b8,0x6cd726c9b26d5ca,0x6c9b37c4f13c9b2,0x6c9b26c0726c9b2,0x9c1301ce76ac9b2,0x3c9b04c0726cf0b,0x339c9b392c71]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c150 : R 150 6 (readPacked [0x9362b936ae63166,0x57e4d9364d93671,0x9e96b9364d9be4c,0x9316f9964c5b1bf,0x89e4d89e1a59679,0x89e4c59e2793161,0xc1f09c9b1b2d169,0xc2726cb309c2704,0xc9b262bf01c4f13,0xc9b26c2704c9b26,0x2ef04c0709c1326,0xc4f26c13012eb3c,0x80e02ed940ce739,0x8261384e098260f,0x9360980e098be03,0x80e098260382603,0x8262f8264d93609,0xb86098260982603,0x09c9b2cc2701c6c,0x13c4f09c2726c6f,0x262c304c9b26cdf,0x26c1326c2704c9b,0xc0c10d2c2704c9b,0x39ce713c07262fc,0x89e4d9363648afb,0x9317180e4d93627,0x936039364d8264d,0x80e0272612f164d,0x9ce2780e0393679,0x26c9b1bc2491673,0x262e326c9b13c4f,0x26c0726c9b04c9b,0x01c04e5c25e3c9b,0x39c4f01c0726cf3,0xce7]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c156 : R 156 6 (readPacked [0x8ae2f9364d8d95e,0x80e079315f93603,0x8260381e4d93609,0x80e0380e6582191,0x9560386e4d80e03,0x80e0380e5580e03,0x00c0703c27091e1,0x00c9b00c0704c9b,0x01c0301c0701c07,0x01c0701c0701c07,0x2f87e739c968c07,0x2b8be099ce038ae,0x0980e7258e7380e,0x0380e5580e739ce,0x9782603b5603956,0x0380e3b80e03821,0x0704c10b960380e,0x1f00c07032cb00c,0x0717c1326c0704c,0x04bac0700c0701c,0x5ccdc0704c1f00c,0x0701c0701c0701c,0x819ac0701c0701c,0xce038ae2f9ce738,0x0e079561f9c9679,0x5603956099ce098,0xce0980e07946039,0x0e0780e5580e739,0x0e038ee0867e098,0x42a980e0380e038,0x1c00b4c0301c130,0x4c1f00c0703c070,0x1c0732c10d1c070,0x0c0703c0701c070,0x1c04bec0701c070,0xc0701c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c162 : R 162 6 (readPacked [0x5ae0180e08f112c,0x80e0983e0380e00,0x80e0380e038b9ab,0x80e0380e0386e4d,0x80e0380e0380e03,0x00c0713c4c91603,0x01c0701c0313c4f,0x01c0701ccb01c03,0x01c0701c0726c07,0x01c0701c04ccc07,0x09821c9951aec07,0x025c96f996ae716,0x026aed464177826,0x16669c19364d826,0x2d826579660380e,0x038be2c656038be,0x026799671180676,0x9b1b3358b1a19be,0x9b01c2f0dc9b2cc,0x1307c0703c98b8c,0x0f01c5f01c9b26c,0xcb0434f04c1f01c,0x9b01c0701c0701c,0xab01c072ac070dc,0x364c57b01c0701c,0x364d9be0385e1b9,0xbe039364d826039,0x21a982603b56038,0x0e0380e0264e038,0x560380e2f9564d8,0x3cc09b60380e039,0x3c4f04c5f01c4f1,0x1c10ddc130dc071,0x6c07132f301c070,0x135f01c4f01c04d,0xc0701c3701c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c168 : R 168 6 (readPacked [0x8be038d6799a97c,0x8be038be798b609,0x80e2f80e0870609,0x5ee198262f80e1b,0x5fe0380e2f80e78,0x86e0380e038ee02,0x13c4c9660391603,0x04c0713c4f04c07,0x01c3701c0704387,0xd9c0701c5f01c4f,0x17c071330701c04,0x264b301c070dc07,0x0389e278260389e,0x0380e03821c5826,0x0380e038be0389e,0x0389e1a6118780e,0x8580e0386e038be,0xe326c9b2ac9b153,0x1309c1f04c0f26c,0x1303c9b26c271bc,0x9b09c10e9c2707c,0x0f1bc3f04c13093,0x371b3ab09c6f04c,0xb304c9b04c2704c,0x363675b04c1304c,0x360385e1b936599,0x260f80e07931cf9,0x1e038be039364d8,0x96087460983e038,0xbe1f80e0380e039,0x36038262f80e078,0x560380e5580e1b9,0x5c54b960380e039,0x6c9b35c9b15c9b1,0x9c4f26c9b35c9b2,0x93af26c1b3955f3,0x62bf13ce739c9b3,0x5c4f26c1b13c372,0xce713c9b13c9b3]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c174 : R 174 6 (readPacked [0x8264d80e03aa0e6,0x80e0984e4d94603,0x8260380e0180609,0x8261380e018064d,0x26c9b04c1f35281,0x00c1b00c0f09c03,0x00c0f01c1300c03,0x00c0300c5700c1b,0x00c0300c2704c03,0x2b8a998c0300c03,0x479366b9362b936,0x4d9364d9366b9ae,0x4d9366b9366b936,0xfb9367289e7389e,0x6189e739ce4d9c9,0x279362786e6b931,0x26c98d276627936,0x13c4f26c9b6ac9b,0x04c9b06c0726c5f,0x26c9b26c9b26cd7,0x13c9b26c9b26c07,0x26ce4f3c1301d5f,0x26c5f26ce4b1c4f,0x005cb26c9b04c07,0x2f9364d9ce01806,0x6b8064d83603936,0x739ce0193673936,0x0180e729f6739ce,0x659ce739ce727ae,0x73936279ce01809,0x9b26c0300c00b46,0x9b06c0726c5f26c,0x0326c9b26cd700c,0xe4f7c0301c9b26c,0x9b17c9b392cf26c,0x4f09c9b09c0301c,0x326c]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c180 : R 180 6 (readPacked [0x80673806018014a,0x9cab19ce279ce73,0x9c9f98064d83603,0x9ca979367393673,0x809699ce7380603,0x3525589e4c76601,0x39c0739ce739ce7,0x39ce726cd726ce7,0x393fb39c4f39c9b,0x012db26ce726ce7,0x45bbb13ce739ce7,0x9ce019ce5180600,0x806739ce739ce01,0x9ce7389e739ce4d,0x802dc5be739366b,0xcd49077e279ce4d,0xc0739ce739ce739,0xc1301ce726ce739,0xce732ce739ce739,0xc073cc9b39c9b39,0x6004abc313ce704,0xe739ce019ce0180,0xe279ce739ce0180,0xe4d9ae019ce079c,0xe79936739ce659c,0x4cd78e279ce0180,0xb35c9b15c9b15c5,0xb35c9b03c9b26c9,0x739c4f26c9b35c9,0xb393fb26c1b3956,0x7262e313ce739c9,0xb35c4f26c1b13c3,0xce713c9b13c9]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c186 : R 186 6 (readPacked [0x80e2789e2789940,0x931ff8260389e27,0x89e0980e2786e27,0x9360d80e2781e27,0x89e279366b89e09,0x13c4ca067389e4d,0x01c4f13c0713c4f,0x26cd713c4d00c4f,0x13c9b13c9b35c4f,0x35c4f13c98b8c4f,0x39c4f26c4f13c9b,0x0389e2789e2643b,0x2680e0980e2789e,0x71936278260389e,0x279366b89e27931,0x00b967389e4d89e,0x4f13c0313c0300c,0x3713c4d02c0301c,0x9b13c4f00c0713c,0x4f2639f13c4f26c,0x0326c1b01c4f0dc,0x9b13c4f26cd713c,0xce739ce739512cc,0x36739ce739ce739,0xce6f9ce739ce739,0xce739ce73996739,0x9a0393173abe739,0x5c9b15c54b462c7,0x6c9b35c9b26cd73,0x3c9b26cd726cd72,0x6ce732c9b39ce71,0x3c9b37c4f39ce72,0x6c4f263d313c9b1,0x339c4f2]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c192 : R 192 6 (readPacked [0x9364d9362b8a940,0x9366b9364d9ae4d,0x9ce73936739ce27,0x9366f89e739ce65,0x7c6279362793627,0x28ca0b367389e4c,0x393af39ce739ce7,0x39ce715ce739ce7,0x32ce738ce7393d7,0x9ccc8ffce4f6ce7,0x023df26ce715400,0x93186fa3ef26ce5,0x9364d9b64d8262f,0x836038062b89e27,0x8064d8062b82601,0x8064d8ae4d9364d,0x8020f8260389e01,0x826039ce2681e01,0x09ce7093219364d,0x28ce700ce739daf,0x17c2739ce739c03,0x00ce739c9b01c9b,0x01ce709ce730ce7,0x39ce506ce739ccb,0x03417392eb58c03,0x0f8067380190ce5,0x078ae1f80e739c9,0x01806518ae01806,0x0181e5180e559ce,0x01806519463d806,0x51806018013a826,0x019460180601806,0x9b04c9b39cd4c36,0x9b26ce739ce739c,0xe73941b39c1301c,0xd701c0303c9b01c,0x9b39c0328ce726c,0x073cce726cd700c,0xc0313ce704c]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c198 : R 198 6 (readPacked [0x89e2789e0989922,0x89e4c8221382603,0x8060789e2782603,0x9ae018264d9ae03,0x806279360189e4d,0x13c4f13c131326d,0x13c4d0542b04c07,0x13c9b26c4f04c07,0x13c9b35c0700c0f,0x26c0313c9b35c03,0x099ce545cb00c4f,0x039ce7275e019ce,0x4d826739ce019ce,0x739ce6580673936,0x73946739ce6f80e,0x77abe739ce73806,0xa0af62c83a15931,0x0739ce700ce700c,0x7b00c0315ca300c,0xe738c0300ca328c,0x7909c0328c0328c,0x0300c0300c57002,0xe168c030ec0300c,0x0e099360980e02e,0x2601836038262f8,0x0e0980613806518,0x364d80e01806098,0x4e0380601826519,0x7609826038262f8,0x4c0704c07017748,0x4c3704c2713c4f0,0x1c130dc1304c070,0x0c9b00c1300c1b0,0xc0304c130]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c204 : R 204 6 (readPacked [0x80e0980e02ef936,0x86e098262789e09,0x826138260980e09,0x82601836038261b,0x826018264d96601,0x01c9b2c26d80609,0x00c9b00c9b35c03,0x00c0328c0300ca3,0x26c4f00ca300ce7,0x00c0315c0300ca3,0x326e300c0300c03,0x519366b9366b956,0x2b9364d9364d946,0x4d9ae4d93659936,0x4d83672a767389e,0x279ce7393672866,0x4d9462786e4c5e6,0x17936279362686e,0x1339ce7352439ca,0xe739c0739ce739c,0xe739c1301ce726c,0xe739ce732ce739c,0x4f39c1301cf326c,0x1f26ca31535d0ec,0x9b26cd726ca326c,0xd726cd726c0f26c,0xe559ce713c9b26c,0xe726ce50fc9b06c,0x4f0dc98bdc4f39c,0x4f26cd713c9b06c,0x0ea857b39c4f26c,0x9e279364d9364d8,0x26018364d8062b8,0x364d8064d8062b8,0x9e2780601936099,0xce2780600896089,0x64d80e4d9]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c210 : R 210 6 (readPacked [0x80673826098009f,0x9ce098b613899d9,0x4da205f67380673,0x806018060180e02,0x836018061d80e27,0x806018065180601,0x806018065180601,0x806018013f80601,0x39ce701d5cb4601,0x04ce739c9b39d5f,0x39c1339c9b26ce7,0x39ce732c9b01ce7,0x26cd700c1300c1b,0x01c04bfc9b00ce7,0x2789e0237300c4f,0x29822c789e0989e,0x0789e0389e27932,0x279360193603806,0x4f13c4f011f5806,0x4d15c1164c4f04c,0x9910c9b01c4f13c,0x0313c9b35c0313c,0xbe4c50300c4f26c,0x062b9362b8064d8,0x9e618062b806018,0x061780600c36038,0x1e4d89e01806018,0x060180601806018,0x18]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c216 : R 216 6 (readPacked [0x9ce099ce4dab95e,0x9367380e4d8062b,0x9ce4d826739ce01,0x9ce0380e1793601,0x80e2f9ce038be01,0x80a248a981abe73,0x39c0301ce583295,0x00c0739c0315c03,0x0bc0315c0300c57,0x28c0f0fc0339c03,0x00c030028114c03,0x6a66700c0303c03,0x4d9362b9366b936,0x4d9ae4d8ae4d936,0xcb9ce279366b936,0x4d9ca319360d9ca,0x1b9318389e739ce,0x4d89e1b9362b89e,0x0236e2d89e4d89e,0xcd89e0989e2789e,0x2780e2793233822,0x2780e2781e2780e,0x4d8a9c28be27936,0x4d9ae4d9ae4d956,0x4d9ae4d8ae4d936,0x7389e4d9ae4d9ae,0x728e64d83672b3e,0x8589e739ce4d966,0x1b9362b89e1b931,0x27936279366b89e,0x4f13c4f132459ce,0x1168c4f13c4f13c,0x4f01c4f13c111dc,0x4f2630b26c4f01c,0x4f26c4f01c4f0dc,0x339c]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c222 : R 222 6 (readPacked [0x9ae378be6b9a8d2,0x956588d6599566b,0x9ae1b8d98786e55,0x132bd9561b8be1b,0x01c4f13c1301c4f,0x0dc0701c111bc13,0x01c4f01c130dc07,0x1b30f01c0701c5f,0x01c5f01c3704c37,0x5470b01cab01c37,0x6b9362b9366b936,0x4d8265580e51936,0x5180e5580e07936,0x099ce6b8260f80e,0x0380e0381e03956,0x4d89e0862602eee,0x0380e028f60386e,0x2739cb0f4e0380e,0x2726c6f39ce737c,0xe700ca339ce737c,0xe700ca339ce4f2c,0xe739c1326ce735c,0xe739c0326ce739c,0xe701ce704ce709c,0xe701cf757ce700c,0xa0e648f34ce701c,0xe300c5739ce300c,0xa300ca339c0339c,0xc300c5700ca300c,0x0306c0328c0739c,0xa300c0303c0328c,0x4700c573d49300c,0x030048700c0f004,0x361269300c0300c,0x0e098be0180e6b9,0x0e1b936019364d8,0x0e0182609836038,0x0e0180e0180e038,0xbe0180e0380e4d8,0x2e0380e0380603a,0x180e0380e029]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c228 : R 228 6 (readPacked [0x80e6b9362b801b8,0x8062b8062b82637,0x81e01806098ae01,0x80e02f0e0181e01,0x81e0181e0180305,0x826029360180601,0x80651806018060d,0x17c98cd60183601,0x01c9b35c9b15c9b,0x01c0f26c9b04cd7,0x83c1301cc301cd7,0x01c0f01c3704ce5,0x13c10c5c0701c07,0x01c0715c070dc9b,0x4d93154c0701c07,0x4d936018ae2789e,0x099360d80e0181e,0x4d8064d80e4d936,0x019ce0380b0989e,0x7292e039367389e,0xe739cd4a9e4d80e,0xd739c0739ce726c,0x0701ce726ce726c,0xe700ca326c0739c,0x9b00ce73948326c,0x4f01c0739cf357c,0x4f13c4f132952bc,0x070161f09c4f01c,0x9b01c4f13c98c7c,0x9b15c0313c07264,0x9b35c0700c0f13c,0x8b00c4f26c0301c,0x9e0389e2789e264,0x9e2780e02c46138,0x9e4d9360380e278,0x324f89e4d9ae018,0x60189e4d806279]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c234 : R 234 6 (readPacked [0x806018060180968,0x806078060189e01,0x806078060189e01,0x89e018060180601,0x81e018062b8064d,0x806018025380601,0x0bc5f26c98aa601,0x01c0306c0315c07,0x01c0715c0300c13,0x00c0f00c0f00c03,0x00c132cc0700c03,0x00c0303c0300c03,0x03806099ce545f3,0x7380e739c9d7806,0x019ce4d936739ce,0x519ce0380e179ce,0x739ce038be019ce,0xdf9c9919ce038be,0xab261b98b603802,0x0301c1326c0301d,0x0301c0701c0300c,0x0301c0728c0300c,0x0ed593154c0704c,0x060180e09936018,0x060780e038be018,0x060180e0380e038,0x060380e6b806018,0x0e0380e2f826018,0x4c4f00c04966038,0x432700c0301c070,0x1c0701c070dc070,0x3c0701c3726c030,0x3c0701c0301c030,0x301c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c240 : R 240 6 (readPacked [0x80e0989e01808e6,0x80e0380e0180603,0x9560180e0980e03,0x8060380e0180e4d,0x01ca32ac9b26281,0x26c132ac0704c9b,0x17ca301cab01c9b,0x01c0701c9b39c13,0x01c0701c9b01c13,0x739513fc0701c07,0x727f60180e01826,0x4d9ce73806739ce,0x0385e73806739ce,0x7380e2f9ce7380e,0x5980e00b8672656,0x1785e4d936366ba,0x039366b9362b80e,0x2f80e079364d826,0x4d9ce0980e6180e,0x0380e0381e02ace,0x4d8be038262f80e,0x0380e0381e0386e,0x9b57d5c40e0380e,0x5b01ce729c00f3c,0x98914d4cbc0701c,0x2726ca313c4f26c,0x9b26c9b26dab01c,0x2713c0726c9b00c,0xe713c0537c013cc,0xc9b26c0726c]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c246 : R 246 6 (readPacked [0x8062789e4d930fa,0x9364d9364db564d,0x9ce2780e4d93601,0x80e7389e038b601,0x00c076a3219364d,0x04c0301dab00c03,0x03c0301c0f04c9b,0x01c0d03c0700c07,0x034b704c0300c03,0x00c0701c0300c07,0x01c0701c0717c13,0x2789e4d93136c07,0x019364d93601806,0x2b9364c46e03806,0x278060381e01936,0x7389e038b601806,0x076a2819364d80e,0x0300c0700c0300c,0x1132c1300c076ac,0x0301c0f00c0703c,0x0301c0f00c0701c,0x0701c1300c0700c,0x9e0180e278995ec,0x060380e03806098,0x0e0380e039ae038,0x0e0780e0386e4d8,0x21998060380e038,0x0e029860380e038,0x0d516dda9842f98,0x041c8bc9b00c570,0x0c0326c9b6ac030,0x82532b257014b70,0x6c0301c0f004df2,0x2287544bb01c5f1,0xc5b014d91]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c252 : R 252 6 (readPacked [0x8027980603b5140,0x8060385e0380603,0x85e0380e0394609,0x80e089be0980603,0x8be0380e0980603,0x16d5ca060380e03,0x01c0304ce700c07,0x01c0301dab01c07,0x16c0704c0701c07,0x04c7700c0701c9b,0x01c0701c5f01c07,0x018060180e2c4b3,0x01806018060180e,0x038213780e0380e,0x078060381e4d8b6,0x0380e098060180e,0x3726dab2633580e,0x1306c9b15c070bc,0x0f26c9b04c5f01c,0x1301dab01c0f01c,0x0703c0703c1134c,0x132cc070bc0701c,0x0717c0701c9b01c,0x6e4d936ae57b01c,0x26038264d80e178,0x56038be039364d8,0x0e038226b82603b,0x0e098be5980e038,0x0e2f80e039362f8,0xdc9b6ac98af6038,0x1c1326ca301c2f0,0x3c0726c9b04c5f0,0x44db04c076ac070,0xbc0701c0703c070,0x1c9b01c132cc070,0xc070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c258 : R 258 6 (readPacked [0x81e4d9ae4d8d9ea,0x9366b9362b80e07,0x9364d8262f80e2b,0x80e6180e2f80e07,0x80aed9367382659,0x80e1780e0380e07,0x86e4d8be038262f,0x8be0380e038be03,0x26cd72635d80e03,0x06c9b15c070bc37,0x26c9b04c5f01c13,0x01cc301c0f01c0f,0x03c0703c1339c13,0x04c070bc0701c07,0x01c5f01c0f26c07,0x2e70b01c0701c07,0x4c7a60193609936,0x4d9662780e17936,0x4d9366b9364d936,0x4d93603936038be,0x0989e039364d806,0x6589e039ce018b6,0x279363b80e4d9ce,0x1339ca8b964d936,0xe739ce4f5c0339c,0x0700ce726c9b04c,0xe700ce739ccb39c,0xe728ce739ccb01c,0x3759ce739ce700c,0x5185c312d503263,0xc9ed80673826739,0xce019ce7380e739,0x06739ce73826739,0xc92d80e0385e738,0x0e2f80673946739,0x72879c99dac6738,0xae4d8d9c29c6029,0xae4d9ae4d8ae4d9,0xae4d936098be038,0x6603986038be038,0x4602a26739ce099,0xbe0385e0380e039,0x0e1b9362f80e098,0x0e0380e0380e2f8,0x18]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c264 : R 264 6 (readPacked [0x93609ab9ef808aa,0x80e0194e0180673,0x80a8c67e0380e73,0x00c9b04c9b17399,0x26c9b01c9b263e3,0x2cc9b01c5726c03,0x26cd726c9b04c9b,0x01c9b00c0703c9b,0x01ce700c5b04c4f,0x22c0726ce737c4f,0xccc9b09c9b13c9b,0xf39ce739ce73951,0x739ce739ce739c9,0x099ce73966739ce,0x519ce739ce73996,0x739ce739be7380e,0x0381e739ce51936,0x539d6d580e739ce,0x4ccd67380e2697e,0x0301c0313c4f13c,0xa301c0701c0301c,0x0701c1317c0301c,0x0703c0701c3726c,0xab01c0701c0701c,0xc301c9b01c0301d,0x19ccc0701c07014,0x0603801db9d674f,0xce038260f806038,0x460380e0380e649,0x0e038262f806039,0x0e0780e0386e4d8,0x0603b560380e038,0x0e0380a6380e038,0x9ce4d260380e038,0x1c0701c0339ce73,0x1c9b01c0301cd70,0x1c2f01c0701cd70,0x6ce701c1307c030,0x1c0717c0701cab2,0x1c0701c0301c070,0x301c0701c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c270 : R 270 6 (readPacked [0x806738067382190,0x936038060380603,0x80e1780e0380603,0x9367380e0995601,0x80e038be0180e07,0x80e0180e038be03,0x5060380e0380e03,0x39c13573eb0116c,0x2cc0316c0700ce7,0xb878301568d04e1,0x018b6098b6af958,0x2d8b6038b1de7de,0x0186609b562d806,0x739661580e17866,0x199ce6593673826,0x7380e738060381e,0x038b6579be1580e,0x5d89e2d8662d916,0xf300ce704ce72a3,0x0339ce701ce7393,0x0339c9b04ce739c,0xe737c0701c2f39c,0x0717c0339ca339c,0x5f01ce701ce739c,0x07134c95ece4d1d,0xce099ceae75b16c,0xce039ce727ee019,0xce4d9ae73806739,0x064d9ae73936099,0xce599ce0385e738,0xce739964d9ce099,0xbe039ce0180e079,0x0e7299ac9809a5a,0x6c00ffd5c4662d8,0x95ccd4c0701c331,0x316c07394d33]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c276 : R 276 6 (readPacked [0x8662d80203ab88c,0x69e2c9aeaf80e03,0x02c046467380e72,0x0025f00c0313da9,0x26c4d36d5f01c07,0x39c07395cb393a3,0x007862d8b6ae643,0x0380e0180e0180e,0x0f8060385e0380e,0x03956099ce03826,0x0380e0380e2f80e,0x038266f8060380e,0x3580e0380e03916,0x0700ce739ce7393,0x0700c0735c0700c,0x0701c0735c0704c,0x0704c1f00c070bc,0x5f01c072ac1339c,0x0700c0701c0701c,0x9301c0701c0701c,0x0e0078e018b6086,0x060380e0180e018,0x260f8060385e038,0x0e03956099ce038,0x0e0380e0180e078,0x0e038266f806038,0x0e0380e0380e458,0x0ce700ce7043498,0x0c076ac0700c070,0x0c0703c0704c070,0x4c1f00c070bc070,0x1c072ac1339c070,0x0c0701c0301c0f0,0x1c0701c0701c070,0xc070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c282 : R 282 6 (readPacked [0x86e4d8ae018a9b8,0x8ae018ae4d95627,0x8ae019362b80601,0xb560181e018ae01,0x802ef8060180e27,0x99e278060180607,0x80601806018364d,0x26cd4eb60180275,0x15c9b2ccab26cd7,0x26c9b35cd723c9b,0x15c9b35c9b26cd7,0x39c4f30c9b17c9b,0x26c0f39ccb26ce7,0x13c9b37c4f39ce7,0x13c9b15c4f0dc9b,0x2789904ce713c9b,0x0389e2789e2789e,0x279366f80e1984e,0x779360189e2780e,0x0189e4d80627932,0x0300c4f00c00a06,0x0300c4f00c0300c,0x03004eb00c0313c,0x0326c4f00c0300c,0x0335c0300c0f00c,0x26024db00c0300c,0x0a7f82209826278,0x0e0386e03826038,0x6e738060380e038,0x06038060780e038,0xf6038060780e038,0x441704c4f04c04a,0x1c0701c07015030,0x0c0704c0701c070,0x1c070dc0739cab0,0x1cab00c0700c0f0,0xc0700c0f01c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c288 : R 288 6 (readPacked [0x80e739ce019415e,0x9ce018062b94601,0x80601946518f601,0x80651806519ce67,0x806018ae005127f,0x806118060180601,0x01cab39ce7352d1,0x2ac0704ce704c5f,0x17c1f3941b39c13,0x01c0f39ce728c13,0x39c0704c5f01c07,0x03c0701c0701c07,0x559364d961aec07,0x599362b8263780e,0x6b9360980e07826,0x099ce0994603936,0x039560381e03956,0x4d80e086b60380e,0x038be0381e0386e,0x032829580e0380e,0x0328c0339c0339c,0x0300ca328c0739c,0xe492c030bc0328c,0x0300ca30028d42c,0x0700c0f00c0300c,0xde2b9ae2a34b005,0x4651956618ae2b8,0x7e078de1b81e079,0xf60781e0781e2b8,0x3c0704c5f01c4ca,0x15fb01c0301c131,0x1c3726c0301c070,0x1c0301c0303c070,0x1c0701c070435f0,0xc0301c0f01c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c294 : R 294 6 (readPacked [0x8ae0180a938015e,0x806018060180601,0x8065195e0180601,0x81e018060181e01,0x806018014980601,0x806018060780601,0x01c1317c07262f9,0x01c0701c0704ce7,0x26c0301c0701c07,0x01c0303c0701cab,0x04c7701c0717c03,0x17c0701c0701c07,0x4d93140c0301c07,0x038264d826038be,0x8d826039364d826,0x5980e0380e03822,0x4d8be0381e098be,0x0380e2f80e0381e,0x6f01c5f26c98cd6,0x0f04cd726c5704c,0x1301c9b26c1301c,0x0703c0579c1147c,0x1317cb301c0701c,0x0703c070dc9b01c,0x0701c5f01c070dc,0x56039364d981aec,0xae038ae4d936099,0x0e039560381e4d9,0x0e099ce0986e518,0x1e5587e03956038,0x3603821b180e038,0x0e0780e1b80e039,0x1c9b2634980e038,0x1c5726c9b04c1f0,0x1c5f01c0f26cd70,0x1c070452704c070,0xcc0701c0f01c370,0x1c0726c0704c5f2,0x1c0f2ac3f01c370,0xc0701c5f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c300 : R 300 6 (readPacked [0x93601936018a9a4,0x9564d8be018ae01,0x8ae018ae018ae03,0x8060389e0181e01,0x81e019460180601,0x806079367189e01,0x8062b8060183601,0x01c4f13c4c78601,0x01c4f26c070cc4f,0x26c0326c0313c4f,0x13c994ac0700c0f,0xbb826022d300c4f,0x086ce0380e03822,0x008b60180e0380e,0x13011cd8060380e,0x0701c0701c115ec,0x1301c070144301c,0x0301ce72ac0301c,0x26023eb00c0701c,0x660380e03822bf8,0x0e0386e0382602a,0xbe0180e0386e038,0xd60380e0780e008,0x1c070458b04c047,0x1c0701c0701c130,0xac0301c1301c070,0x1c3701c0301ce72,0xc070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c306 : R 306 6 (readPacked [0x9ce739ce51941b8,0x956739ca119ce73,0x9ee739ce379ce73,0x946739c67395672,0x95673946739ae73,0x9ce4d9d9b4a8673,0x86e72a8af6a2e4d,0x39cd4cd6739464d,0x01ce739c1301ce7,0x2ac0704ce704c1f,0x28c132cc072ac07,0x2ac0703c132cce7,0x39c070436f01c07,0x0dc0701c3701c07,0x0384904c0703c07,0x03821bd80e03806,0x0380e0380e2780e,0x0380e0380627806,0x0380e3f80e0389e,0x1303c0313c4ccd6,0x0300c1301c0300c,0x131bc072ac0300c,0x0303c0328c030bc,0x0303c0303c0303c,0x0335c0304c0553c,0x0300c0f00c0f00c,0x560389e279819ac,0x261b80e2789e099,0x0e1780e03826738,0x0e5580e0789e6b8,0xe60380e0780e558,0x560380e2780e086,0x0e0780e1b80e039,0x4c0f00ced2a35d8,0xcc1307c0700c030,0xac0300c0f00c017,0x8c030bc131bc072,0x5c0303c0303c032,0x3c0300c0304c055,0x0c0f00c0f00c030,0x300c0f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c312 : R 312 6 (readPacked [0x9ce7389e7398171,0x806739364d89e73,0x80e73806739ca19,0x80e619ce739ce61,0x9ca9d8060385e73,0x8064cbee726ee73,0x89e2798168ab603,0x9462789e0995603,0x80e03826738261b,0x80e0789e6b80e17,0x80e086f60380e55,0x86e0380e0380e27,0x01c249160381e03,0x01c0713c0701c03,0x0154f01c0701c13,0x01c0701c4f01c07,0x01c070dc0701cab,0x0384936c0701cab,0x0389a1b80603806,0x0380e0380e03806,0x09956038060380e,0x0780e0380e0380e,0x1d80e02aa60180e,0x4f01c0700c07092,0x0701c0701c0701c,0xab01c070437b01c,0x0701c0701c0713c,0x0e2655301c0703c,0x5e0180afb80e098,0x0e0380e0380e008,0x060381e0380e038,0x9e0380e0874e038,0x1e0380e1b80e038,0x1806038]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c318 : R 318 6 (readPacked [0x826039ce739a9ae,0x9ce0980e6b9ce73,0x85e029f6039ce6b,0x9ae739460983e03,0x80e038be0381e73,0x80e7289e03821bf,0x80e1b80a9780e03,0x00ce70034980e07,0x00c0701c0300c13,0x00c0f03c0300ca3,0x00ca304cb300c2f,0x03c3f00c0f00c57,0x03c0304c0700c0f,0x03c0300c0300c03,0x0180118c0303c03,0x0180ad380601806,0x018060180601946,0x00a0e018d601806,0x07806018014b806,0x6b00614d2601806,0x5b00c3b00c6b00c,0x0308c0300c03015,0x0328c072ac330dc,0x0303c0328c0315c,0xe30cc0303c0328c,0x0300c0300c0f1ac,0x065069300c030bc,0x065180673806738,0x06018ae0180e738,0xce7180617806518,0x065180607806519,0x4600532bb806078,0x060185e01806019,0x635d8061d806078,0x8c0339c0339c018,0x8c0301ce735c032,0x9c3700ca300c032,0x0c5700ca301cab3,0x758f00c0f00ca30,0x0c0300c0300c0ca,0x0c3b00c0f00ca30,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c324 : R 324 6 (readPacked [0x9ce73936739a990,0x9ce279ce6193673,0xa26739ce7399603,0x87e01936039ce02,0x806519ce019ce72,0x9c9c180e72ace73,0xa5600b961980e73,0x014ff13c4d0961c,0xa950b01c370cc6b,0x00c33015d114384,0x2651f0046739463,0x01c030353300ca3,0x14c415dc315b573,0x198d602a062789a,0x2a712e6a1e0386e,0x51862b591602a32,0x008ee728e600711,0x0380607802e59ce,0x0180172b0e72b06,0x018060180616bee,0xe98060181e0049e,0x018060180601802,0x007364d8060185e,0x078060180601946,0x218060194601806,0xe704c0739ce7353,0x1339c1301cab39c,0x1f01c0f01cab01c,0x0f39cd739ca304c,0x1332c0701c5f01c,0x0701c0701ce701c,0xb918c0703c070dc,0xbe0380e0380e03a,0x0e038267380e098,0x760180e0980e038,0x0e038264580e008,0x60380e1b8]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c330 : R 330 6 (readPacked [0x826078063495990,0x806018260380601,0x83e0386e0181e01,0x81e018360194609,0x81e0181e0181e01,0x806018267180e01,0xdc6018060780601,0x04cab01ce739cd4,0x39c1317c0739ce7,0x17c1f01cab01c13,0x03ce735ce728c13,0x03c072ac0717c07,0x39c0704ccb01c07,0x01c3701c0701c07,0x019ce7266b01c0f,0x039ae018060981e,0x078060194601826,0x518260f80e1b806,0x07806078060d806,0x018060182603806,0x0181e0181e01806,0xe739cd4cd60181e,0xab39ce704cab01c,0x0704ce704c5f01c,0xa304c5f07c072ac,0x5f01c0f39cd739c,0xe701c1332c0701c,0x070dc0701c0701c,0x0e03ab90ec0703c,0x9e1980e0980e038,0x6e0380e0980e038,0x0e7380e0380e038,0x0e0381e0380e038,0x1c0701c07132818,0x1c0313c0301c070,0x1c0701c0701c070,0x1c0704cab01c030,0x0c0703c0701c070,0xc07015d70]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c336 : R 336 6 (readPacked [0x8260380e0389968,0x806278060380e03,0x80e0380e0380e03,0x80e0180e0780e03,0x80e7380e0382665,0x80e0780e0386e03,0x04c031ac00cd601,0x00c0301c0700c03,0x07c070dc0303c03,0x03c0306c0328c07,0x03c0303c0303c03,0x00c0f04ce301c03,0x00c0f00c0303c03,0x09806738019ac03,0x0180e02bf601806,0x1b8060780601836,0x0d8065180e0f80e,0x038060780607806,0x018060180607826,0x078060780607806,0x1301c07011cd806,0x0701c0704c4f0cc,0x0701c0339c0301c,0x0578c0700c0f00c,0x260389e266e301c,0x22d58260389e278,0x6e3671e0380e038,0xbe0389e3780e098,0x0e1b80e0386e038,0x0e078261b8de1f8,0x0e2f80e0789e6b8,0x334980e0780e1b8,0x1c4f13c1301c4f1,0x1c0701c116bc130,0x1c4f01c130dc6f0,0xdc0701c3701c370,0x3c130dc6f0fc070,0x7c0703c4f35c070,0xc0703c070dc071]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c342 : R 342 6 (readPacked [0x89e0980e2789954,0x80e08b6e0980e27,0x89e038261b8de03,0x81e0380e1b80e03,0x8be0381e279ae03,0xe160381e0386e03,0x13c4f04c0713c4c,0x01c07135bb04c07,0x35c0704c3701c37,0x0dc0717c0713c37,0x0dc6f01c0f01c07,0x0dcd723c0703c13,0x0dc0717c0703c4f,0x27899a4c0703c07,0x0980e2789e0980e,0x0386e0380e08b7e,0x2f80e2780e0986e,0x3780e0780e0380e,0x6b91e0381e0986e,0x038be0381e2786e,0x4cc860381e0386e,0x0713c4f04c0713c,0x3701c07045c704c,0x0713c0704c3701c,0x371bc0701c0717c,0x3735c8f01c0f04c,0x3701c5f01c0f13c,0x9e2648b01c0f01c,0x260389e27826038,0x6e0380e038264d8,0x0e0380e2780e098,0x1e279ae0381e038,0x3c4cbe6038be038,0x4c0713c4f04c071,0x1c3701c07045cb0,0x7c0713c0704c370,0x4c371bc0701c071,0x3c3735c8f01c0f0,0x1c3717c8f01c0f1,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c348 : R 348 6 (readPacked [0x89e0980e2789954,0x80e08b9e0980e27,0x80e2f80e2780e03,0x80e0986e3780e03,0x80e1b80e0389e1b,0xb460386e1b87e03,0x13c4f04c0713c4c,0x01c07045d304c07,0x01c5f01c4f01c0f,0xeac0701c3703c07,0x01c4f01c130dc6c,0x01c0f0dc3f01c07,0x5580e4d9366a57b,0x03936039364d826,0x738262f94603956,0x559561f80e03936,0x4d80e099960380e,0x0380e0380e0380e,0xa339cdf39cb0e16,0xab01ca3393cb39c,0xab01ca339ce704c,0xe704c1f01ca301c,0x0701c0f01cab04c,0x1337c0757c072ac,0x0580c0722ce701c,0x40dcc0701c0701c,0xe65194659946719,0xce078365183e558,0x1aff8ae70c0e078,0x93f8af60781e078,0x9c0339ce701ce73,0x9c9b26cd704ce73,0x9ce72cc0739c033,0x0ce728ce739cab3,0x639757ce739ce70,0xc59846232]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c354 : R 354 6 (readPacked [0x946019ce51801a4,0x90e0180e7398601,0x80651806018ae51,0x8ce019ce5195601,0x946019460194651,0x8030580158c3e01,0xc2e018060180601,0x26cb301ca0d7600,0x26cd726c1317c6f,0x26c9b04c1f01c0f,0x07c0703c0717c07,0x01c0589c1339c13,0x04c5f01c0f01c07,0x01c0701c3726c07,0x4d8d9ccc0701c07,0x4d9ae4d8ae4d9ae,0x4d936098be038ae,0x03986038be038ae,0x02c564d9ce09966,0x0385e0380e03946,0x1b9362f80e098be,0x2f80e0380e2f80e,0xd726ca0f560380e,0x9b15c1307c1f26c,0x1317c0703c9b35c,0x0717c0715c9b26c,0x9b39c1307c0730c,0x0701c0728c058bc,0x5f01c1317c070bc,0x0701c5f01c3726c,0xa8dcc0701c5f01c,0x862b8ae378ae6b8,0x6e0781e51946559,0x1e078ae1f81e378,0x1ca08260781e1f8,0x9c2700c1b01c070,0x4c0704c0726c130,0x6c1301c1301c130,0x4c1304c1309c132,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c360 : R 360 6 (readPacked [0x9364d8262f93168,0x80e4d8be4d936d5,0x9364d9364ccc64d,0x89e4d9364d9364d,0x58e4cc962d80eaf,0x936039362f93672,0x17c9b01ca0c864d,0x26c9b35c9b26c13,0x26c9b2666726c9b,0x26c9b26c9b01c9b,0x9365f04c0739c4f,0x01c9b17c9b39c99,0x26c9b13c9b26c13,0x2b936379362a68f,0x4d9364d93111936,0x279364ccd64cc66,0x22cde4cc837847e,0x4c5c15ac7329933,0x279362786b2ae1e,0x26cb64d89e4cc6e,0x0f84e0394190c7e,0x139365984e13826,0x4d9331980e4d936,0x13931198264d936,0x0384e099364d936,0x4d9cb3acf33f826,0x4d89e4d9360980e,0x1307c0701780be6,0x2709c0306c0704c,0x9b04c0704c5f04c,0x0704c1301c1301c,0x1326c9b04c0328c,0x1301c1317c1309c,0x0e505f304c1304c,0x661384e4d966138,0x33759364d84e4d9,0x264d9331b8264d9,0x264d93609936138,0xcb46d2608dae138,0x3627936039364d9,0x19]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c366 : R 366 6 (readPacked [0x80e099360183140,0x80e0182608ce64d,0x8060380e02d3e03,0x80e02d460393603,0x80e02d560382603,0x01ca0c860380e03,0x26c131bc0703c9b,0x04c6f01c0f26633,0xabc1301c0f26c9b,0x01c0701c05bfc11,0x17c9b01c1317cb3,0x17c0701c0701c37,0x0784e003eb01c07,0x03826099360180e,0x0380e0380e01936,0x0980e0380651806,0x00a560380e0380e,0x1307c0301c0f09c,0x9b01c1304c9b01c,0x0301c0701c0700c,0x1301c0701c0328c,0x0701c0701c5f01c,0x364c10076c0701c,0x0b704ce018b6af9,0xab001e19780e038,0x0701c0700c11b9d,0x5f01c0701c0700c,0x131dc0726c0704d,0xc0701c0701c]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c372 : R 372 6 (readPacked [0x9364d826138b968,0x936599364ccc64d,0x80e4d80e2f9364d,0x89e039364d9364d,0x9ce02dc37384e09,0x9360389e4d9364d,0x26c9b26c109164d,0x26c9b6ac9b26667,0x01c9b26c9b26c07,0x39c0716c5b04c4f,0x26c0713c9b18c9b,0x0382609801aec9b,0x0983e0180e06c76,0x0380e2f8264d80e,0x3b80e0983e0180e,0x5d80e0983e0180b,0x0980e0380e038bb,0x0380e2f80e0380e,0x13042a980e0380e,0x0726c999ac9b26c,0x0703c9b26c9b04c,0x5f26c132623b01c,0x5b16c1301c9b01c,0x0713c9b26ce701c,0x260980154c9b26c,0x1e0380e00c7e038,0xa6038260f806038,0x0e0380e02e0608d,0x0e038260f806038,0x0e0380e03826038,0x1c1304c009b6038,0x0c1f01c0700c4f0,0x1c99a0c0701c070,0x16bf01c07016b30,0x1c0701c0704c070,0xc07016cb0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c378 : R 378 6 (readPacked [0x8264d95042111ae,0xcbb22cdeae00609,0x82602d5b3f82602,0x80e06d737b9364d,0x8be2d821304d603,0xd86038be2cd6e03,0xdbb7cdb3486995c,0x04c13002e58b602,0x03c0701c0192c07,0x01c0704c0700c07,0x046e301c1307c07,0x01c0701c0701707,0x01c0701c0701c13,0x0052b01c0701c5f,0x00c9e2d80e099ce,0x0380e0180e0380e,0x2d80e09abe0380e,0x1d80e0980e03936,0x038be0380e0380e,0x1304c00a060380e,0x0301c070065301c,0x0703c0701c0701c,0x9b16c0704c1f00c,0x0704c0701c5f01c,0xa301c0701c0701c,0xc6098be37936025,0x36098be039364d8,0xb60980e0380e4d9,0x0e0380e0387608d,0xbe038262f9663d8,0x0e038be0380e4d8,0x7c6f26c07282f98,0x7c072665b26c131,0x1c5f01c9b26c130,0x2c11b7c1307c070,0x7cb301c0701c05c,0x1c3717c9b01c131,0xc0701c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c384 : R 384 6 (readPacked [0x8be0244e0394186,0x8262f80b3d8b609,0x486038be038237b,0x80b42d1619826ae,0x80e099963b80e2f,0x80e02e160380b47,0x012f980e0386e1d,0x01c4f13c1301c4f,0x1bc0701c11bec13,0x01c4f01c3704c37,0x1bc8f01c070dc07,0x0d695a6c0704c37,0x01c3701c5f01c4f,0x73826738b953c07,0x7380e738060980e,0x739ce4d826739ce,0x73946739ce6f9ce,0x7380e2f9ce03806,0x8d80b8b9ce09abe,0x2f9366b9360c6bb,0x079364d8ae098be,0x039364d8262f80e,0x738260f80e6180e,0x0380e0380b8f936,0x2f80e0983e0385e,0x0380e038be03936,0xb309c6cc360380e,0x9b04c1f01c2f09c,0x1304c1f01c0f26c,0x1f01c0f01c0709c,0x0701c5f04c1304c,0xab01c2701c0701c,0x0701c0707c0701c,0x0e17936d593190c,0xde099362b8260f8,0x1e2f9364d8262f8,0x460980ed580e038,0x0e0380e0381e08e,0x36038265980e178,0x60380e2f80e039]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c390 : R 390 6 (readPacked [0x80e738267395186,0x9ce739ce7380609,0x9364d8267380673,0x9be0380e079ce73,0x80e019ce519ce73,0x826af9ce038be73,0x352f98b602e4673,0x39c132acb339ce7,0x39c1317c072ace7,0x2acab01cab01c13,0x01c0f39ce728c13,0x39c0704c5f01c07,0x03c0701c0701c07,0x139660383190c07,0x219364d8262f836,0x0380e138260983e,0x098260983e0381e,0x2180e0380e038be,0x038be1380e0983e,0x0380e0f80e0380e,0x3326dab26da8826,0x0357d23261bb266,0x4f00c0313c0f26d,0x4f0bc2b00c4f13c,0xcec832313c4f00c,0xcead9c8df9c9d79,0x3603abe819c8479,0x561580e4d9364d9,0xdc9b6ac9b4721d8,0xad5f48c9b5cc998,0x3c0f13c4f0bc9b6,0x0c4f13c4f00c031,0x313c031372f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c396 : R 396 6 (readPacked [0xabeb8766d5b1078,0x8061580601abe8d,0x5763b6ada846627,0x13c0300d03571c3,0xd41e313c0305c03,0x81a46afae31fb56,0xf18060185601806,0x8f57d7190dab6a0,0x4f00c2b13c03401,0x86b8c8ed5b5063c,0xe3df89e03a0049a,0xc6afae325b56d41,0x9e0185601806800,0x18]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c402 : R 402 6 (readPacked [0xabeb8c9ed5b5064,0x3760185601a000b,0x01d235c6536ada8,0xe6c030ac4f00d00,0x4ccae4db564db50,0x4da06afa464dae6,0x2789e0189e27806,0xf589e26e6627806,0x9996c9b6ac9b6a1,0x9b40d5f57c9b5cc,0x4f13c0300c4f03c,0x0313c2dcdc0313c,0xe1ddb56d41bb13c,0x36038068034e8ba,0xc3bf6ada83be019,0x6c0726da85dd175,0x1fbc4f2]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c408 : R 408 6 (readPacked [0xa2eb8786d5b5078,0x89e4d80e01a0039,0x5c3c76ada837601,0x26c0700da802d17,0xb879b2fb2064c03,0x1593603a004bab6,0xff2666326d24646,0x034dd2326d73261,0x2b13c4f13c4f26d,0x369632313c4f13c,0x36b9930fb933339,0x9e2793689a6e8b9,0x9e2789e1589e278,0xdc999ac9b4b17d8,0x4d374cc986bc9b5,0x3c2b13c4f13c9b4,0x313c4f1]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c414 : R 414 6 (readPacked [0xae62ccdec9b08d2,0xa062c136afa862d,0x8561582e159362d,0x4d1cd8539ae6615,0x5cc9882c98f4c9b,0x13c9b4dd3746c9b,0x26c4f13c4f13c4f,0xcc32313c4f13c4f,0xe39cead9c9eb9ce,0x03ad6879c84f9c8,0x0b80e4d9364d936,0xe4f6ce76517b82e,0xe428ce756ce75fc,0x9b26c0726d6341c,0xdf640b5cec2b01c,0x07570a74f1c87b3,0x31f19369a37326c,0x6e95930d9936bb9,0x9e2789e279369ba,0x9e0989e2789e4d8,0x18]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c420 : R 420 6 (readPacked [0x2f69fae1f5b2059,0xb10dce7603ab854,0xa362dae62c7dec9,0x8562dabe2c2feaf,0x8d64d9364d9360b,0x39d906e61385615,0x39d1739d73393f3,0x01c9b57d0339163,0x0ac0726c9b26c9b,0xfb9cec839b0ac27,0xa59ceaf9ceb99c9,0x2789e4dabeaf9c8,0x979364d9364d936,0xfb39d906961589b,0xaf39d5b39d73393,0x9b01c9b57d03390,0x2b0ac0726c9b26c,0x6eadae201b206ec,0x364d8d399abeae1,0x19]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c426 : R 426 6 (readPacked [0x176adae203b205a,0x6410593615abeae,0x57d5c2fd5f5c40b,0x26c9b01c25cdc07,0x6b9ae43936367ab,0x2b9366b9362b936,0x4d9ae6b9364d9ae,0x6b9364d9ae4d9ae,0xad9ce0f89e17936,0x739ce4d9ce4d9cb,0x6b89e4d83e2785e,0x4d89e4ceae27936,0x776bdac4667389e,0x0700d0758d61036,0xe313c130ac1300c,0x36a439b3db56d41,0x9e2789e27806800,0x8d6105daf6b0f18,0x6c9b02c0358d635,0xc132]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c432 : R 432 6 (readPacked [0x83673b5e73b5904,0xa0e7203e73ac672,0x8064d89e3f89ed7,0x936098be0989e4d,0x9fda03c60989e4d,0x01d0032d387441d,0xd01bb01c2b01c2b,0xafab867a70ea856,0xa83764d93615816,0x0008d5f5c6876ad,0x5104c030ac9b00d,0xe64cd164db564db,0x1e4da06afa464da,0x9e2789e01806278,0x9e0189e17856018,0xc43b6ada8466278,0x0c2b00d001dd175,0x300c4f26c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c438 : R 438 6 (readPacked [0xae67287e73b20e6,0xa06721a673aae73,0x936039364d936af,0x8561580e4d9364d,0x52d71a3d8b6a0dd,0x13c2b01c4f6a027,0xa79fa21b1ec6143,0x936a0dd856a7a2e,0x07570d74fd71126,0xced437300c0301c,0x0eaf80eb980a279,0x9e2780eaf808c98,0x06018064d806018,0xc4576a0b5806018,0x6c0357d5c36d3f5,0x32]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c444 : R 444 6 (readPacked [0xd2e4db564db5118,0xb56afa464dae64c,0x89e2780e2789e4d,0x89e1780e14f7603,0x9662789e0189e01,0x17d731769b6ad1c,0x01c4f17d5f57d23,0x0176300c0313c4f,0x00c2f00c0300c03,0x00c030bc0300c4f,0xb99ca359ced44b3,0xaf9c89d9ceaf9ce,0x2789e3f9364dabe,0x17936019364d89e,0x01933b19364d806,0x5f5c46f6a105856,0x2b00c2757d5c4fd,0xced441326c0326c,0xce9f9ceb99ca399,0x364dabeaf9c86f9,0x5e4d8064d936039,0x560185603936018,0x8d3f5c4776a0dd8,0x6c030ac0357d5c3,0x32]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c450 : R 450 6 (readPacked [0x9564d9ae4d8d9e0,0x80e0f83e4d9ae4d,0x80651806079364d,0x9ce6b8065180651,0x946018360194603,0x89e018060181e01,0xefe00ed60185e4d,0x8060180600ee600,0x2ccab35ca869601,0x28c1f2ac8728ca3,0xdecb317c0f03c1b,0x86c0f03c0f03765,0x279862789e27981,0x2b9561389e27986,0x619461393627936,0x27946558ce1389e,0x279861389e5984e,0x2789e1389bc384e,0x236a0f184e13936,0x2b400e74e1d9ab7,0x5077c0301c0301c,0x0075a76b8d6b8bb,0x0be18060380e15a,0x068bae258e36d42,0x360193601856ae3,0x6159]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c456 : R 456 6 (readPacked [0xade02e3e73b48c8,0xa060205e03abe03,0x80e018060189e03,0xaeda83c60180601,0x01d083b1df4e4b5,0xd61e301c070ac17,0x821e69daf25cd86,0xf18060180e1580e,0x6745d71326d36a0,0x0300c070ac07401,0xbeb899b6bb1082c,0x060382397ab8a7a,0x56db6a0c9806158,0x2c03400f755cf93,0xc030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c462 : R 462 6 (readPacked [0xabeb89b36fb5078,0x8060189b9ba007d,0x5c4ddb8da837601,0x00c2b01d0003d3b,0x0180e4d8b968c03,0x4d9364d8aed5b66,0x018ae2b8060181e,0x178060181e02f66,0x4d8060180601806,0x2b806018060185e,0x01b9da82d601806,0x0313d000cd4b5c2,0xf64cdd64db10fac,0xbeafa2e4dae64c3,0x262789e178264da,0x9e0185603806098,0xcdab6a1f589e018,0x5c0757c075cc05b,0x0c4f13c0740c046,0x0c0300c0313c030,0x300c030bc030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c468 : R 468 6 (readPacked [0x20eafae37bb5078,0x8560180613a001a,0x4ed71beda836e01,0x0ac0300d5f5710b,0x016ff6ad88647b7,0x0107b01d4b01d73,0x00c4f00c4f01d03,0xc437300c0300c03,0x8b80eb980b81b56,0x2780e818083580e,0x018062780601806,0xab621a580601806,0x0752c075cc05c1d,0x0313c0740c040ec,0x0300c0313c0300c,0x0b85b56ce37300c,0x081f80eaf80eb98,0x06038062780e818,0x060180627806018,0x18]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c474 : R 474 6 (readPacked [0xae62ee1ed5b512c,0x89e2fa06afa462f,0xf7e018062789e27,0x806018060180626,0x806178060189e17,0x0162b39da88c601,0x0105b01d5f01d73,0x00c4f00c4f01d03,0x00c0313c0700c03,0x00c0300c0300c03,0xb980b179ced43eb,0x818082380eaf80e,0x03806018062780e,0x01806018060189e,0x2739d8064601806,0x4b01d4701d73016,0x0300c4f01d03010,0xbb00c0300c4f00c,0x0e0181e739ce546,0x1e739ce739466b9,0x062b80607806018,0x5e018065180e738,0x065180601836018,0x5e00f46019ce018,0x06018060181e018,0x7c0739c04a06018,0x9ce701ce739ce75,0xace704ce739ce73,0x9ce715ce701ce72,0x9ce739ce5f3ce73,0x314c9b01c99e]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c480 : R 480 6 (readPacked [0x81e739b673951ae,0x9b6739ce6d9ae73,0x8ae73956739ce73,0x9ce7398e739ce73,0x98e739ce0d9ce61,0x93bd58a67393673,0x93e4d93be393617,0x35c9b1735d9cbeb,0x26cd735c9b03c9b,0x26c9b17c9b35c9b,0x26ce726c5726c5f,0x03c4f30c9b39cc7,0x13c9b13ce739ce7,0x267db13c2f267af,0x4c64339c4f26c4f,0x2b826598062b936,0x01826038062b806,0x038060d80607806,0x0181e018062b80e,0x09806018060181e,0x0181e01806018ae,0x9b263998060181e,0x0315c132cc0315c,0x030475f01c0315c,0x0700c1b06c0315c,0x0303c0300c5701c,0x0300c0f00c0303c,0x0303c0300c5704c,0x0f00c0f00c0303c,0x0e7380972c0300c,0xce039ce739ced98,0xce739364d9ce739,0x06039ce559ce039,0xce72fc603806078,0x66739ce018ae739,0xa1cd8a60180e4cf,0xcc1083c993ac136,0x0c1357c1357c135,0x0c0701c0301c4f0,0x313c0300c4f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c486 : R 486 6 (readPacked [0xabeb840a79b5096,0x80e0182601a0033,0x6a1cd80e0180e27,0x78c0757c053ece7,0x13c0740c0466c04,0x00c0301c9b00c4f,0xd41e300c0300c03,0xb3ac8883ce9ca06,0x819364d9360b816,0x135e4e141c136b2,0x1358c1061c134ec,0x0701c0704c05cec,0x0700c9b01c1303c,0xe701c0300c0700c,0xf287b586ec07017,0x33f3ac6b022e9da,0x4ce76b21d936019,0x3c0758c075fc054,0x6c0313c0741c041,0x0c4f01c0300c032,0x0c0300c0300c030,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c492 : R 492 6 (readPacked [0xa98f43e28db1864,0x6460180601a988d,0x01d730152f39da8,0x01d0301d1701d5f,0x00c0300c0313c4f,0xaf9ced443b00c03,0xd580eaf80eb980a,0x0189e2780e81808,0x018060189e03806,0x018060180601806,0x730156339da8876,0x03011a301d1701d,0x0313c0700c4f01d,0x0300c0300c0300c,0x510ec0300c0300c,0xbe03ae602ace73b,0x9e03a060233e03a,0x062780e01806278,0x060180601806018,0xf56b630b5806018,0x07e75311c62d4f3,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c498 : R 498 6 (readPacked [0x2d68bae2bdb506e,0x9360193615abeae,0x5cce560ce76a259,0x57ce456ce745ce7,0x01c9b13c9b26d5f,0x01c0326c9b13c2f,0x007b726c0326c03,0x8bae2c3b5064c07,0x4d85601abeae2be,0x5745d7162da8376,0x9b00c9b0ad5f571,0xa6afae2c9b1078c,0x060393615abeae2,0x959f39da8aa6038,0x914339d5f39d733,0x3c7f26c9b57d5f3,0x3c2f01c9b13c4f1,0x0c2f01c0326c9b1,0x1c03267bb26c9b0,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c504 : R 504 6 (readPacked [0x28eafae2d1b5096,0x8560180613abeae,0x6a119936019364d,0x57d5c48d3b5c5bb,0x00c07267edefc03,0x9dae2dfb5082c9b,0x4d85601abeae24e,0xc36a1199360180e,0x0357d5c4ad3b5c5,0x9b00c0726c29f0c,0x5eafae2e5b508cc,0x361380613abeae2,0x9da89b64d8064d9,0x1d1701d73015d73,0x0c4f01d030106f0,0x3c0313c0700c030,0x0c0300c0300c030,0xc0300c0300c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c510 : R 510 6 (readPacked [0xae602bb673b5136,0xa06020be03abe03,0x8060189e0189e03,0x806078062780e01,0x806018060180601,0x77c136223180601,0x04c1357c135cce5,0x01c0726c1357c10,0x26c1301c0704c13,0x00c0700c0301c03,0x039cb9f80986c07,0x599ce5580e09956,0x5580e099ce09956,0x1f9cbc980e5580e,0x099560380e55956,0x0380e0f80bccfe6,0xf580e1d80e2f80e,0xb324ca9ca7432a1,0xc72ccab36c932ac,0xb317cab1ecab2cc,0xfb18c7b1779f20c,0xce518062a6932a7,0xce01946519ce739,0x06018ae51806039,0x06739ce55806518,0x060780651946338,0xae019ce01806518,0x060180601806018,0x4c9b621e1806078,0x5c9b52c9b5cc988,0x0c4f13c9b57c581,0x4c030ac0313c030,0xc0b13c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe Layer4.safe c0) (chunkSafe Layer4.safe c6)) (appendSafe (chunkSafe Layer4.safe c12) (appendSafe (chunkSafe Layer4.safe c18) (chunkSafe Layer4.safe c24)))) (appendSafe (appendSafe (chunkSafe Layer4.safe c30) (chunkSafe Layer4.safe c36)) (appendSafe (chunkSafe Layer4.safe c42) (appendSafe (chunkSafe Layer4.safe c48) (chunkSafe Layer4.safe c54))))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer4.safe c60) (chunkSafe Layer4.safe c66)) (appendSafe (chunkSafe Layer4.safe c72) (appendSafe (chunkSafe Layer4.safe c78) (chunkSafe Layer4.safe c84)))) (appendSafe (appendSafe (chunkSafe Layer4.safe c90) (appendSafe (chunkSafe Layer4.safe c96) (chunkSafe Layer4.safe c102))) (appendSafe (chunkSafe Layer4.safe c108) (appendSafe (chunkSafe Layer4.safe c114) (chunkSafe Layer4.safe c120)))))) (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe Layer4.safe c126) (chunkSafe Layer4.safe c132)) (appendSafe (chunkSafe Layer4.safe c138) (appendSafe (chunkSafe Layer4.safe c144) (chunkSafe Layer4.safe c150)))) (appendSafe (appendSafe (chunkSafe Layer4.safe c156) (appendSafe (chunkSafe Layer4.safe c162) (chunkSafe Layer4.safe c168))) (appendSafe (chunkSafe Layer4.safe c174) (appendSafe (chunkSafe Layer4.safe c180) (chunkSafe Layer4.safe c186))))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer4.safe c192) (chunkSafe Layer4.safe c198)) (appendSafe (chunkSafe Layer4.safe c204) (appendSafe (chunkSafe Layer4.safe c210) (chunkSafe Layer4.safe c216)))) (appendSafe (appendSafe (chunkSafe Layer4.safe c222) (appendSafe (chunkSafe Layer4.safe c228) (chunkSafe Layer4.safe c234))) (appendSafe (chunkSafe Layer4.safe c240) (appendSafe (chunkSafe Layer4.safe c246) (chunkSafe Layer4.safe c252))))))) (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe Layer4.safe c258) (chunkSafe Layer4.safe c264)) (appendSafe (chunkSafe Layer4.safe c270) (appendSafe (chunkSafe Layer4.safe c276) (chunkSafe Layer4.safe c282)))) (appendSafe (appendSafe (chunkSafe Layer4.safe c288) (chunkSafe Layer4.safe c294)) (appendSafe (chunkSafe Layer4.safe c300) (appendSafe (chunkSafe Layer4.safe c306) (chunkSafe Layer4.safe c312))))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer4.safe c318) (chunkSafe Layer4.safe c324)) (appendSafe (chunkSafe Layer4.safe c330) (appendSafe (chunkSafe Layer4.safe c336) (chunkSafe Layer4.safe c342)))) (appendSafe (appendSafe (chunkSafe Layer4.safe c348) (appendSafe (chunkSafe Layer4.safe c354) (chunkSafe Layer4.safe c360))) (appendSafe (chunkSafe Layer4.safe c366) (appendSafe (chunkSafe Layer4.safe c372) (chunkSafe Layer4.safe c378)))))) (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe Layer4.safe c384) (chunkSafe Layer4.safe c390)) (appendSafe (chunkSafe Layer4.safe c396) (appendSafe (chunkSafe Layer4.safe c402) (chunkSafe Layer4.safe c408)))) (appendSafe (appendSafe (chunkSafe Layer4.safe c414) (appendSafe (chunkSafe Layer4.safe c420) (chunkSafe Layer4.safe c426))) (appendSafe (chunkSafe Layer4.safe c432) (appendSafe (chunkSafe Layer4.safe c438) (chunkSafe Layer4.safe c444))))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer4.safe c450) (chunkSafe Layer4.safe c456)) (appendSafe (chunkSafe Layer4.safe c462) (appendSafe (chunkSafe Layer4.safe c468) (chunkSafe Layer4.safe c474)))) (appendSafe (appendSafe (chunkSafe Layer4.safe c480) (appendSafe (chunkSafe Layer4.safe c486) (chunkSafe Layer4.safe c492))) (appendSafe (chunkSafe Layer4.safe c498) (appendSafe (chunkSafe Layer4.safe c504) (chunkSafe Layer4.safe c510))))))))
end Layer3
end Step129687Sens.B9
namespace Step129687Sens.B9
open Step129687Sens Step129687Sens.SixInputPrefix Step129687Sens.SixInputCompact Step129687Sens.MorningSuffix
namespace Layer2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book2 page2 page3 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0xef67b9b67bae990,0x938039e61d8d676,0x9de0b9ee7982e49,0x9de1d9e60b9264f,0x86e0b93e4f82e17,0x9967b82e1d93e0b,0x1d60b82e0b82805,0x3bcc746d0346d75,0x3ad1b46d0301ceb,0x01d1b46c0f3bc07,0x01ceb3bda301cef,0x01c073bcef03d1b,0x4602346d0301cef,0x01d7701cef01cef,0x0dc0746c0703d03,0x32c0701c0701c04,0x15ae9b8c0412c07,0x2f9de4992689b40,0x7999e779200da18,0x2d9d8179d80fa1e,0xaf9de7808e77b40,0xbb9d81f9de77926,0x6404829a200a09e,0x760a82191818076,0x7f08cf33cccd316,0x181fc0f08cf3467,0x233cc0f3bcf200d,0xa346c0f08cf303c,0x233ccf703cef3cd,0xf303cf303c2346c,0xa703cf34609303c,0xf303d7703cf33c0,0x942cc233cc0f08c,0x0f25c0f03c0f030,0xee4d931ccc0c2bc,0x06799ee6c13bc19,0xd6799a0630083c1,0x1e799e8439e67b8,0x369d9e679b469c1,0xe0519e67a16e7b9,0x164b9ee6e1761b9,0x80559284c17e7a1,0x1ca336cd8cd6781,0x20eb25ca31ad09e,0x6ce325c9733cdb4,0x7cf368d0b25ca33,0xccf740cf73ccf72,0x6ca336c5b0dcf33,0x6c97160ef32ca31,0xcf31]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 6 (readPacked [0x8d673a1684d62f8,0xb5e73a1673a161d,0xa1673a1673a1685,0xa16359ce8591e73,0x9ce85a107b9ce0b,0x9ce859ce85a16c3,0xa36d19ce859ce85,0x9ce1da30a7a36bb,0xb0673a3673a3083,0xa1643b468c1fe8d,0x90e738764389e73,0x986721f6439ce85,0xcd68d90e7220643,0x38cc338cc338ce0,0x3dca333cc342cc3,0x5ecf742ca336d08,0x45cff2ecf760cff,0x30c733f10f3fcf4,0x38c7330ce31cc3f,0x90cf71c10844cc3,0x6d91e6399e85a11,0x4191e63a107ba16,0x799de85a166d92e,0x7796677b0678246,0x2792e279de7624e,0x279188d89ec1a16,0x757c67789e4623e,0x8b0578f39da339d,0x9703c8f0ec6b01c,0x8b2374303c3b39c,0xe43ece703c8f01c,0x8f1ace442ce760c,0x070bc8c46c0705c,0x0723c8c47c0723c,0x0c4bc0f5dc0768c,0x044cc070bc0705c,0x4b0112b01d8301c,0x8f39c0703c8f01c,0x0723c0713c0713c,0x4e7a66b01c0723c,0x387f9e61d9de7bb,0x765d9e66d82e499,0x2e4985e599de678,0x7e1d9e09d8765d8,0xee0b8760b85e762,0x2e4f82e1e2509b9,0x8ca0c860b93e0b8,0xdc3c40c970ec8f2,0x3c3b38c9736c170,0x0c3b05c2c46c8f3,0x7c1760c2c51c385,0xac3b20c170dc172,0xac8f1314b28c171,0x305c171]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 6 (readPacked [0x9e6119e679aeb16,0x81e119e68cf2611,0x9e88b81e79a3083,0xa309181e7984679,0x8467981e779e6d1,0x9e611a361192e7b,0x86e079e67827607,0x9e67b9be079de0b,0x97e8d91e079e611,0x9e60b8d6079e679,0x81e119e607aee07,0x81e4a258a984679,0x81e0b81e07818a1,0x40d1b5d62d81e33,0x3bc073acee02d1b,0x46d0346d1b42c0f,0x3b12701cef4610f,0x01ceb3bda301cef,0x23cef03d1b03cef,0x3bcec4fc073bc07,0x27c073ac4f2ac07,0x42d1b3cc0f3bc3b,0x33c073bc1727d1b,0x3bc075dc073bc8f,0x0113301d1b01c0f,0x01c070114701c8f,0xbabbb01c1701c4f,0x2780e2590e6590e,0x8990e6590e4381e,0xd180e2780e27908,0x03818a981e6580e,0xbb8089b80e5780e,0x0381e2780e1589e,0x0385e0389e4790e,0x0380e0389e46296,0x1d8d603856278f6,0x8599e0382e0789e,0x0385e0b87e4389e,0x0389e0389e4799e,0xdb0bc98d760382e,0x9725d7705c9328c,0xa325c3b1ac8055c,0x3b27c1768c8f05c,0x1705c2c57c3856c,0xa305c630ec6b0fc,0x170fc1f23c4c58c,0xb1aec1705c6b05c,0x2e85b466d9466d9,0xd64b99e842ce679,0xb64b9466d92e518,0xe67b93e79b46859,0xe6799ee802e67b9,0x462d9466d8b61b9,0xe0b792e2c2d6659,0x1ce742d0b364ed9,0x2ce742ce742d0b3,0x5ce742ce742d086,0x9ce742ce742ce72,0x9d0b39d0b39d0b3,0x1cff39c974642b3,0x6d0739d1b46d132,0x1c4f46d1b39d0b4,0x9d1321da339d0b2,0x919321cd739c873,0x346c8739c873]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c18 : R 18 6 (readPacked [0xa1663a16639995b,0x31e85a1685a166d,0x9fe858d0d099684,0xaa0cba0e8434e8b,0xa28c236684300d6,0x338da33661a1661,0x66da16639b63e5f,0xe2b8d685a166394,0x6359e267a168592,0x67a3867b9e0e794,0x65193e2caae799e,0xe2da162d940df8b,0xccf1f3499e62d92,0xc5715c9733d0b36,0xd0b42d0b42cc723,0xcef68c8f33c8f15,0xcec74cf072c971a,0xc9f13d773bcef3b,0xc8c71c4f42c4f25,0xafa9ecef13c8f13,0x9ee1192e8c70e78,0x9de78a6e8da268d,0x9de8c3c68d9de07,0x9e6079de1192e07,0x9e6079de8da3611,0xa36079de7593e07,0x82e7593e079e611,0x9e66781e7981e07,0x81ebb8467981e27,0x81e6ba360784689,0x81e0781e07818f5,0x1acece2c9d602f9,0x1ac1724d173bc3b,0x27cef3bcf73bc3b,0x27c170bcef3ccb3,0x27c170dc9f1fc17,0x051e723d147bc3b,0x73a1276c1705c17,0x73a26724de73a16,0x73a260789e2cace,0x1192e0791e7241e,0x739ce1192e0791e,0x068660792e0792e,0x11a260651e119e6,0x0644e07a0e1045e,0x0789e4a5360781e,0x78456078b67381e,0x0781e7981e0792e,0x181e]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c24 : R 24 6 (readPacked [0x4468a3010f98970,0x9464f92e2ba28c2,0x9b909a265037e4b,0xa292053e8b9391e,0x549264668242923,0x9291b8b10d8b62c,0xda09acd8cc4762d,0x25b43c4f5d2ab44,0xd0f25c9f23c5495,0x28b68c8c9cc8c97,0xd00a8260a4d1327,0x2a899c4c9fd009d,0xc8ca0c4f2327b13,0xe85a166ca2a8713,0xe85a16d19ce859c,0xe859ce85a117f9c,0xe859ce479ce859c,0x673a16739ce859c,0xe8daee439fe73a1,0xe8c5f6739e68c86,0x68d9ce85a316f9c,0xe279c92b90ed1a3,0x673a16439ce8590,0xe7390e7258e425e,0xd0b31cc4cc68d90,0xd0b42d0862d0b31,0xd08c0d08add0b15,0xc98b54f878cff42,0x2c8b8d08b630742,0x2bcbb55c83258ba,0x2cf30d08b0cc342,0xe51a166cbe2d0bd,0xe519ce8592e679c,0x6639ce85a16d19c,0xe85a115b9ce4791,0xe859ce85916639c,0x6859ce859ce4b9c,0xe73a167391673a1,0x68c8768d9ee439f,0x18b9ce8c646739e,0x68c61e8d9ce75a3,0x64389e724be43b4,0x98f9ce8590e73a1,0x6439ce439c98590,0xd0b36c8b312e5a3,0xcc742c8b4218f22,0xce93fcef3fc8b31,0xceb3ace8c9ceb26,0xc4b0d210c6ce8c4,0xc4b22cc712c8b31,0x33ac4b22]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c30 : R 30 6 (readPacked [0x8d6079de76e12c6,0xa16739ee118764b,0x9360791e7999e73,0xa16739d6119e615,0x91e119e6079de73,0x9d6739ce119e607,0x876079de079e607,0x81e79a3685a1611,0x81ebb81e0781e09,0x81e279e66784131,0x819999ce4384679,0x81e0781e0781995,0x1acf327381c32e5,0x15cf73ad0b3ac2f,0x3cceb3ac2b26c13,0x04c133acc4cdc2f,0x04c3726c7c8532f,0x04c133ac8b0ac9b,0x85a16babb304c13,0xbb9ce7ba16d19ce,0x379ce859ce51a16,0x859d15f9ce85a12,0x85a11619ce459ce,0x859ce859ce4b9ce,0x73a16739ce859ce,0x439fe73a1673916,0x739e68c8968daee,0x85a31a99ce8c6c6,0x3390ed1a368d9ce,0x426b64389e479c9,0xa590e7390e7268e,0xd7cec60d08e52cd,0x22cc742c8b42c88,0x3fc8b31c8b22cc7,0xd9ceb26ce9431e7,0x863573aceb3ace8,0x12c8b12c4b0dc54,0x9ce85a166ca2b4f,0x9ce859ce8591663,0x9ce4b9ce85a1173,0x91e739ce859ce85,0xa167391673a1673,0xb0e8d9ee439fe73,0xa367790e279ce8c,0xa368d9ce75a31cf,0xa16439c93790ebb,0x74e7271e4389e73,0x90e7390e7273642,0x22d0b31cccbe68d,0x15c8b22cc742cc7,0x3bcfdc4c8b31c8b,0x24c4b2aceb3a58b,0x12220e8ceb3aceb,0x2239312c372235f,0x33a3ab22c4b]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c36 : R 36 6 (readPacked [0x8ae2ba16859b190,0x8ae8456e8598e47,0xb5685a164b9b647,0x9da919e1d99e677,0x4e6279de779de49,0x75e26ac68589e4a,0x3667789e4789e46,0x3bda339d0b39cf5,0x03cf339d0b01ceb,0x01ceb39d0b39ceb,0x01c8f39ce703cef,0x01cef01ceb01cef,0x03c2f3acb301ceb,0x01cef3b3c703d1b,0x0327701d7701c07,0x01cef01c4f39c07,0x01c07013bb013c3,0x73a16745cb01c07,0x099367598e7798a,0x058ae759d6799d6,0x0b93e7798e05926,0x1277e05816099d6,0x059260586e85911,0x753b60581605816,0x4b13d7739da339d,0xdb03d0b39d0b01c,0x8f01c8b392c7393,0x8f01c8f39ce703c,0xa301c8f01c8f01c,0x5f033d303d7701d,0xbb013f701cef014,0x7b01c4b01c07013,0x0339c0703c8f3c2,0x8f01c0701c4f234,0x26d073198c0701c,0x79eb98e27ad2ac3,0x11f1928e39195c5,0xd6d1919d791e2a6,0x21f8a61947d8f47,0x5627ad1ee7f1db9,0x0e47899a389e4a4,0x9742ccd3b7ce268,0x0b422ff39d0b39c,0x8f39d0b42da339d,0xe742ce739d0b39c,0xe742ce742ce722c,0x1b3cc873fce723c,0xe73ad1b40ce746d,0x1b46ce73bd1b40c,0xe721ce743c875dd,0x8713ce4f6c8732c,0x1b21ce721ce504c,0xd]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c42 : R 42 6 (readPacked [0x9d68db468d9e2f8,0x9d677b468c5968d,0xa160782e4b8d603,0x9de4799e079e68d,0x816038167792603,0xa3187a36079de03,0x80e7580e7780e05,0xa320b81e0b9e64f,0x816039de7690e07,0x80ebb80e779de03,0x80a3fa36038193f,0x80e7780e27809ef,0x776039de0380e03,0x39c8b39da339c95,0x01c8b23d77392cf,0x39d0b03c1725c9f,0x01c8f23ccf03d0b,0x01c0b01c0b233af,0x01c0b39ce703c8f,0x03c1701da301c8f,0x01c0b0149f03423,0x01c0701cef01467,0x03c8f3c28301c4b,0x13c8d28ce701c8f,0x01c4f0bc0723c07,0x8599adac0701c8f,0x7391673a167392e,0x7391e73a1684606,0x459ce85a1673a16,0x4791e2b9ce859ce,0x639ce85a10ef9ce,0x8591e679ce45a16,0x8da367990e7f9ce,0x8d9ce75a36819ce,0xbba3677a3681a36,0x659ce439ce8790e,0x279ce439c9f190e,0x79a36439ca1390e,0x1b3ad1b68d1b3c5,0x0f3bc0702d18b4d,0x073bc0702d1b46c,0xf327c073acef68c,0x0f3cd1911c0f05c,0xef24c073bced4bc,0x073bc073bc0702c,0x0f46c0f05c073ac,0xef01c0702c073bc,0x070328701d7701c,0x07013e7014bcd2c,0xfa6cc0713cef01c,0xfe439fe439fe439,0x0e079de039d6439,0x3e039de039de439,0xf607a36079de759,0x0e039de039de76a,0x2643a160389e038,0xde0389e039de779,0x0e0651e03b46039,0x0e027d6029e6438,0x5e0389e0380e038,0x6cf161d7585e028,0x630746ceb46da34,0x61cb46cef462f8b,0xcd1b3ad18c8d1b4,0x2d1b3cd1b68d18e,0x6ceb4651346d0b4,0xbc4f2cd1905d1b4,0xdd187fd1080d1b3,0x2c8cf3d1b3ad032,0x6c8d07d1b40d18f,0x922ca444f5dd190,0x43ed1451b463633,0x9c4f4645508ce4f,0x10f4433]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c48 : R 48 6 (readPacked [0xa068da068daea76,0x9de039d68c5be8d,0x9de039de8da3607,0x9de039d677b4603,0x9de7678e07a3607,0x9e64f80e7780e03,0xa3685a368181e77,0x80ebb80e4780e77,0x80e57a360381e81,0x80e0380e03809fb,0x3c56580a2d80e27,0xb8d1b3ad1b40d1b,0x46c0f3bc0702d18,0x3ac073bc0702d1b,0x3bc0f46c0f05c07,0x01cef3bc0702c07,0x3c20b01c0b13c37,0x46d0b46d0303cef,0x23ccf01c0b3bc93,0x03d0301d7701cef,0x013fb01caf46c07,0x01c4f01c0701c07,0xd190eba9db01463,0x259097590a3990e,0x2790e4381e2780e,0xbb80ed180e2780e,0xdf80a9d81a2781e,0x279294d80e03809,0x1789ab990e0381e,0x2780e0380e2780e,0x43a160389e0380e,0x0389e0389e467fe,0x039de0389e0391e,0x4b21cc321c59636,0x4f01c4b21cc321c,0x4f01c4b21c8703c,0xe703c9701da301c,0x0701c8b0153f21c,0x8f03c4f01c2b01c,0x0713c070bc8713c,0x0701c4f01c8f01c,0x9733c0702c4f0dc,0x0702c4f0dc0f13c,0x0713c0713c8d02c,0x073bc0713c0723c,0x964399643aea8ac,0x9e03896425e6439,0x9e0389e4390e078,0xa60799603b46038,0x0e027860395e068,0x9e0385627aee038,0x9e468064380e078,0x0e0380e4780e038,0x0e2781e279294b8,0x0e2790e27a16678,0x0e7780e2780e478,0xdc8768c875d5dd8,0x3c0702c84bdc851,0x3c0702c8721c0f1,0x5c0f05c0768c071,0x1c0702c0550c0d1,0x3c070ac4f5dc070,0x1c2f21c0713c0f1,0x3c0701c4f234070,0x3d7701c4f3bc072,0x3c4f252b301c2b1,0x356f21d0b01c4f0,0x1c4f2340f01c2f1,0x301c8f01c4f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c54 : R 54 6 (readPacked [0x3568598e4598990,0x9168598e45a1662,0x9162b9166391663,0x96e759d6779fed1,0x8e6759d67592675,0x8d62586e4589688,0xb96748ee4589644,0x05c6b3b4a865ce8,0x3cc0b04c9b3acc7,0x05c9f3bce8c4ceb,0x02c9324c133a483,0x02c373ac088c47b,0x24c0b02c0b02c93,0x46958cd91168c0b,0x0998e4598e0b93e,0x0a92e459164b816,0x0592604a9608936,0x2b9291b89e05816,0x2b8161b83e45816,0x0b22cc4aa605816,0x5722cc731d0b22d,0xeb3bcff421db22c,0x933acb73aceb3ac,0x4b22c4b444b73ac,0x4b224b312c3722c,0xe60433e745533ac,0x2e4f9da6d9d6759,0x16498264d9d2858,0x267582e77816498,0x111c97605926058,0x161b92605811a78,0x3cef3fcfdc42cf8,0xccb327cff3fcf07,0xdcab3bcef3c4e33,0xb48b3bc373f33b3,0x3cfd3b240a74eb3,0x5ca15aced3d4972,0x4d13]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c60 : R 60 6 (readPacked [0x3867434e74b1185,0x66e769c67464e74,0x95674906759d662,0x92675968fa3f675,0x91122a2e7491e2a,0x9d28e936459d1b3,0xae999a02839161b,0xa06783a677a09cf,0xa267999e76af18b,0x99e4f9da439de78,0x9219e6867d96e79,0xa0950a767799e77,0x9daa093e466a29f,0x9d14aa4a9595ab7,0x9de759d67981683,0x81649926099d60b,0x9d65b9e1038161b,0x9d605a0aa79d663,0x8161b8160581605,0x131b0e82a7812a3,0x451ed3a3192dc5b,0x162a4934795332d,0x0b57713c2cd5c2f,0x0d36cdac2f0d4bb,0x24c2d5ac4d29c2f,0x16c4b30c48b94c3,0x22c8b234ef12c4b,0x0dc5716c2f02c0b,0x02c3702c5702c4b,0x0dcdb1fc0b0dc0b,0x0dc0b15c0b0dc5b,0x6a7498fc0b24c0b,0x6a9e18f9962d89e,0x16ae23f95998a36,0x51859ad85e2c556,0x2c5512497e1789a,0xba6f9b86f61786e,0x16ade2799e17869,0x263926]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c66 : R 66 6 (readPacked [0x8962d810da75168,0x81608a3e0a9ee25,0x8161b8b616aee05,0x86e498162b81625,0x86e2c55e16ad605,0x8ae0586e2598e05,0x39da301d751d605,0x25d770359f395d3,0x22ce568ce703c8f,0x23ce739c0f23c07,0x01c8f01c0723c07,0x035cb03d7701da3,0x015cf015c3015ef,0x23cf09ec0701c07,0x01c4f23ce701c0f,0xb7c0701c8f01c07,0xba000ddb42dd9b1,0x478aad2b52eb92e,0xdf91ad6bbe4a3ae,0xf43e64ebced191a,0xecbeae2be300b62,0xfcb6e279294a4a2,0xff91e2791e26c0a,0xd1a166c6baf189a,0x8598e4b8d635a16,0x85a164b99e6da16,0x77b464791e2b99e,0x76c3e78c367993e,0x0989ebb9de779de,0x46c2e27a162792b,0xa0e667789e4789e,0xf7422b742da342d,0x4b68d2b5dd3b420,0x8721cc321c8730c,0x8705ce5eec8721c,0xe721ce721ce58ac,0x4321c1710c2b39c,0x432162710c8730c,0x1ed050339c4321c,0x195d81acf9cec78,0x1e9581e9d81ec18,0x0e0190e1190e478,0x0e038060380e038,0x0e0380e0380e039,0x18]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c72 : R 72 6 (readPacked [0x57e7bb1e1db419a,0xa561da761db0684,0x82e038164390e1d,0x8160380e1181e07,0x81e0789e0782e03,0x8460780e0380e03,0x80e0380e0380e03,0xb0d0b68d0b633e7,0x68d774fd0b60d08,0x21c8730cc31eda3,0x30c8721c8730c4b,0x21c8721c8730c87,0x21ce5a7c87396eb,0x0acc339ce721ce7,0x10c858bc4321c43,0x39da0f563310c87,0x392c7395a739da3,0x39d2b5dd3b39d83,0x01c8705c0321c4b,0x2167321c8721cc3,0x21c8721c8700c87,0x3966b01c0321c87,0x00c8712c8592c87,0x07c8710c8721c07,0xd0b56d1b46d1b42,0xd1a56bba887db02,0x2590e438966186e,0x42c4e4390e42cde,0xa790e4390e42cee,0x2390b20cf642c7b,0x14ca3b4c6b2790b,0x2190b1788643886,0xd07ab1d8832b90e,0xbba3165a36d1a36,0x95a36bba307fa36,0x0190e259ce01aee,0x7390e6180e4382e,0x739ce0190e4390e,0x4180e019cbcf9ce,0x019ce739ce739cb,0x7390e20c6e7380e,0xcf39da339da0eb6,0x3b3910339157392,0x4b21c0339da35dd,0xc301c8705c0321c,0x0321c8721c8721c,0xe5a2c0700c8721c,0x2301c0321c4b21c,0x8710c2321c8721c,0xc]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c78 : R 78 6 (readPacked [0x5a68db468db41c2,0xa768daee8db068c,0x80673806bba568d,0x82e019cbdf9ce73,0x90e739cb4d80e43,0x9cbdb90e7390e73,0x80e019ce7380e01,0x6833388642c7319,0x60d18b5d1b68d1b,0x4ad1837d1b5dd1b,0x39ce700ce739da3,0x21c8739ce721cc3,0x39c8739ce5a8ce7,0x39ce700c8739c87,0x682f796c433963f,0x60d18b6d1b68d1b,0x4ad181ed1b5bd1b,0x39ce701ce700da3,0x39ce721c0f39ce7,0x39c8730ce721ce7,0x1064339c87037e7,0x46da346da0bde5f,0x46d7746d83462df,0x39ce768d2b4601b,0x01c0339ce739c03,0x39ca739ce721ce7,0x01c0321ce721ce7,0x6834798c4192ce7,0x60d18b8d1b68d1b,0x4ad1801d1b4ed1b,0x39ce700ce700da3,0x02ce739ce701c03,0x29ce721cc300ce7,0x00c8739c8739ce7,0xe16671064f39c07,0x212ef21da321da0,0x21da35dd3b21d83,0x10c0310c4321da3,0x21cc1a9c4300c43,0x2165310c8730c43,0x21cc310c4321c43,0x10c4321cc310c43,0xce710c87]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c84 : R 84 6 (readPacked [0x5e643b4643b4168,0xb46bba7643b0642,0x8062188643b4643,0x8035580e0188621,0x886438864388603,0x886438862190e61,0x21da321da0fa673,0x5dd7721d83212f7,0x10c0321da321da3,0xabc0700c4310c03,0x10c4301c0310c29,0x10c8721c4321657,0x01c8705c0310c2b,0x30c4310c8730c43,0xa669321c4310c87,0xc1a10b3a117fa16,0x43a9e95a9e9da16,0x6190e6190e43986,0x439ce439ce4390e,0x219ce7390e7394e,0x3f88642ce62190e,0x359ce2190e2190b,0x0b61d08c0d0b533,0x4f4ad4f52d083ad,0xc321c8721cc321d,0x8739c8739c8721c,0x4339ce729ce739c,0x8710c859dc4321c,0x0739c432168f10c,0x0ec05f183b2eca7,0xee940f841aeeb82,0xce739ce72c5673a,0x06739ce739ce279,0xce539ce7394e72d,0x567389b539cb439,0xcb56d1642cd33cd,0xced07d348d2e439,0xc9859cad79ced19,0xce95aee9d9c8859,0x0e1182e0181e259,0x4e018464381e278,0x0e4390e4390e42c,0x06438460790e2d9,0x6b5d84606d8e038,0x0e2190e4380e00d,0x19]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c90 : R 90 6 (readPacked [0x6267bb4e7bb4a08,0xa5e7baf67baf186,0x9ce0791e7381ebd,0x8b61181e058b61b,0x92e119ce1181e47,0x91e4b8de1181e05,0x81e119cb6184607,0xd6b5f8464b81e11,0x0460792e0781e06,0x4631746da346da1,0x4601f46d774610f,0x39c0321c8b68d2b,0x39ce739ce721cc3,0xb0c8721ce701c03,0x30c0303c0b39ce5,0x21ce703c8f39c87,0x01c0339c8730c0f,0xd06bb03c41aece7,0x899098f90ed190e,0xd190ed1aee9d908,0x21886218860190e,0x038035ed9603806,0x078164388643886,0x6181e2190e61806,0x078864381e2190e,0x14c83273cd98eb6,0x2b3c0873cd573c1,0xe701ce58ac075dd,0x0f39c0f13c9701c,0x8f01c8f23c6f01c,0x0723c0723ce701c,0x05b16cb03c4f01c,0x070cc0701c0701c,0x6673b1e07ae9e0c,0x7607b060665606b,0x060389607a5607a,0x460791e0381e0b8,0x0e0380603896078,0x0e0380e0380e019,0x0e0380e0392e439,0x0e0380e0180e258,0x1d8f03d74d76038,0x3d3b03d83033332,0x1c2b03d7703d770,0x0c4301c0301c030,0x1c0701c0301c2b1,0x3c1700c070ac070,0x1c0721c8f01c070,0xc0701c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c96 : R 96 6 (readPacked [0x66e7bb467bb41ae,0xb467ba767ba3e84,0x81e478464392ed1,0x92e078464b81e43,0x81e4381e4381e11,0x89e1181e4b81e4b,0x81e0790e2184607,0x68d1b6834781e07,0x5dd1b60d18cfd1b,0x22da34ad1808d1b,0x39ce729ce700ce7,0x01c0339ce739c03,0x39ca739ce721ce7,0x39c0700c8739ce7,0x42da1186d7106cf,0x42d834234342da3,0x30c3768d2b5dd3b,0x30c8b21cc321c4b,0x21cc321c0b21c87,0xf0c8721c8721cc3,0x21ce5b6c8705ce5,0x10c2b39ce721ce7,0x10c8730c4321c17,0x39c4321c43216d3,0xdb9cec79ced0783,0x9d9cec19c9a39ca,0x4381e279ced1aee,0x4381e2780e1182e,0x1780e4390ba5846,0x0790e0390e4390b,0x06dce02e6643846,0x2190e0190b6f846,0x2363c236838590e,0x235dc2360348d3c,0x0739c235dc234ec,0x0f0cc0f01c058cc,0x0f23c0708c1701c,0x0f03c2339c2301c,0x0f01c0701c0f23c,0x5b03c0db8c0300c,0x31a9a36c7a36d07,0x3013a36afa36c1a,0x0e739ce53b46d1a,0xce7380e739ce438,0xce4390e7380e739,0x0e1182e739ce539,0x0e079ce43986078,0x6078836f806019]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c102 : R 102 6 (readPacked [0x6b643b1e43b4172,0xb46bba7643b0642,0x8860388643b4643,0xdde02fb62180e21,0xdc6438864380620,0x90e078864398606,0xd9cf36838581e21,0x22cf356cf360360,0x03c4f39d775dcf0,0x01ce701c0f13c07,0x13c0703ce703c4f,0x0dc0739c4b01c07,0x016e5bbc0723c0b,0x01c0702c0701c07,0xb9a16d1a16d08eb,0xd1aee9da16c1a11,0x6190e6190e61b46,0x6190e2790e6190e,0x4390e6190e6190e,0x8190e0b9cbef90e,0x7390e7390e479cb,0x1590e2d886159ce,0x42de62190e61886,0xa0c867388643886,0x832137721da321d,0xa321da35dd3b21d,0x4310c4310c4321d,0x07017e310c4310c,0x8710c0310c03017,0x4300c430ac8710c,0x46c64db39c4321c,0xee9f99ec1999bdb,0x866198661aeebba,0x164591b7d896259,0xee1598615916459,0x26458562585624d,0x3d831337f68d8cd,0x3d7713d775dd3f1,0x0c0310c4310c431,0x0c0300c03016ff0,0x0c030ac4b10c030,0x0c2b00c0300c4b0,0x0c8b00c2b00c4b0,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c108 : R 108 6 (readPacked [0x75e16c46d1b19ae,0xa5617a761623646,0x90e0382e0789e17,0x81e018061181e43,0x896018260181603,0x846018060180601,0x826018060180625,0x85da3633e980601,0x4ec8c47c8d6fc8d,0x2162721c8f4ad77,0x12c4b0dc0721c4f,0x02c4b21c8700c03,0x0075b0171700c03,0x00c0300c0302c03,0x00c030ac4b21c03,0xeac0300c4b00c03,0x8c7668cc368db41,0x8c11e8dade8c246,0x739cb1580ebba56,0x4380e739ce7380e,0x479ce7381e7390e,0x479ce01896039ce,0x0189673806039ce,0x00e2e06fd6739ce,0xed87d9f6337188e,0xec0bcef5dcec49c,0xe739ce730d774ac,0x4b22c0301ce739c,0xe723c0322c0300c,0xe700c0300c0b39c,0x0300c0300c4b00c,0x1936c0302c0300c,0x6e02b8603aee73b,0x5603a7603b06027,0x0e0381e0390e03a,0x2e0180601806019,0x060180601806019,0x1c075dce76835d8,0xec0760c04eec057,0x3c0721c074ac074,0x0c1300c0312c070,0x0c0300c0321c030,0x0c0300c0330c030,0x0c0300c0312c030,0x300c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c114 : R 114 6 (readPacked [0x78603aee43b414a,0xaee03a7603b0602,0x8060388603aee03,0x806018060180601,0x806439160180601,0x542f98060180601,0x48cecf1cef54d0b,0x21d534acef57cef,0x00c8721c8721c07,0x39c0322c0300c8b,0x00c8700c0300c87,0x00c0300c0300c03,0x8cc168db41a3c03,0x8dade8db068c796,0x5180ebba568c126,0x039ce7380e739cb,0x7381e739ce439ce,0x259ce039ce479ce,0x8d81bf79ce73806,0x07a16d08238f803,0x9d91ec1919e791b,0x6190e2791e95aee,0x4390e4390e2790e,0x018060189601816,0x0182600f86439ce,0x018060180600e46,0x018260185643896,0x018060180625806,0xe574ce768349806,0xe760ce45ece4f5c,0x8723ce74ad774ec,0x4b21c872166f08c,0x8721c0721c8700c,0x470379b08c0321c,0x0310c8721c01cf7,0xae73b4168c8721c,0x06722d6727b672b,0x0e73a56bba7673b,0x0e4390e42ce6438,0x1e738064390e438,0x86438a60188e238,0x64390e018]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c120 : R 120 6 (readPacked [0x7be02bb6d1b1a12,0xaee0225603aee02,0xc6e0380e03a5603,0x826018060580e42,0x806018062580601,0x80601806018135b,0x896018060181393,0x806018060180601,0x806018060180625,0xf8ce577ce763371,0x4ece43bce760ce4,0x9dc0f01ce74ad77,0x03c0721c8721c85,0x00c1301c8713c87,0x01c8700c4b21c0f,0x10c8700c4711c0f,0xd1b19b8c8721c03,0x03b06027ce02bc6,0x03a5603a7603aee,0x0180600c760380e,0x098060181602e5e,0x0180600ebe01806,0x018060181601806,0x018060180601806,0xed725eb68da0ff6,0x9b5dd544bd80f43,0x0f13c075dd28250,0x05b16699067b21c,0x0f01c872171703c,0x130173f23725d4c,0x1b00c4b11c0f00c,0x35b972b00c4b117,0x19aec4700739d57,0x06027e602bded1b,0x56020c603aee03b,0x0600c8e02f3603a,0x06018064b80e018,0x03b180b9f806018,0x060180601806018,0x060180625806018,0xdc057cda36330d8,0xcc075dc0760c04f,0x1c0739c074ac040,0x0c0300c030064b1,0x1c4700c0300c030,0x0c0300c3300c032,0x300c0300c4b0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c126 : R 126 6 (readPacked [0x7f602beed1b19a4,0x01603a7603b0602,0xc9e0380e03a5602,0x806018060180600,0x8060590e2380601,0x896018060182601,0x806018060180601,0x235fb68da0cd601,0x5dd3723d2723403,0x21c5301c8723d2b,0x00c4b00c8721c87,0x00c030173700c03,0x00c0300c0300c33,0x00c4b00c0321c4b,0x46bfed1b41b8c03,0xbbaee47b064680e,0x4380e4391e47a56,0x098064390e42cae,0x02e760189601806,0x01803b380609806,0x158964380601806,0x8ce160180601806,0x604cd817360368d,0xc35dd280d03b5dd,0x4b006bb11c05d1c,0x0312c030175300c,0xcdb4c2700c4b00c,0x01b7c0300c4b006,0x2b0cc030076700c,0x0ed1a81aec0300c,0xeebba7627b0626c,0x860388627aee27a,0x0602eae01806218,0x860185601806018,0x060180615806018,0x960188614de37b8,0x848980601856018,0x0c8d02c8d65d0b6,0x3c8f4ad774ec8f6,0x0c8713c8730c871,0x2c0302c8721c873,0x9c0312c0312c031,0xcc0304c01fec873,0x0c0300c0325c01d,0x0c4b00c2b21c4b0,0x0c0300c4b00c2b0,0xc0300c4b0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c132 : R 132 6 (readPacked [0xb02c8b366db4140,0x89e35a56bba8e35,0x91e258962d89e61,0x816058164aede4b,0x81605896158b61b,0x42da1046058161b,0x23d832340f2358f,0x21c4f23d2b5dd3b,0x21c8730c8701c17,0x00c0304c0302c87,0x00c0b01ce700c4b,0x00c030077700c13,0x12c0302c8700c03,0x00c0300c030ac03,0x85a166669300c03,0x8598ed1b5e458ae,0x4598e458ae85a16,0x059dbc99166398e,0x7592625956759d4,0xa189685896759d6,0x25913c58963d913,0x97634619d625916,0x9760c945f4111ac,0x4b01c975dd774ec,0x0f16c0713c859fc,0x4f01c8712c8730c,0x0713c8713c0703c,0x4603c0f01c0702c,0x0701c0b017ff03c,0x4317c0f01c4b01c,0x070179701c0721c,0xee848de85b4230c,0xeebba7685b06842,0x9e439866190ebba,0x0e43986618f6438,0x9e439864390e619,0x4e439ce43896438,0x0e059ce5390e739,0x962190e219ce739,0x864389e2185642e,0x3da0dc673886438,0x3d830316f214770,0x3d7703d7703d770,0x0c0701c0710c030,0x0c8701c0301c430,0x1c0701c07017970,0x1c0b21c4303c070,0x1c0701c0730c030,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c138 : R 138 6 (readPacked [0xaee028fed1b19d6,0xaee03aee0226e03,0x8060388603aee03,0x80601803d0d7e01,0x806018060180601,0x806158067391601,0x916018060181601,0x806018160180601,0x5541520cf3683ad,0x4ccf028cf04ecf3,0x25c073968301d7f,0x1bc0703ce703c4f,0x23ce701c0f23c97,0x01c8f01c8f39c07,0x01725e8c0f13c07,0x01c1b01c0701c07,0xbb9da43b46c670b,0x959d81f9d89f9de,0x039ce739ce61aee,0x619ce0189645806,0x7391e01916019cb,0x7380601806059ce,0x018060180625806,0xa4e160181601806,0x573cd890648f3cd,0x075ed2f3c0a73cd,0x0703c8f01ce5a1c,0x0f39c0f23c9739c,0x4b01c8f01c8f01c,0x29eac0f23c0739c,0x0702c0701c07017,0x266db4936c05e9c,0x5ebdaae35b120e9,0x962d89e6189e35a,0x164af5e4b91e258,0x96158b61b816058,0x83d581605816058,0x0c0c5642126c0f6,0xdc0c2ac0f55c0c5,0x1c0f13c05a2c0f5,0x1c0703c0703ce70,0x1c8f00c0701c070,0x2c0701c0302c070,0x17b301c0701c030,0x1c0301c0b01c070,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c144 : R 144 6 (readPacked [0x2be0293ed1b19ea,0x08603abe0228e02,0x80e7390e03aee02,0x806018060189601,0x90e038060180601,0x806018160180645,0x806018060189601,0x806258060180601,0x28d936433580601,0x4ec8c52c8c58c8d,0x21c8721c8f59d67,0x21c8700c4b00c07,0x00c03017b300c03,0x00c0b00c0300c03,0x12c0300c0b21c4b,0x5992ec687300c03,0x9d9287992ec084a,0x42d1e0392ebbaee,0x2790e0381e2780e,0x0990e6181e2d80e,0x0380e0580e2781e,0x4780e0381e2381e,0x0780e0580e0580e,0x0380e0b90e218ee,0xa3632bd80e0389e,0x075dc0760c052fd,0x075dc075dc074ec,0x0300c0300c05f2c,0x0300c03006e300c,0x0300ce722c0300c,0x46c65cb00c0300c,0x0ebb80ec180a63b,0x0ebb80ebb80e9d8,0x06018060180beb8,0x060180601806018,0x067391601806018,0x360180615806018,0x3d810d4fb68da11,0xdd28380e75dd745,0x0ce739ce739cc35,0x0c0339cc339c030,0x9c8f0079f00c033,0x0c4b00c8b39cc33,0xac0300c4b00c0b0,0x0c030074f00ce5b,0x2c030ac01edc030,0xc030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c150 : R 150 6 (readPacked [0xb021c9fe79b421c,0xa560a1b60baae0b,0x8060780e7380e0b,0x8060181e4b80e01,0x80e478060581601,0x806258060581e2d,0x806058161b80605,0x806018060781601,0x816018160180601,0x0f50303da0d2601,0x030d303d5703d81,0x0169303d77030af,0x03c8f01c0701c0f,0x01c0701c0f39c07,0x017a70171f01c07,0x02c05f1c0701c07,0x83b46c687301c07,0x6baee9d8cec0882,0x2ed2e038cebb8c8,0x0388e0381e1980b,0x038360381e1381e,0x1394e078b60391e,0x038160391e07826,0x03816038160391e,0x0380e2384e3b81e,0xf36843980e0385e,0xf34ecf36044542c,0x9b01d774acf033c,0xe701c0f23c07396,0x0703ce703c4f01c,0xe712c0723c0723c,0x0723c0702c0723c,0xcb03c8f01c0702c,0x0701c2f01c05cb7,0x1a26c070cc0702c,0xee79b0224a1e79b,0x0ebbaee7819679a,0x0e0791e039cb4f8,0x867381e4b80e738,0x0e4780e4780e079,0x1e099ce5381e2d8,0x0e0580e0580e478,0x0e0380b98fb6078,0x0e1980e0580e478,0x0d1944d1b683fd8,0x1d182dd1b5dd1b6,0x9ce721d774ad181,0x1ce710ce728ce73,0x9ce70072339ce72,0x96db01ce7007af3,0x9c0723ce701ce73,0x975339c03397c33,0x3017f309c033]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c156 : R 156 6 (readPacked [0xb0228a36d1b41d5,0xae85817ebbaa8a9,0x88364d56bbaeebb,0x8561380612f4621,0xf63aae6b76f5601,0xe060384be38ee00,0x80bf99ce02e0e72,0xfa672f9e0180e05,0xb022aa3e07b41fe,0xaee0618607aee07,0x85e02d5e07aee07,0x8060380e0780e07,0x80e0380e0181603,0x85e0180e0380b9d,0x80e0791e0380e03,0x80e0580e039cbf9,0x6341180e0391e01,0x5dcef60ced48da3,0x30d774acec1dcef,0x00c0339ce739ce7,0x00c0322c0301ce7,0x39cc339c8f00c8b,0x00c0b00c4b00c8b,0xd6c0339c0300c4b,0x0ac0300c0300c01,0xd1b1986c0302c03,0x03aee03b0602a4e,0x03a5602096020de,0x73806018060184e,0x0180600ec60180e,0x00dae0380601806,0x018560180601806,0x594ada363411806,0x141cc174ec17604,0x0f0166311c174ac,0x0301c0700c0b00c,0x0723c0302c0300c,0x0312c0322c0705c,0x0302c0302c0302c,0x031dc0f00c0302c,0x0300c0b00c0300c,0x0676a5ed1b1a12c,0x56760d677a7677b,0xce739ce73986bba,0x06039ce01916019,0x1e0191601806258,0x960181673986739,0x060181601916018,0x0601803af806738,0x060580615806018,0x18]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c162 : R 162 6 (readPacked [0xb022ea6679b1a12,0xa560a0ce0baee0b,0x8060780e739ce0b,0x8060392e0380605,0x91e018160180661,0x896019160382e03,0x806018160181601,0x806018060180607,0x806058060580605,0x60c054fce768371,0x4ac0414c075dc07,0x00c0310c075dc07,0x00c0310c0700c03,0x00c0300c0300c03,0x00c030077300c03,0x00c0302c0300c03,0xd1b19eac03007f7,0x03aee03b0602a86,0x03aee03aee020ae,0x018060180e01886,0xb3806018062180e,0x018060180601803,0x019ce0180601816,0x158060180600eee,0x258060181601806,0x176046151da3634,0x175dc1404c174ec,0x0300c0f0166701c,0x0b00c0300c0701c,0x8b01c1701c8f00c,0x0b00c0b00c1300c,0x0b00c0b00c0b00c,0x0b00c031dc0f00c,0x4b00c0302c0300c,0x2ec08caa59e6c68,0x2ebb8280782ebb8,0x060181e039ce038,0x06098060382e038,0x2e0391e01816018,0x160182601916038,0x1e0181601816018,0x160180601806018,0x760181601816018,0x3d831355f68da12,0x3d7713d775dd3b1,0x0c0310c4310c431,0x0c0300c03107e70,0xac0310c2b30c030,0x0c4b00c030ac49d,0xec0302c0300c2b0,0xdc030ac430acc31,0x2c0302c030ac4b0,0xc0302c030ac031]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c168 : R 168 3 (readPacked [0xb0626ac6d1b1a26,0xaee27aeebba7627,0x806218862188627,0x8060180602fd601,0x856258062180601,0x806018062580601,0x886159863d80605,0x806158961b80615,0x806158062580605,0x5bda3633ad80605,0x5dd7757c4f60c4d,0x10c4310c4f5dc4f,0x00c05fcc0300c43,0x00c4300c0300c03,0x00c4b00c030ac4b,0x30c7b00c0b00c03,0x12c7b00c0b10c2b,0xb9a16c67d300c2b,0x2fa16afa16c1a10,0x4398643aee95a00,0x2190e4390e2590e,0x439862190e25986,0x1b8867394e45886,0x7392e219ce4591e,0x2190c0788643886,0x184e1390e2190e]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe Layer3.safe c0) (appendSafe (chunkSafe Layer3.safe c6) (chunkSafe Layer3.safe c12))) (appendSafe (appendSafe (chunkSafe Layer3.safe c18) (chunkSafe Layer3.safe c24)) (appendSafe (chunkSafe Layer3.safe c30) (chunkSafe Layer3.safe c36)))) (appendSafe (appendSafe (chunkSafe Layer3.safe c42) (appendSafe (chunkSafe Layer3.safe c48) (chunkSafe Layer3.safe c54))) (appendSafe (appendSafe (chunkSafe Layer3.safe c60) (chunkSafe Layer3.safe c66)) (appendSafe (chunkSafe Layer3.safe c72) (chunkSafe Layer3.safe c78))))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer3.safe c84) (appendSafe (chunkSafe Layer3.safe c90) (chunkSafe Layer3.safe c96))) (appendSafe (appendSafe (chunkSafe Layer3.safe c102) (chunkSafe Layer3.safe c108)) (appendSafe (chunkSafe Layer3.safe c114) (chunkSafe Layer3.safe c120)))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer3.safe c126) (chunkSafe Layer3.safe c132)) (appendSafe (chunkSafe Layer3.safe c138) (chunkSafe Layer3.safe c144))) (appendSafe (appendSafe (chunkSafe Layer3.safe c150) (chunkSafe Layer3.safe c156)) (appendSafe (chunkSafe Layer3.safe c162) (chunkSafe Layer3.safe c168))))))
end Layer2
end Step129687Sens.B9
namespace Step129687Sens.B9
open Step129687Sens Step129687Sens.SixInputPrefix Step129687Sens.SixInputCompact Step129687Sens.MorningSuffix
namespace Layer1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book1 page1 page2 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0x4365b9a65b989b8,0x9900d9663390656,0x0462b9065a03e59,0x0665198e499a656,0x056499964e06e50,0x86e339061b98e48,0x05e1b878120765b,0x22cc4da64986e2a,0x1a06c290d811cd0,0x1c0b32c0532bc78,0x2ecd32b0932bc78,0x300f41e0bc15cc4,0x32cc42a0c425098,0x34104200cc17064,0x2d0d42bc74270a0,0x87209e3c0904631,0x87c0f8780b0760e,0x61c108800c07e1b,0x4cd3343cfd0841c,0xf01b320681bcd33,0xa15b1ccd32ecc72,0xa15f2a11b2ac2b2,0x513c95cab2acab2,0xa1472a14058cab1,0xa1205329c4c14b2,0xa12c54ca849c6b2,0xd0f54e1544dc684,0x1c1c0772dcd32dc,0x7334cd331cbf2d0,0xab13c772a11b13c,0x5b2ac4f13c771fc,0x972317725c57232,0x1b2316b23c945bc,0x5b1fc2f16c7f0bc,0x8f0bc4f0b1645cc,0xfe6999e51989eac,0x765197e519903c0,0xae458e62b876639,0xae058565591e0f8,0x06459164b91e0f8,0x160582e4591e3a3,0x3e2b8160d8ae1d8,0x16042f0bf92e278,0x1816058]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 6 (readPacked [0x10e5b99e5b9a1dd,0x9a66397e5b99040,0x89e4a2465444669,0x8b63f89e3b95093,0x4d65589e2d8fe27,0x92e4633e4b8ae46,0x8361991e47950cb,0x85e27858c633617,0x65622e699a1e0c9,0x66397e560465612,0xe54236558ee6397,0x63995655956558e,0x6424f6443762185,0xe4390e4237e438a,0x0d9841519561190,0x6218462036e1188,0xcc734cd0e164384,0xcbf27cc82509b27,0xc5723c7731cbb27,0xc2b25c8f2ac8f05,0xc8f21c8704c5301,0xc0701c871c1cf05,0xc1314c0706cab13,0xc0701c07011c472,0x1408622669999e7,0x97663978139904e,0x3b88e240ed8ee63,0x886142c8f225096,0x3de2036e21880d9,0x408e18a0f8510bc,0x31e103c0fc388fa,0x4062184610410fe,0x86d96668783d610,0xe5f966659602014,0xe542b63998e5d98,0xe558ee2389e3b88,0x64791623856238e,0x6259163191e5255,0xe3789e139164591,0xe138890f84e0c3b,0xcd3333d59111388,0xc900ac93310a837,0x13322cc72ec9331,0xc871cc0b15c8b1d,0xc032316b22c0714,0xc848cc0b2222f21,0xc8f00c0312c4b01,0xc0312c03061e08a,0x300c4b00c0300]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 6 (readPacked [0x078561c669999e0,0x98e6397e2a05e2a,0x8fe238e89b88e2b,0x88e02366218e605,0x4860447e2180627,0x806018960053602,0x8412389e0185601,0x806158060d81e21,0x2c0e72cccce6601,0x31cbf2c0172ccc8,0x1fca857c4731cbb,0x11c772ac4713c77,0x23ca723c8b2ac73,0x22c4b22c6322c8b,0x11c2479c6f13c27,0x22c271124b09c1b,0x64168759a666733,0x5d9265f92663926,0x0191e442764598e,0x438162b9113390e,0x258062580e29909,0x0180e4381645806,0xf4498c980601896,0xf98060d89601800,0x33320bc3ccd3343,0xc72e00c04cc7300,0x8c5dc885016322c,0x6f23c74601bb22c,0x8b18c888bc8b232,0x288ec8b181d075c,0x732319f11c888dc,0x1b222748fc447b2,0x69999e89726311c,0x639881b990601ee,0x525566397002016,0x4237e422de5228e,0x4390e3839e444de,0xc23164d8c642466,0xca51e438e643890,0x48486203e9038b8,0xe14f9418b953909,0x24cc8310fb34ccc,0x31cbb2400324cbf,0x21c0323c8852c8b,0x12c4b01c8702c8b,0x12c8f1fc8b18c03,0x17c8f00c871cc03,0x06c0300c03001fb,0xc00a5c03]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c18 : R 18 3 (readPacked [0x990662063f9a1ea,0x98e1b9766397e1b,0x8461784e3584e1b,0x8062651e2788e11,0x8460985e0d86601,0x806018360185601,0x8460c419098060d,0x8060d806158060d,0x41cd3333bd80625,0x31cc72f03b320d0,0x1b1531bcc731cc7,0x1717c9cc2308173,0x7f19b0422b171cb,0x04c2091c1308208,0x6b1a06ac130624f,0xa9c231cc13061a4,0x9a6667825312c10,0x98e6386e641a885,0x2a91386e6386e63,0x8113b8460185e12,0x8060d8060180949,0x856018410182617,0x8060d8060d89601,0x8410b8215385e3f,0x1806158060d]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (chunkSafe Layer2.safe c0) (chunkSafe Layer2.safe c6)) (appendSafe (chunkSafe Layer2.safe c12) (chunkSafe Layer2.safe c18)))
end Layer1
end Step129687Sens.B9
namespace Step129687Sens.B9
open Step129687Sens Step129687Sens.SixInputPrefix Step129687Sens.SixInputCompact Step129687Sens.MorningSuffix
namespace Layer0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book0 page0 page1 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 1 (readPacked [0x828020160f83126,0x056098160981801,0x0780f8080806806,0x09016088100800a,0x0a019800120980c,0x1c]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (chunkSafe Layer1.safe c0)
end Layer0
theorem final : ¬Possible full target (MorningSuffix.rootState 9 2) := Layer0.safe 0 _ (by decide +kernel)
end Step129687Sens.B9
namespace Step129687Sens
theorem coreLower : ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 5 (fun x : Fin 5 → Bool => (2956062848 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  MorningSuffix.exactLower B8.final B9.final
end Step129687Sens

namespace Step129687
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def big (x : Fin 6 → Bool) := (12649502006177472640 : Nat).testBit (tableIndex x)
def core (x : Fin 5 → Bool) := (2956062848 : Nat).testBit (tableIndex x)

def parentCircuit : Circuit := ⟨[⟨.or, [1, 3]⟩,
  ⟨.or, [0, 4]⟩,
  ⟨.not, [7]⟩,
  ⟨.or, [8, 6]⟩,
  ⟨.and, [0, 2]⟩,
  ⟨.or, [10, 4]⟩,
  ⟨.or, [11, 5]⟩,
  ⟨.and, [2, 5]⟩,
  ⟨.not, [13]⟩,
  ⟨.and, [0, 4]⟩,
  ⟨.or, [14, 15]⟩,
  ⟨.and, [9, 12]⟩,
  ⟨.and, [17, 16]⟩], 18⟩
theorem parentUpper : HasCircuitSize 6 big 13 := by
  refine ⟨parentCircuit, ?_, by decide +kernel, by decide +kernel⟩
  simp [FanInTwo, parentCircuit]

private def restrictFirstPerm : Fin 6 → Fin 6 := ![0, 5, 1, 2, 3, 4]
private def restrictFirstPivot (x : Fin 6 → Bool) := big (x ∘ restrictFirstPerm)

theorem restrictFirst {s : Nat} (h : HasCircuitSize 6 big s) :
    ∃ t, t + 1 ≤ s ∧ HasCircuitSize 5 core t := by
  have dep : ∃ x : Fin 6 → Bool,
      restrictFirstPivot (Function.update x (Fin.last 5) (!x (Fin.last 5))) ≠ restrictFirstPivot x :=
    ⟨(fun i : Fin 6 => (3 : Nat).testBit i.val), by decide +kernel⟩
  have nc : ∀ b : Bool, ∃ y z : Fin 5 → Bool,
      restrictFirstPivot (Fin.snoc y b) ≠ restrictFirstPivot (Fin.snoc z b) := by
    intro b
    cases b
    · exact ⟨(fun i : Fin 5 => (0 : Nat).testBit i.val), (fun i : Fin 5 => (7 : Nat).testBit i.val), by decide +kernel⟩
    · exact ⟨(fun i : Fin 5 => (0 : Nat).testBit i.val), (fun i : Fin 5 => (3 : Nat).testBit i.val), by decide +kernel⟩
  have hp : HasCircuitSize 6 restrictFirstPivot s := Step112792.PermInputs.relabel_size restrictFirstPerm big s h
  obtain ⟨t,ht,hc⟩ := Step112792.gate_elim_at false 5 restrictFirstPivot s dep nc hp
  have spec : ∀ y : Fin 5 → Bool, restrictFirstPivot (Fin.snoc y false) = core y := by decide +kernel
  exact ⟨t, ht, funext spec ▸ hc⟩

theorem exact_of_core (lo : ∀ t, HasCircuitSize 5 core t → 12 ≤ t) :
    HasCircuitSize 6 big 13 ∧ (∀ s, HasCircuitSize 6 big s → 13 ≤ s) := by
  refine ⟨parentUpper, ?_⟩
  intro s h
  obtain ⟨t,ht,hc⟩ := restrictFirst h
  have := lo t hc
  omega

end Step129687

end PEqualNP.Outside.V_meta_129687__k13_aux

theorem PEqualNP.Outside.V_meta_129687__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12649502006177472640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12649502006177472640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) := by
  exact PEqualNP.Outside.V_meta_129687__k13_aux.Step129687.exact_of_core PEqualNP.Outside.V_meta_129687__k13_aux.Step129687Sens.coreLower
