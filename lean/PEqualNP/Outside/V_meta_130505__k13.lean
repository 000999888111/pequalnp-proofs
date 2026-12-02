import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_130505__k13_aux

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

namespace Step130505Sens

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
def target : Nat := 17852306490837180970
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
  · have bound := checked_chain_bound (r := 1) (xs := [17,25,27]) run (by decide)
    have drops : successiveDrops target 1 [17,25,27] = 2 := by decide
    rw [drops] at bound
    by_contra! small
    have power : (2 : Nat)^u ≤ 2^(1 : Nat) := Nat.pow_le_pow_right (by decide) (by omega)
    omega

theorem exactLower
    (case0 : ¬Possible full target (rootState 8 3))
    (case1 : ¬Possible full target (rootState 9 2))
    (s : Nat) (ok : HasCircuitSize 5 (fun x : Fin 5 → Bool => (4156564010 : Nat).testBit (tableIndex x)) s) : 12 ≤ s := by
  obtain ⟨C,fan,size,eval⟩ := ok
  have eq : ∀ r : Fin 64, (4156564010 : Nat).testBit (tableIndex (fun i : Fin 5 => r.val.testBit i.val)) = target.testBit r.val := by decide
  have rep (i : Fin 64) : C.eval (sample i) = target.testBit i.val := (eval _).trans (eq i)
  obtain ⟨b,u,total,run⟩ := initial fan rep
  obtain ⟨binMin,notMin⟩ := rootLimits run
  by_contra! low
  have fit : (b ≤ 8 ∧ u ≤ 3) ∨ (b ≤ 9 ∧ u ≤ 2) := by omega
  rcases fit with fit | fit
  · exact case0 ⟨b,u,fit.1,fit.2,run⟩
  · exact case1 ⟨b,u,fit.1,fit.2,run⟩
end MorningSuffix
end Step130505Sens
namespace Step130505Sens.B8
open Step130505Sens Step130505Sens.SixInputPrefix Step130505Sens.SixInputCompact Step130505Sens.MorningSuffix
def book0 : Codebook := ⟨[], #[0x2f,0x4f,0x5b,0x67,0x8f,0x9b,0xa7,0xb3,0xc7,0xdb]⟩
def words0 : Array Nat := #[]
def page0 := pageBank words0 11 1 7 #[0x7f]
def book1 : Codebook := ⟨[], #[0x7,0xb,0xf,0x13,0x17,0x1b,0x1f,0x23,0x27,0x2b,0x2f,0x33,0x37,0x3b,0x43,0x47,0x4b,0x4f,0x53,0x57,0x5b,0x63,0x67,0x6b,0x73,0x83,0x87,0x8b,0x8f,0x93,0x97,0x9b,0xa3,0xa7,0xab,0xb3,0xb7,0xc3,0xc7,0xcb,0xd3,0xdb,0xe3,0x103,0x10b,0x113,0x123,0x133,0x143,0x163,0x183,0x193,0x1a3,0x20c714,0x20cb24,0x41470c,0x70cb24,0xa69258,0xa69b64,0xb0c714,0xb24860,0xc71458,0xf7db64,0xf7db68,0x1165b68,0x1259470,0x130c714,0x151470c,0x1b65104,0x1b69258]⟩
def words1 : Array Nat := #[0xffff0000ffff,0xff00ff00ff00ff,0xf0f0f0f0f0f0f0f,0x3333333333333333,0x5555555555555555,0x8888888888888888,0xaaaa0000aaaa0000,0xc0c0c0c0c0c0c0c0,0xcc00cc00cc00cc00,0xffffff00ffffff00]
def page1 := pageBank words1 10 14 12 #[(readPacked [0x36e25e27e17e13e,0x67f57a57e47647e,0xa7f97f86f77f])]
def book2 : Codebook := ⟨[], #[0x7,0xb,0xf,0x13,0x17,0x1b,0x1f,0x23,0x27,0x2b,0x2f,0x33,0x37,0x43,0x47,0x4b,0x4f,0x53,0x57,0x5b,0x63,0x67,0x6b,0x73,0x83,0x87,0x8b,0x8f,0x93,0x97,0x9b,0xa3,0xa7,0xab,0xb3,0xc3,0xc7,0xcb,0xd3,0xe3,0x103,0x107,0x10b,0x113,0x123,0x143,0x183,0x203,0x20c714,0x20cb24,0x20cb34,0x41470c,0x659060,0x70cb24,0x70cb34,0xa69258,0xa69b64,0xa69b74,0xb0c714,0xb24860,0xb34c70,0xc34b0c,0xc71458,0xf34c70,0xf7db64,0xf7db68,0xf7db74,0x1060824,0x1165b68,0x1259470,0x130c714,0x130cb34,0x1459268,0x151470c,0x155c70c,0x1575b68,0x1b65104,0x1b69258,0x1b75514,0x1b7cf34]⟩
def words2 : Array Nat := #[0xff000000ff,0xaaaa0000aaaa,0xffff0000ffff,0xcc00cc00cc00cc,0xff000000ff0000,0xff00ff00ff00ff,0xc0c0c0c0c0c0c0c,0xf0f0f0f0f0f0f0f,0x3333333333333333,0x33ff33ff33ff33ff,0x3f3f3f3f3f3f3f3f,0x5555555555555555,0x5555ffff5555ffff,0x7777777777777777,0x8888888888888888,0xaaaa0000aaaa0000,0xc0c0c0c0c0c0c0c0,0xcc00cc00cc00cc00,0xf3f3f3f3f3f3f3f3,0xff00ffffff00ffff,0xff33ff33ff33ff33,0xffff5555ffff5555,0xffffff00ffffff00]
def page2 := pageBank words2 9 68 21 #[(readPacked [0x009f86047c0017e,0x06ea9037d301be8,0x33e601bcb00df52,0x97400cf9e06fcf0,0xfa4067d1036e881,0xa019f480d]),(readPacked [0x8117ae067c0037d,0x0afc6055e0023f1,0x6794832ea419f40,0x37401979e0cbcc0,0xf640cbd1064e883,0xb832f0019]),(readPacked [0x021b9e10dc0076e,0x12fb7086e904374,0x97e784bb3025e58,0xbb44259a012ed00,0xdae12fc0097d904,0xb84bb5425]),(readPacked [0x02db8014fd30966,0x18dd00c7a7863d0,0xc7a9063d4431aa2,0x3f0035fae18f560,0x9e220df10f67007,0xb88b7c845]),(readPacked [0x059f802afc0147e,0x9b70])]
def book3 : Codebook := ⟨[], #[0x7,0xb,0xf,0x13,0x17,0x1b,0x23,0x27,0x2b,0x2f,0x33,0x43,0x47,0x4b,0x4f,0x53,0x57,0x63,0x67,0x6b,0x73,0x83,0x87,0x8b,0x93,0xa3,0xc3,0x103,0x20c714,0x20cb24,0x20cb34,0x41470c,0x659164,0x659470,0x70cb24,0x70cb34,0x724860,0x734c70,0xa69258,0xa69b64,0xa69b74,0xb0c714,0xb0c734,0xb24860,0xb24864,0xb34c70,0xc34b0c,0xc71458,0xc75558,0xf34c70,0xf7db68,0xf7db74,0x1060824,0x1164824,0x1165b68,0x1259470,0x130cb34,0x1459268,0x1470c34,0x151470c,0x153470c,0x1575b68,0x1b64004,0x1b69258,0x1b71458,0x1b75514,0x1b7cf34]⟩
def words3 : Array Nat := #[0xff000000ff,0xaaaa0000aaaa,0xffff0000ffff,0xcc00cc00cc00cc,0xff000000ff0000,0xff00ff00ff00ff,0xc0c0c0c0c0c0c0c,0xf0f0f0f0f0f0f0f,0x3333333333333333,0x33ff33ff33ff33ff,0x3f3f3f3f3f3f3f3f,0x5555555555555555,0x5555ffff5555ffff,0x7777777777777777,0x8888888888888888,0xaaaa0000aaaa0000,0xc0c0c0c0c0c0c0c0,0xcc00cc00cc00cc00,0xf3f3f3f3f3f3f3f3,0xff00ffffff00ffff,0xff33ff33ff33ff33,0xffff5555ffff5555,0xffffff00ffffff00]
def page3 := pageBank words3 8 120 29 #[(readPacked [0x401202ea009017d,0xd00880b7003005e,0xb9e060474000017,0x75004813ec40c08,0x9e801804f200902,0x27d0088137003c0,0x0db400806fa0000,0x90301aec418]),(readPacked [0x6012067af090375,0x590481bac4240d9,0xf661206cb509037,0x3978601bc80280d,0xda621806db00c03,0x33d90601bcc4300,0x0c9801c06fa00e0,0x88781b3443c]),(readPacked [0xa220065c00f037d,0xe90881b348440c9,0xb802206db411032,0x1e00901bedc440c,0xcf402a06fb41203,0x45e00981b680580,0x157401208ea0050,0x88302a72418]),(readPacked [0x80180af2009057d,0xd00902af004415b,0x960120cba000057,0x5db84832ec42419,0x9a40160cda00a06,0x646007032ec4301,0x191a2200c9d10f0,0x88336c844]),(readPacked [0x40240cbb711064e,0xd00b832e8054197,0xb80260c9a013066,0x6d00b83b700401d,0x5e5e1812e200e08,0x97988604b2c0302,0x25f6e1812f360c0,0x684ba8034]),(readPacked [0x622012cc00f0975,0x598804b3004025f,0xf6e2212cc011096,0x7d00b04be805025,0x59802812ea01709,0xa66006053cdc4c2,0x2d9800014fa0110,0x805b7003c]),(readPacked [0x402e16dc0120b66,0x2007063c803431e,0xb622018d510f0c6,0x6a9088631004c31,0x1e6e2218d56110c,0xd6e009863480503,0x39980001afa0110,0x73e8044]),(readPacked [0x802620dc0160f7a,0xe00b08b7005045b,0xb400028fa014125,0xb89b700004d])]
def book4 : Codebook := ⟨[], #[0x7,0xb,0xf,0x13,0x17,0x1b,0x23,0x27,0x2b,0x43,0x47,0x4b,0x53,0x63,0x83,0x659574,0x70cb34,0x734c70,0xa69b74,0xb34c74,0xc34b0c,0xc71458,0xc75558,0xf7db68,0x1470c34,0x1575b68,0x1b71458,0x1b74414,0x1b75558]⟩
def words4 : Array Nat := #[0xff000000ff,0xaaaa0000aaaa,0xffff0000ffff,0xff000000ff0000,0xff00ff00ff00ff,0x3333333333333333,0x33ff33ff33ff33ff,0x3f3f3f3f3f3f3f3f,0x5555555555555555,0x5555ffff5555ffff,0x7777777777777777,0x8888888888888888,0xaaaa0000aaaa0000,0xc0c0c0c0c0c0c0c0,0xcc00cc00cc00cc00,0xf3f3f3f3f3f3f3f3,0xff00ffffff00ffff,0xff33ff33ff33ff33,0xffff5555ffff5555,0xffffff00ffffff00]
def page4 := pageBank words4 7 81 37 #[(readPacked [0x0c02ca00e060165,0xb680382405a4020,0x0010016d0000700,0xc08880160604720,0x5006030138b8300,0x00c04ca00e06026,0x13c80382409a402,0x00e0c0262000058,0x3809b40001804f2,0x801368000]),(readPacked [0x0c064af0e050345,0xb080381c0d95c1a,0x0d0903297060481,0xc0c95e1c1206c2e,0x50070581b280382,0x618067200e0c036,0x183003c380d9402,0x0130e032d887870,0x1811940200a089a,0x3822e8038]),(readPacked [0x1208d200008046d,0x36803c38111801c,0x000f045d0000702,0x011b40002408ba0,0xd0078402a280004,0xc160a8a01408054,0x2a2804034153401,0x0140e054d007870,0x281994028200a9a,0x80503328038]),(readPacked [0x1a0cca0130c0671,0x32804438199401c,0x140e06650098703,0x419540221e0caa0,0x500888033280484,0xc120ec200008076,0x3ae8000381d9401,0x0000a086d000088,0x2825a40001610ca,0x80684b48038]),(readPacked [0x1e12b20110e0969,0xb4804c4025a4022,0x000e0a6d00a0804,0x82d940002014da0,0x20000985bc80003,0x0201ada0130e0c6,0x73680443c391800,0x000110f5d000088,0x4441b40002422ba,0x988368000]),0x14106d]
def book5 : Codebook := ⟨[], #[0x7,0xb,0x13,0x23,0x43]⟩
def words5 : Array Nat := #[0xaaaa0000aaaa,0xffff0000ffff,0xff000000ff0000,0x33ff33ff33ff33ff,0x3f3f3f3f3f3f3f3f,0x5555555555555555,0x7777777777777777,0x8888888888888888,0xc0c0c0c0c0c0c0c0,0xcc00cc00cc00cc00,0xff00ffffff00ffff,0xffff5555ffff5555]
def page5 := pageBank words5 6 9 36 #[(readPacked [0x070161907020121,0x221009080161009,0x00a050345c09080,0x09044500a090345,0x945b0a09064100b,0xb0a0])]
end Step130505Sens.B8
namespace Step130505Sens.B8
open Step130505Sens Step130505Sens.SixInputPrefix Step130505Sens.SixInputCompact Step130505Sens.MorningSuffix
namespace Layer5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book5 page5 (fun _ => none) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0x81e05826038083c,0x02c0703c0428609,0x0414300c0700c0f,0x03806078160381e,0x0f02c07000a1806,0x0846c0f00c0b01c,0x0e058060380e038,0x0c0701c030108d8,0x301c0f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 3 (readPacked [0x80e0580e018105a,0x0208d80e0380e03,0x00c0300c0300c07,0x01806018160011b,0x601806]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (chunkSafe noNext c0) (chunkSafe noNext c6))
end Layer5
end Step130505Sens.B8
namespace Step130505Sens.B8
open Step130505Sens Step130505Sens.SixInputPrefix Step130505Sens.SixInputCompact Step130505Sens.MorningSuffix
namespace Layer4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book4 page4 page5 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0x8360781e07858c8,0x80e0381e0381e07,0x8060781e0381e07,0x01c0c3c60780603,0x00c0701c0301c03,0x062d301c0300c03,0x0383e0d80e0180e,0x038060380e03806,0x6980e018060180e,0x1f01c0700c07031,0x0301c1b01c0301c,0x0700c0300c0701c,0x0603806038188cc,0x060180e0380e038,0x1c184b603806018,0x6c2700c2701c1b0,0x6c3b0600303c1b0,0xc1b0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 6 (readPacked [0x0060c0160c018a0,0x8061387e1d8b612,0x556138360784e01,0x01c1b01c1f03c18,0x01c0f01c1b06c07,0xb4c0700c1b03c03,0x0784e0d83607818,0x0d81e0381e0780e,0x0d8060780613836,0x0700c0703c0c416,0x0300c0701c0301c,0x4e07818b4c0700c,0x1e0780e0184e038,0x060784e0780e018,0x1c0c55607806038,0x1c0703c0f00c1b0,0x3c0303c0f09c0c0,0xc1b03c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 6 (readPacked [0x8e60c00e078d8b4,0x81e0d89e0d88613,0x80e018360780e0d,0x06c1b03c1c50601,0x03c270300b01c03,0x06c0f00c0f00c0f,0x038060380e122ab,0x0780e0181e0c016,0x07806038060784e,0x0700c1b01c004b6,0x0f01c0303c0f01c,0x6104c0f00c0700c,0x0e0d8360781e078,0x0e0780e0780e078,0x36238060784e038,0x1e0181e13806078,0x0c0301c00506018,0xec1b01c2709c070,0xec0303c2706c030,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c18 : R 18 6 (readPacked [0x8360d8360781904,0x8180d81e0381e03,0x8060781e0781e03,0x81e0181e138060d,0x0cc18826078060f,0x01c0706c1b06c1b,0x06c0f03c2709c27,0x00c0f0600f09c1b,0x00c1b00c2700c03,0x0780e0180e02283,0x01836018761d81e,0xe18361d80603806,0x0306c0700c0f031,0x030101f01c0f01c,0x0301c0303c0701c,0x0700c1301c0301c,0x48018060380104c,0x260387601826098,0x360180609806018,0x06018060f806038,0x6c1882601806158,0x3c0f06c1801c1b0,0x6c0f03c0f09c270,0x0c1300c0309c1b0,0x0c1b00c2709c0f0,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c24 : R 24 6 (readPacked [0x830058360d830f0,0x81e0781e1384e0d,0x82601806138360d,0x8360184e1381e01,0x01c1b06c0c4b601,0x01c0f03c270300f,0xf0c1b00c0f00c1b,0x0180e0380607818,0x018081180e0d80e,0x0180e0d8060380e,0x038060980e0180e,0x5706c4b010204b6,0x0703c4703c5f03c,0x18bec0701c0706c,0x1e078300780e078,0x1e0d81e0381e138,0x060380601806138,0x3c0700c0f0a12d8,0x1c0700c0f01c030,0x301c0303c0f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c30 : R 30 6 (readPacked [0x85e0781e07858dc,0x81e0381e0783607,0x81e0381e0780e03,0x3260181e0784e07,0x01c0f00c0306c0c,0x0639b01c0f03c67,0x0380e0180e1580e,0x0381e0380603856,0x0980e078060380e,0x1c6960180e03808,0x1b01c0301c0f01c,0x0701c0700c0707c,0x0701c6301c0700c,0xc602040aac0301c,0x8e078ce060260d8,0x060380e0180e078,0x3c070a1a580e0d8,0x1c1f01c0700c070,0x6c0301c1b01c030,0x0c0701c0405c070,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c36 : R 36 6 (readPacked [0x8060d8060380864,0x4160380e0202e03,0x01c0706c0301c04,0x01c0701c0706c07,0x0381e03850aac03,0x0380e0380603806,0x0380e038360180e,0x0706c2f01209806,0x2b04c3b0bc0703c,0x2f01c0f0cc0f01c,0x1b03c0c04c0701c,0x18b4c0701c0701c,0x0e0380e0780e038,0x060d8060381e038,0x260380e17806038,0x4c2700c2709c348,0xac0706c3300c130,0x6c0300c2b00c030,0x0c0307c0300c270,0x300c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c42 : R 42 6 (readPacked [0x806018060383064,0x826018060180601,0x0bc0f01c2b03c18,0x03c0704c0b03c0f,0x01c0701c2f06c37,0x01c0706c0f03017,0x0380e0028301c07,0x0180e0780e03836,0x0385e0180603836,0x0701c07010f180e,0x0700c1b00c0703c,0x3607830b4c0301c,0x1e0781e018360d8,0x1e1383603836078,0x3c003c60780e0d8,0x0c0300c0301c070,0x300c0300c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c48 : R 48 6 (readPacked [0x8060781e018008c,0x81e0181e0780603,0x03c184660180e07,0x03c0f09c0f00c1b,0x03c0709c1b01c1b,0x0380e0180602373,0x078460380e0d80e,0x0380e0d8460380e,0x6980e0380e0380e,0x0f01c0700c0f031,0x0f01c0f03c1b03c,0x0701c0706c0f06c,0x0e0380601808a0c,0x1e1180e0380e038,0x760380e0d80e038,0x0c0300c0300c043,0xc0300c0300c0f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c54 : R 54 6 (readPacked [0x80e0381e038088c,0x80e038060580601,0x00c044b60380603,0x00c2300c0f01c03,0x00c0300c0300c03,0x038361980904c03,0x118761580e0785e,0x0381e1981e0785e,0x038360781e0380e,0x308260385e0380e,0x3303c070ac1b06c,0x0703c2305c0f0ec,0x0f01c0701c2f06c,0x3301c0701c1b03c,0x560d8660c41301c,0x2e0781e1781e038,0x0e178360381e118,0x0e0d81e0780e038,0x311980e1980e038,0x1c0406c0301c030,0x1c0300c0701c0f0,0xc070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c60 : R 60 6 (readPacked [0x80e0384e13800b4,0x806018060180603,0x806018060180601,0x00c070bc2482601,0x06c070bc2f09c37,0x00c030ac0301c2b,0x07c0300c2706c03,0x1223300c0300c03,0x0181e0181e0380e,0x0781e0381e1381e,0x0f00c07010f181e,0x0f00c0f03c0301c,0x0601818d2c0f01c,0x56018060003e018,0x560180601806078,0x060180601806018,0x0c0007c03010c98,0xc0300c0300c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c66 : R 66 6 (readPacked [0x80e0380e0180882,0x806018060180e07,0x00c03000c980601,0x00c0300c0f00c03,0x0380e07818a0c03,0x078060d81e0180e,0x038060780e0784e,0x0706c0303c0c466,0x0703c0303c0f01c,0x461041301c0303c,0x1e178361385e0d8,0x36078361981e138,0x460d81e0d8761b8,0x1e0784e0d836078,0x1c5300c07011418,0x3c0706c0701c1b0,0xc0f00c0706c1f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c72 : R 72 6 (readPacked [0x8860d8de078a0a0,0x806060160601e07,0x326078060381e03,0x03c0f01c0703c00,0x0e2ab01c0303c03,0x0b8080d80e35818,0x0181e0180e23808,0x006960180601806,0x030002300c0f03c,0x0300c0303c1f00c,0x0300c0300c2b00c,0x460181864c0300c,0x060180601806000,0x0c0300c0c506018,0x2c0300c0303c030,0x0c0300c0300c030,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c78 : R 78 3 (readPacked [0x8060181e01800aa,0x806018060783e01,0x806018060180601,0x01c0701c030312d,0x00c0301c0f01c07,0x0019300c0300c03,0x0181e0180601806,0x180601806]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (chunkSafe Layer5.safe c0) (appendSafe (chunkSafe Layer5.safe c6) (chunkSafe Layer5.safe c12))) (appendSafe (appendSafe (chunkSafe Layer5.safe c18) (chunkSafe Layer5.safe c24)) (appendSafe (chunkSafe Layer5.safe c30) (chunkSafe Layer5.safe c36)))) (appendSafe (appendSafe (chunkSafe Layer5.safe c42) (appendSafe (chunkSafe Layer5.safe c48) (chunkSafe Layer5.safe c54))) (appendSafe (appendSafe (chunkSafe Layer5.safe c60) (chunkSafe Layer5.safe c66)) (appendSafe (chunkSafe Layer5.safe c72) (chunkSafe Layer5.safe c78)))))
end Layer4
end Step130505Sens.B8
namespace Step130505Sens.B8
open Step130505Sens Step130505Sens.SixInputPrefix Step130505Sens.SixInputCompact Step130505Sens.MorningSuffix
namespace Layer3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book3 page3 page4 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0x81e0b81e078b9a4,0x86e078360785e07,0x80e0781e0b80e07,0x80e060260780e17,0x81e078180180e07,0x8060381e0780e03,0x8060780e0780e03,0x03c1706c60cd607,0x06c0703c1701c1f,0x0100703c1701c0b,0x01c0b05c0701c1b,0x01c0701c0703c0f,0x01c1b01c0702c0b,0x05c0b01c0701c07,0x0782e0d8519ac07,0x0d80e0782e03866,0x0781e0782e03816,0x038160b8080580e,0x0380e0380e0d80e,0x038360780e05826,0x0b8260380e0380e,0x1802c074125980e,0x0f23c0c00c0f3fc,0x0700c0703c0f2dc,0x1b01c0301c1f01c,0x0300c0701c0301c,0x2e0d8519ac0700c,0x0e0782e03866078,0x1e0782e03816178,0x160b8080780e078,0x0e0380e0d80e038,0x360780e05826038,0x260380e0380e038,0xdc2c1920980e0b8,0x6c5730c5405c2c0,0x0c1b02c5720c6f2,0x3c2f00c2f00c1b0,0xc1b06c570601b0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 6 (readPacked [0x9460c0760c0e10e,0x90e179963793617,0x81e038ae0183617,0x80e0d8580d80e01,0x173998362b83603,0x0ac0f06c3703c2f,0x01c2f0dc2f06c2f,0x0b01f01c0f03c23,0x03c2c0fc0f01c2f,0x15c1808c0706c2f,0x06c2f06c1b03c07,0x00c2f03c1b00c07,0x178c19ac2f01c2f,0x0585e0384607846,0x178081381e0b80e,0x0b80e0580e0382e,0x038460381e0d81e,0x0380e098160380e,0x0380e1180e0585e,0x2b0a37180e0380e,0x2f06c5f0bc3306c,0x1b05c0f02c1b0ac,0x540ac0f06c0f0dc,0x2b03c1b05c0f02c,0x1303c0f06c1b06c,0x1b0ac1f03c0f05c,0x0f03c0f03c2f03c,0x3e1605e0d9f118c,0x66179162b94e160,0x060d8360783e179,0x1e0785e06066038,0x160d81e0181e018,0x5cff0602b03d049,0x6cb706c8f060231,0xcc0700c0701c2f0,0xbc0f01c0303c180,0xc0f00c0700c0f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 6 (readPacked [0x81e0d8be178619a,0x8360b81e058581b,0x8a81d81e0d81e0b,0x856078360b81e05,0x8260781e0d8360d,0x8361581e0981e0b,0x81e0781e0785e07,0x03c1703c0f19349,0x01c0f06c2f0bc0f,0x03c0703c070bc0f,0x01c0f01c0f22c0f,0x01c0307c0701c07,0x00c5700c0f00c13,0x00c3303c0300c03,0x0781e078c21cc0f,0x078360d83607818,0x0381e0780e0780e,0x1781e0381e1b81e,0x078363380e0791e,0x2180e0381e1780e,0x5b80e0182607818,0x0181e1780607836,0x0f81e0796e01806,0x0f03c64d7607806,0x0701c1f0bc2f03c,0x0701c0703c1b0ac,0x0701c0703c070bc,0x0f0304301c0f03c,0x5700c0f06c9300c,0x0700c0b03c0f0ac,0xd1d6c0300c0300c,0x5e038661785e178,0x5e0380e1781e118,0xae0d80e178580f8,0x360380e1785e2b8,0x660180e03836178,0x16038060f85e018,0xae0d8060f80e018,0x532180617806018,0xbc0316c0700c2f1,0xbc5701c2f00c130,0x0c0704c0f15c570,0x1c5701c0301c0b0,0x1c0300c5706c573,0x3c2f0bc6f0b0470,0xc070bc030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c18 : R 18 6 (readPacked [0x8ce0d87e0d879ea,0x8361f85e1604617,0x86e1f8361f81e1b,0x818658360d88e07,0x81e0d87e0783633,0x81e0981e0787e17,0x858238360f8360f,0x81e6581e0981e1f,0x00c0f0334981e0f,0x03c1700c070cc07,0x00c0701c0703c07,0x35c0701c0701c07,0x00c0f01c0700c04,0x01c0705c0700c03,0x01c0300c0700c0b,0x0781990c0700c0b,0x0781e0381e0d836,0x0781e0780e061b6,0x0781e0b80e078be,0x018060780e0380e,0x0f81e0180617806,0x0f80e0181607806,0x3f06c3cd2607806,0x070302701c5b06c,0x0703c3f01c5b06c,0x0f03c5f010df01c,0x1301c0701c0703c,0xbf01c0b06c1f03c,0xbf01c1301c0b01c,0x1e2e70b01c0b01c,0x360d81e0782e078,0x1e0381e038360d8,0x182581e0381e038,0x1e0780e061de078,0x0e018160780e078,0x061780607836338,0x060f81e01806018,0xbc2f19c2cf06078,0xbc0f17c2f06c3f0,0xbc2f0bc6701c070,0x1c0f15c5706c070,0x1c2f06c570604f0,0x0c1b0b06706c1b0,0x6c0307c0700c1f0,0x0c030bc0316c030,0x300c2f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c24 : R 24 6 (readPacked [0x83e17846118599a,0x8ae0d8561585e11,0x83e0d816178ae17,0x826178361783617,0x8d829836178160d,0x8360b85e0d85e0d,0x8360d85e1785e0f,0x06c6306c1844439,0x0602b06c1b18c1b,0x03c0f15c5715c1b,0x01c1b0dc1b03c07,0x03c1b0b04f01c1b,0x15c1b01c1b01c1b,0x00c1f03c181cc1b,0x0b05303c0304c1b,0x06c0300c0315c1b,0x0d8c60c1f1ccc03,0x2b88e0786e03866,0x1b81e1b80e1981e,0x078c6022060d80e,0x0380e0386e0d80e,0x0d83e07946020ae,0x03816038160386e,0x038260394603816,0x0301c3f06c18cd6,0x0306c0f01c0f05c,0x5701c0701c0301c,0x0700c0441c07010,0x0705c0306c0701c,0x0300c0700c0b01c,0x0700c1f01c0300c,0x060386e01839ccc,0x6601826098a80b8,0x160183e0980e018,0x260380601806058,0x060180601826018,0x0e178062d8382d8,0x06018060f806058,0xa601806018060f8,0xbc0f0ac2f06c3cf,0x3c0f0bc2c0bc2f0,0x6c0f0bc2f0bc670,0x3c0f15c5701c070,0x1c2f06c570605f0,0xcc0700c0b06c1b0,0x5c1b00c1f06c030,0x0c030bc0316c031,0x300c2f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c30 : R 30 6 (readPacked [0x99e180b031a094a,0x8061990e2d97e19,0x80e2b8580d80603,0x806018260180609,0x8060183e0180e0d,0x172818060186601,0x23c5740c2c13c2c,0x0603306c1b06c2f,0x03c0f03c2f0bc1b,0x04c0300c2f06c1b,0x06c030bc2f03c03,0x2f85e0d879ccc03,0x178581b85e1781e,0x0380e1785e178ce,0x0c0c60781e2b8ae,0x0d8360385e0d8ae,0x0d8060f80e0183e,0x2d8062b8360183e,0x0185e0180617806,0x530bcb706d04826,0xb70b0471bc9b0b0,0x5706c0300c030bc,0x070bc0300c0f00c,0xd68252b06c5700c,0x26658265f83e500,0x0e0383601826438,0x060380e01806058,0xde01806058060f8,0x06058060180e020,0x3d0306054a06018,0x3c0f030430304b0,0x6c0700c0701c030,0x1c0700c044ac070,0x0c0700c0706c030,0x301c0304c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c36 : R 36 6 (readPacked [0x9360d9460225936,0x96e0796e0799607,0x8360380e0d80e07,0x86e0180e020de03,0x816018060380e0d,0x0ec1b1839980e01,0x11c0f0dc070cc18,0x03c3701c3303c0f,0x18c044bc1818c07,0x01c070dc1b01c0f,0x2dc0f04c041ac07,0x02c0702c070dc1b,0x04c072dc0702c07,0x0d94603a0918c07,0x0796e0799607936,0x0380e0d80e0796e,0x0d8060380e0380e,0x03806058060180e,0x0301c3f06c18cd6,0x0306c0f01c0f05c,0x6b01c0701c0301c,0x0700c044cc07010,0x0705c2f00c0701c,0x0300c0700c0b01c,0x0700c1f01c0300c,0x961793e02260c8c,0x260792e0797e079,0x083780e0d80e079,0x6c18d260180e038,0x1c0700c1b01c030,0x1c0701c03011370,0x1c0f05c0301c5b0,0x1c0701c0706c070,0x0c0300c030bc030,0x0c0b01c0307c070,0x301c0307c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c42 : R 42 6 (readPacked [0x85e0d83615851b8,0x836078583381e0d,0x8a83981e0d81e0b,0x8360d8560783607,0x836158460781e0d,0x816078160d85623,0x82e078160781617,0x06c60e160781607,0x03c3701c330603f,0x03c3701c330bc07,0x4ec070dc3703c0f,0x01c1b01c0f18c04,0x31c0f04c0701c07,0x02c0702c0702c1b,0x04c0731c0702c07,0x0791606128f0c07,0x0da160d9b62b8ee,0x0781e078160d95e,0x0780e178060781e,0x1b16c58d7603806,0x630bc1b05c2f07c,0x6306c3f03c0b06c,0x2304c1b06c1b03c,0x0f06c5b07c0f03c,0x6303c0b03c0f0bc,0x0f0bc1b06c0f06c,0xb1ccc0f19c0f03c,0xfe038360b8060d8,0x060d8b60d8360c0,0x360983617836038,0xb60780e178be018,0x0e018ae07836179,0x1e0d81e0c0ee078,0x1e078060d8367b8,0x3c8c9660d81e0d8,0x6ce30bc7b0308f0,0x3c3306cb706cf70,0x1c0701c0f01c030,0x3c0700c0f02c0f0,0x301c030bc0f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c48 : R 48 6 (readPacked [0x81e1b81e078b9e0,0x8360785e078be07,0x8363180e0786e07,0x1360780e1780e07,0x8183d80e0780e06,0x80e0612e0381e07,0x80e079e6078ae07,0x81e0780e0780e07,0x06c2b05c24d7601,0x03c5f01c3303c17,0x03c1701c0b06c07,0x05c0421c0703c0f,0x01c1b01c1701c0b,0x03c0701c1701cd3,0x05c0701c0701c1b,0x022594ac0704c07,0x060f6061060c10e,0x038660796e0791e,0x0f80e038060381e,0x0180e0d80e0180e,0x0380e0211603836,0x2f34c044c1b9806,0x0f2ac0f3cc0c1fc,0x1b00c0701c0f24c,0x0701c0422c0700c,0x2e0d8560b871aec,0x0e078be03866078,0x1e0782e03816178,0x160b8084780e078,0x26038362380e038,0x360780e0382e021,0x0e0b80e0380e038,0x5c070b2f980e098,0x0c1300c0307c071,0x2c5700c0300c030,0x0c0300c0b00c030,0x0c0300c002ac030,0x0c0300cf700c030,0xc0300c0300c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c54 : R 54 6 (readPacked [0x87e0d8c6301d1fe,0x85e0d8c6178ce0d,0x8361f81e2f83631,0x8360d8c6078be2f,0x8363183e2181e31,0x81e3185e3581e2d,0x8303d81e1f81e09,0x81e0785e0d83607,0x0332181e3381e7b,0x01c1b01c0f06c0f,0x01c0f01c0c2dc2f,0x01c0f03c0f03cf7,0x05c0f06c0f01c0f,0x00c0f00c1301c0f,0x03c6301c0302c57,0x0d8599ac0303c0f,0x07816178ce1783e,0x07836318b60d8b6,0x0981e2f836078ae,0x319ee078360d836,0x0b8303f81e078c6,0x0785e0d8360f81e,0x07163fd81e0781e,0x0f17c0716c1b18c,0x5b17c4f1bc5f01c,0x1b17c6303c5f01c,0x6303c1301c5f01c,0x1301c5f01c5b03c,0x3301c5f1709f01c,0x0706c0f0308301c,0x5f010a301c0701c,0x1e2f8363078301c,0xde3381e1b80e2d8,0xbe038662f896078,0x0e2f836038be078,0x0e0580e2f8362d8,0x0e2f8be7580e058,0x36078184380e1b8,0x0e7580e0380e038,0xac571939980e318,0x0c1304c5700c570,0x0c1f04c571ac030,0x1c2f00c0302c0b0,0x0c0300c1300c5b0,0xbc0316c5829c030,0xcc0307c0304c570,0x0c0316c0300c030,0xc030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c60 : R 60 6 (readPacked [0x91e2c14e33a094a,0x88e4790e2d9c62d,0x8361f85e0185e17,0x806198060186603,0x83e018061783601,0x411e18060180601,0x38c031ec0323c1b,0x06c072dc033dc03,0x00c0300c0303c07,0x68c0300c0300c03,0x3013e339d62fa09,0x078302190e319ee,0x0781e1b81e03866,0x0d88e0780e09816,0x061160380e0386e,0x0380e0380e0d81e,0x5b03c5f06c60f06,0x0f03c5f03c3701c,0x0f17c070cc5f12c,0x6701c5b06c6701c,0x0b01c0b01c5f06c,0x3701c5f170af01c,0x0706c0f0308f01c,0x63010b301c0701c,0x367580e8246301c,0x1e5b81e7b818518,0x360380e0181e478,0x360180e0780e038,0x0e0386e01806038,0x1c0b02c0f0b3358,0x1c0b0bc6706c130,0x3c0715c0703c5b0,0x1c0b01c5f03c1b0,0x1c0717c5c2bc070,0x1c170bc1b030930,0x1c0701c0701c1f0,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c66 : R 66 6 (readPacked [0x80e0581607859ae,0x81e0385e3380e07,0x82e038be0381e0d,0x85e2380e0981e1b,0x8160382e038be2f,0x85e0d8184b80e03,0x80e0b80e0380e03,0x01c0f062f980e33,0x03c0f01c2f01c0f,0x01c17010b301c0f,0x01c0706c0f03c17,0x04c0f05c2b01c07,0x17c0702c1b11c07,0xc2c0702c0705c07,0x03866078be0d8c1,0x038b61780e078be,0x2f8be0781e0786e,0x058363380e2d80e,0x0580e2f80e2f80e,0x078184d80e1b80e,0x5b80e0380e03836,0x63161a580e31808,0x1717c5b02c6302c,0x3f02c3b0ec1316c,0x0b02c082ac301dc,0x06538309232302c,0x0e6f8067f806398,0x060180e0380e4d8,0x019180601806018,0x7c033fc031cc045,0x0c073fc0726c073,0x0c0300c0f01c030,0xc030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c72 : R 72 6 (readPacked [0x806038be2b851c2,0x8062d8062d8b62b,0x8160183e098ae2d,0x8260385e018062d,0x8b601806018b601,0x806098ae1780601,0x80601806198062d,0x0b3858060180635,0x0bc2307c2f17c5f,0x19c5719c2f0dc37,0x02c1b16c2f15c2f,0x0bc1b0bc1b18c57,0x0bc6f0bc5b06c0b,0x0bc1830c2f19c1b,0x15c2f0bc3306c13,0x158361664306c1b,0x0d8360786e0d85e,0x038060f80617836,0x078587f85e01866,0x0d9760180e2b85e,0x0d85e038360d8ae,0x018360d85e07806,0x2f19c64463fd85e,0x3f13c2f19c2f0fc,0x6b15c6316c2f19c,0x3706c630bc3f15c,0x1b17c2f19c1b15c,0x2f19c1b17c2f19c,0xcf0bc1b0bc6f1ac,0xbb06c3f0bc67060,0xe306c1b15c2f0bc,0x260d81e0d8308e6,0x360383085836018,0x1e1781e5d806178,0x360380607836078,0x0e1983601836178,0x0e098360786e038,0x0e03836038be018,0x1c07062f980e038,0x0c0700c0443c030,0x1c0700c0701cbb0,0x1c0700c0700c030,0x3c3700c0702c070,0x0c0702c2f01c070,0xc0701c0701c5f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c78 : R 78 6 (readPacked [0x81e1b83617879a4,0x8661785e178360d,0x806178060f80e01,0x8361781e1622e17,0x8362b8305d80607,0x81e018361780e0d,0x8060d80e1781e17,0x01c2300c30cd617,0x2fc0708c230bc03,0x00c1300c330bc00,0x00c0b01c1b00c03,0x00c0300c0300c1f,0x02c0307c130bc03,0x00c0300c0300c13,0x0f85e0f839a4c03,0x338ae3385e1f85e,0x0d8ae098362d85e,0x0d81617836318ae,0x178de17836178b6,0x198360985e33836,0x2b85e178361f85e,0xbb06d048260d836,0xf715cff0bcbb0b0,0x1b03c1b0b0470bc,0x1b03c0f0bc0f00c,0xf303c070bc1b01c,0x360786e0d85e145,0x66038060f85e0d8,0x589385e0185e018,0x8e0181e2b85e078,0x5e038360d8ae0c1,0x360385e078060d8,0xfc2c4919185e018,0x9c073fc031fc002,0x0c0706c072fc073,0xc0300c0300c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c84 : R 84 6 (readPacked [0x8962787e278c8fa,0x89e2f87e318a61b,0x86e2f89e338be1f,0x86e1018e1f87e11,0x2ec07412318c069,0x32c0f3dc0f3fc1b,0x00c0301c0c00c0f,0x01c0701c0701c07,0x01c1b01c0703c23,0x0d80603819e0c07,0x658060380602276,0x038060226e03808,0x03806021ae0385e,0x0381e1b806038b6,0x038460385e1b80e,0x0380e0380e2f80e,0x0380e0380603806,0x0f06c14e660380e,0x3f06c1830c0306c,0xcf00c0f06c07061,0x0f06c0f03c2f030,0x0306c1b06c0700c,0x0f0dc0701c3306c,0x0301c1306c2f06c,0x0701c0706c0717c,0x360180e065f301c,0xa60180e01808a18,0x060380e0180e021,0x0e0380e0180e018,0x0e0786e0180e058,0xbe0180e0585e038,0x035d80e0380e038,0x0c0303c0037c0f0,0x0c1f00c07010db0,0xfc0717c0300c0b0,0x2c1f09c0302c0f0,0x0c0302c0302c030,0x2c0300c0300c0f0,0x0c0b02c0302c030,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c90 : R 90 6 (readPacked [0x9fe018fe02280c8,0x00e0397e039ce03,0x806078060180602,0x06c60dc60180601,0x01c0f17c5b06c2b,0x03c0f05c0716c1b,0x01c5f170e701c0f,0x02c1b01c0f0dc17,0x02c0701c0701c5f,0x01c1b03c0f0fc07,0x01c6301c0701c07,0x718c8738be825a3,0x0c096658c67b8c0,0x1b81e038660d87e,0x0381e1182e0781e,0x0780e0380e1b836,0x1f80e0380e0d81e,0x1b18c1b0a37180e,0x5b0bc0703c5f16c,0x0703c0f03c1701c,0x3705c0717c5c3ac,0x0717c0b06c0703c,0x3f01c0b01c0701c,0x0701c0706c0f03c,0x094ac0718c0701c,0xc62da0e2c1ee35a,0x5e1b8068197e2f9,0x0e198361788e018,0x360180601866018,0x060183e01806178,0xcc5741209806018,0x8c073fc0341c003,0xbc0701c0726c073,0x0c0300c0300c070,0xc0300c0300c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c96 : R 96 6 (readPacked [0x1c62da0e2fa094a,0x8068197e2e13e2e,0x8060386e038ae19,0x8060386e0380619,0x806018060780e01,0x412318061980601,0x28c073fc0341c07,0x00c073fc0726c04,0x00c0301c0300c07,0x00c0300c0f01c03,0x0d8597cc0300c33,0x0d81e0d85607866,0x7d81e0d82e0786e,0x1581e05836078a8,0x0b81e078360d836,0x0d856158361581e,0x0781e0781e1781e,0x2b0bc2b0bc30d76,0x5717c2f15c2f0ac,0x6b18cbb06c2f04c,0x6306c0b0bc1b15c,0x2f1bc2f06c630bc,0x3f06c330bc1847c,0x570bc2f1ac1b0bc,0x7633a0968c1b06c,0x9e3391e35a0e339,0x5e2381e0f838279,0x360785e0786e0d8,0x362b88e0d87e078,0x360d81e0d818918,0x6d048260781e178,0x6cbb15d07060fb0,0x1c070605306c7b0,0x3c0303c030bc2f0,0x3c0703c2f03c030,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c102 : R 102 6 (readPacked [0x8660d8c617861c2,0x86e078be178ce07,0x8c60d866078be0d,0x8363181e2d8ae31,0x8360d8363181e2d,0x836318189f81e07,0x85e0d8307f81e1b,0x4129581e0781e07,0x3ac5c39c5f41c63,0x01c570f05728c5f,0x00c030cc0f01c37,0x01c0300c3303c03,0x00c0300c0300c0f,0x8381e8241300c37,0x5181e4781e5d85e,0x0380e0d8181581e,0x0d80e0780e0d80e,0x098060180601806,0x072ec0741c0f412,0x0402c0728c073ac,0x0300c0300c0303c,0x3300c0300c0f00c,0x0e07801aec0300c,0x060580081806038,0x060580083806078,0x161587601816018,0x16018b60183e078,0x060780e01816018,0x160181601806018,0xc1a580605816018,0xcc4b12c3717c630,0xcc5b16c1f18c5b0,0xcc1f0cc1f1810b0,0x31710f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c108 : R 108 6 (readPacked [0x1e60c1f60da0918,0x96e0d91e0c1762a,0x80e0380e0781e0d,0x85e078060d81e01,0xcd6038060780e07,0x0ac0f0cc1b0ac28,0x05c0f0dc2f03c1b,0x1511303c1b03c1b,0x06c0f06c2b03c0b,0x0ac2303c0f06c1b,0x03c1b03c1704c1b,0x68c0f03c0f03c2f,0x341ee3397633a09,0x118402e0b63214e,0x0786e0d85e1b836,0x0d81e0d87e0785e,0x11836078362b88e,0x0781e178360d81e,0x2b08c2f0dc34e66,0x5f0bc2f0cc1f0bc,0x1b15c1b0bc1715c,0x1b02c571ac6046c,0x1b18c2f06c2f18c,0x3f06c330bc6f0bc,0x6b06c2f06c3f0bc,0xeb06c1b15c2f0bc,0x5e53830618308e3,0x301b830338366b8,0x0e0383602246018,0x06038060780e078,0x60ff061146e6078,0x60ab06ca70bcef0,0x1c0703c0306cc70,0x1c0303c0303c0f0,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c114 : R 114 6 (readPacked [0x196039fe062014a,0x96e0211e0391e02,0x2560181e0780603,0x8060783e0180600,0x806018660180601,0x412458060180601,0x23c0c33c2f41c0f,0x00c0c0ec0c1cc0f,0x01c1b01c0703123,0x00c1b01c0f01c07,0x8237300c0300c03,0x558086b80877830,0x0780e498084980e,0x018060180095806,0x1b0035d80601806,0x030012f00c0701c,0x0b0013300c0f0ac,0x2b09c0302c0300c,0x0316c0307c0f02c,0x0f01c0302c0302c,0x0302c0300c0300c,0x4b00c0b02c0302c,0x962586e2f8ce183,0xb62d83e318b6198,0x3e198389386e198,0x310c6e62e286198,0x10b701ca701cef0,0x0c030101301cc70,0x0c0303c0300c030,0x300c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe Layer4.safe c0) (chunkSafe Layer4.safe c6)) (appendSafe (chunkSafe Layer4.safe c12) (appendSafe (chunkSafe Layer4.safe c18) (chunkSafe Layer4.safe c24)))) (appendSafe (appendSafe (chunkSafe Layer4.safe c30) (chunkSafe Layer4.safe c36)) (appendSafe (chunkSafe Layer4.safe c42) (appendSafe (chunkSafe Layer4.safe c48) (chunkSafe Layer4.safe c54))))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer4.safe c60) (chunkSafe Layer4.safe c66)) (appendSafe (chunkSafe Layer4.safe c72) (appendSafe (chunkSafe Layer4.safe c78) (chunkSafe Layer4.safe c84)))) (appendSafe (appendSafe (chunkSafe Layer4.safe c90) (chunkSafe Layer4.safe c96)) (appendSafe (chunkSafe Layer4.safe c102) (appendSafe (chunkSafe Layer4.safe c108) (chunkSafe Layer4.safe c114))))))
end Layer3
end Step130505Sens.B8
namespace Step130505Sens.B8
open Step130505Sens Step130505Sens.SixInputPrefix Step130505Sens.SixInputCompact Step130505Sens.MorningSuffix
namespace Layer2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book2 page2 page3 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0x00e280160ba6212,0x9de179ae17a6800,0x8760782e0f85e17,0x8161b80e0782e03,0x80e0781e0782e03,0x80e038160b80807,0x8260380e0380e0f,0x80e0383e0780e05,0x80e0b8260380e03,0x38c500cc502a3d5,0x34cb737d073ec8f,0x18c0b0dc2314c8f,0x05c1f0dc630dc17,0x07c3705c1f02c60,0x06c1f0dc1f0bc37,0x07c3705c1f05ca0,0x0dc370dc5307c37,0x1385e9884b07c1f,0x6b8fe74038118a0,0x3586e1d8a6778a6,0x078161a0560783e,0x0783e0782e0f82e,0x0f82e078163005e,0x0783e0f83e1781e,0x078260782e0981e,0x0781e1b81e0f85e,0x2f0bc89b360781e,0x5307c2f0b01307c,0x2f0dc530dc530dc,0x6b07caf03cab07c,0x1718c0f0703703c,0x2f03c1707c2f03c,0x0c0ec0f07c1f07c,0x5327c0f05c2f35c,0x3723c0f09c1f0bc,0x0f0bc0c0fc0f05c,0x0f05c230cc0f05c,0x1f08c1f0bc533bc,0x0f04c0f04c3723c,0x2f3bc0f04c0f04c,0x0f0bc2315c0f0bc,0x2e0f8e63992b84c,0x3e3196e0f8e6399,0x2e0f8e6318a6300,0xe623936078d6399,0xd6300860787e0f8,0xd63815e0f8e6078,0xe60f86e0f8e6078,0xb6078e638096078,0xe60614e0f96e062,0x9e0788e3181e0f8,0x7e098860781e060,0x760f8e6118ee078,0x4e098963008e1b8,0x26078e6098ee078,0x7607a0e07826078,0x1c9b1fc98e16078,0xfc3f110230fc831,0xc0570bc4f05c431,0x1c1459c2709c7f1,0x5c3f05c7c14c2f2,0xac7f20c2712c170,0xdc1706c3f3ec270,0xc170ac173ec171]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 6 (readPacked [0x9161b8a62836b66,0x8a6299161b8a629,0x96e1b8a62804e1b,0x8a6318d61b8a631,0x8e6300be0f8d61b,0x85e0f8e61b8fe0f,0x83e1b84e0f85e1b,0x86e2983e1794033,0x83e0b86e2983e0b,0x83e0f86e1b86e29,0x8762b83e178a055,0x83e178461986e29,0x83e1d86e2991831,0x83e5383e118c653,0x6238583e1183e29,0x25c6b24c5322c50,0x13c1710c531ac73,0x1a06b1ac2f1cc2f,0x14c170bc8b051ab,0x0bce305c141bc3f,0x1ac6f0fc4314c57,0x05ce305c6f05c1b,0x38106987fb05c33,0x6f8ce7d8ce818c8,0x0b8061d8ce6994e,0x018763002e0180e,0x03806018160580e,0x018060182601826,0x1b806338403d806,0x01806118060580e,0x018060180611806,0x431805f18075186,0x4718cd728ceb180,0x370dc0f1ac3707c,0x370dc7f0dc340ac,0x0f18c6301c070dc,0x3707c630707f03c,0x0700c2307c1f01c,0x1f00c2307c0308c,0x030dc0319c0318c,0xa6987d300c3700c,0x8e7d9183191e778,0x461191e7796e6e0,0xc61b8a61b8461b8,0x3e1b8460f8161b8,0x260f8261b83e318,0x404383e1b83e1b8,0x6e1183e0b86e0f9,0x3e0f86e1b86e0f8,0x7d0b390974e2818,0x8cf33cc7741c773,0x4c1315c171a01b0,0x4c201ec0b05c0b0,0x2c0b10c2302c242,0xc0822c0b0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 6 (readPacked [0x09639a68320d21c,0x05e0f8e01d9b638,0x8a60787e038760e,0x81e1f80e1d81e07,0x8e6023960e0fe03,0x80e0387e0f80e07,0x10e078260211e03,0x816038160387e0e,0x826021360381603,0x0ece027d30f5603,0x04cdf04cfb04d07,0x01c7f0dc0304cd3,0x00c2300c1301c17,0x01c0300c0301c03,0x00c0b00c0b00c03,0x28c0302c0822c03,0x02c0b00c0301c04,0x1a0d9fec0300c03,0x079d60609e060b6,0x0388e0f83e0607e,0x0f81e0381e0b806,0x0380e0380603806,0x01808e980e0211e,0x0b86e0180e0380e,0x0180e018160380e,0x018460380601806,0x5338c14753fd80e,0x2f3bc2f37d073ec,0x0f01c1f07c2f3bc,0x0f03c0f01c3701c,0x0f05c170109301c,0x0428c0707c5301c,0x4f01c0b01c0705c,0x0b01c0b07c1714c,0x0b01c0b01c0b01c,0xd6498a0198a6447,0x2e20106358e64b8,0x2e3585e1785e278,0x2e179160a3ae341,0x660b8284f87e298,0xde1f886299de178,0xde0b8de0b836358,0x5d30fa60b8660b9,0xbcdf41cfb14ce30,0x7c1f0bcef0bcef0,0x3c070dc0703c070,0x5c0426c0703c0f0,0x1c1f01c0f05c070,0x3c1709c0701c070,0x1c0b07c5301c0b0,0x1c0b01c0b01c0b0,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c18 : R 18 6 (readPacked [0xa1e57a6656211e0,0x9de59a7e59a265d,0x8c60f85e318466b,0x91e0781e058ce0f,0x81e0f82e0782e31,0x81e3981e0f86e0f,0x1660783e3581e0b,0x81e0781e3186e0e,0x2dd332ad3104607,0x2bcd72bd1b2b0b7,0x03c170dc2c0dcef,0x0fc0702c371fc07,0x01c6b01c0f07c0f,0x02c3701c0708c0b,0x02c0701c0719c07,0x01c3707c0f1ac07,0x01c7f01c0701c07,0x638586985e6a7fb,0x778a69e1768991e,0x0b86e1185e258a6,0x078160f85e1b83e,0x078385981e0f8d6,0x0b83e0b81e098c6,0x5f81e0f83e0f81e,0x1b83e0782e11818,0xd51360781e0781e,0xe830d27140c7051,0x430bcef0bcd70bc,0x3b03c1707c2f05c,0x0b0dc0703c6b01c,0x0703c0f03c1701c,0x0701c0b05c0432c,0x17010cf01c1f14c,0x0701c1f03c0701c,0x0704c0705c0701c,0x2e0f95e562eb84c,0x5e3196e0f8e6579,0x2e0f95e318a60f9,0x5e5816e078d6559,0x563196e0787e0f9,0x56562260f8e6079,0x560f86e0f95e079,0x160795e561b6079,0x5e118ee07956562,0xee319760794e0f9,0x5657a4e0795e098,0xfe078260795e079,0x5e078d60e186078,0x5e0784e3186e0f9,0x6e061be0781e079,0x9c7b2c0e0f06079,0x8c7729c832cca70,0x4c6f2cd1304c770,0xd11709caf29d230,0x8ca708c7704c6f1,0x4c771dd2f04c770,0x8c7704c402ec8f0,0x4c7704c4835c670,0x304c130]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c24 : R 24 6 (readPacked [0x926178f629911c2,0x8de2995657a6655,0x9561795e1789e0b,0x8a64182e3d95075,0x82e3d9568795637,0x8586382e2782e0d,0x82e0b956358a617,0x4c3fd82e4582e87,0x48ca743ca43bcb7,0x1fcd734ca745ca7,0x00c6300c630bc63,0x0dc0302c0b18c8f,0x00c0304c0319c07,0x00c67190f300c03,0x00c2300c1318c37,0x00c6700c0300c3b,0x6b8a69873300c03,0x8a1ae9187663876,0x0b86e2987e77876,0x058c60186e0180e,0x0f8060180611806,0x01806098060980e,0x1b83e001ee01806,0x018060180609816,0xac39cb03a461806,0x1f1c03b3ccac36c,0x0f0fc0719c0f1ac,0x3b1ac5703c0f1ac,0x1f1fc0703c6b01c,0x071ac1f1fc0719c,0x683ec0702c0702c,0x0c32c070fc071ac,0x0701c0701c1f03c,0x7140c071cc0440c,0x5e3ba3e6d9907fa,0x96398ce6d9e63ba,0x86098ce2b82e358,0x8e321e6058e6058,0x16058107b8705f8,0xdd0f2ad31096058,0xbd172bd272b0e32,0x2c0b03c340fcd32,0x2c371fc1f04c070,0x1c6301c0f19c070,0x2c071ac0f07c0f0,0x1c6b1a0fb01c070,0x5c3707c0c33c070,0x1c0701c0708c070,0xc070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c30 : R 30 6 (readPacked [0x926178f629911c2,0x8de5b95657a6655,0x9561785e1789e0b,0x8a64f82e3b9507f,0x82e3d9508395637,0x8586982e2782e0d,0x82e0b956358a617,0x4c3e982e4582887,0x450df44c5343c17,0x07c2f35c2f3bc2f,0x01c3701c0f01c0f,0x0110301c0f03c0f,0x07c0f03c1701c17,0x05c2f01c0701c07,0x02c1f14c0704c0f,0x02c0705c071ac07,0x759864a3b118c07,0x759be8da2e4da6e,0x3584e338ce3f8ce,0x2384e338ce338ce,0x3223e1f8708d876,0xeb291232ed30fa6,0xdf2ad1729d3729c,0x0318c7f00c673ac,0x0b18c6700c6718c,0x0304c070dc0319c,0x0319c0300c0319c,0x5300c1318c3700c,0x8f00c0300c3b00c,0xfe9873300c0300c,0x6e9b87661876758,0x6e1387e6f87e8ba,0x360186e0180e358,0x06018a6018261a2,0x46018260383e018,0x3e0180601806018,0x0601806098161b8,0x0cab4c3c1806018,0x5ca74dca746ca73,0x5c3700ceb37cab4,0x9c0304c071ac070,0x0c0f19c0319c031,0x9c0300c0701c030,0x0c0303c0700c671,0x0c0300c6700c130,0xc0319c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c36 : R 36 6 (readPacked [0xa6e119860ba61cc,0xa6e139be13a2e9b,0x8188f8060f80613,0x8060180e0380601,0x8060181e0380601,0x82e018260980601,0x846018260785e03,0xc26018d60182601,0x1cc9718cb72d1bd,0x18c532dc8b18c53,0x2dc9718cb71cc97,0x18cb70ec8318c6b,0x2d12718c6b0ec83,0x28caf2d19b18cb7,0x18c7328cbb18cb7,0x0dca728c6b0dcb3,0x0dcb328cbb2c12f,0x18cb70dcab18cb3,0x0dcb318cb70dcab,0x0dc2f18cbf18ca7,0x18cb70d15f18cb7,0x0dc231812b0dc7f,0x0dc3728c6318cbb,0x4b8e64b968c6783,0x49928d796e418d6,0x4b8e65d8e64b8d6,0x998d64b92e7b8d6,0x4396e558e64b956,0x2b8d6559566787e,0x2d968998e64b87e,0x9b8d61f8d64b87e,0xb74acb74c439960,0xb748cbb4dcb449c,0x230dc23080433ec,0x7f18c7f0dc470dc,0x1f18c1307c670dc,0x1f02c3707c7318c,0x3728c3707c3719c,0x3b07c130dc7f07c,0x630dc3707c470dc,0x5630271e0c1f07c,0x8e301ae51a6e302,0x1e1f83e1b85e300,0x0e018461b83e0f8,0x8e1b8061b8061d8,0x06078c61b81e1a3,0x0e0f83e31838a38,0x0e1b81e0183e1b8,0x2d30e661b8060f8,0xad370eccf0e13c5,0x0c230fcfb0fd231,0x014f0dc0301c3f0,0x0c0304c030ec370,0x8c0302c0707c030,0x0c0300c0300c030,0x0c0300c1302c370,0x300c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c42 : R 42 6 (readPacked [0xa68979ee4ba715e,0x8f825a086da5e4d,0x8be1f8ae2d88e2d,0x8d6238b63588e39,0x88e1387e358b63f,0x8e0ab87e1228e23,0x49ca733cab4c411,0x3ecab49cab4dca7,0x01c671ac0f0004f,0x00c6700c6700c23,0x00c6700c0303c67,0x01c6b01c6700c0b,0x03c0700c0300c03,0x00c3b00c0b00c03,0xe0c0319c0300c03,0x359063992e5b911,0x359264a3b65a286,0x3592e399663992e,0x55a663592e4a2a6,0x1f90e5b9563992e,0x1f8ae3595655a4e,0x1f8b0a58fe3992e,0x582c63587e3592e,0xdf03d370d134f06,0x0f0300303d07030,0x03011df07c0301c,0x0301c0455c0301c,0x0301c0300c0701c,0x0301c0b01c0701c,0x0b0dc0701c0f0fc,0x0701c071ac0301c,0x66679569878301c,0x585b95e8995e9b9,0xd6078d60e0a67d9,0x4e0b81e0781e038,0x160380e0f80e078,0x7e038160f846038,0x0e0f81e0780e038,0x0e0580e3980e038,0x31634c39980e398,0xec1744c174dc233,0xac0f00c1401c173,0x1c0700c0303c005,0x3c0300c0300c030,0x2c0b00c0300c030,0x2c0f11c0302c030,0x2c0302c0308c030,0xc030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c48 : R 48 6 (readPacked [0xa6e9399e4a3b118,0x8c82b9f693a464d,0x8ce358d6338ce23,0x8762384e338ce33,0x186322d61f870a7,0x2bd272c16f2ad31,0x16d072b0e32bd1b,0x1ac6707c7307c2c,0x05c0719c3701c0f,0x1a17301c0f03c0f,0x01c0f0fc1701c6b,0x01c0701c6b02c1f,0x03c0f11c0702c07,0x01c0701c0701c1f,0x9d92e9c57b01c73,0x6e1ce8f9369ba76,0x2d8be478ae33a6e,0x2584e322f63388e,0x32306338ce338d6,0x1f870bf8762384e,0x8f2dd311363230e,0x0f2eceb2d1272d1,0x370ec3817d032dd,0x3718c370bc370ec,0x9307c6304c1f1ac,0x0b0dc1f18c8f1c1,0x3707c730dc7307c,0x170dc1c70c3728c,0x3723c1f0dc4707c,0x61f4c1f07c630dc,0x809599e2831629a,0x2e280c62998e3f9,0x1e1d83e1b81e0b8,0x1e1f83e0783e238,0x1e3032e0783e098,0x3e0f85e078160f8,0x5e0782e0781e0f8,0x1e0781e1b81e0f8,0xc12f2ed39186078,0x8c8c19d0b2ccdb2,0x8c3b03c6b07c3f1,0x7c7303c3b1cc571,0x7c731f19303c3b0,0x3c6707c7303c670,0x3c1f28c8f07c730,0x7c73031cf03c730,0x8c370719703c3f0,0x303c0f03c0f1]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c54 : R 54 6 (readPacked [0x9ee4ba769da7140,0x8b8359c8759964b,0x8ce398762b87e47,0x33e11876338ae39,0x8461d8463834632,0x2cd30f563434e1d,0x2acc32accf2a16f,0x03c681bce32ad0f,0x01c0f07c0307c2f,0x67c0300c1300c67,0x02c1f00c0319c64,0x07c0f00c0300c67,0x00c0300c6700c0b,0xeac031cc0300c03,0x239d09999e17a61,0x1604e179c6179ae,0x0780e1181e0b83e,0x0782e03868d180e,0x0b85e0380e0781e,0x0380e0383e0381e,0x0583e3380e1180e,0x0580e0580e0580e,0x3733c2f4c39980e,0x1738c1743c17301,0x0701c0f00c1402c,0x0303c03001a700c,0x0303c0700c0300c,0x0302c0b00c0300c,0x0302c0f0bc0302c,0x0302c0302c0319c,0x7e2831629a6212c,0xde299ae3f9d09c2,0x1e1d83e1785e299,0x1e1f86e0783e178,0x660783e0783e0b8,0x1e0f85e07816303,0x4e0781e0f83e0f8,0x3e0782e0983e178,0x1e0781e0786e078,0xacb463cb74c4898,0xccb43bcb848cb74,0xbc270dc3f0f0741,0xac370dc3b08c370,0x7c6307c3705c631,0x7c0b18c8f1c1bb0,0x7c730dc1f0dc730,0x1c1f0ec3728c370,0x3c1f0dc1f11c371,0xc1f07c630dc372]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c60 : R 60 6 (readPacked [0x2f63e3263e3714a,0x8783e0f63e1e646,0x81e1b81e1f86e07,0x8c62983e0783e23,0x83e0784e0f81e0f,0x6c1e181e0786e0f,0x51c605fc1c65c1c,0x0dc1c21c1c3dc1c,0x00c1f03c0301c07,0x4ac0700c0f0dc0f,0x342e63430638339,0x0387046116341f6,0x018760788e0380e,0x018061d81e01806,0x01806018060780e,0x0c692098061f806,0x0440c0455c0461c,0x0f00c0403c0426c,0x0f00c0300c0300c,0x0300c3b00c0300c,0xd0ac2ce1635226c,0xde0a1a60b9ae0b9,0x060380e0f8060b9,0x060785e01800e58,0x160180605800e98,0x460781617856018,0x1601816018ce018,0x06018060780e018,0x160181601816018,0xacb34c411806058,0xcca842cab4ecab4,0x7c73000a73bcab4,0x0c0319c0301c0f0,0x0c0319c0308c1f0,0x9c1f0bc0302c030,0x0c3b00c0b00c671,0x0c0300c0307c0f0,0xcc0302c031cc030,0xc031]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c66 : R 66 2 (readPacked [0x9d0afa4e17a6212,0x06616156179ae23,0x80e05838e180e16,0x82e03868e780e07,0x82e0380e0781e07,0x80e0f80e0782e03,0x81e0b85e0380e03,0x80e0583e3380e11,0x80e0580e0580e05,0x3ac97491986b26d,0x0e0af3f11045c97,0x0ec5715c3f1ac7f,0x0ec6719c231cc67,0x0ec230ec2071c3f,0x31a1df]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (chunkSafe Layer3.safe c0) (appendSafe (chunkSafe Layer3.safe c6) (chunkSafe Layer3.safe c12))) (appendSafe (chunkSafe Layer3.safe c18) (appendSafe (chunkSafe Layer3.safe c24) (chunkSafe Layer3.safe c30)))) (appendSafe (appendSafe (chunkSafe Layer3.safe c36) (appendSafe (chunkSafe Layer3.safe c42) (chunkSafe Layer3.safe c48))) (appendSafe (chunkSafe Layer3.safe c54) (appendSafe (chunkSafe Layer3.safe c60) (chunkSafe Layer3.safe c66)))))
end Layer2
end Step130505Sens.B8
namespace Step130505Sens.B8
open Step130505Sens Step130505Sens.SixInputPrefix Step130505Sens.SixInputCompact Step130505Sens.MorningSuffix
namespace Layer1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book1 page1 page2 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0x9ee7d9d021a2136,0x8b6799e6499ce7f,0x830118e63f8e003,0x8e0178e6198663f,0x06e238b60d8b81f,0x05018074258360c,0x2300f38c8f3b010,0x27c6f26c5402c57,0x14c17110271bc77,0x1b0331bc2f0bc2f,0x15c170bc8f05103,0x0bc3305c140ec43,0x1bc7310c471502b,0x0504705c7305c1b,0x879883084b05c33,0x4601e7997e840b6,0x279664d85e3f8ae,0x2982e3998659968,0x580de5985e1785e,0x598e62b9560b8f6,0x0b8360b8fe580ee,0x2b85e160ae0b8a6,0x0a0fe0b82e598de,0xd81ed109b60b91e,0xf324d0417d0338c,0x7012c7323c8738c,0x730cc7b0dc7c19c,0x6b1305318c701cc,0x2136c1b06c73110,0x0e8ba2e779ae53a,0x3e5590e779ce85a,0x1e1a10e3d940419,0xc61a11e4590e3d9,0xf04993e2e116278,0x7ccf45094264618,0x7cc3230133f0581,0x3cc027c6f21c772,0xec7727c6f26c9c4,0x7c9c2ac6f27c772,0xcc7727cb041c6f2,0xccb02bc4322cc32,0x0c7727c4316c6f2,0x0c6f27c43170a32,0xcb82dc6f1]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 6 (readPacked [0xa2e879b859a2136,0x9080b9ee87a0653,0x89e3d9464e18651,0x88e3990e399405d,0x88e1414e279462f,0x3b097434258f05f,0x2601b3ecc738cd3,0x33c4b26c5723cc3,0x1fc5714c7727cc0,0x320d72dc8313c2f,0x0bc7315c8f0bc73,0x1dcb72ecbb15c8f,0x0bc5315c8f0b10b,0x1dc4b32c2f150d3,0x6fa26884db0bc2f,0x740c66d94e6a136,0x4d8a64f91e4c03e,0x6f90e478e64c1b6,0x4d8b6461c6238e0,0xecff63e1ce23856,0x873009f300cf300,0x200902330067320,0x6705c1f1bc3b0fc,0x971d0f307c6707c,0x1f0ec7707c0b19c,0x3b2bc3b07c770ec,0x1f12c3b12c1f05c,0x670ec3b25c1f0ec,0xa62a1d1ccc1f07c,0xd6401105014e2a1,0x960787e2a0562a0,0x2e078861d81e0f8,0xc87b81e0f81e0f8,0x3e0783e1781e058,0x2e0981e0783e0f8,0x1e0781e1d81e078,0x70c8350d8a06078,0xc02c1b073270ab2,0xd0f30fc431bc600,0x8c3f1ac5b1dc6b1,0xfc203dc431a0fb0,0x31b0ff0fc230]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 2 (readPacked [0x15e5818e5c1b9ea,0x06e580ee5811e58,0x8060f8ee078481c,0x826018d60381e1d,0x806358d07d80601,0x806018d60583e01,0x8d6018160f81e01,0x806018060180601,0x2fc2c393998063b,0x11c141fc14240b4,0x01c1f00c1400c14,0x03c03000ff00c07,0x03c0700c0300c03,0x02c0b00c0300c03,0x02c0f0bc0302c03,0x02c0302c031ac03,0xc03]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (chunkSafe Layer2.safe c0) (appendSafe (chunkSafe Layer2.safe c6) (chunkSafe Layer2.safe c12)))
end Layer1
end Step130505Sens.B8
namespace Step130505Sens.B8
open Step130505Sens Step130505Sens.SixInputPrefix Step130505Sens.SixInputCompact Step130505Sens.MorningSuffix
namespace Layer0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book0 page0 page1 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 1 (readPacked [0x0200a0300e04136,0x840020000401e12,0x840178460582813,0x80e080660d83e09,0x80e018460605605,0x18281b]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (chunkSafe Layer1.safe c0)
end Layer0
theorem final : ¬Possible full target (MorningSuffix.rootState 8 3) := Layer0.safe 0 _ (by decide +kernel)
end Step130505Sens.B8
namespace Step130505Sens.B9
open Step130505Sens Step130505Sens.SixInputPrefix Step130505Sens.SixInputCompact Step130505Sens.MorningSuffix
def book0 : Codebook := ⟨[], #[0x6f,0xcf,0xdb,0x70cb24,0xb0c714,0xb24860,0x151470c,0x1b65104]⟩
def words0 : Array Nat := #[]
def page0 := pageBank words0 11 1 7 #[0x7e]
def book1 : Codebook := ⟨[], #[0xf,0x1b,0x1f,0x27,0x2b,0x2f,0x33,0x37,0x47,0x4b,0x4f,0x53,0x57,0x5b,0x5f,0x63,0x67,0x6f,0x77,0x87,0x8b,0x8f,0x93,0x97,0x9b,0x9f,0xa3,0xa7,0xab,0xb3,0xc3,0xc7,0xcb,0xcf,0xd3,0xdb,0x107,0x10b,0x113,0x11b,0x123,0x133,0x143,0x14b,0x153,0x163,0x183,0x18b,0x193,0x70cb24,0x70cb34,0xb0c714,0xb24860,0xb34c70,0xf7db60,0x130c714,0x130cb24,0x151470c,0x155c70c,0x1b5c714,0x1b65104,0x1b75514]⟩
def words1 : Array Nat := #[0xffff0000ffff,0xff00ff00ff00ff,0x3333333333333333,0x8888888888888888,0xaa00aa00aa00aa00,0xaaaa0000aaaa0000,0xc0c0c0c0c0c0c0c0,0xcc00cc00cc00cc00,0xcccc0000cccc0000,0xeeeeeeeeeeeeeeee,0xf0f00000f0f00000,0xfafafafafafafafa,0xfcfcfcfcfcfcfcfc,0xff000000ff000000,0xffaaffaaffaaffaa,0xffccffccffccffcc,0xfff0fff0fff0fff0,0xffffaaaaffffaaaa,0xffffccccffffcccc,0xffffff00ffffff00]
def page1 := pageBank words1 10 21 13 #[(readPacked [0x7e23f0df44fa17d,0xc87e3b71df8cfc5,0xafcc7e5bf29f92f,0x7bf39f9]),0x147e9bf49fa2fd07e]
def book2 : Codebook := ⟨[], #[0x7,0xb,0xf,0x13,0x17,0x1b,0x1f,0x23,0x27,0x2b,0x2f,0x33,0x37,0x3b,0x43,0x47,0x4b,0x4f,0x53,0x57,0x5b,0x63,0x67,0x6b,0x6f,0x73,0x77,0x83,0x87,0x8b,0x8f,0x93,0x97,0x9b,0xa3,0xa7,0xab,0xb3,0xc3,0xc7,0xcb,0xd3,0xe3,0x103,0x107,0x10b,0x113,0x123,0x143,0x183,0x203,0x70cb24,0x70cb34,0xb0c714,0xb0c734,0xb24860,0xb24a60,0xb24a68,0xb34860,0xb34c60,0xb34c70,0xc34704,0xf0cb24,0xf34704,0xf3470c,0xf34714,0xf34b0c,0xf34c60,0xf7db60,0xf7db64,0xf7db70,0x1124b0c,0x1259514,0x130c714,0x130cb24,0x130cb34,0x151470c,0x1524b0c,0x153470c,0x155c70c,0x1b5c714,0x1b5cf34,0x1b5d514,0x1b64b04,0x1b64b0c,0x1b65104,0x1b65114,0x1b65124,0x1b6530c,0x1b65514,0x1b69258,0x1b71458,0x1b75104,0x1b75504,0x1b75514]⟩
def words2 : Array Nat := #[0xff000000ff,0x333300003333,0xaaaa0000aaaa,0xcccc0000cccc,0xff000000ff00,0xffff0000ffff,0xf000f000f000f,0x33003300330033,0xaa00aa00aa00aa,0xcc00cc00cc00cc,0xff000000ff0000,0xff00ff00ff00ff,0xffffff00ffffff,0x303030303030303,0x2222222222222222,0x3300330033003300,0x3333000033330000,0x3333333333333333,0x3333ffff3333ffff,0x33ff33ff33ff33ff,0x5555ffff5555ffff,0x55ff55ff55ff55ff,0x7777777777777777,0x8800880088008800,0x8888888888888888,0xa8a8a8a8a8a8a8a8,0xaa00aa00aa00aa00,0xaaa0aaa0aaa0aaa0,0xaaaa0000aaaa0000,0xaaaa8888aaaa8888,0xaaaaaa00aaaaaa00,0xaaaaffffaaaaffff,0xbbbbbbbbbbbbbbbb,0xc0c0c0c0c0c0c0c0,0xc8c8c8c8c8c8c8c8,0xcc00cc00cc00cc00,0xcc88cc88cc88cc88,0xccc0ccc0ccc0ccc0,0xcccc0000cccc0000,0xcccc8888cccc8888,0xcccccc00cccccc00,0xccccffffccccffff,0xccffccffccffccff,0xeaeaeaeaeaeaeaea,0xeeeeeeeeeeeeeeee,0xf0c0f0c0f0c0f0c0,0xf0f00000f0f00000,0xf0f0c0c0f0f0c0c0,0xf0fff0fff0fff0ff,0xf3f3f3f3f3f3f3f3,0xf8f8f8f8f8f8f8f8,0xfaf0faf0faf0faf0,0xfafa0000fafa0000,0xfafafafafafafafa,0xfc00fc00fc00fc00,0xfcf0fcf0fcf0fcf0,0xfcfcfcfcfcfcfcfc,0xff000000ff000000,0xff00aa00ff00aa00,0xff00ffffff00ffff,0xff33ff33ff33ff33,0xffaa0000ffaa0000,0xffaaff00ffaaff00,0xffaaffaaffaaffaa,0xffc0ffc0ffc0ffc0,0xffcc0000ffcc0000,0xffccff00ffccff00,0xffccffccffccffcc,0xfff00000fff00000,0xfff0ff00fff0ff00,0xfff0fff0fff0fff0,0xffff8888ffff8888,0xffffaa00ffffaa00,0xffffaaaaffffaaaa,0xffffc0c0ffffc0c0,0xffffcc00ffffcc00,0xffffccccffffcccc,0xffffff00ffffff00]
def page2 := pageBank words2 9 170 23 #[(readPacked [0x09f6700be80017d,0xe80037d0c06fa00,0x20cfa1815f43023,0x9f4e833e9b067d3,0xa2066d440cfa801,0x0cfa9c19f52033e,0x54]),(readPacked [0x19f5b033ead067d,0xeba067d740c7ae4,0x80cfb0019f5e033,0x9f65033ec7067d8,0x80077d9c0cfb341,0x14fa0025f40043e,0x18]),(readPacked [0x31f4005be8c0b7d,0xe9d0c7d3618ba64,0x818fa8831b51063,0x1f53863ea40c5d4,0xb90c7d5e18faac3,0x18fb3431f62063e,0x9c]),(readPacked [0x35f67062ec70c5d,0xe800f7d001cfa00,0x224fa0045f40083,0x9f4d893e9912753,0xa2126d4224fa744,0x24fa8849951093a,0x48]),(readPacked [0x49f5d093eb6127d,0xec7127d8024faf4,0x424db3849f65093,0x1f4009bec412756,0x9d157d0028fa905,0x2efa0059f400abe,0x32]),(readPacked [0x65f800c3f00177d,0x32219764432dc74,0xe32fc9c65d910cb,0x5ea20cbb4e197e8,0x221b7e0034fd286,0x36fc9c6df910db7,0x5e]),(readPacked [0x75b910ebf001c7e,0xf271d7e483afc88,0xe3afd1075f9c8eb,0x9b800fbf001e7e8,0x2422664844ec908,0x44fce889f961137,0x9c]),(readPacked [0x89b9d113736226e,0x747226e8244dd00,0xc44dd2c89ba5113,0xdd8011bf41224e9,0x4c247e7448bc008,0x4afd1091da7123f]),(readPacked [0x9df80133b00267e,0xf4a277e804efce8,0x050fd349dda713b,0x5f8014bf0028760,0x002b7d0054fb38a,0x60dd1cbdb801737]),(readPacked [0xcdf80193e80317d,0xf00357e0068fc00,0xc72fc00e1f801bb,0xd7a71d2f473a5e9,0x003e7e0078fa00e,0x84fc0105f801fbf]),(readPacked [0x15fa7223f00437e,0xf00487e008cfc01,0x082bc0131f8024b,0x16113500326d0])]
def book3 : Codebook := ⟨[], #[0x7,0xb,0xf,0x13,0x17,0x1b,0x1f,0x23,0x27,0x2b,0x2f,0x33,0x37,0x43,0x47,0x4b,0x4f,0x53,0x57,0x5b,0x63,0x67,0x6b,0x73,0x83,0x87,0x8b,0x93,0xa3,0xc3,0x103,0x70cb24,0x70cb34,0x724860,0x734c70,0x825104,0xb0c714,0xb0c734,0xb24860,0xb24864,0xb24870,0xb24a64,0xb24a68,0xb34860,0xb34c60,0xb34c70,0xb34e70,0xb64860,0xb65104,0xc34714,0xe34b0c,0xf34714,0xf34860,0xf34b0c,0xf34c60,0xf35514,0xf75514,0xf7db60,0xf7db70,0xf7db74,0x130c714,0x130cb24,0x130cb34,0x135c714,0x151470c,0x153470c,0x1534b0c,0x155c70c,0x1b5c714,0x1b5cf34,0x1b5d514,0x1b61458,0x1b65104,0x1b65124,0x1b6530c,0x1b65314,0x1b65324,0x1b65514,0x1b69060,0x1b69258,0x1b69458,0x1b71458,0x1b75104,0x1b75114,0x1b75504,0x1b75514,0x1b75534]⟩
def words3 : Array Nat := #[0xaa000000aa,0xff000000ff,0x33ff000033ff,0x3f3f00003f3f,0x55ff000055ff,0x777700007777,0xaaaa0000aaaa,0xcccc0000cccc,0xeeee0000eeee,0xfafa0000fafa,0xff000000ff00,0xffaa0000ffaa,0xffff0000ffff,0xf000f000f000f,0xf00ff000f00ff,0xfffff000fffff,0x33003300330033,0x3300ff003300ff,0x33ffff0033ffff,0x3f003f003f003f,0x5500ff005500ff,0x55ffff0055ffff,0xaa00aa00aa00aa,0xcc000000cc0000,0xcc00cc00cc00cc,0xff000000ff0000,0xff00ff00ff00ff,0xffffff00ffffff,0x303030303030303,0x30f030f030f030f,0x3ff03ff03ff03ff,0x505ffff0505ffff,0x50f050f050f050f,0x707070707070707,0x2222222222222222,0x22aa22aa22aa22aa,0x3300330033003300,0x3300ff003300ff00,0x3333000033330000,0x3333330033333300,0x3333333333333333,0x333333ff333333ff,0x3333777733337777,0x3333ffff3333ffff,0x333f333f333f333f,0x3377337733773377,0x33ff000033ff0000,0x33ff33ff33ff33ff,0x3737373737373737,0x555555ff555555ff,0x5555777755557777,0x5555ffff5555ffff,0x555f555f555f555f,0x55ff000055ff0000,0x55ff55ff55ff55ff,0x5757575757575757,0x7700770077007700,0x7777000077770000,0x7777777777777777,0x77ff77ff77ff77ff,0x8800880088008800,0x8880888088808880,0x8888888888888888,0x8888aaaa8888aaaa,0x8888cccc8888cccc,0x8888ffff8888ffff,0x88aa88aa88aa88aa,0x88ff88ff88ff88ff,0xa8a8a8a8a8a8a8a8,0xaa00aa00aa00aa00,0xaa00aaaaaa00aaaa,0xaa00ffffaa00ffff,0xaa80aa80aa80aa80,0xaaa0aaa0aaa0aaa0,0xaaaa0000aaaa0000,0xaaaa8080aaaa8080,0xaaaaaa00aaaaaa00,0xaaaaffffaaaaffff,0xaaffaaaaaaffaaaa,0xbbbb0000bbbb0000,0xbbbbbbbbbbbbbbbb,0xc0c08080c0c08080,0xc0c0c0c0c0c0c0c0,0xc0c0f0f0c0c0f0f0,0xc0c0ffffc0c0ffff,0xc0ffc0ffc0ffc0ff,0xc8c0c8c0c8c0c8c0,0xc8c8c8c8c8c8c8c8,0xcc00cc00cc00cc00,0xcc00cccccc00cccc,0xcc00ff00cc00ff00,0xcc00ffffcc00ffff,0xcc88cc88cc88cc88,0xccc0ccc0ccc0ccc0,0xcccc0000cccc0000,0xcccc8888cccc8888,0xcccccc00cccccc00,0xccccccffccccccff,0xcccceeeecccceeee,0xccccffffccccffff,0xccff0000ccff0000,0xccff00ffccff00ff,0xccffccccccffcccc,0xccffccffccffccff,0xeac0eac0eac0eac0,0xeaea0000eaea0000,0xeaeac0c0eaeac0c0,0xeaeaeaeaeaeaeaea,0xeeccaa00eeccaa00,0xf0c0f0c0f0c0f0c0,0xf0f00000f0f00000,0xf0f0c0c0f0f0c0c0,0xf0f0fff0f0f0fff0,0xf0ff0000f0ff0000,0xf0fff0fff0fff0ff,0xf2f2f2f2f2f2f2f2,0xf3f0f3f0f3f0f3f0,0xf3f3f0f0f3f3f0f0,0xf3f3f3f3f3f3f3f3,0xf3fff3fff3fff3ff,0xf5fff5fff5fff5ff,0xf7f7f7f7f7f7f7f7,0xf8f8f8f8f8f8f8f8,0xfaf0faf0faf0faf0,0xfafa0000fafa0000,0xfafafafafafafafa,0xfbfbfbfbfbfbfbfb,0xfc00fc00fc00fc00,0xfcf0fcf0fcf0fcf0,0xfcfcfcfcfcfcfcfc,0xff000000ff000000,0xff00aa00ff00aa00,0xff00ffaaff00ffaa,0xff00ffffff00ffff,0xff33ff33ff33ff33,0xffaa0000ffaa0000,0xffaaff00ffaaff00,0xffaaffaaffaaffaa,0xffc00000ffc00000,0xffc0c0c0ffc0c0c0,0xffc0ffc0ffc0ffc0,0xffcc0000ffcc0000,0xffccff00ffccff00,0xffccffccffccffcc,0xffccffffffccffff,0xfff00000fff00000,0xfff0ff00fff0ff00,0xfff0fff0fff0fff0,0xfff3fff3fff3fff3,0xffffaa00ffffaa00,0xffffaaaaffffaaaa,0xffffc0c0ffffc0c0,0xffffcc00ffffcc00,0xffffccc0ffffccc0,0xffffccccffffcccc,0xffffff00ffffff00,0xffffffc0ffffffc0]
def page3 := pageBank words3 8 504 32 #[(readPacked [0x03f027d0000017d,0x53026d0053027d0,0x9027d9c53026d00,0x027d005f027d005,0x27d0062027d0061,0x7d0090027d00820,0xd0000037d005903,0x0000057d0053046,0x67d]),(readPacked [0x30d076d3f0d0779,0x3f077d003407795,0x60779003f077900,0x077d004b0779004,0x77d0053076d0053,0x7d005f077d00590,0xd0064077d006307,0x0090077d0082077,0x94077d]),(readPacked [0x04e07790000077d,0x640875007e07790,0x00a7d0000097d00,0x0c7d530d0b6d000,0xd6d003d0d7d0000,0x65533f0d75533f0,0xd5f3f0d75533f0d,0x643f0d75943f0d7,0x903f0d75]),(readPacked [0x0400d79973f0d79,0x450d7d00410d7d0,0x60d6d53460d7d00,0x0d6d004a0d7d534,0xd6d534e0d6d534b,0x6559530d7559530,0xd6c530d6d59530d,0x7e530d6d83530d3,0x83530d2d]),(readPacked [0x6530d6d83530d6d,0x530d6d8a530d6d8,0x30d6d94530d6d8d,0x0d4d9c530d6d975,0xd7d00540d6d8d53,0x1d00580d7500580,0xd83590d5d83590d,0x005a0d7d86590d5,0x5b0d7d]),(readPacked [0x05e0d7d005d0d7d,0x5f0d3d005e0d750,0xf0d35975f0d3d83,0x0d7500600d7d9b5,0xd6d00610d7d0060,0x7d007b0d7d006e0,0xd00800d7d007c0d,0x94830d1d00810d7,0x9c830d1d]),(readPacked [0x08d0d7d00880d3d,0x8f0d7d008e0d3d0,0xd0d5d00920d3d00,0x0d6900710d6d008,0xe7d003f0e7d6c53,0x7d00000f7d004b0,0xd003f1175000010,0x009c117d004b117,0x127d]),(readPacked [0x053146d0000137d,0x00147d8d53144d0,0x0157d008d145d00,0x176d0000167d000,0x87d005f177d0053,0x55001a197d001a1,0x59c1b195d591b19,0x531b1a6d0030197,0x591b1a5d]),(readPacked [0x0461a5d003f1a7d,0x531a6d00531a7d0,0x91a5d00591a7d00,0x1a7d005f1a7d005,0xa7d00681a7d0067,0x7d00901a7d00821,0xd00941a5d00001a,0x004f1a79009c1a5,0x3d1b5d]),(readPacked [0x33f1b65533f1b75,0x3f1b5d5f3f1b755,0x61b5d9c3f1b5d94,0x1b5d53461b4d534,0xb5d6f461b5d5f46,0x6d534b1b7d004a1,0xd594b1b5d534b1b,0x004d1b5d944b1b5,0x59531b4d]),(readPacked [0x9531b6559531b55,0x531b5d59531b455,0x31b6d98531b6d9c,0x1b4d8d531b4d9c5,0xb659c531b4d9453,0x5d00591b5d68531,0x59c591b5d99591b,0x005e1b5d90591b5,0x5e1b55]),(readPacked [0x0611b5d9c5f1b5d,0x651b7d9c611b5d0,0xe1b6d9c681b5d00,0x1b6d946f1b4d006,0xb5d007c1b5d0070,0x5d00811b5d00801,0xd008e1b7d9c821b,0x008d1b5d00891b5,0x8f1b5d]),(readPacked [0x0931b5d9c901b5d,0x991b5d00961b5d0,0x31b69009c1b5d00,0x1c6d00531c7d6c5,0xc7d00591c5d0053,0x5d00941c5d005f1,0xd004b1d7d009c1c,0x00001e7d009c1d7,0x1f7d]),(readPacked [0x000217d0000207d,0x4b237d0000227d0,0xc237d0053236500,0x257d0000247d009,0x57d00532565004b,0x750000267d009c2,0xd004b277d003f27,0x009c287d009c277,0x4b3f2975]),(readPacked [0x43f2975533f2965,0x3f2975003f29759,0xf2971773f29659c,0x296553462975973,0x96d004a297d5346,0x65534b2975534b2,0xd944b297d534b29,0x904b2975774b296,0x4d297d]),(readPacked [0x35129650050297d,0x53296d595329655,0x329756c5329659c,0x29659c532975835,0x965835329657e53,0x658a53296587532,0x5945329658d5329,0x975329650053296,0x98532965]),(readPacked [0xd5329459c532965,0x5d2975005829758,0x02975005e297500,0x297d007c297d006,0x95d9483295d007d,0x7d0084295d9c832,0xd0089297d008829,0x0096297d0092297,0x99297d]),(readPacked [0x06e29659c77296d,0x902975008d29750,0x32961008d29559c,0x2a7d00002a7d6c5,0xb7d00602b75009c,0x7d003f2c7500002,0xd004b2c7d00462c,0x008a2c7d00832c7,0x972c7d]),(readPacked [0x09b2c75009c2c7d,0x002d7d005e2d750,0x02e7d00002d7500,0x2f7d00302f7d000,0x07d00002f7d0059,0x6d59533065004b3,0x500533075005330,0x0083305d0053306,0x99307d]),(readPacked [0x0903075009c307d,0x00317d005831750,0x0337d0000327d00,0x346d003f347d000,0x46d0053347d534b,0x7d0059347d00533,0xd0082347d005f34,0x0094347d0090347,0x357d]),(readPacked [0x053377d0000367d,0x5f377d0053376d0,0x0387d006f377d00,0x3a7d0000397d000,0xb7d533f3b650000,0x7500533b6d004b3,0xd00533b6500533b,0x009c3b7d00943b7,0x903b75]),(readPacked [0x0003c7d00973b79,0x5e3e7600533d660,0xb3f6600003e7e00,0x3f669c533f76534,0xf6694533f668d53,0x469c533f6698533,0x6005e3f768d533f,0x00863f7d00613f7,0x773f6d]),(readPacked [0x06e3f6600643f75,0x8e3f76008d3f760,0xd3f56008f3f7600,0x3f626c533f62008,0x079975f3f729753,0x7d0000427d00004,0xe0000447d000043,0x8d53464e9853466,0x86465d]),(readPacked [0x077466d008d465e,0x8647790000477d0,0x0487d0000477900,0x494e0053496e000,0xa6e008d495e8d53,0x66006f4a6e00534,0xe8d534b6e59534b,0x8d534b4e94534b6,0x5e4b7e]),(readPacked [0x0644b7d005e4b76,0x6e4b6e00684b7d0,0x74b7d00734b7d00,0x4b3e008d4b7e007,0xb6d008d4b5e008e,0x6e6c534b6a00774,0xe00534d7e00534c,0x0077516d00534d6,0x605266]),(readPacked [0x056536d0055536d,0x595346005853660,0x953669859536683,0x53469c595366995,0x366005d53668d59,0x668d5e5346005e5,0x600615366006053,0x0069536e9c61536,0x6a536e]),(readPacked [0x086537d006b536e,0x7c536e0073536d0,0x3534e007d536e00,0x534e9483534e8d8,0x36d0084534e9c83,0x6e0088536e00865,0xe008b536e008953,0x0092536e008c536,0x96536e]),(readPacked [0x09d536e0099536e,0x8d534e8d8b534e0,0x853659d8d534e9c,0x577e0000557d006,0x97d000057760000,0x5d0086597d005c5,0x60077596d008659,0x00865a7d006e596,0x5c7d]),(readPacked [0x06f5e6600835e5e,0x9a5e7600835e560,0x65f7d008d5e5600,0x615e00965f3e008,0x47d009c627d0083,0x7d009c647d00866,0xd0000667d000065,0x0000697e009c687,0x6d7e]),(readPacked [0x07c6f6e009c6e6e,0x9c777d0000727d0,0x0797d0000787d00,0x827d00007a7d000,0x35e008d835e0086,0x7d0000857d008f8,0xd0091867d009086,0x00008b7e0000867,0x8c7e]),(readPacked [0x0009a7e009c8e3e,0x9c865d0094865d0,0xc8d5e008d8b5e00,0x746d009d8d5e009,0x66d0000756d0000,0x6d007e776d00007,0xd0083776d007f77,0x008a776d0087776,0x94776d]),(readPacked [0x000776d0095776d,0x9c776d0097776d0,0x953626c58536200,0x536a6c6a536a6c5,0x9c6c])]
def book4 : Codebook := ⟨[], #[0x7,0xb,0xf,0x13,0x17,0x1b,0x23,0x27,0x2b,0x33,0x37,0x43,0x47,0x4b,0x53,0x63,0x83,0x734c70,0xb24860,0xb24a68,0xb34c70,0xf34b14,0xf34c68,0xf7db70,0x130cb24,0x130cb34,0x1b65104,0x1b6530c,0x1b65314,0x1b65324,0x1b69258,0x1b69260,0x1b69470,0x1b71458,0x1b75504,0x1b75514,0x1b75534]⟩
def words4 : Array Nat := #[0x3f0000003f,0xaa000000aa,0xff000000ff,0x2a2a00002a2a,0x333f0000333f,0x33ff000033ff,0x3f3f00003f3f,0x55ff000055ff,0xaaaa0000aaaa,0xeaea0000eaea,0xfafa0000fafa,0xffaa0000ffaa,0xffff0000ffff,0xfffff000fffff,0x3300ff003300ff,0x33ffff0033ffff,0x3f0000003f0000,0x3f003f003f003f,0x3f3f3f003f3f3f,0x3fffff003fffff,0x5500ff005500ff,0x55ffff0055ffff,0xcc00cc00cc00cc,0xff000000ff0000,0xff00c000ff00c0,0xff00ff00ff00ff,0xffffff00ffffff,0x3ff000003ff0000,0x505ffff0505ffff,0x113355ff113355ff,0x15153f3f15153f3f,0x1515ffff1515ffff,0x153f153f153f153f,0x2222222222222222,0x222a222a222a222a,0x22aa22aa22aa22aa,0x3300330033003300,0x3333330033333300,0x3333333333333333,0x333333ff333333ff,0x3333777733337777,0x3333ffff3333ffff,0x333f0000333f0000,0x333f333f333f333f,0x3377337733773377,0x33ff000033ff0000,0x33ff330033ff3300,0x33ff33ff33ff33ff,0x3737373737373737,0x373f373f373f373f,0x555555ff555555ff,0x55557f7f55557f7f,0x5555ffff5555ffff,0x557f557f557f557f,0x55ff000055ff0000,0x55ff55ff55ff55ff,0x7700770077007700,0x7777777777777777,0x777f777f777f777f,0x77ff77ff77ff77ff,0x8080aaaa8080aaaa,0x8800880088008800,0x8800888888008888,0x8800aaaa8800aaaa,0x8880888088808880,0x8888888888888888,0x8888aaaa8888aaaa,0x8888cccc8888cccc,0x88aa88aa88aa88aa,0x88ff000088ff0000,0x88ff88ff88ff88ff,0xa8a8a8a8a8a8a8a8,0xaa00aa00aa00aa00,0xaa00aaaaaa00aaaa,0xaa00ffffaa00ffff,0xaa80aa80aa80aa80,0xaaa0aaa0aaa0aaa0,0xaaaa0000aaaa0000,0xaaaa8080aaaa8080,0xaaaaaa00aaaaaa00,0xaaaaaa80aaaaaa80,0xaaaaffffaaaaffff,0xaaffaaaaaaffaaaa,0xbbbb0000bbbb0000,0xc0c08080c0c08080,0xc0c0c0c0c0c0c0c0,0xc0c0c0f0c0c0c0f0,0xc0c0c0ffc0c0c0ff,0xc0c0ccc0c0c0ccc0,0xc0c0e0e0c0c0e0e0,0xc0c0eaeac0c0eaea,0xc0c0f0f0c0c0f0f0,0xc0c0ffc0c0c0ffc0,0xc0c0ffffc0c0ffff,0xc0ff0000c0ff0000,0xc0ffc0c0c0ffc0c0,0xc0ffc0ffc0ffc0ff,0xc8c0c8c0c8c0c8c0,0xc8c8c8c8c8c8c8c8,0xcc00cc00cc00cc00,0xcc00cccccc00cccc,0xcc00ccffcc00ccff,0xcc00ff00cc00ff00,0xcc00ffffcc00ffff,0xcc88cc88cc88cc88,0xccc0ccc0ccc0ccc0,0xccc0ffffccc0ffff,0xcccc0000cccc0000,0xcccc8888cccc8888,0xcccccc00cccccc00,0xccccccffccccccff,0xcccceeeecccceeee,0xccccffffccccffff,0xccffcc00ccffcc00,0xccffccccccffcccc,0xccffccffccffccff,0xd5d5ffffd5d5ffff,0xeac0eac0eac0eac0,0xeaea0000eaea0000,0xeaeac0c0eaeac0c0,0xeaeaeac0eaeaeac0,0xeaeaeaeaeaeaeaea,0xeeccaa00eeccaa00,0xf0c0f0c0f0c0f0c0,0xf0c0f0f0f0c0f0f0,0xf0f00000f0f00000,0xf0ff0000f0ff0000,0xf0fff0fff0fff0ff,0xf2f2f2f2f2f2f2f2,0xf3f0f3f0f3f0f3f0,0xf3f0fff0f3f0fff0,0xf3f3f0f0f3f3f0f0,0xf3f3f3f0f3f3f3f0,0xf3f3f3f3f3f3f3f3,0xf3f3f7f7f3f3f7f7,0xf3fff3fff3fff3ff,0xf7f0f7f0f7f0f7f0,0xf7f7f7f7f7f7f7f7,0xf8f8f8f8f8f8f8f8,0xfaf0faf0faf0faf0,0xfafa0000fafa0000,0xfafafafafafafafa,0xfbfb0000fbfb0000,0xfc00fc00fc00fc00,0xfc00fffffc00ffff,0xfcf0fcf0fcf0fcf0,0xff000000ff000000,0xff00aa00ff00aa00,0xff00ff3fff00ff3f,0xff00ffaaff00ffaa,0xff00ffffff00ffff,0xffaa0000ffaa0000,0xffaaff00ffaaff00,0xffc00000ffc00000,0xffc0c0c0ffc0c0c0,0xffc0ffc0ffc0ffc0,0xffc0ffffffc0ffff,0xffcc0000ffcc0000,0xffccff00ffccff00,0xffccffccffccffcc,0xfff00000fff00000,0xfff0fff0fff0fff0,0xfff30000fff30000,0xffffaa00ffffaa00,0xffffaaaaffffaaaa,0xffffc0c0ffffc0c0,0xffffcc00ffffcc00,0xffffccc0ffffccc0,0xffffff00ffffff00,0xffffffc0ffffffc0]
def page4 := pageBank words4 7 560 40 #[(readPacked [0x6014d000056016d,0x00009c015d009c5,0x20375000056026d,0x005642036500564,0x603650064560365,0x009c56034d006e5,0x7036d006f560365,0x00007c036d00005,0xc035d00009e033d,0x007a56036900009,0x56046d]),(readPacked [0x0057d00006a0575,0x006456066500000,0x20765000056066d,0x005649076d00564,0x6086d0064560765,0x00006c083d00005,0x5096956420d0961,0x00003e097900563,0x209690056420965,0x005642097100564,0x56420961]),(readPacked [0x20979006c420971,0x000042097900a24,0x209710070420971,0x00a042097100714,0x809790000440979,0x005649097900004,0xd09790056490969,0x00564e096900004,0x6096d0064560965,0x00a256096d009c5,0x56096d]),(readPacked [0xa096d009c56094d,0x00005c096d00005,0xa097500006a097d,0x00007c096d00006,0xe093d00009c097d,0x00009c095d00009,0x609690056520969,0x008e560969007a5,0x309710000630979,0x00008b097900006,0x8c0979]),(readPacked [0x60a690000560a6d,0x0000560b6d007a5,0xe0d650000560c6d,0x006a410d7500563,0x20d650000410d7d,0xa256420d659c564,0x20d659c56420d45,0x006a420d75005c4,0x20d75007c420d65,0x009e420d35009c4,0x9c420d55]),(readPacked [0x20d617a56420d61,0xa56c420d31a5564,0x90d4d0056440d65,0x009c490d5d9c564,0xc0d4d00564c0d6d,0x009c4c0d5d9c564,0x50d6500564d0d6d,0x0063560d65006d5,0x60d459364560d05,0x9764560d4593645,0x9c64560d45]),(readPacked [0x60d650065560d65,0x006a560d6500695,0x60d659c6a560d45,0x006e560d65006d5,0x60d6d0076560d6d,0x9c93560d0d008c5,0x60d0da293560d0d,0x0098560d2da9935,0x60d2d009a560d2d,0x9c9a560d0d00a15,0x590d6d]),(readPacked [0x20d7d00005d0d6d,0x0000620d7500006,0xa0d1500936a0d1d,0x009c6a0d5500936,0x60d7d00936e0d1d,0x009c930d1d00007,0xa0d3d009f930d1d,0x009c9a0d1d00009,0x60d617a63560d61,0x0000560e6d7a645,0x420f75]),(readPacked [0x6116d0000421075,0x009c56114d00005,0xc115d000000117d,0x005642126500009,0x212759c56421245,0x009c42125500004,0x9125d005649124d,0x00564c124d00004,0xe126d00004c125d,0x9c564e124d00564,0x4e127d]),(readPacked [0x61245009c4e125d,0x006a56124500645,0x6124d00a956124d,0x00006a125500aa5,0xa125d0000a9125d,0x000056136d0000a,0x6146d000000137d,0x009c56144d00005,0xc145d000000147d,0x000056156d00009,0x56166d]),(readPacked [0xa18450064181755,0x00003e185d64561,0x218650056421875,0x00a242185d00564,0x9184d005649185d,0x00004d185d00564,0x61855006456184d,0x006456186500645,0x6186d0064561845,0x009c56184d00005,0xa256184d]),(readPacked [0x6186500a956184d,0x007456186500735,0xa185d000064185d,0x00006a185500006,0x2185d00006e185d,0x00007c186d00007,0x0185d00008c185d,0x000092185d00009,0xc185d00009e183d,0x00009f185d00009,0x56531869]),(readPacked [0x618690064531859,0x000056196d007a5,0x11a5500563e1a45,0x0000411a5d006a4,0x21a65a956421a55,0x9c56421a45a6564,0x21a45a256421a45,0x006a421a55a9564,0x21a55006e421a55,0x009f421a55009c4,0xa656491a4d]),(readPacked [0xd1a4d00564c1a4d,0x007e4d1a4d00564,0xe1a4d64564e1a45,0xa2564e1a4d9c564,0xe1a55006a4e1a5d,0x009c4e1a5d006a4,0x01a5d00564f1a6d,0x0056501a4d00565,0x61a450064561a45,0xa764561a45a6645,0xa964561a45]),(readPacked [0x61a45006a561a45,0xa96e561a45006e5,0x61a6d0076561a4d,0x008c561a4d00785,0x61a4d0099561a4d,0x00a7561a4d00a45,0x61a4d00a9561a4d,0xa974561a4500aa5,0x21a550000621a5d,0x007c641a4500006,0x7e6a1a45]),(readPacked [0xc1a1d00a86a1a55,0x0000721a5d00a46,0xb1a5d0000761a5d,0x00a97c1a4d00007,0xe1a1d008c7e1a4d,0x0000a81a5d00a99,0x61a497a64561a41,0x0064561b45a97a5,0x61b4d009c561b4d,0x00a9561b4d00a25,0x6a1b5d]),(readPacked [0xe1b5d00006a1b55,0x00009c1b5d00006,0x01c7d00009f1b5d,0x0000561d6d00000,0x61f6d0000001e7d,0x000056206d00005,0x6216d007a562069,0x000000217d00005,0x6226500564e2265,0x00002c237500a95,0x6a2375]),(readPacked [0xe2479000000237d,0x000056246500004,0x6256500564e2565,0x00a956266500a95,0x927650000412775,0x9c56492745a6564,0xc2765009c492755,0x9c564c274500564,0xd2765009c4c2755,0x9c564e276500564,0xa2564e2765]),(readPacked [0xe274500564e2765,0x006a4e27759c564,0xe2775007c4e2765,0x009c4e2755009c4,0xf27657a564e2761,0x005650277500564,0x427650056502765,0x007656276500565,0x627650077562765,0x008c56276500785,0x8d562765]),(readPacked [0x627459c93562745,0x009856276500945,0x627650099562765,0x009b562765009a5,0x6276500a1562765,0x00a756276500a45,0x6276500a9562765,0x9c9a56274500aa5,0x62745a99c562745,0x0000622775aa9c5,0x936a2755]),(readPacked [0xc27650000762775,0x009c93275500a97,0xa275500009b2775,0x00a99c2755009c9,0x6276100aa9c2755,0xa97a5627617a775,0x628650000422875,0x00a956286500005,0x52965000093285d,0x000056296500005,0xa5422a71]),(readPacked [0xa2b7500002c2b75,0x0000002b7d00006,0x22c750000412c75,0x006a4e2c7500004,0xe2c7500004e2c7d,0x0000562c6500004,0xa2c55009c562c45,0x0000932c5d00936,0x32c5500007e2c65,0x0000a82c7500009,0x9c2c55]),(readPacked [0x62d650000882c65,0x0056302e6500005,0x62e6d0064562e65,0x0000002f7d00005,0x6304500564e3065,0x00a656306500935,0x6306500a7563065,0x009c56304500a95,0x6306100007c3065,0x0000563165007a5,0x7a563161]),(readPacked [0x0327d0000623275,0x000000327500000,0x6336d000056337d,0x000056346d00005,0x635650056423565,0x009c56356d00645,0x6354d00a256356d,0x00006a357d009c5,0xc356d00006a3575,0x00009c357d00007,0x9e353d]),(readPacked [0x6356900009c355d,0x000056366d007a5,0xc365d009c56364d,0x000056376d00009,0x6386d00006c373d,0x009c56384d00a65,0x6396500009c385d,0x0000a9395d00005,0x63a7500564e3a65,0x009c563a6500a95,0xa2563a65]),(readPacked [0x63a6500a6563a65,0x009c563a4500a95,0xc3a6500006a3a75,0x00009c3a7500007,0x63a6100009c3a55,0x00006a3b7500a55,0x63c650000003b7d,0x0000563d6d00005,0x73e5d00a6563e66,0x00004a3f7900009,0x644079]),(readPacked [0x641660000004079,0x009c56414600005,0xa427900009c4156,0x005e56426500004,0x642650097564275,0x00aa56426600975,0x642469c9a564246,0xaa9c564246a99c5,0x7425d00005e4275,0x009c9a425600a29,0xa99c4256]),(readPacked [0x7437900aa9c4256,0x0000a9437900009,0x0467d0000564565,0x000056476500000,0x6496d0000a9475d,0x009756495d005e5,0xe497d009756494d,0x0000564a6d00005,0x64a690097564a69,0x0000644a7900005,0x97644a59]),(readPacked [0x64b6d0000654a79,0x009a564c4e00005,0x74d5d00009a4c5e,0x006a564e6600009,0x64e0e9c6a564e46,0x0074564e659c9a5,0xa4e1e009c6a4e56,0x0000814e6d009c9,0x64e6d0000824e6d,0x0064564f6600008,0x9c56504e]),(readPacked [0x6506d00009c505e,0x000056516e00008,0xc515e009c56514e,0x000086546d00009,0xb566d000058566d,0x00645e566500005,0x0566d00005f566d,0x006461564500006,0x2566600a961564d,0x006864566500006,0x9764564d]),(readPacked [0x456550078645666,0x009764566500976,0x456460097645645,0x009b645646009a6,0x8566d0097655665,0x00936a564600006,0x5566d009a6a5646,0x000079566e00007,0x5566d00007f566d,0x000096566d00009,0x97566d]),(readPacked [0x7564d00009d566d,0x00a297564d009c9,0xc564d00a997564d,0x00a96f5665009d9,0x8566500a9745665,0x000000587d00008,0x75c6d0000005b7d,0x00009c5e6d00009,0xc5e4d0000a25e6d,0x00009c614d00009,0x7e6266]),(readPacked [0x6636500009c6256,0x00008a636500008,0x7645d000096645d,0x000000667d00009,0xb6a75000097675d,0x0000976a5d00006,0xa6a560000976a55,0x0000866a6500009,0x06b7d0000886a65,0x0000866d6500000,0x876d65]),(readPacked [0x0727d0000976e5d,0x0000977c6d00000,0x78c5d0000977d6d,0x000097905d00009,0x7925d000000917d,0x00009e973d00009,0xc975d0000009d7d,0x00009f975d00009,0xc804d00009d9c5d,0x0000a9816d00009,0xa9826d]),(readPacked [0x9846d000000836d,0x0000a9856d0000a,0xf866d00008d866d,0x000094864d00008,0x9866d000098866d,0x0000a1866d00009,0x4866d0000a3866d,0x0000a7866d0000a,0x0876d0000a9866d,0x000000896d00000,0x977a5669])]
def book5 : Codebook := ⟨[], #[0x7,0xb,0xd,0x13,0x15,0x17,0x1b,0x1d,0x23,0x2d,0x33,0x43,0xb25260,0xb35470,0xf34b14,0x1b65324,0x1b75534]⟩
def words5 : Array Nat := #[0x3f0000003f,0xff000000ff,0x2a2a00002a2a,0x3f3f00003f3f,0xaaaa0000aaaa,0xeaea0000eaea,0xffff0000ffff,0x3f0000003f0000,0x3f003f003f003f,0x3f3f3f003f3f3f,0x3fffff003fffff,0xff000000ff0000,0xff00c000ff00c0,0xff00ff00ff00ff,0xffffff00ffffff,0x1515153f1515153f,0x15153f3f15153f3f,0x222a222a222a222a,0x22aa22aa22aa22aa,0x3333333333333333,0x333f0000333f0000,0x333f333f333f333f,0x33ff330033ff3300,0x33ff33ff33ff33ff,0x373f0000373f0000,0x373f373f373f373f,0x5555557f5555557f,0x555555ff555555ff,0x55557f7f55557f7f,0x5555ffff5555ffff,0x7700770077007700,0x7740774077407740,0x7777777777777777,0x777f777f777f777f,0x77ff77ff77ff77ff,0x8080aaaa8080aaaa,0x8800880088008800,0x8800888888008888,0x8800aaaa8800aaaa,0x8880888088808880,0x8880aaaa8880aaaa,0x8888888888888888,0x8888cccc8888cccc,0x88bf88bf88bf88bf,0x88ff880088ff8800,0x88ff88ff88ff88ff,0xaa00aa00aa00aa00,0xaa00aaaaaa00aaaa,0xaa80aa80aa80aa80,0xaaa0aaa0aaa0aaa0,0xaaaa0000aaaa0000,0xaaaa8080aaaa8080,0xaaaaaa00aaaaaa00,0xaaaaaa80aaaaaa80,0xaaffaaaaaaffaaaa,0xc0c0c0c0c0c0c0c0,0xc0c0c0ffc0c0c0ff,0xc0c0e0e0c0c0e0e0,0xc0c0eaeac0c0eaea,0xc0c0f0f0c0c0f0f0,0xc0c0ffffc0c0ffff,0xc0ff0000c0ff0000,0xc0ffc0c0c0ffc0c0,0xc8c0c8c0c8c0c8c0,0xc8c0ffffc8c0ffff,0xc8c8c8c8c8c8c8c8,0xcc00cc00cc00cc00,0xcc00cccccc00cccc,0xcc00ccffcc00ccff,0xccc0ccc0ccc0ccc0,0xccc0eeeaccc0eeea,0xccc0ffffccc0ffff,0xcccccc00cccccc00,0xccffcc00ccffcc00,0xd5d5ffffd5d5ffff,0xeac0eac0eac0eac0,0xeaeac0c0eaeac0c0,0xeaeaeac0eaeaeac0,0xeaeaeaeaeaeaeaea,0xf0c0f0c0f0c0f0c0,0xf0f00000f0f00000,0xf0ff0000f0ff0000,0xf3ff0000f3ff0000,0xfaf0faf0faf0faf0,0xff000000ff000000,0xff00ff3fff00ff3f,0xff00ffaaff00ffaa,0xff00ffffff00ffff,0xffc00000ffc00000,0xffc0c0c0ffc0c0c0,0xffc0ffc0ffc0ffc0,0xffc0ffffffc0ffff,0xffcc0000ffcc0000,0xfff0fff0fff0fff0,0xffffc0c0ffffc0c0,0xffffff00ffffff00,0xffffffc0ffffffc0]
def page5 := pageBank words5 6 270 47 #[(readPacked [0x0a28000382a0165,0xca8055402d9c150,0xb67054048a00016,0x080005b2a025500,0xc0da40001c1501b,0x867006ca0000e0b,0x000382504650000,0x5c40001c1282b08,0x500af2000118a01,0xb382a0561000000,0x402f1c1502b0805,0x0a820000e0a8158,0xb67054]),(readPacked [0x2b080003a2a0561,0x8a815c40001e150,0x00a0540ac200011,0x880005b2a057100,0x815440002e95029,0x70560ac200016ca,0x05b382f05490000,0x5a40002d9782ac8,0x620a920000e0c41,0x05b31055900b670,0x40001c1902b4800,0x0a8a000118e0159,0xb68c70]),(readPacked [0x2aa805b5938050d,0xd6414740002da30,0x0084700ac200016,0x480004c38056900,0x015e40002a1c02b,0x00800ae20000010,0x000004c05790000,0x9840001c1503308,0x340ee8000108e01,0x0001a077c000080,0x0000231103ba000,0x0eca000000881df,0x7050]),(readPacked [0x3aa805b38280745,0x0a81c140002d940,0xb6b2540e2b6d64e,0xe80593831070d00,0x01d940002c98838,0x86700e0a000100e,0x0554638070500b2,0xd5402ca31c03828,0x8c0e2a00016d001,0xb382a08450000b2,0x40002d95042a805,0x10ba0000e0c4213,0x62]),(readPacked [0x422800043380845,0x1182154000231c0,0x007050128a00000,0x280000028095500,0x825140301c1504a,0xc05412aa0184e0a,0x000612a09550000,0x5540231c1984a28,0x6a129a000118cc2,0x00035095d000070,0x40001c1b04a6800,0x12aa000000d8257,0x80]),(readPacked [0x5a2800043380a45,0xca82d5402d9c150,0x007062169a00016,0x2800000310b5d00,0x02d14000219c05a,0x008c16aa000118e,0x00038250c450000,0x1740002314062a8,0x54188a000000a03,0xe382a0c4500b670,0x40001c188626805,0x188a0000e0c8313,0x8670]),(readPacked [0x622800046380c45,0x0e03134000249c0,0x00a870189a00013,0xe80004a380c4500,0x031540000020062,0x009818ba0000010,0x04338370c410000,0x594027a19c06208,0x5e1a9a0000e0a83,0x043380d45000070,0x402f9c128722800,0x1c8a0000e0a0391,0xc27054]),(readPacked [0x722804638330e45,0x0d839340219c1a0,0x0080701c8a0000e,0x6804d43380e4500,0x03914000271c072,0xa2801c8a000128e,0x00046380f450000,0x594000001c08368,0x2a24ea00010ce04,0x033161271000000,0x400023198938800,0x24ca000000cc49e,0x70]),(readPacked [0x92a80005b381245,0x0cc4d84000002d8,0x00be7026ca0000e,0xa80593831144500,0xc50140002c988a2,0xb266282b6d64e0c,0x05b3835144500b6,0x1940002d9a8a2a8,0x6c288a0000e0d85,0x05b36145500b670,0x4000271c0a32800,0x2ce8000000a055d,0x8c3c]),(readPacked [0xb328000001e167c,0x0cc59140001c198,0x00b6662caa016ce,0x280005538164500,0x459540002c9c0b2,0x00a62cca0000016,0x000003817650000,0x1940001c1a0c328,0x70308a000134e06,0x05a3818450000b2,0x4000000d0cba800,0x34ca0000010065d,0x70]),(readPacked [0xd2a800000511a65,0x0e06db4000002d8,0x00b670369a00000,0x68000005b1b5d00,0xc71740002d9c0e2,0x86703aca0000016,0x00046381e650000,0x83402da31c0f228,0x8c3caa016d64e07,0x05b591e1d0000b6,0x40002f9c0fb2800,0x3e8a00016ce07d1,0xc070]),(readPacked [0x0b280005b382045,0x4e08514000309c1,0xc0b670428a016d6,0xa80615b38214500,0xc85540002dac90a,0xc2b642aa0001816,0x000003822650000,0x9540002d9c11228,0x7046ca0000016c8,0x0382a24610000be,0x4000002d9226800,0x4a8a0000f4e0959,0xb070]),(readPacked [0x3b0800038302661,0x4e0a118000219c1,0x00b08c50aa00016,0xe80000048287500,0x4a158000002c142,0x008c52e20000016,0x00038302a610000,0x9940001c9c15328,0x7054ca0000fce0a,0xb58382a450000ac,0x402f2c1c1522805,0x54ea01716ce0a91,0x72]),(readPacked [0x53280005b3d2a65,0xcf4a9140002f1e9,0x00b8b654aa00016,0x280003b382a6100,0x0b5740002d9c162,0xbe705cca0000000,0x0005b382e450000,0xd34000301c17228,0x705e9a0000fce0b,0x03b382f690000ac,0x4000001d97bc800,0x608200010ce0c18,0xb08670]),(readPacked [0x8a6800044383061,0x0e0c5340002c1c1,0x00007a62da00017,0xe80005b3d314d00,0x0c934000002e18a,0x007a64da000160e,0x059463833060000,0x1940002ca3198b0,0x7c708a00010cece,0x0433f3845000086,0x40002b219c22800,0x708a00015d0ce11,0xb086]),(readPacked [0xc3280005c433845,0x118e11400000229,0x00b88c708a00016,0x680005849384500,0x0e1340002c261c2,0x009470ca0001615,0x000005b3b6d0000,0xd34000002f1db68,0x8c7aca0000016ce,0x05b463d45000000,0x400000261eb6800,0x7a1a00000150f5b,0xb6b2]),(readPacked [0xfa68000005b3e4d,0x10501d4000002d9,0x0000b080ba00000,0xb00000058405500,0xd19d4000002ca02,0x00b88caa0000011,0x000005346650000,0x174000002da5a68,0xb6a49a000001613,0x0004a3759000000,0x2c27a19c20800])]
def book6 : Codebook := ⟨[], #[0x7,0xb,0xd,0x13,0x15,0x19]⟩
def words6 : Array Nat := #[0x3f0000003f,0x2a2a00002a2a,0x3f3f00003f3f,0xaaaa0000aaaa,0xffff0000ffff,0x3f0000003f0000,0x3fffff003fffff,0xff000000ff0000,0xff00c000ff00c0,0x1515153f1515153f,0x15153f3f15153f3f,0x222a222a222a222a,0x22aa22aa22aa22aa,0x3333333333333333,0x333f333f333f333f,0x33ff33ff33ff33ff,0x373f373f373f373f,0x5555557f5555557f,0x55557f7f55557f7f,0x5555ffff5555ffff,0x7700770077007700,0x7740774077407740,0x7777777777777777,0x777f777f777f777f,0x77ff77ff77ff77ff,0x8080aaaa8080aaaa,0x8800880088008800,0x8880888088808880,0x8888888888888888,0x88bf88bf88bf88bf,0x88ff880088ff8800,0x88ff888088ff8880,0x88ff88ff88ff88ff,0xaa80aa80aa80aa80,0xaaaa0000aaaa0000,0xaaaa8080aaaa8080,0xaaffaaaaaaffaaaa,0xc0c0c0c0c0c0c0c0,0xc0c0eaeac0c0eaea,0xc0c0ffffc0c0ffff,0xc0ffc0c0c0ffc0c0,0xc8c0c8c0c8c0c8c0,0xc8c0eaeac8c0eaea,0xc8c0ffffc8c0ffff,0xc8ffc8c0c8ffc8c0,0xccc0ccc0ccc0ccc0,0xccc0ffffccc0ffff,0xccffcc00ccffcc00,0xd5d5ffffd5d5ffff,0xeaeac0c0eaeac0c0,0xff00ff3fff00ff3f,0xff00ffffff00ffff,0xffc00000ffc00000,0xffc0ffc0ffc0ffc0,0xffc0ffffffc0ffff,0xffffffc0ffffffc0]
def page6 := pageBank words6 5 100 46 #[(readPacked [0x051000026170164,0x617015400d8985c,0x000986c09840003,0x1c0000261903640,0x1104780000a8441,0x00b86011c000000,0x840000018047800,0xc04410000987011,0x0d8701144036261,0x7635261d0401000,0x040900d8d474104,0xd48810640352622]),(readPacked [0x10540352e260405,0xa2604610000d4b8,0x000d8a811440002,0x550000261105640,0x1805640000d8441,0xd89860151000026,0x140003618055400,0xc051500d4987014,0x0d4a81454000351,0x4000261c0645000,0x065500000070195,0x98701d14000002a]),(readPacked [0x1d54000001c0755,0x61c0845000000a8,0x000a89821140002,0x990000261b09450,0x100b64000098382,0x00b85031c000026,0x8400000140c7800,0x30c410000988c31,0x0d88c3144036262,0x400035260c45000,0x0d61000000d4315,0xc89835840002624]),(readPacked [0x391000026120e64,0x6120e5400d89848,0x00098503d900003,0xd5003626140f440,0x230f050000d8503,0x00d48c3c5403526,0x500002613106400,0xc11740000d0a845,0x000d04570000002,0x400000351155000,0x141500d4b898501,0xe0985514000352e]),(readPacked [0x611400038261645,0x42e18540000d498,0x00000bc61d00003,0x1540000034185c0,0x221a49000000d46,0x00d8b8691400036,0x1400036351a0d00,0x61b450000a4986d,0x09c986d84000332,0x400034261c45000,0x1c650000dc98711,0xd8a071140000028]),(readPacked [0x741400000371c55,0x8261e4500d8d4a0,0x00000987d140003,0x174000002e20550,0x262145000000008,0x00d4a0883400038,0x94000342a264500,0xe2745000000b89d,0x0d8d49c34000362,0x4000002a2865000,0x2a55000000b4a95,0xb5740000037]),(readPacked [0xc43400036312e45,0x02625410000d8d4,0xaca9c40003])]
def book7 : Codebook := ⟨[], #[0xd,0x15]⟩
def words7 : Array Nat := #[0x3f0000003f,0x2a2a00002a2a,0xaaaa0000aaaa,0xffff0000ffff,0x15153f3f15153f3f,0x222a222a222a222a,0x22aa22aa22aa22aa,0x333f333f333f333f,0x3700373f3700373f,0x373f373f373f373f,0x55557f7f55557f7f,0x5555ffff5555ffff,0x7700770077007700,0x7700777f7700777f,0x7740774077407740,0x777f777f777f777f,0x77ff77ff77ff77ff,0x8880888088808880,0x88bf888088bf8880,0x88ff888088ff8880,0x88ff88c088ff88c0,0xc0c0c0c0c0c0c0c0,0xc0c0ffffc0c0ffff,0xc8c0c8c0c8c0c8c0,0xc8c0eaeac8c0eaea,0xc8ffc8c0c8ffc8c0,0xccc0ccc0ccc0ccc0,0xd5d5ffffd5d5ffff,0xff00ff3fff00ff3f,0xff00ffffff00ffff,0xffc00000ffc00000,0xffc0ffc0ffc0ffc0,0xffc0ffffffc0ffff]
def page7 := pageBank words7 4 40 38 #[(readPacked [0x3c05100160d0144,0x800161102600058,0x00a03500058280d,0x3400058400d8002,0x080400d42016100,0x80c45f161203010,0x001f180311007c4,0x100404007c28105,0x60007c401051f16,0x583019800160705]),(readPacked [0x3019420160c0640,0x100160b07600080,0xf0c08147c583020,0x954008070211001,0x000002570000180,0xc299001e160a440,0x0000210a5400005,0x1b0e5400006429c,0x440000003970000,0x8458411001e1610]),(readPacked [0x5c4110000171064,0x100002110540080,0x016134500745845,0x545000058511400,0x685914000161])]
def book8 : Codebook := ⟨[], #[0xd]⟩
def words8 : Array Nat := #[0xaaaa0000aaaa,0x222a222a222a222a,0x3700373f3700373f,0x373f373f373f373f,0x7700773f7700773f,0x7700777f7700777f,0x7740777f7740777f,0x777f777f777f777f,0xc0c0c0c0c0c0c0c0,0xd5d5ffffd5d5ffff,0xffc00000ffc00000,0xffc0ffc0ffc0ffc0]
def page8 := pageBank words8 3 8 36 #[(readPacked [0x08010000b040110,0x24000b080110b09,0x00009034400c0a0,0x090644000090544,0x90744000])]
end Step130505Sens.B9
namespace Step130505Sens.B9
open Step130505Sens Step130505Sens.SixInputPrefix Step130505Sens.SixInputCompact Step130505Sens.MorningSuffix
namespace Layer8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book8 page8 (fun _ => none) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 0x30001400000000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 2 0x0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page8 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (chunkSafe noNext c0) (chunkSafe noNext c6))
end Layer8
end Step130505Sens.B9
namespace Step130505Sens.B9
open Step130505Sens Step130505Sens.SixInputPrefix Step130505Sens.SixInputCompact Step130505Sens.MorningSuffix
namespace Layer7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book7 page7 page8 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 0xc0005000e00e803 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 6 0x2005003002801 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 6 (readPacked [0x000080160200814,0x300015800060500]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c18 : R 18 6 (readPacked [0x0002b01c000a000,0x003800f0100c0a6,0x2]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c24 : R 24 6 (readPacked [0x801800000002003,0x6007]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c30 : R 30 6 (readPacked [0xc000a000e00f003,0x500600301]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c36 : R 36 4 0x800e803c00f803 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page7 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (chunkSafe Layer8.safe c0) (appendSafe (chunkSafe Layer8.safe c6) (chunkSafe Layer8.safe c12))) (appendSafe (appendSafe (chunkSafe Layer8.safe c18) (chunkSafe Layer8.safe c24)) (appendSafe (chunkSafe Layer8.safe c30) (chunkSafe Layer8.safe c36))))
end Layer7
end Step130505Sens.B9
namespace Step130505Sens.B9
open Step130505Sens Step130505Sens.SixInputPrefix Step130505Sens.SixInputCompact Step130505Sens.MorningSuffix
namespace Layer6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book6 page6 page7 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0x808400800400800,0x80183605e300]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 6 (readPacked [0x01d007c0501b802,0x480e03a00601d4]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 6 (readPacked [0x900900124024004,0x900918280e]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c18 : R 18 6 (readPacked [0x9a0100760401814,0x3402018c0320181,0x181178200140cd8,0xc07c210]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c24 : R 24 6 (readPacked [0x80300f684403818,0x0b01d20680ec100,0x4801a8]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c30 : R 30 6 (readPacked [0x280600000000000,0x9f01021]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c36 : R 36 6 (readPacked [0x3c07f0040013006,0x7804f00910]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c42 : R 42 6 (readPacked [0x020440a60408014,0x9005c080560402b,0x7004]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c48 : R 48 6 (readPacked [0x019f00800000000,0x280880f982a08]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c54 : R 54 6 (readPacked [0x020500a60409814,0x1740b0300664017,0xb83003f40]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c60 : R 60 6 (readPacked [0x80170504c0a5804,0xc009002002]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c66 : R 66 6 (readPacked [0x3e200d10380f01a,0x2c080a6804e83c0,0x1826040530]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c72 : R 72 6 (readPacked [0x01021826058101e,0xc0170201518069f,0x3e017]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c78 : R 78 6 (readPacked [0xb04c082103d0006,0x801b04c080a4401,0x301c0427c0c144]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c84 : R 84 6 (readPacked [0x1a5074084a0e010,0x3001704c080a4c0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c90 : R 90 6 (readPacked [0x32017050158280a,0x17021a00b382c04,0x9c]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c96 : R 96 4 (readPacked [0x28c140560a0a814,0x6c02e0181e01800]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe Layer7.safe c0) (chunkSafe Layer7.safe c6)) (appendSafe (chunkSafe Layer7.safe c12) (chunkSafe Layer7.safe c18))) (appendSafe (appendSafe (chunkSafe Layer7.safe c24) (chunkSafe Layer7.safe c30)) (appendSafe (chunkSafe Layer7.safe c36) (chunkSafe Layer7.safe c42)))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer7.safe c48) (chunkSafe Layer7.safe c54)) (appendSafe (chunkSafe Layer7.safe c60) (chunkSafe Layer7.safe c66))) (appendSafe (appendSafe (chunkSafe Layer7.safe c72) (chunkSafe Layer7.safe c78)) (appendSafe (chunkSafe Layer7.safe c84) (appendSafe (chunkSafe Layer7.safe c90) (chunkSafe Layer7.safe c96))))))
end Layer6
end Step130505Sens.B9
namespace Step130505Sens.B9
open Step130505Sens Step130505Sens.SixInputPrefix Step130505Sens.SixInputCompact Step130505Sens.MorningSuffix
namespace Layer5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book5 page5 page6 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0x080040f60600014,0x29846100101ec23,0xd61184014c23080,0x800f08c2308c0c2,0xc2303c230]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 6 (readPacked [0x6f0000c0a78000c,0x978185a94018080,0x0180e0181e06090,0x2c09c000704581e,0x138001006]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 6 (readPacked [0x09029818138181e,0x0780e1181850c0c,0x203460180e01846,0x000ac2308c2308c,0x6060cb308c0303c,0xc0c1960180e0184,0xc0301c0308]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c18 : R 18 6 (readPacked [0x03079846078001e,0x14c0301c0308c0f,0x030bc0c19607818,0x46118405ec0301c,0x460181e01840178,0xc2303c0708079b8,0xc0700]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c24 : R 24 6 (readPacked [0x0a60781e1180028,0x0114e0003b08c00,0x1780018e02b08c0,0x9c000778]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c30 : R 30 6 (readPacked [0x5a047800122c81e,0x80c16c11c300028,0xc700c000b047003,0x0c201e440f0340c,0x300c0301c230]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c36 : R 36 6 (readPacked [0x58100f960182019,0x80a1ba58000c066,0x60209e020960231,0xc040a60380e0180,0x81e038460619301,0x806018060380607,0x1]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c42 : R 42 6 (readPacked [0x80603846018405a,0x0505b8060180601,0x00603550e4140e8,0x102c2180e0b7b05,0x046880b01006f02,0x60180098270120b,0x180]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c48 : R 48 6 (readPacked [0x8009a278140b841,0x1858160c041ce01,0xa20602dd601800a,0x60006823ce01800,0x00322b81c0a3580,0x3000680f03d8]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c54 : R 54 6 (readPacked [0x800b02e0240a046,0x01c03030dd80601,0x00c0701c2300c07,0x018060216b00c03,0x018060180603806,0x2300c0707040416,0x0300c0419c0303c,0x58260a841c0301c,0x08864de01800bd8,0x80e0381e020d600,0x60380601]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c60 : R 60 6 (readPacked [0x008f98461185823,0xf98000fee118461,0x06038085aee0003,0x0e118060380e038,0x8c0301c17010c98,0xc041cc0301c0f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c66 : R 66 6 (readPacked [0x8083b8060380850,0x0bc2c3760380e07,0x0bc0f0bc2f0bc2f,0x0180050c2f08073,0x178403b85e1785e,0x9014c0308c0c0f6,0xc00056162]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c72 : R 72 6 (readPacked [0x03c0c0a60185814,0x2b08c000a60602b,0x30bc000a6000]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c78 : R 78 6 (readPacked [0x01c003260185814,0x1ec2f03c2f0bc2f,0x11806001930bc20,0x038060385e0181e,0x035fc2308033806,0x3e0160c2308]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c84 : R 84 6 (readPacked [0x301c07000dd0006,0x708c0703c0708c0,0x60180e0a20b01c0,0xe038183f8060784,0xc003260380e0386,0xc0703c0703c0420,0x840a614301c070c,0x81e061189384611,0x22c0c54035]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c90 : R 90 6 (readPacked [0x308c2c12442a810,0x0002116160422c2,0x1c030108d10068b,0x301c2300c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c96 : R 96 6 (readPacked [0x8460180e0b80864,0x1e6021160180e07,0x01c2301c0700c04,0xc04084780e0006b,0x380607808c411a3,0x2317c086038460]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c102 : R 102 6 (readPacked [0x81e07808bb81850,0x03c000a60780847,0x023160380e00143,0x070807980e11806,0x181ac0701c2300c,0x930002126078]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c108 : R 108 6 (readPacked [0x80603846018085a,0x2402980e0380849,0x1785e1784050c0c,0x580a6178404581e,0x181e060530b1]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c114 : R 114 6 (readPacked [0x0bc23060f18580a,0x0bc2f0bc0f03c2f,0x298080ac2f0808f,0x0e018185ac2f000,0x0e0380e1180e018,0x3c0703c07010b58,0x303c0703c2f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c120 : R 120 6 (readPacked [0x81e118060382864,0x0a60380e0185e01,0xc00054c01b00094,0x29c00270498000a,0xac]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c126 : R 126 6 (readPacked [0x7000b54e001401a,0xc29c2f0bc070bc0,0xe1785e1615b0bc2,0xb598585585e0385,0xbc2f01c2f0bc2c2,0x0381846b70b0af0,0x2981e0181e0617e,0xc0c2e0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c132 : R 132 6 (readPacked [0x0202b010158080a,0xa60780814c04056,0x303c040]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c138 : R 138 6 (readPacked [0x010c40f60218014,0x3d81e021901ec0f,0xd60002b01c04250,0xd43309c0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c144 : R 144 6 (readPacked [0x0290cc0f6614010,0x26d818541a024c0,0x1616b7c0c2b0d41,0x0380e0181e01806,0x03010b03c603806,0x0f01c0701c0f03c,0x301c0436c]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c150 : R 150 6 (readPacked [0x80e0381e0216850,0x00c04376021be07,0x00c0300c0301c03,0x018083cc0300c17,0xe00860180e0380e,0x2d6021784c07ae0,0x01c0701c0700c0c,0xc0708c0f]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c156 : R 156 6 (readPacked [0x81e0180e158585a,0x3a07980e0380e07,0x28c0301c0301c00,0x504660181e03808,0x030bc0700c2f0b0,0x2f08c030bc0f0bc,0x060185e0216b0bc,0x560180601806038,0x1c0f0bc2f0b0543,0xf30bc230bc230]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c162 : R 162 6 (readPacked [0x080c40f60018014,0x29846001901ec03,0x361180014c03080,0xe00]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c168 : R 168 6 (readPacked [0x600d00d60219814,0xb0d40d7a30810f4,0xc070e035f006fb0,0x3f]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c174 : R 174 6 (readPacked [0x81e0385e1780856,0xb03071fe1784617,0x0857ff08c0701c3,0x461785e0385e178,0x061f80007a06178,0x46060a308c0c0a6,0x181e118]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c180 : R 180 6 (readPacked [0x03029840800081e,0x3d81e118401ec23,0x582c1bb08c20020,0x5e0785e0380e178,0xb05c3ae1785e118,0xbc2f01c2f0bc2f0,0x41c2f08c2f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c186 : R 186 6 (readPacked [0x85e1785e160c06b,0xa2e178461784603,0xc0c286078080807,0xc2308c2703c0708,0x8461184e0218701,0xa46118088e23603,0x16023607818b807,0xc0f03c0703c0f01]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c192 : R 192 6 (readPacked [0x80e1181e0380832,0x00c0300c0f0008d,0x21880820b700c03,0x099808840bf20fe,0x4686162181ba180,0x260880]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c198 : R 198 6 (readPacked [0x6d0418861e2282d,0x180601806018084,0x701c0f0308d8060,0x60205301c2303c0,0xc2049c070105184,0x1846062501e]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c204 : R 204 6 (readPacked [0x0a6102661184028,0x118409a07b08130,0x189d8401ec0c056,0xc0c4e0298]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c210 : R 210 6 (readPacked [0x27e118461384061,0x028a38461181e16,0xc201e6118461028,0x1af01c0f0812f01,0x85e1780e1785e10,0x832a585e1185e17,0x02380e07818a781,0x15b01]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c216 : R 216 6 (readPacked [0x81e0385e178406b,0xeb6178461785e17,0x0a780e038060215,0x18081bad8460784,0x01820289401e4e0,0x302c040a61025e]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c222 : R 222 6 (readPacked [0x80601806078003c,0x00c0303c001e601,0x0181e000f300c03,0x03cc00f80601806,0xc004e02934]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c228 : R 228 6 (readPacked [0x007ae2788d80825,0x7a0ca70079801e8,0xf81961a1b621880,0xc33100df0f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c234 : R 234 6 (readPacked [0x376002c89780028,0x00c1703c0300c00,0x64c0301c0300c03,0x018060a24e11840,0x0c2360180601806,0x0300c0300c004ac,0x0601806078003cc,0x0c0303c00236018,0xc0300c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c240 : R 240 6 (readPacked [0x8060181e0180046,0x00c0f0007980601,0x038186ec0300c03,0x018060180600266,0x070308d80601806,0x4300c0300c004dc,0x06018060181e001,0x5800f806018]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c246 : R 246 6 (readPacked [0x60181e0016ac007,0xe01806018060180,0x7000236700c200d,0x0c2308c23080d76,0xbc030816b00c230,0x0300c004ec0c325,0x300c0300c0300c]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c252 : R 252 6 (readPacked [0x806018009e2386e,0x8060183e0180601,0x00047001730003d,0x806002889016ae6,0x376018060f800af,0x00c0300c2301c0c,0x6ec0301c0300c17,0x018060184603818,0x1806018060182e]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c258 : R 258 6 (readPacked [0x818bd85e021d032,0xc00390dd603b023,0xc030117b0116301,0x1e61e0b701c0701,0x18060007b610e20,0x300c03011402860,0x300c0300c0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c264 : R 264 6 (readPacked [0x80601806038006e,0x806018360180e01,0x60c2308c23080c3,0x0158708c2f03c2c,0x8060381e1016b01,0x1e60181e0180601,0x00c0062c0303c00,0x0180601806060f3,0x1806]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe Layer6.safe c0) (chunkSafe Layer6.safe c6)) (appendSafe (chunkSafe Layer6.safe c12) (appendSafe (chunkSafe Layer6.safe c18) (chunkSafe Layer6.safe c24)))) (appendSafe (appendSafe (chunkSafe Layer6.safe c30) (appendSafe (chunkSafe Layer6.safe c36) (chunkSafe Layer6.safe c42))) (appendSafe (chunkSafe Layer6.safe c48) (appendSafe (chunkSafe Layer6.safe c54) (chunkSafe Layer6.safe c60))))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer6.safe c66) (chunkSafe Layer6.safe c72)) (appendSafe (chunkSafe Layer6.safe c78) (appendSafe (chunkSafe Layer6.safe c84) (chunkSafe Layer6.safe c90)))) (appendSafe (appendSafe (chunkSafe Layer6.safe c96) (appendSafe (chunkSafe Layer6.safe c102) (chunkSafe Layer6.safe c108))) (appendSafe (chunkSafe Layer6.safe c114) (appendSafe (chunkSafe Layer6.safe c120) (chunkSafe Layer6.safe c126)))))) (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe Layer6.safe c132) (chunkSafe Layer6.safe c138)) (appendSafe (chunkSafe Layer6.safe c144) (appendSafe (chunkSafe Layer6.safe c150) (chunkSafe Layer6.safe c156)))) (appendSafe (appendSafe (chunkSafe Layer6.safe c162) (appendSafe (chunkSafe Layer6.safe c168) (chunkSafe Layer6.safe c174))) (appendSafe (chunkSafe Layer6.safe c180) (appendSafe (chunkSafe Layer6.safe c186) (chunkSafe Layer6.safe c192))))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer6.safe c198) (appendSafe (chunkSafe Layer6.safe c204) (chunkSafe Layer6.safe c210))) (appendSafe (chunkSafe Layer6.safe c216) (appendSafe (chunkSafe Layer6.safe c222) (chunkSafe Layer6.safe c228)))) (appendSafe (appendSafe (chunkSafe Layer6.safe c234) (appendSafe (chunkSafe Layer6.safe c240) (chunkSafe Layer6.safe c246))) (appendSafe (chunkSafe Layer6.safe c252) (appendSafe (chunkSafe Layer6.safe c258) (chunkSafe Layer6.safe c264)))))))
end Layer5
end Step130505Sens.B9
namespace Step130505Sens.B9
open Step130505Sens Step130505Sens.SixInputPrefix Step130505Sens.SixInputCompact Step130505Sens.MorningSuffix
namespace Layer4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book4 page4 page5 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0x8360180e03818b4,0x8080180e0180e0f,0x80e0180e0380e01,0x01c1f01c2c64603,0x00c0707c0f06c03,0x01c0700c0401c07,0x1637301c0701c03,0x0580e0180e0f80e,0x0381e0380603838,0x0180e0380e0180e,0x070014180e0380e,0x1b01c0301c1f01c,0x0301c0701c0301c,0x199f81835c0700c,0x60d870c8985e078,0xe1664e0d8360d83,0xe0d836078360781,0x60d8060781e0001]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 6 (readPacked [0x80e0380603818b4,0x77e0383601809e3,0x806018060380602,0x01c0301c0c5f603,0x01c1b00c0707c07,0x01c0701c03013d3,0x03858dcc0701c03,0x07836038060383e,0x0201e038060383e,0x038060180e03806,0x0301c0c4660380e,0x0700c0706c0701c,0x5b01c0300c0301c,0x0e0180e0180e062,0x06038060380e0d8,0x1c185a603806018,0x0c1b01c0301c1f0,0x1c0700c0701c070,0x301c0300c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 6 (readPacked [0x80e03836018085a,0x0b1cd8060180601,0x04c0700c0707c07,0x01c0f01c0301c1c,0x00c0701c0700c07,0x0c2ab01c0701c03,0x0180e0180e19836,0x038360180e0380e,0x2c5560380601806,0x2c05c0700c2f0bc,0x1f0b01b01c030bc,0x18dcc2f0bc1b0b0,0x06038160180e078,0x06038160381e038,0x06018060380e038,0x3c0c5a60380e038,0x1c0301c0700c070,0x0c0301c0301c070,0x301c0701c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c18 : R 18 6 (readPacked [0x80e0380607818d2,0x809df80e0d80603,0x806018060380e01,0x0319180e0182603,0x00c0701c0700c0f,0x01c0700c0706c07,0x00c0700c0300c07,0x0b83617830bec07,0x1785e1785e17858,0x0d806160460c65e,0x070b06185e01836,0x0f818bedb02006c,0x1180e0183601808,0x0380e01809db808,0xb980e0380601806,0x1f01c0700c07031,0x0301c1b01c0301c,0x0f00c0301c0701c,0xc0700c0300c]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c24 : R 24 6 (readPacked [0x80601806018005a,0x061918060180601,0x03c2f0bc2f06c1b,0x06c130bc1b06c0f,0x06c430bc2f06c0f,0x0781e0385864c1b,0x07836038060785e,0x2701c0f03c1c466,0x0700c0f03c0f030,0x360c32303c0f00c,0x1e1781e0785e178,0x0617836078360d8,0x360780609806078,0x1c2f03c0f071698,0x3c2f03c1b00c0f0,0x3c0f00c0700c0f0,0xc0f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c30 : R 30 6 (readPacked [0x8360b85e17858e6,0x85e0381e1781e17,0x8181a0a6160b607,0x81e0d85e0183601,0x0b35306c1b0e21d,0x06c0f0bc0c23c2f,0x060300fc1809c0f,0x06c0f04c0f08c13,0x0c1bb03c0f0bc1b,0x0785e0d8360d876,0x001e60d83607836,0x83060480bc2c0dc,0x0e018360d81e0e2,0x060781e178181d8,0x60b583607806078,0x3c0303c2f030430,0x306c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c36 : R 36 6 (readPacked [0x81e178182383064,0x4160d85e0181e01,0x0b04f03c2f03c0c,0x0305700c0700c0f,0x2f80e0d81878c0f,0x078060781e17818,0x0f03c1c4660d81e,0x0f03c0700c1b00c,0xdf03c0301c0303c,0xc84b818506ee000,0x121b981e07838aa,0x0c60181e0783012,0x81e078060380606,0x1]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c42 : R 42 6 (readPacked [0x8181781e07810aa,0x81e018183b80e01,0x81e0781e0180e01,0x0bc2f03c0f070dd,0x01c0303c2f03c0f,0x0380e03809d4323,0x067703d81e0c04e,0x038060781e03806,0x30f80dd81e07806,0x0700c0c18c07000,0x69f2143030781ac,0x183c0ee03806000,0x1c0301c070b1558,0x3c0700c0f0603b0,0x3c0301c0303c2f0,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c48 : R 48 6 (readPacked [0x85e0385e167d0ce,0x85e1607e0380617,0x836000f83780e01,0x70b155061785e01,0xf0604301c0301c0,0x30bc0f01c0303c0,0xe002ab03c0301c0,0xe0c08e038060380,0x61781e038060781,0xc18376078060380,0xc0012c070002f01,0x830e6c2f0007b03,0x80e0181e0405602,0x806078103d83603,0x80e018184381e03,0x0016981e0781e01,0x01c0306c1813c07,0x06c1b01c0303c0f,0xc1b00c0f00c2f]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c54 : R 54 6 (readPacked [0x0ce03806000a06e,0x8360d81e0780e00,0x03c1b0605700119,0x00c4303c1b00c0f,0x03800e2c1b00c0f,0x0185e1985e160b6,0x038061785e1780e,0x0183601858420e6,0xc070b0f1161785e,0xc0f0bc0f03c1817,0x85896c0f06c0700,0x80e0211e0380603,0x8060380e1780e01,0x23c030b0dd80e01,0x00c0701c2f01c04,0x301c03]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c60 : R 60 6 (readPacked [0x8060d8360d838c8,0x8084780e0380e07,0x81e0180e0781e17,0x06c387360d80e0d,0x0b08f01c0f01c0f,0x01c0703c0f03c07,0x01c1b01c0702c0b,0x038186ec0701c07,0x0380e0d82e0380e,0x970111980e01806,0x0701c042609f010,0x0701c0700c0301c,0x5e0781e07838e6c,0x305380e0180e038,0x1e1781e03806078,0x061781e0180e018,0xac0700c1b0b1698,0x1c2f01c0301c042,0x1c030bc0300c070,0xc030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c66 : R 66 6 (readPacked [0x80e0380607818aa,0x80e038060d80e01,0x806038060180603,0x01c0700c0f0317d,0x01c0700c1b01c03,0x00c0300c0301c07,0x0d8360c43b01c03,0x6d8817d8360c04e,0x0d836078317f818,0x1781e0182601836,0x0d8060f836018be,0x100ac07030b4556,0xc70130c2fc0f103,0x0300c0300c03010,0x801780e0617096c,0x06038098a17e218,0xc11980601806018,0x3c0f06c40cc3400,0x4c0314c03000bf2,0xc1b1]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c72 : R 72 6 (readPacked [0x91606669a20686e,0x83601806018005f,0x0b03f0bc2f0b23d,0x0bc2f0bc2cd2c2f,0x30c8ccec2f03c2f,0x10c1b00c1f00c00,0xb2c530bc030cc2f,0x60c08e0d8360c34,0x6178360785e1783,0xe1781e018260180,0xc0c506018360185,0xc0f03c070604b01,0xc0300c030bc0f06,0x8360c37300c0300,0x85e178360c09e0d,0x8060185e0d83607,0x8061785e0780609,0x0bc2c140dd8060d,0x13c0300c1b03c43,0x306c03]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c78 : R 78 6 (readPacked [0x81e0d8302b83082,0x81e018060780621,0x0bc2f0b22980601,0x0bc2f0fc2f0b05b,0x31c68d3c2f0bc2f,0x06c0307c0300c2c,0x13c2f00c3300c43,0xe1785e07818e6cf,0xe0381e0c14e0380,0x6178060181e0781,0x60781e078060980,0xc1b06c0f031a580,0xc0306c0f03c0701,0x03b00c0f0bc1b06,0x1bb03c0f03c0f06,0x81e178060380606,0x7d60d8360d85e01,0x06c1817c1b06c18,0x03c0f03c2f0bc1b,0x04c0300c2f06c1b,0x06c030bc2f03c03,0xc03]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c84 : R 84 6 (readPacked [0x836160c6038586e,0x836018060180e07,0x06c2c19c070b0c9,0x78c2f00c0300c07,0xc2179c60d603818,0x018060180603809,0x0ce406f01c2c3a6,0x0300c030138830c,0x1883980e161d34c,0x80601809cb81e20,0xc1dc07030ddae01,0x300c03003982f39,0x300c0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c90 : R 90 6 (readPacked [0x80e0380607818c8,0x80e038060d80e01,0x8060180e0d80603,0x23c0c8260180e01,0x01c070bc2f03c0c,0x03c0706c0703c07,0x06c0700c0b03c2f,0x00c0f00c0300c2f,0x0581e038360043b,0x0180e0384601806,0x23806001c60183e,0x018be018060386e,0x0c6460180605806,0x0700c0701c0303c,0x0700c04efc0706c,0x0701c0706c0301c,0x0e0181e0632300c,0x0e0383603806038,0x0e0380e0d81e038,0x31e180e03826038,0x0c0701c0700c0f0,0x0c04f0c0706c070,0x1c0301c1b00c070,0xc07010df01c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c96 : R 96 6 (readPacked [0x80e0380607818d2,0x80e0180e0d80e01,0x806038360180e03,0x031a580e0380603,0x01c0301c0700c0f,0x01c0701c0301c1b,0x00c0300c0706c03,0xf60f6204db00c07,0x0181e0d80e01809,0x03806027905f80e,0x298060380e0380e,0x0180e038060580e,0x40876038007180e,0x1b01c03013f01fc,0x04f30c301c0303c,0x0b01c5300c0700c,0xe701c0301c0700c,0x0607818dcc07010,0x0e0d80e0180e038,0x060380e03806038,0x0e018060180e0d8,0x1c0303c0c7d6018,0x4c0706c0700c070,0x0c0701c0700c04f,0x1c0301c0301c1b0,0xc0701c130]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c102 : R 102 6 (readPacked [0x80e03809fa12082,0x80e01806027a86d,0x013f8250dd80601,0x00c03003d836c07,0x01806022d300c03,0x018060180603806,0x0181e0180601806,0x0301119806001c6,0x0300c0301c0300c,0x03000e300c0f00c,0x060180e0180078c,0x060980601806038,0x1c0701c0c5f6018,0x0c0701c0700c1b0,0x0c0301c1b00c030,0xc0301c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c108 : R 108 6 (readPacked [0x8360380e01818f0,0x8086f80e0d81e01,0x806018060180e03,0x80e018160180601,0x01c0700c0c5a601,0x00c0301c0700c1b,0x00c0300c0300c03,0x027f84039b00c03,0x018086581e0d806,0x038060580601806,0x721a60780601806,0x0303c0c8c603808,0x0700c070cc0701c,0x0701c0301c3306c,0x0300c0706c0301c,0x0304c0701c0302c,0x0e0181e063c301c,0x0e1980e0d80e018,0x360180e0380e018,0x260380e0180e038,0x60982c17d80e018,0x1c4303c4301c070,0x0c0700c05030db0,0x300c0300c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c114 : R 114 6 (readPacked [0x81e0613e0615954,0x80e0786e0381a05,0x80e068206d81e07,0x80e01816061d607,0x8062d8060181e0d,0x736078060981e07,0x00c0303c0300c0c,0x38c0300c0300c03,0x00c0b00c0700c00,0x04c0300c0300c03,0x018060780e0d801,0x0183e0181e01826,0x038160b80071806,0x018060181601806,0x0021c408c601826,0x0700c070c0c701c,0x0700c0507c0703c,0x0300c0712c0301c,0x043bc0701c0302c,0x0607806021e301c,0x060380601826018,0x1c1828119806018,0x142b01c4303c070,0xc0300c0301c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c120 : R 120 6 (readPacked [0x80e0180601800c8,0x806018060180601,0x806098060780601,0x00c003760180601,0x01c0300c0300c07,0x0d830d2c0300c03,0x0385e078060380e,0x01806018060380e,0x038060580601806,0x0f010cc221cd806,0x0300c0300c0701c,0x0301c0302c0300c,0x0701c043b0d703c,0x0e0185e1637301c,0x0e0180e06156018,0x06018061780e178,0x060380e03806058,0x6c0700c1b061cd8,0x0c050dc0701c030,0x0c0700c1b01c070,0x1c0302c0701c030,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c126 : R 126 6 (readPacked [0x80e0380607818b4,0x80e018360380603,0x80e0d80e0380e03,0x00c2f00c0037603,0x03c1b10c0300c0f,0x178360180078c03,0x078060d80e1781e,0x0f01c306960d85e,0x1f01c0700c0701c,0x0301c1b01c0301c,0x0701c0440c0706c,0x0e0385e03860e6c,0x0e0f81e0d806028,0xf6018087980e018,0x0e0380e03808821,0x1c0703c070217d8,0x1c0301c1b01c030,0x1c2f00c0701c070,0x301c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c132 : R 132 6 (readPacked [0x83e0385e0386104,0x80e181ee0380603,0x8060380e0780e01,0x80e0380e022107f,0x10c389160380e03,0x03c0310c1b10c1b,0x06c0310c0f10c43,0x10c0310c430fc43,0x0bc1b23c0300c43,0x206a8fac4045c43,0x2187e2185e21886,0x218860788621886,0x47886018862021e,0xb98c88d886161e6,0x4306c0300c03001,0x0310c0306c0310c,0x1b00c0310c4300c,0x7918c0047c030bc,0x7e2185e21886218,0x862188617886218,0x862180621880898,0x587b8d621806198,0x0c006e630246218,0x0c4303c0303c030,0xfc0310c4310c030,0x0c0706c4310c430,0x300c2f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c138 : R 138 6 (readPacked [0x8060780601800c8,0x886018862180601,0x80e178862180601,0x00c007360185e01,0x04c4310c4303c03,0x00c4310c4300c43,0x010fb10c431010f,0x01800dcc430bc03,0x202260188607806,0x218262188621886,0x018087f88621806,0x0301c402862185e,0x9323c1b00c0703c,0x0e1781e1780e201,0x30798ce4624e018,0xc0f00c0700c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c144 : R 144 6 (readPacked [0x81e1785e038806e,0x8c6358009580603,0x01c330cc0f0621d,0x04c0b03c3703c37,0x01c3706c3f03c07,0x06c0f0310301c07,0x2041301c0701c07,0x1f80e1986e1581e,0x038260581e1d886,0x0620e0388087886,0x0380e1b8089385e,0x0f06c03001b980e,0x0300c070111701c,0x0b0112f00c0703c,0x0701c3700c0300c,0x0e0783601808aac,0x0e0780e038088d8,0x0e0386e0026e018,0x1c0b02c0f1021d8,0x3c070dc4044c430,0x1c3701c0f0ec430,0x112b0bc0c42c070,0x301c3701c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c150 : R 150 6 (readPacked [0x80e078008f800c8,0x80e078060180e03,0x80e0180e0026601,0x48c046460180605,0x01c0701c0703c04,0x0dc004ec0301c0f,0x01c0302c0701c07,0x0d8060185e06373,0x078062180e0181e,0x022860180e2180e,0xe180e0380e0180e,0x0310c0700c0f031,0x0301c0303c0700c,0x0301c3310c0703c,0x0701c0700c0301c,0x0e0380607818e6c,0x1e0183603806038,0x0e022ae03836038,0x0e0380e0d80e078,0x0c070fc2f0b1e18,0x1c0700c0f06c070,0x1c045614f01c0c5,0x1c0701c5301c0f0,0xc070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c156 : R 156 6 (readPacked [0x8360380607818c8,0x81e0180e0380e01,0x80e0780e0385e03,0x0bc2c7d60380e17,0x00c070c14b01c03,0x54c0703c0703c07,0x03c0701c070115c,0xbec0701c0712c07,0x0f80e0380603818,0x018060d80e0180e,0x03806038060381e,0x0700c0f0317d80e,0x0700c1b01c0301c,0x0301c0701c0701c,0x060616b01c0300c,0x06018060180e078,0x3c1b03c34646018,0x3c0703c0703c1b0,0x1c0f01c0c76c0f0,0x301c0303c2f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c162 : R 162 6 (readPacked [0x81e0d8360c6b064,0x2be0780e0d830b1,0x06c2f03c1b0bc40,0xc1b0e1b9730bc1b,0xc1b06c1b0ec1b06,0xc0f06c0f03c18ca,0xc0c5bc2f06c2c58,0x2e60788032c0306,0x67c1b00073830b4,0xc1b0612d8f06c0c,0xc0c6236b00c1b0c,0xc070bc1b0b16306,0x303]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c168 : R 168 6 (readPacked [0x80e062d60d8305a,0x0114183607808bd,0x01c1b00c0701c03,0x06c0703c0301c13,0x01808b4c0701c07,0x0382e0d8060380e,0x0381e0781e0380e,0x306e60380e0380e,0x0701c0301c0f01c,0x0701c1b00c04f7c,0x0701c0706c0700c,0x30d03c301c0304c,0x18d381e02766078,0xc60780e40326078,0x360780e023060c2,0xc1a580e0380e038,0x1c0700c0703c070,0x1c1b01c0301c1f0,0x1c045fc0706c030,0x300c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c174 : R 174 6 (readPacked [0x80e0385e03860fa,0x83e078360380602,0x806022de0380603,0x80e03808c02ee03,0x01c130116980e03,0x5cc0301c0f06c03,0x01c046017b01c04,0x0180864c0701c07,0xc380e0d8360380e,0x0f01c3055603808,0x0706c0701c0301c,0x070117f01c1b00c,0x1e03860aac0301c,0x0e0d80e03806038,0x0e022fe03836018,0x0c07010c9806038,0x1c045fc0700c1b0,0xc070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c180 : R 180 6 (readPacked [0x810b580603808dc,0x80e0d80e0780603,0x808c180e0380e07,0x7860380e0380e03,0x03c071fc0f06c14,0x03c0f01c1459c0f,0x03c0460c0703c27,0x01c1701c0701c1b,0x0d80e0d80e021bb,0x0380e03808c380e,0x1b01c0f014303c6,0x0701c0464c0301c,0x0e0d80e1832301c,0x060d80e0180e0f8,0x0e178060380e038,0x30f18060380e038,0x6c1b0318f03c0f0,0xc0703c07031946]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c186 : R 186 6 (readPacked [0x80e03806018086e,0x80e0380e0d80603,0x01c0f01c0301105,0x01c0705c1b01c07,0x0380e0228301c07,0x178060380e0d806,0x03806038160380e,0x070bc070c21d806,0x330bc0700c0707c,0x0701c0f01c0301c,0x0701c1706c0700c,0x5b01c0701c0701c,0x360380e0d80e182,0x0e0d80e0380e018,0x1c005a60380e038,0x1c0301c3301c070,0x8c0706c0301c1b0,0x300c0701c046]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c192 : R 192 6 (readPacked [0x8060d8060286078,0x80e023460380e03,0x01c3301c1864603,0x01c0301c3301c03,0x011a706c0301c07,0x1839b00c0701c07,0x0d80e0180e0780e,0x02356038060383e,0x03808d9808d7806,0x3c7860380e03806,0x1b0ec2f0bc2f0fc,0x1b0ec2f101cf10c,0x2f06c2c58c1b10c,0x9b101b70bc1b09c,0x862181e218361c3,0x861381e2181e038,0xce21880dd886078,0x062188617836022,0x3c0710c0710c185,0x116b10c406ec030,0x310c430bc030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c198 : R 198 6 (readPacked [0x85e01836078183c,0x6ac0c6d35c23601,0x206c118c186fc0c,0x1787e2185e21886,0x2181e2188617886,0x21880dd8361780e,0x21858b785e21806,0x4310c185a60c37e,0xbb00c2f01c0f10c,0x2c5cc4300c43101,0x31b22fb00c2f10c,0x360d81e0781e0d8,0x5e1f8060d85e078,0x760037e178060d8,0x1c0f03c1b06c388,0x3c0310c0700c130,0x0c0f10c2703c1b0,0x6c0706c0310c331,0xc1b00c2f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c204 : R 204 6 (readPacked [0x8060980e078308c,0x8360181e0780603,0x0bc3c7d60183603,0x0bc3f10c2f10c2f,0x0bc0710c430bc43,0x10c030cc0310c1b,0x6ec1b0bc2f0bc2f,0x018360381e0d830,0x658060783601806,0x2303c03011ac6d0,0x860780603806003,0x760188607806218,0x06022ee21886203,0x3c0700169886178,0x0c0303c0310c430,0x117b10c43101bb0,0xc430bc030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c210 : R 210 6 (readPacked [0x81e078860780864,0x5060780e0d83621,0x03c0c74c0f03c18,0x0bc0f06c0703c03,0x2016b03c07061c3,0x0180e1781e1780e,0x0703c0c1e60c386,0x060215f001c300c,0x06078360381e018,0x0381e07830aae18,0x1784e0783607836,0x0780e0c3861781e,0x1836]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c216 : R 216 6 (readPacked [0x81e1785e0388064,0x1ce178060d80603,0x71c0301c2f01c0c,0xc1b03c0303c1823,0x81e03800aac0310,0x8060d81e003ae07,0x80e0d85e0d85e1f,0x0cc0f0620981e01,0x02c0f03c3703c07,0x0dc1b0fc0f01c13,0x03c0c5fc0701c07,0xaac0701c0701c1b,0x0236e018060d800,0x063660380e0380e,0x180e0238e0780e]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c222 : R 222 6 (readPacked [0x8360180e03800b4,0x80e0380e0380e03,0x80e0d81e03818bf,0x00c0701c004b603,0x0317f01c0701c1b,0x18c0701c1b01c07,0x038661185607881,0x0581e138861f81e,0x203762181e03826,0x0238617818c180e,0x188260380e0386e,0x0f0dc0f01c3303c,0x3f03c0f01c0b03c,0x8701c0701c3706c,0x0701c0706c0f031,0x360380e0023301c,0x0e0630e0380e038,0xb1f580e03836038,0x3c4310c2f08c2f0,0x7c0706c0310c430,0x01cf00c4310c030,0x0c0710c2c62c431,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c228 : R 228 6 (readPacked [0x3a60380e0385846,0x10c1b0519180602,0x01c0310c0303c43,0x10c4073c0310c03,0xc8c0301c430b18f,0x0180e0f80e01808,0x038360180e03836,0x0380e0386e01806,0x0701c006460180e,0x0701c0f01c0706c,0x0706c0301c0f00c,0xfb01c070dc0300c,0x0e038360380e002,0x060381e0180e038,0x0e1b8060180e0d8,0x6c0701c00506038,0x6c0301c0f01c070,0x1c070dc0300c070,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c234 : R 234 6 (readPacked [0x808df80e0d8008c,0x800e58060381e03,0x00c0c4b60380e1b,0x01c0f01c0706c07,0x011db00c0706c03,0x0580e2183118c07,0x078860788621806,0x218160781e07886,0xcb8862039e07806,0x218860780603858,0x4303c3706c188c6,0x1b03c3b10c0f0dc,0x4073c0f06c2703c,0x1b03c230619b03c,0x73031df03c4303c,0x5e038160581e163,0x1e0d81e0385e1f8,0x5e0d81e0380e038,0x61e180e0380e038,0x0c0f03c0702c0f0,0x9c0f08c0f01c171,0x5c0701c3701c0f0,0xc0701c1b03c0f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c240 : R 240 6 (readPacked [0x80e0381e03800b4,0x81e0b80e0380e03,0x80e0b80e0d81e03,0x01c2f03c0423603,0x01818c8c0301c07,0x0d8060381e0180e,0x03808ed80603806,0x0180e0380e0180e,0x0310c1b06c18876,0x1b10c0302c0703c,0x0f06c4310c3b00c,0x9f00c4302c0f10c,0x308cc4300c070b1,0x060d80603806178,0x0e038060380e038,0x1c0306c04506018,0xbc0301c0f01c070,0x0c0701c070dc030,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c246 : R 246 6 (readPacked [0x80e2181e0381882,0x80e0781e203be0d,0x01c070608d80e07,0x022d300c2f01c0f,0x078060380e0380e,0x0382e018360180e,0xcd80e018160380e,0x070cc1f0bc070c1,0x0703c0703c2f0fc,0x1b031a701c070dc,0x5b01c0701c070bc,0x1e0380e0380e002,0x0e1b80601836038,0x6c1887603806038,0x3c0f0dc0f01c370,0x6c3f03c0f01c130,0x317f07c07011e30,0x1c3b01c0706c0f0,0xc070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c252 : R 252 6 (readPacked [0x8060387e17858d2,0x886038060783603,0x80e023c62180e07,0x0415580e0380e01,0x10c0303c1b00c07,0x01c0478c4301c0f,0x0020b01c0701c03,0x0786e038060d80e,0x0380e1d80e0d80e,0x0702c4303c00736,0x0f01c1b01c0f00c,0x07011e301c0701c,0x0701c0701c0700c,0x1e038160d83104c,0x1e0780e0b886078,0x3e023c60381e138,0x0e038360781e0b8,0x6c0c3c60382e038,0x1c070ec0706c0f0,0x301c0701c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c258 : R 258 6 (readPacked [0x85e0380617858e6,0x80e0780e0180e19,0x80e0382e0d80e07,0x80e0380e0180e03,0x01c0306c0706105,0x00c0701c1b01c0f,0x0780e0420b01c07,0x0380e0180e0180e,0x006460180e03806,0x0701c0701c0f03c,0x2f03c0306c0f00c,0x0f01c0303c0703c,0x0e0180e0623300c,0x0e0180e038060d8,0x016980e03806018,0x3c2f01c030bc2f0,0xbc0f00c2f0bc030,0xc2f06c0f001eb0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c264 : R 264 6 (readPacked [0x80e0381e07800c8,0x8060d81e0180e03,0x8060780e0785e07,0x06c2c5560181e03,0x00c0701c0f01c03,0x0bc0701c070bc07,0x03800fac0301c03,0x0f81e2180e0180e,0x038062188601886,0x21806218060181e,0xe18862185e07806,0x0f00c0301c07001,0x4303c0701c0310c,0x0300c0303c0700c,0x4310c2f06c0300c,0x5e078060783096c,0x1e0d80e0d81e078,0x014181e03836178,0x1c0701c0701c030,0x3c0703c2301c070,0xc0701c1b0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c270 : R 270 6 (readPacked [0x8062186601808dc,0x806218862188603,0x806178862188603,0x82621880f83de03,0x10c3310c0301c00,0x101ff10c4301c03,0x1020710c0700c43,0x101f701c070bc43,0x038060037310c43,0x2180e0180621806,0x2180e01886203fe,0x21880fd80e03886,0x0f03c0f02105886,0x0f03c0f0320b01c,0x1e1a3eb03c0700c,0x46078860786e218,0x861d8361d81e0d8,0x310581e0d81e0d8,0xb60787607881078,0xbc2f06c1b03c184,0x6c0706c2303c0f0,0xc0f01c2f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c276 : R 276 6 (readPacked [0x80e038060380878,0x80e0d80e0380e03,0x01c0300c043c603,0x06c0701c0701c07,0x01806002d301c07,0x058860180621886,0x018062180601886,0x07010658862185e,0x462032306c0f06c,0x862188621886078,0x0e218862181e178,0x361785e1780e038,0x0c2f03c231017d8,0xbc4303c2f10c431,0xbc2f01c4301c030,0x306c2f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c282 : R 282 6 (readPacked [0x8862181e11880e6,0x8860781e2181e01,0x80e038360388611,0x8862185e0d80e21,0x10c4303c23101a1,0x03c4309c4310c43,0x01c0701c4310c43,0x880c684c430bc2f,0x886218862181e11,0x80e218860788613,0x8861785e0388603,0xc4303c23101910b,0xc0f03c4303c0310,0xc0710c0706c0706,0x81850c4310c2f06,0x836038361780e17,0x06c0706c001960d,0xc1b]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c288 : R 288 6 (readPacked [0x81e01836078308c,0x836038360781e17,0x03c2c5960780e17,0x0bc270bc2f0bc2f,0x0bc070bc2f0bc0f,0x8186486c2f06c07,0x81e078060180603,0x03c183c6178360d,0x01c1b03c2f00c1b,0x0614303c070bc1b,0x0d8060185e0385e,0x2f0bc0f0b151836,0x2f0bc0f0bc270bc,0x2f06c070bc2f01c,0x87c]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c294 : R 294 6 (readPacked [0x85e038060781878,0x85e0780e0781e07,0x0bc2f03c2c50607,0x01c2f03c0f0bc2f,0x0bc1b06c070bc1b,0x07806018060213b,0x08c185f44e07886,0x8dc0f00c1b06c0f,0x01c1b01c1b03c0c,0xbec1b03c1b01223,0x0d8361181e0d808,0x0785e0781e01836,0x038061783603836,0x4310c431021d81e,0x3710c0f08c4303c,0x0f01c4310c4303c,0x0f01c4308c1b10c,0x310c0f01c430bc]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c300 : R 300 6 (readPacked [0x80e0380e01818d2,0x8360381e1b81e07,0x81e0385e0780e17,0x0b17d81e0780e03,0x03c2f03c2f0bc2f,0x0bc2f0bc2f03c37,0x03c070bc1b03c07,0x01886038060234b,0x2181e2181e11886,0x1781e038062181e,0x046962181e03886,0x0f03c0301c0700c,0x070bc1b01c0f0dc,0x0701c0f01c2f03c,0x0603808aac0f03c,0x5e1781e0381e078,0x860380e0380e038,0x3c23061f580e038,0x3c0f0dc0707c330,0x8c1b03c0f08c070,0x6c0f03c0701c070,0x301c0701c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c306 : R 306 6 (readPacked [0x80e0380601808be,0x8360781e0380e03,0x80e0380e0380e03,0x00c030119180e03,0x01c0f01c0f08c07,0x06c0701c0f08c07,0xe6c0701c0701c07,0x0380e0380603808,0x0781e0380e0d80e,0x0380e1180e03836,0xcd80e0380e0d80e,0x0f03c0301c3f011,0x0701c0710c0701c,0x0701c230bc0f03c,0xd301c0701c0701c,0x0e0180e01806022,0x0e0d81e0780e038,0x0e038360380e038,0x1c0700c03011cd8,0x1c0701c0f01c070,0x6c0f01c0f08c070,0x1c0708c0701c070,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c312 : R 312 6 (readPacked [0x80e0380601808d2,0x80e0380e0380e03,0x80e038360780e07,0x0114180e0384603,0x01c0701c0700c03,0x01c0703c2301c07,0x018088ac0701c1b,0x0380e0380e07806,0x1580e0381e1180e,0x03c0f00c07011a5,0x08c070bc1b03c07,0x8621301c0701c07,0x0239b01c0701c04,0x0380e0781e0180e,0x0381e1180e0380e,0x0380e118091180e,0x044a60380e1180e,0x0701c0f03c0301c,0x0703c2301c0701c,0x22f01c]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c318 : R 318 6 (readPacked [0x816038062181936,0x80e2186e2188601,0x80e218460181e21,0x806038861181e21,0x8360185e2180e07,0x00c07031e188621,0x01c0301c3710c03,0x03c1700c0700c0f,0x00c0701c0708c07,0x018810ec0700c07,0x01886018160780e,0x038861180607886,0x038861180e0381e,0x218360185e07806,0x0701c0301119886,0x0703c2301c0701c,0x08aac0701c1b01c,0x5e1781e0381e038,0x06038060380e038,0x12098060380e018,0x1c0703c0301c3f0,0x0c0700c0701c430,0x8c0701c2300c030,0x0c0701c0301c070,0xc070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c324 : R 324 6 (readPacked [0x81e0381e03808c8,0x80e038460385e0d,0x43e038090b80e03,0x01c046e60380e02,0x01c0701c0701c0f,0x89c0701c0f08c07,0x08c0701c0708c04,0x0780e022d301c07,0x0380e0380e0380e,0x024660380e07846,0x030012d80e03846,0x0701c1b0bc0f01c,0x0701c2f01c070bc,0x0e038060025b01c,0x1e1b80e0380e078,0x160380e0d81e038,0x0c2f06c0301c004,0x3c0306c0300c0f0,0xc030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c330 : R 330 6 (readPacked [0x80e198361d83104,0x8460381e0786e07,0x80e0386e0d80e07,0x80e038360781e03,0x00c0c4660387603,0x08c0701c0701c07,0x01c0706c0701c0f,0x018060380e061e3,0x0180e0180e03876,0x3306c23061f5806,0x0703c0f0dc070cc,0x070dc1b01c0f08c,0x0706c0f03c0701c,0x460c41301c0701c,0x6e0780e198660d8,0x0e078460381e078,0x1e0380e0386e0d8,0x0e0380e03836078,0x3c0701c1b000f18,0x3c0f06c3303c030,0xc0f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c336 : R 336 6 (readPacked [0x3de0380607810d2,0x8360781e0181e18,0x81e0d80e0d82e03,0x021cd81e0780601,0x8ec0300c0703c07,0x01c0f01c0301c30,0x01c0701c0f05c03,0x042ab01c0700c03,0x038060180e0780e,0x0380e0380603836,0x007860180603806,0x0310c4310c0300c,0x4310c4300c4304c,0x3b0bc0300c4302c,0xc310c430bc03002,0x062180603806003,0x8601886098060d8,0x06018060180e0d8,0x060185e018060d8,0x01f701c0c8f0ed8,0x624703c0f00c030,0x24f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c342 : R 342 6 (readPacked [0x800fd80e064804e,0xc07001552380601,0xc0300c1300c007c,0xc0300c0300c0700,0x3fe204b300c0300,0x8861d80e1986620,0x81e1182e0381e09,0x80e0580e1b88603,0x86e0248e1781e03,0x101f58092980e03,0x0ec070cc3710203,0x03c2305c0f0ec43,0x92c2f03c0710c07,0x0125701c070dc04,0x1b886018860643b,0x298060780e0180e,0x0381e0b80603809,0x0180e0180e0386e,0x406e60380e0180e,0x0300c0300c0701c,0x0301c0494c0300c,0x0300c0301c0301c,0x301c0700c]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c348 : R 348 6 (readPacked [0x81e0386e21800f0,0x82e038060980609,0x806058060180603,0x816018060181e01,0x00c3310c0073601,0x05c0700c1300c0f,0x00c0b00c0300c07,0x02c0300c0303c03,0x0181e01808c8c03,0x0181e0180601806,0x018060580601806,0x408760180605806,0x4303c070dc4081c,0x0703c2305c0f0ec,0x0f01c070dc0710c,0x0701c370124f0bc,0x0621800e6c0496c,0x060386e03806198,0x1e0380619866018,0x06004be01806018,0x6c23061f5806198,0x3c0f0dc0f01c330,0xdc1b01c0f08c070,0x6c0f03c0701c070,0x301c0701c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c354 : R 354 6 (readPacked [0x8360783607868d2,0x82e0381e0381e03,0x8060781e0d81e0d,0x0c1a581e0183e03,0x01c0700c0703c07,0x08c0301c1b00c07,0x04c0301c0701c0f,0x0780e182d301c03,0x0180e0380e0180e,0x0380e038060d80e,0x070312d8060180e,0x0498c0700c0700c,0x0700c0701c0301c,0x310581e0c2ab00c,0x0e078193581e0d8,0x1e038360d80e0d8,0xdc1b0ec187860d8,0x1c0f03c3703c070,0x127306c0f03c170,0x6c0f03c1f01c070,0x301c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c360 : R 360 6 (readPacked [0x80e0381e00418aa,0x81e0380e0380e03,0x80e03876024ce07,0x01c0f01c03031a5,0x01c070ec0701c07,0x01c0706c0f01c0f,0x0625b01c070dc07,0x0380e0381e03806,0x0d80e038193180e,0x1b0ec187860380e,0x3703c3703c070cc,0x1b01c0f08c1703c,0x0701c1b03c0f01c,0x760c3730126f01c,0x2e0781e0780e0d8,0x0e038360381e118,0x0e038360781e038,0x6c070c1cd80e038,0x3c3708c0f0dc070,0x1c0701c0f03c370,0x1c0701c1b03c0f0,0x301c370]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c366 : R 366 6 (readPacked [0x8660d8461183118,0x85e0981e1b85e1b,0x87e0d81e0d87607,0x81e118360783621,0x7360781e178360d,0x03c3708c2f0cc30,0x03c430fc0f0dc07,0x0bc1b03c0701c07,0x54c0701c0701c23,0x198862186e06159,0x038861b88621806,0x218813f80607886,0x2050e078861d886,0x164f60385e01886,0xb09162188621806,0x0303c0710c43000,0x0303c0701c0310c,0x0f10c0310c409fc,0x2f06c0300c0310c,0x0118c4310c4300c,0x0621806198861b8,0x060386e21806098,0xee018060f806018,0x0141806018060e4,0x1c0422601866018,0x29b01c0700c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c372 : R 372 6 (readPacked [0x80e0380e03808be,0x8060d81e0181e0f,0x81e018194b80607,0x01c2f0b14181e03,0x00c2f0bc0301c07,0x06c0f0029f0bc0f,0x0c0760d818b4c2f,0x0781e0785e07836,0x018360385e0d836,0x0703c0c5a607806,0x1b01c0f00c0701c,0x0f01c0f03c00a8c,0x061614303c0700c,0x19518860181e218,0x32a310c03010658,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c378 : R 378 6 (readPacked [0x85e1684e17858c6,0x85e178061785e03,0x806178095388601,0xc00900c95585e0d,0xc0f01c0f00c0703,0x81e06478dcc2ca8,0x80e0786e0381e01,0x55e078015183603,0x81e038060780e06,0x06c0306c1850607,0x06c0303c0703c1b,0x03c0306c070bc1b,0x078062180616143,0x1b061058360d81e,0x0f00c0303c1b00c,0x303c0301c0310c]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c384 : R 384 6 (readPacked [0x85e1780617858d0,0x85e1780e1785e1f,0x85e038595788601,0xc2c465661783601,0xc0701c0f01c0306,0xc0701c070bc0700,0x80e0380e0237301,0x886218062183e03,0x886018060780e01,0x8862185e0780621,0x10c430fc07011cd,0x00c4307c4310c07,0x00c030bc0710c43,0x19c430bc2f00c43,0x018860f80e023c3,0x038862187e21886,0x018061780e21886,0x2185e1780621886,0x2f01c07011918c6,0x0f00c0f07c0701c,0x0703c2f03c0306c,0xc0300c0306c]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c390 : R 390 6 (readPacked [0x8060181e0980078,0x806018060180601,0x01c2f00c0019601,0x1787e03808e6c0f,0x2183e2188603886,0x0185e0388621806,0x1785e1780621806,0x2f07c07011e181e,0x430bc3f10c4300c,0x030bc0710c4301c,0x2f0bc0310c4300c,0x361181904c1b0bc,0x1e1b836218ae1d8,0x815d8361f81e218,0x36078460d81e0d8,0x26078195f8815b8,0x3c0f032bf03c0c3,0x303c2f06c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c396 : R 396 6 (readPacked [0x81e0d8360d81896,0x836078360783617,0x0108d81e0381e17,0x03c2f0bc0cb6c0f,0x038862180e02413,0x178862057621886,0x0d8762185e17886,0x678861788607886,0x070116981963881,0x4310c0f10c0701c,0x2f10c0f10c1b0ec,0x08aac0f0bc4310c,0x1e0c56e0d836038,0x1e118360d836178,0x117d8196385e078,0x3c18afc0701c070,0xec0f03c0f012cf0,0xb2c706c0f03c1b0,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c402 : R 402 6 (readPacked [0x87e1f85e1184102,0x85e1f85e1b85e17,0x836218362058621,0x87e0d85e0d84e17,0xc0701245645a617,0xc3701c0303c0700,0xc430ec4301c0710,0xc3f03c1b0ec030b,0xc2f03c0303c4310,0x846103c303c0f06,0x81e1781e0d85e0d,0x8861f836078361d,0x836078460d81e0d,0x011e181e0785e0d,0x0bc3f10c4310c07,0x0bc2f10c430bc2f,0x10c2f0ec030bc07,0x0cc0f0b2db0bc2f,0x1785e1f85e11841,0x2187e2185e1f85e,0x0d85e1f88621836,0x1f836178361385e,0x06c1c7d5a96f85e,0x0bc2703c2301c0f,0x01c1b03c0f01c0f,0x01c2303c230ec07,0xc0708c0706c23]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c408 : R 408 6 (readPacked [0x81e038862016922,0x80e038861b80e01,0x87601886205c621,0x85e218817581e21,0x886218861781e01,0x03c0710c402e1a5,0x10c40b8c0701c03,0x03c0310c0f10c03,0x1c43b10c4310c2f,0x1b8860786e0d876,0x078361d87e2181e,0x0d81e0d8861d836,0x078817783607846,0x0701c2c5a607876,0x0303c18bcc0700c,0x0f0bc2cbdc0f01c,0x197614303c0701c,0x1e020462e36e439,0x3c0f032ff010b58,0x303c0f01c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c414 : R 414 6 (readPacked [0x6060380e018308c,0x8060781e0185e06,0x03c0c4160d81e07,0x00c030030700c03,0xd2c0300c0300c03,0x0f8060380e0d800,0x018060181e01806,0x018060181e03806,0x40b816980601806,0x406ec4321c4323c,0x0f0bc070b0bf14c,0xc8a8c2f0bc1b0bc,0x1e2191e2191e205,0x0e17858618a6202,0xe84f61617836178,0x1310c8f10c6f102,0x2f0bc2c31c4f101,0xc6c2f06c]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c420 : R 420 6 (readPacked [0x8360d81e0d810b4,0x85e066460380e01,0x81e078060781e01,0x0bc2f0bc2c6960d,0x0bc18bcc0f06c0f,0x06c0cd0c2cd22fb,0x5ac2f0bc2f06c1b,0x178599b85e07808,0x07011b985e0781e,0x0cccc1b03c18bfc,0x18c8c0f03c1b0ec,0x0f03c070bc0f03c,0x0e4658846c0f03c,0x20b1858018a0df9,0x30cb1914723c8cb,0xc2c1b0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c426 : R 426 6 (readPacked [0x8a08b91e465985a,0xb408d81e0d81807,0x0b0071411b23c8c,0x1785e178060c25b,0x0c68e0785e17876,0x042360783617836,0x2f033170bc00cdc,0xc0a591e345a858c,0xd8286360d818678,0x1804c4c47c8f1a2,0x303c]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c432 : R 432 6 (readPacked [0x8989191e345b850,0x03c005060d85805,0x00c0f07c0300c03,0x00c0300c0300c03,0x018060019300c03,0x018060181e01806,0x370bc0f0d1e1806,0x0f06c3b03c2f03c,0x0f06c430fc1b0ec,0x2f06c1b03c2306c,0x1e07810bec0f03c,0x1e0380e0d806078,0x1e0d83607806078,0x62458060780e018,0x0c3303c3706c3b0,0x6c3b0fc4303c371,0x6c40d8c1b0fc0f0,0x7c1b03c2306c0f0,0x303c0cd9c40d]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c438 : R 438 6 (readPacked [0x81e066ce0180082,0x83607831ad80e07,0x01c04fd08d81e17,0x140cb03c2cbec0f,0xd44660c7b60780a,0x0306c0f062ff013,0x0f01c0303c0f03c,0xf60780e0c0f303c,0x1c07011b9836067,0x0c0f06c3b00c070,0x0c0f00c0f063230,0x1c0f01c0f0bc0f0,0xc0f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c444 : R 444 6 (readPacked [0x6fe0181e07800aa,0x706018060180600,0x806018060180600,0xc0c0301c07091b9,0x00c0307c0f00c0c,0x00c0f01c00dec03,0x82c0300c0300c03,0x006f60180607808,0x018060180601806,0x00dfc03030b5806,0x5b00c0300c0300c,0x060180601836002,0x060180601806007,0x7c0c73601806018,0x0c0701c0703c0f0,0x3c0306c0f06c3b0,0x6c0703c0703c2f0,0xc0300c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c450 : R 450 6 (readPacked [0x2990991e478c850,0x1ac602860061068,0x003183515323217,0x06736018098a1bb,0x0781e0780e0181e,0xc091c8f232a0236,0x1e465484ec07141,0x9dd180e28249259,0x671421b23c8caa0,0x3a300c]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c456 : R 456 6 (readPacked [0x81e0180e0385896,0x85e078060783e0d,0xab09d80e0181e07,0x01c484ac8c93c6c,0x9190f8d15813ba7,0xc003274e018c625,0xc0303c0f01c0703,0x81e0019301c0303,0x81e0181e0780e03,0x01c0f000c980e01,0x00c0f00c0f03c07,0xc07]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c462 : R 462 6 (readPacked [0x3893390e465383c,0x88c8f2329428628,0x4c11b03c071412c,0x0389099919138d1,0x0f01c0703c00416,0x0f00c0303c0303c,0xf64651046c0f01c,0x30a185e28391158,0x1c504d22f23c8ca,0xc2f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c468 : R 468 6 (readPacked [0x276464663452050,0x03c1c5060385e24,0x01c0f00c0303c0f,0x00c0f00c0f03c03,0x0380e0c32301c07,0x01806018399380e,0x01806018060183e,0xb98060180601806,0x0f0bc070cc070b1,0x7300c030bc2cd4c,0xab00c00f8c2cfa3,0x30d2c0301c1b0b3,0x01f65f60780e038,0x860180601806018,0x060180601806007,0x1c3300209806018,0x7c0f00c0301c030,0x040303c0300c030,0x03af00c0300c030,0xc0300c0301c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c474 : R 474 6 (readPacked [0x80e0d80e19830f0,0x6d6018060183995,0x806018060180202,0x8060180601801d9,0x01c0701c3082601,0x0cc2b03c3b01c07,0x00c1304c0300c33,0x00c0300c0f01c03,0x0023300c03003af,0x0181e018060181e,0x018660180601806,0x4323c43231a5806,0xdb14c4073c409fc,0x0f0bc2f0bc070b0,0x4b0bc2f06c070bc,0x19838060181e003,0x01df80601806018,0x060180601806018,0x3c004b601806118,0x0c0300c0f00c030,0x0c0300c0300c030,0xc030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c480 : R 480 6 (readPacked [0x3a0f44d64791846,0x02c0f0016980628,0x00c0301c0700c03,0x00c0300c0300c03,0x07800bec0300c03,0x018060181e01806,0x0180601806066f6,0xe1806018060186e,0x0cbfc0701c050d1,0x0cdfc0300c00f2c,0x0303c0700c00f0c,0x030dc3700c0300c,0xde0392607920bec,0x06021be022ae024,0x1e018060181e018,0x4c4324169806018,0x7c0450c049cc072,0x0c030bc0703c071,0xc0300c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c486 : R 486 6 (readPacked [0x8060780607800b4,0x819c180601801df,0x806018060180601,0x03c1f00c0069601,0x0cc0303c0300c03,0x00c0300c0300c03,0xaac0300c0300c03,0x024a60392621920,0x0381e021c6023c6,0x91806018060185e,0x0495c0724c93241,0x0703c0439c0456c,0x00e8c0300c00c2c,0x1e0785896c0300c,0x5e1684e03806038,0x0e0380603806038,0x51e48dc8f230a18,0xc2f00c507]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c492 : R 492 6 (readPacked [0x8060386607800c8,0x806018060180603,0x806018060180217,0xcbc0c6960180603,0x00c03003b70036c,0x00c0300c030bc1f,0x00c0300c0300c33,0x0181e07800d2c03,0x0f80601801dd806,0x19806018060181e,0xa58060180601806,0x00efc0303c0f001,0x0300c0f07c0300c,0x0300c030cc0300c,0x06002fb00c0300c,0x06007860181e078,0x66018060783e018,0x760180601806018,0xbc1f0033301c0c8,0xcc0300c0300c030,0x0c00f238700c030,0x0c0300c0307c030,0xc0300c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c498 : R 498 6 (readPacked [0x8060066e03818c8,0x801e47360180601,0x806018060183e01,0x03c004b60180601,0x03c0300c0300c03,0x00c1f00c00f4c03,0xc467603818c8c03,0x1783e0180600799,0x018060186601806,0x004160180601806,0x0300c0300c0303c,0x0300c3300c0303c,0x06018060780096c,0x060780601806018,0xc1cd806007be018,0x0c0f0ec0701c070,0x7c1f00c030cc0f0,0x0c0300c0f01c030,0x300c3700c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c504 : R 504 6 (readPacked [0x8060067e03808be,0x806018060f80603,0x806018060180601,0x0bc07021cd80601,0x0bc0300c2f0bc0f,0x0bc030bc1f00c07,0x01c2cf9c0300377,0x07806062fb06c03,0x0181e0f80601806,0x018061980601806,0x2c7d60180601806,0x0300c2f00c00d0c,0x34e3c0300c0300c,0x0300c00fbc0300c,0x0300c0300c0300c,0x0601801a3818bec,0xde018061a73e018,0x060180601806007,0xb2f70b231806018,0x0c1f00c2cd2c030,0x0c0323c00e4c030,0x7c130bc1b003f30,0xfc0300c0b00c030,0xc00f]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c510 : R 510 6 (readPacked [0x87e0180e1b85922,0x806018660186617,0x856018060f82621,0x806178360186619,0x806018060180201,0x1cc40a0c0f1c17d,0x00c0f16c0c77c0f,0x00c070bc2f01c03,0x43886362cf01c07,0x278809f88647881,0x1785e0385e161d6,0x038610482e17836,0x0381e0b86603836,0x0781e0385e0f86e,0x0780e0580e0381e,0x0380e0380e0d81e,0x370cc1b01c30786,0x0f01c2f0dc3703c,0x0707c0701c0f03c,0x0701c0706c0f03c,0x01dd8060616b01c,0x60180601806018]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c516 : R 516 6 (readPacked [0x8060077e0181864,0x4b6018060180601,0x00c0300c0303c00,0x00c0300c03003c7,0x018185ac0300c03,0x018060180601806,0x0cc7c00c41cd806,0x030cc0300c0700c,0x0300c0107c0300c,0x0300c0300c0300c,0x0e078018a39b00c,0x060079601806018,0x060180601806018,0x060180601806018,0x5c04c3c04876018,0x2c03003cb00c070,0x2c0300c0107c0f0,0x0c0300c0f01c030,0xc0302c0b00c0b0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c522 : R 522 6 (readPacked [0x926024b63b8e8b4,0x636021de022be03,0x801d38060180602,0x0dc0710c048c601,0x00c0307c3300c07,0x02c0300c030cc0f,0x00c0303c0700c33,0x00c3700c030cc03,0x078760388602413,0x1981e0180619866,0x038061986601806,0x00846018060181e,0x1f001a58061b806,0x0302c0306c0303c,0x0300c1f00c0300c,0x0300c0300c0300c,0x1e038360237300c,0x1e018060f866018,0x1e0380601806018,0x060180601806018,0xcc0f01c1b011a58,0x0c0303c0300c330,0x0c0303c0700c030,0x300c0300c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c528 : R 528 6 (readPacked [0x801e98060781882,0x806018060180601,0x00c0f0119180601,0x00c0300c00f7c03,0x00c0300c0300c03,0xc8c0300c0300c03,0x018060183601818,0x19806018360f806,0x018060180601806,0x1b00c0c5f601806,0x0306c1f00c0300c,0x0300c0300c3300c,0x088cc0300c0300c,0x0e0281a09819ed8,0x0e0180e0180e038,0x0c0f00c00376038,0x0c0300c0300c030,0xc030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c534 : R 534 6 (readPacked [0x8060783e0180096,0x806018060180601,0x0112d8060180601,0x00c0302c0f00c03,0x00c0300c0300c03,0x0d8060623300c03,0x018060d83e01806,0xa58060180601806,0x0300c1b00c03031,0x0b00c0303c0b00c,0x0300c1f00c0300c,0x0e1648b00c0300c,0x060185e0f806018,0x060180601806198,0x060180601816078,0x060180601816018,0x0c0c55601806018,0x3c0300c0300c030,0x0c0300c0b00c030,0xc0300c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c540 : R 540 6 (readPacked [0x839cb8060269904,0x83e018060180600,0x806018660180617,0x806018060183e01,0x0fc008260180601,0x0cc0301c370bc2f,0x00c3300c4300c03,0x00c2f06c0307c1f,0x00c030042f00c03,0x018060180600193,0xc9806018060181e,0x0f00c0300c03000,0x00e6c0300c0300c,0x66198060380e0d8,0x060180607806018,0x06018060780e018,0x00b58061b806018,0x0c0303c0300c030,0x300c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c546 : R 546 6 (readPacked [0x806018060180064,0x506018060180607,0x00c070cc0701c00,0x00c0301c1b00c0f,0x002d301c0300c07,0x07806038660380e,0x038060180e0d806,0xa580e0383601806,0x1f07c0701c1b001,0x0300c0303c0700c,0x0300c0303c0700c,0x060025b00c0300c,0x06018060780e018,0x060180601806018,0x0c0700c00466018,0x0c0300c0f00c030,0x300c0300c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c552 : R 552 6 (readPacked [0x81e038060180082,0x806018060180601,0x00c030012d80607,0x00c0300c0303c07,0x00c0300c0f00c03,0x0180603806002ab,0x018060780e01806,0x018060f80601806,0x0300c0300c00506,0x0300c0303c0700c,0x9300c0307c0300c,0x1e0180601806001,0x11a580601806018,0x0c330cc0f01c1b0,0x0c0300c0303c030,0x0c0300c0303c070,0x300c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c558 : R 558 2 (readPacked [0x80e0780e0d808e6,0x81e0780e1786e1b,0x81e0383e0380e07,0x80e0380e0383607,0x00c010dc0f00191,0x00c3300c1b00c03,0x00c0300c2700c03,0xc0300c03]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe Layer5.safe c0) (chunkSafe Layer5.safe c6)) (appendSafe (chunkSafe Layer5.safe c12) (appendSafe (chunkSafe Layer5.safe c18) (chunkSafe Layer5.safe c24)))) (appendSafe (appendSafe (chunkSafe Layer5.safe c30) (appendSafe (chunkSafe Layer5.safe c36) (chunkSafe Layer5.safe c42))) (appendSafe (chunkSafe Layer5.safe c48) (appendSafe (chunkSafe Layer5.safe c54) (chunkSafe Layer5.safe c60))))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer5.safe c66) (appendSafe (chunkSafe Layer5.safe c72) (chunkSafe Layer5.safe c78))) (appendSafe (chunkSafe Layer5.safe c84) (appendSafe (chunkSafe Layer5.safe c90) (chunkSafe Layer5.safe c96)))) (appendSafe (appendSafe (chunkSafe Layer5.safe c102) (appendSafe (chunkSafe Layer5.safe c108) (chunkSafe Layer5.safe c114))) (appendSafe (chunkSafe Layer5.safe c120) (appendSafe (chunkSafe Layer5.safe c126) (chunkSafe Layer5.safe c132)))))) (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe Layer5.safe c138) (appendSafe (chunkSafe Layer5.safe c144) (chunkSafe Layer5.safe c150))) (appendSafe (chunkSafe Layer5.safe c156) (appendSafe (chunkSafe Layer5.safe c162) (chunkSafe Layer5.safe c168)))) (appendSafe (appendSafe (chunkSafe Layer5.safe c174) (appendSafe (chunkSafe Layer5.safe c180) (chunkSafe Layer5.safe c186))) (appendSafe (chunkSafe Layer5.safe c192) (appendSafe (chunkSafe Layer5.safe c198) (chunkSafe Layer5.safe c204))))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer5.safe c210) (appendSafe (chunkSafe Layer5.safe c216) (chunkSafe Layer5.safe c222))) (appendSafe (chunkSafe Layer5.safe c228) (appendSafe (chunkSafe Layer5.safe c234) (chunkSafe Layer5.safe c240)))) (appendSafe (appendSafe (chunkSafe Layer5.safe c246) (appendSafe (chunkSafe Layer5.safe c252) (chunkSafe Layer5.safe c258))) (appendSafe (chunkSafe Layer5.safe c264) (appendSafe (chunkSafe Layer5.safe c270) (chunkSafe Layer5.safe c276))))))) (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe Layer5.safe c282) (chunkSafe Layer5.safe c288)) (appendSafe (chunkSafe Layer5.safe c294) (appendSafe (chunkSafe Layer5.safe c300) (chunkSafe Layer5.safe c306)))) (appendSafe (appendSafe (chunkSafe Layer5.safe c312) (appendSafe (chunkSafe Layer5.safe c318) (chunkSafe Layer5.safe c324))) (appendSafe (chunkSafe Layer5.safe c330) (appendSafe (chunkSafe Layer5.safe c336) (chunkSafe Layer5.safe c342))))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer5.safe c348) (appendSafe (chunkSafe Layer5.safe c354) (chunkSafe Layer5.safe c360))) (appendSafe (chunkSafe Layer5.safe c366) (appendSafe (chunkSafe Layer5.safe c372) (chunkSafe Layer5.safe c378)))) (appendSafe (appendSafe (chunkSafe Layer5.safe c384) (appendSafe (chunkSafe Layer5.safe c390) (chunkSafe Layer5.safe c396))) (appendSafe (chunkSafe Layer5.safe c402) (appendSafe (chunkSafe Layer5.safe c408) (chunkSafe Layer5.safe c414)))))) (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe Layer5.safe c420) (appendSafe (chunkSafe Layer5.safe c426) (chunkSafe Layer5.safe c432))) (appendSafe (chunkSafe Layer5.safe c438) (appendSafe (chunkSafe Layer5.safe c444) (chunkSafe Layer5.safe c450)))) (appendSafe (appendSafe (chunkSafe Layer5.safe c456) (appendSafe (chunkSafe Layer5.safe c462) (chunkSafe Layer5.safe c468))) (appendSafe (chunkSafe Layer5.safe c474) (appendSafe (chunkSafe Layer5.safe c480) (chunkSafe Layer5.safe c486))))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer5.safe c492) (appendSafe (chunkSafe Layer5.safe c498) (chunkSafe Layer5.safe c504))) (appendSafe (chunkSafe Layer5.safe c510) (appendSafe (chunkSafe Layer5.safe c516) (chunkSafe Layer5.safe c522)))) (appendSafe (appendSafe (chunkSafe Layer5.safe c528) (appendSafe (chunkSafe Layer5.safe c534) (chunkSafe Layer5.safe c540))) (appendSafe (chunkSafe Layer5.safe c546) (appendSafe (chunkSafe Layer5.safe c552) (chunkSafe Layer5.safe c558))))))))
end Layer4
end Step130505Sens.B9
namespace Step130505Sens.B9
open Step130505Sens Step130505Sens.SixInputPrefix Step130505Sens.SixInputCompact Step130505Sens.MorningSuffix
namespace Layer3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book3 page3 page4 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0x81e0782e0387172,0x81e0782e038161b,0x8160b8080780e07,0x80e0383e0b80e03,0x81e038160980e03,0x80e0380e0380e0f,0x0dc1f1c2d180e0b,0x1cc370dc3703c17,0x1ec0701c370dc37,0x04c1c05c0f03c63,0x07c070dc1707c34,0x07c1f01c1f00c1f,0x038c1b8c3700c37,0x0381e0b80602fc6,0x038760783e0782e,0x0180e3202603806,0x0381e0780e0787e,0x038081b8060380e,0x018060380e0380e,0x038060380e0380e,0x5b0300f07c6cdc6,0x0f0303b03c3f017,0x0f1ac070e02715c,0x05efc830701701c,0x0701c0408c1f01c,0x0f01c3f04c0406c,0x0701c0701c0707c,0x0e0646301c8304c,0x0602fae0380e018,0x0e0180be783e038,0x0e03806038d6038,0x3e0380e0383e038,0x5c070721d80e020,0x1c0307c0f00c060,0x101b01c0701c030,0x1c0700c0604c070,0x1c0301c0700c030,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 6 (readPacked [0x806038ce0386904,0x8061b80e0183e07,0x8060380e0380e03,0x80e1b8060380e03,0x01c34a060380e03,0x00c1f03c0301c3b,0x01c030dc0703c17,0x10c070101f01c07,0x01c0701c0700c06,0x01c0701c0701c03,0x0381e0b80e1a48b,0x1380e0183e0386e,0x038081580e03808,0x0180e0380e0180e,0x038060380e03806,0x0301c0301c0c826,0x0301c3b01c0701c,0x0707c0701c0f05c,0x0700c0301c0700c,0x0e0e5a301c0301c,0x060f80e0180e118,0x0e038060380e038,0x2e0180e1180e038,0x5e0383e0380e078,0x0e018060180e020,0x728180e02066038,0x7c0f00c0711c1f0,0x1c0701c0301c030,0x0c0604c070104b0,0x1c0300c0701c070,0x0c2300c0700c0b0,0xc070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 6 (readPacked [0x8760f85e0f859b8,0x8161b80e0782e03,0x80e0781e0782e03,0x82e038160b80827,0x80e0380e0f80e07,0x83e0780e0581603,0x80e0380e0381603,0x18c6cd760382e09,0x14c070ec3f1803f,0x03c3f01c3b03c63,0x1bc05edc6014c07,0x01c070f05701c0f,0x01c2302c0416c07,0x01c3f02c0718c37,0xccc0701c0702c07,0x038760f82e0f859,0x038161b80e0782e,0x2f80e0781e0782e,0x0782e038160b808,0x0380e0380e0f81e,0x0f85e0780e05816,0x03816038083180e,0x2cf060382e0980e,0x070ec2f07c3f07c,0x2f10c3703c0f05c,0x0f03c0f05c0702c,0x0b0bc4301c6f01c,0x0707c0703c1701c,0x070ec0b01c0701c,0x2f02c0707c3f03c,0xf301c0701c0701c,0x6e0f88e1b83e1e5,0x6e1a1260386e1b8,0x383381e318c61b8,0x460f83e1b83e318,0x3e318e61b83e1b8,0xf63186e3194e1b8,0x7c1c392bd86e1b8,0x1c0f18c6303c630,0x7c3419c1f03c0f0,0x8c1f07c0f03c070,0xdc1f03c1f04c1f1,0x7c1f1ec6307c372,0x307c1f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c18 : R 18 6 (readPacked [0x83e1781e0f86954,0x81e0f81e1f83e07,0x85e0783e078c035,0x8260781e0f83e0f,0x81e0f85e2981e0b,0xc360781e0781e1b,0x0dc1f1ac3707c44,0x0dc070dc370dc73,0x18c1f07c0f18c63,0x03c3707c6307073,0x07c0307c3707c1f,0x00c2307c0f00c23,0x238a9aec370dc1f,0x1b8704786e1b8e6,0x318387d8c63186e,0x0f8c03c0e83f83e,0x0e12e1a0de0f86e,0x0f88e118684386e,0x4183e1b88e0f846,0x2183e0f8c61b868,0x3707c1f0bc2f0a3,0x1f03c1c1bc3707c,0xa029c0f07c0c3fc,0x1f07c1f03c0b0b0,0x1303c1704c0f03c,0x0f0dc0f07c2f03c,0x515ec0f0bc0f03c,0x1e0f86e0f85e178,0x1e1f83e0783e238,0x3e078c05781e0f8,0x1e0f83e0f85e078,0x6e0781e0b826078,0x938581e0781e078,0x9c0707c1718c61f,0xec0700c1f18c0f0,0xfc0318c6718c601,0x8c63030ef01c630,0x80a301c0303c0f1,0x30bb03c1c36c603,0x8c0f18c030dc030,0x318c371]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c24 : R 24 6 (readPacked [0x1d63187e30eb9a4,0x83e3581e1d8c606,0xf760e0e8380fe07,0x8385381e0f8d606,0x8185981e0e16861,0x15e078260787e09,0x81e0781e3186e0e,0x05c1f07c44af607,0x07c1c1bc0f01c1f,0x03c0700c3701c03,0x03c0f030b307c0f,0x07c0f07c0700c1e,0x07c0f07c0303c03,0x0786e1b8e140c1f,0x0f8d60186e0f88e,0x038061b8684180e,0x03806078c60783e,0x1b83e1b83e0f86e,0x689661b81e1b86e,0x0f0dc3423c3707c,0x1f01c630dc1f11c,0x1f18c0c31c0f03c,0x1f00c1f07c3701c,0x030dc0f03c3700c,0x684980e0f8d6005,0x061b83e2381e1b8,0x186581e0783e038,0x3e0f86e03806318,0xc60786e0183e018,0x7c070024586e318,0xec0f03c0701c030,0x3c0707c6b00c0f0,0x3c0700c0f0709f0,0x3c0301c0303c0f0,0x303c0f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c30 : R 30 6 (readPacked [0x83e0e12e0380172,0x80e0181e0780e01,0x83e118c60f81e0f,0x85e0780e0f8d601,0x83e301ae0783e0f,0x1be0783e0181e01,0x21c070034983e0e,0x07c0701c0303c08,0x03c0700c0f020bb,0x00c0f02c0f03c63,0x070ab03c0707c6b,0x00c0c330d303c0f,0x03c0f03c0f00c07,0x1b8719ac0f03c2f,0x058684581e0f8d6,0x0f81e0b83e0b81e,0x0b81e058c05f81e,0x0f83e0f85e0783e,0x0981e0b8260781e,0x0786e0783e1781e,0x1f0d2a981e0781e,0x1707c0f0d09b03c,0x0f180e703c1f03c,0x1f07c1f0bc0f07c,0x5303c1704c0f03c,0x0f03c3703c1f0bc,0x1e0f8d95ec0f03c,0xc07780e0782e038,0x0e0f828781ee038,0x0e0380e0781e078,0x0e038160580e0b8,0x0e0b80e0380e0f8,0x3c6b0729580e038,0x3c0f01c370fc070,0x3c0701c3f01c0f0,0x1c0701c0707c070,0x5c1f03c0708c0b0,0x1c0701c0701c3f0,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c36 : R 36 6 (readPacked [0x8760f85e0f859c2,0x86e1f80e0787e03,0x81e0b81e0b80e05,0x80e0580e1f80e07,0x80e0383e0781e0b,0x826038460580e03,0x80e0380e0583e07,0x0b35d80e0980e03,0x1ac070ec1f0bc1f,0x05c0702c3703c0f,0x0110b01c1f03c0f,0x07c0703c1701c0b,0x02c0b01c0701c07,0x01c0707c0f04c07,0x01c1301c0701c0b,0xe183e0f81e0e553,0x0781e0381e03818,0x3586e0780e0780e,0x0796e0781e0381e,0x0381e0786e0380e,0x8581e0384e0781e,0x070ec1f0bc1f0b3,0x0702c3703c0f1ac,0x0f01c0f03c0f05c,0x0703c1701c0b011,0x0701c0701c1f05c,0x1f03c1301c0b02c,0x0702c0701c6701c,0x3e2269301c0705c,0xde0f83e0782e0f8,0x3e0786e1b83e0e0,0xee0f8388981e078,0x3e0b83e0f81e0ec,0x060983e01846038,0x06018060186e078,0xb3e983e018460f8,0x7c1f03c6b07c1f1,0x3c6318c1f070770,0xdc0f07c6f03c0f0,0x7c0f01c1f07c371,0x4c1f07c6307c070,0x4c1f00c6701c030,0x8c0318c3703c030,0x7c1f00c6707c030,0xc030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c42 : R 42 6 (readPacked [0x8c03d8c6318c208,0x85e318c630d6631,0x83e3781e038c61b,0x81e0f8c6318ee31,0x83e3cd363183e31,0x8060e2409b8c09f,0x8c63d86e0187601,0x86e018763180633,0xfa6019560f80633,0x0dc730dc770dc70,0x186970d0701907f,0x50c630716f18c77,0x0dc730769f18c1c,0x49c3707c3444c1f,0x0dc6707c230d11c,0x0dcb70714708cef,0x07cb718c670dceb,0x078d61a55307c23,0x3986e1a1061b86e,0x0380e1b82e1b86e,0x1b83e318c63186e,0xa58060386e1d83e,0x1b806018c60f868,0x7821c07031cd86e,0x63016b448c0f1ec,0x004b11b01d2307c,0x0300c0300c0300c,0x6e078d61a52b0dc,0x6e0386e1a1261b8,0x3e31838958c6318,0xc6038061183e1b8,0xc6338c60f806118,0xa60186e018c61b8,0x7c1c25c1f07c1ca,0x8c1f07c0f0dc370,0xcc0707c0f07c6f1,0x0c1300c0307c604,0x0c1f00c030dc0f0,0x307c1c4ec030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c48 : R 48 6 (readPacked [0x88e0f83e0784972,0x80e1b86e0f83e0f,0x81e0f81e1b818a3,0x8060786e0980607,0x83e318060f868a5,0x83e0383e1a11601,0x11c1f1138583e0f,0x01c0f0fc070ec1f,0x03c0f0fc070ec37,0x016c701c3f01c0f,0x01c0707c0703c6f,0x07c7303c2301c07,0x01c3f01c6b01c0b,0x01c1301c9f01c0b,0x0787e1b83e2275b,0x0f86e1a1361b86e,0x0386e1b86e3986e,0x0e29e0781e318c6,0x0f83e0386e0f8c6,0x0f8061180e01816,0x338063183e01846,0x0186e018061b806,0x0f1ac1f07c44d26,0x3707c1c27c1f07c,0x1f03c070dc070dc,0x0f07c1f03c0f03c,0x0700c1307c0707c,0x0f00c1307c0319c,0x1f00c0300c030dc,0xd05180e3039b00c,0xf60f81e063be0ed,0x08aadc60633e3d8,0x06018060f806018,0xac1f07704f06018,0x7c1c29c1f07c0f1,0x3c0f0319b1e6df0,0xdc1f0d11301c1f0,0x1c0707c0f076e70,0x8c0707ceb071530,0xdc0f00c1307c030,0x8c1f00c0300ceb0,0x307c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c54 : R 54 6 (readPacked [0x81e3583e0f859ea,0x8f60f8385583e0f,0x81e0f8d88d80e0f,0xe20b381e0781e0f,0x80e0f80e0f81e0e,0x83e018760380609,0x8060186e0780609,0x8460f83e019b601,0x07c1f1b28183e01,0x18c6307c1c2bc1f,0x01c1f03c0f03c63,0x07c0707c0f0dc1f,0x18c0f07c1307c63,0x54c1f07c1f07c7b,0x078c63183e0e1c9,0x0386e0f81e0781e,0x0383e0783e1a29e,0x078060983e3183e,0x3d8c60f86e5b86e,0x0cfa60183e0f806,0x05e7c0701c0303c,0x1f03c0703c6b00c,0x6b00c0719c0701c,0x05dfc1f01c0703c,0x0301c0701c0700c,0x0701ceb00c0707c,0x0700c0b01c0302c,0x0304c0701c0302c,0x0e0181e0673301c,0x0e0b83e03806038,0x1e35806038ce038,0x0e0380e0781e038,0x0e0380e0180bc38,0x060383e0180e038,0x160380605806038,0x0e018260380e018,0x8c1c2cc1f1b3e98,0x3c0c7dc0f1ac05d,0x4c0f03c6b0177b0,0xe78f01c0462c1c4,0x7c0703c6f017885,0xdc0f04c070117f0,0xac0702c073ac1f2,0xcc072dc0702c073,0xc045dc105]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c60 : R 60 6 (readPacked [0x8187581e078d208,0x80e0780e318c607,0x8d607838a180e07,0x80e078388180e07,0x80e0780e07818b7,0x8160780e078c607,0x8c60783e5b80e01,0x81e018260180601,0xe160181e0781e5b,0x00c0300c0b03c04,0x00c0300c0f00c03,0x39c0300c0301c03,0x00c0300c0b00c03,0x00c0b00c0302c03,0x001e300c0700c03,0x69c0300c1300c03,0x77819b8c0300c00,0x0380e318c607818,0x078d60f80e0780e,0xb780e078188580e,0x078c60780e07818,0x0f80e018160780e,0x0181601806018c6,0x0181e0781e5980e,0x0b03c0707c00d26,0x2300c0f00c0300c,0x0304c071acb700c,0x0302c033ac0308c,0x071ac0302c0302c,0xa300c2300c0709c,0x130417300c03001,0x0e0181e0657b00c,0x0bdf83e03806038,0x0e0380e0f81e018,0x3e0381e37806038,0x3e0180e022ee038,0x08d580e0180e038,0x1c0303c0cc36038,0x3c6b07c0700c070,0x1c045ec0707c070,0x1c0701c1f0fc070,0x7c0f01c0460c070,0x1cb701c0701c070,0xc0701c1301c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c66 : R 66 6 (readPacked [0x80e038060781990,0x80e038060f80e01,0x806038ce0380e03,0x80e0380e0381887,0x80e0f80603808c3,0x8160180e0180601,0x1d603808d780e01,0x01c03017ec2dc79,0xf111f01c0303c1f,0x01c0703d5700c05,0x0117f01c0701153,0x03d5700c05f0c07,0x0118b0115b01c07,0x00c0b01cb700c07,0x01c072dc0300c07,0x01c072dc07001a3,0x5d8f1eac07011b3,0x0783e0380602fe0,0x0180be424603806,0x3380e0380e0380e,0x0380e07aa60180e,0x0180e02316022ce,0x0180e018160396e,0x0580e0034e03806,0x3580e0236e03806,0x370dc0f03c0f0f3,0x0f0714703c0701c,0x1303c3703c0f01c,0x0f00c630dc0f07c,0x0f03c1c2fc0303c,0x0464c0703c070fc,0x5303c070fc0703c,0x060380e0181e065,0x0e0180be783e038,0x0e0383e0780e038,0xde03808d580e038,0x0e0383e0380e078,0xd3c180e0232e038,0xec3dfdc6030c631,0x1c6314c0f0fc070,0x1c0f0fc070ec0f1,0x3d57017d3181270,0xec0463c0457c070,0x0c070fc632dc370,0x2c0702c070fc0b1,0xc046ec072dc070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c72 : R 72 6 (readPacked [0x8760e1960f8d9d6,0x8760781e0787e03,0x8389580e0787e03,0x8de02fd60387e03,0x80e0387e0f80e07,0x83e5181e0980e03,0x80e0580e0580e1f,0x80e0980e5180e05,0x1cc370d0f30d4b1,0x05c3703c6b0dc37,0x0dc371cc370dc0f,0x0dc0703c3707c2f,0x03c3f03c0718c63,0x07c630316f03c07,0x08c0f07c1f01c37,0x01c0308c6307c03,0x03c0308c3700c67,0x0dc0300c3700c67,0x161ee0f859fec03,0x0f85e1b8e60f85e,0x2381e1f86e0784e,0xb781e0f84e0783e,0x0783e1781e0b8c0,0x0d81e0783e0f83e,0x1183e2981e0b826,0x3381e0986e3381e,0x3581e0981e1781e,0x0709c070bc37003,0x0303c0300c2300c,0x1300c0303c0300c,0x130417300c0300c,0x0300c071bc8700c,0x0b00c0304c0b06c,0x2b00c0300c0308c,0x0e0782e0183e0e5,0x0e03806038060f8,0x060302603808bb8,0x060380e0380e0b8,0x060180e0382e1b8,0x7c1c96603806038,0x0c1f01c0f05c030,0x117b01c0700c070,0x5c3707c0701c070,0x1c0701c0701c070,0x301c0708c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c78 : R 78 6 (readPacked [0x8060388e1b869a4,0x8ce1b80e0381e1f,0x80e038060380603,0x80e0180e0230603,0x816318060380e03,0x80e038060580e03,0x80e018060380605,0x01c4707c1cc8603,0x07c0701c0f05c03,0x01c0301c0701c03,0x00c0606c0701c07,0x01c170dc0301c07,0x01c0301c0302c07,0x01c0308c0700c03,0x0180e3386e1a6bb,0x3386e0780e078d6,0x038060380e0180e,0x0180e0230e0380e,0x318060380e0380e,0x038060580e01846,0x018060380605806,0x3433c794560180e,0x0f01c0f1ac03018,0x0f1ac0301c6446c,0x0301c644bc0701c,0x0701c3f01c0f01c,0x0608c070118b01c,0x0701c070fc0700c,0x9b00c0701c0701c,0x0700c0b01c0739c,0x0700c0b01c0302c,0xcf01c0700c0b00c,0xa60f8da30c07001,0x1e078d60303e0e1,0x2e038160b8808b8,0x160381e1781e078,0x2e038160b04e023,0x0e023ae0f80e078,0x36078260382e038,0x1603816039ce0f9,0x2e0382e059b6038,0x460382e083a6038,0x0c0300c0300c34b,0x1c0701c030dc0f0,0x1c070fc030dc030,0x1c070fc0300c0b0,0x8c0f00c0300c030,0x1c0700c07011e71,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c84 : R 84 6 (readPacked [0x806038061b8695e,0x2960f80e1b83e09,0x81e318060f86e1a,0x86e318060186e0f,0x8160186e0181603,0x86e038d60186e01,0x01c0b02c1f00295,0x00c0301c0700c03,0x00c0303c0700c03,0x0ec1700c0300c03,0x0ec0300c6700c0f,0x1a82300c3b00c03,0x078d60180e1d86e,0x0180e3986e0780e,0x0186e0380e078d6,0x0380e0387e0380e,0x0380e0180e02326,0x118c60180e0380e,0x1180e0181603806,0x0180e0181603806,0x1f0b38580603806,0x0f1ac071cc1f0bc,0x0f05c0702c3703c,0x0b0116b01c0f03c,0x0707c0703c1701c,0x5303c1301c0701c,0x0b01c0b01c2307c,0x1301c1701c0b01c,0x0e1d86e1a75b01c,0x3e0780e0782e018,0x061b80e078d6018,0x0e0232e0380e038,0x0e0380e0180c218,0x0e0382e31806038,0x0e0381603806058,0x08ed80e01806018,0xd0d70dc70f06038,0xcc0703c3f01c3b0,0x7c0f0fc070ec344,0x184b01c3f01c0f0,0x3c070dc0703c730,0x7c2301c070fc073,0x1c0b01c0b0dc9b0,0x1c9b01c0b01c3f0,0x301c230]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c90 : R 90 6 (readPacked [0x83e078187d819b8,0x81e0381e0380e0f,0x81e0b80e0787e07,0x86e1780e0f81e07,0x8160780e0780e07,0x806018060f80e01,0x8063380e0181601,0x3fc0cff60181e07,0x03c6b03c7b03c0c,0x03c1467c0f03c07,0x07c0f03c0f05c07,0x03853031c472c07,0x02c0f01c0f03c07,0x00c0300c1f01c03,0x01c0302c0f00cd3,0x00c1303c0f00c67,0x0380607819a4c0f,0x030b60380e03806,0x0f80e0381e0b806,0x030ae0380e0380e,0x0f8060380e03806,0x0382e0180601806,0x0980e038060580e,0x0303c0cf5603806,0x0f01c0301c6701c,0x1700c0719c0701c,0x1701c1f01c0703c,0x0700c0617c0701c,0x1f00c0701c0701c,0x0700c0b00c0300c,0x0700c0b01c0302c,0x017cc0700c1301c,0x2601806078060f8,0x06018460181e018,0x06038160b800d38,0x160180601816018,0x060785e01806098,0x20e63a601806118,0x3c0707c00aa6018,0x0c0303c0300c030,0x1c0b05c006ac030,0x0c0300c0300c030,0x0c2300c0f04c270,0x0c0304c0076c030,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c96 : R 96 6 (readPacked [0x82e0383e0f859c2,0x81e0b80e1b80e07,0x8160235e0381e07,0x80e0f84e0381e03,0x80e058160380e03,0x80e0583e2981e09,0x80e0580e0580e05,0x1e4c580e0980e0b,0x01c644dc07000db,0x0186b01c0f01c03,0x55c0701c0f48c03,0x01c0701c0701c04,0x01c0f05c0301867,0x01c0705c0707c07,0x26c0301c070fc07,0x01c0302c0300c03,0x01c0078c0701c9b,0x01c047ac0701c17,0x038761a1be1a733,0x0780e1a2760381e,0x3180e1f80e0783e,0x0b80e1b80e0780c,0x118160380e3580e,0x0586e1183e0980e,0x0580e0580e0580e,0x5d80e0980e0580e,0x0307c0700c1f073,0x0700c061bc0701c,0x0301c2301c0701c,0x0707c0701c0f05c,0x070dc0301c0701c,0x0479c0700c0300c,0x070fc0701c1701c,0x0e0f85e0e6e301c,0x1e038161b80e078,0x08db80e0784e078,0x0e0f80e0780e058,0x0e058160380e038,0x0e0583e1d81e098,0x0e0580e0580e058,0xd42580e0980e058,0xfc070ec6038c631,0xfc571813f01c0f0,0x1c6303c3f01c3b0,0x187301c3f01c0f1,0x5c0458c0703d230,0xdc3b01c3f01c047,0x1c0b01c0b18c9b0,0x1c3f02c4301c0b0,0x3011ef01c9b0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c102 : R 102 6 (readPacked [0x8e60f85e0f859ea,0x8161b80e078d603,0x80e0781e0782e03,0x80e0582e21808df,0x80e0383e0381e0b,0x83e2981e0980e03,0x80e0580e0580e11,0x8261980e0b80e0b,0x14c371435d80e0b,0x19c0f14c0719c37,0x011f301c0c41c07,0x07c5303c6b018bf,0x01c07011f701c0f,0x01c0b0dc3b07c53,0x01cb701c0b01c3b,0x386bb01c0b01cb7,0x1b8f60782e1b8f6,0x038f61b8f6398f6,0x3d85e0783e0180e,0x018f63daae3d81e,0x3383e038f60b86e,0x1ba46018063d806,0x3d8f63d8c60f80e,0x0f05c1f07d20b96,0x3707c2f07c1f07c,0x0f03c0307c0707c,0x0355c3703c0319c,0x0300c0307c0703c,0x0f01c1f03c1f48c,0x2e0f859b8c1f07c,0x0e0782e03876078,0x1e0782e038161b8,0x16038d60381e138,0x0e0583e0380e058,0x0e0580e0580e038,0x0e0383e0781e0b8,0xc60382e0380e038,0x1c3b07c2f07c2cd,0x1c0b0dc0703c6b0,0x1c0f09c0f03c170,0x3c1701c0b011fb0,0x1c0701c0707c070,0x7c5303c0f05c170,0x5c0701c0b01c070,0x301c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c108 : R 108 6 (readPacked [0x86e1186e338c972,0x83e1b8e6318e61b,0x83e378e63183e31,0x8ee1b83e1b8ce0f,0x83e1b8e60f86e3d,0x8c61b86e0f88e1b,0x07c370b2bd83e0f,0x00c1f07c1f03c17,0x0dc2f0dc3701c0f,0x0dc1f03c630dc0f,0x07c3701c370fc1f,0x0dc0f0dc2f18c03,0x0180e065a307c07,0x03806038160f806,0x0180e038060380e,0x0380e0180e0580e,0x0787e0180e0580e,0x038d60386e0380e,0x370b38580e0380e,0x0f05c070ec0f05c,0x3f01c0b0d1ff01c,0x071ac0703c1f03c,0x3701c6b01c6719c,0x0701c6b01c6b01c,0x3707c0f0fc0702c,0x7f01c0701c0701c,0x6e1786e1673301c,0x060381e1f80e1d8,0x3e0787e038161a4,0x0e3380e1f80e078,0x2e0386e0381e0b8,0x7e0b80e0387e038,0x0e0586e4d83e078,0x0e039360380e038,0x9c0f1ac7b1b4258,0x3c6f1ec7301c671,0x3c6b01c3b1ac570,0x1c2302c7885c070,0x1c6b1e22701c670,0x1c0702c0719c0b0,0x1c0755c071ac689,0x1c6b0123718c0c8,0x1cfb0124f01c070,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c114 : R 114 6 (readPacked [0xff6078d63d8e9cc,0x8de3d8e6038ce34,0x8d603876358ae07,0x80e338f10d80e07,0x8d12580e058f117,0x8190580eab80e35,0x80e038d60247631,0x136039f6024a603,0x0ec6703c171ec2d,0x1e21f01c0f05c07,0x1ec0f0fc0702c67,0x02c071ac0703c6f,0x1e22b01c6701c23,0x1ac0719c6b01c0b,0x01c0b01c6702c07,0x01c048fc630320f,0x3dc0496c071ac07,0x078d63d8ea30c07,0x078d603876358ae,0x338d43b8f11180e,0x078de3d81e1f80e,0x1980e3380e3580e,0x358d12b80e058f1,0x358162180e3580e,0x318190980e9180e,0x038d60380e02486,0x2cd76039ee024be,0x1701c3b03c1707c,0x1701c0b0dc0703c,0x049ec0703c0f03c,0x1f14c0701c0b02c,0x0b01c0701c0702c,0x0707c0f03c1701c,0x0705c0701c0701c,0x760f85e0f859c2c,0x161b80e078d6038,0x0e0781e0782e038,0x1e0b80e058093f8,0x0e0380e0f84e038,0x1e0981e0b82e038,0x160380e0580e0f8,0x934980e0382e038,0x3c0f1ac0f0fc071,0x3c6b01c3b1ac570,0x1c6719c1f1cc0f0,0x1c6b07c6b01c670,0x1c3f01c6b01c070,0x1c0707c0f03c3f0,0xc071bc0701c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c120 : R 120 6 (readPacked [0x81e0b806038d10e,0x86e038060f81e03,0x8060380e0380e01,0x8060380e0380601,0x0521d80e0380e03,0x0dc0f1ac0f07c0f,0x01c3701c0f0fc0f,0x032fb03c0f01c0f,0x03c0f18c0703c07,0x0781e0a69303c0f,0x3581e0f81e078d6,0x0381e3581e1b81e,0x0780e0780e1b81e,0x0780e0780e0781e,0x0780606506078c6,0x0781e0380e1181e,0x1f002a981e0387e,0x0f1ac6f06c0700c,0x0319c0300c6719c,0x0300c0307c6700c,0x0307c0f00c0300c,0x0300c0300c00a0c,0x060783936c0300c,0x2e0781e0386e038,0x160781e0780e078,0xfe0783e3580e078,0xde078c60781e0f8,0x029581e0781e078,0x9c0300c6700c1f0,0xbc0300c0300c1f1,0x0c0319c6703c6b1,0x0c1f03c0300c030,0x0c0300c0300c030,0x300c670]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c126 : R 126 6 (readPacked [0x83e0783e078d17c,0x81e0780e0780e07,0x8196581e0381e35,0x80e0674e1b81e03,0x50e0781e0786e07,0x81e038060981e06,0x03c68a060780611,0x033cb03c3703c37,0x01c3707c0703c07,0x01c0f0028301c0f,0xa1c0f03c0f01c0f,0x03c0f01c0303c0c,0x0782e1b86e3861b,0x1b86e1b86e3986e,0x3180e0386e1b8ee,0x478394981e0786e,0x0f8c14580e0f869,0x0f8094b8c60f8c6,0x50af60186e1b83e,0x3708c5312c3714c,0x34a2c6318c630dc,0x1cb9c3707c6307c,0x98a7c1f0dc1f0dc,0x3707c2f0dc1f052,0xc9eac1f07c6307c,0x0603826038c6038,0x3e0782e0381e1f8,0x1e0380603876078,0x0e0787e0180e325,0x060380e0381e078,0x560380e025e94d8,0x0e038095f80e025,0x060380e0380e038,0xfc1f1b2ff553998,0x1c0f0fc05dac0f0,0x1c38b1c5703c0cc,0x0c1ca4c0703c6b0,0xec1ca7c0701d54b,0xb2a4acc0701c04a,0x1c0701c1f03c04a,0xc0704c04b0c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c132 : R 132 6 (readPacked [0x08e0383e038c940,0x80e0183e0780603,0x8095780e0380e01,0x80e1b80e0180e03,0x80e0380e0380e03,0x0d300af60380611,0xa2c1f01d38b7c0f,0x18c0703c0702c34,0x012ef03c1f03c07,0x012a8a92b301c07,0x01c0701c170dc1f,0x038c968c0701c07,0x35806038760386e,0x038760f81e0381e,0x0380e0186e03806,0x7d8c60180e0380e,0x1b80e0380e03809,0x64a560380e0380e,0x0703c3f01c3701c,0x04b1c0700c3701c,0x0701c0709c0701c,0xcf01c0701c6300c,0x0701c0701c07012,0x1e038c92cc0301c,0x060f80e03806038,0x4e0380e02596038,0x0e0f8060380e038,0x0e0380e0259e038,0x1c649b60180e038,0x1c0301c0301c0f0,0x5c0301c3b01c070,0x0c0707c0701c0f0,0x12eb01c0701c1f0,0xc0301c0701c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c138 : R 138 6 (readPacked [0x8460383e038c968,0x80e0183e0380603,0x80e0386e0180e03,0x81e358060381603,0x8097180e0f80e03,0x8097980e0180e03,0x07c2f05c40d7603,0x03c6b01c3b03c17,0x03c1701c0b0dc07,0x05c04adc0703c0f,0x01c1f14c0701c0b,0x03c0701c17012cf,0x05c0701c0701c1f,0x0f8299ac0704c07,0x4b80e0780e1d81e,0x1781e0782e03829,0x0382e0257e0381e,0x038395180e0782e,0x0f81e03829685ae,0x0b80e0b80e0380e,0x1f0524580e0b80e,0x070dc0703c0703c,0x04b0c0703c0f03c,0x0701c0701c1f03c,0x04b6c0707c5301c,0x0e3261b01c0705c,0x161b84e0381e358,0x1e1381e0782e038,0x0e0582e025fe038,0x098180e0f8a6038,0x0e0f81e0380e0b8,0x260382e0380e038,0xdc371cc70b96038,0x8c1f18c6707c370,0xdc1307c6f0dc1f1,0xcc70c3c1f0dc1f0,0x7c170d28b07c7b1,0xdc3707c470dc230,0xc1f07c630]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c144 : R 144 6 (readPacked [0x8c63d8f60f8d9f4,0x85e318f63b8f63d,0x83e3781e038f61b,0x81e0f8c63d8ee3d,0x8f6398f63d83e3d,0x8f63c66e3d8060f,0x806338f63c64e01,0x8c63d8c1478c60f,0x1c6d4f563c6360f,0x0dc730dc730dc73,0x1ec7707c6f0dc73,0x1ec1f1bc7b07c6f,0x0dc731d30f07c73,0x1e3230dc7707c67,0x0d29307c470dc67,0xc7c3707c470dc1f,0x4ac1f1cc1ccac78,0x3b86e1b86e1b869,0x0380e1b82e1b86e,0x3186e3d8c60f86e,0x0183e1a67631806,0x0380e1b83e018f6,0x1f1b32186e1b83e,0x0701c7b18c0f1ec,0x0f1ec2f03c6318c,0x6301c7b1e3271ec,0x7b1e31701c0304c,0x7b1e32f00c7b00c,0x7b1ec6307c04a5c,0x6e0edb154c0318c,0x1e0780e0386e078,0x0e1b8698d839958,0x261b8c61b83e0f8,0x060f8c63980e018,0xc61b8c199806318,0x3c0300c00dc6018,0xe3cf1ec7b0dc730,0x7c4700c3704c7b1,0xdc7300c1f0dc7b0,0xe3971ec1f1ec7b0,0xec1f00c3704c7b1,0x8c030129b07c1f1,0x31ec631ec1f1]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c150 : R 150 6 (readPacked [0x86e3386e338c9ae,0x71e3d83e3786e37,0x8f60f8de1b8263c,0x61e0f8161b83e39,0x86e3b83e1b8e63a,0x8ce0e73e1a53e0f,0x8f19f86e0f88e1b,0x00c030028183e0f,0x01c60f4c6307c0f,0x18c1f11c030dc23,0x00c7b18c6300c37,0x183c718c1f1ec1f,0x5ec1f07c3700c07,0x0f8060780601801,0x0981e0f85e1b83e,0x1b81e0f85e0186e,0x07839ed86e3d86e,0x0f82e0f8f61b806,0x4983e0f81e0180e,0x2f0dc3705c37083,0x1707c0b1ec1f0dc,0x6f0dc1f1ec1f1e3,0x3707c2f0dc1307c,0x34a8c1f1e34707c,0x1f11c3708c1f11c,0x1cd2c1f1ec1f0dc,0x1e3183e038f0bec,0xf63181e0781e078,0x3e006c60180e078,0x7c1f1b321801ab8,0x3c1f07c1f03c3f0,0x772303c0ce4c630,0x6c3707c0707c0f0,0x0c1f00c6701c1ce,0x734f00c00d4c370,0x7c0f01c1f03c1f0,0xc1f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c156 : R 156 6 (readPacked [0x82e07806078692c,0x8261b8061180e0f,0x80e0181e1b83e01,0x69e0183e0783e1b,0x83e0f80e1b83e0e,0x01c0f03c1caf601,0x0dc2f03c1f07c1f,0x05c1f013570dc0f,0x00c1f00c2301c1f,0x07c1cd635f00c37,0x07c2307c1f03c07,0x1b82e1b84190c03,0x058c60f86e1786e,0x0f8c60f86e3983e,0x0f86e0983e3786e,0x29839b46de0f86e,0x1786e1183e0b86e,0x0f83e3183e1b83e,0x0f01c6703c1cdc6,0x0704c0b03c0f1ac,0x071ac1f1cc0f19c,0x0704c6b12c0702c,0x1f1cc071ac0f1bc,0x0707c0f032a701c,0x3f01c67013a301c,0x1e0e73301c6b01c,0x1e3581e3380e338,0xe60780e09816078,0x0e038d63589e0f8,0x1e3781e3780e358,0xd6038d63581e378,0x3e078195580e038,0x0e1f80e0380e038,0xac1f1b35d80e358,0xac0f1ac0719c0f1,0x1c671ac5703c0f1,0x1c071ac1f1cc0f0,0x1c6b07c7301c6b0,0x32af01c3f01c6b0,0x1c0701c0707c0f0,0x301c6f0137f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c162 : R 162 6 (readPacked [0x8de34ede378e104,0x8d625886378d9f3,0x8d6347063861e37,0x6e9a78894256623,0x01c10d26346f634,0x03c1f03c1703c03,0x03c0f03c04c6c07,0x01c0701c0701c07,0xdac0301c0f01c07,0x01c0302c0701c14,0x01c3f01c071ac03,0x1a66b01c0302c07,0x038460f80e0180e,0x0267e0063e03806,0x0180e026ee01806,0x0380e0380e0380e,0x03819858060387e,0x0275603809b381e,0x0cb460380e3780e,0x05f6c0701c0301c,0x0707c0707c0700c,0x6b01c04dfc0701c,0x0701c6f01c0301c,0x0707c0701c0cadc,0xfb01c071ac0701c,0xd3fd81e358f63a7,0xf63981e1f80e338,0x0e1d8d62b81e378,0x2e3c6460381e358,0xf1a180e3381e1f8,0x0e358d1c180e058,0xa6318195d80eab8,0x560380e038d6026,0x3c78e1603906027,0xcc0f01c6709c4b0,0x1c1302c0f0bc7b1,0xfc171e32701c0f0,0x2c78d1c0719c0f0,0x1c071ac68e0c070,0xac04d5c63032bf0,0x0c070fc0701c071,0xc072]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c168 : R 168 6 (readPacked [0x81e02ee6078399a,0x81e0275e07819f5,0x586038de0e65603,0x80e0380e0f81e06,0x80e1d8196190603,0x80e05809d5839b7,0x809c58d1c380e05,0x19c0f1ac1f1b321,0x03c0f1ac0f0fc07,0x1cc071ac1f1cc07,0xdcc0702c071ac1f,0xb2c070fc071ac68,0x01c0701c1f03c0c,0x9ac071bc04ebc07,0x0980e0581607869,0x3380e0586e3983e,0x0f81e038c60381e,0x0380e0580e3581e,0x6780e038d6346e6,0x1180e0b86e0f819,0x1d80e0380e0380e,0x0300c1f03c03012,0x0701c04dec0701c,0x0701c0701c2301c,0x070dc1f01c0cb3c,0x06023c301c0701c,0x0e038060183e078,0x0e0380e03809bf8,0x6e0380e0659e038,0xd2a980e0380e038,0xcc3701c0b02c0f0,0x1c0f07c0f01c371,0xdc0703c6b19c070,0x1c071ac68eec070,0x1c0701c3707c0f0,0xc0701c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c174 : R 174 6 (readPacked [0x80e05816078f226,0x8f18b8f60981e0b,0x81e3780e058d621,0x80e358f19780e35,0x80e3581e378f607,0x80e3580e058d621,0x5a60380e358d1c1,0x8ce027c1ad8c606,0x80e038d60387e03,0x10c2f1c20980e35,0x05c4cc4c6f1bc6b,0xe0c6b0bc5f1bc2f,0xd7c470b2d705c68,0xd2c14efc171a3c0,0x0386e0f81e07808,0x0386e0380e0380e,0x018c60180e0780e,0x0f1835d8060380e,0x6304c0f1ac0702c,0x0703c6f01c631cc,0x0f0dc0f01c60ccc,0x8701c0702c071ac,0x0cb6c0701c6b1a3,0x0702c0705c630dc,0x1301c0701c070fc,0x6e0783e0781e024,0x0e03809c580e038,0x196d80e0380e038,0x0e0382e3180e038,0x0c070333580e038,0x3c1700c0719c070,0x0c0701c1f03c070,0x7c0701c0701c070,0x8c0701c1701c030,0x1c1700c0701c070,0xbc0701c0f01c030,0x301c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c180 : R 180 6 (readPacked [0x83e0380e0181918,0x84e0380e0275e01,0x80e0380e0380e03,0x80e0183e0180e07,0xfa60180e03809e5,0x1ac5703c6b0dc70,0x1cc0703c6b01c3b,0x07c0f0fc0719c37,0x01c6701c6b01c0f,0x1a3bb01c0b0dc77,0x01c0b01c6b01c6b,0x0dc1f032e301c47,0x013d701c0701c07,0x1d81e0e61b01c73,0x0382e3d80e0780e,0x0785e0784e0782e,0x0782e0b80e3580e,0x3477e03839a580e,0x0781e0b80e0382e,0x0380e0b80e0383e,0x3b03c1707c2ce66,0x0b0dc0703c6b01c,0x0f03c1703c1701c,0x5301c1301c6b01c,0x1701c6b01c0b07c,0x1701c0b01c0b01c,0x0701c0707c0f03c,0xe301c1701c1701c,0xf6078f60783e0e6,0x3e1781e0f81e378,0x2e078263c72e078,0x160f8e6078260f8,0x1e3d8d9d876e078,0x1e0f81e1f839738,0x1e0b819ed81e3d8,0xec0f0737181e098,0x1c670dc0703c070,0xac6b01c0f03c0f0,0x1c1301c2302c071,0x1c6b01c0b07c730,0xac0701c0b01c6b0,0x1c0701c1f03c0cb,0xc0719c0705c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c186 : R 186 6 (readPacked [0x81e0387607839c2,0x81e0780e358f603,0x80e358d60381e37,0x80e0981e0b80e05,0x8d62780e0583e39,0x81e065de0380e35,0x80e3580e0380e0f,0x011e180e0980e0b,0x01c1f01c0f01c07,0x00c0703c0701c07,0x02c0301c0700c1f,0xa4c0701c6b01c03,0x0183e0380603839,0x038061b80e0380e,0x35806038160180e,0x0380e0f81e0381e,0x0b80e038d60380e,0x03819798060380e,0x0380e027be0386e,0x070ec0f05c1cd76,0x0f03c070dc0703c,0x1705c04e6c0703c,0x0b07c5301c1303c,0x0b01c1701c6b01c,0x1f03c0f05c0701c,0x0705c0701c0701c,0xd63d8ea4ec0704c,0xd603876358ae078,0xd43b8f19b80e078,0xde3d81e1f80e338,0x7e0b80e3580e078,0x163d8e603826078,0x2e038d63589e038,0x46038d605886038,0x09b18c6065ee03a,0x0e0b80e3580e038,0x3c374838580e3f8,0xd33b01c0f1ac070,0x1c0f07c0f01c670,0x4c0f1ac6b01c6b0,0xac0702c3714c070,0x1c0702c0705c071,0x1c070dc1f032fb0,0x1c0b01c1701c070,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c192 : R 192 6 (readPacked [0x8060f80e0383968,0x80e0f80e0381e03,0x80e0380e03809eb,0x8060381e03809ef,0x80e0380e358061b,0x80e3580e0181601,0x01c3b03c1cdc603,0x03c1701c3701c0f,0x01c6b01c0f09c0f,0x14c0704c0f05c17,0x05c071ac0702c1f,0x03c1701c0702c07,0x01c0701c0707c0f,0x0e6bb01c1301c17,0x0386e0381e0383e,0x0273e0381e0781e,0x1781e0782e0382e,0x0b80e0278e0383e,0x0782e1780e0580e,0x038160f8a607826,0x038160382e038d6,0x0703c0703c1ccd6,0x0703c0f03c070dc,0x0f05c0705c04e8c,0x0701c6b01c1f03c,0x0f05c2f01c0b01c,0x0702c1f14c0f04c,0x0702c0705c071ac,0x0e0780e078397cc,0x0e0781e0780e1b8,0x1e0b80e0b809d38,0x0e0380e0383e078,0xa6038260782e178,0x2e038d6038160f8,0x1c64e1603816038,0x1c671ac5f0dc530,0x3c6b01c6703c6b0,0xec1f1cc071ac070,0xac68f9c0708c0f0,0xec071ac0719c071,0x1c3707c0cc1c070,0xac04fac0701c070,0xc071]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c198 : R 198 6 (readPacked [0x80603826318c1d6,0x83e0782e0381e1f,0x80e338f60380607,0x81e0780e0787e01,0x8163d80e0780e03,0x80e038de0380e02,0x80e0180e03809fb,0x80e0380e0380e03,0x1ac1f1bc1f1b385,0x03c0f1ac0f0fc07,0x1cc0703c6b01c3b,0x1cc0703c6f1cc1f,0xfbc0701c04fcc1f,0x032b708c071bc6c,0x01c0701c0707c0f,0x1a64301c04fec6f,0x0f81e1780e0586e,0x078ce038161b8e6,0x0783e0780e3180e,0x367de0380e038de,0x0f81967876038de,0x0380e0382e3986e,0x370d2d180e0380e,0x0703c6b00c070ec,0x0703c6b00c1f03c,0x0701c0701c030dc,0x070140f18c0703c,0x6301c0f01c0701c,0x399ac0701c0701c,0xf60381e038760f8,0x5e0781e0b80e0b8,0x2e17809fb80e078,0x060383e3980e078,0x1e0b84603829fe8,0x2e0380e0383e078,0x72bd80e0382e038,0x1c3701c0f01c1f0,0x13fb01c0f03c0f0,0x1c1f03c0f05c230,0x5c2f13c0701c070,0x1c0707c5301c0f0,0x301c0705c050]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c204 : R 204 6 (readPacked [0x81e1f83e0f8590e,0x80e1b83e0f83e0f,0x81e0781e0ee6e0f,0x83e0383e0783e0f,0x0321d81e0383e07,0x00c062cc0301c07,0x01c0301c0301c07,0x0fc0301c0b01c07,0x01c0707c0701c0f,0x3583e1675b01c07,0x0782e038763581e,0x0780e338ce3d80e,0x038d63580e078de,0x0f80e0787e03816,0x038ce0380e03816,0x0f81e078d603816,0x0380e3580e0380e,0x6b07c2cdc6038de,0x0703c6b01c0b03c,0x0f03c1701c670dc,0x1701c6b1ac0703c,0x0702c1f01c0f0fc,0x0702c0701c6b01c,0x0701c1f03c0d04c,0x3301c6f01c0701c,0x760f85e1783e087,0x7e1b81e0f85e1b8,0x3e1381e0f82e078,0x5e078163082e078,0x1e0f83e0f81e0f8,0x2e0983e1784e078,0x1e0986e0783e078,0x43ad81e0981e078,0xec6f0ac1f05c1f0,0x9c7b03c1f1bc7b0,0x3c1f0bc0f03c6b1,0x7c2f03c0b1ed570,0xec0f07c7b07c0f0,0xfc1f0bc0f02c0f0,0xcc0f1ec0f07c0f0,0x303c6f03c0f3]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c210 : R 210 6 (readPacked [0x8de0f87e0f821c2,0x81e1d83e1786e1d,0x8d60781e358de1b,0x816318de3781e0f,0x83e0f81e0f8de07,0x88e078160781e0f,0x86e0f83e0787e0f,0x0b2e581e0781e07,0x00c1f03c3f07c37,0x00c3701c0308c0f,0x18c1f03c35cbc37,0x03c630743307c0f,0x0bc1f07c3701c1f,0x0dc1f01c1f03c37,0x378be1f8ae2c373,0x398de238b63588e,0x2388e1387e358b6,0xd18da1b87e12866,0x061ec0700c03002,0x070143703c0700c,0x0301c1701c0700c,0x0702c0701c0701c,0x3707c0703c3f00c,0x0701c0701d0301c,0x1e1b82e07871c2c,0x3e0b81e3386e398,0xda2581e0f81e358,0x3e1f81e058f6378,0x3e0f8de0f8de078,0x3e1f81e0b81e078,0x1e1b83e0e88e078,0xb28181e3781e078,0x7c1f03c3f07c1f0,0xcc1f01c1f07c1f0,0x3c0f03c1f03c1dc,0x7c0707c3f07c1d1,0x1c1f03c1f07c1f0,0xc0f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c216 : R 216 6 (readPacked [0x8ae2d88e2d8e0dc,0x8e63588e378be1f,0x88e2384e1f8d62d,0x7d6368a61f84a27,0x0187f00c0701c0c,0x01c070145301c03,0x01c0700c0701c07,0x01c0701c1f01c07,0x078d60f859aec07,0x1b80e0782e03846,0x0782e038ce35106,0x0980e3580e0781e,0x3580e3580e0f80e,0x0787e038160380e,0x0380e0380e0f81e,0x23082bd80e3780e,0x370dc231cc4b0dc,0x6307c371cc631cc,0x1f0dc1f1bc6307c,0x130dc7b0dc1f0dc,0x370dc1f11c3707c,0x6e1650307c1f18c,0x6e1783e0787e0f8,0x061181e0183e0f8,0x1e1b88e1b86e038,0x3e0f83e078c61b8,0xc60183e0386e038,0x0c0703c07021e18,0x1c030188707c030,0x1c0700c0700c070,0x1c0701c3701c070,0xc070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c222 : R 222 6 (readPacked [0x83e018060381918,0x80a2b80e0180c45,0x80e0180e0380603,0x8161b80e0380e01,0xa060380e0380603,0x0dc030dc2300c00,0x00c370ec030dc23,0x00c030dc370dc03,0x07c0300c1f0dc63,0x00c0303c230dc37,0x1b8e63875b07c0f,0x1b8e6238b61b8e6,0x2383e378c63b8e6,0x0f8de3183e378c6,0x1b8e60f8d61b8e6,0x2986e3d8ee1b83e,0x3b83e2386e3983e,0x3186e1b83e2386e,0x0300c00c360f83e,0x7b04c031ec7b03c,0x7b02c631ec7b00c,0x731ec370dc0300c,0x5b00c1f02c7b0dc,0x031ec7b07c7b1e4,0x1f18c7b1ec6300c,0x6e1186e11841a4c,0x6e398c63986e238,0xc60f8c60983e338,0xce0f8161b83e378,0x3e1b8f61b83e1b8,0x6e1d83e0986e398,0x3e3186e1b83e238,0x3c0300c00a560f8,0x2c0f00c0307c1f0,0x0c0307c0300c1f0,0xdc7307c1f07c0f0,0xdc6700c1f02c1f0,0xc6318c3707c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c228 : R 228 6 (readPacked [0x86e3386e338c986,0x8c62383e3386e23,0x86e0f8de3187e0f,0x86e0f86e3383e33,0x88e1b8e60f86e3d,0x86e0f88e1b8ce0f,0x0430d83e0f8c61b,0x07c470dc4707c13,0x07c0f0fc3703c3b,0x03c1f18c1f0ec0f,0x07c1f08c0f07c47,0x11c5b03c0f03c37,0x03c3711c0f07c47,0x0787e3c73303c47,0x3ca06078063d83e,0x0184607806098f6,0x1b81e3d8de018f6,0x0786e238f63c976,0x3380e0383e3d83e,0x0383e3d8063d8f2,0x3d8c63d806318c6,0x4716c371c3498f6,0x670dc730dc371cc,0x3711c792bc7b1bc,0x371cc1f1ec1f1bc,0x371e46307c6b1ac,0x371cc1d37c3707c,0x1f1e45f0dc1f11c,0x3e3d8d9aec1f1cc,0x463d83e3d81e1f8,0x063d8f22d80e018,0xf63d81e3d8de3d8,0xf63c8ee0183e078,0xf60386e0383e3d8,0xc61b80e3d81e018,0xd2bd8f63d8f6018,0x7c1f03c3f07c1f1,0x3c6318c35cdc1f0,0xdc7701c1f0fc0f0,0x1c1f03c3707c1f0,0x7c0f07c1f18c1f0,0x307c1f03c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c234 : R 234 6 (readPacked [0x81e018c6078c1a4,0x81e01826318061d,0x8c66b8063180611,0x88e318c63b86e07,0x80e0f8c60f81e1b,0x8fe009263092e31,0x86e318061b80e0e,0x0dc470dc74be631,0x18cd740c350cc37,0x0749b0dc47184b7,0x074cf0d44f07c63,0x1e4870dc1f0dc73,0x07c4709c3707c35,0x0628307c1f18c37,0x3f81e078060180e,0x1b80e1b81e3183a,0x371d29586a45806,0x3707c1f03c3f0dc,0x3700c6701c370fc,0x1d20c0f18c3700c,0x1f0dc0707c1f18c,0x1f07c070dc1f00c,0x3e0f81e0e52b0dc,0x3e1383e0f81e1b8,0x160f80e3183e038,0x060f8061180e018,0x0e0f8c247806018,0xd60f83e81806078,0x7c0f0fc1f0dc2cc,0x9c0700c230dc1f0,0xd7470dc030dc031,0x9c0303c7b0dc0f0,0xdc0707c1d28c1d2,0x1c3703c0307c070,0xc370dc0307c370]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c240 : R 240 6 (readPacked [0x83e1b85e1b839cc,0x86e1b87e1b81e1f,0x80e018261b8061b,0x81e1aeae1b86e1d,0x83a55806038c61b,0x83e1b80e0f83e31,0x80e1b81e0782e01,0xbe61b81e378060f,0x18c6f19c370fc3c,0x11c1f1bc6307c6f,0x0dc1f0dc7307c63,0x1ec770dc7307c6b,0x0dc1f11c3707c37,0x18c370d4ab07c3f,0x3583e3675b07c1f,0x078d6038ce3381e,0x078de038ce3581e,0x0387e038d60f8e6,0x078d6238b6038ce,0x1d80e038d60f80e,0x0383e0781e3580e,0x0380e3580a7180e,0xb301c0caf6038de,0x0307c0701c03018,0x0700c0701c0701c,0x070ec0701c0701c,0x1f01c0703c3f00c,0x6b01c0709c0701c,0xbe0f8d9ccc0701c,0xc6358ce0f8de378,0xb6078de318de358,0x3e3781e0f8de238,0xf63b83e3781e358,0x1e078de078d60f8,0x6e0e9360787e0f8,0x1e069660788e318,0x2c0300c04e66078,0x0c071ac0303c030,0xdc0f01c0f03c0f0,0x1c0b01c0543c630,0x1c3f01c071ac030,0x150b1ec0701c070,0x1c0701d0b00c070,0x1c0701c0701c030,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c246 : R 246 6 (readPacked [0x8060580601809b8,0x81e0180e6b80607,0x80e02a2e0381e07,0x80e038060380e01,0x81e1f80e0380e03,0x806038125180e03,0x80e0387e0380e1f,0x0fc1cd260380e1f,0x1ac631ac6707c3f,0x16c0f1bc6304c0f,0x07c6f03c1f1bc47,0x1ac1f1ec7707c0f,0x0fc1f03c0f1bc0f,0x03c3f18c3707c0f,0x0e64303c0f034bf,0x3580e358ce078de,0x0788e038d60781e,0x029ae0f8e6078de,0x078de038de0387e,0x0380a6183e3980e,0x0380e0f81e0780e,0x6b072f980e858de,0x0f1ac0719c6b03c,0x1f01c0f09c1703c,0x7301c6b01c071ac,0x0701c3f01c6b07c,0x0701c0707c0f03c,0x071bc070fc071bc,0xce3383e3783990c,0xd60381e078d6038,0x0e3583e358d6078,0xd6238b6038d6038,0x0e0387e038d6078,0x0e0380e0f81e078,0x06029960387e038,0x1c671ac0f1ac78f,0x1c6b03c6f1ec6f0,0x1c6b03c6b11c5b0,0xac071ac3f1e4630,0xac0f1ac4716c071,0x8c0f01c791ac071,0x14f301c6b0147b1,0x14d3014eb014c30,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c252 : R 252 6 (readPacked [0x8ce3381e358f1b8,0x80e078263d8de03,0x8d63d80e0784e0b,0x8b6038d60381603,0x8ee038d6078d623,0x80a3f8c60780e3c,0x87e03a160380e35,0x16c707d6029b603,0x1bc5f0fc5716c47,0x1cc6b11c5b1ac47,0x11c4709c3f1ac5b,0xccc6d39c3f09483,0x1f8760f88e0f889,0x2381e1b81e1f86e,0x318a60f88e0783e,0x0f88e1383e0783e,0x0787e0781e1b83e,0x0788e0f88e238b6,0x0787e1b88e1f8b6,0x34c360788e3698e,0x2f01c2309c0f09c,0x0703c2701c0f0dc,0x0709c0701c2517c,0x0709c3f0dc1f03c,0x0f11c0709c0701c,0x053ac3527c1f11c,0x1a1b83990c071bc,0x1e06a46039ae818,0xe60f80e068a6038,0x3e0781e0380e029,0x7e03a163780e038,0x7e068ae238b6038,0x7e029d60e94e038,0x6c4716c7477e038,0x1c5f1dc5f0fc571,0x946f1ac4716c6b1,0xfc5b0948714c470,0x13b4f70]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c258 : R 258 6 (readPacked [0x8e62389e1b85a3a,0x8461583e0b8261b,0x8e40386e3986e39,0x8d60f86e398c635,0x87e378b60f8ce31,0x83e1b8de0f8de31,0x8f61b8ce0f8d61b,0x88e1b8e60f82e1b,0x86e3b83e0986e0f,0x0b37183e0f8c61b,0x08c0702c0b0dc37,0x1ac071ac371cc37,0x02c0719c0f07c0f,0x0dc0703c0719c07,0x01c0701c6701c0b,0x04c3707c0f1ac07,0x01c0701c070ec07,0x078d63d8da4ec07,0x2d8f61180e05816,0x3580e338d4178f2,0x038ce078de3d81e,0x038ce0387e358b6,0x3d80e078d61789e,0x038ce038d6358b6,0x3580e1d80e3580e,0x3580e869163181e,0x7f80e038d60380e,0x371cc370b3fd80a,0x730dc2301c0b02c,0x6b01c671a83b0dc,0x5b01c6703c1f03c,0x6b01c6701c3f1ac,0x6701c6b0dc0703c,0x7301c3b01c0701c,0x3f01c130dc1f03c,0xbb01c0701c0701c,0xf6358f6018f6066,0xf25d806078f6038,0x1e1f80e3d8d63d8,0x06038163d83e3d8,0xf6078f63d8f27d8,0xf60383e0386e018,0x3e038f63d806318,0x7c0307c0ce163d8,0x0c0707c070788f0,0x1c1f05c63034bf0,0x3c1f1bc1f03c3f0,0xdc7700c0704c370,0x3c0f03c0718c1f0,0x1c1f01c1f01c030,0xc1f07c1f00c0f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c264 : R 264 6 (readPacked [0x8d63d806038197c,0xa160181e0380603,0x80e0787e0180e03,0x80e038060380e1f,0x8063d80e0180e05,0x806038060380a7f,0x01c0c9660380e03,0x01c0301c3f07c03,0x01c0301c0742c03,0x01c0301c0300c07,0x00c3701c0301c0b,0x1678301c0701d07,0x3980e1181e1f86e,0x1f80e1d87c4b86e,0x6380e3381e0f81e,0x1f80e3780e1f87a,0x3380e1386e0f81e,0x1f80e1180e0380e,0x1f80e0986e0f81e,0x9980e0380e0380e,0x0626c1f00c07033,0x07014cb00c0700c,0x6700c0701c0700c,0x1f01c0f0fc0301c,0x070ec0301c130dc,0x0b01c0701c0700c,0x6b00c0701c0301c,0x19b8c0701c0701c,0x060313e0f806038,0x060380a67806038,0x0e1381e0381e1f8,0x7e0180e05806038,0x0e0586e0380e078,0x0e03806038ce018,0x0e0380e0180e018,0x7c0301c0cd26038,0x0c0701c03018a30,0x1c0700c07014db0,0x3c3f00c0719c030,0x0c0704c3707c070,0x1c0701c0701c6b0,0x1c030dc0700c070,0x301c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c270 : R 270 6 (readPacked [0x1560f80603819e0,0x80a6f8060380603,0x82e0180e0380603,0xa060181e0380603,0x8160380e0380e03,0x83e0381e1f80603,0x80e35806038261b,0x80e1f80e0380e03,0x07c0301c0ce6603,0x38c0301c03018af,0x00c0701c0301c05,0x1ac0301c0301c67,0x01c0b01c0701c07,0x0dc1f01c0f0fc03,0x01c071ac0301c13,0x01c070fc0701c07,0x7383e0180e0652b,0x0180e038060380a,0x0380e0380e03806,0x0381e1f80603876,0x35806038761b80e,0x707860380e0380e,0x6f11c3f16c4716c,0x731ac4716c6b11c,0x4711c270fc6b16c,0x731b5070fc2523c,0x1e038d6078d63c8,0xb6038d6078de3d8,0xce038d6078d6238,0x0e3587e038d63c8,0x16078d63580e058,0xb6038163d8ce038,0xc60780e038d61f8,0x0a8b80e3580a498,0x0e8180e0580a858,0x1c0701c07012a98,0x0c0300c0701c070,0x0c0701c07015070,0x3c2701c0701d030,0x2c0701c1f01c070,0xc0701c6b00c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c276 : R 276 6 (readPacked [0x87e2d88e2d8e903,0x8b63588e2f8ee23,0x87e2d8d2398d623,0x8b61292e2988e13,0x8b62c37288a361f,0x8be358de2f8d623,0x8d6358de378be37,0xa3e1f8a6178de17,0x1bc370b3998d290,0x49c0703c1705c37,0x07c0f0fc0719c35,0x01c6b1a52b01c0f,0x0dc0703c3f01c67,0x02c0701c0701c6b,0x04c3707c0f0fc07,0x4cc0701c0701c07,0x0380e0781922c05,0x0380a9780e0183e,0x0180e0180e03806,0x0380e0787e0380e,0x0380e0180e0586e,0x371cc370b3c180e,0x6a0fc371cc3708c,0x0f07c0f1ac0719c,0x071ac694dc0719c,0x3701c0f1ac0719c,0x0701c0719c071ac,0x3707c0f1cc070ec,0x0701c071ac0704c,0x7e1b859fec0701c,0x6e0581e0b82e1b8,0x0e338d45b86e398,0x0e3381e0f81e1f8,0x0e3380e358d29d8,0x0e3586e0381e1f8,0x0e1d80e0380e338,0x0e0986e0f81e1f8,0x0e0380e0380e358,0x18]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c282 : R 282 6 (readPacked [0x8461b84e1b8417c,0x8c63b8c61b8ee1b,0x83e398c60f8c60f,0x8f61b83e1b83e1b,0x8261186e398ce1b,0x86e1b83a9f86e0f,0x0dc74aa60f83e31,0x1bc1f07c0f1ac37,0x0dc0707c0707c37,0x07c0f1ec7b03c37,0x0dc0301c0707c1f,0x00c1f0dc070dcc3,0x0f86e1652b0dc03,0x1b88e0f83e0787e,0x038061183e0383e,0x078c63181e1b86e,0x3186e0383e0f83e,0x1b8061b83e1b86e,0x1f01c0703c0cb46,0x0301c6701c0700c,0x270dc1f01c0f0fc,0x0301c0701c0701c,0x0701c3701c0f1bc,0x0700c030dc0701c,0x0e0381e0655301c,0x260180e038060f8,0x0e0580e0380e018,0xd60380e078de018,0x0e0180e0380e038,0x0e038d603806018,0x1c0f03c1f052f98,0xdc0707c1d4fc0f0,0x1c1f03c0f03c0f0,0x7c0300c1f0dc1f0,0x1c6b01c1f0dc770,0x1c1f01c3f01c1f0,0xc1f01c3f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c288 : R 288 6 (readPacked [0x83e0380e0781904,0x81e038060380e01,0x80e038060383e03,0x80e1b80e0381e35,0x07c00aa60380e03,0x03c0700c0303c07,0x04c3b00c0300c03,0x00c0300c0300c0f,0x00c0f04c4712c03,0x00c0304c0300c23,0x1f8f6368c300c13,0x198f2a78f6338f2,0x3d81e3580e338d4,0x34ac6038ce078de,0x3789e038ce038d6,0x34afe3d80e078d6,0x3580e038ce038d6,0x3181aa380e1d80e,0x0380e3580abcaae,0x6180ab580e038d6,0x1705c7910c7b0b4,0x671e55301c6703c,0x6f1ec0f0fc0719c,0x6b1a56301c6703c,0x0f0fc1701c2301c,0x6701c6b02c7b01c,0x070ec0719c0701c,0x070f55b18c0d52c,0x0701c6b01c071ac,0x021d8c904c055bc,0xd609896338de32b,0x86058ce058d6278,0x12af872a187e058,0x1604aee05812b98,0x5c170dc3f0dc2ce,0x1c670dc3702c0f0,0x1c0703c1f03c170,0xfc0702c071ac696,0x1c071ac3701c0f0,0x3c6b01c3b01c070,0x1c071ac070dc1f0,0xc0701c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c294 : R 294 6 (readPacked [0x83e0783e078d140,0x80e078060780e0f,0x81e06b160780e07,0x81e0f81e0f82e03,0x806038060581e07,0x01c64a060780611,0x03c0301c0b01c1f,0x01c0700c0700c1f,0x05c0301c0563c07,0x02c0701c0701c0f,0x01c0308c0301c03,0x1f83e1788e2066b,0x0381e3580e1181e,0x0781e0b80e3386e,0x0381602b260381e,0x0380e0f80e0787e,0x0580e0f81e0380e,0x038260380e0380e,0x0f0fc1f07c2ca06,0x0307c1d11c1f07c,0x0f07c0f07c070dc,0x1f01c1f0759b03c,0x1f03c1f00c1f01c,0x3e366bb07c0f01c,0x1e3580e3383e378,0xe6078de0781e358,0xb6038d6038d60f8,0xd60f80e078d6378,0x1ac780e1d80e038,0x0ad380e0383e078,0x66038de0380e358,0x1c6707c6f07c6ce,0xbc0f03c6b03c3f0,0x7c7301c6b03c6b1,0xac1f01c0f0fc170,0xac071ac0b01c071,0x3c0d64c070ec071,0xac070fc0701c1f0,0x301c6f01c071]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c300 : R 300 6 (readPacked [0x80e3383e37839cc,0xfbe0781e3581e33,0x8de078de038ce34,0x81e1f82e078de07,0x80e038d63583e03,0x81e0380e3580e35,0x80e1f80e0383e07,0x826038de0380e35,0x1bc69f7c7112c70,0x1bc5b13c6f1b5b7,0x0fc6b1a5af1cc6b,0x6ac696859b1158b,0x0f8de0e6431b59d,0x3586e0381e398ce,0xcf80e0781e0780e,0x0b80e0580e378da,0x038de0583e0781e,0x1180e0580e0380e,0x0380e0383e0781e,0x0700c0f032a980e,0x0f01c0569c0700c,0x0301c0b01c0701c,0x4701c071bc0701c,0x0701c1f03c0703c,0x0701c6b01c0701c,0x06038060781904c,0x0e0780e02b56038,0x0e0380e0180e038,0x0e0f80e0381acb8,0xbc1caf60380e038,0x5c0f03c0f01c1f1,0x1c0707c0703c270,0x7c0703c6b19c2b0,0x1c071ac696cc070,0x1c0701c1f03c0f0,0xc0701c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c306 : R 306 6 (readPacked [0x8e63989e1b85a1c,0x8e61b8e6118961b,0x8e6318d6390161b,0x83e338c63583e1b,0x83e378c63b8dadd,0x83e3786e0f86e37,0x83e0b86e3d86e33,0x8261b83e2386e39,0x83e3186e1b8ee0f,0x0fc3f0dc110e60f,0x0ec230dc2f09c37,0x18c6b1cc371cc37,0x19c631ac1f0dc3f,0x19c631dc6d6ec1f,0x1bc3707c371bc1f,0x0ec371ec3719c1f,0x0dc1f11c371cc1f,0x18c370dc7707c13,0x0f82e0a6bb07c1f,0x1b81e0f85e07876,0x0f81e0f82e078d6,0x1781e04b9ae981e,0x0f83e0f81e0583e,0x0f85e078160781e,0x0786e0783e0782e,0x3cd760785e0781e,0x1f0bc370ec1f0fc,0x1703c3f0dc0f02c,0x631bc1f07c0f07c,0x1f03c1f0bc0f02c,0x0f0ec0f03c3707c,0x0f07c0f05c1f0bc,0x0f03c0f03c370bc,0x3e3586e0787168c,0x4e1b86e1a1161b8,0xc60f86e0386e078,0x3e3183aed83e078,0x6e0383e0f81e1b8,0x3e0183e07806118,0x3c1f070ac7861b8,0x7c0f03c1f18c630,0x3c1f03c3707c0f0,0x7c3709c1f18c1f0,0x303c0f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c312 : R 312 6 (readPacked [0x8c60787e318c1a4,0x8c60784e0383e0b,0x81e358c6318060f,0x8c60780e3187e31,0x8c3018f60181e07,0x80e06bce0783afd,0x86e3181e1b80631,0xeac1c2f068d2631,0x18c0d81c630fc0d,0x76c0f07c7703c3b,0x03c1f1bc0f08c1d,0x77c0f075e17ac1f,0x0fc1307c6f09c0d,0x03c0f18c3707c0f,0x1d83e0e50303c0f,0x1383e0f85e0181e,0x0786e0183e0781e,0x0781aef83e0780e,0x0f80e0f81e0f806,0x9583e0f81e07806,0x2f00c0f0ec370d2,0x1f0dc0f09c3707c,0x1f0dc3707c2f00c,0x3700c0f18c0f01c,0x1f0dc3718c1f07c,0x1e064130dc0f0dc,0x1e0780e0383e018,0x1e0f85e0181e1d8,0x1e0781e0183e078,0x1e0780e0181e038,0x7c1f00c1f072bd8,0x0c6700c0f01c0f0,0x3c0b18c1f03c1f0,0x7c0f07c1f0bc030,0x7c0707c617dc0f0,0x7c1d7fc0f03c030,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c318 : R 318 6 (readPacked [0x8d6078060781972,0x802f383e0380e07,0x81e0581e078c607,0x83e0781e0fa4601,0x81e0381af6be607,0x85e0781e0780e01,0x07c170538581e07,0x1ec0f07c6f1ec3b,0x03c1707c1703c6b,0x03c0b1ed5703c1f,0x1ec1f03c0b07c2f,0x0bc0f0ec0f03c1f,0x1ec0f07c0f0fc1f,0x03c6f03c0f3cc0f,0x0f82e0782e0a6bb,0x1b81e1b8ee1b876,0x0f81e0f82e0787e,0x1781e058c30b81e,0x0783e0f83e0783e,0x0783e2981e0b81e,0x0781e3381e1ac36,0x6b01c04e6607826,0x2701c7b0fc7b03c,0x0303c3b07c7b03c,0x3f1ec0f1ac7b1ec,0x0f03c7b03c071ec,0x7989c0300c6301c,0x0303c7b03c1f1ec,0x7b18c7b03c6318c,0xd60f8d6347331ec,0xf6078d63d87e078,0x3e3781e1d8de2b8,0x3e378d60f8e6078,0xf31183e078ce338,0x1e1d81e3781e0f8,0x3e0f81e1f83b0b8,0x1e3781e0781e3cc,0x0c0f19c07012a98,0xdc0f09c370dc770,0x1c1f0dc3700c1f0,0x0c3701c0f1ec0f0,0x061b00c1f07c030,0xc3703c0f07c370]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c324 : R 324 6 (readPacked [0x8d63d8060380972,0x82e0383e0b80e07,0x80e3d83e0f80e07,0x80e3d83e0383e0b,0x81e0781e0180607,0x81e0381e018ce01,0x07c3f0f37181e07,0x03c3b07c2f0dc0b,0x1ac1f05c0f1ac37,0x18c6f1bc0f07c0f,0x07c0f07c6f03c0b,0x03c3b03c0f07c1f,0x07c1f03c3f07c47,0xe0c0f03c0f03c37,0x118de0f87e07811,0x5d86e0783e1783e,0x0783e0b81e358dc,0x3d8de36c560783e,0x3983e3783e3981e,0x078160781e3783e,0x0f83e0787e0f8de,0x0781b1781e0786e,0x1f0fc0f05c24cd6,0x370dc370bc1f08c,0x1f03c1f05c0f0fc,0x6f03c0b18c6f03c,0x0f07c1f07c0f07c,0x1f07c3f03c2703c,0x0f03c0f03c3719c,0xee1b8e6398b1aec,0xee0f8de1b8e6318,0x3e378c60f8de318,0x6e3983e3786e398,0xa61b8f63b86e0f8,0xee0f88e1b8e60f8,0xc61b86e0f88e1b8,0x3c1f0e2bd83e0f8,0x1c370dc1f0dc3f0,0x0c370dc0308c1f0,0xcc3718c1f03c370,0xdc1f07c0f18c1d8,0x1c1f03c3f03c1f0,0x30dc1f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c330 : R 330 6 (readPacked [0x8c63b83e1f879cc,0x8e63181e3583e1f,0x8e6078763783e37,0x81e0f8de078ce0f,0x81e3783e3d8ee0f,0x83e3781e1d81e37,0x88e3186e0f81e1f,0xf560781e078ee07,0x09c631ac630fc3c,0x35c6318c6b08c63,0x1bc631cc631ac77,0x1ec6f1ec631dc63,0x1e6571d65b1ec37,0x0dc631bc798fc63,0x1dc3718c3714c63,0x8dc631dc3714c63,0x6b8e62d8b104c79,0x378ee37996398ee,0x1cc96398de38c56,0x1988b2f8e6298e3,0x04d7636c8e3ac83,0x6b00c0303c0701c,0x798fc7b01c071ec,0x7703c7b1bc031ec,0x7b02c370dc7b18c,0x7b07c7b0dc7300c,0x0f00c7b1e64f07c,0x1f18c7b1ec7b18c,0x060780e0380968c,0x6e06c8e0380e018,0x060781e1ac5e00c,0x160f83e0f81e078,0x3e0786e398060f8,0xc60f86e8183e1b8,0xdc1f09c24be6318,0x7c6f03c3703c1f0,0xac1f1ec7707c0f0,0x3c1f03c1307c6f1,0x7c0f0dc6f1d6530,0x3c3707c1f03c3f0,0x303d0303c0f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c336 : R 336 6 (readPacked [0x86e1d83e0b829a4,0x86e2987b2f81e0f,0x83e0787e0f87e07,0x81e0f84e0783e31,0x81e0786e0f83e81,0x88e078460f88e39,0x88e0786e2381e0f,0x19c1f1bc6cd7607,0x03c6b0dc0f0dc73,0x9ac0f07c0f07c17,0x07c6f1cc7b1bc6d,0x03c1f07c6f07c0f,0x0fc1f11c0f02c0f,0x03c0f0dc1f07c0f,0x38cd136c0f1bc0f,0x3861eaba8e39aae,0x1f83e30ee88996e,0x3188e0f81e3181e,0x0f81e1383e0783e,0xd181e2381e30ce6,0x7953c7b4ac79982,0x1726c78c4c7b55c,0x0718c1701c07001,0x6302c631868718c,0x3718c61a3c0f00c,0x6318c630dc0f00c,0xb63da463ccc922c,0x363c62e3daae3c8,0xc34380e038008d9,0xc60780631816318,0xc6318c61b81e018,0x5c3576c358c1f58,0xdc3720c6351c375,0x7c3703c1f07c372,0x1c3707c0f07c0f0,0x303c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c342 : R 342 6 (readPacked [0x636aba4690c6882,0x86e06d7e0202654,0x55c798e2d181e1b,0x85c78c8c7b55c7b,0x01c631811f2dc78,0x0dc6318c4718c63,0x1868703c370dc63,0xaac630dc6303c63,0x3cc7918c0da8c61,0x3c64e3da8e3da96,0x038c09196e3daae,0x30d0e078c6078c6,0x318c61b8c6078c6,0x570d6408760786e,0xe8c7c830dd470dd,0x7307c1f0d0530dc,0x3703c1f0dc0f076,0x0da8c3703c0f09c,0x8e0faae0ec8918c,0x2e0f96e0e656aba,0x560781e0380e0e0,0x3e2381e0781e02d,0x4e1ad460f81e078,0xdd571dd571d648a,0xdc5049cb486cfb1,0xdc530dc3f0dc530,0x7c6307c61a2c630,0x4c1f0dc1f0bc370,0x6a5abc371]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c348 : R 348 6 (readPacked [0xaa63da463cc9986,0x9363c65e3daae3c,0x806318060f81097,0x8c6038c60b80e03,0x81e0181e1b8c623,0x81e0181e318c629,0x4020981e0783e1b,0x24c3549c3748c37,0x02c3726c34ccc7b,0x0dc0701c0300c1f,0x07c0f00c0f00c0f,0x0380e0180186c0f,0x1acee00d3606d3e,0x04d6e1b81e1b81e,0x0f83e1b8ee0183e,0x0783e3783e1ad26,0x0781e018c60f86e,0x0d83e0f83e0f83e,0x3f07c6b0dc3b193,0x6f55c630ec1f18c,0x371bc1f19c631dc,0x7b0dc1f1bc3707c,0x470dc6f07c470dc,0x370dc7707c3707c,0x6e1057b07c1f18c,0xc60f8c60f86e398,0x3e318ee37aa60f8,0x6e0f8de1b83e1b8,0x8e1b83e0b86e3d8,0x6e1b8ee2386e0f8,0xc6509b60f83e318,0xcc7f1dd431cd371,0xdc0f0dc0c4ccab1,0x4c1f03c1f11c0f0,0x3c2707c0f07c631,0xc0f03c3707c1f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c354 : R 354 6 (readPacked [0xa363da463cca94a,0x9563c43e3c66e3d,0x86e3186e318c09b,0x81e1b86e318c61b,0x86e3186e2380631,0x401b981e1ad7e1b,0x1fc3724c1f48c1f,0x0dc1c4ec1c80c1f,0x00c0f0dc0700c0f,0x0fa00d2c0f07c07,0x0e6763d9260fa46,0x0781e0f9560e3fe,0x0780e1b806078c6,0x7748c75962a781e,0x3f2a2233dc7755c,0x3714c370dc530d1,0x6318c1f1868f18c,0x1f0bc3707c3714c,0xb9b0c3714c1f0dc,0x571dd571bcc8966,0x3850cb71bc831bd,0x3f03c3f01c0f01c,0x0f01c0701c0f01c,0x0701c0709c3707c,0xa6ab88b2e50301c,0x8eaa28e7788e418,0x1e1380e0f80e118,0x1e0780e0786e178,0x4e0384e0380e0f8,0x180e1380e0f8]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c360 : R 360 6 (readPacked [0x9260ea7e0fa00be,0xa460e2960f8fe1b,0x81e0180e0f81e0f,0x0fc730e1a581e07,0x1bc670ec570ec3f,0x11c270ec6719c23,0x1a6cb0ec230ec23,0x2388e2b83e1670b,0x1b86e3986e1d83e,0x0783e0b81e1f86e,0x07816318de0783e,0x0f83e0f81e0f8de,0x1383e238760781e,0x1b8ce0f83e1f81e,0x38d760781e0781e,0x3703c3b0dc7303c,0x1f03c1f05c0f1ac,0x0b18c6f1b6cf03c,0x1f1bc0f07c6f03c,0x1703c0f07c1f1bc,0x1f03c3f07c4703c,0x0f03c0f03c3707c,0x760f8de0f85a08c,0x1e1b8e633896078,0x2e33896078d61b8,0xdb6b81e0f81e0f8,0x1e0f8de398f6378,0x3e3983e3783e398,0xa6078160781e378,0x6e0f83e0787e0ed,0xc60781b6d81e078,0xa33d17d3f5561c3,0x3c0703c019c0573,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c366 : R 366 6 (readPacked [0xaae3daae3cc412c,0x96e3c44e3c8c63d,0x8c63180e1b8c0a9,0x806318c63188e01,0x86e1b86e018c601,0x03c1d9dc34aa607,0x07c0f07c0e14c37,0x0bc0f046e1b9c0f,0x02c0f03c3707c1f,0x03c1f03c1707c0f,0x03c2f0bc0f03c37,0x338f6918f3124b3,0x4d8f1158f68d8f2,0x318c63186e002ae,0x01806318c60386e,0x1b86e1b806318c6,0x1f1bc370e2d183e,0x1f0fc0f1ac3703c,0x671ec6f1bc1f03c,0x0f03c1f07c0f19c,0x0f0fc1f1bc0e2ac,0x0f03c0f0dc1f07c,0xee1b871c2c0f1bc,0x2e1ad26078761b8,0x2e0782e0f82e078,0x1e058c37781e0f8,0x3e1781e0583e178,0x1e0b81e0783e0f8,0x3e1781e0b83e178,0x1e0781e0786e078,0x0c0701c1f002e58,0x0c0f0bc03006f30,0x8c0300c0b006ff0,0x2c0302c01c0c030,0x0c0300c0f01c030,0x2c0302c0302c030,0x300c0b0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c372 : R 372 6 (readPacked [0x8760b82b3d870d2,0xdf61185e058737b,0x8761185e0b81604,0x0b3ad8160581605,0x0ec1f0bc2f0ac1f,0x05c3703c371dc37,0x03c1f03c1f05c0f,0x07c2f03c0b18707,0x03c0f07c1f07c0f,0x14c0f05c1f0bc27,0x19c0f0dcbf03c1f,0x0452b03c1303c0f,0x358f69f8f6ab8f3,0x302b65b8f1a18f2,0x318c3438060380e,0x0181e018c6118c6,0x1b81e018c631806,0x571e60c9ae318c6,0x2f1e46f1ed571ed,0x6309c6057cb71e2,0x61a2c0318c6301c,0x0318c0300c6318c,0x109ff0b18c370dc,0x571e4731ed231e6,0x0058c9b1e2331ed,0x2718c6318c61a3c,0x0300c6318c0718c,0x630dc3700c6318c,0x7b52c7b55259c3c,0x78d1c791dc7b4fc,0x0301c07181672dc,0x0f00c6318c61a1c,0x3703c0303c6300c,0xc6318c]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c378 : R 378 6 (readPacked [0xa060fa460f9e0dc,0x9b60e6960fa7e3d,0x8063180e038c60f,0x8260780e0181e01,0x55d4707d57075dc,0x07cb70734f0759b,0x01c0f00c0701783,0x00c0f03c01c5c1f,0xabaaaf025b03c07,0x0180e5a469a88f6,0x06e2e078060786e,0x551fd4b525e43c6,0x1703c0301cb7553,0xc6ab8c2f445f037,0x767d8c2438c6ab8,0x0e1b84e1b8c65a4,0x061b86e0186e1b8,0x3e1b83e00e361b8,0xaa44ab690bd8a0e,0x060381e01931ada,0x61ae2e0780e078]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c384 : R 384 6 (readPacked [0xabe0fa560ebe122,0x9360e6be0fa22aa,0x82e0380e078060f,0x81e00e2e0f80e0f,0x81e0780e0181b93,0x0dc3700c0f0e281,0x0dc1f11c0303c0b,0x01c630dc1f11c0f,0x00c6303d5303c0f,0x03c1f00c1f07c37,0x0780140c3718c63,0x0783e2380607816,0x06e460380e0f81e,0x1d83e0785e0781e,0x0781e0f81e0181e,0x0781e038060783e,0x8f0dd370d5f4786,0x9b0dc7f18d3f0d4,0x070dc1f07c030dc,0x030dc1f07c0303c,0x0e0381e0043b03c,0x3e0b80e0782e078,0x061b81e0f81e038,0x1e0781e0783e078,0x460781e0780e018,0xfc0703c6b03c00b,0x5c0f07c0f01c1f0,0xfc0703c3f03c633,0x3c6307c0f01c1f0,0x3c0f03c0f03c030,0x3c0f03c0f01c030,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c390 : R 390 6 (readPacked [0x6c68892690bf096,0x8061b806039311e,0x7f1e183e0f81e07,0x24c3740c3748c35,0x00c3726c371fc63,0x18c0f00c1f03c1f,0x21c0f00c0303c0b,0x3092e31a4630c01,0x31931219ee31aae,0x1b84e1b86e1b806,0x9386e0186e1b80e,0x54e561b83e0186b,0x1b81e0f8de1b871,0x0f81e0f87e078d6,0x3781c4f8c66baae,0x0783e0f83e0783e,0x1b83e0787e0981e,0x046e60781e0781e,0x570349b18d57036,0x3703cb703c8303d,0x0700c0701c0301c,0xc2ea41301c070dc,0xc24f8c69f8c6ab8,0x0e1b8c65a6ce418,0x1e0186e1b806038,0x6e0f81e00e761b8,0x18]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c396 : R 396 6 (readPacked [0xaaa51a4690b988b,0x81e0380e03931b5,0x83ae848ba180e31,0x83a53aae9f83eab,0x80bd783e5b839b7,0x83e0783e2380603,0x80606e7e0181e01,0x03c38c860780e07,0x03c371cc670dc67,0x07c3b03c6b07c3f,0x19c1f03c631bc6f,0x03c1f07c1f1bc0f,0x03c3b07c0f0fc0f,0x03c0f0dc1f07757,0xab8deaa50303c0f,0x5d8d6418d29b8d6,0x2380e0380e1c2d6,0x018061d81e0181e,0x0181e038061d806,0x5d8060180601806,0x631ac070fc63143,0x3b1869700c619bc,0xf5b7c0300c3b00c,0x01f0c03007ef0e7,0x370076300c031bc,0x2300c2300c2318c,0x0300c1300c030ec,0xd60380e327ab00c,0x1e37806038d6038,0x06338061d8ce2b8,0xcbfd81e37806338,0x761180611806338,0xce32ede01826018,0x7e018060780e018,0xe60180600ece018,0x6018d600e]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c402 : R 402 6 (readPacked [0xb763baae37aa95e,0x870b796e3790636,0x88e038761b87603,0x81e318a60780e07,0x81e038460387e03,0x80e0380e0386e0f,0x67d5b51c6f562a9,0x0e1745cc6cfbc6d,0xe8c0f11c0701c07,0x0079703c0700c01,0x03c0700c030ec03,0x0ec0300c3f00c03,0x02b4603a8eabaa9,0x020b6039d6026ee,0x01806018033981e,0x0180600e7603806,0x0f552458060187e,0x04dec0569c0751c,0x0f00c0412c073ac,0x030fc0300c0300c,0x0300c0303c0700c,0x1eaa37300c030ec,0x09bf80ad580ea38,0x1e018080d80e5b8,0x1e0180601806018,0x5c6f5526d806018,0x2c6891c696bc6b5,0x1c070ec070e17f2,0x0c0300c3b03c470,0x0c0300c0f01c0f0,0x30079300c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c408 : R 408 6 (readPacked [0xb0e35a8e37aa95e,0x870c396e3590634,0x8760788e0380e03,0x8061d81e0180601,0x81e038061d80601,0x806018060180601,0x58c6b55d57552e5,0x1118b2dc68e0c69,0x1868718c0705c63,0x00c1300c3b18c03,0xc5c3700c3b00c3b,0x00c0300c030ec01,0xabaaeaa48b007a3,0x5b8d1258d2b38d6,0x3180e1f8c62231e,0x8d86e3180630d16,0x01806018061d803,0x571bd54b4600f4e,0xb71ac831a53b1ad,0x4701c0701c3864c,0x0300c3b00c3b03c,0x3b00c0300c3b03c,0x0300c0303c0700c,0xdeaa5a300c0300c,0xd1c38d2958d6ab8,0x0e0380e1c32e5b8,0x06018061d81e238,0x760180601876078,0x06018060780e018,0x51cd8061f806018,0x2c054bc0755c0f5,0x0c0407c072dc04e,0x0c0300c0300c0f0,0x300c0303c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c414 : R 414 6 (readPacked [0x95e3daae3daa972,0x96e3c71e3c8563c,0x80e1d8c6038c0cd,0x8c630eee018c631,0x8463183e3181e01,0x8063186e0380631,0x55c0f5526d8c603,0x20c0d08c0d2cc63,0x03c0300c0f2dc0f,0x00c3703c0301c3b,0x01c0301c3701c03,0xaa48b01c0700c03,0x0f8c25b8c6ab8c6,0x1b8c65a726418c2,0x1b86e038761b80e,0x03803c186e1b806,0x08f56038061b83e,0x070169b01c0f01c,0x0300869b8c0300c,0x01f2c030078700c,0x0318c3b00c0300c,0x0300c1300c0219c,0x0319c0300c6700c,0x0300c0300c3b00c,0x0300c0300c0300c,0xde0180e038c9a4c,0x76038d6038d6078,0x1e0180633806338,0x4601806338cc3b8,0x061d876018ce018,0x06018060181e038,0xd601803d98061d8,0xed4b1ed489b6018,0xe3971ed571e4bb1,0x1c6301c6067caf1,0x8c631877700c630,0x8c3701c0301c0f1,0xc6301c031]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c420 : R 420 6 (readPacked [0x97e31aae07aa936,0x966079060682e06,0x80e1d81e0180607,0x80e018061b81e01,0x8060180e0180e1b,0x55c7b5523180e03,0x3ec04fcc0530c07,0x18c0703c0468c07,0x00c0300c030dc37,0x00c03007a318c03,0x03a963da90f0c03,0x039f6027ee03a16,0x018c60381e0234e,0x01803d18c601806,0x5703d5464601806,0xab013fb01d0b01d,0x0303c0301c83011,0x0300c030fc0303c,0x7a6387eab8deaa5,0x0e1d87e758de418,0x1e0381e23806038,0x061f80601806118,0x06018060181e038,0x1c062f399806018,0x36e700c0da7c030,0xf78f00c03007c70,0xb6f700c6700789d,0x0c3b007c3036f1b,0x079b19d5700c230,0x0c0300c0303c070,0xac6b00c6b007cf0,0xc031]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c426 : R 426 6 (readPacked [0x99603aae07aa922,0x35e024fe0390602,0x806018060780602,0x806018060181e03,0x806018060180601,0x33c0755c0f55245,0x2dc049ec04e6c05,0x00c0301c0f00c07,0x00c0300c0f00c03,0x00c0300c0300c3b,0x6980eab81eaa553,0xd98093580e4180a,0x0181e0780601808,0x0181e0380600f26,0x018061180601806,0x958060180607806,0x0535c0755c7b552,0x073ac0498c073ec,0x0300c6318c0703c,0x030dc0700c01e5c,0x0300c0300c2300c,0x1ea646300c0300c,0x0e4180a6d80ea78,0x0601808db808fd8,0x060780e01806078,0x1e0180601806018,0x5c0f55295806018,0xac04e7c0537c075,0x0c0f00c0417c073,0x0c0300c0301c030,0xec0300c0303c070,0x0c0308c0300c030,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c432 : R 432 6 (readPacked [0x9c603aae07aa940,0x09e039d60274602,0x806018060780602,0x8060780e0180601,0x806018061d80601,0x55d547860180611,0x013ab014eb01d57,0xa8c0f0100301cb7,0xd2c0300c0300c01,0xaa50300c030ec01,0x3780a7780eabaae,0x07808dd80e7d809,0x118061b83b5380e,0xd2e160180601806,0x0180600e3e01803,0x0755d5755295806,0x072dc0493c053cc,0x01aac0703c0408c,0x01cfc0300c0300c,0x030ec0300c0308c,0xeb00c0308c0300c,0x0a7b80eabaaeaa3,0x080380e5b809298,0x06018035780e078,0x061d803a7806018,0xec3f1ac5c6e6018,0x9c571bc671b6cf0,0x8c3f19d5712c3b1,0xa7db0ec230ec21c,0x31]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c438 : R 438 6 (readPacked [0x8063188e31849e0,0x8061d8061d8c359,0x8ae018160387e31,0x8061d806018761d,0x8060980432dd601,0x86e01803f980601,0x816018061d82631,0x806018160184601,0x1e5c71ed20cd601,0x1e3b31ed571e4fb,0x18c6301c0871c9b,0x18c2301c0718c07,0x08c631877701c03,0x01c0718c0f00c63,0x18c6301c1f00c37,0xe0b9637a517cc63,0xe59563676e37a22,0x0782e038c603870,0x0181e038c3bb80e,0x1180e1380e078c4,0xff80e3180e0780e,0x0c9b60387e0380b,0x0300c1d9fc0307c,0x7b00c0300c0300c,0x0300c0204c03007,0x0300c1300c0300c,0x0300c2f00c0300c,0x16018060780922c,0x060183e0180600f,0x060edf601806018,0x060180601806018,0x0601806018de018,0xdc0307677032bd8,0x0c030085f01c0f0,0xfc0300785df78f0,0x0c0300c0302c1db,0x0c0300c0b07c0f0,0x0c6f1bc0300c030,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c444 : R 444 6 (readPacked [0x8060f8de078d172,0x876018ce0381e1b,0x806018ce33aae01,0x81601806338160f,0x8ce0115e0f81e01,0x806018060180601,0x6cc733124580637,0x26c68eec6b47c69,0x01c0f07c4707ccf,0x00c0307c0300c03,0x00c0300c0307c0f,0x0183e004db00c03,0x0186e01803cd806,0x018060180601026,0x018ce0186b81806,0x018060180601806,0x08dc60180601806,0x0307c471168300c,0x0f00c6700c3b0dc,0x0300c1300c6701c,0x0302c1f00c01e7c,0x0300c0300c0319c,0x0300c6704c1f03c,0x1700c0300c0302c,0x0ab78f69252b00c,0x09ff80ead80a7f8,0x0e0780631808e78,0x0600f4601806018,0x060180601806118,0xa60180601806018,0x5d2f1a5734bd2ca,0x8c0705cdb053bf0,0xec0301c1701c131,0x0c030ec0f00c030,0x0c0f01c0302c030,0x300c0b00c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c450 : R 450 6 (readPacked [0xa2ab4aee37a614a,0x80e0a3a60a8060b,0xf460180e0b80e31,0x806018760780e00,0x8060780e0181601,0x4a2598060580601,0xf0c0744c055ec0f,0x01c0410c0739c04,0x00c0300c0300c03,0x00c0b00c0f01c03,0x54c0300c0b00c03,0x35aae34afe95a51,0x478c0eb936344ae,0x1d8060387e318c3,0x01876018c601806,0x1d806018039386e,0x04b460105601806,0x3700c0300c1f03c,0x0300c0300c021bc,0x0308c030dc3b00c,0x6700c0300c6700c,0x0307c0300c0300c,0xfb00c0300c0300c,0x0e8180e6186e602,0x0831809e380e718,0x06018060183e038,0x15330dd246e6018,0x140701c9701d070,0xfc0303c0f011db0,0x0c0300c0300c030,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c456 : R 456 6 (readPacked [0x803eb81e0183922,0x80601806a980601,0x806018060180601,0x806018161b80601,0x80601806018ce01,0x00c0db1c0307335,0x0dc03007eb00c03,0x00c030081b00c03,0x19c0300c370ec03,0x11c0300c2300c03,0x00c0300c0300c03,0x00c0300c0300c03,0x0181b658060e43b,0x0180601aa601806,0x018060180601806,0x338060186e01806,0x00d260180601806,0x3b03c4701c270dc,0x0301c0700c3b00c,0x0304c030ec030ec,0x0b00c0b00c0f00c,0x0300c3b00c6700c,0x0300c1303c0705c,0x3300c1700c0300c,0x1e378060586e007,0x0e03806338061d8,0x66018ce018ce018,0x1e018ce01826338,0x06338ce018ce018,0x060780e01806338,0x060187601816018,0x023180635806018,0x4c0300c01f6c0f0,0x0c0300c0300c030,0x0c0300c0300c030,0x084700c0303c030,0xc0300c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c462 : R 462 6 (readPacked [0x85e3ca063da4190,0x9363c79e3da363c,0x81e3180e058c0ef,0x8c6038c63187e01,0x80e018063184603,0x81e038063184607,0x826318c60f8061b,0x0141b01d030dd20,0x01c9b013d301c93,0x00c0300c0f01c1f,0x00c0300c0300c03,0x8383e9a41300c03,0x4d809eb80e9b80a,0x01806078081780e,0x0183e0180601806,0xf58060180601876,0x0f48c7b40c0f481,0x0f34c0cf6c0f3cc,0x61ffc0f18c0700c,0x0301c0300c0701c,0x0e0383e006bb01c,0x460b88600f66018,0xce018760382e038,0x060181601816018,0x060181601806078,0x0e1380605806058,0x060181601806078,0x1c04b4601816018,0x1c0700c0335c030,0x0c0300c0300c030,0x0c0300c0300c030,0x0c3b00c0303c030,0x0c0b00c030ec030,0x300c030ec030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c468 : R 468 6 (readPacked [0x8060380e0f80190,0x80e0b806338cbef,0x806018ce3381e37,0x806338060184607,0x81e038061d87601,0x806058060180601,0xc86018d6018061f,0x1ac0703c0707c04,0x01c3b03c2705c7b,0x03c0f03c0707c73,0x01c3f0fc0701c6b,0x01c1f01c0f01c3b,0x0fc2716c0702c07,0x3269301c6b01c07,0x0381e038d63180e,0x3587e318d63b9ae,0x0780e318d63b81e,0x0580e038d60786e,0x0780e1d80e3580e,0x0580e3b80e3186e,0x6d80e0380e1f80e,0x0303c0f00c03002,0x0300c0215c0300c,0x0300c0300c0f0ec,0x0319c0300c0b00c,0x0300c0300c0300c,0x0a858f6904b300c,0x0e7b80a0580e8d8,0x6e0180e1b808f18,0x0601806018061b8,0x060180601816078,0x0c1f481a5806018,0xfc0503c0724c074,0x3c0303c0479c071,0x0c0300c0f00c030,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c474 : R 474 6 (readPacked [0x8060380e0f809b8,0x81e0585e01803dd,0x806018160101e01,0x81e0585e1580605,0x806058063380611,0x8060181e0380605,0x816018060580601,0x00c0cb460181601,0x08c0300c0300c1f,0x00c0319c0300c1f,0x12c0303c0300c03,0x02c0300c2300c02,0x00c0300c0300c03,0x0648b00c0218c03,0x11806018060f806,0x01806018ce0183e,0x018060781601806,0x01806018060109e,0x00d760180431806,0x01efc0301c0707c,0x0204c0303c2f00c,0x2b00c0b00c0302c,0x6700c2303c0b0bc,0x0700c0b00c0b00c,0x0b00c0300c0303c,0x0302c0b00c0b00c,0x2603a060fa4136c,0xd6024e6038fe039,0x060f8060181e023,0x06018060780e018,0x3e0180601846018,0x3c7b482f9806018,0x9c073dc0746c054,0x0c0718c0739c049,0x0c0300c5318c030,0x0c0300c0f01c030,0x0c0308c0300c230,0xc0300c0300c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c480 : R 480 6 (readPacked [0x9be03a060f918aa,0x06603936027be03,0x8060f8060181e02,0x3fc0743c0f4826d,0x11c0739c04f8c07,0x00c0300c0300c04,0x00c0302c0303c07,0x02c0300c0302c03,0x02d6e0070b00c03,0x01803e58060382e,0x018060187607816,0x06e260180605816,0x018060504413806,0x0780e0181605856,0x058060580601806,0x018160181601816,0x0301c0707c00b46,0x0303c0b00c01f3c,0x0303c0700c0300c,0x0302c0b00c0300c,0x0210c0303c2f00c,0x0b02c2b00c0302c,0x0a89a469052b00c,0x0e7b8093b80eab8,0x3e0180b5d808f78,0x0611806018061b8,0x060180414e1e018,0x560180600e56018,0x1d570151748d20a,0x103701c9b0125b0,0x0c0300c03016bf0,0x0c01d0c0300c030,0x0c0300c2300c030,0xc0300c230]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c486 : R 486 6 (readPacked [0xaae02a3691a412c,0x01603936024be03,0x8060180602d8602,0x803a98060180601,0x80611806018061d,0x0fc6b1cc386e601,0x1bc670ec5715c3b,0xcbc3f0ec6719c23,0x1a87b0ec230ec21,0x1187e358e61c373,0x118de338762b8ae,0x10e661f876338ce,0xa58d43f87611876,0x5708c3f0fc730e1,0x6719c231bc670ec,0x230ec2311c270ec,0x0e3270b1a8870ec,0xd6078d63380e0f8,0xe40380e1d8c6358,0x762b80e3583e358,0x1e0781e0380e358,0x0e3580e3380e038,0x0e0f81e0780e1d8,0x0e0311e03876038,0x9c1f01c64b46038,0x1c631ac6b03c6b1,0x3c0f01c1f1ac720,0xac0719c0701c0f0,0x7c0f03c070ec071,0x189301c3b01c070,0x301c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c492 : R 492 6 (readPacked [0x8d60380e0f80186,0x81e3780e3580635,0x806338063584625,0x8de018061d80633,0x806358063780607,0x806018060780e01,0x003498061f87e01,0x19c6701c0f07c6f,0x19c0308c1f00c03,0x00c6700c3b00c03,0x19c0319c6707c6f,0x0ec1f03c030ec03,0x1bc0300c0300c03,0x54c031bc030ec03,0x338ce0780e0f809,0x01806078ce33806,0x018ce0184601806,0x0780e01876018ce,0x018060180601806,0x00eb60113601876,0x6719c071ac071ec,0x0300c3b03c0300c,0x0319c0319c3b00c,0x660bc0308c0f1bc,0x3b15c0319c0319c,0x0300c0f01c0319c,0x031ac0300c6700c,0x017cc0228c030ec,0xce3380e3580e3d8,0x060187607806018,0xde018ce018ce1d8,0x0e018ce3305e078,0x063380601806078,0x4e01876018d6018,0xfc6b1cc38696011,0x8c6f19c3b15c570,0x87370fc3b19c670,0xc6a2cc3b08c3b0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c498 : R 498 6 (readPacked [0x80e1d83e23809ae,0x87e0386e1f87e07,0x8260380e0781e07,0x80e0383e0781e1f,0x8cc1d80e1180e03,0x8762b80e1d83e1f,0x8d44b80e1d80e1f,0x01c1f002a980e1f,0x03c0300cd755c07,0x03c0700c0300c03,0x0fc3f00c0300c03,0x08c0dd1c030ec03,0x0ec030ec0319c03,0x34b7e3baa90ec03,0xf996e3590635aae,0x018760180e318a0,0x018061b83e01806,0x598060180601846,0x6b55c696dc73552,0x1f111f72dc68f9c,0x0f0ec030ec0301c,0x0307c0f00c0301c,0x030ec0300c0300c,0x4e02a3e31aa8fac,0x6e0390603aae028,0x06018060f86e039,0x061b806018061b8,0x8c1f551f5806018,0xdc04fac0755c054,0x0c0f00c040ec072,0xec0307c0f00c030,0x300c0300c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe Layer4.safe c0) (chunkSafe Layer4.safe c6)) (appendSafe (chunkSafe Layer4.safe c12) (appendSafe (chunkSafe Layer4.safe c18) (chunkSafe Layer4.safe c24)))) (appendSafe (appendSafe (chunkSafe Layer4.safe c30) (chunkSafe Layer4.safe c36)) (appendSafe (chunkSafe Layer4.safe c42) (appendSafe (chunkSafe Layer4.safe c48) (chunkSafe Layer4.safe c54))))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer4.safe c60) (chunkSafe Layer4.safe c66)) (appendSafe (chunkSafe Layer4.safe c72) (appendSafe (chunkSafe Layer4.safe c78) (chunkSafe Layer4.safe c84)))) (appendSafe (appendSafe (chunkSafe Layer4.safe c90) (appendSafe (chunkSafe Layer4.safe c96) (chunkSafe Layer4.safe c102))) (appendSafe (chunkSafe Layer4.safe c108) (appendSafe (chunkSafe Layer4.safe c114) (chunkSafe Layer4.safe c120)))))) (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe Layer4.safe c126) (chunkSafe Layer4.safe c132)) (appendSafe (chunkSafe Layer4.safe c138) (appendSafe (chunkSafe Layer4.safe c144) (chunkSafe Layer4.safe c150)))) (appendSafe (appendSafe (chunkSafe Layer4.safe c156) (chunkSafe Layer4.safe c162)) (appendSafe (chunkSafe Layer4.safe c168) (appendSafe (chunkSafe Layer4.safe c174) (chunkSafe Layer4.safe c180))))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer4.safe c186) (chunkSafe Layer4.safe c192)) (appendSafe (chunkSafe Layer4.safe c198) (appendSafe (chunkSafe Layer4.safe c204) (chunkSafe Layer4.safe c210)))) (appendSafe (appendSafe (chunkSafe Layer4.safe c216) (appendSafe (chunkSafe Layer4.safe c222) (chunkSafe Layer4.safe c228))) (appendSafe (chunkSafe Layer4.safe c234) (appendSafe (chunkSafe Layer4.safe c240) (chunkSafe Layer4.safe c246))))))) (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe Layer4.safe c252) (chunkSafe Layer4.safe c258)) (appendSafe (chunkSafe Layer4.safe c264) (appendSafe (chunkSafe Layer4.safe c270) (chunkSafe Layer4.safe c276)))) (appendSafe (appendSafe (chunkSafe Layer4.safe c282) (chunkSafe Layer4.safe c288)) (appendSafe (chunkSafe Layer4.safe c294) (appendSafe (chunkSafe Layer4.safe c300) (chunkSafe Layer4.safe c306))))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer4.safe c312) (chunkSafe Layer4.safe c318)) (appendSafe (chunkSafe Layer4.safe c324) (appendSafe (chunkSafe Layer4.safe c330) (chunkSafe Layer4.safe c336)))) (appendSafe (appendSafe (chunkSafe Layer4.safe c342) (appendSafe (chunkSafe Layer4.safe c348) (chunkSafe Layer4.safe c354))) (appendSafe (chunkSafe Layer4.safe c360) (appendSafe (chunkSafe Layer4.safe c366) (chunkSafe Layer4.safe c372)))))) (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe Layer4.safe c378) (chunkSafe Layer4.safe c384)) (appendSafe (chunkSafe Layer4.safe c390) (appendSafe (chunkSafe Layer4.safe c396) (chunkSafe Layer4.safe c402)))) (appendSafe (appendSafe (chunkSafe Layer4.safe c408) (chunkSafe Layer4.safe c414)) (appendSafe (chunkSafe Layer4.safe c420) (appendSafe (chunkSafe Layer4.safe c426) (chunkSafe Layer4.safe c432))))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer4.safe c438) (chunkSafe Layer4.safe c444)) (appendSafe (chunkSafe Layer4.safe c450) (appendSafe (chunkSafe Layer4.safe c456) (chunkSafe Layer4.safe c462)))) (appendSafe (appendSafe (chunkSafe Layer4.safe c468) (appendSafe (chunkSafe Layer4.safe c474) (chunkSafe Layer4.safe c480))) (appendSafe (chunkSafe Layer4.safe c486) (appendSafe (chunkSafe Layer4.safe c492) (chunkSafe Layer4.safe c498))))))))
end Layer3
end Step130505Sens.B9
namespace Step130505Sens.B9
open Step130505Sens Step130505Sens.SixInputPrefix Step130505Sens.SixInputCompact Step130505Sens.MorningSuffix
namespace Layer2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book2 page2 page3 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0x93e160062b9299a,0x8f0038961790811,0x04e1785e178a60b,0x82e0aeee6601006,0x8660b8280a0562b,0x036178ae1782e29,0x82e678660b82e0a,0xc8c0f05c1f0b439,0x02c3b01c0f05c05,0x01c0f03c0f05c07,0x01c0b0578f01013,0x01c0701c0707c07,0x07c0f01c0b05c87,0x05c1701c0701c07,0x05c1f15c0705c07,0x05c0705c0407c07,0x3f9462b929c2c07,0x319863b8ee4f946,0x178fe298ee23946,0x518c63b9463b8fe,0x2b85e3f8a65b8f6,0x2d88e3b96e5b886,0xa98f6218ae17886,0x2985e178ee218ee,0x6f1dc3b15c54215,0x3b15c6c1cc3b15c,0x2f07c171b04307c,0x2f0ec8b07c7f0ec,0x172b04707c3b07c,0x5707c2f0ec2f07c,0x3b0ec3b15c1f0ec,0x1f0bc570cc1f07c,0x3b15c9b37c1f15c,0x1f22c6f37c1f15c,0x1f15c1f15c1f2fc,0x962b948379399ac,0x16298fe3c098298,0xb8300ee45858459,0xae178ae4385bb40,0x663e0f8320f62a0,0xa82d85e1985e298,0x5e178fe240d6178,0x5c1f15c3b154ed8,0xdc7c23c3b15c3b1,0xbc0f05c6f03c0f1,0x7c1f1fc0f1dc1f0,0x3c1703c7f03c1f0,0x7c5703c2f07c2f0,0x3c0f03c0f0ec0f0,0x7c5703c431fc470,0x5c8703c7f0ec9b0,0x3c1703c1703c7f0,0x303c5703c570]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 6 (readPacked [0x8ae0f85e1d8aa8a,0x85e078ee1d8ae1d,0x81e0f8ae079860f,0x85e0782e1633637,0x83e0f85e0782e0f,0x85e438184d81e0f,0x81e078760781e0b,0x81e0b85e6f81e07,0x81e218764d83e13,0x81e1781e1381e6f,0x81e1784e2f81e17,0x29c6f30c896a655,0x14c6f30c6f31c57,0x300b960c6c13040,0x1bc7710c6f31c6f,0x0e16b2bcc72bcc7,0x2bc3b2bc3b2bc2f,0x30c395ecac2a0a4,0x0ec6c28c3b05c6f,0x1b0b71bc382fc6f,0x2cc8f0ec2f0fd13,0x0e0c30fd171bc8b,0x2cce30ec3f1bcdf,0x2bcb31bc731b0b3,0xeac330ec3f0ecdf,0x2b85e438762b8aa,0x2b8a82b8762b876,0x3b8762b8de61876,0x5d8de0f870518de,0x17838b7876ab83e,0x681ae0f8760f876,0x1d8ae0f85e2ab78,0x0f8761d83e0b84e,0x2d83e0b8ae8983e,0x17846198762b87e,0x6f83e1f8764d83e,0x2b83e6f83e118de,0xed83e2b8462d83e,0x3b15c3b15c57254,0x6d81c3b15c5416c,0x3b22c1f1dc3b15c,0x3b22c1f1fc6f07c,0x3b07c3b0bc1f1fc,0x5707c2f2b0df07c,0x1f0ec5707c170ec,0x3307c1f0ec3b0ec,0xdf07c5707c2f15c,0x5707cbf07c8b1bc,0xa8429db07c5707c,0x762b8de618762b8,0xd86583e0b8de0f8,0x760f8764583e3f8,0xc60f8761783e178,0x3e1d8ae0f85e561,0x761d8ae0f82e1d8,0x5e118660f83e1d8,0xae4d9be1d9360f8,0x46379be0f87e1d8,0x460f8ae0f97e0f8,0xb05f2bcc5b360f8,0xbc5301c731d6db2,0xbc8b12c5303c770,0x3c7701c7303c2f2,0xcc7727cac2ac070,0xec0f1dc7f28c071,0x1c771dc0f1fcac3,0x4c0703d57016870,0x1c27011871d1943,0xdc0444c043ac070,0x4caf37c6f1cc071,0xdc0b1ec0705c771,0x1c0702c0702c071,0xdc0b1ec0710c0b1,0xc043dc0737c071]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 6 (readPacked [0xc80220c071af1c9,0x8f87833e3f9463a,0x15e3b8fe518ee4f,0x2104daf082d4852,0x1de218e8862386a,0xa306f9e08ba3072,0x8f62188e3b8f621,0xaf8801f88d9e63b,0xe44dfe1c0ce1d97,0x60796e1790e02dc,0xe039661c1460f89,0xe039663780e0796,0xe022ee0783e0796,0x8741c87780e0384,0xe5f80b7426b7780,0xe039fe0b8760381,0x61d9be0f8460380,0x60591e0382e89a2,0x603816038160391,0xe039be038160381,0xd55406022661025,0xc731dc9f1b06b1b,0xc731bc8b1bc4b01,0xc0703c771fca301,0xc0f1dc071cc6c2c,0xc071dc071dc0f0e,0xd570171701c7701,0xc8b0118f1bc0703,0x15301c0701c0701,0xc431d1571bcdf0e,0xcdf01c0b01c0b01,0x8de60aa30114f01,0x81e3b8f8478d839,0x18e0382e3617603,0x8ee038e6378ee44,0x80e3b80e0787607,0x80e3b8e89180e3b,0x8de0381e6180b93,0x8089f80e2180e03,0x8de6f8761f80e03,0x80e5b80e2181623,0x80e3b80e3b96e3d,0x80e1f80e6f80e05,0x1cc1f12c1f125b5,0x1bc7710c0f1dc07,0x1f09301c7305c47,0x03c7701c7303c77,0x01c7701c0f03c27,0x01c171dc5301c17,0x07c0f03c4b01c27,0x01c1701c1701c07,0x07c8b03c1301c07,0x02c4701cb301c0b,0x01c172dc8701c43,0x01c4b01c0b01c13,0x4583e16c0b01c13,0x178765f83e17858,0x078ee1d81e1383e,0x0783e1784e0f8fe,0x0782e1790e561f6,0x0782e0f85e1612e,0x0782e1d85892256,0x0f83e0f81e0f85e,0x0785e0782e0781e,0x0f8ae0782e09836,0x078261d96607846,0x0782e0983607966,0x0785e0785e179be,0x607826]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c18 : R 18 6 (readPacked [0x8e60e0ee0f972b2,0x8e61d80e078ee03,0x8ee0781e078ee03,0x80e398ee4f80e3b,0x80e0b81e3b85e29,0x81e5d80baf83867,0x80e0380e0383e03,0x81e09808b980e0b,0x80e0580e0583e6f,0x8160d80e0580e05,0x80e3b8163d80e0b,0x0833580e0980e6f,0x04c3f04c570fc57,0x3d0ff04c2304c2f,0x16c130cc1721cdc,0x06c2323c2311c23,0x17c1721c1306c13,0x4bc2308c5b04c27,0x16a5304c105ec20,0x1780e5f83e1783e,0x0b80e058760381e,0x022060381e0781e,0x0785e038160aeee,0x03916038860f8ae,0x038160382e0382e,0x2b80e0782e1792e,0x0382e022660383e,0x1183e2b81e0980e,0x0b80e09808a780e,0x5180e0b828bf80e,0x05c9c1f0bc1f0b5,0x0702c3b01c0f0bc,0x0701c0f03c0f05c,0x0703c170bc87011,0x170113701c1f15c,0x5714c0705c0701c,0x044ec0710c1f05c,0x0f0bc0705c0705c,0x0737c070bc1f15c,0x1737c0705c0705c,0x170cc0705c0705c,0x5e0f85abcc0705c,0x1e0785e0397e0f8,0x1e0782e038161d8,0x0e058088580e078,0x0e0f82e1381e0b8,0x160b8f60380e038,0x2e0782e1613e038,0x2e0382e02286038,0x460f8ae07826038,0x1603826039be038,0x36038260382e038,0x2e0a3060382e058,0xe07b0ecbd726038,0xfc0703c4301c3f0,0x7c0f10c070fc382,0x176f01c4301c0f0,0xfc170ec0703cbf0,0x0c8f01c071dc073,0x3c430bc5301c231,0x1c170ec5701c170,0x7c2301c431d1670,0x1c0b01c0b0ecdf0,0x1cdf01c0b01c0b0,0x1c1702c1b01c230,0x301c431018b0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c24 : R 24 6 (readPacked [0x9660e0fe0f97334,0x8f05b80e0796e03,0x81e0782e038160b,0xf16022260381e17,0x80e0782e038160a,0x82e0b80e038ee0f,0xaae038160b8f603,0x1b60382e0782e17,0x828a22960382e0e,0x8160f9be0782603,0xa1e038160381603,0x2f60382e0382e05,0x82e058360382e08,0x6860382e0a32603,0x07c2f07c2f0bc51,0x30c0f07c2f0ec8b,0x05c1f12c0f10c38,0x05c6c45c0f07c0f,0x07c2f03c1f0bc0f,0x15c3303c0f07c1f,0x0e15303c2307c2f,0x03c2f03c7f03c13,0x07c2f1508303c13,0x0ec2c5615f03c43,0x03c2f05c5303c17,0x03c2f05c5303c17,0x2d83e1783e16a7b,0x0381e2180e1f886,0x0781e2180e1f876,0x0382e038860381e,0x0380e0f80e0785e,0x0f8ae078460380e,0x03886038863a2ae,0x038460385e03816,0x03886078863f946,0x0b8a60382e0f8ae,0x0b8a60382e03886,0x2f07c2d3b603886,0x0703c2f0172b07c,0x0f03c1701c0b0ec,0x15e3c0446c0703c,0x1f01c0f05c0702c,0x0f0bc0701c0701c,0x0737c070bc1f15c,0x145fc0705c0705c,0x0f05c2f25c0705c,0x0705c1f15c0705c,0x0705c0705c0458c,0xc61790e5f929d6c,0x6e1790e5b93e438,0x2e5d82e3d908d19,0x560d96ebd96e179,0x6e5b8f65f82e0b8,0x2eab82e438360b9,0x6e3a34e3f85e438,0x2e9582e0ba4e0b9,0x8c7f14cc3253858,0x8cc06cc771dc9f2,0xfc7f28c7711ca31,0x5ca31dca31dc7f2,0x0c8710cc32dcb75,0x0c2b1dcb728cb74,0xdc406dc8b1fca31,0x32f1bb1dc431]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c30 : R 30 6 (readPacked [0x8961790e5b93986,0x85e178a60b8f661,0x8f641968ef96e17,0x96e2b90e0b9060b,0x8a60b8a60b82e5b,0x828f185e2b85e17,0x1550182e4b82e0b,0x2ec6f30c1f0bc6f,0x03c0f2dcb328c1f,0x07cbb03c171bcc3,0x07c3b07cbb03cb7,0x2dcbb1ec0f2ec0f,0x2ec6f31c0f2ec0f,0x2ec0f2ccb87bc0f,0x2ec0f05c0f2ec0f,0x0ec1c7ac0f22c1f,0x7cc0f03c0f03c6f,0x1790a8ac0f30c0c,0x1d8ae0f85e1d8ae,0x0f9760796e0f85e,0x3781e0e3d606446,0x0782e0f85e0782e,0xfd81e0f83e0f85e,0x1781e0b85989818,0xff81e678764d81e,0x1981e1781e17818,0x078760f81e0b846,0x2d81e1781e0781e,0x3b5535d81e17846,0x1f27c2f14c57252,0x171e203121e7552,0x0c89c2f0bc2f14c,0x0705c1755234822,0x148c2108522b152,0x1486c2f15c2f05c,0x3305c330523705c,0x5e438de6197ad8c,0xde618de618de618,0xde61986ab8de618,0x8e1d97e3796e218,0x766585e1d976659,0x912197923876658,0x891f8760b986439,0xde63876598de5f9,0xde638765f966678,0x76458de59991278,0xde5f876178d9018,0xd92587637876458,0x766187129996578,0x6c8f26c8f2331d8,0x1c7b31cbf26c972,0x0cbf31c8b3023f3,0x0c5730c332f2e33,0x62071525496cbf3,0x5c6726c8f1530b2,0x2632225f15c9b1]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c36 : R 36 6 (readPacked [0x8a61d8ae2b92abc,0x8ae1d8ae1d8ae17,0x96e37aae0ec161d,0xc263783e1d97e0f,0x85e0f9761d9160e,0x4d13783e1d83e1d,0x87e4783e0b8a97a,0x8764d83e118762b,0x8393b8713987667,0x8762b83e1783e11,0x83e3783e0f85e13,0xb860f8ae0f8ae0f,0x09c8303cb732cc5,0x03c772eca301cb3,0x03c2f32cbf12c87,0x03cb701c732dc9f,0x2ccb5a2cc890c07,0x2ec0f1dcbb28c07,0x01cb72dc0f2eccb,0x2d2fb3225701cb3,0x01c2702c2b01cb7,0x01cb72d28301c0b,0x02c7b01cb72d29f,0x0320b01d5701cb7,0x01cb701c149acaf,0x01cb701c7701c07,0xbc78301d2b0128f,0x5196b23970ef97e,0x52dae5d9718b976,0x2396e5daf65b939,0x4d9792d96e69979,0x4596e3d96e3d969,0x078febd969424f9,0x3b969484de3e3f1,0x15976685295196e,0xb727c0f2dc3b2f5,0x3b2fc1f12c072cc,0x0f2dcb355c072cc,0x0f2dc072cc6f01c,0x0709c072dc0f07c,0xb701cb72d28701c,0xb72d2b70ecc301c,0x7f01cb701cb701c,0x170ec1f0321301c,0x0701c0701cb701c,0x6b01cbf012b301c,0x065b8f63d976606,0xde5b8f66047e5f9,0x7e5d96e6396e5c3,0x6e5b8565a5d65d9,0x2e45969404f9459,0x195661939910fe4,0x365b8ee5b8ee5b9,0xd733031e31bd556,0x3cb72ed5701cb32,0x1c731bcbf1bc4b0,0xcc6c92c0703cb70,0xdc0f0ec0f1dc072,0x1cb701c072dc072,0xd2ff1b25f01ccf0,0x1cb72cc8f01cb72,0x1cb701cb701c0b0,0x321b01d5701c0b0,0x1c070bc171bc3b0,0xc0733c04b0c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c42 : R 42 6 (readPacked [0x9460796e0f9729e,0x82e3780e0796e59,0x8ee039660f97e03,0x9695380e0781e07,0x96e4980e5b80e5b,0x83e5f80e5b80e13,0x80e5b80e5b8163d,0x80e5b80e5b96955,0x8191180e3b80e05,0x80e0b80e0383e07,0x8096980e0380967,0x05c1f1f60580e5d,0x01c0f2dc071cc0f,0x14c0702c171eccb,0x10c2f21c0f05c2f,0x2dc072dc0f0bc0f,0x05c2f14c0702c07,0x2dc0703c2f03c0f,0x02c1c98c0704c07,0x05c14c1c072dc07,0xb6c0705c0b06c07,0x02c0702c0705c14,0x01c1f03c0f05c07,0x01c1701c1705c07,0x5b83e5cacb01c17,0x0381e5b80e3981e,0x0781e3b80e59876,0x5b93e0396e5b81e,0x0796e1790e038e6,0x039660f97e0382e,0x0396e038160f97e,0x05836038160396e,0x0396e5a5ce0382e,0x0f81e0644e038ee,0x0382e0380e0380e,0x03976025de0396e,0x8f03cb70ecbd4a6,0x0703cb701c3f2dc,0x0f10c072cc3b2fc,0xb701cb701c0f07c,0xb72d2b70ecc301c,0x5701c0b01cb701c,0x5701c1703cb72ed,0xb72d2d701c170ec,0x1f0322b01c7f01c,0x0301c0701c070ec,0xf301c1701cbf013,0x1e1783e16b43012,0x760381e3b80e1f8,0x1e0781e2180e398,0xae03826038ee038,0xee038ee038160f8,0x5e0382e03816038,0x0e1782e0f81e078,0x0e1780e1780e038,0x5e4380e1182e158,0x3e2b80e3b81e3b8,0x0e3b8296f80e0b8,0x2e4380e0582e0d8,0x5c1f0b4ed80e3b8,0x1c0f55c05cdc0f0,0x3c0f05c0702c3b0,0x1c170129701c0f0,0x12b30130307c570,0x5c8701c1701c170,0x7c0f03c1701c0b0,0x5c9701c0701c070,0x3c170b22f01c170,0x1c1707c5701c170,0x1c1701c1701cb70,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c48 : R 48 6 (readPacked [0x9765b93e17979b8,0x85e2982e4249e5b,0x9694f96e1792e5d,0x4ce0b906178a61b,0x9095c57e0b8365e,0x4ee3f8591982e5b,0x8a60a5b60b96e3a,0x0bc54be60b99e0b,0x0bc1494c487c2d3,0x2528ca82ef0bc2f,0x0bc570bc2c8dc17,0x0b23733c17052c3,0x05c1b1527b05c4f,0x05c1b05c50b22c7,0x4f8ae4b8ae4a6e3,0x3d98625986ab976,0x5d85e1785e2982e,0x0b85e4b9518c63e,0x959799197e2b956,0x17859178b60b829,0x4b82e0a64e178ae,0xbf2533582e0a65e,0x771dc9f28c7f28c,0xbb1dc9f287c730c,0x7b1dca328c771fc,0x432fcb71fca32dc,0xa310c2b1dcb72dc,0x431dc40ccc7f1fc,0x3e4670b2e3371dc,0x3e619463b91e3b9,0x563f8a63b93e50f,0x46506a63b8fe5f9,0x7e3f9465b8f63b9,0xee5b96e21926619,0x9e458fe51886ab8,0xae3b8863ba66206,0xfca32fc94d765e6,0x8cc31dc4323c931,0xec7f14c7727ca1e,0xdca3283631dc7f2,0xdc8710c932fcb71,0x8c430ac772dca32,0x0c771035f1fc7f2,0xcb8d9c771]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c54 : R 54 6 (readPacked [0x9466192e518c1ae,0x6de3b8862d8be3f,0x9463b93e50f4e60,0x8ee518ee3f97e3f,0x9865f8fe5196eab,0x6e6458ee5b96e21,0x8ee218ee3d8862e,0x30cc32553d979bb,0x30c7f28c6f30c6f,0x5fc6f1dcc328c6f,0x2fc6f30caf31cc1,0x2fcaf0ecaf1fc3b,0x2fcaf31cbce0c3b,0x30c3b2dc6f30c3b,0x30c3b2fc6f0ec6f,0x30c3b26c6f32c6f,0x22c6f31c3b22c6f,0x1bcc70ec8b1bc3b,0x466930ec3b2bc6f,0x6194e6191e6191e,0x5fa6661aae62726,0x5faae6397e6389e,0x5f9869997e3d986,0x606de4d981c3986,0x4472e6393e45a7e,0xdd979c798e4c6fe,0x7f28c6f30cc3555,0x6f30c6f15c6f2fc,0xb34cc6f1dcc328c,0x6f30c6f0fc6f30c,0x6f30ccb2ecc171c,0xcb0ec6f1fcc906c,0xc8e6cbce7c3b2cc,0xb72dc6f2fc3b2fc,0xcb1bcb30ecbf0ec,0x3b1bcc30ec2f1bc,0x6f0ec8b1bcc30e4,0xcb2bc6f4cc3b08c,0x8eaab6b0ecc30ec,0xde458fe518de2b9,0x7e518d9a78de2b8,0xde638e64f8de3b8,0x6b138d9bf8de1f8,0x5e638deab95b0a7,0x769995e1d8de3f9,0x76ab959d4749d78,0xde61872198d9af8,0xde99871dd8de1d8,0xd9b9876178d9d98,0x661d8461d916218,0xf61d876578de37a,0xfc8f1bcc31fca14,0x038b1bcc31bc770,0xbcbb3063b1bcc33,0xecbf2bc3b1bcc32,0xf3c70ecb32bc770,0xbcbf0ecbf2bcc72,0xbcc30ecb71bc3b1,0xbccb1bcb30ecbf1,0xec8b1bcc30ec2f1,0x8c6cf0c3b1dc6f0,0xecaf1bc6f31c3b0,0xc3b0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c60 : R 60 6 (readPacked [0xf8e3f9465faf1a4,0x8fe5d9563b93e50,0x96ebd979c18ee51,0x96e5197e5b8fe51,0x8b65a796219263b,0x881d38fe3f94621,0x79e3b946218be3b,0x28c7f28cc4fe65c,0x31ca723c631dc9f,0x1dc9f28d0b1fc4f,0x1fca7313df1fca7,0x1439b2dc7f28cb7,0xfcc7711cb512ca1,0x26c7f10c7728cb4,0x17c7728c430a3ab,0x3e3d4f6c7728c43,0x94685a66526a1e2,0x949b07ce527a22b,0x8be507da02739f5,0x806507f9d67f653,0xc0f2dc6f2f53df0,0xc6f30c072ccb755,0xc6f30c072cc6f30,0xc0f2dc072ccb5bc,0xc071dc072dc0f0e,0xc072dcb4f2c072c,0xc0f2dc2f21c072c,0xc072dc1721c6f01,0xc0f2dc071cc0701,0xc072dc050fc6f0e,0xc0701c072dc071d,0x87616c3301cc301,0x846418765f97e55,0x97bd58765f8765f,0x97e5b8765f95e5b,0x98e5c7be0f96657,0x9460f82e5f90e57,0x8263b88e1d97e3f,0x9761d97e608160f,0x9761d83e1d9760f,0x96e1d9961d9660f,0x97e0f82e0f97e0f,0x83e098760f8fe1d,0x83e3b95e3787663,0x0b62d83e0f83a0f,0x2fc0708c0f2fc3b,0x2fc072dcbdecc3b,0xf8c072cc0f07c0f,0x2ecb755c04f5cb8,0x2fc0f2ec7f28c07,0x2ec4324c3b30c1f,0x2dc072ccb727c07,0x2ecbf57c071dc07,0x0ecc301c0f2ec07,0x01cb330d3b01cbb,0x2fc0705c0701423,0x4cc0704c3b07c0f,0x014272fc0701c07,0x3]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c66 : R 66 6 (readPacked [0x96e0796e1d97a9e,0x9665af6e1d97e03,0x96e0783e0796e03,0x90e0396e5a7ce03,0x9261d80e0796e3f,0x80e0396e0396e21,0xa661d9860396e03,0x8ee0396e0396e5b,0x83e0796e038e603,0x80e0396e038ee1d,0x80e3b80e5f80e03,0x2fc3b0b5b580e5f,0xeec3b2fc3b08c3b,0x07c0f2dc072ccb5,0x2dcb4fac072cc0f,0x2dc0f2dc072cc07,0x01cb301cb70ecb7,0x01c0b2dc7b01c07,0x10c2b03cb71fca3,0x01cb72d40f01c0b,0x01c1701c7701cb7,0x01c130ec1f03cbf,0x01c0701c0701d33,0x5cc830142f01c77,0xc380e5981e5b996,0x5b80e5996bdf991,0x03966079766581e,0x039660396e5a7e6,0x6580e0796e3f946,0x039660396e3b946,0x0596e3d80e5b8ee,0x5b81e5b8fe5180e,0x0588615991d180e,0x3980e5b96a0980e,0x3a7665781e5b80e,0x0396e0380e5b80e,0x1b80e3b80a1180e,0x3b0bc8b1467d80a,0x88e5c3b08c3b22c,0x6f1dc89f2c3b22c,0x731bc1f1fc3b22c,0x7f1bc9b1f3fb07c,0x3b22c1f0ec7f07c,0x3b2bc3b1cc1f1fc,0x8b10c3b22c1f05c,0x3b0ed3307c130ec,0x171dc4707c1f1bc,0x4f0ec8b1fca307c,0x8b2d41707c1310c,0x8b1dca307c770ec,0x8b2f42b07c771bc,0x19ab87616b6b07c,0x83e7871c780e118,0x1e0f81eab80ba68,0x09ec79a0180e998,0x7603819b380eab8,0x0e0380e9980a278,0x760f819bb80e0b8,0x0e0380e9980e098,0x163b88e0284e5f8,0xee066f63f946038,0x16218561c77e038,0xee03a665ba66038,0x0638c86038ee038,0x03931dca31fca33,0xdca3283f71fcbf3,0x0cb71fca32d7b71,0xdcb72dd3310c933,0xdc8b1fca310c5b1,0xdc431dca310c5ce,0x32f4431]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c72 : R 72 6 (readPacked [0x8864989649979a4,0x9265b9262597625,0x8865b9465f96e25,0x91e138562592653,0x9265088e138565f,0x849dd8fe2584e21,0xa66138565c89e21,0x31ca731c94d1e13,0x3146b1dc7f28ca7,0x1fcc71fca31dc9f,0xdacb755c7728c77,0x2dcb71046d1ecb8,0x1c47f1fca320c77,0x1dc431dc4121c45,0x2fc3b2f4751d483,0x55c3b2fc1f2ec3b,0x2cc6f01c0f2dcb3,0x2dc0f07c0f2dc07,0x2d4ab01c072dc07,0x03cb72ec8701cb7,0x01c072dcb70ec07,0x07c0d27c071cc07,0x01c072dc052fc3b,0x01cbf01c0701c07,0xfb979ad97e4a6e3,0x5aea66196e5daa8,0x5b96e5d9765d8a6,0x5d9464396a5895a,0x5b96a638f65f96e,0x4c9463b88e5b96e,0x5b8ee5b8ea538fa,0x54164399725c986,0x3b15c1f1fc3b15c,0x6f07c3b22c1f12c,0x1f1fc3b22c1f1fc,0xdf07c3b07c3b22c,0x2f0ec5707c2f2b4,0x3b0ec1f0ec5707c,0x5726c5f07c1f0ec,0x6f07c1f0bc2f0ec,0x919ac1f07c1f07c,0xaeab8fe4f8a8400,0x16298fe509b6258,0x52709ca79916179,0xee2b85e2b92e178,0xae4b8be3e9f2749,0xde178ae178a6198,0x185e178fe249]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c78 : R 78 6 (readPacked [0x9764f8ae43909ae,0x973ab98625986ab,0xa165d97e1797e29,0x8f6418ae4b92282,0x9765d97e5f8ae17,0x85e298aa8185e23,0x85a898fa8785e2b,0x30cc32849d85e4b,0x2ec6f30cc324c6f,0x1bcc32bcc71bcbb,0x2bc3b2bcc70ecbf,0x2fcaf31cbd48c3b,0x30c3b2fc6f30c3b,0x1bc3b2fc6f0ec6f,0x1bcc30ec9b1bccb,0x0ec8b1bcc70ec8b,0x2bc6f1bcc70ec6f,0x61946507330ec3b,0x6193e479864b926,0x5f9862998bad986,0x62a5a94a665f98e,0x6197e60a365f8f6,0x2f9829b9865ea7e,0x93912a19828f936,0x9d98e4d98e99912,0xbf55cbd5139997a,0xbc8fcbf49cc34cc,0x0f1dc3b030a337c,0x4b03c1f03c1f05c,0x7f07c0f2bc7f1f5,0x0f02c0f03c1f07c,0x1f07c0f10c1f12c,0x0f1fc0f03c0f0ec,0xae369b636a49c2c,0x9e579ae366fe37a,0x3e1d85e379be379,0x76018460f876258,0xde0f81e1d8061d8,0x3e078de0eaae1d8,0x1e038460f8760f8,0xa3e98760f80e0f8,0x0cc75ecbf5ecbd4,0xd0a73ccbf34cbce,0xbc0f1dc6f10c0f1,0xfc0f1cc0f0fc7f1,0x7caf26c1f03c1f1,0x3c4303c7f03c7f0,0xec1f03c4307c9b0,0x3c0f26c0f12c6f0,0xc0f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c84 : R 84 6 (readPacked [0xaae63aae62a5a44,0x9c921a5663af663,0x8de37936458a055,0x8ee3f8de378ee11,0x936378fe3793637,0x95e1d95e3f95e37,0xac63795ac5932cb,0x8ae37876378fe56,0x8ae379361d8de1d,0xa5656ab6379361d,0x5ed6f5ed7948530,0x1f6482bcf091cd3,0x52c7f26c7d66c9b,0x2255d5bc8b1fc89,0x595571259f26c4b,0x63a61e0c7d5ac99,0x639ae628d663aae,0x45888599c12599e,0x1d936118761d8e6,0x378de0f8de0f876,0x1d83e1d83e37936,0x1f876578760eb26,0x1d83ad18760f82e,0x350960f83e37876,0x7b3238732d57325,0xdf321a33224f32d,0xaf05c0700c002dc,0x0b2bcad58caf01c,0xaf1bc9b03c032bc,0x5300c1f02c3b0ec,0x7307caf07caf2b5,0xaf1bc0f00caf2b5,0x71ccc1f1bcaf2bc,0xae1c71e1daae1ca,0x0e1d9be1c4a6ab9,0xd60380e018061c0,0x1e0183e04ab606a,0x3e0f81e07806078,0x763f8060f8160f8,0x72bb83e1d83e078,0xf53cdc6378de0f8,0xfccf30cd72fd572,0xec0c2fce72f1b32,0x3c1f1fc0f0ec0f0,0x3c1307caf26c1f0,0xec7f2658703c1f0,0x7c1f03c4307c0f0,0x358f03c0f03c3b0,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c90 : R 90 6 (readPacked [0xa464472e44a81e0,0xaa861a2e4599e4d,0xb3e078760787e45,0x83e2181e1d8ae20,0x81e0f8de0f81e21,0x83e0eb460783e13,0x896078460781e1d,0x896078762581e0f,0x2fd572f51509607,0x2fccf2fcd730d33,0x0ec8b03c3c33cdf,0x05c0f1dc3b03c3f,0x1fc0f07c0f1dc1f,0x07c7f03c0b1bc7f,0x03c0f07c1f07c0f,0x03c4307c4b03c17,0x03c0f03c3b07c1f,0x65aae64a0a30c0f,0x65af66473665aae,0x56e70699be644ae,0x0784e0383e0b95e,0x5783e3f8060f95e,0x0f8865795b4795e,0x0181e0795e0780e,0x0783e5795ae1806,0x078de378060795e,0x08ff65795e3795e,0x9f5ed6b2fd7b2f5,0x7835cf32f25b2f3,0xaf03c7707c432b6,0x1f1fc8952c0f0fc,0x0f1cc7307c8b03c,0x0f1fc0f07cad6ec,0x0f10c1f1fc0dafc,0x0f03c0f2b5b707c,0xae36a19b8c0f1fc,0xae37a66368de37a,0x7e379be364be659,0x4e1d83e258061ce,0x761d8060f876078,0x060795e0780e578,0x061ce360f83e018,0xb61d81e0783e1d8,0x2d3307d5707510e,0x726307d2707d573,0x3c1703c0307cdf0,0x3c1701c1f05c070,0x37472bc1f07c070,0x0c032bc1f01c070,0x0c0f02c0f03c0f0,0xc0f03c0f01c0f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c96 : R 96 6 (readPacked [0xa665faae5e9fa1c,0x9be5e4ce5fa81d1,0x81e56aa6078786d,0x82e0f82e078ee57,0x81656bce0783e07,0x83e078160f85e07,0x81e2181e0783e57,0x81e0f81e2183e17,0x8fe0781af581e57,0x2bd572b4e104607,0x2bd7b2b3ab2bd57,0x03c432bcdc9accf,0x03c2701c1f05c6f,0x26c6f1bc0307c6f,0x03c0707c431bc6f,0x88c6f00c0f03c6f,0x035f703c1d86c6d,0x1bc3b1bc0f0ec03,0xb5af6bc9ba7275b,0x784de68749d7af6,0x1583e218db401be,0x0f9360787e3781b,0x3f81b5783aab81e,0x0ebe2fd83e0783e,0x078860981af781e,0x0781e0781e37876,0xa70ed570e4e8d26,0x730ecd71bd330e4,0x0303c0b0ecdf0e2,0x0f03c2707c1f12c,0x0f01c0f07c0307c,0x1f00c0f035ef07c,0x1f03c0f00c1f03c,0xdeab8da766bb07c,0x5e6b8de998da398,0x1e058de6f8de679,0x1e138760f896018,0x760181e1f83e1d8,0x1e3781e038de1d8,0x3e1d83e0f876018,0x74f0b461d81e1d8,0x7cd70ed3307d570,0x7cdf07ccf073330,0x3c0f01c0703c030,0x3c1f12c0303c0b0,0x3c0f03c0307c0f0,0x303c0f01c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c102 : R 102 6 (readPacked [0x7761daae1c9e9c2,0x36e1d99e379ae1c,0x83e0f8061d9be1c,0x8060f8460780e1d,0x81e058de0f81e0f,0x83e0783e0f85e01,0x81e0183e36c1e07,0x3e3ad83e0ec3e07,0x503b34cc1f55c1d,0x37c1c69c1c9dc1f,0x07c1701c0f00c1f,0x1bc0f005f707c07,0x0bc0303c0b03c0f,0x80c0f07c0f03c1f,0x03c0f01c03035fd,0x6a82303c0f0bc0f,0x6b9869f8aeab8aa,0x1f8ae6f8ae67916,0x1d81e058764581e,0x0f81e0f82e0782e,0x1781e058de3f83e,0x078760f83e0783e,0x0b83e1781e0b81e,0x078761781e0f81e,0x553441181e0781e,0x57353bf4cc5755c,0x0f0fc5737c549ed,0x0f1dc3b03c1f1fc,0x3703c1f03c1f05c,0x0b07c2f03c098c6,0x0f03c1f07c1f03c,0x0f05c1f0bc0f02c,0x0f03c0f0ec0f07c,0xf65daf1f4c0f0bc,0xfe5a7965a95e5ba,0x0e038e0739e65a4,0x063981e3f80e3b8,0x1e3f806398061f8,0x26018063981e018,0x060181e03806398,0x061f80639803618,0x36018ee01806398,0xd4b32dd632ed611,0xacdf2d2832dd7b2,0x3c7f01c0701c703,0xdc0300c731cc470,0x0c731cc071dc071,0xcc7303c0300c730,0x0c7300c7300c031,0x0c0300c0303c070,0xdc0300c7300c3f0,0xc031]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c108 : R 108 6 (readPacked [0x96ebdadebdaf14a,0xfa8779e14251254,0xcce3ea963b8ee3a,0x8e32f8fe398e638,0xcae38ca2f788639,0x5e44d8eb26cb638,0x5ecb8f4cc75ecbb,0x1c0f33ccbb34cbb,0x1f59b01c731bc77,0x1d64b01c3f03c77,0x03c7701c7301c77,0x01c7701c0f2bc9b,0x01c3f01c7701c73,0x01c071bc3b0362b,0x01c070167f01c43,0xeb80eab996aa8eb,0x958098d80ebd809,0x0780e058087b80e,0x018060380e5780e,0x0980600efe37876,0x018e60180601806,0xb195e018061f806,0x018063b80601803,0x018060180600d36,0x550e60180601806,0x7b013db01d5755d,0x0b01cdf0128f01d,0x5b01c0f01c0b010,0x01e5c0300c07015,0x0300c0300c0300c,0x0300c0300c0300c,0x030fc0300c098cc,0x3f00c031cc0300c,0xfb00c030fc0300c,0x71ef98ebd976bc7,0xf67597669976bd9,0x0e398de3980e381,0xeb2580e1f81e3f8,0x5e4d81e0380e3b8,0x0e3980e3b80e079,0x760780e1f80e3b8,0x260387e0380e378,0xed78fa60380e02d,0xe31f2e3e35ed7b2,0x1c70400ff2ecd32,0x1c7703c7f00c070,0x0c3f006b703c7f0,0xfc0300c7300c230,0x3c0300c01a5c0f1,0x0c0f01c031dc759,0x069f1dc0300c030,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c114 : R 114 6 (readPacked [0x7d65baf65daf1ea,0x9e65baf65b9a65a,0x8fe0380e038e085,0x8063981e398e607,0x806398063980601,0x8e331806118061f,0x8060181e0380639,0x8061f8060180601,0x5ed7b5e47580355,0x71cb4a6cb4fbcb7,0x1dcaf1f10f3ccb4,0x00c732b55f00c07,0x08c031cc3f2b5bb,0x1cc031cc7197c03,0x99c0308cad76c03,0x005f31bc031cc71,0x006cf00c0300c73,0x006b3006c700697,0xf996eb9ae6b884b,0x7996ebd9694f969,0x0180e0b95e3e226,0x018e65780656ac6,0x018e60187e01826,0x0184656bce018e6,0xfb8de018e638cce,0x018060180639802,0x00d760187e00d36,0xfb26d7b1fd79186,0x7845d1b1fcd31f3,0x9f01c3b01c3f1fd,0x0f10c0703c43125,0x0710c0703c6f15c,0x070ec1f03c4304c,0x5b01c4301c0701c,0x6f01c230ec430fc,0xa301c3f01c431c6,0xf6bc78301c431d6,0x2669881ff886bda,0x76178801b8868c5,0x6e01872b3806038,0x03298060180610b,0x06018461f8760f8,0x3e21806018061f8,0x061f80611873178,0xe3d58063b803638,0x83cd00d7b5ed7b5,0x70100311b3c294a,0x0c0d5ac0301c05f,0x6c0300c01b3c0f0,0x0c0300c0f01c019,0x0c3f0069f1dc030,0x0c3f006c7036370,0x06771c67300c230,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c120 : R 120 6 (readPacked [0x80e51af6bdaf135,0x8c88f9e0e5a5e50,0x932b787e218be4d,0x8ae38cd610bbe39,0x87e1187e2d842fd,0x99e61aaa8ad9369,0x99e639ae6081660,0x91613850939be61,0x8761f84e1d9161d,0x8ee378e60f87645,0x8ee3787e3b8b60f,0x83e379363ac960f,0x8fe1d8fe0f8e61d,0x8961d95e1d8ee0f,0x8764d83e0b8760f,0x8de1d8764d83e0b,0x4cc97552a983e0f,0x39c9733ca7354cb,0x13c1722c271312b,0x0bc172664b1dc4b,0x05c2b10c771fc7f,0x05c4309c9b05c2f,0x5e9765fab9f4c17,0x5e6465f9b661a76,0x0183e3f8189825e,0x018063b80e07876,0x078063b8eb27806,0x01806058e61583e,0x01806018063f816,0x01806058fe0f81e,0x54c860180601806,0x2701d33014bf07d,0x2f01d13012af01d,0x5700c0303c07010,0x031cc0300c03006,0x0f00c031fc0300c,0x0300c0300c0307c,0x3eaa52b00c031cc,0x0e9380e9980a618,0x080b80e6f809598,0x032d8060181e038,0x060180601806018,0x06018060f806018,0x6018]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c126 : R 126 6 (readPacked [0xa0e5a98e5f9e990,0x9be5ba065a56e5b,0x80e0783e3f83e7f,0x8060183e0180601,0x8e638dee0183e01,0x806018060f81e01,0x0e6018060180601,0x2d40f2d49730d55,0x50cdf2dccf2dcd7,0x0ec0b0ec8b0ec24,0x04c031cc0707c3b,0x00c731c66300c03,0x00c7300c0b0ec03,0x07c0300c0300c73,0x00c031cc0305c3b,0x00c0300c0300c73,0x0996a47aaeaaa7b,0x6f9695d96ebd96a,0x3995aa995e1228e,0x038ee5795ab9806,0x0187e398b6018e6,0x018e638cce018e6,0x018e6398b657806,0x3980639816018e6,0xff8de018e601806,0x0187e018e600f0a,0x0180639806018e6,0x9358d60b4600e06,0xdf212bf21d41224,0x1714c7553c7452c,0x131fc0b1c6671cc,0x4302c4702c731c7,0x09c1c0b1c70d80c,0x76aa7330270b02c,0x0e6b80e9980a3b8,0x08a780e67809938,0x06018060f81e038,0xe601806118760f8,0x060180611806018,0x0600ece1d806018,0x060187601806018,0xec3b55371806018,0x3c0735c074cc051,0x1c0737c0755c073,0x0c0300c0307c0f0,0x2c0300c031cc030,0x0c0300c7300c030,0x0c0300c0300c730,0xc0300c7300c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c132 : R 132 6 (readPacked [0xa661c8fe1daa9c2,0x2a61d99e379ae1d,0x81e1380e1daae1c,0x80e0783e0eb460f,0x8760781e0f80e1d,0x8e60183e0380e0f,0x83e0187e0183e01,0x5529583e0187e01,0x35c074cc0520c3b,0x06c0737c04b0c07,0x00c0307c0f01c04,0x00c0307c0300c03,0x00c030ec0300c03,0x4385ea661b00c03,0xab85e678866b882,0x0383e03886a9880,0x0181e018060180e,0x0181e0380601806,0x0785e0180601806,0x018460180611806,0x172d46730d552c6,0xdf2dccf2dcd72d4,0x0b0ec8b0ec2456c,0x7301c1f0ec8b0ec,0x7300c3f1cc5b00c,0x0300c731c66f00c,0x7300c7300c730ec,0x1f00c0300c7300c,0x1700c3f00c170ec,0x0300c0300c7300c,0xc69992eaa4db00c,0xbe7190e6790e6a8,0x7e3982e0b916122,0x16398e61781638c,0x163982e1782e058,0x5d5513605816058,0xdcd72dd332d45b5,0xec2458cdf2d2c72,0x7c395dc030ec7f0,0x0c030fc031cc070,0xec0300c731c6730,0x0c7300c7300c730,0x2c3b07c0300c030,0x0c030fc030fc030,0xc01c7c0300c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c138 : R 138 6 (readPacked [0xa66028be1daa972,0x9be02596039ae03,0x83e0780e0203e03,0x806018033b80601,0x806018060180601,0x806018161d80601,0x305831c35d80601,0x30c9f295a71cc47,0x27c7327c731dcbf,0x2fc7327c9f5dc73,0x55c3f23cb30fcc3,0x1660722c732ccb3,0x1cc9f1ec731ec3f,0x386bb2f72b1cc3f,0x5b972d78e623986,0x3993e4edae398ee,0x3989e4f8d63993e,0x598f61f91e5d966,0x399664f966ab8f6,0x1f8563987b058ee,0x5ae6e3987e38e5e,0x672844759d64aa6,0x3c59cdcb5ccf28d,0x5b0fc431fc8961c,0x71bdc2322c730fc,0x2183c4b0fc7316c,0x831f7430fc230fc,0x2eab96e99aaeaa7,0x2e8782e938296d8,0x0e0b80e0995e018,0x7e07806018e6018,0x060581601806018,0xe38380606bd6018,0x060181e03806058,0x060181601816018,0x6ca34fd5b562818,0xfc533b2df34c535,0x6c3f05c170cc8b0,0x2c7308c2f02c3f1,0x2c3f08c2f05c0b0,0xc0b02c0b0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c144 : R 144 6 (readPacked [0x9660b96e5f96190,0x82e4396e4396345,0x97605966ab9664f,0x88e058f65996647,0xc263b8162388e05,0x816238160596638,0xe16059f605813a5,0x1dca32d7ab31c70,0x1cc9f27d0b1cc9f,0x27c9f1dca32dc87,0xefcb30fcbb2cc73,0x27cb31ec7327cb1,0x16c730f6171dc73,0x27c3f0ac7327c3f,0x5daaa26cb5d3c73,0x5c6965d9ae5fa66,0x038e0b59be5d99e,0x3b80e078e60383e,0x078fe0382e378ee,0x0f8ee458a60387e,0x0380e0781e0780e,0x0387e038ee03816,0x0580e0383e0781e,0x6180e0380e2180e,0xbb5041b4ccbb554,0x6f37cb8b8cb8d1c,0x0703c1701caf011,0x0f1fc0705cada3c,0xaf1d6ddb8c0702c,0x4301c0f2bc0f01c,0x3f01c1701c0b01c,0x4701caf01c0f01c,0x0701c1701c0b017,0x6617aaa30c071dc,0x9e166863f9aa0fa,0x0e0f80e179be179,0x8e36d260381e098,0x7e0785e038160b8,0x16038860f936038,0x0e0781e0780e038,0x7e0382e03816038,0x2e0f80e0780e058,0x960382e0380e038,0xdd272dd332ed550,0xccdf2d2e72d33f2,0xcc0301c0707c005,0x3c7f00c0b00c731,0x0c7300c7300c3f0,0x0c2303c0300c0b0,0x3c0700c031cc030,0x0c0b00c0300c030,0xc031dc0300c730]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c150 : R 150 6 (readPacked [0xa865ba665daaa3a,0x9be5a5d65a6765b,0x80e3b80e57800bb,0x80605806398e601,0x8e6238061f81e3f,0x8061181e0180639,0x806058063980601,0x8060181e0380639,0x8e601816018e601,0x552d18063b80601,0xcdc0735c074cc0f,0x09c0737c04bbc04,0x00c0f00c0300c04,0x00c0300c0300c03,0x02c0300c0300c0f,0xd6c0300c7300c03,0x0ba8a11a6e5daa9,0x0a2f60ba560a656,0x0180e0b80e57806,0x0187e0780e00d36,0x018060581601806,0x04e0385806078fe,0x018060181e03806,0x218060181601816,0x173542747c2f553,0x1733c145fc14cbc,0x9f00c0701c1f00c,0x0300c0303c07006,0x0300c0303c0700c,0x1f00c0f0bc0300c,0xa936c0300c0b007,0x9e299aa15a664ba,0x2e4587e29a264b9,0x5e0b87b5187e218,0x5e0b816058fe118,0x16058160587e118,0x7c170557b0935d8,0xbc2d6fc09a16a5d,0xec0b02789ba6edd,0x3c2d735c974c0b1,0x1c0b1e6fb557732,0x271705c2f05c0b1,0x1c0b21c09e3c0b0,0x302c872]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c156 : R 156 6 (readPacked [0x9aa17a6617aaa1c,0x3060a3b60b99e0b,0x8060380e0f8060a,0x806078260180355,0x85e0382e0180601,0x816018e60184607,0x816018160181601,0x8e60181e0381601,0x806058060580601,0x0cd330bd5504601,0x051d7052f705cd5,0x01c0707c0305cdf,0x03c2f00c01abc03,0x02c0300c0300c23,0x1cc0302c0f0bc03,0x01c0302c0302c03,0x00c0300c0300c0f,0x00c0b00c0b00c0b,0xa596a25aaeaaa53,0x6f968e79697d96e,0x3b95e56b160030e,0x018e6018e60180e,0x398e60184656b86,0x018e61f80639806,0x01846578fe01816,0x01816018e63988e,0x0d8de018e61f8b6,0xcb8063980601803,0xbd80605803b1803,0x434cd575544d803,0x40702f333c4335c,0x0f0758f00c4062c,0x1f00c0308c0301c,0x0300c3f00c0b00c,0x0308c1f0bc0f05c,0x030fc0302c030fc,0x1f03c0302c031cc,0x0300c0300c23076,0xaeaa87300c01e0c,0x697f96e6b96e99a,0x260031e6f968df9,0x06398060381e0eb,0x06398060f806398,0x5e0181601806398,0x16018e6018460f8,0x060f81e0187e018,0x03b380601806018,0x539980611806058,0x0c0735c0513c1f5,0xac0737c046ec04c,0x0c0300c0303c040,0x074300c0f00c030,0x078300c0300c030,0x0c7300c1f00c030,0x0c0302c0300c030,0xc0300c730]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c162 : R 162 6 (readPacked [0x9aa1ba6617aaa12,0x3260a35e0b99e0b,0x80e0980e0f8060a,0x8060780600d7601,0x85e0382e0180601,0x816018e60184607,0x816018160181601,0x8060181e1780e01,0x806018160180605,0x49cb74cc2f55425,0x37c146ac14c1c17,0x01c1301c1f00c17,0x0fc0f00c031cc03,0x02c0302c0300c03,0x1cc0302c0f0bc03,0x01c0302c0302c03,0x00c0300c0300c0f,0x00c0b00c0b00c0b,0x6b9169f85eaa913,0x1f85e8985e67896,0x0180e0383e03858,0x018060780601886,0x0181e1180e01806,0x01806018060b8e6,0x1181e1780e0b806,0x058060b8e623806,0x058060b81615806,0x618060b81615806,0x173543b4cc2f554,0x140ec1744c14c2c,0xbf00c0701c1f00c,0x0300c0303c07006,0x1b00c0f05c0700c,0x0b00c0302c03007,0x0f0bc0705c0302c,0x0302c031cc0308c,0x0b0ac0302c0302c,0x6617aaa1cc0302c,0x260a61e0b9aa1fa,0x0e0f8060a0660ba,0x1e0180361806038,0x1e0380601806018,0x0601806018e6018,0x5e0382e01816058,0x16018e601846078,0x560181601816018,0x5d54b3e01816058,0x4d2b28d7b284535,0x6c9965c3c65cdc7,0xcc3f16c3f10c5f2,0x6c731c713085e31,0x8c3f0862315c3f1,0x1e479b0fc5b0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c168 : R 168 2 (readPacked [0xaf650f5abf938d1,0xde646b8bdd93e85,0x93e2cc4be593be0,0xaf122f63e793e2d,0x9a6bdaf6548ae55,0x8e3e98e0cf9e18b,0x8e3eb8e63b8fe33,0x8ae1f8ae178e639,0x18e3eefb61f]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe Layer3.safe c0) (appendSafe (chunkSafe Layer3.safe c6) (chunkSafe Layer3.safe c12))) (appendSafe (appendSafe (chunkSafe Layer3.safe c18) (chunkSafe Layer3.safe c24)) (appendSafe (chunkSafe Layer3.safe c30) (chunkSafe Layer3.safe c36)))) (appendSafe (appendSafe (chunkSafe Layer3.safe c42) (appendSafe (chunkSafe Layer3.safe c48) (chunkSafe Layer3.safe c54))) (appendSafe (appendSafe (chunkSafe Layer3.safe c60) (chunkSafe Layer3.safe c66)) (appendSafe (chunkSafe Layer3.safe c72) (chunkSafe Layer3.safe c78))))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer3.safe c84) (appendSafe (chunkSafe Layer3.safe c90) (chunkSafe Layer3.safe c96))) (appendSafe (appendSafe (chunkSafe Layer3.safe c102) (chunkSafe Layer3.safe c108)) (appendSafe (chunkSafe Layer3.safe c114) (chunkSafe Layer3.safe c120)))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer3.safe c126) (chunkSafe Layer3.safe c132)) (appendSafe (chunkSafe Layer3.safe c138) (chunkSafe Layer3.safe c144))) (appendSafe (appendSafe (chunkSafe Layer3.safe c150) (chunkSafe Layer3.safe c156)) (appendSafe (chunkSafe Layer3.safe c162) (chunkSafe Layer3.safe c168))))))
end Layer2
end Step130505Sens.B9
namespace Step130505Sens.B9
open Step130505Sens Step130505Sens.SixInputPrefix Step130505Sens.SixInputCompact Step130505Sens.MorningSuffix
namespace Layer1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book1 page1 page2 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0x45806020159e1bd,0x9080e0800b9e01e,0x0963a08e3b9e631,0x036780a93605818,0x8c0300682e0402c,0x0d66c04e680ce6d,0x8c66986e1c07668,0xb9e1c2a0260de69,0xf9e054466520f65,0x391e4e480459603,0x21284c1665394e5,0x016e639684793e6,0x993e33938601385,0xc1263a100438ee7,0x21786215e301485,0x0340ef3c3bb94e6,0xca80dc38cbf39cc,0x040cc33ccbc9111,0xc3d0f03ecbf39cc,0x443cc03510b3ccb,0xc440ff39cac480e,0x845cc036c833ccb,0xf20cbf39c833a0e,0xc13c503fd0446cb,0x1cf3330dc38cf33,0xac7f1b01f3408b3,0xeca32ec372824b2,0x5cb85414c55ca32,0x9cab28ca851ca31,0xa2932a15f2aca05,0xa14b1a16b2ec8b1,0x81632ec7b2e15b1,0x396e799689c7832,0x9968479e66e1ce7,0x7940a39563e0466,0xd9461b931279561,0xb8b8b82ee4d9460,0xb9364d946518362,0xf8361b87e3b8314,0xb830bf8b0bd8361,0x33c1304d3998363,0x331cf3330eb39cf,0xb22c2f1f0273409,0xb0dc5b2014b0bc6,0x46118865c6b06c6,0xb0fc1b0fc770627,0xb0dc1f1619c6319,0xb06c5b0b19306c1,0xc1]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 6 (readPacked [0x1ee5f9e6799e237,0x9a04b9c65f9ee5e,0x86e5d9163988817,0x970e1970a989e29,0x926278fe3f8a641,0x866484f63e538b9,0x920e9920d784627,0x8460a30e3d89e3f,0x8462189e1189e3f,0xe7a4f770df89e3f,0x6641e07d9ee7b9e,0xe40369520666a13,0x8f02e8e4298ab8f,0x0ea350d98de3e39,0x8ef8fe218f8ec31,0x2250979e6787ab8,0x8138519e66e1fe7,0x9940a39363806e6,0x99212d92e4d9564,0x8358d4366499261,0x9920fd8ae519264,0x43e14c31e2d9264,0xb92627926279264,0x73ccf0ea64c3d8f,0x72fccf2fce72f12,0xb2ec700ecd029cc,0x32ecb856c4f2ec8,0xf13c4f1fc4f1fc5,0xb242805e20f13c7,0x313c9324c2324c8,0xf08c2086c286421,0x3966787aa0885c4,0x397e6797e7997e7,0x58fe36086699666,0x78fe278a6098be5,0x78563f88e278562,0x182e49846178262,0x782627926498ae1,0x785611886278461,0x0fa609826278462,0xf18cf32fce73ccf,0xf18cd02bcc718cc,0x714c4318c4b2ec4,0x313c7f13c7f01c3,0x313c7f13c070dc5,0xb0028f24c205fc0,0xb09c030023b00c2,0x300c1702c4f08c5,0x300c0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 6 (readPacked [0x998819ce539e1f4,0x9a65398e539e661,0x8c62f946098b823,0x80e15970e192e2d,0x83603946303c8f5,0x80e2b8a64b9364d,0x80e0d80e1580e31,0x4a6038562984e5d,0x3ccf0e160380e02,0x2f0cf2fccf2fce7,0x28c4c12cd02ccc7,0x0ac4f1fc7f14c97,0x08c9b24c985bc4f,0x95c2305c4f24c93,0x08c4f0819714c90,0x97c4f1fc2305c4f,0x839ce539e1eac94,0x5398e5219679998,0x0380e518202809e,0x3b80e30370e392e,0x2b9364593637836,0x0d8ee0180615806,0x0180131930f7936,0x018010580e0d80e,0xa73c399801338c6,0x9f31c9f3310f39c,0xa30405b34c9f3cc,0x5f241cb24c0701c,0x0300c9324c1b15c,0x0315c907fc0305c,0x0f01c1b01c030ac,0x030ac0300c03002,0x46799e1f4c009cc,0xe85b98e5799e562,0x40b38402f9a6560,0x26118de1184e4d9,0x263f920fd8ae519,0x2e518ee0782e119,0xb6118de3e46e078,0x0e1181e11818cd8,0x46064fe0782e4c5,0x7cec44ce73ccf10,0x8cd327073270c32,0x4c0718c9457c901,0x4c7f26c03241d32,0x0c5700c570ac932,0x020700c17261830,0x4c4c67c5324c548,0x026300c008ec032,0x30028b00c2b0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c18 : R 18 3 (readPacked [0x9988b9ce3b9e226,0x9e0339b63b98e45,0x80e158d0b58263b,0x86e038f0eb8a617,0x83e138a62d8b60d,0x84e08426038361b,0x4391180e2180e03,0x8562380e158d61a,0x8c13580e1584e1b,0x3acf33c3e980e1b,0x360bb31c8333c83,0x01c6b08c800206b,0x06c0708c4308c27,0x06c0708c4f13c0f,0x01c2303c2086c2b,0x05c1868c0f10c07,0x05c2310c288fc0f,0xccc4f10c5711c0f,0x799988d9ce799e1,0x02000379a05e18e,0xee4be03808b1820,0x003e94383600378,0x0042e0383603806,0x01856004ce31806,0x1444e0182e0c34e,0x60185601851]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (chunkSafe Layer2.safe c0) (chunkSafe Layer2.safe c6)) (appendSafe (chunkSafe Layer2.safe c12) (chunkSafe Layer2.safe c18)))
end Layer1
end Step130505Sens.B9
namespace Step130505Sens.B9
open Step130505Sens Step130505Sens.SixInputPrefix Step130505Sens.SixInputCompact Step130505Sens.MorningSuffix
namespace Layer0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book0 page0 page1 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 1 (readPacked [0x820058360f83930,0x050018280381e0f,0x0300e06e0406006,0x80822040200201e,0x05e000482602825,0x7028]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (chunkSafe Layer1.safe c0)
end Layer0
theorem final : ¬Possible full target (MorningSuffix.rootState 9 2) := Layer0.safe 0 _ (by decide +kernel)
end Step130505Sens.B9
namespace Step130505Sens
theorem coreLower : ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 5 (fun x : Fin 5 → Bool => (4156564010 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  MorningSuffix.exactLower B8.final B9.final
end Step130505Sens

namespace Step130505
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def big (x : Fin 6 → Bool) := (17867961981628235818 : Nat).testBit (tableIndex x)
def core (x : Fin 5 → Bool) := (4156564010 : Nat).testBit (tableIndex x)
def circuit : Circuit := ⟨[⟨.not, [4]⟩,
  ⟨.and, [1, 0]⟩,
  ⟨.or, [7, 6]⟩,
  ⟨.and, [2, 1]⟩,
  ⟨.or, [4, 9]⟩,
  ⟨.or, [5, 3]⟩,
  ⟨.or, [11, 0]⟩,
  ⟨.and, [11, 9]⟩,
  ⟨.or, [11, 10]⟩,
  ⟨.and, [14, 8]⟩,
  ⟨.not, [15]⟩,
  ⟨.or, [13, 16]⟩,
  ⟨.and, [12, 17]⟩], 18⟩
theorem upper : HasCircuitSize 6 big 13 := by
  refine ⟨circuit, ?_, by decide +kernel, by decide +kernel⟩
  simp [circuit,FanInTwo]

private def restrictPin3FalsePerm : Fin 6 → Fin 6 := ![0, 1, 2, 5, 3, 4]
private def restrictPin3FalsePivot (x : Fin 6 → Bool) := big (x ∘ restrictPin3FalsePerm)

theorem restrictPin3False {s : Nat} (h : HasCircuitSize 6 big s) :
    ∃ t, t + 1 ≤ s ∧ HasCircuitSize 5 core t := by
  have dep : ∃ x : Fin 6 → Bool,
      restrictPin3FalsePivot (Function.update x (Fin.last 5) (!x (Fin.last 5))) ≠ restrictPin3FalsePivot x :=
    ⟨(fun i : Fin 6 => (1 : Nat).testBit i.val), by decide +kernel⟩
  have nc : ∀ b : Bool, ∃ y z : Fin 5 → Bool,
      restrictPin3FalsePivot (Fin.snoc y b) ≠ restrictPin3FalsePivot (Fin.snoc z b) := by
    intro b
    cases b
    · exact ⟨(fun i : Fin 5 => (0 : Nat).testBit i.val), (fun i : Fin 5 => (1 : Nat).testBit i.val), by decide +kernel⟩
    · exact ⟨(fun i : Fin 5 => (0 : Nat).testBit i.val), (fun i : Fin 5 => (6 : Nat).testBit i.val), by decide +kernel⟩
  have hp : HasCircuitSize 6 restrictPin3FalsePivot s := Step112792.PermInputs.relabel_size restrictPin3FalsePerm big s h
  obtain ⟨t,ht,hc⟩ := Step112792.gate_elim_at false 5 restrictPin3FalsePivot s dep nc hp
  have spec : ∀ y : Fin 5 → Bool, restrictPin3FalsePivot (Fin.snoc y false) = core y := by decide +kernel
  exact ⟨t, ht, funext spec ▸ hc⟩

theorem lower {s : Nat} (h : HasCircuitSize 6 big s) : 13 ≤ s := by
  obtain ⟨t,ht,hc⟩ := restrictPin3False h
  have := Step130505Sens.coreLower t hc
  omega
end Step130505

end PEqualNP.Outside.V_meta_130505__k13_aux

theorem PEqualNP.Outside.V_meta_130505__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17867961981628235818 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17867961981628235818 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_130505__k13_aux.Step130505.upper, fun _ h => PEqualNP.Outside.V_meta_130505__k13_aux.Step130505.lower h⟩
