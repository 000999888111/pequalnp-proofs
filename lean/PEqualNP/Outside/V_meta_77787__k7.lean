import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_77787__k7

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

def upperWitness : Circuit :=
  ⟨[⟨.or, [4, 5]⟩,
   ⟨.and, [1, 6]⟩,
   ⟨.or, [0, 7]⟩,
   ⟨.or, [2, 3]⟩,
   ⟨.and, [0, 6]⟩,
   ⟨.or, [9, 10]⟩,
   ⟨.and, [8, 11]⟩], 12⟩

theorem upper :
    HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215835218375256736 : ℕ).testBit (tableIndex x)) 7 := by
  refine ⟨upperWitness, ?_, by decide, by decide +kernel⟩
  simp [upperWitness, FanInTwo]

end PEqualNP.Outside.V_meta_77787__k7

namespace PEqualNP.Outside.V_meta_77787__k7.Restrict

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.Helpers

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
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate]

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
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b)
    all_goals simp [simpAnd] at hg
    subst hg
    simp [Ok]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b)
    all_goals simp [simpOr] at hg
    subst hg
    simp [Ok]
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a)
    all_goals simp [simpNot] at hg
    subst hg
    simp [Ok]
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

end PEqualNP.Outside.V_meta_77787__k7.Restrict

namespace PEqualNP.Outside.V_meta_77787__k7.Cofactor
open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn (x : Fin 5 → Bool) : Bool := (4008356512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def rows : List ℕ := [31,7,3,15,0,21,9,28,17,18,5,14,22,26]

def F : List (List ℕ) := enc2 5 5 (rowFun 5 fn) rows

def c_Kw_0 : List Nat := [
  0x1005004003002001, 0x100a009008007006, 0x100f00e00d00c00b, 0x1014013012011010, 0x1019018017016015, 0x101d01c01b00001a, 0x100000002001f01e, 0x1022000021000000,
  0x1027026025024023, 0x100002a000029028, 0x102e02d02c02b000, 0x103203103000002f, 0x1036035000034033, 0x103a000039038037, 0x100003e03d03c03b, 0x100004104003f000,
  0x1045044043042000, 0x1049048047000046, 0x104e04d04c04b04a, 0x105100000005004f, 0x1056055054053052, 0x105a059058000057, 0x100005d00005c05b, 0x106206106005f05e,
  0x1000000065064063, 0x1000000000000000, 0x1069068067066000, 0x106d00006c06b06a, 0x100007006f00006e, 0x1073072071000000, 0x1000077076075074, 0x107c07b07a079078,
  0x108108007f07e07d, 0x1000000084083082, 0x1088087086085000, 0x100000008a000089, 0x100000008d08c08b, 0x109008f08e000000, 0x1000093000092091, 0x1098097096095094,
  0x109c09b00009a099, 0x109f00000009e09d, 0x10a30a20a10a0000, 0x10a80a70a60a50a4, 0x10ad0ac0ab0aa0a9, 0x10b20b10b00af0ae, 0x10b60b50b40b3000, 0x10bb0ba0b90b80b7,
  0x10bc000000000000, 0x1000000000000000, 0x10c00bf0be0bd000, 0x10c50c40c30c20c1, 0x10c80000c70c6000, 0x10cd0cc0cb0ca0c9, 0x10d10d00cf0ce000, 0x10d60d50d40d30d2,
  0x10da0d90d80d7000, 0x10df0de0dd0dc0db, 0x10e30e20e10e0000, 0x10e60000000e50e4, 0x10000000e80e7000, 0x10000ec0eb0ea0e9, 0x10ee0000ed000000, 0x10000000000f00ef,
  0x10f30f20f1000000, 0x10000f60f50f4000, 0x10fa0f90f80f7000, 0x10ff0fe0fd0fc0fb, 0x1103102101100000, 0x1106000105104000, 0x110a109108107000, 0x110f10e10d10c10b,
  0x1113112000111110, 0x1117116115114000, 0x100011a000119118, 0x111f11e11d11c11b, 0x1124123122121120, 0x1000000000000125, 0x1000000126000000, 0x1128000127000000,
  0x112d12c12b12a129, 0x113213113012f12e, 0x1134000133000000, 0x1137136000135000, 0x113a139000138000, 0x113f13e13d13c13b, 0x1000142000141140, 0x1147146145144143,
  0x114c14b14a149148, 0x114f14e14d000000, 0x1152000151000150, 0x1000000000000000, 0x1000154000000153, 0x1000158157156155, 0x1159000000000000, 0x100015c00015b15a,
  0x115d000000000000, 0x116100016015f15e, 0x1000000164163162, 0x1169168167166165, 0x100016d16c16b16a, 0x117000016f00016e, 0x1173000172000171, 0x1176000175000174,
  0x117b17a179178177, 0x118017f17e17d17c, 0x1000000000181000, 0x1185184183182000, 0x1000189188187186, 0x118d18c18b00018a, 0x119219119018f18e, 0x1000196195194193,
  0x1000000000000000, 0x1000000000197000, 0x1000000000000000, 0x119c19b19a199198, 0x11a11a019f19e19d, 0x10000000001a31a2, 0x11a50000000001a4, 0x11aa1a91a81a71a6,
  0x10001ac0001ab000, 0x11b01af0001ae1ad, 0x10001b41b31b21b1, 0x11b81b71b60001b5, 0x11bd1bc1bb1ba1b9, 0x10001c11c01bf1be, 0x1000000000000000, 0x10001c51c41c31c2,
  0x10000000000001c6, 0x1000000000000000, 0x10001c80001c7000, 0x10000000001ca1c9, 0x11cc1cb000000000, 0x10001ce0001cd000, 0x1000000000000000, 0x11cf000000000000,
  0x11d21d10001d0000, 0x11d51d41d3000000, 0x11da1d91d81d71d6, 0x11de0001dd1dc1db, 0x1000000000000000, 0x11e11e00001df000, 0x10001e30000001e2, 0x11e81e71e61e51e4,
  0x11ec1eb1ea1e9000, 0x11f01ef1ee0001ed, 0x10000000001f21f1, 0x11f50001f41f3000, 0x10001f91f81f71f6, 0x11fd1fc1fb1fa000, 0x12001ff1fe000000, 0x1203202000000201,
  0x1206000000205204, 0x1000000000208207, 0x100020b20a000209, 0x120d20c000000000, 0x121020f20e000000, 0x1214213212000211, 0x1218000217216215, 0x121c00021b21a219,
  0x122122021f21e21d, 0x1000224223000222, 0x1000228227226225, 0x122d22c22b22a229, 0x100000000022f22e, 0x1000000000000000, 0x1233232231230000, 0x1000000236235234,
  0x1239000238000237, 0x123b23a000000000, 0x100023e23d23c000, 0x124224124023f000, 0x1245000000244243, 0x1000248000247246, 0x1000000249000000, 0x100000024c24b24a,
  0x124e00024d000000, 0x125024f000000000, 0x1000253252000251, 0x1256255000000254, 0x1000259000258257, 0x125c25b00000025a, 0x125f25e25d000000, 0x1264263262261260,
  0x1265000000000000, 0x1269268000267266, 0x126d26c26b26a000, 0x127227127026f26e, 0x1000000000000000, 0x1000000000000000, 0x1276275274273000, 0x127b27a279278277,
  0x127d00027c000000, 0x128027f00027e000, 0x1283282281000000, 0x1288287286285284, 0x128b28a000289000, 0x129028f28e28d28c, 0x1293292291000000, 0x1000295000294000,
  0x1000000296000000, 0x129a299298000297, 0x1000000000000000, 0x100000000029c29b, 0x129f29e29d000000, 0x12a22a12a0000000, 0x12a62a52a42a3000, 0x12ab2aa2a92a82a7,
  0x12ad2ac000000000, 0x12b12b02af2ae000, 0x12b52b42b32b2000, 0x12ba2b92b82b72b6, 0x10000000002bc2bb, 0x12c02bf2be2bd000, 0x10002c32c20002c1, 0x12c82c72c62c52c4,
  0x12cd2cc2cb2ca2c9, 0x10000000000002ce, 0x1000000000000000, 0x10000000002cf000, 0x12d0000000000000, 0x12d52d42d32d22d1, 0x12d70002d6000000, 0x10002d90002d8000,
  0x12dc0000002db2da, 0x10002df2de0002dd, 0x10002e22e10002e0, 0x12e72e62e52e42e3, 0x12ea2e90002e8000, 0x12ed2ec0000002eb, 0x12f00002ef0002ee, 0x10000002f22f1000,
  0x10002f3000000000, 0x12f60002f50002f4, 0x1000000000000000, 0x10002f80002f7000, 0x10000000000002f9, 0x12fc0000002fb2fa, 0x10002ff2fe2fd000, 0x1000301000000300,
  0x1305000304303302, 0x1308000307000306, 0x130a000309000000, 0x130c00000030b000, 0x131131030f30e30d, 0x1315314313312000, 0x1000000000317316, 0x100031a319318000,
  0x131e31d31c00031b, 0x132232132000031f, 0x1000325000324323, 0x132a329328327326, 0x1000000000000000, 0x1000000000000000, 0x100000032b000000, 0x133032f32e32d32c,
  0x1333332000331000, 0x1000000336335334, 0x1338000000000337, 0x133b33a000339000, 0x133e33d00000033c, 0x100034234134033f, 0x1346345344000343, 0x1349000348000347,
  0x100034c00034b34a, 0x135135034f34e34d, 0x1000000000000000, 0x1000000000000000, 0x1000000353000352, 0x1000000000000000, 0x1000000000000000, 0x1000000355000354,
  0x1000000000000000, 0x1000000000000000, 0x1000000000000356, 0x1000000000000000, 0x1358357000000000, 0x100000035a000359, 0x135c00035b000000, 0x136035f35e35d000,
  0x1000000000000000, 0x1000361000000000, 0x1000000364363362, 0x1367366365000000, 0x136b36a369368000, 0x136f00036e36d36c, 0x1373372371370000, 0x1378377376375374,
  0x100037c37b37a379, 0x1000000000000000, 0x100000037e37d000, 0x100038138037f000, 0x1384000000383382, 0x1387386385000000, 0x138b00038a389388, 0x100038e38d38c000,
  0x139239139000038f, 0x1000396395394393, 0x1000000398000397, 0x139b39a000000399, 0x100039d00000039c, 0x100039f00000039e, 0x13a10000000003a0, 0x10003a53a43a33a2,
  0x13a83a70003a6000, 0x13ab0003aa3a9000, 0x10003af3ae3ad3ac, 0x13b30003b23b13b0, 0x13b83b73b63b53b4, 0x13bc3bb3ba0003b9, 0x10003c03bf3be3bd, 0x13c43c33c20003c1,
  0x13c93c83c73c63c5, 0x10000003cc3cb3ca, 0x1000000000000000, 0x10003ce3cd000000, 0x13d23d13d03cf000, 0x13d60003d53d43d3, 0x13d93d80003d7000, 0x13de3dd3dc3db3da,
  0x13e23e13e00003df, 0x10003e63e53e43e3, 0x13eb3ea3e93e83e7, 0x10003ed0003ec000, 0x13ef0000003ee000, 0x13f30003f23f13f0, 0x10000003f63f53f4, 0x13f80000003f7000,
  0x13fb3fa3f9000000, 0x13ff3fe3fd0003fc, 0x1404403402401400, 0x1408407406405000, 0x100040b00040a409, 0x140f40e40d40c000, 0x1413000412411410, 0x1418417416415414,
  0x141b41a000419000, 0x142041f41e41d41c, 0x1000424423422421, 0x1000000425000000, 0x1428427426000000, 0x100042b42a429000, 0x143042f42e42d42c, 0x1433000432000431,
  0x1438437436435434, 0x143c43b00043a439, 0x144144043f43e43d, 0x1445444443000442, 0x1447000000000446, 0x144a449448000000, 0x100044e44d44c44b, 0x100000045000044f,
  0x1000000451000000, 0x1455454453452000, 0x1000457000000456, 0x145c45b45a459458, 0x146045f45e00045d, 0x1465464463462461, 0x1469468467466000, 0x100046d46c46b46a,
  0x147247147046f46e, 0x1000000475474473, 0x147a479478477476, 0x100047e47d47c47b, 0x1000000000000000, 0x148148000000047f, 0x1486485484483482, 0x1489488000487000,
  0x100048c48b48a000, 0x149048f48e48d000, 0x1000000493492491, 0x1498497496495494, 0x100049b00049a499, 0x100000000049d49c, 0x14a049f00000049e, 0x10004a34a24a1000,
  0x14a64a50004a4000, 0x10004a7000000000, 0x14a90004a8000000, 0x14ad0004ac4ab4aa, 0x14b14b04af4ae000, 0x14b40000004b34b2, 0x10004b70004b64b5, 0x14ba4b90000004b8,
  0x14bc0000000004bb, 0x14bf4be4bd000000, 0x10004c0000000000, 0x14c20000004c1000, 0x14c64c50004c44c3, 0x10000004c7000000, 0x10000000004c8000, 0x14cb4ca4c9000000,
  0x14cd0004cc000000, 0x14cf0000000004ce, 0x14d24d14d0000000, 0x10004d3000000000, 0x14d50000004d4000, 0x14d80000004d74d6, 0x10000004da4d9000, 0x14dc0000004db000,
  0x14df4de4dd000000, 0x14e10004e0000000, 0x14e30000000004e2, 0x1000000000000000, 0x10000004e64e54e4, 0x10004e94e80004e7, 0x10000004ea000000, 0x10000004ed4ec4eb,
  0x14ef0000004ee000, 0x10000000000004f0, 0x10004f44f34f24f1, 0x10004f5000000000, 0x14fa4f94f84f74f6, 0x10000000004fc4fb, 0x10000004fd000000, 0x10004fe000000000,
  0x1000000000000000, 0x10005000000004ff, 0x1501000000000000, 0x1000000000000000, 0x1000502000000000, 0x1000000000000000, 0x1000000000503000, 0x1504000000000000,
  0x1000000000000000, 0x1000000505000000, 0x1000000000000000, 0x1000000000506000, 0x1000507000000000, 0x1000000000000000, 0x150a509000508000, 0x150e50d50c00050b,
  0x151251100051050f, 0x1516000515514513, 0x1000000519518517, 0x100051d51c51b51a, 0x152152051f51e000, 0x1526525524523522, 0x152b52a529528527, 0x153052f52e52d52c,
  0x1535534533532531, 0x153a539538537536, 0x153f53e53d53c53b, 0x1544543542541540, 0x1000000547546545, 0x1548000000000000, 0x154d54c54b54a549, 0x155255155054f54e,
  0x1557556555554553, 0x155c55b55a559558, 0x1000000000000000, 0x155f55e55d000000, 0x1564563562561560, 0x1569568567566565, 0x156e56d56c56b56a, 0x157357257157056f,
  0x1578577576575574, 0x1000000000000000, 0x157a579000000000, 0x157e57d57c00057b, 0x158100058057f000, 0x1586585584583582, 0x158b58a589588587, 0x159058f58e58d58c,
  0x1595594593592591, 0x1000599598597596, 0x1000000000000000, 0x159a000000000000, 0x159d00059c59b000, 0x15a15a000059f59e, 0x10000000005a35a2, 0x1000000000000000,
  0x15a4000000000000, 0x1000000000000000, 0x15a85a75a65a5000, 0x15ad5ac5ab5aa5a9, 0x10000005b05af5ae, 0x1000000000000000, 0x15b25b1000000000, 0x15b75b65b55b45b3,
  0x15bb5ba0005b95b8, 0x10005be0005bd5bc, 0x15c35c25c15c05bf, 0x10000000005c55c4, 0x15ca5c95c85c75c6, 0x15cd5cc5cb000000, 0x15d25d15d05cf5ce, 0x15d55d45d3000000,
  0x15da5d95d85d75d6, 0x15dd0000005dc5db, 0x10005df5de000000, 0x10000005e15e0000, 0x10000005e35e2000, 0x1000000000000000, 0x15e4000000000000, 0x1000000000000000,
  0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x10005e65e5000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000,
  0x1000000000000000, 0x1000000000000000, 0x10000005e85e7000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000,
  0x10000005ea5e9000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000,
  0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x15ec0000005eb000, 0x15ef5ee0000005ed, 0x15f15f0000000000,
  0x15f2000000000000, 0x15f75f65f55f45f3, 0x10000000000005f8, 0x15f9000000000000, 0x1000000000000000, 0x10000000005fa000, 0x1000000000000000, 0x10000000000005fb,
  0x10000000005fc000, 0x1000000000000000, 0x1000000000000000, 0x10000000005fe5fd, 0x1000000000000000, 0x10005ff000000000, 0x1000000000000000, 0x1600000000000000,
  0x1000000000000000, 0x1000000000000000, 0x1603602601000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000604000000000,
  0x1000000000000000, 0x1000000000000000, 0x1000608607606605, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000,
  0x1000000000000000, 0x1609000000000000, 0x100060d60c60b60a, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000,
  0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000,
  0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x160f60e000000000,
  0x1000000612611610, 0x1000000000000000, 0x1613000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000,
  0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1614000000000000, 0x1000000000000615, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000,
  0x1000000000000000, 0x1000000000000000, 0x1000616000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000619618617, 0x1000000000000000, 0x1000000000000000,
  0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x100000000000061a, 0x1000000000000000, 0x161d61c61b000000, 0x100000000000061e,
  0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x100061f000000000, 0x1000000000000000, 0x1000000000000000,
  0x1624623622621620, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1626625000000000,
  0x1000000000000000, 0x1627000000000000, 0x162c62b62a629628, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000,
  0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000,
  0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000,
  0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000,
  0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000,
  0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000,
  0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000,
  0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000,
  0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000,
  0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000,
  0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000,
  0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000,
  0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000,
  0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000,
  0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000,
  0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 16777216]

def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 12 c_Kw

def sharedLiveWords_0 : List Nat := [
  0x1008006004002001, 0x105e05c05a002000, 0x10b40b2003000060, 0x12120060000b80b6, 0x121c21a218216214, 0x126e26c26a007000,
  0x1000276274272270, 0x12c82c62c42c2008, 0x10002d02ce2cc2ca, 0x142842642442200b, 0x147a00c00042c42a, 0x148448248047e47c,
  0x14d44d200d000486, 0x14de4dc4da4d84d6, 0x18502130160004e0, 0x1000850215017000, 0x1019000850217018, 0x121b01a000851219,
  0x184821301b000851, 0x100084821501c000, 0x101e00084921701d, 0x121b01f000849219, 0x184921d020000849, 0x100086121b021000,
  0x102800084321d027, 0x121502900086c213, 0x186d21902a00086d, 0x100085421302b000, 0x102d00085521502c, 0x121b02f000855217,
  0x187b213030000855, 0x100087b215031000, 0x103300087a217032, 0x121b03400087a219, 0x186521503600087a, 0x1000865217037000,
  0x103a000865219038, 0x121503b000867213, 0x186721703c000866, 0x100086721903d000, 0x103f00086621b03e, 0x121704000084d215,
  0x184d21904100084c, 0x100085f213042000, 0x104400085e215043, 0x121904500085e217, 0x185f21b04600085e, 0x100086f213047000,
  0x104900086e215048, 0x121904a00086e217, 0x186e21b04b00086f, 0x100086f21d04c000, 0x104e00087721304d, 0x121704f000876215,
  0x1876219050000877, 0x16708d9275056000, 0x10008a826b058000, 0x105b0008a826d059, 0x127305c0008a9271, 0x18a827505d0008a9,
  0x18a026b05e000641, 0x10008a026d05f000, 0x10610008a126f060, 0x12730620008a1271, 0x18a12750630008a1, 0x18a0275064000638,
  0x18a1277065000639, 0x163289b27506b000, 0x163389a27506c000, 0x10008c426b06d000, 0x106f0008c526d06e, 0x126b0710008c5271,
  0x18ad26d0720008ac, 0x10008ad26f073000, 0x10750008ac271074, 0x12750760008ad273, 0x12750770006448ad, 0x126b0780006458ac,
  0x18d326d0790008d3, 0x10008d226f07a000, 0x107c0008d227107b, 0x127507d0008d2273, 0x127507e00066a8d3, 0x127707f00066b8d2,
  0x18bc26b0800008d3, 0x10008bd26d081000, 0x10830008bd26f082, 0x126b0850008bd271, 0x18be26d0860008bf, 0x10008bf26f087000,
  0x10890008bf271088, 0x127508a0008be273, 0x126d08b0006578be, 0x18a426f08c0008a5, 0x10008a527108d000, 0x108f0008b726b08e,
  0x126f0900008b626d, 0x18b62710910008b6, 0x10008b7273092000, 0x100064f8b6275093, 0x10950008c726b094, 0x126f0960008c626d,
  0x18c72710970008c6, 0x10008c6273098000, 0x100065e8c7275099, 0x100065f8c627509a, 0x109c0008cf26b09b, 0x126f09d0008ce26d,
  0x18ce27109e0008cf, 0x16678ce27509f000, 0x10009302c30a0000, 0x10006709312cd0a5, 0x10006719302cd0a6, 0x10006c89312cf0a7,
  0x10006c99302cf0a8, 0x10ab0009002c30aa, 0x12c70ac0009002c5, 0x19012c90ad000900, 0x10009012cb0ae000, 0x10006409012cd0af,
  0x10006419002cd0b0, 0x10006999002cf0b2, 0x10b40008f82c30b3, 0x12c70b50008f82c5, 0x18f92c90b60008f9, 0x10008f92cb0b7000,
  0x10006388f92cd0b8, 0x10006398f82cd0b9, 0x10006908f92cf0ba, 0x10bd0009102c90bc, 0x12c50be0008f32c3, 0x18f32c70bf0008f3,
  0x10008f32c90c0000, 0x10c30008f32cb0c1, 0x10c40006338f22cd, 0x10c500068a8f32cf, 0x10c600068b8f22cf, 0x12c50c700091c2c3,
  0x191d2c90c800091d, 0x100091c2cb0c9000, 0x100065c91d2cd0ca, 0x100065d91c2cd0cb, 0x10cf0009042c30ce, 0x12c70d00009052c5,
  0x19042c90d1000905, 0x10009052cb0d2000, 0x10006449052cd0d3, 0x10006459042cd0d4, 0x100069d9042cf0d6, 0x10d800092b2c30d7,
  0x12c70d900092b2c5, 0x192a2c90da00092a, 0x100092a2cb0db000, 0x100066a92b2cd0dc, 0x100066b92a2cd0dd, 0x10006c292b2cf0de,
  0x10006c392a2cf0df, 0x10e20009152c50e1, 0x12c90e30009152c7, 0x19142cb0e4000915, 0x16549152cd0e5000, 0x16ad9142cf0e6000,
  0x10009172c30e7000, 0x10e90009162c50e8, 0x12cd0ea0009162cb, 0x12cd0eb000656917, 0x12cf0ec000657916, 0x12c50ed0006ae917,
  0x18fd2c90ee0008fd, 0x10008fd2cb0ef000, 0x100063c8fd2cd0f0, 0x10f200090e2c50f1, 0x12c90f300090e2c7, 0x190f2cd0f400090e,
  0x190e2cd0f500064e, 0x190f2cf0f600064f, 0x191f2c30f70006a6, 0x100091e2c50f8000, 0x10fa00091e2c70f9, 0x12cb0fb00091f2c9,
  0x191f2cd0fc00091e, 0x191e2cd0fd00065e, 0x191e2cf0ff00065f, 0x19272c31000006b7, 0x10009262c5101000, 0x11030009272c7102,
  0x12cd1050009262c9, 0x12cf106000667926, 0x131b1070006bf926, 0x198831d108000988, 0x100098831f109000, 0x110b00098832110a,
  0x132510c000988323, 0x132510d000670989, 0x132710e000671988, 0x132710f0006c8989, 0x13291100006c9988, 0x131b112000720989,
  0x195831d113000958, 0x1000959321114000, 0x1116000959323115, 0x1117000640959325, 0x1118000641958325, 0x1119000698959327,
  0x111a000699958327, 0x111b0006f1958329, 0x131d11c00095031b, 0x195131f11d000950, 0x100095132111e000, 0x112000095132311f,
  0x1121000638951325, 0x1122000639950325, 0x1123000690951327, 0x1124000691950327, 0x11250006e8951329, 0x11260006e9950329,
  0x1127000650969325, 0x1128000701968329, 0x131d12900094b31b, 0x194b31f12a00094b, 0x100094b32112b000, 0x112d00094b32312c,
  0x112e00063294b325, 0x112f00063394a325, 0x113000068a94b327, 0x113100068b94a327, 0x11330006e294b329, 0x132113400097531d,
  0x1975325135000975, 0x197532713600065c, 0x19743271370006b4, 0x19743291380006b5, 0x195c31b13900070d, 0x100095d31d13a000,
  0x113c00095d31f13b, 0x132313d00095c321, 0x195d32513e00095d, 0x195c32513f000644, 0x195d327140000645, 0x195c32714100069c,
  0x195c32914200069d, 0x198331b1430006f5, 0x100098331d144000, 0x114600098231f145, 0x1323147000982321, 0x1983325148000982,
  0x198232514900066a, 0x198332714a00066b, 0x198232714b0006c2, 0x198332914c0006c3, 0x196c31b14d00071a, 0x100096d31d14e000,
  0x115000096d31f14f, 0x132515100096d321, 0x132715200065496d, 0x131d1530006ac96d, 0x196e32315400096e, 0x165796e325155000,
  0x16ae96f327156000, 0x16af96e327157000, 0x170696f329158000, 0x1000955321159000, 0x115b00095532315a, 0x115c00063c955325,
  0x115d000694955327, 0x131f15e00096631d, 0x196632115f000966, 0x1000967323160000, 0x100064f966325161, 0x10006a6967327162,
  0x10006a7966327163, 0x10006fe967329164, 0x116600097731b165, 0x131f16700097631d, 0x1977321168000976, 0x1000976323169000,
  0x100065e97732516a, 0x100065f97632516b, 0x10006b697732716c, 0x10006b797632716d, 0x100070f97632916e, 0x117000097f31b16f,
  0x132117100097f31f, 0x197f32517200097e, 0x197f327173000666, 0x197e3271740006be, 0x197e3291750006bf, 0x19e0373176000717,
  0x10009e0375177000, 0x11790009e0377178, 0x137b17a0009e0379, 0x19e137d17b0009e0, 0x19e037d17c000670, 0x19e137f17d000671,
  0x19e037f17e0006c8, 0x19e138117f0006c9, 0x19b137d184000720, 0x19b037d185000640, 0x19b137f186000641, 0x19b1381188000698,
  0x19b038318a0006f0, 0x19a937d190000749, 0x19a837d191000638, 0x19a937f192000639, 0x19a837f193000690, 0x19a9381194000691,
  0x19a83811950006e8, 0x19a93831960006e9, 0x19c137d197000740, 0x19a337d19d000650, 0x19a237d19e000632, 0x19a337f19f000633,
  0x19a237f1a000068a, 0x19a33811a100068b, 0x19a23811a20006e2, 0x19a33831a30006e3, 0x19cd37d1a500073a, 0x19cd37f1a700065c,
  0x19cd3811a90006b4, 0x19cc3831ab00070c, 0x19b43731ac000765, 0x10009b43791ae000, 0x10006449b537d1af, 0x10006459b437d1b0,
  0x100069c9b537f1b1, 0x100069d9b437f1b2, 0x10006f49b53811b3, 0x10006f59b43811b4, 0x100074d9b43831b5, 0x100066a9db37d1bb,
  0x100066b9da37d1bc, 0x10006c29db37f1bd, 0x10006c39da37f1be, 0x100071a9db3811bf, 0x100071b9da3811c0, 0x10006549c537d1c3,
  0x10006559c437d1c4, 0x10006ac9c537f1c5, 0x10007049c53811c6, 0x10006579c637d1c7, 0x10006af9c637f1c8, 0x10007079c63811c9,
  0x100075e9c73831ca, 0x100063c9ad37d1cc, 0x10006949ad37f1cd, 0x10006ec9ad3811ce, 0x100064f9be37d1cf, 0x10006a79be37f1d0,
  0x10006ff9be3811d1, 0x10007569bf3831d2, 0x11d50009ce3751d4, 0x137b1d70009ce377, 0x19cf37d1d80009ce, 0x19ce37d1d900065e,
  0x19cf37f1da00065f, 0x19ce37f1db0006b6, 0x19cf3811dc0006b7, 0x19ce3811dd00070e, 0x19ce3831de00070f, 0x19d737d1df000767,
  0x19d737f1e0000666, 0x19d73811e20006be, 0x19d63831e3000716, 0x1a614291ec00076f, 0x1000a6142b1ed000, 0x11ef000a584231ee,
  0x142b1f2000a58425, 0x1a7142b1f4000a59, 0x1000a534231f5000, 0x11fc000a7c4271fb, 0x142b1fd000a7d429, 0x1a654251fe000a7c,
  0x1000a654271ff000, 0x1201000a64429200, 0x1425202000a6542b, 0x1a8a427203000a8b, 0x1000a75425206000, 0x1208000a75427207,
  0x1425209000a75429, 0x1a7742920a000a76, 0x1000a7642b20b000, 0x120d000a5d42920c, 0x142520e000a5d42b, 0x1a6e42720f000a6e,
  0x1000a6e429210000, 0x1214000a7e425213, 0x1429215000a7e427, 0x1a7e42b216000a7f, 0x1000a7f42d217000, 0x1219000a86425218,
  0x142921a000a87427, 0x1a8642b21b000a86, 0x1670ae9485221000, 0x1671ae8485222000, 0x1000ab9481225000, 0x1227000ab9483226,
  0x1228000640ab9485, 0x122a000641ab8485, 0x147f22b000ab047d, 0x1ab148122c000ab1, 0x1000ab148322d000, 0x1000638ab148522e,
  0x1000639ab048522f, 0x1232000aab47d231, 0x1481233000aab47f, 0x1aab483234000aab, 0x1632aab485235000, 0x1633aaa485236000,
  0x1000ad547d237000, 0x1239000ad5481238, 0x123a00065cad5485, 0x147f23b000abd47d, 0x1abd48323c000abd, 0x1644abd48523d000,
  0x1645abc48523e000, 0x1000ae247f240000, 0x1242000ae2481241, 0x1485243000ae2483, 0x148524400066aae3, 0x147d24500066bae2,
  0x1acd47f246000acd, 0x1000acd481247000, 0x1000654acd485248, 0x124a000ace47d249, 0x148524b000ace483, 0x148524c000656acf,
  0x148124d000657ace, 0x1ab548524e000ab5, 0x1ac647d24f00063c, 0x1000ac647f250000, 0x1252000ac6481251, 0x125300064eac7485,
  0x125400064fac6485, 0x1481255000ad747b, 0x1ad7485257000ad7, 0x1ad648525800065e, 0x1adf47b25900065f, 0x1000adf47f25a000,
  0x1000666adf48525b, 0x1000667ade48525c, 0x125e000b404d525d, 0x14d925f000b404d7, 0x1b404db260000b40, 0x1670b414dd261000,
  0x1671b404dd262000, 0x16c8b414df263000, 0x16c9b404df264000, 0x1000b114d9265000, 0x1267000b114db266, 0x1268000640b114dd,
  0x1269000698b114df, 0x126a000699b104df, 0x14d526b000b084d3, 0x1b094dd26f000b08, 0x1b084dd270000638, 0x1b094df271000639,
  0x1b084df272000690, 0x1b034d3273000691, 0x1000b034d5274000, 0x1276000b034d7275, 0x14db277000b034d9, 0x1b034dd278000b03,
  0x1b024dd279000632, 0x1b034df27a000633, 0x1b024df27b00068a, 0x1b2d4d927d00068b, 0x165cb2d4dd27e000, 0x16b4b2d4df27f000,
  0x16b5b2c4df280000, 0x1000b154d5281000, 0x1283000b154d7282, 0x14db284000b144d9, 0x1b154dd285000b15, 0x1b144dd286000644,
  0x1b154df287000645, 0x1b144df28800069c, 0x1b3a4d728a00069d, 0x1000b3a4d928b000, 0x128d000b3a4db28c, 0x128e00066ab3b4dd,
  0x128f00066bb3a4dd, 0x12900006c2b3b4df, 0x12910006c3b3a4df, 0x14d9293000b254d5, 0x1b254dd294000b25, 0x1b254df295000654,
  0x1b264d52960006ac, 0x1000b264db297000, 0x1000657b264dd298, 0x10006aeb274df299, 0x10006afb264df29a, 0x129c000b0d4db29b,
  0x129d00063cb0d4dd, 0x14d729e000b1e4d5, 0x1b1e4d929f000b1e, 0x164fb1e4dd2a0000, 0x16a6b1f4df2a1000, 0x16a7b1e4df2a2000,
  0x1000b2f4d32a3000, 0x12a5000b2e4d52a4, 0x14d92a6000b2e4d7, 0x1b2e4db2a7000b2f, 0x165eb2f4dd2a8000, 0x165fb2e4dd2a9000,
  0x16b6b2f4df2aa000, 0x16b7b2e4df2ab000, 0x1000b374d72ac000, 0x12ae000b364d92ad, 0x12b0000666b374dd, 0x12b10006beb374df,
  0x12b30006bfb364df, 0x15352b7000b9852d]

def sharedLiveWords_1 : List Nat := [
  0x15352b8000670b99, 0x15372b9000671b98, 0x15372ba0006c8b99, 0x15392bb0006c9b98, 0x15392bc000720b99, 0x15312bd000721b98,
  0x1b695332be000b69, 0x1640b695352bf000, 0x1641b685352c0000, 0x1698b695372c1000, 0x16f0b695392c2000, 0x16f1b685392c3000,
  0x1000b6052b2c4000, 0x12c6000b6052d2c5, 0x15312c7000b6152f, 0x1b615332c8000b61, 0x1638b615352c9000, 0x1639b605352ca000,
  0x1690b615372cb000, 0x1691b605372cc000, 0x16e8b615392cd000, 0x16e9b605392ce000, 0x1700b795392cf000, 0x1632b5b5352d0000,
  0x1633b5a5352d1000, 0x168ab5b5372d2000, 0x168bb5a5372d3000, 0x16e2b5b5392d4000, 0x16e3b5a5392d5000, 0x1000b8552d2d6000,
  0x12d8000b855312d7, 0x12d900065cb85535, 0x12da0006b4b85537, 0x12db00070cb85539, 0x12dc00070db84539, 0x152f2dd000b6d52d,
  0x1b6d5332de000b6d, 0x1644b6d5352df000, 0x169cb6d5372e0000, 0x16f4b6d5392e1000, 0x16f5b6c5392e2000, 0x1000b9352b2e3000,
  0x12e5000b9352d2e4, 0x15312e6000b9252f, 0x1b925332e7000b92, 0x166bb925352e8000, 0x16c3b925372e9000, 0x171ab935392ea000,
  0x171bb925392eb000, 0x1000b7d52d2ec000, 0x1000654b7d5352ef, 0x10006acb7d5372f0, 0x1000704b7d5392f1, 0x1000705b7c5392f2,
  0x12f4000b7e5332f3, 0x12f5000657b7e535, 0x12f60006afb7e537, 0x12f7000707b7e539, 0x12f800063cb65535, 0x12f9000694b65537,
  0x12fa0006ecb65539, 0x15312fb000b7652f, 0x1b765352fc000b76, 0x1b765372fd00064f, 0x1b775392fe0006a7, 0x1b765392ff0006fe,
  0x1b8752b3000006ff, 0x1000b87531301000, 0x100065eb87535302, 0x100065fb86535303, 0x10006b6b87537304, 0x100070eb87539305,
  0x100070fb86539306, 0x1308000b8f52b307, 0x1535309000b8f52f, 0x153730a000666b8f, 0x153930b0006beb8f, 0x158330c000716b8f,
  0x1bf058530d000bf0, 0x1000bf058730e000, 0x1310000bf058930f, 0x158f312000bf058b, 0x15913140006c8bf1, 0x1583320000720bf1,
  0x1bb8585321000bb8, 0x1691bb858f326000, 0x16e8bb9591327000, 0x16e9bb8591328000, 0x1000bb358332c000, 0x132e000bb358532d,
  0x158932f000bb3587, 0x1bb358b330000bb3, 0x1633bb258d331000, 0x168bbb258f332000, 0x16e3bb2591334000, 0x1000bc458333d000,
  0x133f000bc558533e, 0x1589340000bc5587, 0x1bc558b341000bc4, 0x169cbc558f343000, 0x16f4bc5591344000, 0x1000beb583348000,
  0x10006c3bea58f34d, 0x100071abeb59134e, 0x100071bbea59134f, 0x1000707bd6591354, 0x10006ffbce591357, 0x100065ebdf58d35b,
  0x10006b6bdf58f35c, 0x100070ebdf59135d, 0x100070fbde59135e, 0x1000716be7591362, 0x1a91881670003365, 0x1881670005366000,
  0x1000670007368000, 0x1000880670009369, 0x100088167100936a, 0x1000a6064100336c, 0x100085164000536e, 0x1a6085064100536f,
  0x1850640009370000, 0x1851641009371000, 0x1a58639003373000, 0x1849638005375000, 0x1a59638005376000, 0x1000638007378000,
  0x1000848638009379, 0x100084963900937a, 0x100086065100337b, 0x1000a7065100337c, 0x100084263300337d, 0x1381000632007380,
  0x1382000842632009, 0x138300086c65d003, 0x1384000a7c65d003, 0x1386000a7d65c005, 0x138700086d65d009, 0x1388000854645003,
  0x1389000a64645003, 0x1000a65855644003, 0x100085564400538a, 0x1a6485464500538b, 0x185464400938c000, 0x185564500938d000,
  0x187a66b00338e000, 0x187b66a00338f000, 0x166a005390000a8b, 0x166b005391000a8b, 0x1007392000a8a87a, 0x166a00939300066a,
  0x166b00939400087a, 0x165500339500087b, 0x1655003396000864, 0x165600339a000a74, 0x100539b000a77867, 0x100539c000867656,
  0x100939d000a77656, 0x100339e000866656, 0x100539f00084c63d, 0x10053a000084d63c, 0x13a1000a5c84c63d, 0x13a300085e64f003,
  0x1000a6f85f64e003, 0x100085f64e0053a4, 0x1000a6f64e0053a5, 0x100085e64e0093a6, 0x100086e65f0033a7, 0x1000a7e65f0033a8,
  0x100086f65e0053a9, 0x1000a7f65e0053aa, 0x13ac00065e0073ab, 0x13ad00086e65e009, 0x13ae00086f65f009, 0x13af000876667003,
  0x13b0000a86667003, 0x13b1000877666005, 0x13b2000a87666005, 0x1000a86876667005, 0x10008766660093b3, 0x10008776670093b4,
  0x1000ae86c905b3b6, 0x1ae98d96c805b3b7, 0x18d96c805d3b8000, 0x1ae96c805d3b9000, 0x10006c805f3ba000, 0x10008d86c80613bb,
  0x10008a869905b3bd, 0x1000ab869905b3be, 0x1ab98a969805b3bf, 0x18a869905d3c1000, 0x16980613c2000ab8, 0x16990613c30008a8,
  0x169105b3c40008a9, 0x169105b3c50008a0, 0x169005b3c6000ab0, 0x105d3c7000ab18a1, 0x105d3c80008a1690, 0x105f3ca000ab1690,
  0x16900613cb000690, 0x16910613cc0008a0, 0x168b05b3cd0008a1, 0x168b05b3ce00089a, 0x168a05d3cf000aaa, 0x168b05d3d0000aab,
  0x105f3d1000aaa89a, 0x168a0613d200068a, 0x168b0613d300089a, 0x16b505b3d400089b, 0x16b505b3d50008c4, 0x16b505d3d7000ad4,
  0x10613d8000ad48c4, 0x10613d90008c46b4, 0x105b3da0008c56b5, 0x105b3db0008ac69d, 0x105b3dc000abc69d, 0x13de000abd8ad69c,
  0x13df000abd69c05d, 0x1000abc8ac69d05d, 0x10008ac69c0613e0, 0x10008ad69d0613e1, 0x10008d26c305b3e2, 0x1000ae26c305b3e3,
  0x1ae38d36c205b3e4, 0x18d36c205d3e5000, 0x1ae36c205d3e6000, 0x10006c205f3e7000, 0x10008d26c20613e8, 0x10008d36c30613e9,
  0x10008bc6ad05b3ea, 0x1000acc6ad05b3eb, 0x1acc8bc6ad05d3ed, 0x18bd6ad0613ee000, 0x18bf6ae05b3ef000, 0x16ae05d3f0000acf,
  0x16ae05d3f10008bf, 0x16af05d3f2000acf, 0x10613f3000ace8be, 0x10613f40008be6ae, 0x105b3f50008bf6af, 0x105b3f60008a4695,
  0x105d3f7000ab4695, 0x13f8000ab48a4695, 0x13f90008a5695061, 0x1000ac78b76a605b, 0x10008b76a605d3fa, 0x1000ac76a605d3fb,
  0x1ac68b66a705d3fc, 0x18b66a60613fd000, 0x18b76a70613fe000, 0x18c66b705b3ff000, 0x1ad66b705b400000, 0x18c76b605b401000,
  0x16b705d404000ad7, 0x1061405000ad68c6, 0x10614060008c66b6, 0x105b4070008c76b7, 0x105b4080008ce6bf, 0x105b409000ade6bf,
  0x140b000adf8cf6be, 0x1000ade8ce6bf05d, 0x10008cf6bf06140c, 0x10009307210b340d, 0x1000b407210b340e, 0x10009317200b5410,
  0x1000b417200b5411, 0x1b409307210b5412, 0x19307200b9413000, 0x19317210b9414000, 0x19006f10b3415000, 0x1b106f10b3416000,
  0x19016f00b3417000, 0x16f00b5418000b11, 0x16f10b5419000901, 0x10b941b000b10900, 0x10b341c0009016f1, 0x10b341d0008f86e9,
  0x10b341e000b086e9, 0x141f000b098f96e8, 0x14200008f96e80b5, 0x1421000b096e80b5, 0x1000b088f86e90b5, 0x14230006e80b7422,
  0x14240008f86e80b9, 0x14250008f96e90b9, 0x14260009117000b5, 0x14270009117010b9, 0x14280008f26e30b3, 0x1429000b026e30b3,
  0x142a0008f36e20b5, 0x142b000b036e20b5, 0x1000b028f26e30b5, 0x10008f26e20b942c, 0x10008f36e30b942d, 0x100091c70d0b342e,
  0x1000b2c70d0b342f, 0x1b2d91d70c0b3430, 0x191c70d0b5432000, 0x170d0b9434000b2c, 0x16f50b343500091d, 0x16f50b3436000904,
  0x16f40b3437000b14, 0x10b5438000b15905, 0x10b54390009056f4, 0x10b543a000b156f4, 0x143b000b149046f5, 0x143c0009046f40b9,
  0x143d0009056f50b9, 0x143e00092a71b0b3, 0x143f000b3a71b0b3, 0x1000b3b92b71a0b3, 0x100092b71a0b5440, 0x1000b3b71a0b5441,
  0x1b3a92a71b0b5442, 0x192a71a0b9443000, 0x192b71b0b9444000, 0x19147050b3445000, 0x1b247050b3446000, 0x19147050b5447000,
  0x17050b9448000b24, 0x17070b3449000915, 0x17070b344a000916, 0x17060b344b000b26, 0x10b544c000b27917, 0x10b544d000917706,
  0x10b544e000b27706, 0x144f000b26916707, 0x14500009167060b9, 0x14510008fc6ed0b3, 0x1000b0c8fc6ed0b5, 0x100090e6ff0b3452,
  0x1000b1e6ff0b3453, 0x1b1f90f6fe0b3454, 0x190f6fe0b5455000, 0x1b1f6fe0b5456000, 0x190e6fe0b9457000, 0x191e70f0b3458000,
  0x1b2e70f0b3459000, 0x191f70e0b345a000, 0x170e0b545b000b2f, 0x170e0b545c00091f, 0x170f0b545d000b2f, 0x10b945e000b2e91e,
  0x10b945f00091e70e, 0x10b346000091f70f, 0x10b3461000926717, 0x10b3462000b36717, 0x1463000b37927716, 0x14640009277160b5,
  0x1465000b377160b5, 0x1000b369267170b5, 0x10009277170b9467, 0x100098877910b468, 0x1000b9877910b469, 0x1b9998977810b46a,
  0x198977810d46b000, 0x1b9977810d46c000, 0x198877910d46d000, 0x177811146e000b98, 0x177911146f000988, 0x174910b470000989,
  0x174910b471000958, 0x174810b472000b68, 0x110d473000b69959, 0x110d474000959748, 0x110d475000b69748, 0x1476000b68958749,
  0x1477000959749111, 0x147800095074110b, 0x1479000b6074110b, 0x1000b6195174010b, 0x100095174010d47a, 0x1000b6174010d47b,
  0x1b6095074110d47c, 0x195074011147e000, 0x196875910d47f000, 0x1759111480000b78, 0x173b10b481000969, 0x173b10b48200094a,
  0x173a10b483000b5a, 0x110d484000b5b94b, 0x110d48500094b73a, 0x110d486000b5b73a, 0x1487000b5a94a73b, 0x148800094a73a111,
  0x148900097476510b, 0x148a000b8476510b, 0x148b00097576410d, 0x148c000b8576410d, 0x1000b8497476510d, 0x100097576511148d,
  0x100095c74d10b48e, 0x1000b6c74d10b48f, 0x1b6d95d74c10b490, 0x195d74c10d491000, 0x1b6d74c10d492000, 0x195c74d10d493000,
  0x174d111494000b6c, 0x177310b49500095d, 0x177310b496000982, 0x177210b497000b92, 0x110d498000b93983, 0x110d499000983772,
  0x110d49a000b93772, 0x149b000b92982773, 0x149c000982772111, 0x149d00096c75d10b, 0x149e000b7c75d10b, 0x1000b7c96c75d10d,
  0x100096d75d11149f, 0x100096e75f10b4a0, 0x1b7f96f75e10b4a1, 0x196f75e10d4a2000, 0x1b7f75e10d4a3000, 0x196e75e1114a4000,
  0x195474510b4a5000, 0x1b6474510b4a6000, 0x195474510d4a7000, 0x175710b4a8000b64, 0x175610b4a9000966, 0x110d4aa000b77967,
  0x110d4ab000967756, 0x110d4ac000b77756, 0x14ad000b76966757, 0x14ae000966756111, 0x14af00097676710b, 0x14b0000b8676710b,
  0x1000b8797776610b, 0x100097776610d4b1, 0x1000b8776610d4b2, 0x1b8697676710d4b3, 0x19777671114b4000, 0x197e76f10b4b5000,
  0x1b8e76f10b4b6000, 0x197f76e10d4b7000, 0x197e76f10d4b8000, 0x176f1114b9000b8e, 0x1006e7350a00097f, 0x100021ce7350b000,
  0x150d000007e7250c, 0x1e7250e00021de72, 0x105eecb50f00042d, 0x1000276ecb510000, 0x151200005feca511, 0x1eca513000277eca,
  0x10b6f23514000487, 0x10000b7f22516000, 0x15180002d1f22517, 0x1ecb5210004e1f22, 0x1ecaf23522000e72, 0x1000275e73525000,
  0x1527000485e73526, 0x1e735280002cde73, 0x12cfecb5290004dd, 0x10004dfecb52a000, 0x152c000325e7352b, 0x1ecb52d000535e73,
  0x1537ecb52e000327, 0x1000539f23530000, 0x153300037de73531, 0x1f2353500037fecb, 0x142521553b000381, 0x1219542000008e72,
  0x154a000008e72429, 0x1000060eca47d26d, 0x1000eca47d26f54c, 0x1000eca47d27154f, 0x1000eca47f271550, 0x1060eca481271551,
  0x1eca47d273553000, 0x1eca47f273554000, 0x1eca48527555c000, 0x14d32c555e000060, 0x14d52c555f000f22, 0x12c75600000b8f22,
  0x12c7561000f224d3, 0x12c7562000f224d5, 0x15630000b8f224d7, 0x1564000f224d32c9, 0x1565000f224d52c9, 0x1566000f224d72c9,
  0x10000b8f224d92c9, 0x1000f224d32cb567, 0x1000f224d52cb568, 0x1000f224d72cb569, 0x1000f224d92cb56a, 0x10b8f224db2cb56b,
  0x1f224d52cd56d000, 0x1f224d72cd56e000, 0x1f224d92cd56f000, 0x1f224db2cd570000, 0x1f224dd2cd571000, 0x14dd2cf5770000b8,
  0x12cc2745b1000f22, 0x15344dc48437c324, 0x12ce5b2000e7258c, 0x158e5364de37e326, 0x13803285b3000eca, 0x15ba000f22590538,
  0x15bb00047a26b061, 0x15be00047c26d061, 0x15bf000484275061, 0x15c00004d22c30b9, 0x15c10004d42c50b9, 0x15c20004d62c70b9,
  0x15c30004d82c90b9, 0x15c40004da2cb0b9, 0x15c50004dc2cd0b9, 0x15c60004de2cf0b9, 0x15c700052e31f111, 0x15c8000530321111,
  0x15ca000532323111, 0x15cb000536327111]

def sharedLiveWords_2 : List Nat := [
  0x15cc000582373169, 0x15cd000584375169, 0x15ce000586377169, 0x15cf000588379169, 0x15d000058a37b169, 0x15d100058c37d169,
  0x15d300058e37f169, 0x15d4000275009061, 0x15d50002cd0090b9, 0x15d60002cf0610b9, 0x15d7000325009111, 0x15d8000327061111,
  0x15d90003290b9111, 0x15da00037d009169, 0x15dc00037f061169, 0x15dd000383111169, 0x1e7247b42526b213, 0x12135de000484274,
  0x1274e7247b42726b, 0x126b2135df000484, 0x1484274e7247d427, 0x142926b2135e0000, 0x1000484274e7247b, 0x147d42926b2135e1,
  0x15e2000484274e72, 0x1e7247b42b26b213, 0x12135e3000484274, 0x1274e7247d42b26b, 0x126b2155e4000484, 0x15e5000484274e72,
  0x1484274e7226b217, 0x1e7226d2175e6000, 0x12195e7000484274, 0x1000484274e7226b, 0x1274e7226d2195e8, 0x126b21b5e9000484,
  0x15ea000484274e72, 0x1484274e7226d21b, 0x147d2c326b5eb000, 0x10004de2ceeca4d3, 0x14d347f2c326b5ec, 0x15ed0004de2ceeca,
  0x1eca4d547f2c326b, 0x126b5ee0004de2ce, 0x12ceeca4d34812c3, 0x12c326b5ef0004de, 0x14de2ceeca4d5481, 0x14832c326b5f0000,
  0x10004de2ceeca4d3, 0x14d54832c326b5f1, 0x15f20004de2ceeca, 0x1eca4d34852c326b, 0x126b5f30004de2ce, 0x12ceeca4d54852c3,
  0x12c326b5f40004de, 0x14de2ceeca4d7485, 0x14852c326b5f5000, 0x10004de2ceeca4d9, 0x14db4852c326b5f6, 0x15f70004de2ceeca,
  0x105d4dd4852c326b, 0x15f80004de2ceeca, 0x10b34dd4852c326b, 0x15fa0004de2ceeca, 0x1eca4d547f2c526d, 0x126d5fb0004de2ce,
  0x12ceeca4d54832c5, 0x12c526d5fc0004de, 0x14de2ceeca4d5485, 0x1eca2c326f5fd000, 0x126f5fe0004de2ce, 0x10004de2ceeca2c5,
  0x14d74812c726f5ff, 0x16000004de2ceeca, 0x1eca4d74852c726f, 0x12716010004de2ce, 0x10004de2ceeca2c3, 0x12ceeca2c5271602,
  0x12c72716030004de, 0x16040004de2ceeca, 0x1eca4d94852c9271, 0x12736060004de2ce, 0x10004de2ceeca2c5, 0x12ceeca2c7273607,
  0x12c92736080004de, 0x16090004de2ceeca, 0x14de2ceeca2c3275, 0x1eca2c527560a000, 0x127560b0004de2ce, 0x10004de2ceeca2c7,
  0x12ceeca2c927560c, 0x12cb27560d0004de, 0x160e0004de2ceeca, 0x1f2252d4df31b2c3, 0x12c360f000538328, 0x1328f2252f4df31b,
  0x131b2c3610000538, 0x1538328f225314df, 0x14df31b2c3611000, 0x1000538328f22533, 0x15354df31b2c3612, 0x1613000538328f22,
  0x1538328f2231b2c5, 0x1f2231b2c7614000, 0x12c7615000538328, 0x1000538328f2231d, 0x15354df31f2c7616, 0x1617000538328f22,
  0x1538328f2231b2c9, 0x1f2231d2c9618000, 0x12c9619000538328, 0x1000538328f2231f, 0x15354df3212c961a, 0x161b000538328f22,
  0x1538328f2231b2cb, 0x1f2231d2cb61c000, 0x12cb61d000538328, 0x1000538328f2231f, 0x1328f223212cb61e, 0x13232cb61f000538,
  0x1538328f225354df, 0x1f2231b2cd620000, 0x12cd621000538328, 0x1000538328f2231d, 0x1328f2231f2cd622, 0x13212cd623000538,
  0x1624000538328f22, 0x1538328f223232cd, 0x14df3252cd626000, 0x1538328f2210b537, 0x1f223252cf62c000, 0x1ecb64b000538328,
  0x152e53053252a52c, 0x131a31c31e320322, 0x1484ae864d000110, 0x152ce73652000486, 0x198352e53053252a, 0x100011098895194b,
  0x16c8536670b41653, 0x158e37ef22eca326, 0x12762748d8654000, 0x105b690485656000, 0x1eca6c206063966b, 0x126c27448365d000,
  0x106069d69905d26a, 0x127447f65e000eca, 0x1000eca06026a26c, 0x152e52c52a32965f, 0x1661000110532530, 0x1f225383283262cf,
  0x17206e34d5664000, 0x14d76650000b60b8, 0x10000b60b87206e9, 0x1000f220b84d3666, 0x10b87206e94d9667, 0x16e94db6680000b6,
  0x16690000b60b8720, 0x169168b6c3060481, 0x142ca9066a000eca, 0x171b2ceb4166f000, 0x1f220b87206e96e3, 0x142b2cd009670000,
  0x10b60b86f071b21c, 0x12ce2cc0b3675000, 0x16770002d06e96e3, 0x142a42c422424a59, 0x1633638a58679000, 0x142a00621c42c004,
  0x165ca5900967b000, 0x167c00042a21c666, 0x184367e00021c880, 0x16e96e368500021c, 0x1000f222cc0b8720, 0x10b87202ce4d5687,
  0x137f688000f222cc, 0x193068b000169bb2, 0x168c0002d02cc2ce, 0x100865f667641003, 0x142c00568d000e72, 0x142368e00066a638,
  0x142568f000e72008, 0x1000e72638008003, 0x1000f220b82cf691, 0x19e19d79cf37d692, 0x16940009a89da9c6, 0x16c96904de6b72c3,
  0x191f6990002ceeca, 0x10002d02cc2ce905, 0x16b705e06026b69c, 0x106026d69d000690, 0x169e0006906b505e, 0x16c26ad05e06026f,
  0x169d0602716a0000, 0x1000eca6c96706c2, 0x168a6c263305d6a2, 0x17206a7000486690, 0x16a80005912cc0b8, 0x15912cc2ce0b5165,
  0x12122144276ae000, 0x14296af000e72008, 0x1655008005212214, 0x137e0b56b1000e72, 0x16b20005912cc0b8, 0x16b3000380bf1169,
  0x14d24de644b25b15, 0x166b4dd6b40004e0, 0x12ce6e871a0b3639, 0x12c56b50002d02cc, 0x17066fe0b34de4dc, 0x12c76b6000f220b8,
  0x10b871a0b34de4dc, 0x170e5916b7000f22, 0x100063905e26b721, 0x18d989a37f9a86b8, 0x16b900063966b6c8, 0x12ce2c3b416c8ae8,
  0x16706ba0004e04d2, 0x100063927426b484, 0x167100400221c6bb, 0x17217793296bd000, 0x1767740b616be000, 0x132469174976574d,
  0x1b606bf000328110, 0x152c52a5346916e9, 0x16c000053253052e, 0x131a31c32632095d, 0x16e96c1000328324, 0x1328f22538bb8162,
  0x10001693816c2000, 0x10003285381696c8, 0x1f226717209306ca, 0x12766718d86cb000, 0x16c94d2b406cc000, 0x17206cd0004e0671,
  0x10000b69310b8b41, 0x137d6716381636ce, 0x121c86f8556cf000, 0x14244282156d0000, 0x142c42265664e003, 0x100342465f6d1000,
  0x1e7200866a65664e, 0x1424426a8a6d2000, 0x137d6d300042c422, 0x16d400067163866b, 0x10006716c9328988, 0x132632031c31a6d5,
  0x174d772328110324, 0x16906e90b36d6000, 0x1f2265e0b870f717, 0x14dc4d82c96d9000, 0x1000f224de4d24da, 0x14d24da4dc4d86da,
  0x12c42c22ca0b82cc, 0x16db000f224de2ce, 0x12ce26a4de2742c3, 0x14220056de000eca, 0x16df00042c66a64e, 0x16f5705717b2f0b3,
  0x10002d06446b770e, 0x14de0b22ce2cc6e0, 0x1f2265f70e6e8721, 0x17214de2cd6e1000, 0x126f6e2000f22671, 0x1abc05d6ad37f168,
  0x137f6e300005e060, 0x105d2706ad26a6b5, 0x1eca060272274abc, 0x137e9cf6e50006b7, 0x12c96e600070e65e, 0x10000b671a4d80b2,
  0x1b152c62ca4dd6e7, 0x10002c8f229042c4, 0x10b99042c4b156e8, 0x18a86e90002c8f22, 0x127627426a270272, 0x19318f23816ea000,
  0x13285386ed0000b9, 0x16ee000720f226e9, 0x12c62ca2ce6328f3, 0x16ef0002d02c22c4, 0x147c270274482272, 0x106026a26c05d47a,
  0x142437f6b56ad426, 0x16b700342c422eca, 0x10b8b086e96f0000, 0x187a6f20000b68f8, 0x11696f300021c848, 0x10036f400037e772,
  0x100063921c65d65f, 0x1e7200842621b6f5, 0x13810b42c96f8000, 0x195098395891e931, 0x169926b6f90000b6, 0x16fa00005e6b7690,
  0x1e72008639212214, 0x16396402156fb000, 0x10616fc000e72008, 0x127669026a6996b7, 0x1060eca2756fd000, 0x1060eca47b6fe000,
  0x16390086406ff000, 0x1a59700000e72851, 0x170100042c422424, 0x1b93951110983165, 0x1326951983702000, 0x1538703000328324,
  0x132672170f31b6e8, 0x16a605d704000537, 0x127626a26c2746ae, 0x12766c9061706000, 0x126c26e6b7707000, 0x1eca06048405b26a,
  0x148447e273708000, 0x1539709000eca060, 0x1000b86b93168381, 0x170f2cc6f50b370a, 0x10b870b0002d02ce, 0x16c371a6fe66b0b2,
  0x12cc0b970c000f22, 0x10002d02ce6e871a, 0x16c371a66b2cb70d, 0x170e000f220b80b3, 0x171a2ca4de4dc92b, 0x1000f220b80b32cc,
  0x12ca2c62c84d570f, 0x10003810b80b32cc, 0x171a96c95c10b710, 0x14dee73f223810b8, 0x110c10a7110006c3, 0x1164162712000110,
  0x131c322713000168, 0x132032631a31e324, 0x137e380714000328, 0x137c37838237237a, 0x1536715000376374, 0x153053452a52c538,
  0x1bf171600052e532, 0x1bf0779717000778, 0x1000748bc1718000, 0x171a000bc0749719, 0x174171b000740bb9, 0x1758bd171c000bb8,
  0x100073abb371d000, 0x171f000bb273b71e, 0x1bc5720000764bdd, 0x1bc474d72100074c, 0x1000772beb722000, 0x1724000bea773723,
  0x175f72500075cbd5, 0x1744bbd726000bd6, 0x1000756bcf727000, 0x1729000bce757728, 0x176772a000766bdf, 0x176ebe772b000bde,
  0x10009e016372c000, 0x172e000bf016372d, 0x172f000bf01659e0, 0x11637300009e1169, 0x1bc01637310009b0, 0x1bc01659b0732000,
  0x10009b1169733000, 0x1000163bb99a9734, 0x17360001659a9735, 0x1169737000165bb9, 0x1bd01637380009a8, 0x1bd01659c0739000,
  0x1bb31639a373a000, 0x10001659a373b000, 0x173d000165bb373c, 0x116373e0009a2169, 0x1bdc16373f0009cc, 0x1bdc1659cc740000,
  0x10009cd169741000, 0x17430009b4163742, 0x1165744000bc4163, 0x1169745000bc49b4, 0x19dbbeb7460009b5, 0x11659db747000163,
  0x1000165beb748000, 0x174a0009da169749, 0x116374b0009c4163, 0x19c416574c000bd4, 0x19c516974d000bd4, 0x1bd71639c774e000,
  0x10001659c774f000, 0x1751000165bd7750, 0x11637520009c6169, 0x1bbc1637530009ac, 0x1bbc1659ac754000, 0x1bcf1639bf755000,
  0x10001659bf756000, 0x1758000165bcf757, 0x11637590009be169, 0x1bde16375a0009ce, 0x11659cebde75b000, 0x10009cf16975c000,
  0x175e0009d616375d, 0x1be675f000be6163, 0x11697600001659d6, 0x152b31b7610009d7, 0x152b31d762000110, 0x111052d31d763000,
  0x100052d31f764000, 0x176800052b321766, 0x1769000110531321, 0x132376b00052d323, 0x153332376c000531, 0x152b32576d000110,
  0x100052d32576e000, 0x177000052f32576f, 0x1325771000531325, 0x1325535772000533, 0x152b327773000110, 0x100052d327774000,
  0x177600052f327775, 0x1327777000531327, 0x1535327778000533, 0x1327537110779000, 0x100052b32977a000, 0x177c00052d32977b,
  0x132977d00052f329, 0x153332977e000531, 0x100053532977f000, 0x178200058d37f781, 0x138178300058d381, 0x12c20b578500058f,
  0x12cee73f220b871a, 0x171a2c27860004de, 0x12cee73f223810b8, 0x110b7870006c34de, 0x176f75d326328b93, 0x12c3789000324772,
  0x10000b67176e80b8, 0x14de2ce6e8e7378a, 0x16c3f2271a705717, 0x166b65421378b000, 0x121578c000006008, 0x100000600866b666,
  0x1000486671ae878d, 0x10007212cd0b9790, 0x16c9e72111320791, 0x100098832832231e, 0x131e320322111792, 0x1000779328e726c9,
  0x13255340b5538793, 0x17940002cd4df328, 0x17960006e3bb3381, 0x16b769026a0606c2, 0x1000eca6b569d6ad, 0x14df53910d37f797,
  0x1798000eca0b5163, 0x11634df53932510d, 0x1000eca0b5380168, 0x10053252ce66a799, 0x153942c10b37d422, 0x179a0000b51632d0,
  0x110b37d422005325, 0x10b5163f2253942c, 0x132777298379b000, 0x10000b54df53910b, 0x111074032469179c, 0x10000b51634df539,
  0x169026a26c05d79d, 0x169969d6ad060639, 0x127405b79e000eca, 0x100027669d6ad6bf, 0x111010b32426f79f, 0x10000b51634df539,
  0x169d26e32437d7a0, 0x111005d3270606ad, 0x10000b51634df539, 0x15393813246917a1, 0x10000b51634df110, 0x12702722748a07a2,
  0x110b7a300027626e, 0x176776f328740326, 0x177974976574d75d, 0x17a40006911106e9, 0x132832631a31c52f, 0x131c5337a5000110,
  0x116332632810d31a, 0x131a31c5317a6000, 0x111075d32632810d, 0x164565f0037a7000, 0x16b705d7a800021c, 0x142c6456c26556a6,
  0x1000eca63800621c, 0x100021c85486e7a9, 0x10006e91623817aa, 0x16911623801687ab, 0x131a9887ac000633, 0x132432832632031c,
  0x132832610b7ad000, 0x17ae000773741324, 0x1773741324328326, 0x10b37b0000110778, 0x12d06e971b2cc2ce, 0x16e967071b7b1000,
  0x16f070c6f470e009, 0x17b2000f227206c8, 0x100016838037c37e, 0x100016837d0097b3, 0x100042c422a537b4, 0x1842008a526337b5,
  0x13269887b6000006, 0x11117b7000671328, 0x1000165328326324, 0x1b613283263247b8, 0x100016576774975d, 0x174953410c3257b9,
  0x13271117bd000640, 0x110d7c0000740b60]

def sharedLiveWords_3 : List Nat := [
  0x1f2238073a6e3590, 0x16be6b405a7c2000, 0x1eca749060111327, 0x16c348005b7c5000, 0x100048666a47a691, 0x100027627489b7cb,
  0x12d06322ce8f37d5, 0x137d0034257d8000, 0x127405d7da000168, 0x12766906ae6a626a, 0x138037d0037dd000, 0x17de0000b9931168,
  0x17df00037d005165, 0x100048663247aaab, 0x177959076710b7e0, 0x17e10000b9931380, 0x191e2cc27405d483, 0x10000b92d0eca8f9,
  0x110db989a91637e2, 0x1000720f223806e9, 0x16e36e910d1657e3, 0x17407e4000f22380, 0x1f226e910d380590, 0x11639a837d7e6000,
  0x19899502cf7e7000, 0x16900b910d328539, 0x191e7e900016337f, 0x12d08f82cc2ce2c8, 0x1b9837f2c77eb000, 0x1eca3802c82c4720,
  0x11630b910df222ce, 0x12ca2c42cc7ed000, 0x12ceeca3800032c8, 0x10001630b910d539, 0x110d32537f6397ee, 0x10080037f0000163,
  0x10b910d5392ce325, 0x167137d7f1000163, 0x17f200016310d325, 0x12cc3800b95392ce, 0x17f300016310d325, 0x110d32537f6712cf,
  0x10080057f4000163, 0x100016310d32537f, 0x137f003a8b2197f5, 0x17f600016310d325, 0x132537f008212214, 0x126a7f700016310d,
  0x16b706005d6446c2, 0x1000eca37f6b56ad, 0x100821542626b7f8, 0x100016310d32537f, 0x164465426a4857f9, 0x137f6ad69d06005d,
  0x12737fa000168eca, 0x17fb000eca060484, 0x106005d26a484271, 0x17fc000eca69969d, 0x169d06005d26a484, 0x137f6996b56ad6b7,
  0x16670037fd000eca, 0x180000021c645655, 0x171a71770f7212ce, 0x163969166b6e86f5, 0x1168801000f22671, 0x100000538037e162,
  0x111010d326320802, 0x100016300537d328, 0x13281106ad0b9804, 0x169116300538037d, 0x12d02ce930805000, 0x14dc901807000671,
  0x12c20b54de8f84d4, 0x1f220b82cc6f5705, 0x167169116380b000, 0x180c00037d0b82cc, 0x100042c422424a8a, 0x1691162380168811,
  0x116937d81300037c, 0x18f2b026e381a000, 0x14db81b0000b60b8, 0x181c000f220b8720, 0x1000f220b87204d9, 0x100000800667081d,
  0x16386e96e28f3826, 0x126d829000f220b8, 0x10606ae6a605b484, 0x126a47d82a000eca, 0x1000eca27427226c, 0x127226c26a8d282b,
  0x126a82c000276274, 0x10606c205b48426c, 0x147cae282d000eca, 0x183000048647a484, 0x1000eca6c8ae9060, 0x1eca68a6c8484831,
  0x168ae72061832000, 0x10b82cd835000276, 0x10b66e2721670633, 0x14d84dab08836000, 0x14e04d24dc6914d6, 0x1e72633008841000,
  0x17216c90b9843000, 0x10002d00096e871a, 0x168b0b82cc0b5844, 0x1f226336e26e871a, 0x12c62c44db847000, 0x12740b82cc0b34de,
  0x1848000f2248571a, 0x10b82cc0b34dc4de, 0x148571a7066fe274, 0x147aaab850000381, 0x168b851000484486, 0x100006005e89aaaa,
  0x1329864000111863, 0x1bf1b99720866000, 0x153832786800037d, 0x110d0b586c000536, 0x100037d6395392ce, 0x132032432695d873,
  0x174910b87500031a, 0x132695c32431c76f, 0x100395c31d877000, 0x142987800037d165, 0x164e21621821a644, 0x10b587900021c003,
  0x137e58e6e2326536, 0x12cf87a00068beca, 0x197787c000061f22, 0x165e21621821a326, 0x187d00037d165003, 0x116510d325b6c95c,
  0x16f50b387f00037d, 0x10002d065e2ce70f, 0x100006168b37d882, 0x116538110b6f0883, 0x110b716884000539, 0x1886000539165381,
  0x1000b5a98816410b, 0x188c000bf116988b, 0x110d1653819769ce, 0x196c70488d000539, 0x100053910d165381, 0x116858e3269a2893,
  0x168b37ceca0b5536, 0x110d58e326894000, 0x1eca6c80b5536168, 0x189500068b37c539, 0x153910d1633816e9, 0x12c24d42ca897000,
  0x16f57057174de8f8, 0x165e0b80b570f6f1, 0x189a000f222ce003, 0x165e16810b3816e3, 0x137f8a200068b539, 0x18a300068b6c8168,
  0x15396441683819a3, 0x116310b8a400068b, 0x13268a50006446c8, 0x11680b89a2536721, 0x137c0b62ceeca6c8, 0x170f0b38a600068b,
  0x12ce6716c87216f5, 0x12cc92a8a7000f22, 0x10002d02ce2c22c4, 0x16e26e871a0b58a9, 0x100068bf222ce671, 0x106168b5390038ad,
  0x10b34df6c28b1000, 0x100053932777310d, 0x110b1653819b48ba, 0x16f571a8bf000539, 0x16706e870f6e2721, 0x18c300068bf222ce,
  0x165563d00500886f, 0x171b8c4000645e72, 0x153916338110b983, 0x12ca2cc6e88c5000, 0x17170b80b52c82c6, 0x18c70000b62d02ce,
  0x116338110b9516e9, 0x13256328ce000539, 0x18cf00032677873b, 0x174c76632500910d, 0x132410b7418d1000, 0x100037c53932637e,
  0x152e5305326e98d9, 0x110d691534381163, 0x15359829508dd000, 0x17176e831d8de000, 0x1f222ce7216f570f, 0x131e2cd8e4000538,
  0x1f2232632431a31c, 0x16410038e6000538, 0x1000e72008638645, 0x1b6052e3205368ea, 0x176574d75d767534, 0x110deca2ce37e58e,
  0x131a31c8f0000538, 0x110d163534b60536, 0x1b605368f2000538, 0x12ce37e58e163534, 0x18f700053810deca, 0x12ce37e58e4de536,
  0x16388f8000538eca, 0x100866a64163d65f, 0x131a7728fe000e72, 0x110d74d31c326324, 0x1000538327903000, 0x12cef222c231b905,
  0x10b9721908000538, 0x10b99090002ce2d0, 0x190a0002ce6e8381, 0x1000538f225362cd, 0x100053853632590b, 0x12c22c82c48f990c,
  0x190f0002ce2d02cc, 0x153452e53053231d, 0x1532910000538536, 0x14df0b353452e530, 0x1f2210b381165536, 0x15339110005382ce,
  0x110b77275e4df324, 0x19120005382cef22, 0x17727564df324531, 0x10005382cef2210b, 0x110b7564df52f913, 0x19190005382cef22,
  0x1000008e72639640, 0x12cc0b34dc92b920, 0x1000f220b871a4de, 0x11650b34dd958924, 0x192500038110b325, 0x10080b34dd66a2c7,
  0x100038110b325165, 0x10b34dd66a2c9926, 0x138110b325165008, 0x11650b32c292b000, 0x1324f223812ce2cc, 0x147c05b92c00010b,
  0x169d69948647a484, 0x153410b16392f000, 0x100053852c530536, 0x1ecb93c00006193a, 0x193e00005f93d000, 0x100048793f000277,
  0x1275941000f23940, 0x194300047b942000, 0x10002d19440000b7, 0x18d89460004e1945, 0x194f00089b947000, 0x100010d6e9380bb8,
  0x132448437f163954, 0x138116295e00010d, 0x14dc1684de2c50b8, 0x12c5381163960000, 0x100010d3242ce0b8, 0x100010d324e73968,
  0x116293137e16896a, 0x196c0000060b9380, 0x196e00010d721169, 0x100068a3809e16c8, 0x168a6c9485ae896f, 0x1327691970000e72,
  0x197100010d16337f, 0x12cf16353998937f, 0x197300010d3240b9, 0x16e39740002cf538, 0x100010d3240b92cf, 0x12cf002720381975,
  0x132797600010d0b9, 0x100010d3240b92cf, 0x100026a2708ad97b, 0x10b92ce6902c397e, 0x116837f37d982000, 0x1000e720b9931380,
  0x14221630059a9983, 0x198400010d32437f, 0x131e320322326950, 0x169031d985000324, 0x198800010d37f163, 0x132437f16331a690,
  0x16c226a98900010d, 0x16b56ad6b705d003, 0x100042c37f422485, 0x10002ce2cc8f398b, 0x137f6706e316398c, 0x100010d324720380,
  0x100010d3240b998e, 0x13811635399db98f, 0x19da37f99000010d, 0x12cc9910001639a8, 0x12c46f570f2c271a, 0x15396e39920000b8,
  0x167099300010d381, 0x18420b87212cd6e2, 0x165e485994000006, 0x19950006b769c645, 0x100326a6b76ad6b5, 0x12cd4df0b56906c2,
  0x1a6599600021c6f5, 0x100042c422424428, 0x10b505b485644998, 0x19990006f52cd4df, 0x14df0b500305b485, 0x100021c6f570f2cd,
  0x16c200342426a99a, 0x12cd4df4220b5690, 0x1000e7270d6f570f, 0x171a2cd00866a99c, 0x10b83811635396e8, 0x12cd99e000324e72,
  0x166b99f000324538, 0x1e7226b638ae2008, 0x100005c05a9a0000, 0x10000b80b40b29a1, 0x19a300010a10c9a2, 0x127027226e26c26a,
  0x12c42c82c69a4000, 0x10002ce2cc2ca2c2, 0x131a31e3203229a5, 0x19a600032431c326, 0x148047e48248447c, 0x14d24de4d49a7000,
  0x10004da4dc4d84d6, 0x19a90006c805d9a8, 0x147d9aa00068b05b, 0x12c54d59ac00026d, 0x14d52c99ad0000b8, 0x10004d72c99ae000,
  0x10000b82c94d99af, 0x19b10004d52cb9b0, 0x12cb9b20004d72cb, 0x12cb4db9b30004d9, 0x12cd4d79b50000b8, 0x10002cd4d99b6000,
  0x19b80002cd4db9b7, 0x19b90000b82cd4dd, 0x131b9ba0002cf4dd, 0x15333239bb00052b, 0x10003255359bc000, 0x19be0003275379bd,
  0x12cc4dce72534484, 0x19bf00037c32458c, 0x158e2ce53637e4de, 0x15905389c0000326, 0x14842159c4000380, 0x12179c500026be72,
  0x19c600026be72484, 0x1000484e7226d217, 0x126be724842199c7, 0x1e7226d2199c8000, 0x148421b9c9000484, 0x121b9ca00026be72,
  0x19cb000484e7226d, 0x12c326b4de4854d5, 0x14de4dd9cc0002ce, 0x105d2ce4852c326b, 0x10b34de4dd9cd000, 0x100026b2ce2c3485,
  0x12c52ce4de26f9cf, 0x12ce4de2719d0000, 0x14de2719d10002c5, 0x14d99d20002ce2c7, 0x14de2ce4852c9271, 0x12c54de2739d3000,
  0x14de2739d40002ce, 0x12739d50002ce2c7, 0x19d90002ce4de2c9, 0x14df10b5373252cd, 0x1484ae89da000538, 0x166b48505b9db000,
  0x19dc0006906396c2, 0x126a69969d05d483, 0x126c47f9dd00026c, 0x10b84d39de00026a, 0x10b871b6e99df000, 0x10006e3b417202ce,
  0x12cc6e36e97209e0, 0x12cc9309e10000b8, 0x10b82cf9e20002ce, 0x16b74de6909e3000, 0x19e40006c92ce2c3, 0x10002cc2ce91f905,
  0x100026b6b76909e5, 0x10006b569026d9e6, 0x10006ad6c226f9e7, 0x16c26c969d2719e8, 0x14de6449e9000670, 0x19ea0004d2b25b15,
  0x16390b371a2cc4dd, 0x19eb0002ce66b6e8, 0x16fe7060b34dc4de, 0x16c89ec0000b82c5, 0x14d22ce2c3b41ae8, 0x126b6706399ed000,
  0x1740b619ee000484, 0x176576774969174d, 0x132095d9ef000324, 0x100032631c32431a, 0x1162bb85386e99f0, 0x10001695389f1000,
  0x16c94d2671b409f2, 0x10b8b417209f3000, 0x16719889f4000931, 0x131c3209f50006c9, 0x174d77231a326324, 0x10b869065e9f6000,
  0x10000b36e970f717, 0x14d24d84dc4de9f7, 0x14da0b82cc2ca2c4, 0x126a9f80002ce2c2, 0x19f90002ce2c34de, 0x171770e705644b2f,
  0x19fa0006f56b70b3, 0x12ce6e865f72170e, 0x19fb0002cc4de0b2, 0x126a05d27237fabc, 0x10006b76b52706ad, 0x171a0b24d82c99fc,
  0x12c64ddb159fd000, 0x10009042ca2c42c8, 0x127027226a8a89fe, 0x17205386e99ff000, 0x137f47c426a00000, 0x12702724246b726c,
  0x142226a6ad05d482, 0x1a010000036b542c, 0x10008f80b8b086e9, 0x1b93165951983a02, 0x16b705b484a04000, 0x1a0500026a26e26c,
  0x170f6f52ce2cc0b3, 0x10b26c36fea06000, 0x1a0700071a0b866b, 0x12ce6e80b92cc71a, 0x171a6c32cba08000, 0x1a0900066b0b30b8,
  0x132476f326772b93, 0x12c3a0a00010b75d, 0x1a0b0007170b86e8, 0x12cda0c000671ae8, 0x15385344df3250b5, 0x153937f4dfa0d000,
  0x1a0e0001630b510d, 0x116853910d0b5163, 0x1a0f0003253804df, 0x132566a5390b510b, 0x100542242c2ce37d, 0x137d005a10000163,
  0x110b42c422325539, 0x1691a110000b5163, 0x11630b53245394df, 0x126a26ca12000740, 0x169963969005d6ad, 0x105b6bfa1300069d,
  0x126fa1400069d6ad, 0x14df5393240b510b, 0x14df37da15000163, 0x132705d0b569d6ad, 0x100016326e539324, 0x13245390b5691a16,
  0x1a170003811634df, 0x100027226e8a0270, 0x176f74069110ba18, 0x174976532675d767, 0x1a1d0006e977974d, 0x132631c324320988,
  0x1773741a1e00031a, 0x1a1f000326778324, 0x17200096706e971b, 0x16c870e6f070c6f4, 0x13806e373aa21000, 0x18f3a2200010d590,
  0x16a6a230002ce632, 0x100069026a05d6ae, 0x1a25000632aaba24, 0x116310db986e99a9, 0x16e9a26000720380, 0x100038010d6e3165,
  0x12c82ce91e8f8a27, 0x137f644a280002cc, 0x105d6ad26a6c26b7, 0x137f654a290006b5, 0x169d64426a6ad485, 0x1273a2a00016805d,
  0x1484271a2b000484, 0x100069969d05d26a, 0x126a69d37f484a2c, 0x16b56996b705d6ad, 0x12ce66b639a2d000, 0x16f57216e871770f,
  0x1a2e00067169171a, 0x132616300537d320, 0x1671930a2f00010d, 0x14dc4dea300002ce, 0x10b57058f84d42c2, 0x10000b82cc6f5901,
  0x18f20b8b026e3a31, 0x10b87204d9a32000, 0x16e26e9638a33000, 0x16a6a340000b88f3, 0x100026d05b4846ae, 0x18d227226c26aa36,
  0x126c05b484a37000, 0x147ca3800026a6c2, 0x16c8a39000ae2484, 0x16c8484a3a000ae9, 0x14dcb08a3b00068a, 0x14d26914da4d84d6,
  0x171a6c9009a3c000, 0x1a3e0006e87210b9]

def sharedLiveWords_4 : List Nat := [
  0x10b82cc4857066fe, 0x13814de0b34dc71a, 0x1000484aaba3f000, 0x1a4100068baaaa40, 0x16f52ce70f0b365e, 0x12c24de65ea43000,
  0x17170030b54d48f8, 0x16f50b870570f6f1, 0x192aa440002ce2ca, 0x10002ce2c42cc2c2, 0x171a72167068ba45, 0x16e82ce6f570f6e2,
  0x10b86e82caa46000, 0x10b57172cc2c82c6, 0x16e831da470002ce, 0x12ce7216f5717538, 0x132037ea4800070f, 0x152e76753453610d,
  0x12ce74d58e765538, 0x14dea4a000b6075d, 0x15382ce53658e37e, 0x12ce2c231ba4b000, 0x12ce721a4c000538, 0x15362cda4d0000b9,
  0x12c88f9a4e000538, 0x10002ce2cc2c22c4, 0x116553210b536a4f, 0x138152e5340b34df, 0x1a500005382ce530, 0x175e4df32410b533,
  0x1a510005382ce772, 0x17564df32410b531, 0x1a520005382ce772, 0x12ce7564df10b52f, 0x12cc92ba53000538, 0x10b871a4de0b34dc,
  0x10b316510ba54000, 0x12c23243812ce2cc, 0x169947c484a55000, 0x1484a5600069d05b, 0x142242421621821a, 0x1a57000e7226bae2,
  0x1638ad7adfae2008, 0x174d32631a26b535, 0x1a5c00010d324749, 0x105b26e270690537, 0x176574d32631a26a, 0x1a5e00010d324749,
  0x132432695031e959, 0x1638641009a60000, 0x1426a61a6100021c, 0x1a6200042c422424, 0x121764f6a605b26d, 0x16a605ba63000e72,
  0x16bf6c266b21764f, 0x1a65000e7226a6b7, 0x100026a6c26a605d, 0x163865d008215a68, 0x1212009a6d000006, 0x1a7600021c638667,
  0x16ae6a62c270f6f5, 0x171a7066fe6906c2, 0x1000e720b86e86e2, 0x16906c269d6b7a77, 0x169d6b64dfa78000, 0x1a790000b870f6f4,
  0x171a2c270f4deb2e, 0x10b5a7a0000b86e8, 0x16e871a2c24de4d8, 0x12cc4dca7c0000b8, 0x13811622c24de0b3, 0x169926aa7d0000b8,
  0x1a810006906c269d, 0x17172c24dd638009, 0x121c0b86e271a706, 0x153995c6f4a83000, 0x1a8800010d381165, 0x10000b84de4d82cd,
  0x100010d324381a8f, 0x1000324326988a98, 0x132632016337ea99, 0x1a9d00010d32470e, 0x110d38070e16831b, 0x1bdfb8770ea9f000,
  0x170f538aa0000380, 0x13242ce3800b3bc5, 0x19da2cd71baa1000, 0x10003804df0b3168, 0x19be65f64137daa2, 0x1000e721689d79da,
  0x16a66ae69d6b7aa9, 0x1327691aab000690, 0x1aae00010d380163, 0x14855392cd8be6af, 0x110d4df0b316337f, 0x165f004645aaf000,
  0x14df0b3ab7000e72, 0x1982ab800010d324, 0x132431a32632031c, 0x19b100437dab9000, 0x1aba0001689a89b5, 0x116537e6b670e381,
  0x1380abb00010b4de, 0x116816237e9b59b1, 0x19b59b137dabc000, 0x1538abd000168165, 0x13240b23816e871a, 0x171a7170b8abe000,
  0x1ac10000b24de6e8, 0x1ac20006906bf26b, 0x15392ce0b971a6e8, 0x100010b168162380, 0x16a605b26a484ac3, 0x126dac40006c26ae,
  0x132416531a37f05b, 0x105b69cac500010b, 0x110b32416595037f, 0x169d32626aac6000, 0x1324165b6137f05b, 0x16c269005dac8000,
  0x10b993137eaca000, 0x1acb000168162380, 0x15392ce0b937fb61, 0x100010b324165380, 0x192a26a4858a1acd, 0x12ce0b969005b8f9,
  0x18a02c5ace0004de, 0x10b9acf0004de2ce, 0x11681623805392ce, 0x1ad000010b3244de, 0x1ad20004de0b82cd, 0x13805392ce0b52c5,
  0x110b3244de168162, 0x13806b637ead3000, 0x1ad400010b168162, 0x132695c00600837d, 0x110b32416816576f, 0x132695c749ad5000,
  0x12ce0b80b52cc76f, 0x100010b324165539, 0x19b576f9b14deada, 0x13241621683266b6, 0x169d8a1adf00010b, 0x10b326a2cd641645,
  0x10004df6e87066fe, 0x100026a26c8d2ae0, 0x116538153970eae2, 0x126c47dae300010b, 0x126c005ae500026a, 0x126a2cd69969d4df,
  0x10006e871a6fe0b3, 0x16e80b32ce539ae6, 0x110b3241654df381, 0x169d69905bae7000, 0x1657535ae800026a, 0x116532631a32066b,
  0x1537ae900010b324, 0x1690b8731a32069d, 0x100010b324165326, 0x126a69d6b505baea, 0x165664e005aeb000, 0x1381aec00042c638,
  0x1324b6810b1659d7, 0x1645b8e10baed000, 0x1b6865eb84b7cb86, 0x1af9000324168640, 0x137c1629cf9b5380, 0x105b638b04000168,
  0x10056c26ae6a626a, 0x1000535b1000042c, 0x1327b1a000169b18, 0x137c3806906c210b, 0x1324b61691b23000, 0x105bb2e00037f163,
  0x16996b748426a6bf, 0x16f5538324b30000, 0x169c6b738110b165, 0x1b320006c96e8690, 0x138116510b538536, 0x14deb340006e837e,
  0x10b871a70f7176f5, 0x12cdb370006e82ce, 0x1b3800010b0b8538, 0x10b871a2cc6f570f, 0x170fb3c0006e82ce, 0x12cc1624de6e865e,
  0x1b3d0003810b871a, 0x15370041624de9b4, 0x110b3810b82cc325, 0x19b4b410006e8165, 0x100016510b37f537, 0x110b380162537b42,
  0x1484b4500037c165, 0x137f32669d95c324, 0x1b4a00069016510b, 0x1e7221221448426b, 0x105d26a6c2b50000, 0x1539b93b52000484,
  0x100037c16310d6c3, 0x19c59cf26a37fb53, 0x148405d9b19cd9b5, 0x16c20b84dfb5e000, 0x132416353974071b, 0x14d84dcb61000691,
  0x12c24de0b58f84d4, 0x10006f16f57050b8, 0x110d32737f76eb7c, 0x17050b3b7d000165, 0x100010d3246f5644, 0x170e6b765f0b2b7e,
  0x10006e80b87212cc, 0x12ce2cc2c20b5b7f, 0x1009b920006e871a, 0x1b95000670b93000, 0x1000988b960006c8, 0x132537c6389cfb9a,
  0x100038016237f10b, 0x10b9bab00068bba4, 0x1bad0004d3bac000, 0x1000720bb00002cf, 0x195c63865f645bb1, 0x116531a3203260b5,
  0x1bb700010b5392cd, 0x12cd6e86f5003639, 0x1690982327bc0000, 0x1638bca00095d977, 0x1b93325645005641, 0x1165bd300010be72,
  0x19a8bd9000380163, 0x1bda0003801639da, 0x170f7176396900b3, 0x14df6f56f170d705, 0x10034249cfbe4000, 0x19be6900b566a6c2,
  0x10002cd6f53809c6, 0x100010b5392cdbe8, 0x116565f00437dbf2, 0x165e9b59cfbf6000, 0x10b3bf9000380162, 0x1c0000010b539165,
  0x16c26ae6a626a005, 0x1324977c09000690, 0x100032631c31e322, 0x16ae6a66456b7c0a, 0x14dcc130006906c2, 0x10b58f82c24d44de,
  0x10002cc6f16f5705, 0x16b705d639690c16, 0x10006996b569d6ad, 0x1c2200010b37fc1c, 0x110b38153971a6e8, 0x1381b92539c23000,
  0x16e9c2400010b691, 0x100010b691381326, 0x1381b93324538c27, 0x16c2c2d00010b691, 0x1c2e000691638005, 0x100010b691638005,
  0x16e8325381641c31, 0x16380035372cc165, 0x121a165c3600010b, 0x16c3b9371b216218, 0x1c3c00010b004003, 0x10000b52cc71a6e8,
  0x110b691638539c45, 0x1691638163c46000, 0x1638381c4a00010b, 68720572049]

def sharedLiveWords : List Nat := sharedLiveWords_0 ++ sharedLiveWords_1 ++ sharedLiveWords_2 ++ sharedLiveWords_3 ++ sharedLiveWords_4

noncomputable def sharedLiveEntries : List (List Nat) :=
  decodeF (unpack 12 sharedLiveWords)

def replayMask : List Nat → Nat
  | [] => 0
  | word :: words => Nat.lor word (Nat.shiftLeft (replayMask words) 60)

def selectReplayEntries : List (List Nat) → Nat → List (List Nat)
  | [], _ => []
  | entry :: entries, mask =>
    let remaining := selectReplayEntries entries (Nat.shiftRight mask 1)
    if Nat.land mask 1 = 1 then entry :: remaining else remaining

noncomputable def c_B1 : List (List Nat) :=
  selectReplayEntries sharedLiveEntries (replayMask [
  0xfffffffffffffff, 0xfffffffffffffff, 0xfffffffffffffff, 0xfffffffffffffff, 0xfffffffffffffff, 0xfffffffffffffff,
  0xfffffffffffffff, 0xfffffffffffffff, 0xfffffffffffffff, 0xfffffffffffffff, 0xfffffffffffffff, 0xfffffffffffffff,
  0xfffffffffffffff, 0xfffffffffffffff, 0xfffffffffffffff, 0xfffffffffffffff, 0xfffffffffffffff, 0xfffffffffffffff,
  0xfffffffffffffff, 0xfffffffffffffff, 0xfffffffffffffff, 0xfffffffffffffff, 0xfffffffffffffff, 0xfffffffffffffff,
  16777215])

noncomputable def c_B2 : List (List Nat) :=
  selectReplayEntries sharedLiveEntries (replayMask [
  0xf7fffeffeefffff, 0xbeff7ff7ebfbffb, 0xffffebffbfffbff, 0xfeff7adffffffe5, 0xfd7f9ff7fdf7803, 0xfff1fffffbb7a57,
  0xfdf3ffffbf7dfff, 0x7fffffc1fffefff, 0xffffbfffb7f9ff7, 0xfbfffffffdf7fdf, 0xd3fffffffffffff, 0xbfe7fff7ffff3ff,
  0x7fffd7fffffffff, 0xfffeffbfffffff5, 0xdd7ffff5ef3bf9f, 0xbefc7efcff9fdff, 0xffffbdfbddcefdf, 0xfefffff390ffff,
  0xff9fc7fffd441df, 0xf39212ff7ffffff, 0xdefdffcfdd77fff, 0xfffe7ffbf7bffff, 0xffff7eeefffe7ff, 0xffffffcfff03fff,
  0xfffffffff3f969d, 9007199254740991])

noncomputable def c_B3 : List (List Nat) :=
  selectReplayEntries sharedLiveEntries (replayMask [
  0xf7ffbeffecfffff, 0x16f54f86cbe07da, 0xffefeb3fbfdfae7, 0xfedf7adffffffe5, 0xfd7f9ff7fcf3003, 0x9fb1fffffbb6a57,
  0xfdf3ff7c3f7dfef, 0x3fffffc1fffe7f7, 0xffffbb23b7e8777, 0xf3e1fff3fdf7edf, 0x81fffe7fffffd7b, 0xbfa7fff7ffff01c,
  0x47cf17ffffeff7f, 0xf79e7b9ee3e7ce1, 0xdd7ffff5af33f9f, 0xb6fc7efcbf9fdff, 0xfbdfbddcefdf, 0xfe3ffee110e467,
  0x3f17c6affd4015f, 0xf39210e24e11200, 0xde7dffcfdc77dff, 0xfffe5ff1f5304fd, 0x41ff7eeefffe7ff, 0x5fffffcf6503bff,
  0xbffffffab3f161d, 0xfe48dfdcfbfbdff, 0xfffffffffffffff, 3])

noncomputable def c_B4 : List (List Nat) :=
  selectReplayEntries sharedLiveEntries (replayMask [
  0xd7ef9effe0ff449, 0x16754d04cb807da, 0xff8fe33038dfac7, 0xfedc7acfebfefe1, 0xf17f9ff7fcd3003, 0x9fb1fff8fbb6a55,
  0xf9a33f7c3b7dbef, 0x3bce7f81ffa45b7, 0xbfffbb23a7e8774, 0xe3e1f7f29d47ede, 0x81eff64ff7ffd7b, 0xb287edf7fac101c,
  0x7cf079fbfedf7f, 0xf79e3b8ee3e5c40, 0xdd7ffbf5a833f9d, 0xb6fc7eecbf1ddff, 0xfbdf9ddcefdf, 0x7c000000006467,
  320, 0xe19000000000000, 0x84103f048007c01, 0xfbee4fa010104b0, 0x40ff7eeefffe7ff, 72059829842090942,
  0x1e102ff08120418, 0xb4084fccb801001, 0x5e98002742a729f, 0xffffffffffffffc, 0xfffffffffffffff, 0xfffffffffffffff,
  0xfffffffffffffff, 4194303])

noncomputable def c_B5 : List (List Nat) :=
  selectReplayEntries sharedLiveEntries (replayMask [
  0x57cd84ffe01f449, 82776526951548880, 0xcf8ec30018cf005, 0xd65c0005697ede1, 0x717f1487fcd0003, 0x8e00f9e001b2a55,
  0xd9a32e7c3b7dbcf, 0x3bc83f01fe045b5, 0x3bffba03a680224, 0x38133809d47ede, 7572632236456242, 0xb201e503cac0004,
  0x7cf0099b765c79, 0x596198ee3a4c40, 0x9d33f3b58003e98, 0xa6003a8c1119dbf, 0xeadb9ddce7d3, 25639,
  0, 0xe01000000000000, 0x4103d008007801, 0x7bec4b201010480, 0x40777eeeeee03b9, 72059793333816254,
  0xe102e508120408, 0xb4004ccc3801000, 0x9800274287288, 0x7dbf7e7fffce364, 0xddce873be0e7760, 0xdb94c36e8c3ffee,
  0x3abfffee4efb7f4, 0xfffffffffceff7a])

noncomputable def c_B6 : List (List Nat) :=
  selectReplayEntries sharedLiveEntries (replayMask [
  0x57c004fa401f449, 82758384999203024, 0xcb86c30010c7001, 0x865c0005695c561, 0x316f148698d0003, 0x8e00a9a001b2a55,
  0xd9a30e7c317dacf, 0x1b403c010a04525, 0x2bba1802a600220, 0x28031008d0525e, 7003084944316466, 0x3201e40388c0000,
  0x7080098b405c70, 0x416110ca324c00, 0x9c31c3358003898, 0xa600388c0109db8, 0xead99d5ce711, 25632,
  0, 0xc01000000000000, 0x41019000005801, 0x7bcc49201000480, 0x7776eeeee03b8, 72059793061183550,
  0xe102e508020408, 0xb0004c0c1800000, 0x9800270086288, 0x703c247feb4e324, 0xd48e063be0c5760, 0x8b94c14e081166a,
  0x22adfdee4cab784, 0x38e6787fbce943a, 536870911])

def replayPairs0 : Array (Nat × Nat) := #[
  (2839, 361), (1292, 541), (1293, 1069), (1832, 1894), (1818, 1857), (1809, 356), (267, 0), (1862, 2523),
  (1291, 7), (1880, 2510), (1823, 1868), (1826, 1907), (1857, 2484), (2986, 185), (2147, 809), (1677, 1059),
  (1302, 721), (1815, 1864), (1845, 3001), (2961, 9), (1858, 3012), (0, 2839), (269, 0), (1863, 3051)]

def replayPairs1 : Array (Nat × Nat) := #[
  (2988, 719), (1809, 354), (1297, 631), (3038, 1832), (1197, 2422), (1881, 3038), (3001, 1818), (447, 1819),
  (1884, 2518), (2146, 273), (1840, 3008), (2463, 90), (445, 1731), (434, 1780), (355, 1809), (3012, 1823),
  (357, 1809), (1834, 1902), (1843, 3001), (3051, 1826), (1301, 183), (1882, 3038), (432, 1692), (2367, 3875)]

def replayPairs2 : Array (Nat × Nat) := #[
  (473, 1718), (804, 269), (1865, 2500), (1145, 2385), (2363, 3787), (1877, 2495), (1870, 2503), (9, 0),
  (0, 2), (1969, 894), (475, 1806), (3699, 1292), (1165, 2396), (1828, 1887), (1822, 1892), (3179, 268),
  (1835, 2528), (1827, 1884), (0, 2147), (93, 2463), (3008, 1815), (0, 2146), (2464, 180), (1844, 2473)]

def replayPairs3 : Array (Nat × Nat) := #[
  (1659, 2176), (1175, 2435), (1831, 1879), (1198, 2950), (282, 795), (452, 1708), (97, 0), (2361, 97),
  (402, 1681), (1054, 2297), (2463, 92), (1826, 3050), (479, 1726), (1312, 3787), (1313, 3875), (1813, 1912),
  (1836, 3056), (1322, 3699), (283, 797), (1969, 896), (0, 2367), (1661, 2115), (1823, 3013), (1861, 2523)]

def replayPairs4 : Array (Nat × Nat) := #[
  (1839, 2480), (1866, 3028), (2759, 93), (1678, 1061), (1328, 3699), (1337, 267), (1289, 3699), (1853, 2508),
  (1854, 3036), (2407, 3699), (2464, 178), (0, 2961), (2962, 1648), (1059, 1293), (1821, 1851), (2831, 1333),
  (2523, 447), (1296, 95), (1885, 3046), (1859, 2484), (1637, 1235), (382, 1824), (181, 2464), (1871, 3031)]

def replayPairs5 : Array (Nat × Nat) := #[
  (2306, 807), (1318, 3699), (325, 801), (3699, 1293), (2484, 434), (2368, 629), (2485, 1241), (2695, 1246),
  (2532, 619), (3875, 1302), (2529, 719), (179, 2464), (179, 709), (356, 795), (481, 1814), (91, 2463),
  (2465, 266), (1303, 1249), (5, 0), (1680, 719), (2523, 445), (3046, 1834), (1970, 9), (2578, 91)]

def replayPairs6 : Array (Nat × Nat) := #[
  (2702, 897), (185, 0), (179, 2), (1135, 2392), (1878, 3023), (3028, 1827), (1969, 892), (3217, 804),
  (7, 1289), (804, 0), (1166, 2924), (455, 1711), (3874, 0), (2, 180), (1087, 2347), (1788, 629),
  (1886, 3046), (736, 1780), (356, 1845), (2484, 432), (463, 1703), (1797, 1737), (1241, 2695), (3698, 0)]

def replayPairs7 : Array (Nat × Nat) := #[
  (3, 0), (1851, 2995), (2472, 1843), (795, 283), (2510, 475), (3099, 895), (2, 178), (3031, 1828),
  (1603, 3963), (1298, 1159), (721, 1301), (389, 1688), (3699, 1291), (1088, 2875), (3050, 1861), (893, 1969),
  (273, 0), (1317, 3699), (895, 1969), (1336, 0), (2371, 721), (269, 2465), (1069, 1292), (717, 1337)]

def replayPairs8 : Array (Nat × Nat) := #[
  (324, 799), (1906, 1826), (0, 1603), (422, 1716), (326, 803), (1961, 1769), (2169, 719), (0, 2986),
  (275, 801), (273, 2147), (778, 1814), (2511, 1882), (3013, 1859), (1585, 2000), (0, 4), (246, 2335),
  (317, 1604), (359, 801), (1205, 2958), (1176, 2963), (1055, 2825), (1869, 1823), (2364, 95), (2366, 1159)]

def replayPairs9 : Array (Nat × Nat) := #[
  (91, 1), (541, 1661), (3036, 1822), (1136, 2920), (2510, 473), (2518, 479), (1675, 0), (2306, 1336),
  (1582, 359), (1587, 1945), (3786, 0), (997, 2787), (3699, 1312), (705, 1776), (3023, 1831), (1841, 3008),
  (2500, 452), (631, 1797), (1607, 1426), (443, 1643), (1077, 2836), (2473, 402), (361, 1630), (1130, 1912)]

def replayPairs10 : Array (Nat × Nat) := #[
  (1859, 3012), (887, 7), (1857, 1145), (2177, 893), (1814, 3056), (0, 2368), (3047, 717), (1580, 4051),
  (1, 92), (1076, 2308), (402, 2472), (355, 0), (1204, 2430), (746, 1819), (2186, 361), (355, 897),
  (0, 2363), (185, 2988), (541, 1291), (7, 1292), (404, 2472), (3787, 1313), (1861, 3051), (1894, 1197)]

def replayPairs11 : Array (Nat × Nat) := #[
  (1327, 3875), (1676, 1642), (2067, 361), (1737, 9), (1592, 1995), (178, 707), (986, 2748), (181, 2),
  (541, 1659), (1111, 2334), (1165, 1869), (464, 1791), (1333, 0), (3056, 1813), (1193, 2407), (1868, 1166),
  (179, 1247), (1970, 893), (376, 889), (1641, 2704), (5, 530), (896, 1586), (903, 2660), (1069, 1677)]

def replayPairs12 : Array (Nat × Nat) := #[
  (1808, 266), (290, 1681), (2076, 1648), (1912, 1814), (3056, 2186), (2564, 179), (361, 2986), (1592, 1681),
  (1681, 267), (1583, 901), (375, 887), (541, 1293), (718, 0), (9, 1677), (471, 2511), (1159, 2420),
  (1144, 2385), (330, 1731), (736, 2925), (718, 1337), (1894, 1198), (1675, 97), (3875, 2169), (2440, 1130)]

def replayPairs13 : Array (Nat × Nat) := #[
  (2569, 707), (185, 2529), (719, 2986), (377, 891), (1111, 1807), (804, 267), (1818, 3000), (2950, 1197),
  (772, 1806), (1146, 2913), (618, 1237), (2924, 736), (2445, 185), (2987, 1235), (3218, 3699), (1289, 6),
  (374, 885), (631, 1296), (373, 883), (1824, 184), (49, 535), (246, 707), (1044, 2304), (1729, 897)]

def replayPairs14 : Array (Nat × Nat) := #[
  (2528, 382), (1813, 3057), (1832, 3039), (801, 326), (746, 2962), (1808, 268), (1907, 1175), (1185, 2415),
  (391, 1776), (809, 2146), (2370, 183), (2064, 1681), (1648, 2839), (0, 1580), (1674, 2352), (147, 2247),
  (475, 2511), (456, 1799), (1174, 2435), (772, 2951), (1821, 2994), (2052, 2352), (361, 1809), (2518, 481)]

def replayPairs15 : Array (Nat × Nat) := #[
  (3699, 1677), (2465, 268), (1882, 2510), (3000, 1868), (715, 7), (51, 539), (3787, 1297), (650, 1241),
  (1318, 717), (910, 2171), (717, 2912), (267, 1808), (752, 1796), (698, 2969), (2004, 2291), (1838, 2529),
  (681, 1718), (2301, 1906), (97, 2363), (2964, 1736), (1597, 1982), (707, 179), (0, 1607), (651, 1243)]

def replayPairs16 : Array (Nat × Nat) := #[
  (1735, 361), (716, 184), (1780, 539), (447, 2522), (453, 1796), (1876, 3023), (1864, 1822), (1186, 2943),
  (361, 1970), (2162, 2397), (1922, 1423), (718, 3699), (2365, 631), (3699, 804), (897, 1969), (2491, 805),
  (2862, 1769), (895, 267), (93, 2208), (1425, 0), (50, 537), (934, 2158), (471, 1630), (2, 1678)]

def replayPairs17 : Array (Nat × Nat) := #[
  (1709, 1063), (884, 2121), (26, 531), (306, 797), (1836, 355), (1850, 2467), (2503, 1877), (1179, 2412),
  (799, 325), (1175, 1906), (1170, 2396), (328, 1643), (2059, 2698), (2523, 1863), (356, 1862), (1811, 898),
  (2312, 185), (1726, 2578), (0, 2962), (182, 0), (27, 533), (1069, 1641), (1676, 5), (473, 2511)]

def replayPairs18 : Array (Nat × Nat) := #[
  (430, 1604), (1067, 1762), (1815, 3009), (1869, 3031), (757, 1799), (363, 1718), (708, 1325), (1170, 2924),
  (184, 0), (1711, 463), (2112, 1587), (2262, 1337), (1323, 3699), (2369, 1147), (0, 2371), (2525, 1235),
  (1895, 1832), (361, 2961), (1328, 893), (1317, 1157), (494, 1061), (911, 2699), (873, 9), (249, 713)]

def replayPairs19 : Array (Nat × Nat) := #[
  (1708, 473), (217, 713), (218, 715), (276, 803), (1744, 1631), (1789, 1147), (719, 1302), (1841, 2480),
  (1843, 2473), (1741, 1592), (328, 2434), (804, 1322), (361, 2423), (2480, 389), (1202, 2422), (1156, 1317),
  (871, 1648), (97, 2364), (2543, 1769), (1247, 804), (2754, 1156), (2734, 4), (267, 2465), (1731, 2759)]

def replayPairs20 : Array (Nat × Nat) := #[
  (9, 2839), (3238, 2), (1586, 1952), (1612, 2792), (173, 715), (207, 711), (1681, 445), (892, 1328),
  (462, 1615), (1747, 2440), (1112, 2862), (1911, 807), (766, 1791), (1949, 91), (1868, 1165), (288, 1593),
  (1140, 2920), (1202, 2950), (2503, 455), (357, 1337), (1116, 2862), (2461, 717), (2718, 1806), (2734, 1605)]

def replayPairs21 : Array (Nat × Nat) := #[
  (2418, 719), (894, 2064), (2848, 2441), (0, 2988), (185, 2839), (3013, 897), (3147, 717), (1591, 1956),
  (361, 0), (1039, 181), (885, 2649), (514, 1063), (184, 1593), (178, 2296), (1144, 2913), (1149, 2384),
  (354, 1703), (2995, 1821), (1692, 1865), (2021, 2472), (1846, 2472), (2495, 463), (2095, 1736), (1337, 1675)]

def replayPairs22 : Array (Nat × Nat) := #[
  (655, 1731), (1708, 1884), (2387, 1156), (2495, 1870), (2805, 269), (0, 2831), (2890, 1680), (1312, 3698),
  (796, 794), (1159, 1297), (1023, 2774), (70, 531), (206, 709), (216, 711), (520, 2678), (923, 1622),
  (1241, 651), (649, 1239), (1729, 361), (1069, 1291), (1797, 97), (150, 625), (357, 0), (2347, 1088)]

def replayPairs23 : Array (Nat × Nat) := #[
  (1928, 707), (625, 2824), (1145, 1856), (1757, 1614), (319, 1692), (966, 2209), (1180, 2940), (277, 1600),
  (598, 1630), (0, 1809), (1158, 2378), (313, 797), (2508, 422), (2484, 1858), (1913, 1813), (417, 1763),
  (179, 357), (646, 1692), (1246, 718), (718, 1336), (2382, 1769), (0, 2361), (2655, 9), (354, 360)]

def replayPairs24 : Array (Nat × Nat) := #[
  (3001, 2543), (3256, 180), (123, 627), (531, 27), (537, 5), (720, 0), (209, 715), (378, 1648),
  (380, 1736), (869, 5), (985, 2220), (1818, 1768), (314, 799), (715, 1335), (1760, 717), (1022, 2246),
  (1814, 1913), (1856, 1818), (717, 1769), (1745, 1060), (337, 1708), (1140, 2392), (795, 359), (269, 1808)]

def replayPairs25 : Array (Nat × Nat) := #[
  (1207, 2958), (1754, 618), (2032, 893), (1852, 2466), (354, 1836), (2115, 896), (3001, 1862), (1731, 455),
  (3008, 1854), (1053, 2825), (1061, 2059), (481, 2519), (1337, 892), (892, 1675), (2209, 895), (6, 871),
  (2251, 896), (1864, 1136), (1894, 1834), (2487, 1245), (2678, 1719), (7, 0), (2928, 1737), (361, 2988)]

def replayPairs26 : Array (Nat × Nat) := #[
  (3117, 5), (885, 375), (887, 376), (889, 377), (0, 1585), (1454, 899), (10, 1066), (1235, 1303),
  (8, 3698), (1119, 2342), (400, 1593), (454, 1623), (1330, 3787), (1, 90), (507, 2685), (898, 1629),
  (917, 1621), (713, 218), (1043, 1825), (1249, 1302), (572, 1604), (1730, 1680), (1838, 361), (1876, 2495)]

def replayPairs27 : Array (Nat × Nat) := #[
  (655, 2874), (1855, 3036), (1718, 479), (705, 2921), (2297, 1055), (2066, 893), (2500, 1880), (2792, 2095),
  (9, 2076), (1194, 2935), (938, 7), (434, 2485), (2186, 3057), (2510, 1884), (1176, 1906), (897, 267),
  (357, 897), (3001, 1863), (805, 1911), (744, 2962), (363, 2423), (965, 2737), (2495, 1336), (357, 804)]

def replayPairs28 : Array (Nat × Nat) := #[
  (356, 1863), (2503, 1862), (1197, 1895), (2453, 1064), (3131, 181), (3159, 1337), (3161, 355), (1589, 1939),
  (1590, 1980), (883, 374), (265, 801), (184, 3874), (184, 182), (0, 1292), (535, 5), (1065, 10),
  (1667, 897), (1092, 2324), (569, 1149), (510, 1063), (711, 217), (1086, 2347), (2392, 1159), (535, 50)]

def replayPairs29 : Array (Nat × Nat) := #[
  (1702, 1710), (1834, 3047), (2508, 1857), (288, 2384), (1063, 1745), (1184, 2943), (1099, 2327), (1892, 1840),
  (2422, 356), (370, 1726), (1831, 3022), (1027, 2774), (873, 1649), (342, 1711), (1867, 3028), (2385, 1175),
  (2510, 1881), (2066, 361), (1457, 1246), (1892, 1823), (405, 1856), (2314, 1334), (1648, 1317), (1157, 1612)]

def replayPairs30 : Array (Nat × Nat) := #[
  (2499, 533), (2533, 621), (2752, 1727), (3039, 1882), (2616, 2793), (1581, 3188), (1212, 2529), (1482, 883),
  (357, 4), (630, 0), (539, 5), (868, 1648), (1333, 3875), (5, 532), (1086, 2875), (0, 1328),
  (2176, 873), (519, 2677), (875, 1601), (1819, 1087), (360, 0), (893, 0), (432, 2485), (537, 51)]

def replayPairs31 : Array (Nat × Nat) := #[
  (1801, 179), (1058, 2296), (1837, 2528), (1716, 432), (1692, 452), (400, 2472), (1192, 2935), (2522, 1861),
  (1768, 717), (356, 1844), (1178, 2434), (1887, 1863), (707, 1323), (76, 2167), (1868, 1827), (2007, 1061),
  (1887, 1831), (0, 1322), (2076, 8), (1065, 2819), (356, 1961), (7, 2076), (1781, 736), (367, 799)]

def replayPairs32 : Array (Nat × Nat) := #[
  (290, 2384), (1818, 746), (1778, 1906), (1337, 1735), (2277, 3), (2503, 456), (2495, 464), (735, 1692),
  (154, 2255), (479, 2519), (897, 804), (2905, 805), (2944, 1337), (185, 2961), (3064, 179), (0, 3179),
  (361, 3179), (3226, 1069), (3227, 1059), (0, 1581), (262, 795), (263, 797), (272, 0), (0, 1297)]

def replayPairs33 : Array (Nat × Nat) := #[
  (716, 718), (183, 2297), (28, 535), (540, 0), (2176, 1293), (7, 706), (935, 2686), (536, 1063),
  (966, 93), (179, 0), (255, 2343), (1680, 0), (1108, 2319), (1239, 650), (2353, 185), (1332, 3875),
  (1319, 1245), (1494, 97), (996, 2259), (2510, 1865), (2500, 1857), (1868, 1854), (1850, 357), (1912, 1335)]

def replayPairs34 : Array (Nat × Nat) := #[
  (1118, 2335), (2291, 1067), (3001, 1851), (3051, 1870), (1857, 1826), (778, 2959), (3000, 1843), (2510, 471),
  (2528, 1836), (2473, 1845), (625, 1247), (681, 2863), (3051, 1818), (1127, 267), (801, 2162), (269, 1336),
  (696, 2969), (1829, 1860), (2480, 391), (0, 2366), (1736, 1747), (1961, 354), (896, 185), (185, 804)]

def replayPairs35 : Array (Nat × Nat) := #[
  (550, 1600), (2471, 93), (1768, 0), (1718, 2532), (2678, 1693), (2472, 1675), (1886, 2518), (2767, 717),
  (2643, 706), (771, 1718), (2570, 1649), (2530, 707), (3200, 717), (0, 3217), (4, 360), (795, 263),
  (1155, 11), (957, 2744), (618, 93), (896, 0), (0, 1302), (1068, 0), (0, 8), (2352, 1039)]

def replayPairs36 : Array (Nat × Nat) := #[
  (29, 537), (888, 2120), (1675, 3), (73, 537), (713, 7), (4, 356), (1691, 619), (1692, 621),
  (389, 2481), (10, 1064), (643, 1243), (1053, 2297), (871, 7), (803, 306), (1120, 2870), (257, 711),
  (1109, 2847), (1043, 185), (768, 1329), (767, 1323), (745, 1818), (897, 0), (1827, 3029), (717, 0)]

def replayPairs37 : Array (Nat × Nat) := #[
  (2392, 275), (1193, 1878), (1885, 1869), (1681, 0), (902, 2132), (185, 1680), (277, 2393), (1879, 1871),
  (1458, 1336), (1895, 1630), (361, 805), (797, 324), (2950, 772), (1692, 1884), (1587, 2004), (1884, 1858),
  (2434, 1175), (184, 718), (805, 267), (1081, 2836), (716, 0), (892, 0), (354, 1835), (3057, 1836)]

def replayPairs38 : Array (Nat × Nat) := #[
  (2523, 1870), (1037, 2880), (2048, 5), (1630, 3), (180, 1054), (1865, 1815), (1860, 2485), (1155, 1850),
  (1764, 1806), (2484, 1865), (1780, 475), (1166, 1869), (2963, 1175), (3786, 269), (1806, 1857), (687, 1726),
  (3787, 2361), (2372, 1249), (2374, 2203), (3038, 1885), (1034, 2782), (602, 1638), (2484, 1239), (2486, 1243)]

def replayPairs39 : Array (Nat × Nat) := #[
  (267, 357), (2656, 2657), (709, 2627), (2722, 801), (2678, 1730), (1337, 2418), (2748, 178), (2841, 807),
  (361, 2831), (268, 1649), (301, 2378), (2865, 1334), (744, 1731), (2064, 354), (3085, 357), (1593, 1972),
  (1598, 1990), (1330, 895), (1483, 885), (1605, 811), (3787, 1298), (610, 1247), (0, 1587), (122, 625)]

def replayPairs40 : Array (Nat × Nat) := #[
  (716, 1425), (172, 713), (709, 207), (553, 1149), (885, 373), (620, 618), (182, 715), (1245, 12),
  (184, 716), (941, 2166), (532, 1065), (711, 209), (3875, 1301), (387, 1600), (1688, 422), (2704, 868),
  (2297, 1087), (2121, 885), (44, 535), (1768, 718), (1818, 184), (2396, 1197), (43, 533), (641, 1239)]

def replayPairs41 : Array (Nat × Nat) := #[
  (96, 625), (716, 179), (1799, 464), (1932, 2792), (2699, 1757), (1864, 1135), (72, 535), (803, 1810),
  (1184, 2415), (941, 1639), (478, 2519), (740, 1327), (1181, 2940), (1994, 2203), (97, 1788), (1623, 462),
  (1844, 357), (1680, 895), (269, 355), (1850, 1821), (1902, 1205), (1156, 0), (2134, 892), (91, 627)]

def replayPairs42 : Array (Nat × Nat) := #[
  (1128, 267), (610, 2881), (97, 627), (1879, 1193), (1045, 2832), (2958, 778), (1160, 2948), (179, 2296),
  (2484, 1880), (2435, 282), (1868, 1832), (2214, 2346), (1907, 1828), (1939, 1763), (357, 267), (1769, 1862)]

def replayPair (index : Nat) : Nat × Nat :=
  if index < 504 then
    if index < 240 then
      if index < 120 then
        if index < 48 then
          if index < 24 then
            replayPairs0[index - 0]?.getD (0, 0)
          else
            replayPairs1[index - 24]?.getD (0, 0)
        else
          if index < 72 then
            replayPairs2[index - 48]?.getD (0, 0)
          else
            if index < 96 then
              replayPairs3[index - 72]?.getD (0, 0)
            else
              replayPairs4[index - 96]?.getD (0, 0)
      else
        if index < 168 then
          if index < 144 then
            replayPairs5[index - 120]?.getD (0, 0)
          else
            replayPairs6[index - 144]?.getD (0, 0)
        else
          if index < 192 then
            replayPairs7[index - 168]?.getD (0, 0)
          else
            if index < 216 then
              replayPairs8[index - 192]?.getD (0, 0)
            else
              replayPairs9[index - 216]?.getD (0, 0)
    else
      if index < 360 then
        if index < 288 then
          if index < 264 then
            replayPairs10[index - 240]?.getD (0, 0)
          else
            replayPairs11[index - 264]?.getD (0, 0)
        else
          if index < 312 then
            replayPairs12[index - 288]?.getD (0, 0)
          else
            if index < 336 then
              replayPairs13[index - 312]?.getD (0, 0)
            else
              replayPairs14[index - 336]?.getD (0, 0)
      else
        if index < 432 then
          if index < 384 then
            replayPairs15[index - 360]?.getD (0, 0)
          else
            if index < 408 then
              replayPairs16[index - 384]?.getD (0, 0)
            else
              replayPairs17[index - 408]?.getD (0, 0)
        else
          if index < 456 then
            replayPairs18[index - 432]?.getD (0, 0)
          else
            if index < 480 then
              replayPairs19[index - 456]?.getD (0, 0)
            else
              replayPairs20[index - 480]?.getD (0, 0)
  else
    if index < 768 then
      if index < 624 then
        if index < 552 then
          if index < 528 then
            replayPairs21[index - 504]?.getD (0, 0)
          else
            replayPairs22[index - 528]?.getD (0, 0)
        else
          if index < 576 then
            replayPairs23[index - 552]?.getD (0, 0)
          else
            if index < 600 then
              replayPairs24[index - 576]?.getD (0, 0)
            else
              replayPairs25[index - 600]?.getD (0, 0)
      else
        if index < 696 then
          if index < 648 then
            replayPairs26[index - 624]?.getD (0, 0)
          else
            if index < 672 then
              replayPairs27[index - 648]?.getD (0, 0)
            else
              replayPairs28[index - 672]?.getD (0, 0)
        else
          if index < 720 then
            replayPairs29[index - 696]?.getD (0, 0)
          else
            if index < 744 then
              replayPairs30[index - 720]?.getD (0, 0)
            else
              replayPairs31[index - 744]?.getD (0, 0)
    else
      if index < 888 then
        if index < 816 then
          if index < 792 then
            replayPairs32[index - 768]?.getD (0, 0)
          else
            replayPairs33[index - 792]?.getD (0, 0)
        else
          if index < 840 then
            replayPairs34[index - 816]?.getD (0, 0)
          else
            if index < 864 then
              replayPairs35[index - 840]?.getD (0, 0)
            else
              replayPairs36[index - 864]?.getD (0, 0)
      else
        if index < 960 then
          if index < 912 then
            replayPairs37[index - 888]?.getD (0, 0)
          else
            if index < 936 then
              replayPairs38[index - 912]?.getD (0, 0)
            else
              replayPairs39[index - 936]?.getD (0, 0)
        else
          if index < 984 then
            replayPairs40[index - 960]?.getD (0, 0)
          else
            if index < 1008 then
              replayPairs41[index - 984]?.getD (0, 0)
            else
              replayPairs42[index - 1008]?.getD (0, 0)

def expandReplayWord : Nat → Nat → Nat
  | 0, _ => 1
  | fuel + 1, word =>
    if word = 1 then 1 else
      let code := Nat.land word 8191
      let rest := expandReplayWord fuel (Nat.shiftRight word 13)
      if code < 4052 then Nat.lor (Nat.shiftLeft rest 12) code else
        let pair := replayPair (code - 4052)
        Nat.lor (Nat.shiftLeft rest 24) (Nat.lor (Nat.shiftLeft pair.2 12) pair.1)

def c_S0_0 : List Nat := ([
  0x24ff63b93c40010cb, 0x2c6b279b1949ecc67, 0x251c63193d58d24f2, 0x27982623de8a46166, 0x24fb791148821c518, 0x20b62899d008f8c75, 0x242163993e9d94521, 0x24f98f58178a1c6e8,
  0x24f888d9a40792c71, 0x2c6c27798e06eec6f, 0x25087e9c4c65524f7, 0x30fd28ebf4e2630b4, 0x25953181479fa7131, 0x32e7850947dfa7131, 0x2c74973c6d89e0c74, 0x24fb63a4b9e16a4f4,
  0x24fc63a4b9cf60634, 0x327c27eb1d25cf27b, 0x32e78e993f98e92e7, 0x2c74973c380a00c74, 0x250263a4b9e716501, 0x250363a4b9cf6e63a, 0x250463a4b9cf3863b, 0x250563a4b9cf5e63c,
  0x338c28331d25cf150, 0x258331f941d8e92e7, 0x315085abf4e262f7b, 0x2f2229142861690fd, 0x338d8cb47add94521, 0x231f1c194d8702534, 0x23752ccaf7c6b2bb8, 0x259f1bc96706ee59a,
  0x2163274059498637b, 0x29e00bacca86e4009, 0x31317bd9614c804bc, 0x30a185a49f216afd3, 0x2f22291160cc7f0fd, 0x338d8cb47add94521, 0x23201c194d8702534, 0x23772cdaf7466cbb8,
  0x24c31bd96806f259d, 0x32aa995058c99a165, 0x258732080262392ab, 0x30e08e9bf4e262f7b, 0x258532043f61430b4, 0x25217911488b0663f, 0x25349c6c65a3d6eca, 0x2bc519f0e0ca6c381,
  0x25a11bc96797d4348, 0x32ac26b058c9a237b, 0x30fe9c74aae554168, 0x31317bd9624c84009, 0x30a185a438236cfd3, 0x2585320161cc830fd, 0x25217911488b0663f, 0x25349c6c65a3d6eca,
  0x2bc118b8e0ca6c381, 0x24be1bd96897d4349, 0x32aa0b44ab09ac163, 0x2379923173271d2ab, 0x25953180002108009, 0x30fd850c2d21c11b6, 0x25371c194d9e44522, 0x238129a3b28a42593,
  0x25339c6c7acb22535, 0x263f2c694c632c58f, 0x25873209614c80583, 0x23182c50038b12642, 0x216325f2fa8694bc1, 0x32ab95505a25584d6, 0x32472e68ddcb9938e, 0x3096087991001237b,
  0x2f7b84b4e3ca32f7b, 0x2f7b84b14ecc8c51a, 0x30cb7bdc25a17c51b, 0x25a71c116ccb2a630, 0x25872d49614b50583, 0x25ac2c596acb125aa, 0x25912d7163cb5a58d, 0x2000791ae60c9000e,
  0x31eb7651484a76646, 0x252f29b94b4a6a52b, 0x252d15914ac562539, 0x22b52988ad0a5e2b3, 0x2110791992401a533, 0x338f0879910000778, 0x31eb19494b9d94521, 0x264819294a864e52c,
  0x210a00184348d6b98, 0x2108974cba1312469, 0x2008191842a4fc31f, 0x253229514b1d9664a, 0x231e1900c88a5c530, 0x253b3234e3e5d51ec, 0x252d19394b23d7084, 0x25352958c94a54537,
  0x259829c0034650008, 0x252a29614d065264b, 0x308497514b8a60532, 0x259829b965ca76646, 0x248624246dc01a539, 0x247d10e11ec436000, 0x221f24088788fe21d, 0x268b02e11ecc9b32c,
  0x30457f742d84e8691, 0x254a136952155622f, 0x22732a889c4a9a26f, 0x200113500180b63cd, 0x247d3270f2e2cc060, 0x30b613a1a44d1605c, 0x2230822bfb88f664d, 0x22712a709bca96aab,
  0x20608560f344e6552, 0x20064508f2c4d65b9, 0x247c23f993c0bc26c, 0x22743489b0c0b847a, 0x2ab11154115fdd0b6, 0x23c4139954c4e254f, 0x25ba13596e40c10ac, 0x226e003234c7d026d,
  0x247a23e1204ca0079, 0x30b613a1a44d8605c, 0x222b822bfb88fe64f, 0x30ac1e209ccaa8ab1, 0x226d2dd09acb72060, 0x20064698fa04de5bb, 0x252c73999440f4270, 0x298329714c0a6452a,
  0x338f97526212a294b, 0x327e18f84225d32e8, 0x31ed9c8192864610a, 0x319713a94900bf11d, 0x264b29a94ac64a52a, 0x26c90870c98010329, 0x214934504b8d20121, 0x264d02e8ee236e6c2,
  0x247f32791f4c9c47b, 0x222c241002c902650, 0x25b903042b0788ab1, 0x226f2dd89b4b7426b, 0x20064698fa04e25bc, 0x26705a099480f6272, 0x2f227650c98d90536, 0x226082e8000b1c37e,
  0x257116716c67224dd, 0x24d72b99354ae44d3, 0x200c26d95d49b2574, 0x205095689d11b0653, 0x226f02909b40a226b, 0x200613981504e2053, 0x237a1c00df8e80654, 0x21691b90dd06ec378,
  0x30fd85f1e66724639, 0x23281c186553504c5, 0x258d1920df0012bb9, 0x205b3481214caa5cf, 0x30b63610180c7266b, 0x2ab01172b88486fee, 0x23c54698f8c4ea55b, 0x32169c989bc0f28a1,
  0x200613681784d605d, 0x30a18ea2fc46fa656, 0x258c2e799c42f72aa, 0x23721ba2fc4cae310, 0x31d41c00dd86f037a, 0x231595543f617d0a1, 0x237d32b0e0c300778, 0x25d036485f46fc009,
  0x22ce1bf996062258e, 0x31b68328b402d3394, 0x24c54da934e3a70b5, 0x26990c326c49809a8, 0x25d034e86c4d20191, 0x2bb8192af0463458e, 0x23263788c7178a342, 0x290020c9bd46886e8,
  0x339548210e91f2423, 0x20078dcc1621c31b8, 0x26b534e9adc0b6659, 0x266b3610180d32690, 0x2655996c21616c639, 0x31ee8712b507a8485, 0x22362418894902224, 0x247b12991fc47447d,
  0x22cc2c88df4cb400b, 0x31b68328b402d2eca, 0x3150870474e4f90b5, 0x24d74e793aa08b085, 0x29cd267a6d49a69da, 0x21844d893013504c5, 0x265d0d298e031e641, 0x21d833506e8c8a1af,
  0x2bc118c9630b9e65f, 0x23415ee8cdd770324, 0x2bdf1ad2fa8696bc5, 0x233a3740c98de231c, 0x271a1a69bd468870d, 0x24234801064e1e35d, 0x290421d24708648f9, 0x339548f1175256443,
  0x20078dcc1621c31b8, 0x20612ea1b0c1bc2ce, 0x20cb34882e8d300b0, 0x26b607e9a701a86b4, 0x23c785b8172158659, 0x248112011fc47eab1, 0x2228242890c906241, 0x259132d802e72e47b,
  0x22d049885a5d942cc, 0x32aa87ec32e143065, 0x311e88e43fa1dd10f, 0x237d32d49247025da, 0x265836485f46fc009, 0x2274241997014c2ce, 0x206034e9a640bb399, 0x223b55c8895fdd0b6,
  0x28a81e009ccaaaabd, 0x207213881691583de, 0x227423f997400c26f, 0x254f7f742d80c1399, 0x226f2a609ccaa6271, 0x252c2950ca4cbc006, 0x308497514c8a6052e, 0x29c432f992ca6a596,
  0x332f1c12fa93b637e, 0x24d587ec2d27170e0, 0x23730da8dd436c165, 0x21c12c38d20b12349, 0x25cc995058c9b037b, 0x237c0048de4b9a377, 0x234b2c6173ccd41ba, 0x25381940c9859e660,
  0x262619298ae71f070, 0x231f3140c74c4e31b, 0x200819198a8642629, 0x30cb8b382e4702661, 0x24d333117682d05a6, 0x255c168ccc24ff2ec, 0x22c72af8b14aba2c3, 0x26638a01598592562,
  0x225c8bfc47cdc64d5, 0x20b52082c0c4e6b40, 0x26e926b99920cc427, 0x226b5a009762ff11f, 0x306620e02d4820b09, 0x22cd2b580024ff048, 0x24d9333198859e571, 0x2b4012f45fe23e6e9,
  0x241c05a904161226c, 0x311f374936cccf066, 0x2b09136ad004bf17f, 0x2668833107016a410, 0x26913459b0c0c0481, 0x222b55c8891fdd0b6, 0x22732aa2aac464ab1, 0x222213895404ea559,
  0x205c32811f444647b, 0x205f44d0f3d1403c8, 0x226d03309ac0ca26f, 0x24230f1ccc61de006, 0x21e6213879484a1e4, 0x266a00510ac3ce429, 0x307b31c98cc008423, 0x253952987d1fb8fd5,
  0x221929f085ca76215, 0x30f00018df4436542, 0x266b1bca120035332, 0x307b31c98cc008425, 0x21f57ee3f5484666a, 0x221929f885ca78a53, 0x200883e0df4436543, 0x221590b96d1092379,
  0x2422212109ccd8005, 0x2fd583d98e4cd6004, 0x22192a029643defdc, 0x200883e0dc8436544, 0x25b410a96d50f6393, 0x24293368016240213, 0x26393358010844424, 0x2fdc7ea909ccd907b,
  0x237210d95154b21f0, 0x25b643d8e4c01107c, 0x22132da0854b6a217, 0x22ce5a099b800b168, 0x307088f9ba4dc671b, 0x20b28719042000fe4, 0x242647c106d26240e, 0x22c304fa4a88788f2,
  0x20a2163828458a0a0, 0x304d16645001462c9, 0x20c131c02dcce20a5, 0x2fd57ee19a81b6632, 0x266a0028d9a1defd6, 0x24273361094cd6423, 0x2a590f890aa50666d, 0x287b1c980220f8372,
  0x25b510b96d84325b7, 0x20058a0884cb68215, 0x221c2158b3401266f, 0x21f30004a00de071b, 0x2a610f610a43e4a71, 0x21e821287a484e1ea, 0x22172db0864b6e423, 0x200510996d042a5b5,
  0x287a019a14403221a, 0x20af3358e4cc8036f, 0x20b520ba4ac1b6900, 0x288100199c20cc43c, 0x311f374aa454b02cd, 0x20a531c8dca55f17f, 0x306620dc7565da930, 0x242b1668020426671,
  0x317f88f9ba4dc6e72, 0x2fd652c87c54a61f8, 0x2021440003dfb90ef, 0x236500241f0ce0843, 0x293005298cc6fc670, 0x306621347551e60c1, 0x242b166886a1e0672, 0x317f88f9ba4dc6e72,
  0x2fd652c87c54a61f8, 0x20a53380d99fab0ef, 0x28f820d82ca1c7333, 0x20c131c02dd1e4426, 0x28421bf21206ec632, 0x200510a808a6692ee, 0x271b73910ac59a673, 0x317f88f9bc0dd26e3,
  0x2fd5877bf594b21f1, 0x221b2a30024cdefdc, 0x200282f19c8426671, 0x201110a8041102670, 0x20b333a4860024217, 0x241b90c9ba4dc72ec, 0x22c705a23c884c8f8, 0x22c305e4e685920b5,
  0x32ec33a801c58a0bd, 0x2fe4838447cdd26e3, 0x240f05a4198ce9000, 0x22c50500b0c13e931, 0x20a3164828858e0a1, 0x24222122964ced140, 0x24270f7800085442c, 0x2a5800499de5061f0,
  0x319800010a8438638, 0x221b2dc4cd48461ed, 0x32ee10996d042a5b5, 0x263852c19e000b334, 0x200610e10b0008633, 0x319821187b400042a, 0x2a521be800a016677, 0x267994187dc84e1f6,
  0x200021510b14b2a53, 0x267621287d48461f4, 0x266632e296401267a, 0x24290f8000085421c, 0x23b210d96e084e1ef, 0x22172db21b0708876, 0x202810981304325b7, 0x200f977c07000a215,
  0x22170088854020213, 0x267c957004c432012, 0x26e93718b34854003, 0x301c7eac1362ff11f, 0x32af52c19c21defd6, 0x237d49802954a6679, 0x308247983063aa633, 0x2213010cbbe062426,
  0x202410b808c42a022, 0x221533f4ab804a219, 0x32803749c3059a009, 0x286d0142120036000, 0x32ed32e0e10c72379, 0x2430059906d2380ca, 0x22cd004885ccff0e3, 0x202c0004a00de871b,
  0x26441c5a1e8062855, 0x20db482034ccd6393, 0x306621e02d486e92b, 0x271b1668024432680, 0x285100c00025006f0, 0x23933200dbd0f4032, 0x292b06da40015e66b, 0x268183310f016a417,
  0x271b3870b34854009, 0x32803781ba4e186f4, 0x221b2dc3f5609a000, 0x268010b99fc42a67e, 0x20464240068425218, 0x265e1d598e46f286f, 0x20b320da4781f92ed, 0x270e1669a0a1c645a,
  0x26e93719c30de871b, 0x2673826c5fe23e6f0, 0x30ef7eb3f55fb842b, 0x300b340c0c400667c, 0x333305299c06cc004, 0x20c147910981650e3, 0x24230fa29486fc632, 0x21f721387d884a1f5,
  0x30a1865c59e509283, 0x31d393e49ee16b1b6, 0x300082ecac22a10e0, 0x32aa05c99842d05a6, 0x24cb4d413153624c0, 0x29b5269a73499e9a2, 0x217f4e793a93b44d7, 0x26e80c99bc4310721,
  0x21b338686a4dc41a0, 0x270f0ee1c6837c6f5, 0x304826a998c9ae664, 0x268226d999c9b2666, 0x24df2bb8b38cea2cd, 0x26e93719a12736576, 0x266780041c059911f, 0x24d73321364ccc4db,
  0x267526a998e0bb048, 0x339b2bb137caee2ce, 0x24d626c136859e685, 0x257782ec12000127f, 0x339b2bb1354ae44df, 0x22cc88f8b389aa686, 0x2b4012e4001fc9070, 0x2563163958058a55e,
  0x20b52080b2cace2c9, 0x240e498027e1052f1, 0x327b8ea2ec86fe687, 0x219e2c717413444cb, 0x311f3749a2066268a, 0x30b5850bf4e263394, 0x2bf1189c3f64f70b4, 0x230e2c58c3c2c64ba,
  0x2585186161c61a589, 0x32b0924ca10b0630b, 0x2168956130d770327, 0x25cc9c74aad3444cb, 0x237b2e70de4b9a377, 0x26875d98cc8dc6684, 0x258c2e78df001237f, 0x29a33448cc0c6419c,
  0x30cb8b38588e80bb2, 0x328487ec2d616927b, 0x23750cc0dcc32f249, 0x219b1bc86686ee199, 0x24c50b44ab099237b, 0x237c0048dfcd0e9a8, 0x22ce899063cc72654, 0x20a0161827e4322cc,
  0x22c90510b1c1422c5, 0x2667320ccda2800a3, 0x2fd57eb000249865f, 0x2a861d74e765e5169, 0x31ef4280da94c036b, 0x204e9cf108c423337, 0x201921587b25e6217, 0x253a21200284292ae,
  0x200033518e0859182, 0x2429101c75e3ad199, 0x319821187b4856204, 0x221d940c931fc600a, 0x253e10b94ec42a539, 0x221329c086ca84219, 0x2638004000e06e005, 0x253c52c07b9fab07b,
  0x221b2a18864a7e217, 0x30f04248dcc42a53a, 0x270538b8b38d1e01a, 0x2fe48380b3223e6f5, 0x30cd8414756265000, 0x321a8dcc7c249b285, 0x200716183fc5920e2, 0x24d72b980024ff05f,
  0x268526d95d49b2574, 0x29e14eba73c6fa691, 0x30bf00026a13b49c6, 0x21de90dc93e49d038, 0x30ff86b8e462d4666, 0x300c8cd460a03842d, 0x2a861d74e7606efe3, 0x204e10981325e5169,
  0x324a9cf4cde5e6217, 0x239910d95194ec20a, 0x270534900ea562867, 0x2fd3898ce5223e6f5, 0x30e085ac2d24f70be, 0x31509c64284f6e63a, 0x305f7f240025610fd, 0x321a866c20a3ab132,
  0x26885a0903a3e11b9, 0x2741194aee464c6e9, 0x32840b192e97e2313, 0x23619429c5cd1f249, 0x20bc1614ce01c4be7, 0x3110371909a1468f3, 0x26895ef8d71766332, 0x24c299c85a49969a3,
  0x29c726ea76c9aa9a9, 0x24e94eb13b53c04bb, 0x23750c58dcc3149ce, 0x21b91bc86e06ee1b7, 0x237e0048df4d2237b, 0x30458124012439250, 0x226d2fc137c4c6fee, 0x260413898004de5fc,
  0x226a00309d4c10273, 0x23bb899c5991b0653, 0x26938560ffa5e8061, 0x26c93481378d6e2c3, 0x25f8822bfba200eca, 0x227130009bcbf826d, 0x200613a98204e6604, 0x31338b32360ca626a,
  0x30ac1ff4bd00c23bb, 0x20091090860592694, 0x32f538b1c68dfc4dd, 0x292a06c887601e527, 0x32b2493040921c0f2, 0x228d59b918563e453, 0x2667157193c53e66b, 0x23b242f0e950f4392,
  0x221b0228854060876, 0x237c4d41a5650404e, 0x31319ca447cdea716, 0x263c87042d216afd3, 0x32b08a843f61427af, 0x31d5899417dfc9000, 0x31f08dcc86a19b082, 0x24db12fad0481d0c0,
  0x231326b89749b225e, 0x24d5343058c974bf1, 0x218a924c176509048, 0x21692628dd4316373, 0x2beb26b276c9ab339, 0x21b74f012ed79e4e5, 0x237b0dc8de4370377, 0x200937f8d58e3634e,
  0x226381248724a037e, 0x2e7329393700184df, 0x2fdc3220a10ce2261, 0x321d877c071facfd5, 0x28551c600220f8364, 0x269410c80b442602a, 0x26b7349c28c585338, 0x24e95ef8d72307110,
  0x311f37a9c586f8696, 0x30b5850bf4e263394, 0x23263749a221fb0b4, 0x216325d2fc4626bb9, 0x32842c18c2cb0a30c, 0x23770c626a0d2b249, 0x24c21bd86386f218d, 0x20099c74aac2d12ac,
  0x26900c89638ba037e, 0x2bb81bea6a4d2e325, 0x24c285a1e66724162, 0x232499518e031e165, 0x290548f9a60b9e58d, 0x31b990d48645982ce, 0x2699003c66e2431f0, 0x31529ca447cdea2c3,
  0x263a87042d24f6592, 0x32b08a84e321427b7, 0x31d5899417dfc9000, 0x311048f9a6219b082, 0x23263749a217be35c, 0x2bf11899d04652bb9, 0x32f647982f02c64ba, 0x233238b917cdc6426,
  0x237c34b2f9c6c2bb3, 0x24cb4d49a5d346689, 0x24dd4ed9356672169, 0x29d6276a7809769c7, 0x237d34d1a4539c4e9, 0x29da4f0a71539e9b1, 0x30bf92739ce5669a8, 0x33a18b5195038521b,
  0x301c8c13f59faafdc, 0x32f281bc031fc719a, 0x339e5300dad4e8395, 0x200a21587b084e206, 0x32f735b81780c133a, 0x30ac1ff4bd2267166, 0x32f735a81780c133b, 0x32f446281b514005e,
  0x20601379a761583d3, 0x20790001b08d5a05e, 0x205d1f222f41028d2, 0x311f37a9a7a1583e9, 0x327b85f3f4e263394, 0x338b850c38216b0b4, 0x32b087ec9f236d150, 0x31d580044ca0befe4,
  0x26e93442d0481d082, 0x23133a08ca5772326, 0x3249942058c974bf1, 0x269290d46e63e10cd, 0x291f34c2f546a2705, 0x22c334caf7c6b9110, 0x20bf48082b0590007, 0x26f120a247418e8f3,
  0x231b38690b4dc6426, 0x2bdd19caecc664bc1, 0x33390b4932d346689, 0x24bb4ed93553524c2, 0x29ce274a7109b49e0, 0x218a4e613393604bf, 0x23770db8dd4316373, 0x269a1bd86e46f21b8,
  0x321c9280df801237d, 0x30878024085ff1024, 0x24df131bfba08b097, 0x265313a982c4e6607, 0x333b99d01847768d8, 0x205a13800184de69d, 0x205b1de23480f48a9, 0x227134f80040ba3e4,
  0x26c93381b08d3a060, 0x28d203d411610b0b6, 0x254f23e95388f654d, 0x205d1f21204aa047f, 0x22208712ba076b251, 0x205b3504cb0476485, 0x24dd0b299c0d3a060, 0x30e08b382cc6fe6c9,
  0x26c383013564a11b6, 0x30d7844149c4e269f, 0x30ef7eb48751010e4, 0x2fee84280220f8364, 0x321e5740ed51b03b4, 0x248511009d40ab0e2, 0x207413781c84da071, 0x223b23f88ea50c273,
  0x247b2a389a800c483, 0x25e610a978c42e5e4, 0x2480005886cbd0219, 0x285000aaae44490f0, 0x333c3208dc0d323bd, 0x24155e012fd622266, 0x263302e9a846366f1, 0x20002431a40d146c2,
  0x2aab1e72ac478f0b7, 0x224124089008fe23f, 0x22359cb91ec450483, 0x269d0301a88016485, 0x237f36493742ca670, 0x30b593dc3822ce0b3, 0x2691860930a10b250, 0x24d5345867d3464c9,
  0x30ad807949cd87060, 0x2fd690ec071fb8843, 0x30f100441f06c90ef, 0x30ac35041140ba6a1, 0x2b405e20dfcd926a3, 0x31672692fc09a80b3, 0x2fee928474e1690a1, 0x225d26c89789b625f,
  0x305d958058c9744d7, 0x25d026f898cb1e312, 0x252799c9370018169, 0x29b426919c44c2e73, 0x301c8013f59faafdc, 0x200883e0d9243b0ef, 0x23bb13a97480c06a2, 0x2bc41bf9a90ca68d9,
  0x2bf026a2ee0166b40, 0x30b585a42862ce4d2, 0x217c3649a8c2c64ba, 0x24c50b44ab09769e1, 0x26900c89638ba09a8, 0x2bb81bf05a4d4a325, 0x25842c31620b14162, 0x30fd85ac32e2ce582,
  0x32ab4d41316493284, 0x23792e68ddcb9938e, 0x20091be9a5c6f65ce, 0x2fd3898ce5223e6a6, 0x31d3850c38216b0b4, 0x31509c5c9f236d0fd, 0x3048899417dfc92b0, 0x2bf1189c926001284,
  0x31d526a9a18dd2688, 0x230d2c28c30b0630b, 0x258b187962461c587, 0x30825dc8c982c64ba, 0x234337a9a7968240e, 0x21693528dfcd48bc5, 0x29db26aa6a4985339, 0x218a4da13493c04bb,
  0x23770db8dd4316373, 0x20091bd86e46f21b8, 0x321b85fc939ce71bb, 0x31827eb3f55fb9184, 0x30378063f8e33501c, 0x333d215880250f0f2, 0x221495ac9494c21eb, 0x23a792a494e56ca7f,
  0x29cd0d226c430665f, 0x2bc025fc40938a1c2, 0x24e95ea13697b84ce, 0x270c19c9bc0636bde, 0x31223870d70e08351, 0x3395872ca1523842d, 0x22c70708b1418d1b8, 0x20b50b29a9c00f121,
  0x30e03ccce4a7282ce, 0x24d65dc930dfc92b0, 0x271b1a71ba464ebeb, 0x31f182c43860e5025, 0x2163354001e33d19d, 0x30cb8b38df97d6bcf, 0x31508e9c9f236d0a1, 0x30fd3d798f21c138c,
  0x24bd4f012e6493284, 0x29b426827309989b0, 0x24d44eb13ad39c4e7, 0x23790c0a6fc9c69db, 0x21ac1ba868c6f6182, 0x31bb0048dcc3a4377, 0x33a190dc6f217ee73, 0x2fd57ee19983bd16a,
  0x33367f1c66a038fd6, 0x31d75378e923330a2, 0x220d2158810852203, 0x2bb81639aa4014425, 0x31675f88df816a164, 0x231f2c28c821430b4, 0x20d848002ae508583, 0x26f020ba4381e292a,
  0x231c37f1150e3443f, 0x2bce1ab2fa869cbc0, 0x26a82c58c60b12317, 0x338e955caaa654163, 0x30fe1bd97386f25cd, 0x237e5dc05a4d54657, 0x30fd850c32e2cebf1, 0x32842c18c7cb0a320,
  0x26569c74aae555249, 0x2009887c3ba1fc37d, 0x22c4163058d7d66ab, 0x33941670df816a2c2, 0x31d3865c286718000, 0x30e087ec9f22a11b6, 0x21a34e61330f6e63a, 0x23730e927389ce375,
  0x24d01bc86053604bd, 0x32849248ddc3589b4, 0x30888dd80246f6182, 0x2fd590da780972007, 0x21de4eb13ae33501c, 0x30a299b4e862d4666, 0x24d47f24ac1facfe3, 0x235685faf3cd509db,
  0x22038ebcbe23326ff, 0x22c907910ac408429, 0x31f2165001c84800a, 0x2706225c7cd22c0e8, 0x24dc5eb0d4d38c1c6, 0x339c1bf02d57706ac, 0x26a782fcac2169167, 0x2bf018a1c80d4c165,
  0x30e18129ba464efe4, 0x21693550b1cd53058, 0x234e5f59aac2c4004, 0x20078cf46752572b7, 0x3281926084842916c, 0x221b2a20864a8021d, 0x22142149aba50453d, 0x307b32a802000a212,
  0x254110d951656afd5, 0x2216002a19072e219, 0x237e5dc858cd5e036, 0x327c8db4286197167, 0x30b59c645427171d3, 0x29e025cc9265090fd, 0x24d04e613313604bd, 0x29ce273a7109b09b4,
  0x21814d493053ac4eb, 0x23750d18dec304379, 0x20091b987486ee1ac, 0x31849d0c86dce71bb, 0x26660ef45a8ca81c2, 0x301c7eb3f55fb924e, 0x316d8514cd9fc719a, 0x316c8cc46022dd1d6,
  0x2a610f610aa5066ae, 0x236e10d95194ca200, 0x221900c2150714850, 0x237e05a9ac000b3a6, 0x30a185a432e2cf39c, 0x2bf018a1c80d4d0fd, 0x26a7924ca120bf2b0, 0x2587190aee0d58165,
  0x26af2c58c8cb12322, 0x237d32b4aaa654163, 0x25ce1bc97346ee5cc, 0x26b1004c47223c37b, 0x32aa850ccbd7e2169, 0x310f87743fa23911e, 0x2644592ac54d64657, 0x229200013809a44de,
  0x24d5148135c5224d9, 0x24dd359ce6c50933e, 0x22ce90f82ccc7266b, 0x228d58409be4322cc, 0x3058870ca2667eb3a, 0x26b4003c67a33b1f1, 0x26fe05993789b82c5, 0x305d82400024fe706,
  0x255e48703c122c0e7, 0x2b1f229ac9c8944d5, 0x229e26b8a749b6296, 0x24dc1639ad40184d9, 0x30488384ea01664de, 0x24d52b024a81b105d, 0x31538a1cac89ae561, 0x27213871644d6c00c,
  0x2fd389898e40bc26b, 0x315087049ee16b0b4, 0x3284924a26c0cb0fd, 0x26b15ef8d717e0314, 0x24c299c858c9d0169, 0x29db26aa68c9929a9, 0x218b1b9862939c4e9, 0x23770db8df4320375,
  0x20091bd86e46f21b8, 0x3004345867e04837e, 0x29a835b9a6c0c23d1, 0x266b364236513437f, 0x30b485a9f42490639, 0x24b94f085f21c127b, 0x205f1dc817476e163, 0x2169262921e72050e,
  0x24d54d19326673024, 0x23d17fc1a2c33e9db, 0x23b624299564a2061, 0x26c85741ae0c98ae9, 0x24e02690b38586b41, 0x3142287017c772000, 0x260413a9822722277, 0x227130009bcbf8273,
  0x308513500184da5f8, 0x25f2338888490864c, 0x24d92fa135cbe64d5, 0x26b99cd89809b65f5, 0x263913a09ac908670, 0x2fd67eac0ea680000, 0x25e610b979042a5e3, 0x30ef80e086cbd0219,
  0x201a0018d9243b0f0, 0x221c35d0de6664848, 0x250a00019c4008002, 0x20008cd3f72038e73, 0x2381498a3c81726bb, 0x325685a49ee1432b8, 0x29a20d0a7842fd185, 0x26bc95613242c64b9,
  0x2f7b84b1c84ef2329, 0x25922959645310110, 0x25312ca14bcb2652d, 0x265e08891b8a66595, 0x274d3b39d016c26bd, 0x21101921a44e92765, 0x338f0879910000328, 0x3067085000c21a47a,
  0x309c8823fc2021103, 0x212282cc8822df19f, 0x26e95b01af8010327, 0x252e29614a8a68691, 0x253b3230000a64530, 0x295d35f8036443093, 0x232819247b064c320, 0x232309e488271e000,
  0x2bb80b11ba4d80008, 0x30b40000ca1e44538, 0x23802d9164464f0b5, 0x24c299cc3602d25d1, 0x26832c817463a9123, 0x30a18ea1645ce66c2, 0x31237f24ac21fb0cb, 0x32493908c517e26b1,
  0x311c87f43ba21f2aa, 0x20b8353465a28911e, 0x325049810486fc009, 0x237f49882e4d8665b, 0x31509c642d63a8591, 0x21864d8930236d0e0, 0x2bc118d1638ba0699, 0x21bc4ed135cde231c,
  0x271a1a6afa86986c2, 0x235b35b876939e4ea, 0x29d72771c3c6babdf, 0x23625f38d80d7e1e0, 0x26900c8a6a098a717, 0x26c23740c99770325, 0x32b07eabf59d970b8, 0x28f92118b30cb6fe4,
  0x244348f117524c465, 0x2670052240083292b, 0x2666081c7600125d3, 0x20ae3358370cbc0fb, 0x26c435d4cda304640, 0x271b37a1bc0e180b8, 0x31673901b8cdd270e, 0x26821661a220012b0,
  0x31b68ea16446fe6c5, 0x3150870474e4f90b5, 0x272118a2fc4d63123, 0x24d34ed135d39e4ea, 0x29a8262a73499e9b5, 0x21b134806453624c0, 0x26b50d39a6430c69d, 0x26872c71740d6e1da,
  0x2bb81929b08378bb2, 0x23425f50d317be35b, 0x2bdd19c2f04634bc5, 0x235d3740c98dc4332, 0x26f51a21c6869a70f, 0x26c43868ce8de231c, 0x26c6361a4c08240b8, 0x30fd865c2863a8591,
  0x30fe877443e555123, 0x3088361492623d11c, 0x30ef80e10b61ff0d7, 0x25d81be00246fe6c5, 0x236490e99c42f6009, 0x324819414e22a907c, 0x311e95543f617c7d0, 0x3123887c3ba1fd11c,
  0x26c63bc8c597e26b1, 0x2eca290bc88b64591, 0x25db9c6c7ac220649, 0x2373364002632c383, 0x218a85a454216b2b8, 0x2165261273c3a49a8, 0x293036480102c64e7, 0x209f7f241c0ce2720,
  0x22c70508b141402c3, 0x2412165828c5920a2, 0x22ce0038b3414a0b9, 0x32ad338a360d94690, 0x2b40365994c4ea056, 0x200027019c4d924d2, 0x225e26b89749aa25c, 0x24df131936c4be4d9,
  0x2b413901b32736261, 0x240e8eac5fd2620b8, 0x267131c058cd9b066, 0x31509c5c74e36d2b9, 0x319a80e3f5607138c, 0x24d04d812f5facfe3, 0x29ce273a7109b09b4, 0x21c28c24e853ac4eb,
  0x3336333077a2d4654, 0x316e8eb45b40086ba, 0x328335745b2331180, 0x2a6510029843d842a, 0x238a4280db8436546, 0x20059d30864030854, 0x3337977a1bd0aa6ce, 4529225993638383] : List Nat).map (expandReplayWord 5)

def c_S0_1 : List Nat := ([
  0x24242140854d9f2ae, 0x33312111958c9c003, 0x239942f01090cc03a, 0x242b10529bc744a77, 0x24248d0002884e20e, 0x324c3351958c9c003, 0x31697eabf59fc6000, 0x26cf9cf4cde3df2f2,
  0x2a8a102492a2d8215, 0x2216002c514436546, 0x24242132a28da2031, 0x2204214880e662422, 0x266b1be9b4801442b, 0x30b43e84920ce2638, 0x2163366a7802f70e0, 0x33390b492f13b41bb,
  0x26713648ca237a4d5, 0x2108974cba271e000, 0x210c191842a4fc31f, 0x26d40040c9c21c325, 0x23241930c8063831a, 0x20003a69dc8650110, 0x295d35fce3c21e644, 0x301d086000c21648d,
  0x20b336a8022131094, 0x20b83879c5cd206e9, 0x305d824417e0e065e, 0x3342926c6fa1cafe4, 0x312147c106d61041c, 0x24d91528b341f719b, 0x24d7155cd0c9ba2a7, 0x339a26f89c09b626d,
  0x255e26a0030588007, 0x271a37f1b0c16a6d6, 0x30890001380cd64d2, 0x228f8a9c50e3eb344, 0x24d514e137451a4df, 0x2e72213086cdae00c, 0x2000004108884842c, 0x200a2159518852545,
  0x24da26e13605926d8, 0x256382ec1c09bc4d2, 0x26d9006135cac84d5, 0x315526913689b84d8, 0x24de1670b105842ca, 0x333836c3f920bb070, 0x24d72b09354ac02c6, 0x24de13a0b0cdb400c,
  0x25f87f742d859c26a, 0x227130009bcbf826d, 0x206136d80184e6604, 0x30ef7eb4ab4d92e72, 0x28d91ddbf72038fd5, 0x25d23389b284e8653, 0x26dc83e0d9243a009, 0x26ad35f89d04dc05b,
  0x28bc1f4c87a55a69d, 0x207413681c519c406, 0x226b04d09c4104273, 0x264e2110014dba006, 0x2a6f1d2466666266a, 0x26de368909441b1d7, 0x26f53829c5d65e0b3, 0x30cd90c9910d6e70e,
  0x31f048f916649b285, 0x20e2166834a4351b9, 0x22cf07f0b0c1fe2c9, 0x24de0594bb0dbe007, 0x307032f9c38dd0721, 0x33458994001fc905d, 0x245b48f916a0e3048, 0x20f816283de04ab2f,
  0x24d51518b2c1f42c7, 0x22a826d8a989ae2a4, 0x200726c00321c24dd, 0x272126f4888aca2c8, 0x24d32b5c1760e0671, 0x256e26b95b49aa56c, 0x2930052936cade4d9, 0x26e12b84d149b800c,
  0x205d3568dfc2d026f, 0x30e000001780c0abc, 0x269d45681ca1691d3, 0x29da0de9a747bc6c2, 0x216326805949ab2ba, 0x226a35a8dfcdc4004, 0x227455e01744e06ad, 0x200035bbb280c0272,
  0x2fee85a474e16b150, 0x216927527383b5045, 0x207113600184de6e1, 0x269d1ef1a40d388ad, 0x24d00b2930a5750ce, 0x23820b29b8c008163, 0x237e1b90de070037c, 0x24c287ec380f33392,
  0x23750c5a76c9aa9a9, 0x20091bd86e46ee1b7, 0x270e32f0df939e6e4, 0x30b4865c2fa2a0000, 0x21d287ec74e4f91b6, 0x21692750de43aa373, 0x25af1be875c7021db, 0x24bd0b14ab0dc6383,
  0x29b426827309989b0, 0x21ac1ba868c6f6182, 0x20b21649b94012377, 0x292a06cc5fce344d8, 0x26e687190fc1725c1, 0x22c458a8b185944dd, 0x20cd0000b21e44904, 0x228416795d9fc82c3,
  0x26e70698b3000e644, 0x2f2205ca410588b15, 0x2fe416183340002c8, 0x25c2163970267d3ab, 0x22cd2e19374dcc2cb, 0x20d526f171059c007, 0x22724541ba050c69d, 0x205895689d04d4270,
  0x26e900309bc0b226d, 0x31f60004be91e4381, 0x30655c38ca4dd46bb, 0x252d2c94d1e68d084, 0x25d72999654a5e593, 0x25385dc1baccbc111, 0x32483903c88dd2328, 0x2162360164464e7d0,
  0x26ec89212e47005b2, 0x27207911ba4650538, 0x3154850c2d0f33392, 0x2162956130d7706eb, 0x217e5f812e93c04b9, 0x26ed2d91644626381, 0x22c61650b38c648f3, 0x22c905fc8645842c4,
  0x2272377001c59a0c1, 0x247a23e09c04e8482, 0x26ad213018273205d, 0x242276510906fe6b5, 0x265d0001adc00642c, 0x226e0033fba10a47f, 0x23ec45e82055786e2, 0x2484005920448cacc,
  0x2395879195048f258, 0x328310390ac400a74, 0x28f805c2c20dd26ef, 0x30e321002cc83717f, 0x23201910c993106f0, 0x307b3648ca022231e, 0x301c7eac3bdfad38f, 0x2671369cba65d0fdc,
  0x20031b24874648008, 0x284843d1bc60165d5, 0x316889045ba3012ef, 0x27720b49bc800b141, 0x338b870164a2a437e, 0x24db4ed135d7d634f, 0x265f1c187022469c5, 0x221c32e997c0066f3,
  0x31694240dc4000639, 0x201e99a4bb90d8381, 0x200510a80a23de21b, 0x2fe3000493084d156, 0x26f536b9094a86fd6, 0x307b31c802084c219, 0x284900ebf71facfe3, 0x2371214950484a53f,
  0x2a590f8c28a494003, 0x2639004085cdec376, 0x201c7ee3f59fc707b, 0x307c1b89094a78849, 0x242b0f8a9606ec004, 0x238105a0b24dee676, 0x29504c1a56123c931, 0x30e085ac2d22a117f,
  0x31f6087991217d1b6, 0x26e947982fd2020ac, 0x26f120a44421040b9, 0x2163273a6c430f134, 0x2beb26b2ee4987339, 0x23503a08ca57804bf, 0x211123e9d2063a773, 0x200308591bc21a497,
  0x26b73481a644d66f8, 0x269b454015c00005e, 0x221210a1be4784060, 0x221737b0002498639, 0x321837ac55a2d8fd5, 0x324c31c990042a6fa, 0x20167ee3f59fc6000, 0x305e1b69094a74850,
  0x242b0f8a9606e4002, 0x269935b8184df6676, 0x28c7202cab4d2026a, 0x20944500f291523c2, 0x227304b89bc12a26d, 0x2e7329209d000d3ac, 0x205c31c01880125d2, 0x26fa7f1bf59fb8641,
  0x285000a8848df2215, 0x2a581b9000a0bc36d, 0x21f021387bd4c236c, 0x24250f490ac3e2429, 0x20000303b2a0e600a, 0x247d2ab91ecaad085, 0x255a24095648fe558, 0x31a10059214ab6483,
  0x2fee83980000c0eca, 0x254d13795284da548, 0x226b2a389ccaa2271, 0x26390041900dfc006, 0x2fdc7eb3f8e0f6851, 0x2a581b9000a0bc36d, 0x21f021387bd4c236c, 0x24250f490ac3e2429,
  0x24222122964dfe00a, 0x270033b10ac3e3331, 0x2b934a88441306165, 0x264485f4380f33392, 0x2beb26b2ee498610f, 0x24793b98d40e82329, 0x2701001842c92c10d, 0x23281920c992a2983,
  0x211d191847a71e000, 0x231b0a10c7c238321, 0x2538381002063a143, 0x23263909c3c6366e8, 0x30d9296bdee12c537, 0x23292cb82de10d055, 0x2660166987c58a612, 0x22c73098b24c2c2cf,
  0x3345978c4c859661a, 0x245705a907a1471d9, 0x22749460174e07066, 0x23f945f8fbe55b399, 0x226f04789cc1108b7, 0x206038200184e2090, 0x325935a9ab4d3a05c, 0x3073822bfba16c6b7,
  0x32511379a7667733a, 0x227303a22f07d321e, 0x26c98fc00184e2082, 0x28d91ddb9c8db72ad, 0x26b7383194c4ea524, 0x2060242016e73226e, 0x31a123f99760e70b6, 0x31f98f7488dfdd085,
  0x25521390018902254, 0x2273383ccb0aaa47d, 0x31a185b018090847e, 0x24812aa11f4aa5085, 0x238129c9c22658555, 0x31500002e19726168, 0x33483878c161690e0, 0x24d50b1939e2af134,
  0x270f1661bd65792ac, 0x2698866c3964322ce, 0x26fe33582c817070a, 0x300082ec1c0d8671a, 0x20b93859b5a0e3048, 0x32bd90c8b3a43e2cc, 0x20b516382d1254442, 0x20d7161835a7342c9,
  0x266b1659c3000e2c5, 0x200093f82ccd8671a, 0x2567495036a0bb048, 0x24d92b4935cad04d5, 0x24df147cac89b656a, 0x24dc4959c3673628d, 0x327f9d69c685944de, 0x304882f8b1cd6a000,
  0x22c506b8b0c1acfe4, 0x31538a18b2000f2b2, 0x22c61641354e1c6d8, 0x327c9a482e275a2ca, 0x2fe482fcbee16b0b4, 0x2b2d13dac204d51f6, 0x32f138690b858a55e, 0x2163266476539a1a8,
  0x24c286c4ce4dd041d, 0x33a84b6257021670f, 0x26c326f39cde44381, 0x27af31e42d0b25152, 0x305d8fb41227171d3, 0x30e697e19a872311b, 0x23525e28d14eba49b, 0x24e499c858c9a2bd5,
  0x29c426d26d09a49bf, 0x20b23854561ff30e7, 0x24d51402c9088b0c0, 0x200c26c8a4a67d3ab, 0x210f3224ba82190f4, 0x30b495c0591fda003, 0x232418e0c88e24004, 0x23281900c9863431e,
  0x2380389802271e000, 0x23781c10dc86f437e, 0x30fd0000dd86e837c, 0x252c29c14d8e28009, 0x252e29914c0a6852a, 0x312500694ecc8c000, 0x322418a964a2a4778, 0x318618b164a2a4bf0,
  0x271818e964a2a4748, 0x231e2c94549780749, 0x25928a91d01772719, 0x25928a92ee1fb0328, 0x31523ac2f44e36329, 0x273a5d99c70654592, 0x2bb28210cd0b25152, 0x2bdd38f0cd4b25152,
  0x303219d964a2a4764, 0x27201a2964a2a474c, 0x23462c9454978874d, 0x25928a91dc97d6721, 0x25928a92fa9fbe34f, 0x25928a91d72694350, 0x25928a92f5a022352, 0x31523a22ef4e4a354,
  0x27565e79c986aa592, 0x2bce80f0d5cb25152, 0x27668930d60b25152, 0x27673948d78b25152, 0x328d1af964a2a4bde, 0x272b1b1964a2a476e, 0x24b93e849213c0163, 0x24ba3e849217e1170,
  0x27d09242fc02cb2be, 0x27d092427864b44bb, 0x20004d8058ce5e4bc, 0x2bc00b19cc097b1b6, 0x21658d192fa36c000, 0x273225fc6d8000bc0, 0x24c08db0001362169, 0x24c185ac33d7731a4,
  0x2fe626142d63f501b, 0x216939b130e16b1fa, 0x27372629e667249a8, 0x27b031a00017a0163, 0x2bd00b2a700e704c6, 0x27392639ec0c68000, 0x327b0002ecc2c69a3, 0x24c993dc7ea2e24c8,
  0x273c26549ee3f507d, 0x24cb93d8001344169, 0x327c00027302c673d, 0x20005ee058ce7c4cc, 0x21654e61cfc99b27c, 0x274026749f0000bdc, 0x24cf93e000139a169, 0x31d300026d02c6741,
  0x20005e2058ce844d0, 0x29b40b29d0c9a31d3, 0x2744269474c000bc4, 0x24d38e9800136a169, 0x24d4870433d3b70da, 0x2feb26ac3823f4fdb, 0x21693a4135a1c11fa, 0x274926bc3800009da,
  0x24d89c58001388163, 0x338b0002f502c674a, 0x2bd44e20594e964d9, 0x21693a6136a716000, 0x274d26dce2c0009c5, 0x263a0002f5c2c69c7, 0x263a8fd40289b87b7, 0x263a8fd412c9ba7b7,
  0x29c60b49d409bc7b7, 0x275126f9edcc74000, 0x279c31d8001358163, 0x20005de058cea44e0, 0x29ac3a99384f3863b, 0x279c31d8001778165, 0x20005e7858e4b64e2, 0x31fa804938cf5e63c,
  0x31fa8341390f5e63c, 0x21693ab9394f5e63c, 0x24e63d798f00009be, 0x315000027382c6758, 0x20005ef058ceb24e7, 0x31fa4e740049d1150, 0x29cf0b49d6c9d3150, 0x21633ae13aa2a0000,
  0x275d275ce300009d6, 0x24ec9c600017cc163, 0x24ed9c647e93ad074, 0x338c000275c2d275f, 0x32ea2958c6cec04ee, 0x252b18e9d84af1084, 0x231d3b115e5ef7096, 0x27632bd42125d452d,
  0x257b7bdc258a5a31f, 0x308497514bc63e764, 0x30962958c84eca57c, 0x252f1909d98afaf7b, 0x23213b395f9ef7096, 0x27682bfc2125d4531, 0x25807bdc258a5a323, 0x2f7b84b14bc646769,
  0x30962988c8ced4581, 0x25331919dacb04f7b, 0x23253b6160e1092ea, 0x276d2c23dee12c52b, 0x25857bdc258a5a325, 0x2f7b84b14bc64a76e, 0x30962988c94ede586, 0x25331929dc0b0ef7b,
  0x25353b89621ef7096, 0x27722c4c2125d4325, 0x258a7bdc258a56327, 0x2f7b84b14b464e773, 0x30962978c9cee858b, 0x25311939dd4b18f7b, 0x23273bb1635ef7096, 0x31bf2c73dee12c533,
  0x21103bc163e1090e8, 0x25907bdc25864e537, 0x2f7b84b14ac652779, 0x30962968ca4ef4591, 0x252f1949decb24f7b, 0x23293be164def7096, 0x277d2ca3dee12c531, 0x25957bdc258a66329,
  0x259684243a065277e, 0x309619494e422077f, 0x258d1bf9e00b30f7b, 0x23813c0968dfa7131, 0x27822d23f4e26258d, 0x25a57e9c4c4b1e381, 0x30be865cae0706783, 0x33a816102d4f085af,
  0x200026f0b39ce6f22, 0x314497e3f920bb048, 0x319e8cec7c6113072, 0x22c4003c54e2871f5, 0x22c23c295789a800c, 0x22ce739bc887033a8, 0x2fe48fb0000d864de, 0x32fc3350e46237000,
  0x26b5059438cf09144, 0x292b3868b2ce182c7, 0x291d0630b1000f19d, 0x273d4e686a0e1a42d, 0x3135804c0282c8ffa, 0x2b930859e18d690e7, 0x27723b79d7464c328, 0x309486845ce26d06d,
  0x216e18e853613104e, 0x23270889e1ce2431b, 0x200002f22a40b4749, 0x211886625648eb2fd, 0x26e805c47f077e699, 0x241e97b47662fe717, 0x2e733c4c1988be0b5, 0x271a3829c5c9bd3a7,
  0x20b78434cc0d86f22, 0x266a1c8cbf228911b, 0x30e33c247f017270b, 0x22cb3860b1cd6a0b2, 0x33380710b141c1285, 0x2008335995042678a, 0x203443d80bc000006, 0x305e1cb000c71a864,
  0x2008335999842a78b, 0x204d43d80c0000006, 0x305e1d7800c71a876, 0x264c0001218ce33af, 0x237a1bc1e34442484, 0x20001bf05a070037c, 0x26e31c19e0c6e66c8, 0x21a37f040ec2c4ffc,
  0x278e3898ddc358375, 0x237e0b40e006f037c, 0x23833c18dccd90000, 0x2fed1bd1e342ca6e3, 0x20b93c79d4535a1ca, 0x2fd68268000e422cd, 0x25d37ee4071fab0ef, 0x2671052a4c4826009,
  0x23203c841f06c921d, 0x232218f1b25ce4111, 0x23263780001310328, 0x23201910444f2210e, 0x277919439c8d9231e, 0x27923c826248dc000, 0x232819294d016a538, 0x276f2999dc26964df,
  0x252d3b694bcedc531, 0x302a814c134a5676c, 0x23813c99c50a6e624, 0x216539d8000dc6bb3, 0x27397f6a6883431f6, 0x25390b18dfcd22794, 0x30ce000137c21a0b5, 0x2fd8374107dffd1fd,
  0x20603611e548f5146, 0x269d3569adcd2026a, 0x307399dc11616c6b5, 0x205c38209bcd3afee, 0x2796003485a7272fe, 0x216326f94e421a37f, 0x2fe08033f7616c0b5, 0x30457f7405206903b,
  0x3004810c00a12f087, 0x226b37c4870d22794, 0x21bd92e1b08f2b1f8, 0x312886d1c688809da, 0x23250869e5c930fdf, 0x23800b4058c9be539, 0x23790c0c0d216c0b5, 0x237c3c70dfcf2d014,
  0x2ffe947cb0634b21b, 0x22ce3351e60e351fe, 0x210b1be908800a325, 0x20b50b18b40a7242c, 0x32c18d2c86e028000, 0x32268ed4a3dfb0ffe, 0x30e182c0b34171025, 0x21ce913c75e3ff199,
  0x31598f925982c09be, 0x21544e3071a03d1f3, 0x30118e0461e58496e, 0x20f216383c65232f8, 0x3292165001e3102c9, 0x24220028c94f320e8, 0x2f2229c90b021637d, 0x321b80a000016a163,
  0x2fe47ec3ffa5831a5, 0x30e1812c89a3b528f, 0x22cd05c02e4845058, 0x21bb8d319a8f3105f, 0x2b9324b1dcdfff2c3, 0x319e8cec7c60e50d1, 0x23273b9260cf34007, 0x200005a937ca7210b,
  0x325c5c99258d84149, 0x23243489e6c8810d1, 0x216326f94e4220740, 0x2ff11949dfc0000b5, 0x301281e3f79fd0fd7, 0x2b6135ec7f5fcaff6, 0x339902e9e7258841f, 0x269d3568180c72690,
  0x247f32ec1ce16c699, 0x2ab11e3bfba10b1a1, 0x24851174e5c90665c, 0x22461399c1c90000b, 0x28bc1f609c4aa0acd, 0x22748e082044dc006, 0x23e99569a74d5a6bf, 0x279e04089b8db88bc,
  0x24df29c844222226f, 0x3142294800016a163, 0x2988233c0ae058277, 0x310380940f065277f, 0x30597f83f5dfe316f, 0x2fe884e419dfcaff6, 0x210d1931afe020fde, 0x303590041163f06c8,
  0x2ffd82348a22e7015, 0x30cc8e0c1ce52b0d0, 0x23790c0c0d0d30117, 0x205f8033f764b5014, 0x226b02e9b08d3a8a1, 0x29820a549704da05e, 0x308a84a9e68e34440, 0x278e1bf86f4703044,
  0x29a834d469643637c, 0x32253cdbff8d2079c, 0x269d1370c906fa79f, 0x211002e8c9c0c06ad, 0x200005a858c9be539, 0x2ff67f741cdd96529, 0x303880a40edfbafe5, 0x31a58b5197034921b,
  0x2003379cb05facfd5, 0x319a0021ae9ffd01c, 0x32013489e6dfc6fd8, 0x205e13581755623c7, 0x247f32e921445c26d, 0x21171399c1cd3279c, 0x210b23789c000c959, 0x312945b02411a407a,
  0x214a3530fe4d843e4, 0x334d8baa5982c4982, 0x30bf92dc0ce52d027, 0x23243489e80dbb1bc, 0x216326f8440a72381, 0x27403cdc7f40000b5, 0x273386c4448dd041f, 0x227013909d11407a1,
  0x205e135817655a26e, 0x23260859e8800c26d, 0x334e3b39dbc650740, 0x21103749de4e92765, 0x246780fc2be40534f, 0x3173808440e0ce988, 0x22ec2968bae1a0ff0, 0x253315e94c45da52f,
  0x32208b7c67e139347, 0x2771739c69ce25059, 0x30a490199c0216535, 0x26660b8c308ca8150, 0x2b6035f3f59faafdc, 0x2fe38e1c66a20901c, 0x316e8eb45b6145336, 0x316c2149aba331180,
  0x2a610f649284366d7, 0x238a4280db94ca200, 0x20059d30864030854, 0x232819347b0a5e7a3, 0x23233b48c84ecd2ea, 0x271218f9d9064a76e, 0x2328086c7b0a667a4, 0x2ff67ef3fa219e326,
  0x2b6d16eada457afe5, 0x309c8bb48a464a770, 0x210d8f614c4f4a6bf, 0x22ed9751d7464c328, 0x23253b78c8ced4b7d, 0x27124b61274642767, 0x265f0019e9829c31e, 0x26ce9a845a65de645,
  0x26553531adc0ba7a7, 0x200610e10b0c8a6c2, 0x30b77f7421616c638, 0x2ac71fd22dc7f32fe, 0x224124089008fe23f, 0x32169c989bc0f2483, 0x224e13682380c23e7, 0x226a00346860e647d,
  0x266b121c4cc90800b, 0x307c3d34812305297, 0x28651cc2154718008, 0x202d10980a90de3ac, 0x2215023886c070219, 0x28544371ea000b3b2, 0x2213015086405b2ef, 0x32ae0254ec842a047,
  0x200037485887027a9, 0x27aa39a3f661b11f6, 0x26333488588700168, 0x2fdb8b8a6a658b205, 0x21b81be86746fe192, 0x231a4c41eacf1c379, 0x306d1940c9864031c, 0x27ac9d9842863e108,
  0x27411920ca064c10b, 0x24764c11250000773, 0x23281931eb4e02950, 0x32ea3bc1dcce82324, 0x2989235043228e7ac, 0x27ae3d5c9fa5d32e8, 0x20093748870e36930, 0x27203781c30de870e,
  0x33512094001fc9070, 0x242b3378b30d142cf, 0x22cc16702ccf5e681, 0x292a21e4864dd271b, 0x20d716183591f041b, 0x22c905a8b1c1682c5, 0x267038d9ec000f39a, 0x270c37a1c380126e9,
  0x23688381c80d906f0, 0x30007f20874028880, 0x31d516682912607ae, 0x20b88331ebc59e0a6, 0x269848f117520843a, 0x278e95c0e006f900d, 0x29da0dc26c4302378, 0x30627fe1d182c672f,
  0x30317eac0e257037d, 0x29a20ceca621e301c, 0x2ffa395cc093c217a, 0x21f599890894a67b3, 0x24290fb909c3ec425, 0x26333da00288561f8, 0x20000032108010a52, 0x27b582f0df800637c,
  0x20003388ca064c988, 0x232508649fa5d32e8, 0x23261920444f6c7ab, 0x2fe67efbfae3f4328, 0x27b7380c76e58cfd8, 0x275d5b08ca064c324, 0x2fd87f347e8ece749, 0x30f40889ed821a47a,
  0x30208b9c19dfe1104, 0x231f0a7467e14b02e, 0x25340860c94f70712, 0x21112e40000c80749, 0x23293dc91be1e9352, 0x22c62998b1e0cab61, 0x252b3bc94bc58a531, 0x265e088975ca5a77a,
  0x2b6129c8c9c2167ba, 0x26403a49d94eba76f, 0x26563af1938eac767, 0x22d076519a8e80772, 0x28f92119ba0599065, 0x3202822bfba1c3058, 0x30677f8441214d0af, 0x309e85cc5222e7103,
  0x213534c045e3130f5, 0x241a48a911e4506b4, 0x226b37c249c8cc901, 0x20ab16783945960e3, 0x206137d8b242042c7, 0x20db99dc1cc598007, 0x290f079a45c1d292b, 0x24563831138e34442,
  0x22fe5bf0bd62506fe, 0x29672544ed226cb76, 0x226f34ec772533105, 0x2706996c9440ba703, 0x25905b09eec44c484, 0x26403a49d94eba76f, 0x266a0b29958c9c767, 0x32fa1c03b28ce2638,
  0x3011825c07a0d0000, 0x30857ec3f99fbefeb, 0x304546c1b29fdd3af, 0x325679194505a20a8, 0x27b808691e8a6a2c8, 0x27b79aa0ca4f72325, 0x21108a39eea292326, 0x26c915c94d8b932fd,
  0x27bc8560ed80ba3b7, 0x20003a02d8064e111, 0x2691165c76ca6c5c9, 0x26e35b00c9cf7a121, 0x26383a01ce8e9275d, 0x2774964462a0ca2d0, 0x25333bb14c4eea52f, 0x33030889ef0a6a777,
  0x32265ad0b50a70714, 0x20b487a4af421a484, 0x20b79cd0b2416a2c7, 0x31488b9c2be4042cd, 0x241a48a911e4510b9, 0x22cf0728b0c1be901, 0x210b3df001c58a0aa, 0x33553a49d94eba326,
  0x3103833bfc203f065, 0x30a582c8ca4dd5173, 0x231f0a745be33f356, 0x26e32c80434f7e712, 0x2b5b24241c070073a, 0x213129c8b51296483, 0x276f3719f00b64329, 0x33553201d24eca75d,
  0x26383350594cac64e, 0x32fa1c03b28c64671, 0x2fd87f3410a0fa000, 0x233379194505a20a8, 0x23273dead84f76591, 0x21109159efc2167be, 0x23243db48186525d7, 0x26be35a0168f8212c,
  0x30b63a48180222327, 0x27878664115fdd073, 0x28cf204a3147aa8a9, 0x209d13981bc4d6057, 0x268b0889f08dd0271, 0x27723a49d94ede060, 0x2eca31919a8e8073a, 0x23292ebc216343065,
  0x248c4bf92e258d206, 0x270119284b23b6975, 0x26c20a49a40242326, 0x266835a84d8d7e173, 0x2ae21f10168f82481, 0x224223e88f95603c4, 0x332c11611fc454485, 0x22cf345844064e7c3,
  0x252b3b94194e74767, 0x27752979dd0a5a773, 0x25353bb94cceec531, 0x253838a4c0d29412f, 0x2ff080f842a456483, 0x27c407f4c12313114, 0x247a3489b0c90005b, 0x2ae21f1000090c66a,
  0x224223e88f95603c4, 0x332c11611fc454485, 0x242a212059484c7c5, 0x32fa1c00df4010003, 0x2fd5927c029ce72b3, 0x2fe3957c3bdfad01c, 0x26d231c8dc94b26ff, 0x31028d046f201266b,
  0x2feb808c12dfaf001, 0x2fd87f3410a0fafdf, 0x27b45299ece062fdc, 0x30457f74216052633, 0x315679194505a20a8, 0x2a610f5aa28da333d, 0x2541537083e56b252, 0x3254929cada28a219,
  0x29b10c1c4810be3a2, 0x20424e2870939a1a4, 0x329a92ec2ee1e0215, 0x33b580ac049fcb2c9, 0x26e33e03ff60e93b6, 0x20bd16182f11e442b, 0x22c905f8b1c17c2c5, 0x200716683045960c0,
  0x268a0618184ba82ce, 0x27c30889f0a343073, 0x3115086451cf7c327, 0x32c8853c07600f15b, 0x302e81014cc5e518a, 0x22e59dbc26209d094, 0x25383300ca4cbc531, 0x3352868c898648712,
  0x32bd4bf85c52ea134, 0x2b84245c711254442, 0x30b936103766a322c, 0x24813344278e182d9, 0x246648e90cd20241a, 0x26b50661a64162927, 0x205c8561f10d7e105, 0x24094628f551523bf,
  0x227303789ac0ae8cf, 0x210d3e31ba04e209d, 0x22cf13a0174220326, 0x275e9aa9910ca934e, 0x306579109d8e80772, 0x30a780ec01e2b7115, 0x30202998bca3152c8, 0x33b784c413a12902e,
  0x26601949978a622e5, 0x295d09e8c90e24538, 0x33b88c5c6a12da150, 0x243b88a45220eb1c5, 0x20d5982245488e905, 0x26b707f1ab41ca69d, 0x240145e8fad15a3dc, 0x227103989ac0e08c7,
  0x209513682504e6083, 0x21101931f1c00c26f, 0x334e16789d00ba0b9, 0x27723af4d54c88654, 0x322b3e341c04ec740, 0x30108b9bfc203e10a, 0x3356852c1646526ea, 0x21103e41afc63a14d,
  0x334e16789d0d1605d, 0x27723af4d54c88654, 0x306579109d8e8073a, 0x205d3e49f1c64e7c3, 0x26549a70b3c4e868b, 0x273a3b91d7a6aa644, 0x306579109d8c64740, 0x3206194975c2207c8,
  0x24938eda5dc9672c6, 0x23263808c9425895d, 0x23dc35b85b0d3a140, 0x226b038231c8028ad, 0x209513682504e2073, 0x33b900309cc12e26f, 0x2066135819655a274, 0x227103409bc0ce26d,
  0x21113e580184e6069, 0x2feb83298c82ca68a, 0x2fd87f3410a0fafdf, 0x31db96348186525d7, 0x270119384b864a12c, 0x276f16789d00b67cc, 0x227631905966ab34e, 0x307d9dcc195e44380,
  0x33050619a2c799042, 0x210d3df96446666e2, 0x2ff080fc3d02227cb, 0x232937540421a1173, 0x231d0a6cd5a14b059, 0x3295914480064c6bf, 0x334e3b78b3cf9a79d, 0x26320b2cd54c88654,
  0x304b832bc88700eca, 0x304283ebf7dfd7011, 0x25d4822bfb9fb0fe6, 0x205c8561f304eb3ba, 0x27cb479830cd167c9, 0x23331931f1e30a111, 0x252d3b994acee4591, 0x27762989dd4a5e774,
  0x27bf98194d4eee533, 0x301f87a14e0e2810d, 0x20fe9824626228ff0, 0x206002e9adc2167ce, 0x275d3b78b3864e539, 0x26563af1938eac767, 0x30651683b28c70740, 0x301f9014115fdd073,
  0x244784f44522910a6, 0x20df493919a608915, 0x22c507b8b2c1c62c3, 0x22cc99c040858e0f8, 0x290f079a45c1d32ed, 0x24563831138dd0422, 0x22fe5bf0bd628c6fe, 0x29672544ed2208b76,
  0x333a900c7725330f5, 0x210d3e781784d8703, 0x26383a01dc859c539, 0x3226853c4560ca2d0, 0x20b71661c2e57b0d1, 0x232729c842c0c07d0, 0x27673ae9dbc59c05a, 0x274032b1d78c9c756,
  0x2ff08328b41d94638, 0x27d13e7433208b189, 0x22ce02d1a28220327, 0x264e3ab1d9ceba76f, 0x26383a01dc8cac75e, 0x27727f741945a0eca, 0x252f3ba14b4ee652b, 0x27772999dd8a62775,
  0x27cf29c1c52606535, 0x30a680fc80821522b, 0x2915223c27a229148, 0x22c306fa49c8cd304, 0x20f816283dc5960e3, 0x32ed1664ce02042c7, 0x30f58822d82588422, 0x23d14500f280c07d0,
  0x27d23e509d40c489a, 0x30659aacd3864c10b, 0x26ea80845cdfe101f, 0x214d9ab42960b2329, 0x205a3451f4cd7e31d, 0x264e9aacd38ede2ce, 0x263233898e02ca656, 0x30680004be8700eca,
  0x2fdf7f5c04609701e, 0x251416882a1fb0fe6, 0x27d10889f2e4acf23, 0x3115086451cfa4327, 0x32c829c9f3e14f15b, 0x22e59db94cc5e518a, 0x29883da8ca4cbc531, 0x2bf1189c30cb205b2,
  0x32193190b3a294716, 0x20be16282f45860bc, 0x27d53768b2c1802c7, 0x33559a71dbc59c10b, 0x267131c0594cac64e] : List Nat).map (expandReplayWord 5)

def c_S0_2 : List Nat := ([
  0x200097d0e01d94632, 0x31858a50b4415107d, 0x25147f74108b22333, 0x30d08b9bfc203ef23, 0x23293750c98fa5010, 0x33549004a56451189, 0x212f4a592096b42d4, 0x279d9118168fa668b,
  0x242a2121f58130274, 0x32fa0b40e006fa003, 0x2fd5243ce421712b3, 0x33af957c3bdfad01c, 0x30317ee2360d94fee, 0x27b45299ecdfc7062, 0x251416882a208a633, 0x237252c9bfe4acf23,
  0x266b369058cd9a639, 0x300a7f5c1f5fccfd9, 0x324f7efc109fb1009, 0x2fd7800c40a3411bc, 0x220653287f884c7c5, 0x26451c3aa1c430a75, 0x29b50d7199c75d254, 0x329a8624ed938a1c2,
  0x27cd7fec055fbd074, 0x2591199c6162942cf, 0x21108a39f5421a7bf, 0x31db96348186525d7, 0x23263808c94259354, 0x22b997e94d8b93149, 0x30ac1db017476e6c9, 0x306295c0df40072cb,
  0x263834729f43f3038, 0x33bc4e68692583253, 0x25900889f61ff473d, 0x28d95749d00e74772, 0x200097d0e000bc632, 0x325679194505a20a8, 0x31db96348186525d7, 0x23263808c94259354,
  0x22b997e94d8b93149, 0x30ac1db017476e6c9, 0x328c13509d00ba7d9, 0x226c381c80655a690, 0x33553b78b38fb405e, 0x26563af1d58e9274d, 0x26383272ec8e80772, 0x238076518c91b2ae9,
  0x2fee842c1080012fa, 0x2f2328a0b44151045, 0x27bf2c88cce30b14a, 0x301f87a0444fb010d, 0x30108374341fe10a6, 0x30a582c8ca4dd5067, 0x232635fcd5240f356, 0x32958c4c1d613d114,
  0x24669821a6022f200, 0x22c507ba414876927, 0x210216583e858e0f8, 0x22cc0038b0c19a2c9, 0x290f079a45c1d32ed, 0x24563831138dd0422, 0x22fe5bf0bd628c6fe, 0x29672544ed2208b76,
  0x226b37c47725330f5, 0x27d98d089d67746fb, 0x2ade203c7ba4a205d, 0x248512b12044a90e2, 0x332c11dca188fe259, 0x274d9aa8b3cd147db, 0x30657910e00c64165, 0x27cb479830e08507d,
  0x27bf2c88cce30a111, 0x30107f8407c21522b, 0x3356852c1646526ea, 0x31141931afe6a9207, 0x20033ee03fa609189, 0x32b397d05a070037d, 0x3062421c2b61af088, 0x27b45299ecdfc6fd6,
  0x30457f74216052633, 0x251416882a20390ef, 0x33af46c1b2a55ef23, 0x242a3eb2964dff2cb, 0x21f353087b0c72372, 0x2a8a1022994400a71, 0x26cd10d95194de210, 0x21f295b19acda4163,
  0x23a18a2991470e429, 0x21ae4d8860dfb264f, 0x307d7f345a22409b5, 0x30bb834412e014feb, 0x3011927bf7dfb10c4, 0x2215367bf79fcb01e, 0x3001964c40a1e11a0, 0x2ffd83a4ed9faf3b5,
  0x22759dd175059c7da, 0x23cc3451f6e7731a1, 0x22305550f3c0b90ac, 0x248111911fc46247d, 0x200b24288d0906233, 0x303895c80142ca7dd, 0x30bf9273f6e036fd6, 0x263223d2aacfbc68c,
  0x223123e88c0000486, 0x2483119920446447f, 0x210b3ef802c90a234, 0x32fa1c01de4b20767, 0x2f2328a0b44150000, 0x26ea5cc11a203f256, 0x27e02d914e4574329, 0x291e16609d00ba483,
  0x20f78328b41d948f9, 0x20b416482d67342c5, 0x2ad612aab884822c7, 0x20fe35b1008d843e5, 0x228826916fa5e22cf, 0x25ef916937c51eb3b] : List Nat).map (expandReplayWord 5)

def c_S0 : List Nat := c_S0_0 ++ c_S0_1 ++ c_S0_2

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem seg0 : ∀ a, (∀ c ∈ F, ClauseSat a c) → EntriesSat a c_B1 :=
  checkFirst_sound F c_K 12 c_S0 c_B1 (by decide +kernel)

def c_S1_0 : List Nat := ([
  0x210d5cc26a42c67e1, 0x20003903c887006e9, 0x2591189c0adffd02c, 0x210f88aa6208d8fd8, 0x21653f116ca126329, 0x30701c01b8cdd210d, 0x30422c88c9e0fafe6, 0x23802c81d00fc67bf,
  0x300788ac1c0dd210d, 0x27e42d90ca4249093, 0x29894a8417ccbe37f, 0x3065086858c650539, 0x22759dd1751d96528, 0x304681040ba08afee, 0x2fe57fb3f79fd0ffd, 0x303b7f04019fbaff4,
  0x3004810c25e10f034, 0x26f848002c6005028, 0x31c1493041667626b, 0x279537890692080d5, 0x243b8661c5c8cc6c2, 0x33094ed06f64be6f5, 0x30da914c418c7279c, 0x309c8bb43152fc4b7,
  0x2fd67eac076074fdf, 0x311135fc07064e14a, 0x317733305c6406670, 0x27e5000460a66d19a, 0x324e80a433d35037d, 0x29501679f98d9b21b, 0x33510868ca0a72989, 0x30027f0494219e37f,
  0x2fdd84bc0ee043006, 0x31f890e4051fdd004, 0x226b37c421e069045, 0x2fff96186f4d84795, 0x304e193852930712a, 0x302e0889269fbcfe8, 0x2fd77f88c90da9020, 0x31a848f03f8cbe7e4,
  0x27e71824714e1e45e, 0x2539192800c8482c9, 0x2fe3867c93017210d, 0x2fe87fec119faafd6, 0x275838daf40e6efde, 0x210248203412200bb, 0x26f521d9c0484a926, 0x31065bc8b38e2e466,
  0x24b78bb25a08fd309, 0x2171852194024a97e, 0x28601bd29c06f6666, 0x242b0f9ce761e5350, 0x32879d34ea8436020, 0x2218002ccf442604c, 0x22ce1642478fd0541, 0x30e182c48651f02cc,
  0x27e98a003e858e0f8, 0x253919280200062c9, 0x2fe8816c33c17210d, 0x24243f3a4101a0fde, 0x310653287f4dea43b, 0x27ea09ec5d8c8a387, 0x22c43902e606fe2c7, 0x2f221673b287002c8,
  0x30147f7433c17210d, 0x302180341163f121c, 0x30738143fd2004fe0, 0x30047eec6861991c1, 0x3085843c0d212f03b, 0x25c0482833d1f20b4, 0x2b153739ba08444d6, 0x302426f8a1d3527e1,
  0x26f813898084e6606, 0x20065588f1e67626b, 0x248332e11fccba26e, 0x24812ff1214bff397, 0x20080018b2cfd600b, 0x30cf05c8434a72325, 0x30357ebbfc5fab02d, 0x291c064404a079015,
  0x243348f03e92280e3, 0x270f22f1c1488e70d, 0x31375be8bc170a2d9, 0x31aa4b612752e848b, 0x30c232a0540cb8134, 0x23954320e510d8381, 0x202910a80a22d2a74, 0x2427103085c06c219,
  0x22cc3f600162ad1ef, 0x23800018b205942c4, 0x30cf05c843620eeca, 0x2fe486e4115fdd085, 0x30067eebfd24b5014, 0x237d3ee495a264fe0, 0x3004810c87201b149, 0x31f81639faa005028,
  0x30a38ecc6860e72f1, 0x2b2f15147049a45be, 0x24833f0137c5550cc, 0x247f2f591f4bd522d, 0x200b24297c49025ed, 0x33be1928dfcc727ed, 0x301413bc50a1712cd, 0x302180341163f121c,
  0x30738143fd2004fe0, 0x303b8023f761991c1, 0x31fe947c21e069097, 0x226b37c4092349112, 0x20031669fb8f3933b, 0x20b908694e464a380, 0x2fd680e3f5605b0cf, 0x30457f740a655f0ef,
  0x30067eec96a0290dc, 0x27213c7c0d2076fe0, 0x308b3ee45252600a5, 0x302184bc21e43837e, 0x26393f6c7e2005004, 0x30c13f09ba08452ed, 0x26c23ca89acdf0691, 0x29838953ffe5861bd,
  0x292b06dc3462ef0a7, 0x2325004000cfde442, 0x30dc86782e421b107, 0x30317eabf7205afe4, 0x27b45299ecdfc6fd6, 0x2b5a16a1b8a60b35a, 0x23813c9aeca77e484, 0x2fd77f8bff608d029,
  0x27eb1649fa5fcaff6, 0x22c43f60b34fdc2cb, 0x210048f03dd2000aa, 0x270f22f1bc4834926, 0x330989bc97ce2e466, 0x32034bf12de355229, 0x322e34599982e30c2, 0x31a50004ef864a671,
  0x271a8ff3ffa51f1df, 0x22cc1c002e620e7f1, 0x30d985c4b3677c325, 0x30457f742145a3055, 0x302c7ee3f5a038fd5, 0x2fdd7fa496a02902b, 0x325689940edfc1006, 0x2670085a6208d9149,
  0x322e00241f0fdf19a, 0x3004810c25e43900d, 0x31f831c9fb6005028, 0x316e8d0c1ce1bb16d, 0x31758b6470634d180, 0x2ff8819c09e2ad0cc, 0x223f90b4e4e16f2fe, 0x2483120920448047f,
  0x223923e002c90a243, 0x22192f309a8dc4abd, 0x26711679fca5045e4, 0x276c0004ef864a37f, 0x25313b794ccee052b, 0x302c2969db4a5e76e, 0x2111237262021902b, 0x301c7eac0b465265e,
  0x2fe031c9fb5fc719a, 0x30047eec0a1fe9002, 0x3029843c0d2043006, 0x2ffd8233f71fad02a, 0x2fe880ac0d5faeff1, 0x20b83483f95fecfde, 0x20e548002c4a7062b, 0x2926082a4781fc914,
  0x244737890692080d5, 0x27172331c3c8bc705, 0x2b7d178497cdea43b, 0x249d914c41a613137, 0x31764bf12de35496c, 0x217186119502a1203, 0x316d8514cda148666, 0x26ae8cc46022dd1d6,
  0x21ec8ab492a2d8429, 0x28501b72994400a61, 0x33a610c80610a838a, 0x237f0040014fe6005, 0x314285c4b3677c325, 0x30458fc4872028277, 0x2ff48013f82043006, 0x31a186647060e7028,
  0x303b8023f74c727ed, 0x316d7eabf5a10b097, 0x316c8d346022dd0dd, 0x2ff8819c09e2ad175, 0x223f90b4e4e16f2fe, 0x2483120920448047f, 0x223923e002c90a243, 0x22192f309a8dc4abd,
  0x2a8b10c9fd25045e4, 0x32cd9df0c946fe003, 0x321c80a09de2850b8, 0x2fe0810c01a08b1f8, 0x31c1839c0a1fe9002, 0x266a1c721e80650cc, 0x2ff8819c09e2eb1a6, 0x339385bcbf84de69d,
  0x226b2f31214487216, 0x22143fa80184da5e7, 0x33be1928dfc010212, 0x2fdc31c9fb5ce72cd, 0x2fe3212c5ae0bc7f3, 0x31f890e4051fdd029, 0x30027f0408600d045, 0x30cc8e0c1ce050ff4,
  0x26d18ab45b1faafd6, 0x203110b4860fe8a8a, 0x31758d319a871c87a, 0x226f34ebfe2067027, 0x224390b4e4e16f2fe, 0x226d2f289acbc8485, 0x264436109a8fec006, 0x26b53569adc0c005d,
  0x2483120c2de16c37f, 0x32fe23f88fc902240, 0x226f34ec116727216, 0x20067f742160e71a1, 0x247d2a4aaf0dc426c, 0x226b3fb802c90a23c, 0x23251bf802042a426, 0x302d43300e80013be,
  0x305e3f9bf70c727ed, 0x2fee814bf8c84b16b, 0x3006822c7e2439014, 0x30287fa4009fc1021, 0x30047eec332383073, 0x3297242178e266fd6, 0x220a9254e7a5e5204, 0x296e0aa1958732a76,
  0x23f03af128559c24b, 0x29c60e3af58e486ae, 0x26541351214ff074d, 0x26ad34e81800ba644, 0x2fee839cae1d9437f, 0x2acd123aaf4479045, 0x23ec4560f784de6e1, 0x227303a09b40e28bc,
  0x22733fc80184e2082, 0x247f2a9c2d80c0484, 0x332e24209c4ff4707, 0x31a185b1a64d3a060, 0x254e454816a10b073, 0x24812a811fca9e47d, 0x265c241002c4da058, 0x269d0304cb89087fb,
  0x237f34c9ad4d5a6b7, 0x2fee842c1ce3430b6, 0x26e21389fe84e67f9, 0x223b23f88ea50cabc, 0x224656a88dc90132c, 0x28bc1f623107acacd, 0x200613782044da06d, 0x264532a999c0067fc,
  0x339d4320e526a12ef, 0x203710d80ba74d3aa, 0x27fd002884c098219, 0x266b90f9c841702cd, 0x300083819c4c72691, 0x26e047c02e12540dc, 0x30828fe82d487e4de, 0x270f390cd74ffc41d,
  0x266b3741bd4e34717, 0x2fe483819c4c72691, 0x32bc1669ff63f9000, 0x319d8f8c0960e5071, 0x22ce3ff801e0b119e, 0x26f538d1c5ce1e721, 0x267131c9a44cd66e8, 0x270b05c1ff9fc9070,
  0x21620b42000f1e2cc, 0x2fd9835417870037e, 0x210d1930c810027dd, 0x30cf0028df4650110, 0x302e803bf61ffd1df, 0x23253f8486e029020, 0x2fd67f1c18a4b5038, 0x308a84a9b51fbcfe8,
  0x31d78ffc66617e9db, 0x31598f926f839d227, 0x30ea4e3071a03d1f3, 0x27128088c7c2bb187, 0x32fa401054e256322, 0x23801be8ca02206ad, 0x302981c4d3c2c6005, 0x2fd87ff477dfc902a,
  0x30357ebbfc6743034, 0x302b8163f95fed015, 0x210b3ef9644627256, 0x26e93f1c01e253354, 0x2320400caf464e122, 0x339a16482d458e0b4, 0x31c44b6853d2b2113, 0x290120d45221733b8,
  0x20aa16182a522a447, 0x22cf0728b3415e2c5, 0x211035682e5006007, 0x21630028e006fa328, 0x2fe481540a607134f, 0x2fee9d7c216437014, 0x293140141151b06ca, 0x25d41671a2859a0a5,
  0x205d1db9b2414e061, 0x22d016744e61583b6, 0x268a1668294000671, 0x263900284426bc805, 0x32b98aa9088d22163, 0x253316ec1b9fbcfe8, 0x30a67fec118a5a2db, 0x301f7ebbfc4a5e307,
  0x2fd87ff477e68f346, 0x2fe482fc0aa053038, 0x25353b8ca3dfad000, 0x279929c1c524431da, 0x270984141d62280b5, 0x28f826a1371202806, 0x26f53828b0816a4de, 0x304882fc1620e1155,
  0x27e88dc4e55fc905d, 0x290534c0b1800e91e, 0x335f26b958522a0e1, 0x24d91494cf9648446, 0x2328088042d00e00c, 0x2422348858cc72005, 0x2fd87ff477e573155, 0x30357ebbfc5ffb046,
  0x301281e3f79fd1015, 0x302a814c0e1fcaff6, 0x30007f2417609105f, 0x3202857c1ba14d01f, 0x23079a34d1c64a805, 0x253316e94b45b652f, 0x2535164c8856c26bd, 0x31143749af8a70714,
  0x31fc8a442e60eb09e, 0x302526f9e6e0e32bc, 0x24dd137c45a0b10a8, 0x22645881061202806, 0x24d6006136c4ca4d9, 0x211040415a05946d9, 0x26910b198e400a328, 0x2ffe8efcae62aa422,
  0x3147403bf5a070fd8, 0x2801193848a00e10c, 0x29660af260828a320, 0x303394b409e69b175, 0x280936ec6f217f25b, 0x31553389a442c6328, 0x2fdd8d2bf560712b9, 0x26f332e069207716a,
  0x2ffd8230010d74003, 0x302c80ac0d5faeff1, 0x30297f1c66a03902b, 0x28d83653fba75f085, 0x29772598441011045, 0x246e4bf92e12da49e, 0x23250b50c742ca989, 0x26d319085c063614c,
  0x205d1db8c98f566c9, 0x280a000cbf40b63b6, 0x32b98aa99c4d22163, 0x2fe38cd4071fab038, 0x26ca7f74ebe10b029, 0x31327f2417e0548d8, 0x2fd6822c0020bb048, 0x31a58efbf7607702c,
  0x2ffe8b5197034902b, 0x200435d3f600066f3, 0x277a2959de4650809, 0x25313be14bcef652d, 0x26bc0881978a6677d, 0x24d534347563b6721, 0x3082374048d6826cc, 0x225f26c89789ae25d,
  0x24dd1309b24d964db, 0x23b726f0030e367af, 0x29830a5816c76c05d, 0x23cb3b912680c0001, 0x303313a818e04e8a1, 0x32278ebc7fe3330bf, 0x31f38acc7c937c1ce, 0x2966256271838d01e,
  0x24528089bf82c7187, 0x26a615025b8946b1e, 0x244945b8ff4e0c157, 0x227104809bc11eb26, 0x23f31391e84d5c298, 0x242221245e01108bf, 0x242b4061b463af331, 0x232905a8b1058c2ca,
  0x22d01670df42ca003, 0x21f353087b26c0111, 0x21833288dee56ca71, 0x273885da70432c9b1, 0x24753ac1c6dfcabd0, 0x26f108ca5a48fe959, 0x2424480905ce02126, 0x333805d8b0c152911,
  0x24244bb109865280d, 0x2e721be8594844003, 0x30bf7ed80022aa111, 0x31688a0c5162f0fd6, 0x3029903410a0fb120, 0x219d8b8c17dfc902a, 0x30008de40251e735a, 0x270f0b69b88260fd5,
  0x291f22d02d20cc426, 0x20fa16383e058a0f7, 0x21eb99e90ad0182cb, 0x23a295b29b841ea61, 0x221502126c430685f, 0x2475964bf961e10bb, 0x33b6378846676a959, 0x22c3054c1d1202417,
  0x297f25c0b2000effd, 0x246238b85d124c102, 0x266a4a5a60c64e80e, 0x30859a78445d94632, 0x268a0974bf608afee, 0x26688d0c1ccd84149, 0x27c45559f7a772481, 0x280f000817479e05b,
  0x26910b10444c7037d, 0x302981d4314001155, 0x218f8003f920bf02a, 0x2fd9004c570e6c9a9, 0x2fdb83ec5c5fccfe3, 0x20053eec026014feb, 0x30bf82118cc33afd8, 0x31db80646f249efdf,
  0x211f965cb1a40d14a, 0x2fd7800c40a340325, 0x27b6193a0392ee4b3, 0x270f0b69b88260328, 0x21fe059909884c80d, 0x245a3228e1e0e2a65, 0x22c507ba6d435c91f, 0x30c416583e858e0f8,
  0x26f50a0a574926fde, 0x20d0161833520a437, 0x21621c005a1021338, 0x301b806bf666c2691, 0x31d41c12ec9022192, 0x311c87f43ba21f14b, 0x237f343c8be24711e, 0x219c2c6173c6f8713,
  0x274c8ea4984660632, 0x27328f02768e909c5, 0x25d831c063e0709b1, 0x266a0dd1904308009, 0x221537d3f70caa1c3, 0x308c86f1be442678a, 0x23832edc48e45f14b, 0x310f87743fa23911e,
  0x25d99280df8e27261, 0x268a0cf1b242fa061, 0x28d8329c1cdfdd045, 0x30ac1e6017476f3b9, 0x270e3718008dd2814, 0x26b7003087223e6f4, 0x266380041c0d9269d, 0x266682ec0720904d5,
  0x24d73320b30d084d9, 0x24de9cd95c09b6667, 0x22aa58a0a1d680263, 0x20b520824c4d98b2e, 0x243690ec208ce20a5, 0x20d3999247c8b2905, 0x28541c5997c1f8645, 0x22cd40a9b390dc3ab,
  0x271626a18e0e36009, 0x221c216447cde070c, 0x26c935a9afcc66006, 0x304890eca62039070, 0x256e26b95b600105d, 0x24dd2b8136cade4d9, 0x267826f003085666f, 0x2b2c13fad004c6a58,
  0x20b2871904166c2b0, 0x20ca493918523a42f, 0x281633d199c20865d, 0x26c988f9b8c4d42cc, 0x31f87f7417e0550b6, 0x31d58994001fc9073, 0x24df131c2096826cc, 0x20bd1619b691e4426,
  0x22c905f8b1c17c2c5, 0x237f4d1a05e2800c0, 0x308580040aa4a108c, 0x219e981437a08afee, 0x30348164051fda68a, 0x2fe87f040f2076ff6, 0x30467fa3fc5fbb006, 0x3087815c871766739,
  0x2fde801404a12efe5, 0x2ffd8143f5e009021, 0x24754c491ba3f1042, 0x295d249a5d4918959, 0x32064bf92e12ee4b3, 0x327e18f8422343073, 0x30cc8e0cee464610a, 0x223123e88c15543cf,
  0x2483119920446447f, 0x30888d5802cc647de, 0x23283c890b61ff0d7, 0x272135e02e4baf031, 0x214138684dcde2119, 0x27170ba1c3c2da6f5, 0x26630018df0dc4130, 0x29510919ba50284d5,
  0x2691860cc2a44a47d, 0x26c23caccec4d66f8, 0x2fff96186f4c7279c, 0x281638d052e58c773, 0x27b4211c40502a2cc, 0x24d2581a060f66a52, 0x22730001380d14632, 0x24d913a935c4e84d5,
  0x227926e89dc9b6276, 0x2b02371a0640184df, 0x20b321300025008f2, 0x311f26da06a1c642a, 0x225f8003f920bf070, 0x29313660b34adeb40, 0x307088f936503668a, 0x2b4012f4001fc905f,
  0x268a4989b3059a56e, 0x303a000002000d0f6, 0x321d80e3f561defd6, 0x2721194a0760f8364, 0x294b098437a1186e2, 0x312539d1218ef26bc, 0x281e7fe1cee2e1138, 0x237f36498c8ce2328,
  0x320a23746f61bd08c, 0x3306986cb15ff5363, 0x30427ec4091fd6bb3, 0x2121963481a3b6fdf, 0x281f3808c94258327, 0x308c1bf9b24010006, 0x3250345867d346817, 0x303a8003f920bb02a,
  0x27b3818bf8dfacfd5, 0x281e87b18ccf68a53, 0x305f82402e4bae328, 0x314a5a01b2d606818, 0x27203661b8d033139, 0x24dc2692c0d04081d, 0x24d513980009c068a, 0x227626c89d49ae274,
  0x2821006137c4f24db, 0x308c1bf9b2400e329, 0x31ac8a24bf1ce450b, 0x3250345867d346817, 0x30de8003f920bb02a, 0x26cb82fc1201725d7, 0x281d3901b32272b40, 0x2ffa9b1c828d786e2,
  0x21238ed9d05fe5076, 0x282005a4198ce86e8, 0x22c305e23c8854b03, 0x20bf16382f858a0bd, 0x200741145001802c9, 0x31ac86f42306fe6c9, 0x282119294a9ce450b, 0x336390511ba37a329,
  0x27b65dccc3658affa, 0x2951090bf62048326, 0x2324194059504647d, 0x27b67f3406e11837f, 0x2951090bf62048326, 0x237f3648ca104847d, 0x200840f801d04508c, 0x282386f40e864a5d5,
  0x246e3bc43a6460ffc, 0x210a93f0c7c210989, 0x26e2479a094f20323, 0x305f00049fcc706e9, 0x20bd16182f2000fe4, 0x22c905f8b1c17c2c5, 0x200705a90a05960c0, 0x282620dcbb61042cc,
  0x308c1be0dfcd92163, 0x25d71942092055250, 0x282229a9df859f351, 0x3181978439201f06c, 0x236494c002103ea90, 0x23252eac3c6062003, 0x29a340bc1ce3f0fee, 0x30458003f90d1619f,
  0x303b81a40b0b1a780, 0x2ff17eec019fd0fe0, 0x300284bc21e056ff4, 0x30287ebc012042fde, 0x24b34ae924ce426bc, 0x216d37a8506382977, 0x22355558f3a19870f, 0x269034d89a8ff6485,
  0x2fd87ff4338c726b9, 0x26e340a1ba02471db, 0x25b016683091e6825, 0x31d558489ba2644dc, 0x2849135a09e0cc41c, 0x23290b292109ba0b5, 0x308c1bf8181ce4009, 0x301b9774cd043601e,
  0x3045839c941fab024, 0x318310a978cd6e69b, 0x2fd7437811a0030f0, 0x22a84bb92cccbc3ab, 0x282822d9c3c2dab2e, 0x2060946016c90826d, 0x28be042c2163430b6, 0x23ee23e952516c08e,
  0x2483124ab1c7f0acf, 0x200b24089408fe24f, 0x227213609a88fa829, 0x226f2a5bfba16c274, 0x28d241500184e254e, 0x32ad13a09c84d826a, 0x282b0034e4c4de079, 0x26c202d92104d826a,
  0x31a11399fe616c060, 0x247f32ebfba10b073, 0x23e346920a88fa829, 0x332c1209204480ae3, 0x247a24211f15c482c, 0x224023f88fc000486, 0x22cc416ccb0482481, 0x28228460df06fe6c9,
  0x2fee928002103e007, 0x301c7eac0ea0e71f8, 0x282686f421608b298, 0x2817348c30658affa, 0x30f18189a2c33e9a3, 0x325102e9a85ff0fdb, 0x300a24288815d03b5, 0x226d41441e201306f,
  0x333531c9ae44d482b, 0x320682141f4650824, 0x31db7ec3f98dc4130, 0x33512ebc0a8dd0123, 0x23252ea94d4efc2cf, 0x25b02c69e02000fe4, 0x30e341382ccce84dc, 0x308c1be0dfcd9282e,
  0x3250345867d346817, 0x2fee842c0020bb02a, 0x2822839c7e21bd045, 0x2fd5004207dce706c, 0x2824878ca6206301c, 0x282682402e4bae328, 0x33649194c3658affa, 0x2ff87ec409137f172,
  0x205d350c76e0f106f, 0x2ae81dac944dd0123, 0x282b136a0a090a220, 0x22cc41698e4d7226a, 0x256e26b95b49aa56c, 0x24dd2b8136cade4d9, 0x2b0837793780192ed, 0x26c8574818105e270,
  0x30457f701747710b6, 0x23b646c194e4a3073, 0x30b63451b20908830, 0x2060417c6ddfdd085, 0x27ca13a96f51343d1, 0x32ad34539c80c2831, 0x23d17ee3f5a062fd5, 0x20092e909d0f9489a,
  0x2a523da3f8cc6406a, 0x308c1be0dfd0647b3, 0x30008153fba4a10de, 0x268b0cfa68d02f05d, 0x272b4f085f0d9282e, 0x2bb39834c3658affa, 0x30245f81cb5fd6fdb, 0x302b7efbfe2084fd8,
  0x31ab4184b1a40d1db, 0x22759dd20c400f088, 0x33b946c194d5d282f, 0x23252eacb38ce2221, 0x26bc05c975c650823, 0x26e20981ba0246721, 0x24db40d4120e3414b, 0x268426b99909b281b,
  0x24dd2b81354cc62cc, 0x242726f0031606820, 0x2b3b1472c244e00b3, 0x292a220a3e0841071, 0x26b7335036cc700b7, 0x308c1c09b88652833, 0x272140ea52c2610de, 0x31384f085f8e74486,
  0x28347fe1cec2c672b, 0x272133818cc1702cd, 0x20a4479030a2fe6e2, 0x306620602d4850931, 0x24d626c1369610835, 0x200027013489b8691, 0x24df41b003261d116, 0x270f34e1ada5d80b5,
  0x330f58a8a1a4326f5, 0x269848f1171208439, 0x2ae88aa82d49b6837, 0x305f8381bc4dea6c8, 0x2b4012fbf920bb048, 0x256a58a8a0d622265, 0x290020c0b0cd702cb, 0x31b98f84e55208439,
  0x315505a9365070007, 0x30703869c14d90ae8, 0x225e7f2417609105f, 0x2b251492cb44f8b40, 0x26b816595a4592565, 0x291422324708622c3, 0x2007163838458a0c6, 0x315505a8b209ae839,
  0x305f8381bd4d90ae8, 0x2b4012ebf920bb048, 0x2568163958562a281, 0x290421c8b0cd702cb, 0x20b841d0338588007, 0x2ae833818ccd386b6, 0x270d37a9c14e1e6c8, 0x305d8381b88e426f1,
  0x283482fc122000fe4, 0x2278967c1c65782cd, 0x24db41b937d06c4dd, 0x28391649b609b2838, 0x2b4012e13500184d7, 0x2567163958058a55e, 0x283b0038b0cd702cb, 0x24850301a28dc4163,
  0x308d194a0ce118381, 0x32fb7ee40a6062fd5, 0x303b81a40b2028fe4, 0x2ff17eec019fd0fe0, 0x270c0d444b2057049, 0x2fd78074561fbcff9, 0x24b34ae924d31246e, 0x231f0844ba65d0977,
  0x26c93c80c8c21527e, 0x32ce33888855d282f, 0x232638943c464a5d5, 0x283a35b85b0d3a140, 0x28f22158b34ba60b8, 0x268a167830d262413, 0x24850301a28dc483c, 0x30317eac236118381,
  0x2329419c379fb8fd6, 0x2bb398341d9ff483b, 0x31db7efc109fb0feb, 0x270119384ba58d206, 0x31012ea98c8258324, 0x283d3d9a948f68423, 0x308c1c092140c068a, 0x26e241e4379fb908d,
  0x33025d99e4d3441a1, 0x302c80a4819fdb042, 0x212a18e84a0636127, 0x302b8248c9c25c321, 0x27b51949af131246e, 0x25d59670c90f56671, 0x23817391b24dc683e, 0x27934d106861bd08c,
  0x32067f6c10a604bb3, 0x212a18f84a6059014, 0x302b8248c8c256321, 0x298841f9e446526bc, 0x210884639c8d92328, 0x2790191842a4fc31f, 0x2fd583d98cc010840, 0x27b47f1bf71fad031,
  0x3331529a104f66a52, 0x20b94211ecc8461f4, 0x3219004c87ce426c9, 0x270b498904c59a5d3, 0x315505aa10c14e2ce, 0x30703199b8a43e68b, 0x3072812cb3e09105f, 0x24df13d13744f1089,
  0x31538a1c67a0b10e1, 0x24d826d0b290886d9, 0x20b326e137858c2c4, 0x32fb9a492144e9155, 0x308d82f8b24db1048, 0x270e1611b660bb029, 0x25f326b003245a4d5, 0x22c616213609b4845,
  0x22748aa82cc9b84de, 0x305d8244bee692485, 0x256826a959c594844, 0x22c426da1180184d7, 0x22748aa82cc9bc2c6, 0x308d82fc1c090a71a, 0x256a59d0a2dfc9029, 0x25f5978c6765122cb,
  0x24dc26f211cdb426b, 0x270637f09d22aa0b3, 0x305f97dcd2490a71a, 0x22c735abf9205308d, 0x284526da11858a6b4, 0x31402b48b24aca4d8, 0x277842417d245a2c2, 0x308c1c092140126e2,
  0x30317eac234652833, 0x23252eaca620390f1, 0x30de8003f925f7029, 0x2fd98b826208db125, 0x300a7f5bf6dfcd099, 0x2fd81931eda57d009, 0x3049873c4d5fbeff3, 0x26c8086cbf4a6c5c9,
  0x26901654b196c07bc, 0x26c20a49a2907b073, 0x22cd41a0b3e6a2842, 0x22609b282ca1c6843, 0x325c8fe937908e4dd, 0x31f182c438651333f, 0x26e2424801e33d19d, 0x25d58460e0490a009,
  0x30457f740a611a325, 0x246e3bc2120652833, 0x27ab93f4ba65d0989, 0x307397e9b2507e326, 0x33b946c194cd1483d, 0x200102e8edc0b63cc, 0x308c1c0921401284a, 0x25d586f3fba05308d,
  0x29a20d09b89092325, 0x2fed8214c09766793, 0x303c7fb40b2029206, 0x231d0940c6c24f046, 0x2fe5815c12464212a, 0x26bc4c491b9ffb012, 0x297f25c25d4918329, 0x217335a84d864c7ab,
  0x27c134504ba5fa6bf, 0x27ca44d0f320e605a, 0x308c1c09214dc684b, 0x284a7ee421605308d, 0x28417eb4ebcce1264, 0x26333da40c5faaa53, 0x2bb33c9a6883430de, 0x282f8214c08d9283e,
  0x23272eb4819fda060, 0x212818d849e059014, 0x23210950c7c25231d, 0x271219284b064612b, 0x284c35e40ae092328, 0x308c33898c8650326, 0x320a2372620f6b0de, 0x27b683e8591ff5363,
  0x24864a584b2084324, 0x308d8460e0490a84d, 0x3031814bf59faafdc, 0x284a529a105fdd045, 0x22343199ed0ce1264, 0x23294199b8d096aab, 0x283d839cbf464c84c, 0x23cd02e8f3e77268a,
  0x24840300c9d09d0ac, 0x304576594b21bd08c, 0x31b78d0c1ce10afee, 0x246e4c4043a3c53b9, 0x330683b3fea6c720a, 0x2fdf8213f61fd6bb3, 12763] : List Nat).map (expandReplayWord 5)

def c_S1_1 : List Nat := ([
  0x212e348048658d206, 0x205b1e61b0829268a, 0x2aaa1e7c330902668, 0x223323f88c48fa230, 0x248623d2aad09f32c, 0x247f11891f44613c1, 0x285099608cc902232, 0x206002f226955468b,
  0x205d1e7816c798000, 0x23281931de10a2001, 0x2988236c4961bd08c, 0x2e738d39ed9fb3170, 0x318e338042c0125d5, 0x308c1940c990a484c, 0x32e84c491b8ef0851, 0x27ab3389ed64fd2e9,
  0x28532eacb3a680324, 0x284e97ec230908327, 0x284d86f4230702854, 0x23284290c9d0a6485, 0x33024d10684dc4833, 0x302b824c0b2028fed, 0x26e34f08df50aa6bc, 0x20b805b0b4059c720,
  0x318e90dc18a0712b8, 0x30662134756295139, 0x30de1c0a1521193c2, 0x272005c215e11c832, 0x302981c4f0a1186e3, 0x30de7ee4001fc902a, 0x305f4f005ee1ed062, 0x26e31bf1c810b0855,
  0x30de7ee40e278508c, 0x33af842c0a61ed062, 0x29303648e050a902a, 0x27dc194975c170857, 0x27748510c990a4003, 0x25333bb14c4eea52f, 0x231f2e285890012fd, 0x31e2191971c6425c6,
  0x20b942cc828f2302c, 0x302981c4f0a118721, 0x306286f3f71fc902a, 0x23292ebcebe10b0f6, 0x28041932149262413, 0x282f364829e5fa2ce, 0x33c28461a2c64e85a, 0x30de822bfba053038,
  0x2484429cbf631d062, 0x33b955588d04ea55b, 0x308c34581810b6850, 0x2fee842c0a60713c2, 0x30738c7418a1bd045, 0x28505559f7a7731a1, 0x227013a09b84e485c, 0x22c41630b280c226a,
  0x20b526f98e0dd2707, 0x2fee7f240aa16c2ce, 0x23cb13600191407a1, 0x2b0913822f810a691, 0x229847c1080d5e3f3, 0x22cd05b8b2416ab27, 0x285d0734bc522c44d, 0x24df0b11c6c0c2273,
  0x30de9e142301700b5, 0x324e80dc2fdfb6fd9, 0x23ca46901ed142061, 0x22cc4079b0c7d0690, 0x2441495836d67628e, 0x33c28461b8c6fc85e, 0x2fe482ec0aa053038, 0x2fdc8c7418a1bd000,
  0x28593902160702854, 0x28198a5417e0900b9, 0x24d513982cc84cb02, 0x227626c89d49ae274, 0x268a40c13744ee4db, 0x232742d1378019071, 0x33639051af0650852, 0x2fe680dcd982c8ffa,
  0x3009825c029fd6fdb, 0x2fdf85fbf6249d00c, 0x31db965c6f202324f, 0x21238d025b89472c6, 0x27060ab9c682966e8, 0x2977259bf5e003102, 0x245b48f9168e1e16d, 0x22c707c0b141eeb2f,
  0x285b35b8aa85960fa, 0x226b049a318808060, 0x227342e89d41311f9, 0x2079450817c4dc85c, 0x26c31f41a407948d2, 0x20db59d8a3859880f, 0x308c1bfa17c88292b, 0x306286f3f720713c2,
  0x281f90e27802f70f6, 0x285f8461a28c70860, 0x30389e11b8d0bc37f, 0x26cd87b418a1bcfdc, 0x2feb5d9cc1a0ecffa, 0x32068edbf7e084fd8, 0x23290980c9423f2c6, 0x26c94309c0464e12e,
  0x302a814c0e278508c, 0x30de7ee3fba00105d, 0x268b42dc7e21ed062, 0x2fed9de4b04c70860, 0x283f4c491ba05702c, 0x272135e02e4bae328, 0x2b40365a4c0d93048, 0x33c286f0001fea6cc,
  0x30f6814bf720c5038, 0x30009d7c0aa10afee, 0x26e342f0dfd0bf05d, 0x25d603020bcd92861, 0x20b92eb8ca10a4327, 0x3048390a075296130, 0x281a4981b24e74486, 0x31d589c13650364db,
  0x30820b29ced6826cc, 0x226126b89749aa25c, 0x303426f0031fda4dd, 0x2ff17eebfa1fc0ff6, 0x2fe59d0bffa34b1df, 0x2fd87ebc5a9fbd184, 0x24b34ae924d2b2475, 0x214137884663b6977,
  0x26e80919c3c2da6f5, 0x23cb34809c161041c, 0x22750318b310148a1, 0x20d348002bd23c0fc, 0x2b1120b2cbc8b2904, 0x226835b8aa962a436, 0x28c62021a7450e699, 0x31f94560f7d1503c1,
  0x2fe23d089bc0e53c3, 0x277a2959de4223019, 0x25313be14bcef652d, 0x2b984321978a6677d, 0x2ff57f14ae4d90639, 0x2fd58314a75fb9038, 0x316a7eebfb67792c1, 0x307c379997034903b,
  0x2fd67f1c0ae058004, 0x210d4c411b22533c4, 0x29820a28c81002327, 0x30279a6c5d52cc15e, 0x31bc85fc96e067296, 0x2bf15cc9c810ca6dd, 0x329d7ee40e1fc52b9, 0x30294f005ee1ed062,
  0x25911898e042fd02a, 0x232643316c8a722ba, 0x253639094e0b226e8, 0x26713640df8c7258e, 0x30007f240a9fc50b6, 0x334594f44e459e660, 0x26b005a419881b3c5, 0x232743382e204a2cc,
  0x252b3b90000a6c538, 0x27752979dd0a5a773, 0x25353bb94cceec531, 0x253639094e10d0714, 0x29a236418e577058e, 0x219f7f142c9d94671, 0x28678003f9205437f, 0x329e89c8b3ccc0327,
  0x240d9e2ac084f5345, 0x21a137110a4169066, 0x26e91939640b64381, 0x237d39082e50d2866, 0x2fe481540a6071022, 0x241387b418a53afdc, 0x286a4020b3cba8931, 0x20b51610b1059866a,
  0x32b90b1801620e10d, 0x329d7f240aa053038, 0x31ff8ccbf59fc7062, 0x31f24df073a44f1d7, 0x29c60e3407a3e7159, 0x32f8808c70230f265, 0x22c90790b1c1e315b, 0x20e89490b2800f188,
  0x2639883843416a86b, 0x2fed9de4a765832b9, 0x30389134455fb0ffe, 0x316a7eebf560c4fdc, 0x307c379997034903b, 0x30257f240aa052004, 0x286a16682e20b10e1, 0x27737ffcb0c37666a,
  0x319d8f8c1ca1a30a7, 0x28f8335a1b000f19e, 0x30221be98e4a72327, 0x302981c43860b0ff5, 0x2fed9de4b0653b02a, 0x2b9843241e5fdd02c, 0x30f68313f70e40865, 0x302b82fc000172869,
  0x286b894cc4531210d, 0x32229c8cd941650e3, 0x23ca87ac01dfb0ffe, 0x226f02fceb278c8a0, 0x32c30ddbf9244d115, 0x3105853a60e254fff, 0x24dd359a3487cf0d1, 0x26b513681e04d6077,
  0x22c930589d000c2c7, 0x226a164a1b628060c, 0x210d13809c81664de, 0x30227651d2620e327, 0x2275305a404158fee, 0x325f4541ba0de2414, 0x286e08bc8a4d323c2, 0x237d31c94e464e8f8,
  0x302a814c0e1feb022, 0x302c7f6cef258329d, 0x28655cc21920f2fee, 0x286987b4189fb8720, 0x210d815c17e0000b9, 0x30e3435c4a6622989, 0x2ffe9114e466ca0b2, 0x28a01e543d600efd8,
  0x2fd5137817e7593c6, 0x265c0d240ee2d4fdd, 0x2ffd82300120f86f3, 0x2ff68c23f81fbcfe8, 0x30e17eb3f8dfc8fe5, 0x21ce8ff99ad0d9058, 0x31dc875407a2b29be, 0x286d135823516c3fc,
  0x290534c2478fd02c9, 0x32008bb2db65a4434, 0x26e813a81d915a3e0, 0x26991e109b000c8a8, 0x240b4ac845d19c09b, 0x30b94bf85ca3886bf, 0x324d8dc427a24522c, 0x22c3437840458c007,
  0x30388110df4c724de, 0x33bc960ca76055029, 0x286483cbfba058fed, 0x33514349c810cab98, 0x2fe383145a9fba2cf, 0x25b991689d4c10fd6, 0x248512bab5c4a647a, 0x25e11091be442a5e3,
  0x24292ef9094bb842b, 0x2327438002884e5dd, 0x2ff58110df4c72539, 0x32c194ec0aa053038, 0x30797f740b1fdb3bc, 0x28693902195730864, 0x2fd87ff412059f351, 0x2ff680940f1ffb046,
  0x30007f24176056fe5, 0x2989086c3da0c4fdc, 0x3226803c456253311, 0x226f02fa2807950f5, 0x20b2871a1ae78d3ac, 0x28f8437488a723365, 0x339a16482d458e0b4, 0x286f26e89be22d235,
  0x291d0630b1000e2c3, 0x22d938690b44ea609, 0x26b409aa5d0916b85, 0x26e813581b118a3d8, 0x26991e109b000c8a8, 0x240b4ac845d19c09b, 0x30b94bf85ca3886bf, 0x24d9132427a79122c,
  0x24d60064d089b6265, 0x31091be98e50e22ab, 0x329d81c0ca613b019, 0x219f4d1867231d062, 0x2fee80040aa05237f, 0x2fd687b3f71fc7079, 0x302c7f6cef2582fd5, 0x2ffe7f8bf75fd103b,
  0x2fde32e0690b1e311, 0x200483e1bcdfaf16a, 0x286529b8ae1730864, 0x335143494e10d0720, 0x33c594f0c9d0e02cf, 0x322b43582d20cc40d, 0x23253ccc041fe010a, 0x315d35fc81e14b059,
  0x301618d0c80648326, 0x26e34399afe40e329, 0x21659b3885843021a, 0x31027f13fd616437d, 0x307d965ca75faf001, 0x219c8c7418a071042, 0x2fd67f1c0aa0529a3, 0x25911998e04342fd5,
  0x22d487a4d5021a7bf, 0x30594a59209fe0b5a, 0x315d19384be6ad0a5, 0x33508c2411e0650e6, 0x242b1004a1e7550f2, 0x2a610f5cb2667b0f0, 0x33b6929cada76b252, 0x30744e68691362183,
  0x30127f2bff64bb0bb, 0x319f969c40e0cf0d0, 0x2749085a1d0e2516f, 0x23264ae0c9063876f, 0x213819084ec653016, 0x319f969c19e1a031b, 0x295c1920c710ea712, 0x200310b0860434326,
  0x213b7f13fd6572165, 0x32cb94e8c6c270321, 0x2fe383140e1fbefeb, 0x30a08549b51faafd6, 0x33aa8794d423089b4, 0x333d87810ac401287, 0x32b69daa9843d72c9, 0x30bb83a26c43073b6,
  0x210c8a3a1d1fcaffd, 0x2876389426212901d, 0x32b90b2800d2b831d, 0x2fd87f34b2e53aff5, 0x211b7eb3f8e0c5038, 0x322b23ca5d4264950, 0x30323b2921e1cc10a, 0x29cc39fc11d7ba71e,
  0x23828791970349184, 0x21fb215880250ea7c, 0x221a32210a50ef283, 0x32ef001993842c218, 0x2388537083d4c81ff, 0x2213015217c744855, 0x20b543c001442a042, 0x237e2c71b8864c536,
  0x32cf47990a2164eca, 0x25b126f89e859e0c4, 0x33512ea4089e4509a, 0x23261bea57064887a, 0x31fa001885843021a, 0x297743da1d8638875, 0x336710b0860434326, 0x3356852c166572165,
  0x2b6c4ae21f10f515d, 0x213e95c859421a325, 0x29b50d71d34924645, 0x22ce19321f4e87032, 0x21659b3885843021a, 0x28737f13fd616437d, 0x2fe481540a60706e3, 0x242b8a5463a0c529d,
  0x32cb7ebc0062040b9, 0x258f198c1f5fbefeb, 0x29a30ce3f61fcd042, 0x2fd67f1c0006fe19f, 0x231d0b2a5dd0f6fd5, 0x24ad19185a063e166, 0x2484803c454219147, 0x32c88e2c29e03ab5b,
  0x304e29b8b4a04118a, 0x253317314c45cb3b7, 0x287829c1c50a6a301, 0x308288a0c90e240b5, 0x22cd07dc66e2430e5, 0x295c43e2db65a4709, 0x32879d543ca6a10a4, 0x32c999ec3c0856200,
  0x32b69dac9494c21eb, 0x21834bf85c676d253, 0x21344e686926a49b1, 0x2ffd92ec2ee0e8975, 0x248b8e248b2024fe5, 0x270c16cc2e613cb84, 0x334348e10b624524d, 0x287e0038b1418d1b8,
  0x265e1671c3cdea0b3, 0x20fb1661c261cb219, 0x20b8193842d15887f, 0x329d7fac0886fa638, 0x26cd87b4189fb9038, 0x300a8de40242c8ffa, 0x31827eb19acda524f, 0x3001881468259700c,
  0x28c7202c625fe0fd7, 0x209413782544e6097, 0x301f29c219e60626d, 0x309a7f240aa053114, 0x31418a2c5e1fc7139, 0x2fe67efbfae241168, 0x20707eabfba000fd8, 0x227400309c40e626b,
  0x207645081891a607c, 0x26901e51b087ce645, 0x214a214a1dd36a1ae, 0x2215367c3125a8982, 0x30f07ef4769726700, 0x3075964c1ba44d0d1, 0x30a67fec1d276d3b5, 0x336883321fa3f909e,
  0x279a390103d2573a4, 0x319e8cec7c60b04df, 0x271a05aa20000f222, 0x2327085a60cdd02c2, 0x3019338bc88ee42ce, 0x2fe429c219e606111, 0x2720207c1ca04b139, 0x319d8f8c1609be79a,
  0x3109863801e44519e, 0x306294ec0e0223019, 0x30f6814bf59faafdc, 0x30008153fba31cfe3, 0x216336698e50e2fe4, 0x2fe68c13f64cd66d2, 0x300c804c029fd707d, 0x31bc927bf7e084fd8,
  0x31028a2c6822f12cb, 0x2fd7800c5062d1120, 0x242b8a54268dc6873, 0x212f9818c990fa0b9, 0x322b24194e10ce94a, 0x318988a3fc203e10a, 0x287f139825d18e405, 0x295d09f9a747c08ac,
  0x33508c2411e0650e6, 0x242b1004a1e7550f2, 0x2a610f5cb2667b0f0, 0x33b6929cada76b252, 0x30744e68691362183, 0x30127f2bff64bb0bb, 0x33ca833c2be1a10a6, 0x269808bc2e652b09e,
  0x23c2467902ce182d9, 0x226b02b89c413a8a9, 0x207c3481bec4e86e8, 0x31da3610f9e5a88d3, 0x2b93380489930414a, 0x20b2871a2021a31fc, 0x291c216c48a49b0e5, 0x31b89a18b341f719b,
  0x26f0441001c58a0c6, 0x2187000471c70210b, 0x336923842ee4be9b1, 0x31c71c0842ce2c883, 0x24b583a4c2646e000, 0x23270b2a210e5476f, 0x20037391b201713ad, 0x210d088c066473107,
  0x304886e252825e989, 0x23803198df2062fd5, 0x2fe482e90b6083101, 0x273683ec5c6037000, 0x302f8210dfc33e169, 0x30f4374865021a483, 0x304995f2fc6414467, 0x3122378220a723365,
  0x24d913246e272b3c8, 0x324d38b220c9b6265, 0x24d7155cd0e3f9342, 0x200c26a9c38588007, 0x22ad320099a7964dc, 0x23ae5300dae46a666, 0x24290f598e44dea86, 0x200a81bcbcc8561ec,
  0x2b5a4c40590216885, 0x27792339cec902000, 0x27118b8449576671c, 0x21a21c1204645e168, 0x25862c416282d2886, 0x265e1938434b04584, 0x302981d499a04437c, 0x29cd3a026c4e64fee,
  0x25d9891a73ceb736a, 0x23772e64e3a55637f, 0x317b1bd97386f25cd, 0x21b43b286a8e92189, 0x29592391d9c3ba74d, 0x24b04ae92412ea489, 0x26b509b1a64230977, 0x23c135b85b0d3a140,
  0x28ac1efa3107ae8a8, 0x33c3138816918c404, 0x209313781c84da06d, 0x288700309d413026b, 0x31e39b382e275a327, 0x309a7f24371feb022, 0x237c818bf56075266, 0x22d337190991e735a,
  0x30c783cbfba052b5b, 0x28844c4843529412f, 0x336b086451d10a165, 0x2585196160c657138, 0x232f2c48cb8b0e32d, 0x29e09b144e910c58b, 0x336c1bf85f1fbafe0, 0x28880d91bd50fd02f,
  0x232980b18c864c94b, 0x212918e84a0636127, 0x23230958c8425431f, 0x21684449c4864a12c, 0x22ce32f1b20166164, 0x2fe080a3fb66c22d0, 0x302f9b60dfc2f8fdd, 0x2bf186906c8dea87e,
  0x29ce4459ac6246000, 0x25390868594702976, 0x2fd73878772002000, 0x296c3822230965137, 0x200029c84342ca381, 0x329a5be8bc138a1c5, 0x210d4469c8ceba49d, 0x31079b39b2275a326,
  0x303a9330ca602d239, 0x32af877bf5a038fd5, 0x26331be40c53107b5, 0x2fe486e108e202380, 0x3076444c34a1910c3, 0x219f7ec3fae2e2bb9, 0x301d817c01dfbe37f, 0x3098827425205d020,
  0x30378d4470c648712, 0x287e872cdb139c88b, 0x3106933c66e2426f5, 0x30f285245d9fbd0c4, 0x21eb99e90ac401287, 0x335292a4ada56aa61, 0x328538222312da150, 0x2007163838458a0e0,
  0x26f120a240415a2ca, 0x247485dc97d362187, 0x210b2c705a111d369, 0x265e36402cca6c326, 0x303a9330002473107, 0x2164444bf921b9029, 0x329e1c0423833f171, 0x29e10bf1c8481b3c5,
  0x320a2342fc0e5b149, 0x31e39b382e275a88f, 0x309a7f24371feb022, 0x237c818bf56075266, 0x22d337190991e735a, 0x2fee81494dc5a4b5b, 0x288d193a21e18f079, 0x271c39d920421522b,
  0x2168447163c662bb3, 0x28900d10e0902322f, 0x237c32f19c56b4169, 0x322f8a5bf89feb022, 0x311e9340dfcbb3123, 0x317b887c3ba1fd11c, 0x230d2c28c30b0630b, 0x258b187962461c587,
  0x31472409ce8345224, 0x232744326248d410c, 0x336705c02cd1227b5, 0x30dc7f13fd60451e3, 0x2fd581d499a134fe4, 0x3029479cd686f9031, 0x30ef7eb40720f2fee, 0x22d3371909a18f2af,
  0x291f07d8b3111eb5b, 0x28890b4a24226f110, 0x2feb83ec5c5773076, 0x2fdf8210dfc33efd8, 0x31087f7c27cdc902f, 0x294b241c01c219147, 0x302e81025d911701d, 0x3098827425064e12f,
  0x23264d12248e25356, 0x2eca05a94d82d058e, 0x2380847067c001239, 0x23264498684dc4878, 0x20b529b05a021a58e, 0x289285948e1d946c8, 0x273980a3fb66049a2, 0x28788210dfc2f8bb3,
  0x289416a2d6c9086e2, 0x2539086858c7026e9, 0x274023d436228c000, 0x22ca26ea254e34ffe, 0x270538b8b305842c4, 0x22ce9b382d4e1e6f5, 0x22a77eac0ea4cd219, 0x26988cda4788b8b2f,
  0x20e19af8b1800e905, 0x2644142249c202915, 0x229359b1191648446, 0x28963fe199855a654, 0x24de47c0b089a82ca, 0x270f3789bd4e0a717, 0x30701674d9c1700b5, 0x2fd581d4999fc9058,
  0x3139957c3bdfad01c, 0x28958244888e4040f, 0x22c7055a40500c4dd, 0x2264164001d620418, 0x289736c136c4ca4d9, 0x26c805c02d42d010d, 0x30dc00048e620f367, 0x301c7eac0ea4ccfe4,
  0x240f89ccabe1defd6, 0x253715c2e60576720, 0x2bf087b91ae001029, 0x212f193224cb1e311, 0x2ffc39dc4e26d694a, 0x30067f040d13c1362, 0x217c4d19ce5fe8fdd, 0x312c905c0be6d837f,
  0x227a967c16a2b0ff9, 0x30a88129ba51284df, 0x20da165225a22d1fc, 0x31575c94b5487e92a, 0x24de44c1c8a1b526a, 0x21680858df87028f8, 0x2eca3389b2016a536, 0x315e870c1620e02ce,
  0x25b1390103e272fe4, 0x24674c48436444326, 0x30448bd3fea6c720a, 0x319e8cec7c52572b7, 0x21689359b8d132007, 0x21a1194c05a3c665e, 0x2b5a16a2eccf269a2, 0x294b2413fb6085302,
  0x212f7f8bfa2078ff6, 0x2fd77ef4049fca327, 0x309c7f84042207067, 0x335682cc8822df19f, 0x21680858df9134712, 0x310732f19c4d900b5, 0x31397f24370001239, 0x22b85cc0aece4040f,
  0x302f814c0ea4cc537, 0x2b5b1699b8d13315e, 0x24df13d0c990f12cf, 0x288547c226131210d, 0x219480d9ba083c164, 0x20b534585a021689b, 0x33618839978ce26c8, 0x219f4f085f06fc89a,
  0x2711981058ce569a2, 0x26c805c02d42d089c, 0x211180cc8e620f367, 0x2fd680e3f56075266, 0x210a915a25e55f0ef, 0x31e39b382e113a89b, 0x309a86e3f89feb022, 0x301c7eac0ea4ccfe4,
  0x303189ccabe1defd6, 0x2fee814a3ce6b437c, 0x3048863c0020bb079, 0x272020782d20cc891, 0x314b0b422717302bb, 0x29cf3ada718ea11e0, 0x28909340dfcbb3123, 0x30ee87f447223cb5a,
  0x22d39124b5a2f710f, 0x21dd3af07265406e2, 0x2b0240c84348d6767, 0x24d713a13544e70f4, 0x227726d89d89b2275, 0x2989234a6089284dd, 0x200c4b7127d2a0476, 0x26900908c98f6a4de,
  0x23cb3610524d5c155, 0x28d31f422fc7e68a1, 0x208813681784d605d, 0x28c704c09d1054273, 0x22aa4bb05b0d6c404, 0x270e22dae1c95eb2e, 0x27573b3042d13c305, 0x20b93b99d04e7675f,
  0x326681114e4cbc632, 0x309a86e3fba05303a, 0x295023b2e4892afe4, 0x249f4a512016c0477, 0x22cc9a4259894e96e, 0x26ae0aa8c991106e8, 0x2423495910cd4c161, 0x28bf1f99a402428f9,
  0x319e8cec7c516e3fd, 0x20884508f2e0b10e1, 0x227104809bc11e273, 0x20fb13a1e84598007, 0x270e22ea31c13091f, 0x216c5c30c14d6c404, 0x20b90b4a27c95e976, 0x302291c1978c64671,
  0x309a7f24371fc4ff5, 0x314b1c09ba627314a, 0x27574e31d4245f1e0, 0x237f2eca73ceb69be, 0x30ee87f447223d268, 0x2583185cb5a2f710f, 0x230e2c38c34b0a30c, 0x32a0912162c61e589,
  0x21d13af0724e741a2, 0x314744f1d9c3ba756, 0x29892350c9d10c10c, 0x30228f1cd9d1407b5, 0x3266863bf921350dc, 0x301c814bf59fab03a, 0x26331be3fba1df031, 0x289d89cc52a0f32af,
  0x216944f8e04dd20b8, 0x29a20cfa7842f900d, 0x323a388cc082c672b, 0x29e10be42c8d90168, 0x33020b19cad34419f, 0x21681c0a68d144711, 0x232984ec0663c6644, 0x27937f69b88341302,
  0x303c7fb2d685a8bb3, 0x30127f2c109fe2fe8, 0x210a9159211faefde, 0x3010881c19d296482, 0x319f84e0c9c25eff0, 0x305919284f644116f, 0x26c80b1842d146712, 0x2fd77f88ca602c644,
  0x2ff680940f1fbcfe8, 0x2988233c0ae058fe5, 0x210d7f84042207067, 0x32208b7c67e138327, 0x28a4389416464a13d, 0x20b84d114d8e42326, 0x20b61673b28d90168, 0x315e817c8e8001239,
  0x33c58414a7816a892, 0x26f538782cd14a40d, 0x307016719c4d90721, 0x33911661c266cafe4, 0x22c21620b3279e6e0, 0x319e8cec7c64322ce, 0x20b8371058d14e007, 0x310732219c4d90381,
  0x30007f24371feb0b2, 0x30497fa3f75fc1014, 0x3147451c16a01cff9, 0x28a58fe1ba512810c, 0x227a812cb3c169066, 0x243f9e7c88a0b04df, 0x30da935455d7252d5, 0x26e290f82d5150722,
  0x2fe48593c8859c671, 0x30259679c8081f139, 0x3058870937c4f5072, 0x24de4549b805988a6, 0x237e2c702e0a6d20c, 0x3239883800dce46c8, 0x305d814c1221b8000, 0x256c166221064c5b1,
  0x24d92b7135cada4d5, 0x28aa9cd95c09b656f, 0x3107001997cd90168, 0x30dc194c276033239, 0x2880872012e2d2fe4, 0x26709d1c60442d2f2, 0x20091d639cca15139, 0x30003229e9a29518e,
  0x20b9374c57a05f23a, 0x2b5b169c82d3468a2, 0x32d07fd229ca6e2d2, 0x2feb7edc1f5fcc6e9, 0x2ff38213f620d104b, 0x30e3454407a022fdf, 0x240d9e293791520b2, 0x272d4f085fa292721,
  0x3007894cf10ef10e9, 0x30ea895c075296483, 0x309419384be05d020, 0x31c31921c4a13104e, 0x264f0b0195c2a9177, 0x2766086a2acda1037, 0x22763bc1d20ec874c, 0x246a7f14088c88671,
  0x2975244a5648e4989, 0x27b54bb92c12ba490, 0x26b509b1a64230326, 0x23c135b85b0d3a140, 0x28ac1efa3107ae8a8, 0x33c3138816918c404, 0x207513781c84da06d, 0x28ac00309ac126275,
  0x30dc7fac08a3c6003, 0x316932f228218f09a, 0x20091d608740972f2, 0x301c739942885a216, 0x3029877c638c8a7a6, 0x216845541e5fdd2af, 0x322f8f026c4e6514b, 0x29c63a84da939a740,
  0x31234e79d6d37c757, 0x311c88f49a06fe5d9, 0x32d68bdc43e1dd0fe, 0x21a29501d24313224, 0x274d0da1d9435473a, 0x21dd3ab0744ebc1c9, 0x249408548ad156767, 0x294a24025408ec982,
  0x28884b3129d2dc49f, 0x26a60b09ab82aa326, 0x23f33480484d84149, 0x28d31f422dc7fa8bf, 0x208f13982211423cb, 0x22743d089c412026f, 0x208933581f4c72063, 0x26d081b993c124657] : List Nat).map (expandReplayWord 5)

def c_S1 : List Nat := c_S1_0 ++ c_S1_1

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem seg1 : ∀ a, EntriesSat a c_B1 → EntriesSat a c_B2 :=
  checkSeg_sound c_B1 12 c_S1 c_B2 (by decide +kernel)

def c_S2_0 : List Nat := ([
  0x210b4e726d02d28ad, 0x237c13b0c9c858005, 0x23730d58de435b022, 0x21d31bb87506f61d6, 0x237f2ecc48e3c0375, 0x298224a4a825ad17b, 0x212136105252a0476, 0x28a11e5a34c7d0690,
  0x27a190b4e4c4de079, 0x266b03e98e40c6274, 0x21624e705a115c68c, 0x323a85948e0d9010b, 0x270f0ee400605efd9, 0x29ce45792ba26efd7, 0x23272160014216162, 0x30c783cc08a3c6276,
  0x28b0456cda82d08ae, 0x277308682cc9be6c2, 0x29830a48000a72327, 0x243d5c9126567628e, 0x227505c22c45d271b, 0x2741216001421a720, 0x302229c8c9cce2773, 0x31d589cbf921350dc,
  0x24db40d412200105d, 0x30825a09b309b281b, 0x226126b89749aa25c, 0x23e836122c09bd39b, 0x263834619ac0fa8d3, 0x22703488f2d140063, 0x26e920e2544242b09, 0x26394590b316c047b,
  0x274108689d41722cd, 0x28a0031c088a72327, 0x24233488f2d1f00b8, 0x2b6116625442426e9, 0x29ce0b4b9c916647b, 0x30228f189d864e671, 0x3123863c3ba296ff5, 0x23739cc074c6ee1d4,
  0x317b1bf97646f61d6, 0x274d0da4da8ece1dd, 0x31e03b286a939a740, 0x27490c4a6c4e652a0, 0x21633ac4b5a449268, 0x2fe484d43700068ac, 0x28af0021ae9facfd5, 0x24725cc91ac219147,
  0x295d24825d4912959, 0x24b05c392c56da491, 0x269908c1c84576977, 0x22e134e8500d6a136, 0x26b70b61c3c60a6f5, 0x23df4620f5d1503c1, 0x227102d23188088ac, 0x226f03909b40db3c3,
  0x28b113a00184d6093, 0x291e22ea4108740b8, 0x30dd31ca2c8598698, 0x23e849503711a407d, 0x29830a49c6c8866c3, 0x210d45a12657262e9, 0x27483b21d30ecc274, 0x295923940884ec327,
  0x24b04ae92412ea489, 0x26b509b1a64230977, 0x23c135b85b0d3a140, 0x28ac1efa3107ae8a8, 0x33c3138816918c404, 0x209313781c84da06d, 0x29ce0b4a2d400c26b, 0x30228f189d864e671,
  0x23770ea0dec3acff5, 0x2989086c1e46ea1d3, 0x27752999dd929412f, 0x252d3b994bcee8531, 0x27328a5c31ca56772, 0x336a4e69d023c09b1, 0x30ee88f0dfcbb3123, 0x32a03a486265ad17b,
  0x21dd3a686d0eca1aa, 0x227529239c9166767, 0x298224a042a4568b4, 0x29ce45b19452a0476, 0x30228f189d864e671, 0x30c783ca52825eff5, 0x216489d22d42c6758, 0x3042894c1f42168ae,
  0x2381387843516e483, 0x3107364252cce2168, 0x300089cbf921b90b2, 0x33d10b29cee27136b, 0x26e944a3f82028fed, 0x3066452cd15ff3049, 0x31575c94b551500b4, 0x267145c1c8a1b526a,
  0x2ff5811478c4ec327, 0x294a097a62421b079, 0x30c78003f921350dc, 0x21693ada73916d139, 0x322b45bc03a05f23a, 0x2ffa9b1c8288ce10a, 0x32be7edc5c4dd32d0, 0x20b54544125fe720b,
  0x326737aa296105345, 0x28b938fcdbe189106, 0x200029ccf487029b4, 0x31067ef1bd43670c4, 0x272137a82e117448e, 0x26703879ba0dc471a, 0x32ce9a042c9e442ce, 0x2fe4878c0c5fab03a,
  0x284395e0b35069000, 0x210b5f8273d1770e3, 0x200091cc41cd90670, 0x2fe486e4b3a681170, 0x302f7ecc8e82d275b, 0x30998074af9fb7171, 0x305045cc125fe720b, 0x22cd2e982e11746f4,
  0x2276193842d17870b, 0x28d81dd41e60451e3, 0x210d13a8154ce28b8, 0x2467863c26a1b8989, 0x230e2c18c2d7e320a, 0x21d34e7a2ee2e0589, 0x237b0eb0ddc3a8375, 0x25d9891c7802d08ae,
  0x317b1bc973655637f, 0x24764c112525412d6, 0x26900909b08292950, 0x20794508f2d1a63e8, 0x28bd3d0c85a72626f, 0x25842c31620b14169, 0x227619389d021a582, 0x27404d89cca04437c,
  0x31234e79d6e6d49cd, 0x23772e64e386fe5d9, 0x23792e6caac6f65ce, 0x27650d51d2431317b, 0x28b43b38774e9a1b4, 0x26e23909bd4e348be, 0x2f2216719c0dd070f, 0x28ba7f24b3a6810b2,
  0x28bf3858b34ba60b8, 0x2ff5811478c4ec327, 0x309a86e2360775079, 0x267145c252825f0c7, 0x210c8a3a2f04ea055, 0x232c2c18cae27136b, 0x2589197161c65a585, 0x28bd0b29cecb1632f,
  0x3014817bfb6474169, 0x300e374a251fbafe0, 0x32d545f3fe60933d1, 0x272286d49aa2aeb92, 0x22ce39080241728c0, 0x29312098b34ba7219, 0x23260b199c118268a, 0x301991cc41dd946c8,
  0x308e0be496a028111, 0x258f188c0b2092380, 0x329e29b8ae17302bb, 0x2fe486e02cc81b3c5, 0x2fd596740ea681000, 0x30714d122901728c0, 0x28933222288dc41a0, 0x27a887a215471810d,
  0x28c21d6197913286e, 0x265531e801401086f, 0x2fd67f18000c8ae72, 0x238a42a9b3a3defd5, 0x220094390943faa64, 0x26ae52e882e67a42b, 0x28c301f213073e214, 0x21631c0842d30671b,
  0x24968abc4a0000539, 0x26e84621c8a1b4772, 0x20b51640b185942cc, 0x317f1680b38e2e0b8, 0x20b3162001e04b1fc, 0x24d805c042ccd68c5, 0x253913b0c982c6381, 0x2fe57fb3f89feb022,
  0x30107ef3fa2139067, 0x316f881c04a079220, 0x319f82cbfc1faeff1, 0x3079824c050648712, 0x302c84d43706fe17c, 0x22bb765943cb1e311, 0x33c594f14dc570b98, 0x2ff4838c00016640d,
  0x301581abff608d05a, 0x271b461c699fc902b, 0x31f1844c1c85926e5, 0x23e78f20b341b919e, 0x226d03c09ac0ee8d2, 0x2ffe86c2d825888c4, 0x31c33489e8a208fd8, 0x33ac137817d1403ca,
  0x28c600309d40c53c6, 0x21631c0842d2a26e9, 0x247886c4518000539, 0x22c94639c69ffc740, 0x270f378937c16a690, 0x3045765943e044276, 0x241848f83e52020ac, 0x314c34c099e390b10,
  0x21634641bec4d66f8, 0x2fe27fac08a3c6276, 0x2ecb287c1e464e8bf, 0x2fe484d43700068ac, 0x3034816405218f000, 0x2fdd7f43f82078ff6, 0x237f0be4969fe8ff1, 0x2fde8093f94b1e311,
  0x312c824c03a05efd7, 0x22b85cc0aee0b4ff9, 0x33c558109ea53c537, 0x28c105990349b2275, 0x29a24524d16272670, 0x322b4499911145071, 0x2ff0808440e0ce10a, 0x305991045be33f09c,
  0x242d87fc03e34e712, 0x268c335a3140086ba, 0x3025374a31a51e638, 0x26911388b341710a8, 0x33ac137817d1403ca, 0x291e3f40b2518f3c6, 0x23e0906cd7d20a698, 0x227503b09ac0e08ad,
  0x23c213600191506e8, 0x2b11133a338136699, 0x22af4801060d7e40b, 0x28c44931192370b37, 0x326c39023242022c6, 0x309d80c94e4004326, 0x2fd87f33f7dfd6329, 0x30e9396a7842fd149,
  0x298823644a6788778, 0x3094817408203b007, 0x2e738d39c4a13104e, 0x2fd58bbc70cce010b, 0x23814651aea304fd6, 0x20027651b2064c162, 0x2fe486e0002473107, 0x31717ecc2663ed000,
  0x2b5b169bfce416fdb, 0x28a43902324a6e2d2, 0x28cb3858b34f1e0b8, 0x200091c9b20700168, 0x20b9581a330f6323a, 0x24d3139486459ce72, 0x227526b89d09aa273, 0x22c32df136c4ec4d9,
  0x25c1163970058a5bf, 0x25c31664500b842c9, 0x263213b8024ba64dc, 0x273b19298c919a840, 0x232984ec06464c778, 0x212c7ee40c5fab02d, 0x210b240002470094b, 0x28ce8859ed62530f6,
  0x274c3b30c9401210d, 0x295d248087601f2cd, 0x216a32284f92ee4b0, 0x286e1d5a15071665f, 0x30228f189d919e6ce, 0x30dc001a2b1feafe2, 0x3079765943e18f09a, 0x28ca0b1a32064e8bf,
  0x31e08a585a1196381, 0x25d94e79d6e6d522f, 0x30fe88e447a4d037f, 0x322496b45ee21f0ee, 0x274d0da1ce83452a0, 0x300f8d39eb4ece1dd, 0x200842018c919a21d, 0x298224a042a4568ce,
  0x211f335051d2a0476, 0x28491bca1ec726638, 0x23240859d051a06f1, 0x232980b48e064c37e, 0x27733d62d808ef112, 0x22cc0b29cd52a0476, 0x302f0b144e8de46e8, 0x2ecb085858d1a28c6,
  0x232529547ac653016, 0x2fe881e3fd864e52c, 0x2fd77ef4049fcaff1, 0x309c7f84042207067, 0x28d20b20c68d7f16f, 0x31eb0003b2d2ba977, 0x305919394b064a52a, 0x21620b4234d0e50a5,
  0x2e7326f0c986fc10b, 0x30dc9b0c41c0046c3, 0x302f80044ca288fe4, 0x2720464bf6e132fd9, 0x31fc9a2bfcce2c883, 0x2ecb361842d1a8785, 0x252a8f5cd8620e002, 0x252919394b271a325,
  0x2bb938c9d051a04df, 0x28d12c28c80b0631f, 0x31e08a585a11a6163, 0x30ee87f4e3a557123, 0x28d53898e0c32b10f, 0x25397658434702162, 0x2327296044625b016, 0x310b3dac6b22371eb,
  0x26e996844ea1f10f7, 0x2b611663fadfb6fe6, 0x318a9643f7dfe6fd8, 0x307f9e6cdc05d3007, 0x22e62988b9676e31d, 0x264a84c413a128533, 0x2111896c05a21318f, 0x2003456426a1b90c7,
  0x207e45081904ec8cf, 0x26901e53b28a228d3, 0x232729647acd843e7, 0x26381bbc6b223738d, 0x28d44c41ed4cd4391, 0x30d2864430c219147, 0x2fe04f04d891ab02f, 0x3049374a251fe8fdd,
  0x32d53ffc16a01cff9, 0x272286d49aa2aeb92, 0x2691361c34ce348d7, 0x2fe27f539ce41c326, 0x2ff97f04511fc92fb, 0x30148994af201cfdd, 0x300682d3fd268b049, 0x252b3350e46237158,
  0x26fe3851ba0f12535, 0x31597ff26f83a10d8, 0x3265803c45603cfd8, 0x22f981740823152c8, 0x25333d214c45f452f, 0x25302991ba51b06be, 0x2fea34894d21a652e, 0x32c888abf61ffd0d8,
  0x26c3869a364d7d18a, 0x2fea739c83864c691, 0x305d8993f925f7144, 0x301497e14d4a57000, 0x2ff47eec019fc1034, 0x300e8ac3fe6259049, 0x30718244af268b05a, 0x2fdf86d455ce348d7,
  0x22e62988b9676f0a7, 0x30258fe1ba51b0533, 0x2901403445a0b10a8, 0x226526c8991620418, 0x24d641a8b28db24db, 0x3361989bb2d1b4568, 0x31eb02f143a2a8fe2, 0x252c26f94a459e528,
  0x23c99c694dca5a327, 0x25352959b087cc690, 0x326d83b3fe91b302f, 0x30a788a9dce611310, 0x2531172cede3152c8, 0x216546d9c50a662e6, 0x2fe67fabf8a165313, 0x2fdf8213f61fd707d,
  0x24835ad921200f115, 0x318a964407614e94b, 0x212f29b8b4a05d020, 0x22e62988b9676e327, 0x271484c413a128533, 0x28dc3b88c90e24534, 0x2fe27fac3a1304950, 0x326e3b8c25209d098,
  0x28dd38940ba040327, 0x26f53879c5cdd031d, 0x2fe2847bc8859c721, 0x26171669882000fe4, 0x22cb30d8b1cc282c9, 0x28c4838cd16579132, 0x237e86994d53048de, 0x2fe27fac23e6e22ce,
  0x305a7fa0c9e4dc771, 0x30147fcbf8201cfdd, 0x30947f240aa2bd049, 0x31fe4a8237213104e, 0x28dd3748652349112, 0x22c53090c68e2431d, 0x2613164985859a61f, 0x25373810b2cc342c7,
  0x24df46f984653d2f1, 0x266759d2c7965eb37, 0x26a7150c792044276, 0x23fc4690f9e6e714c, 0x28cf205a31c80a8b6, 0x209113681e04d6077, 0x227104e89bc12a273, 0x231f47000184ea09e,
  0x25389b88dfa1a6535, 0x28de84d40a9fc5022, 0x271b822422a12b35c, 0x305a7fa3ff608d1bf, 0x2fe080ac0d601cfdd, 0x2fe48af4126028ff9, 0x215d4b68539fdd000, 0x22c930c25fc2de966,
  0x33b8166988459661c, 0x329695e44ca45934d, 0x325b838cd14ccc308, 0x33448f8c39e113072, 0x30a39788b141e12f8, 0x28df59b11923912f6, 0x227530414d8b624df, 0x28bd1f6c8b4d582ef,
  0x210d29a94dd1c207f, 0x318f8638ca602d109, 0x26c985ec5091b5154, 0x302a0b13ff11b723c, 0x30959ae237a47509a, 0x2fdd8c81c6e08908a, 0x304980a3fe5fc100e, 0x289b1e94001fc905d,
  0x273a2424c516b42d2, 0x31383388adcc642cf, 0x33d113a81ac010840, 0x22cd41a41201728c0, 0x32cf844c1ca0e32bc, 0x31438fac67a33b1f1, 0x339b13c137c4f5153, 0x22c52af2c9852a4d4,
  0x29c60e44bc4e0c44c, 0x301145f821230f22d, 0x28e217a456cd5c3f2, 0x24df05ace644e82c3, 0x30a381109d8e1e717, 0x314c59b11923912f6, 0x28cf205a31c80b373, 0x209d139825c4de095,
  0x231e166a38c00c271, 0x308f7910c986491ec, 0x33b33118c84c44fe2, 0x31ec18f02d458a8e4, 0x2fe27f5434c64c324, 0x244b48703c122c0e7, 0x29c60e41bf88a8706, 0x30118acc61d37c1d0,
  0x23230a9c3aa25701e, 0x264196c1c4864215e, 0x2fe30004930c70645, 0x303787929806d6fd6, 0x328721587b08521eb, 0x310908694d51cc00a, 0x318f8638ca613b019, 0x26c985ec5091b5154,
  0x2ff40b13ff11b723c, 0x300e7eebf5dfe305a, 0x30147f2bfd9fbcfe8, 0x309a81548ea2bd049, 0x27718dfc642000fe4, 0x30317eb3f55fb8325, 0x214318d85093048de, 0x2ff3819c09e2ea31d,
  0x329e29ba38463e8e0, 0x24d913acf1560427a, 0x26e505990341728cc, 0x2739838a6891482c9, 0x31f182142260e4bb3, 0x23e75ad92123c919e, 0x226b03b98cc5a08d2, 0x24238808e004da078,
  0x30d8374231059a8e3, 0x2639164c455fb0ffe, 0x32f6851cbc458a8e4, 0x2b3623247204e88e2, 0x240b46390166e714c, 0x266704f197c1328cf, 0x315d852c6a970e301, 0x295908a462c644712,
  0x264015f4710c882de, 0x2a7f1d4c75a1452d8, 0x2427109c66150e3b0, 0x28e79418864856215, 0x22765b018e16d2537, 0x26981601a44597022, 0x33ac4548f091403ca, 0x226b02b89d40c53c6,
  0x232626f94cd1d06e8, 0x33137910b38e9a320, 0x2b6d16ebf90653016, 0x231a43945d864a770, 0x2616166987c58a612, 0x22cb30d0b1cc262c9, 0x2536474801c586610, 0x276729a2d80a5c320,
  0x22ce1bf1638ecb34e, 0x318a7f13fd611f371, 0x329e193a19e0552c8, 0x22d62981c50a668e8, 0x2974245ae1c600b85, 0x28ea3d2c1662df1aa, 0x221210a08684e826d, 0x25ba7eac089ce4638,
  0x2485116aac045247c, 0x28eb90c179c42e5e5, 0x30d329a02d56c026f, 0x2ff581114e26e237e, 0x301581acb22314fe2, 0x28a102fc26a05515e, 0x23f23480f2917e086, 0x329e193a19e4426ae,
  0x270622647f564c299, 0x30d84e30720dd041f, 0x315b7ec4045ffd187, 0x21522998bca00f12b, 0x27a52979e8e04031d, 0x26c329b23b0d7c531, 0x237e86994d016ab60, 0x2fd77f8c23e6e22ce,
  0x303c7ef3fa202b035, 0x329e193a19e2bd012, 0x30da8ab9c6888125c, 0x304e9dbc07614efdf, 0x226a13909c11da8e9, 0x3109086c9316c0274, 0x30c78c78ca613b019, 0x30797f74551d968da,
  0x21627fe236e47923a, 0x2fe484d40a8a6a8e6, 0x314a8c744e61ecfdc, 0x2ff97f040001726e9, 0x28a58073f76093014, 0x3048137a3ac169066, 0x2fd77f8bff608cfd6, 0x305d7f2bfda2b1006,
  0x23c213600191506e8, 0x28c604a234c0f0699, 0x24053610f9d19c09b, 0x25364761afc8166b7, 0x22c05ad0b4864e778, 0x23095c38c0e4deb69, 0x326a9149ce8908b8f, 0x309c89c25f896f1aa,
  0x33d1969c16604f19f, 0x24df13d3fce59f033, 0x322237422a2113072, 0x319e8cec7c45866da, 0x200786c454e2871f5, 0x20e04828339ffc2c4, 0x335f7ec1354abc915, 0x300726e0031648446,
  0x302e3358a34c886b2, 0x3182901c70c648712, 0x2b60138a3b80012d8, 0x33711bf434ca680b5, 0x318a7f13fd6044538, 0x302a8af405606b2c8, 0x28bf043a2840c109a, 0x32213570fc8d203ca,
  0x2b2614cca7864e867, 0x26e820f9c188991fd, 0x2ffe8c3c36138c1c8, 0x3007895c56dfb1011, 0x302018e8548a662f2, 0x26be2989e94a5e7a3, 0x25345b014da3d88ef, 0x232984ec066626163,
  0x3035964462864e867, 0x252f3d194ccf49015, 0x231d4781c50a627a5, 0x334e3b394d16c0536, 0x33711670df8b1c765, 0x295d09ca56022508f, 0x22dc29723a631709c, 0x216329a2d80a6c8f1,
  0x308f9b88b386fc58e, 0x30357ebbfc5ffb046, 0x301281e3f79fd1015, 0x211118d23bc63a8f0, 0x322c84e25fc2dc958, 0x231b4790c1ca5c8e9, 0x211180ccc4e1a6537, 0x30148073f7464e778,
  0x26e83812540235049, 0x28f3399c44a1b11fe, 0x302a85b4838598275, 0x22cb3060b24c16fe4, 0x2608162982458e60a, 0x324c5b023d000e2c3, 0x2111896c05a21210d, 0x310a86ca36a31f0c7,
  0x313987b3f705a31a2, 0x318e91e41e5fdd154, 0x300082402e4dd314a, 0x2ff97f00589ff88db, 0x28a58073f76093014, 0x28e67eb3f8c169066, 0x2fe57fb3f79fd0535, 0x2271477417647515e,
  0x22d21939de0a6c8f1, 0x273a2421a44596b5a, 0x33d19e344e11403ca, 0x28f2911137c4f52cf, 0x226a47689d51e631b, 0x207745601c1150057, 0x28b7046a2fc1088d3, 0x23e734e8f80d323c2,
  0x26a61fe1ab87e46c2, 0x326f5b68b7d6d22c0, 0x32295bb0bf16fc2f4, 0x24aa3af128a4d5176, 0x302719221ca138756, 0x32038524a597ac724, 0x2ff392da71ce9b033, 0x26e845442261cf135,
  0x266b3854d1164e44c, 0x229586c454e2871f5, 0x2fd826e0031ffc4d5, 0x200536ec01cc9e29f, 0x226b47aa3960191c3, 0x237e2c72d849bc982, 0x316684d40aa044eca, 0x23e73488f2d1a6077,
  0x23270a514dc5946c2, 0x258e26f14d91ec5b1, 0x2867847bb2859c37e, 0x265f31c23dcb62327, 0x200092619a8c8263d, 0x300c8c13f71facfe3, 0x31694260e754c036b, 0x242b0f610a43d7037,
  0x242600547bc42a03e, 0x226c13909c11f06ad, 0x24de13a09a8a6e325, 0x30d39260b091f0b08, 0x309a81104344ecf22, 0x318e89cc3d9fb8fe4, 0x2fe080002e4dd314a, 0x2fdd824c0520f2ff9,
  0x305805a419914b00e, 0x315738d10fe79f222, 0x31168bbc075fbf0da, 0x2bbc3a93f5dfe3048, 0x2fe57fb456200d315, 0x26e8137001a259034, 0x28a4045a2fc10c8a8, 0x23f234c8f0918c095,
  0x26b72029a547ee6ae, 0x22f75bf0bd16d22c0, 0x24a2914ae1c606b65, 0x32038d5255094c75e, 0x30c231e05697ac724, 0x244c9491c1e5b274d, 0x24db14b0b2c1d0b27, 0x26d926e89bcc708f7,
  0x2b11132240500c4d8, 0x269133509c51f2418, 0x30d39261ba09bc537, 0x304980a40aa045371, 0x2fe484d488a1ecfdc, 0x20b9374c52a31d139, 0x30797f73fe5fc1000, 0x20b4833229601cfdd,
  0x275182d3fd20910a8, 0x312c81a1bb039a9ac, 0x22c730122fc10f05d, 0x24a25bf0bd0d5c3f2, 0x32d93a6af58e4875e, 0x20e85939132524707, 0x22c8462136c52c2cb, 0x20f947e83b52020ac,
  0x24d92b2935cac891f, 0x31c85861141620418, 0x229b32009989b8835, 0x2639137997854e63c, 0x324c5b093791f48f7, 0x302229c4dc46fd0d3, 0x2fe484d40a9feafe2, 0x314a8c744e61ecfdc,
  0x2ff97f040001726e9, 0x2fdd824c0520f2fee, 0x247a05a419914b00e, 0x26e90ca26a6615225, 0x305a7fa42a20b1025, 0x2ff18240c751bb1fc, 0x26ec0e6a6b0ea2fd7, 0x315e89640d1fbcfe8,
  0x33cf13aa3ce44505d, 0x2fdf86d455ce3443f, 0x28f6135a3d609d01d, 0x231b4790c9cef0536, 0x23cb1921b50d202ca, 0x28f9136817a2ee8a1, 0x28c604b89c91f0271, 0x2405164981c58e606,
  0x2b871818b2800e6b7, 0x256847e83b92020ad, 0x24db2b51364ad24d7, 0x2b0c2282c408311aa, 0x264013343089b8835, 0x28f731c89bcc7829b, 0x253029914d864a8fb, 0x252b3b6423ca6852e,
  0x231b47e1c50a5a76d, 0x2f221670b085882c8, 0x22cd30fbf91fc508f, 0x314d8a0186858e613, 0x274d18e0c9864831a, 0x26d480ebfd5fc4fea, 0x210d92623f828a320, 0x28e67ee0ca602d109,
  0x28da8aa463e18e535, 0x28db91e1b2617b142, 0x2fdd82d3fd02c4ffc, 0x2ff97f03f79fd100e, 0x323a824c052259034, 0x318e8003f9213502a, 0x20b3452c4e62950f6, 0x2b6047a41c41726e9,
  0x22c72988b18a5e2c5, 0x29a998548948f4533, 0x31fc18ea374dd2194, 0x24de47d4162151025, 0x28c729b8b28d22271, 0x232547d8c9d0ce2c9, 0x3033813c5346368fc, 0x2621166229a0e4ff3,
  0x232638d23fd1c631f, 0x270f33802e0dd02c2, 0x22ce1bf0e04e426f5, 0x302a8af42ca6e26c8, 0x279337122fa000fe4, 0x22d25ad9210e771dd, 0x3066206ad04ca4537, 0x3072812a4c08220b4,
  0x2900453416059a0a4, 0x2f221670b0859031b, 0x28fc1629849fc508f, 0x26e818e0c6864c901, 0x237e86999c0170324, 0x302a8594dc4d902ce, 0x2fdd8fe4169fe9000, 0x2ff97f03f79fd100e,
  0x314d38d23fe093014, 0x308f8261d1604f157, 0x231a481a19e606ff5, 0x33713640e04170324, 0x24217f142c8a713a7, 0x21627fe236e2a80b7, 0x2f23289c7f20b4ff4, 0x2fdd7fcbf82093014,
  0x2fde7f40c751bb00e, 0x2670480c131fc923a, 0x307181382cd14b14d, 0x307282c3fce04b033, 0x28e318f98845988a6, 0x320f7910b08636904, 0x29001649858653016, 0x31099d38434170905,
  0x24218c78ca613b019, 0x3154863bc8ca260b7, 0x323c364c2f62848da, 0x27208924d89ff88db, 0x2ff48073f75ff2fe0, 0x301581a8c751bb05a, 0x304c29aa39a05702c, 0x25333d20c6d2091fc,
  0x29032989e94a5e7a3, 0x2fd529b23edce71a7, 0x246c80e4c500108fe, 0x210d483042e530988, 0x2421194c05a2133a7, 0x318f168c154a260b7, 0x28db765a36a18f154, 0x301483cbfb5fdc165,
  0x241305c241609323c, 0x29073450b34f1e931, 0x24138800b40172721, 0x317c3450b34f1e931, 0x20b7210800274e381, 0x20b495e8b460aa513, 0x29079cd0b2416a2c7, 0x28f2374a4c0824721,
  0x26ed16282f45860bc, 0x25d38268b3000e632, 0x2536166a425080009, 0x304c7fabf8a11ef22, 0x262018d987c63e621, 0x252f3d18c911c631d, 0x27712999dc0a6276f, 0x2536192a4291f6535,
  0x276f2979db9feb08f, 0x25353b894ccee0531, 0x22c816223e52168fb, 0x20b48800b405982c2, 0x274d486001e7342c7, 0x253429714c0a651ec, 0x2fe2847842cee4536, 0x306e8260c95214ff5,
  0x27652968b6c6406d4, 0x25328f62434e2852b, 0x25369d694d0a5c530, 0x30169078b4021726c, 0x2fdf7f58c95214329, 0x305085042a521904c, 0x300189a1c3ce126f4, 0x30a59a3bfc203efd7,
  0x276818f9d8ca58714, 0x25302990c7521d3b3, 0x2ff584794d8a6852e, 0x27142969d88a56761, 0x253429714c0a6490f, 0x2f22085c9b0a6d0ec, 0x2909194c27603320f, 0x290d18ea439fc82cd,
  0x22c248214acec031a, 0x25334881834a58714, 0x210b3b91d789be324, 0x232984ec06641ef22, 0x2b7e1792e485cd04c, 0x30949da44d864676b, 0x231a3890c742a504e, 0x25314889840584904,
  0x210b3b91d589be324, 0x232984ec06641ef22, 0x2b7617d2e485cb04c, 0x31361909d9c64676a, 0x231d0ae42512ce4a8, 0x260f1612410634712, 0x210b3ab137ca5e912, 0x232984ec06641ef22,
  0x29672542dd85f304c, 0x290418d1e8c63a15c, 0x253518da44cc1c2c2, 0x232980b483de444df, 0x296648a2410586611, 0x33ad19214d458431c, 0x320f05b49b01684df, 0x2f232898ca613b019,
  0x2feb8993f90636913, 0x215e18f8576098fdf, 0x23223891d34da8321, 0x295108f2564229032, 0x30471659879304146, 0x26988dcc7c219aff9, 0x291537b8b2000e91f, 0x25351610c70644320,
  0x2f22936137e75a324, 0x2913194c27603320f, 0x304c7f23f7dfd631b, 0x303218f1c48e9a6d4, 0x26151659870592618, 0x2ff9162001e08e2c7, 0x232148b10d120a0ce, 0x326c26fceb4a6a2c2,
  0x232980b483de4410b, 0x296d0a7a5d4266fe4, 0x24871659874592619, 0x2bdd38f1d74936765, 0x29c43a5a730e7f34a, 0x291c216c560e181a8, 0x22c70708b1418d285, 0x232429a8b0922e007,
  0x210b93602d09bf3ad, 0x2513194c05a41e0b6, 0x304c7f20c6d226f23, 0x30328732576624916, 0x31b98f84335ff3047, 0x231d30b8b2000f21a, 0x215f19124552cc914, 0x200873918e4c80918,
  0x285137f0854df4000, 0x28a848c80544246f9, 0x33c6956c93114226a, 0x264102e09d0dd13ac, 0x29e048d2460c70062, 0x309d80cc42674eeca, 0x2fee8aa463e18e329, 12409] : List Nat).map (expandReplayWord 5)

def c_S2_1 : List Nat := ([
  0x290691d457a2f923c, 0x251305b908421522b, 0x30767fd1cae098f23, 0x3068825bfae2e2bb9, 0x2fdf905bf617e072d, 0x2b9823440ae03d011, 0x329e05aa1e0a6e2b8, 0x23254850b35213082,
  0x2912298a444a66910, 0x22b68c814d121e52f, 0x319a80e3f55fb8670, 0x31d9161245c636913, 0x311091a9c5cf110a3, 0x307489a1a444e3237, 0x2fd77fec0051403ca, 0x26661843fc203f0a6,
  0x30e68aec294cbc301, 0x320d8603fe608f032, 0x291913581c115a3e0, 0x2b111339a647848a8, 0x30bb4d8861cde2415, 0x22be18e21d215efe5, 0x296e0a92540236640, 0x32918ed4cd92cc15c,
  0x22f331c8b261452c2, 0x239a8b6993c5f6657, 0x31808b7217c746867, 0x204410b810c43603d, 0x272129a94d9237218, 0x20b6085bb28d900b8, 0x2111896c05a47320f, 0x315e91e455064a771,
  0x28a48263c8ca2723a, 0x231b489cc0a53c9a2, 0x2fde7f2bfa1fecfed, 0x291c4394272021067, 0x22cc05993709bc6f5, 0x20b829a94dc4e8165, 0x22ce791042dd94381, 0x3135805439e013022,
  0x28477f9bf6c58a6b4, 0x22b798a41e5fdc485, 0x30cd7f24176090671, 0x33ab26a8a024350c0, 0x24d800624ace1b33e, 0x322d58889905848a6, 0x218731c9ae4de2415, 0x2b69473ad845909b1,
  0x253548ecda48e10bb, 0x309d80cc42674eeca, 0x2fee8aa463e18e329, 0x2720892246a479079, 0x242108548ad20d17c, 0x304c168c154a260b7, 0x291b1929dc51363d2, 0x22cf98a2d685a4536,
  0x267115b9de48d0632, 0x2fd98b844944ea06b, 0x320b804c029fb7171, 0x22cd41a439e26aff3, 0x22609b282ca1c6843, 0x291c1629ad27224dd, 0x306e7ef43124ce6f5, 0x20704568f825b7010,
  0x231b4820b0cdb426b, 0x22ca3868c810e53cf, 0x294a26f19c123c61d, 0x25343711c68e0c6fe, 0x26e846c8e04170721, 0x24212c69e04001239, 0x20559a03c8ca260b7, 0x30317eac0ea59c275,
  0x22cd41a0c9425b0f1, 0x22609b282ca1c6843, 0x291f2d8121508e4dd, 0x24de16602cc9b892b, 0x32b282ec1220e13a8, 0x31538a1c7d459470d, 0x22c349000309aa567, 0x25370b293784e8324,
  0x23269d3842dd94381, 0x2feb808c12dfc5022, 0x278805b90862f8fdf, 0x28d303bc8de45a717, 0x26c21f3c1d117e084, 0x22f4937bff4d5c3f2, 0x216e9da44da1a0b7e, 0x215284c413a5a631b,
  0x23241902484e2431d, 0x22c216214e021720c, 0x32fb7f144007022cc, 0x243f7f9bf6e79efe4, 0x31328260c6d2080b5, 0x3047819439a2bb000, 0x269890d46e619aff9, 0x231d30b8b2000e91f,
  0x21141911c4863e618, 0x29820a3254423c959, 0x210b9060c852446f7, 0x23811660b08588538, 0x21137f24bedfc5100, 0x22cb30ea5b429e959, 0x31863ae926ce9246f, 0x312c4e21d2e34734a,
  0x20e19caca16245158, 0x24dd4ac248c00e2c7, 0x2749237cd266bd20c, 0x2b111334618c82116, 0x29240c39bc482b1a3, 0x20080599374cd42c7, 0x2fe3816cd266bc165, 0x2fdc7eabf5a1cf009,
  0x20f148a838520a0cf, 0x26f521a249c20290e, 0x245f58f914ce0a444, 0x229f4e287164ce717, 0x26dd94d431246e64f, 0x300c80abf7a0e8005, 0x30a486845ce020ffd, 0x27fc33305c4ca8150,
  0x20b326e99a8592925, 0x29239a4cd782ca008, 0x30097f1c0b6406958, 0x20c77ee3f55fad0e7, 0x290e07923f41da91d, 0x244f38690b523e0f9, 0x21a88882c7c8a66ed, 0x264f14fa6b439a9cd,
  0x26dd5de1d4e4bb134, 0x300c98ac04a002005, 0x2ff04aa1292206fd7, 0x30c231e0568cb8134, 0x22c449323dcc726f3, 0x31001c08b080c335e, 0x30797f740a605b2fb, 0x3314950c63cd14831,
  0x31708fb2fc6414468, 0x2fd57ee412657cfd9, 0x304283ead685a5031, 0x238031984b5296482, 0x30008be4264ce1264, 0x28a8905c5c5fe6fdb, 0x32229c8cd941650e3, 0x33cf7f23f59fb0fe6,
  0x266b146937123f2b2, 0x22c7492480d2b0923, 0x29010568b2a670925, 0x2434378905120a0d1, 0x30bb933a6c430e6f5, 0x3010857bf79fcb0c4, 0x28a91e14290d302c0, 0x23ca450a4644d6057,
  0x31c38822d80596690, 0x335e49380025b1182, 0x32fb8800e04584061, 0x2fd57ee40b63ed000, 0x283183cbfba063029, 0x2b5a1694a8631e68a, 0x2ffa9b1c8288d1314, 0x2fdb83ec5c4dd32d0,
  0x320b8be4afa01300a, 0x3049873c4d5fe7042, 0x238031984b5296482, 0x20b2871a2a0ce1264, 0x2275479c88a723365, 0x291d0634f2c588926, 0x260148b039d20a0ce, 0x227330289bcbfa271,
  0x270d216c8d49b86b4, 0x29235939128dea434, 0x29cd0d418e44de958, 0x325d901995c52f267, 0x30109e53f7a0250c4, 0x28c51ec4290d682d8, 0x200435d09ac0d92d8, 0x28671cd45b44d8006,
  0x28ea10d80f630116e, 0x22ce9060b0858a928, 0x20c60004445e44381, 0x270d216a41419c91d, 0x32674e686a0dea434, 0x301229ca2e618925d, 0x310318da412098fde, 0x2538494cc48267010,
  0x22ce059cf486482c4, 0x2320490cd245982c2, 0x32ec9060b09254922, 0x22d19984445e44381, 0x288229c24a458a928, 0x324d8911c591066f0, 0x292b003cd0e371395, 0x248623d12108f805b,
  0x332d8710000d3a699, 0x222424188ec8fe23a, 0x253629aa4b0016481, 0x2fe27fac2da212b03, 0x302a83cbfba18f18f, 0x28e68c84001fc909a, 0x20b94661ba123a10d, 0x292d48d9c80dd90f4,
  0x30b688494d8170162, 0x318f83cbfba18efe2, 0x309a8154132479154, 0x291a8b8c265fb3000, 0x292e0bf1c851489e0, 0x253029b14d0216163, 0x2ff17f43fda11e52c, 0x306e857bf5dfbcfe5,
  0x252f16e14cc57b01f, 0x25360b124bce29347, 0x2fee863bf8a16d109, 0x302a91e455231f079, 0x290805c24b613309a, 0x2eca08694d8d16930, 0x2fee84d40a9fc5022, 0x2535473463e18f079,
  0x31540b124bcdd0906, 0x258f188c8ea47902c, 0x247a7ff2d811e30d8, 0x30227651a29263225, 0x283073920c60f2fee, 0x302276514d92651ab, 0x30c734524c5feafe2, 0x323c8aa463e0f2fee,
  0x293084d40aa47515e, 0x24de47b058925e10d, 0x2ff17f440f1fed0f4, 0x2fde8093f9560427a, 0x33ca85794d5258fd7, 0x22bd2988af203f06e, 0x252f16e14b45aa533, 0x272126fa4cce29347,
  0x26c805b1a2c1706e2, 0x240d58109ea78a000, 0x311149a438c8520b3, 0x30797f73f8a044eca, 0x309a34524c600102a, 0x293291e455231f0c7, 0x336390511a2628536, 0x31717ecc5f2132163,
  0x24df499c12657d20b, 0x2fdb29aa4751b03ba, 0x30e7804c4d6014ff3, 0x248282141f56b42d2, 0x28f391119c123c94b, 0x304c059438d150275, 0x210b49aa4a8586920, 0x268a498bf8a044eca,
  0x2fee5ad0b48a6c932, 0x31548c7c31e629079, 0x309a815236077523c, 0x2ffa9b1c8288d1000, 0x2fdb83ec5c4dd32d0, 0x32be8344026014feb, 0x304290594d523b17c, 0x301e873c4d5fbeff3,
  0x24df499a52c905049, 0x2275479c888ce091e, 0x22c2493b9ce34e934, 0x27173c43f59faafdc, 0x28d303bc8de03922d, 0x319a23d16e516e08d, 0x26a61fe1b087cf074, 0x326f7febf8d5be258,
  0x24a889b43416ec2fc, 0x21608bb99982e2967, 0x200536e92144b664f, 0x25e610b979042a5e3, 0x30f0806086cbd0219, 0x2eca192a4d809939d, 0x314749abfd5fc5022, 0x253649941e5fdc10c,
  0x31548c79a29263314, 0x2778874c8c1ff88db, 0x2670085c0b531046c, 0x236980e00211fcfd5, 0x2ff58113b29ce4937, 0x2fee8639a29262fe2, 0x293591e455231f079, 0x21627fe236c219147,
  0x30d8374241a13502a, 0x2fe8817401dfb0ffe, 0x28f229b24ca098fde, 0x30278a68c9526c31b, 0x26ec7f24001fe7033, 0x2b5a16902e520e720, 0x29339e8aeca77e484, 0x2fe08073f760904df,
  0x258d3c094d51ccff9, 0x301c00423f9fab05d, 0x30f194c09d4ba5031, 0x32cf838caf059a834, 0x31f526e89e2113072, 0x200c24216c22a7143, 0x2b4012e2ba44404d4, 0x28a61619ae058a55e,
  0x2fe27fac089d94938, 0x2fe480041e6054fee, 0x318f8639a2926309a, 0x253649948f2099154, 0x210c8a3a4d56b42d2, 0x248437424182ca8db, 0x30d83901bb1fda73a, 0x2fdd7f43f81fed138,
  0x2ffe05ca41c6368f2, 0x300e7ef3fe5fcb3d1, 0x302e803937d266fd8, 0x3033813c53464a936, 0x227529239c926eff3, 0x22c23c241c6579144, 0x28ac03822a00af22d, 0x22c034e8f80d323c2,
  0x3176914adb45beb69, 0x312d80b408d0e509c, 0x205e2873b29270111, 0x24df2948b3ca511eb, 0x338d29b94b464e52c, 0x311b3610f98d143d0, 0x25352958c94a55144, 0x31543350e4631f196,
  0x32fb87a40bc21a8da, 0x2fd97f240002c68d1, 0x2ff38be4025fb7099, 0x20b23850b08f0b0e7, 0x32378881c5cf110a3, 0x2fd77fec0060e9134, 0x23077f8407e1a10a6, 0x33469698c6c2dc52f,
  0x296c387a5751a50a5, 0x2712299243463a14d, 0x2ecb085a4e8ed6322, 0x250a8f5844625b016, 0x237f88da10c04c21c, 0x266a1c8800c6f8632, 0x232529514d4a57196, 0x26c21f30178a1d144,
  0x232729614dca5b38d, 0x28d116794a09be529, 0x302f0b4cb5d1a8163, 0x30097edc2665f6fd9, 0x30e77f9c5f1fc9000, 0x30a30591c28584785, 0x313491bc440e2e788, 0x30a67ebbff6003074,
  0x252f183bfc203f0d0, 0x30a59a34b4c63616e, 0x214d4b61c3d2ba8d2, 0x232238914c921a31d, 0x2111896c05a01076b, 0x22cf29447ac0bc50e, 0x338d19394b09be529, 0x23e63480f24d903b9,
  0x31bd8d6465a2366c2, 0x253846d043228e93a, 0x28d9817c34a1910c3, 0x2ecb86a42a91aa163, 0x30ab8a143522c0510, 0x30d986a400e7210d4, 0x31919dd4dd21a9051, 0x312e37e81866e90d4,
  0x30558184242741030, 0x294528bbc8e061375, 0x26538b009d61928d8, 0x27ca8b009d6193376, 0x320e16182cc702947, 0x2fe2811c2adfd5161, 0x32f6888428e010ff5, 0x31978d6446ce2e45f,
  0x30c8861c6f63c51b7, 0x2ffa3ae44d246f0d2, 0x27739844c424db076, 0x3094817408203b007, 0x33031931c4a13104e, 0x2976445c3d4a70867, 0x21654a405acd6e693, 0x26c99070b0c6feb86,
  0x301b7f13b2e1a9005, 0x2fdf7ec4091fd6fe6, 0x318380ec01cd6e693, 0x3098827425205d020, 0x32707eb8c98e25001, 0x22c305c02cd2924b2, 0x30ab828bfaa2c320e, 0x30aa811c4ba121008,
  0x31328a24dd5fc5003, 0x31e28dbc65e35911b, 0x27203662d00d97048, 0x31bd8ecc28e5ed22d, 0x26381bbc34a1910c3, 0x311038b917e5f9196, 0x33541c0a51cb226b6, 0x2ffc4a444de61300d,
  0x2ff17eebfa1fec162, 0x2fd78023f79fcb046, 0x24b78d51a40d36ffd, 0x32d3852c16619c97e, 0x26e93f1c01dfb0ffe, 0x271291a8c9c24502e, 0x318b4ac84522ba322, 0x33c886042e60eb1c4,
  0x283526c899267d3ab, 0x26e9387164070094a, 0x30ab7f5458641c2c3, 0x3023801bf8a011051, 0x31978d6446e45b0aa, 0x30c8861c6f63c51b7, 0x27e3806cd5232d0d2, 0x2ffc4a4444a26e740,
  0x30248024691fba162, 0x210d387164129669b, 0x20008b0c8385866e9, 0x275898cc4d070094a, 0x320e16182e0e1c94c, 0x3375801c145fd5161, 0x312e84840220470ab, 0x336883325263b30aa,
  0x31ac88dc4ca2886e8, 0x26cb824478a36f197, 0x23779169c80d98b40, 0x294d4a59644d6c638, 0x31619070b0c170381, 0x312e801c5820a2fea, 0x3375855408dfc4ff5, 0x30664a4c646157008,
  0x31c838725321460b4, 0x26e820f47649b22a5, 0x25fc1399fe632f048, 0x28a03d089c4c0026f, 0x32fc29a94ae5ed22d, 0x2ff481abfa21b1319, 0x30157ef3ff8a72894, 0x2b362323f6209905a,
  0x302e810135c557007, 0x27a42989e94a5e7a3, 0x3027348a36229a533, 0x32717f9c9460672f4, 0x24d4006454e72f089, 0x25f024097b88fe5ec, 0x26e91c02ee129d32c, 0x2591193bf62006fea,
  0x320e16182e129e7e3, 0x30517f142adfd5161, 0x322d855408e25d008, 0x31b78cbc6b22371d9, 0x30d2864430e37b1e2, 0x26e89b44199293196, 0x2bb84a70dfa2c494d, 0x31a47ee8589ff8735,
  0x22c34a81a6e049004, 0x3008828bfaa2c320e, 0x294f916c65e3230ab, 0x247d2f51348b7c0b8, 0x25ed23f97ac9065ef, 0x22c2269a544016481, 0x255d848400e6c02ce, 0x22c92b10b1cabe2c5,
  0x22c705ca54a280566, 0x2fea8af8b105908f8, 0x30037f142420470ab, 0x31328a223cc17d008, 0x31e28dbc65e35911b, 0x319686943221871bd, 0x26e93741088e42907, 0x300d29c1bb230a381,
  0x27ea7f6c5242ca7e2, 0x30052420dfc2c6953, 0x302380441462c0000, 0x30347f146461570aa, 0x2fdd8033fa1fc103b, 0x2fde801425e10eff4, 0x30cc8e0c0a2009021, 0x30ce3481a6c4d47fb,
  0x302e810401dfb0ffe, 0x3033813c53464e122, 0x224823e20b216eff8, 0x26ae1f82b1849cace, 0x21cf4e3071cd4c3fa, 0x301e808c56630e9be, 0x215d191854e1d512b, 0x29543890c842bc31f,
  0x30ab7f54584e36beb, 0x31ac88dbf8a011023, 0x30c38dec78a36f197, 0x2ffc3a3c65a1a50c8, 0x302f8198dfd2a6162, 0x22c21639c6d2aa1bf, 0x2fe2791c0c200b15f, 0x301d8539dcdffe954,
  0x30988274250a722ea, 0x231d30a0c6d20904c, 0x22c41650b212ac712, 0x30038483faa2c320e, 0x33cf8a20b0d2a112e, 0x22c6003a3e52172fc, 0x278438da554172952, 0x271b4abc19923e0b5,
  0x3030802c57c5842c9, 0x27737ffa551fc4f23, 0x309429c8baa03b0a7, 0x231b482413213104e, 0x20b84ac1c4863a617, 0x3030739937925671a, 0x32fc05a90fe25cf23, 0x22c94acc19923f144,
  0x30ab7f5458641c92b, 0x30038483f8a011023, 0x311b8994510586950, 0x31bd8f146de32f1ac, 0x20b58cb434a1910c3, 0x271b4aba3cc17e8f9, 0x26e93741088170958, 0x21653f1403630a381,
  0x320e1622569ff4953, 0x3008811c2adfd5161, 0x3144801cdd6120fe2, 0x3132269a544586950, 0x31e28dbc65e35911b, 0x319686943221871bd, 0x290b164a56679f2fc, 0x28f30600b292ac8f9,
  0x256926b95a09aa567, 0x20b82b513680184d9, 0x31851c09ba4dd0422, 0x2ffa4a98594fc500d, 0x30058afa3c817295b, 0x2fe2804408c90f317, 0x311b8994512007090, 0x31bd8f146de32f1ac,
  0x29078cb434a1910c3, 0x23138c28e04dd2721, 0x295339d1efe01a591, 0x295c39dbf66270163, 0x316126f0b14170380, 0x312e804408e156fea, 0x311b9e5c00dfeafe2, 0x31bd8f146de32f1ac,
  0x32fc8cb434a1910c3, 0x326d83b3fe92a700d, 0x32107ec41a2096beb, 0x241e803c07a022fdf, 0x3020932c56e03a0b5, 0x3098827425210502e, 0x2538433cc0c64c712, 0x21624ae9ad2381188,
  0x216826f0b14170381, 0x33cb801c4b80004dc, 0x241e804c02a132fd9, 0x26b4841439e26a0b5, 0x30ab7f5458641c95e, 0x312e801bf8a011023, 0x31b78cbc6b2237375, 0x30d2864430e37b1e2,
  0x2951161a5422892fc, 0x28f305e8b112b44d3, 0x295b482833923a0c6, 0x23804ae1354abc0b9, 0x21a87f040ec2c495d, 0x20b483310b5ff270c, 0x333e9d5acb086335f, 0x30d34af80309b227c,
  0x312e00040166ba2c5, 0x22c3062a47418d003, 0x21a881dcf2d21c0f0, 0x26e89b4419885a70c, 0x253944a4360dfc454, 0x29048263ff937c1d0, 0x300780f3f622b231b, 0x28e418f857605d0ea,
  0x31619ae8b14702960, 0x2fe289740226ecfea, 0x3191855c2aa046ff5, 0x33cb48e831920a0ce, 0x31978d6446c9bc95e, 0x30c8861c6f63c51b7, 0x268b4282aad09f0d2, 0x32d07fd257cc6437f,
  0x20b520f3fadfcc6e9, 0x301d803c209fbefd8, 0x323537a90d0e1a42d, 0x3098827425205d020, 0x2691138c99d39a1a8, 0x3303862497464c712, 0x2fde8094414a70867, 0x205d350c41970a2d9,
  0x2135928c5d92e848b, 0x2ad41ea438a4006b4, 0x248311d91fc475286, 0x22c54b0802c902237, 0x33768c8bfaa2c335d, 0x2ff58043f8a25d0ab, 0x311b26f257a155023, 0x31bd8f146de32f1ac,
  0x2aab427c34a1910c3, 0x31963190dfcd16850, 0x29531bf45892c13cb, 0x2fdb7f344bc2c8ffa, 0x32107ec4026014feb, 0x300783c41bdfbeff8, 0x301d02e9a8416a41e, 0x3094928c20a05d020,
  0x2712136a0a213104e, 0x286798189a9056326, 0x31839879adcd36538, 0x31378009c3c8b1270, 0x335d1c02588964fd7, 0x30ab9bb4645fd5161, 0x30aa811bfd6010fe2, 0x295e162a58612112e,
  0x31b78cbc6b22364de, 0x30d2864430e37b1e2, 0x237f345a14155684f, 0x2953806c51232c632, 0x2fdb7f344bc2c8ffa, 0x32107ec4026014feb, 0x300783c41bdfbeff8, 0x302080ec29c0ba6a1,
  0x309882742524a302e, 0x282b1931c484da828, 0x32dc29c219e60626a, 0x26bf2034344d6e69b, 0x297f0b949c230730f, 0x2ffd7ebc1d20032dd, 0x245884f44524591c5, 0x243f9e7c1c63f80b3,
  0x2fea8b0cd742c4963, 0x30ab7fabf8a6ed191, 0x309089742aa047008, 0x295e162a584700962, 0x31b78cbc6b22364de, 0x30d2864430e37b1e2, 0x237f345a14155684f, 0x2fe684cbf66288632,
  0x2fd8834412dfd6fdb, 0x300780f4045fbeff3, 0x302e81043aa25701d, 0x2326389426209d094, 0x310587a94e10cf303, 0x325102e9a863b9299, 0x269b13520ac4da828, 0x3080445c9c261e6b7,
  0x33a49b441988b070e, 0x22c24b2229a1c292b, 0x30908973faa2c335d, 0x23804b13fd5fc5003, 0x31448073f742c4963, 0x2fe8838caf1ff2fe0, 0x243f9e78b152c2fde, 0x22c74aaafad2a871a,
  0x22ca003bf7c592957, 0x304e29c8baa03b0a7, 0x231d30d8c6d20904c, 0x2fea8b0cd752ca6d4, 0x30ab89742426ed191, 0x24de4af42aa047008, 0x268b4282aad09f197, 0x253529598c86ff11b,
  0x29638af0e012c5144, 0x2fdd7f43f82078162, 0x2ff98090dfd2a6ff4, 0x307195e416a01cfde, 0x26e83c4428c584964, 0x314c29ca2521b11c8, 0x300788abf62098ffe, 0x22cb8174080a6c8f1,
  0x2954813ccea29a691, 0x205d350c79211271b, 0x28ad03889b1057251, 0x22d834e8f64d6a69c, 0x2974245adb45beb85, 0x315f4b34c48267176, 0x29658a20b46325005, 0x22c305e23c92b60b8,
  0x20bf16382f858a0bd, 0x300581ec5001802c9, 0x337680442ae322000, 0x311b801bf8a0470aa, 0x284f8dbc6b232d197, 0x31bd345a1423c4aab, 0x22ce4b3434a1910c3, 0x20c3498029c170690,
  0x31851c09ba64ac8f3, 0x273a3dfc034b22313, 0x273b7ecc4e02c6953, 0x23800b11b246fe968, 0x30037f502e459e6e3, 0x301b7ecc9693c017d, 0x20b995ec090dd27e2, 0x21624988df82d0969,
  0x3366835000000d31a, 0x26c94b541f0fb9062, 0x331b1679b8c700162, 0x2fdc81ebf89feafea, 0x29691bfa5a12600a7, 0x3268930c782296168, 0x30ee87f447223d2d6, 0x246a95048922f710f,
  0x296b0870c98f5a989, 0x26c77f13fa8e42169, 0x32245cc0aee4d0538, 0x28f21c005892d846b, 0x3008811bfaa6362cf, 0x303d345831230b003, 0x26c94b53f72062fd5, 0x20a624220c15d282f,
  0x272020919c4442931, 0x216489d25ae1e32ce, 0x20b93749f88d227aa, 0x29e136425b48448f9, 0x2ecb8a74844d14380, 0x24844182ba505f25a, 0x306a33888846fe17c, 0x26c9242aba12dc17a,
  0x2fd5855408e0f668a, 0x23b53388885fb9031, 0x23ce878c33259c05b, 0x2327348a5bc46aaab, 0x32d48673fa82c637f, 0x237f4b81c6a3fcffe, 0x331b167858ca72989, 0x2fe87ebbfc5fc4fea,
  0x2fe07eebf95fecfde, 0x20b1802400a10f034, 0x291e07f24101aa900, 0x245e37a90ecde241a, 0x322989bc41a4be70f, 0x287282cc272355176, 0x29503f31a452de326, 0x22cf4790e012e2121,
  0x2ff57f1400dfd531b, 0x2fd57eb40f4d160c4, 0x2fe85f84c326c496c, 0x26c84b6bf7a05725a, 0x2591189c9592600a7, 0x29704c411b2293354, 0x27dc8efc1886f908e, 0x27e17ff3f8e436003,
  0x32bd7ec0010d746e9, 0x212281740826a3007, 0x3027190200629a327, 0x30bf9a6c0cd2cc15e, 0x29720e7496e3ff296, 0x2fe2791c0c059e538, 0x22cf371a5cccc104c, 0x242c29c25c9fd531b,
  0x23804b8ad685a88f3, 0x29748ee9e4ce74484, 0x20b91678008e40381, 0x217e8fb14e12e4fea, 0x2fd984c858ce569e1, 0x33511932325fcd2bd, 0x23274ba91e65a8fd8, 0x28d84a2bfaa6362cf,
  0x30ab8c8cdda155023, 0x26e34b9c0c5fab03d, 0x2850345030d1e442b, 0x20031be18c8fbcaaa, 0x26c81db81721583cc, 0x23814ba49592600a7, 0x212f29c25c8010840, 0x30c39b5a62021c94a,
  0x30d20b29cee191138, 6833626937143277] : List Nat).map (expandReplayWord 5)

def c_S2 : List Nat := c_S2_0 ++ c_S2_1

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem seg2 : ∀ a, EntriesSat a c_B2 → EntriesSat a c_B3 :=
  checkSeg_sound c_B2 12 c_S2 c_B3 (by decide +kernel)

def c_S3_0 : List Nat := ([
  0x2fea98d8b3c2c6976, 0x3376855408d1b0945, 0x30317eac0f6157191, 0x20c347910acdc6973, 0x26323ef2aa90a068a, 0x205c8560f3000637c, 0x3256498029cd903b7, 0x314929c25c8702974,
  0x301494c002108101c, 0x302b1be85ea4b502c, 0x29774b826208d900d, 0x268b4988e002c4168, 0x29690b2481400c0b9, 0x22cf4bc067e2e237e, 0x30aa811cdd9fd531b, 0x2ff546c25163230ab,
  0x2fdc818bf5607afe2, 0x20c347910acdc6973, 0x2aaa428016c79868a, 0x26c81db98c8fbd0cc, 0x3256498029c00637c, 0x2976193a5d4702974, 0x31e08a585a12ee163, 0x30fe88e447a4d1261,
  0x32241bf85f621f0ee, 0x29793d6ca825ad17b, 0x232980b4016634169, 0x3023855a36128b008, 0x22cf4bc42426ed0aa, 0x314b4981048e42907, 0x32614e79d6e6d522f, 0x311c88f49a0a706c7,
  0x246a912443e1dd0fe, 0x27ab93f4ba65d0989, 0x2ae94179b2421c326, 0x222124219300ba3b7, 0x23cc16682924a2671, 0x21b48bd8dfc33c68b, 0x2b6d2489d9c3ba74d, 0x230537a8b8570e4b1,
  0x291e22ea41087470f, 0x226a13822b52f4698, 0x226d038c1462c0000, 0x200613981d04de072, 0x2327348016ce1c97b, 0x276729c8b185902ca, 0x2fea05c8b38c8a74d, 0x3023828c5821210aa,
  0x291e22ec646157008, 0x32238c4c6aa243137, 0x248112a47e66751ee, 0x213f34e8f6515a97a, 0x290521dc1d631695d, 0x25bf162001c59a0d3, 0x24df1382c204d44d4, 0x200613998144de5fd,
  0x24832fd11f4a9226c, 0x200b24297ec8fe5f9, 0x24d316189ac9bc97c, 0x25ef80442ae323100, 0x24812f691fcbd6483, 0x200b23e97a890a5f1, 0x30651671a4058697d, 0x226926916fa0a3008,
  0x297c916937c4e0b08, 0x22c81650b0923c97e, 0x20f78484400cbe2c6, 0x297f0038b341f82c5, 0x22c61640b2884c327, 0x21631be908800a539, 0x30237f510b01722ce, 0x30518b046461570aa,
  0x218f803bf61ffd1df, 0x2fde7f43f5dfe2638, 0x30f58c23f822d4fdd, 0x245e48f25f858697d, 0x31aa02da5ee26e70f, 0x333a5588f1e3130cc, 0x2ae2416121445d397, 0x30959ae0528d843e5,
  0x31ff8ccc2fd3b708a, 0x31598f926f839d227, 0x30ea4e3071a03d1f3, 0x26ae3ecc0463b9187, 0x331a1bf26002ad12b, 0x2fe28018b46325005, 0x22cf4bc05a52f2ff5, 0x303d4981048e42907,
  0x21624b4bf71faafd6, 0x2fe87f040b202906a, 0x30627fa26b0ea3006, 0x2b99432800cfb91df, 0x263c0e59950385184, 0x2591189c86cccc1de, 0x2ffe31c063dfc6fde, 0x33540021ae8dd27e1,
  0x3007437a30a57afd8, 0x339a16482d458e0b4, 0x26f9817408042a047, 0x32f35430ec6592212, 0x314d190200464e97f, 0x30339a6c09d2cc15e, 0x21ce8ffc96e17f296, 0x23800b40dfc6fa981,
  0x2fd57fabf8a0f72fa, 0x30f60019f720c4fdc, 0x21627fe1f740086ba, 0x26900c8c0863bf006, 0x2163002a6a5304803, 0x2275864c0146fe422, 0x2fe07f1408e155160, 0x30287fa408600d002,
  0x31e67ef3fa21991c1, 0x26900c8bff9fad03d, 0x30208038c9d2defd8, 0x2ff8819c09e29b02e, 0x31ff8cc99ac4870b7, 0x31f2563094a44f1d7, 0x29be0e7c7ccd4c3fa, 0x26ae1f8456559c24b,
  0x3187875271838f01e, 0x3011190857863e15d, 0x29830a9c4ac644712, 0x231e1900c8864c950, 0x27128174081fc506d, 0x237f0b19a4063a984, 0x30518b0408e154fea, 0x30027f04cea008fdd,
  0x31c18143fd2043006, 0x29660ae25b82a50cc, 0x2bd63924d34ebc4a1, 0x306f92da71ce9b296, 0x2163002a614fb3078, 0x2fea98d8dfc010539, 0x302380442aa2c1051, 0x30218034009fc1090,
  0x30468664706050ff4, 0x30047eebf5dfe2ffd, 0x303484bc0edfbcfe8, 0x22cf4bc3f8e07b087, 0x297d348c305304fd5, 0x26393ce4cea6762c3, 0x29da0dec5b4d84795, 0x2fdf8b6436a30116e,
  0x214a868c07614f156, 0x22c506ba4a8884327, 0x216418d23f463a984, 0x322c8e2a5fc2dc977, 0x29272334c1213d114, 0x210216583e858e0f8, 0x210432fa5f8599338, 0x28771d7a1bc750667,
  0x231b4c3486009f3b2, 0x200829c858c90a003, 0x2e7205c8b3870037f, 0x3160811c022154fea, 0x30218034009fc1051, 0x30468664706050ff4, 0x30047eebf5dfe2ffd, 0x211a843c0d212f03b,
  0x297f0b725dc2c8950, 0x311488948b238b1fe, 0x29272334c1234909e, 0x22c707c0b141ef024, 0x297d16484085960fa, 0x22cc3f64cea6762c3, 0x210431c9e70cbe97e, 0x2adf12d2b5c4ac667,
  0x31f9467102918c403, 0x297a13900184de09c, 0x2abc1ef22a40b68ad, 0x28e598e49615703c0, 0x237f0b18c68d20987, 0x302380442a8001005, 0x2fe8810c01a008fdd, 0x309781dc009fc0fde,
  0x26c23ca8c7530933a, 0x29838953ffe5861bd, 0x226a4c4052864c8fd, 0x26ad35b81740066c2, 0x33311bf908890a6b5, 0x32fe828c582047008, 0x226c4151910fed216, 0x24250fea3140db0f2,
  0x2ad41eb10ac401287, 0x2382929197047133d, 0x3317802cc68ce2989, 0x3023828c582120487, 0x29807f140220070aa, 0x22cf4bc05a52f237e, 0x301c7eac0f4e42907, 0x31e28cd4ebdfb8fd6,
  0x30c38a546f5fc718e, 0x33542c88c4e191185, 0x273b89c4524e747bf, 0x2fe081dbfd82c4ffc, 0x30467fa3f7600cfe8, 0x2fde801425dfcb1e6, 0x31c17fec0a2009021, 0x2986001417930b0cc,
  0x296f8671a4130e31b, 0x2fd83749f85ffc327, 0x339a16482d600f2bd, 0x2ff8819c09e29b02e, 0x329796e44cc4d4988, 0x2641345cde6409378, 0x27ec16682dcc72918, 0x292608024001542c4,
  0x325f38b9198de241a, 0x309c4bf12de453309, 0x28f34c51c4a5a719f, 0x22c305e0b463252ec, 0x20bf16382f858a0bd, 0x21634c5c5001802c9, 0x27201c00dfcce06e3, 0x301481ebc8e061005,
  0x2591189c8723cd02c, 0x296e39d1efd5d2220, 0x27394d1067e27068a, 0x22d18c9401663498c, 0x27214838b3d2f1003, 0x29800b4a5e5260412, 0x22cd05219c531237e, 0x2ffa4c59b8a60a98a,
  0x2591199c10a0fa164, 0x232980b40162307bf, 0x2907167a5e2121003, 0x26e84840e01318721, 0x298e44a4c64a706ec, 0x30da7f5434ca729db, 0x24988943f7ce341be, 0x30cf4d427686fe98f,
  0x30067eec08e0110aa, 0x3021801425e076fe0, 0x279599d3fe2049004, 0x270f1611c68598990, 0x3090801c6305886f5, 0x30719e7caf20bf12e, 0x238129c9b8d32243f, 0x2b5a16a2eccf26fea,
  0x26e23382648909042, 0x200642102e0e422cd, 0x263341a4b3a25c000, 0x264532f1215326380, 0x205f8d6c844d6e69c, 0x23dd56b895957823d, 0x26b54ca42b07fe05d, 0x325900189a8d6e6ad,
  0x32ef37a8b349be0b5, 0x30aa811c1462c1008, 0x2b151431a74f2b33b, 0x27a63220349208439, 0x22733fc921532665f, 0x30cc46920a80b682b, 0x2424214299532a3e4, 0x242b1004a1e662422,
  0x3259135017532c00a, 0x32fe900c1462c0000, 0x299741548584da05e, 0x24df05a816c90a644, 0x29050690000dea2cd, 0x269d1ed4d7d57a23c, 0x200302d9215330286, 0x26f53878b349be0b5,
  0x265f3d3191132f2ef, 0x31c856b895923e0fb, 0x226a4cc8aa4d6e3ff, 0x242205ac964006424, 0x270d37a9c3c59a4df, 0x2fd6855408e01107b, 0x2998928817532cfd5, 0x28ad03889b1056485,
  0x227e34e8f64d6a69c, 0x291c218ac5450cb2d, 0x20d232e0325208439, 0x21fb87929f0704644, 0x266a05aa66932a429, 0x253990f8b349be008, 0x30237fac1b5ce50d3, 0x300e7eebf8e0a30aa,
  0x270c0d440edff2fe0, 0x26913d03f71faafd6, 0x31828f24762113025, 0x31208a2c5e206f00c, 0x28a09972666283168, 0x3251987cbd0d6e69b, 0x20fb242a66123c45c, 0x30f08b48854bc665e,
  0x22cd00419a9336046, 0x2e7205c434ca7321f, 0x316084844ba00706d, 0x302380442aa6eb051, 0x256e26e95c09b656f, 0x256c824135cada4d9, 0x305a7fa13780184d5, 0x21cd4d61d4601cfdd,
  0x2ff97f0456200c6ec, 0x312c81a1c3035103b, 0x3122059438d33505f, 0x30c032f21f91f844f, 0x33c89a146f965842e, 0x20ef32002b9648445, 0x314c35a09fa41a63c, 0x26ac14a1a604cf373,
  0x28f805c4704c708f7, 0x333b348a0d646b0cc, 0x30d329ca670f3933a, 0x30908974dd4001005, 0x30238c8c2ae2c10aa, 0x305a7fa4146007008, 0x21cd4d61d4601cfdd, 0x2ff97f0456200c6ec,
  0x295f82fc462093014, 0x30317eac0f60902c5, 0x31fc374a251fb901c, 0x22cc4c81c6e08898e, 0x256e26b95b49aa56c, 0x339b2b8136cade4d9, 0x26704c91b8d3224de, 0x292a06e19a933719a,
  0x328586682ca1c643f, 0x32b232f21f91f844f, 0x20d259211166850c0, 0x263c07799501c8644, 0x26ac14a4dce41b1e4, 0x31c11379a740067a6, 0x286f46143300086ba, 0x33b210a811e16f2fe,
  0x223f90b4e4c43604a, 0x2483120920448047f, 0x200b4501e8490a243, 0x226d2a49a4078c47c, 0x25e631c9ffc4d4829, 0x31c900d43c22da219, 0x304c801bf8a0da538, 0x262018d987c63e621,
  0x2008335a6791c631d, 0x305183d89acc70ae2, 0x25e3242890dfb8fd5, 0x22192f3085cbc8215, 0x284800d084a55c5e8, 0x238d0028dd10f602f, 0x30aa0000171fef07c, 0x318c05a40f8003023,
  0x301908544f400512e, 0x226c1352688e20111, 0x227586489c04e426e, 0x22c8163268c00d160, 0x31929760b285842c4, 0x2320191269000e2d1, 0x306d18e0c9863431e, 0x248423e2694e24fe2,
  0x319100012008fc482, 0x24de26a26980170ab, 0x24da26e13609ac4d2, 0x26c898e80326ea000, 0x29a81dba36128a000, 0x29a91e64dda16405b, 0x20619ba43504da47d, 0x30d423e89cd354549,
  0x22c526aa6acaa4ecb, 0x22c94d6157a00718c, 0x29ad2b1bc8e0604d5, 0x2564791c0c09ae2c9, 0x30038c60b249b29ae, 0x303026a8b2d35e565, 0x24d7165a6c0acef23, 0x22cb4d895a1e47030,
  0x29b22b4bc8e0604d9, 0x256a801c6305964db, 0x256c801cd2c9aa9b3, 0x30522b6c00e69737a, 0x334b9bd95ba00734b, 0x318c166c8fcadf003, 0x22cf26ea6e0ae1003, 0x231b4dc95d9e47030,
  0x29ba3b0044603252b, 0x276b088c064a66323, 0x211180c8c94a6a9bb, 0x301919394dd378771, 0x253424226f4ef0111, 0x23242c60b309b8e72, 0x24de4df16c20a3361, 0x23262c70b38a6c37e,
  0x259093916c5d970d4, 0x29c02d93f8a00732f, 0x2e7213591f4426427, 0x24294e0977a0a33c1, 0x226b23eb9c8908213, 0x242b4e117804eb0c9, 0x247d73909ac908213, 0x248495217884eb0c9,
  0x25e313ac3244d6e72, 0x226b739121042e9c4, 0x22174e297904eb0c9, 0x25e5828cf05ce426d, 0x226b73912104329c6, 0x22194e397984eb0c9, 0x25e7828cf05ce426d, 0x226b73912104369c8,
  0x221b4e497a04eb0c9, 0x25e9828cf05ce426d, 0x226b26f12149aa9ca, 0x29cb2f940222002c3, 0x248516189ac9bc4dd, 0x25f6765c3500ba2ce, 0x248505993789ba9cc, 0x2ecb86a09ac59c2c3,
  0x22c526f09b539a5f7, 0x2ecb86a135459c485, 0x22c590709bd39c5fb, 0x22714e797f5d970d4, 0x2601765c35058b20e, 0x310016393784e29d0, 0x227126ca744c05008, 0x30d426f0b3890a2c9,
  0x24de139a748c06ecb, 0x29d3302c0222002c5, 0x30088800b1c9bc273, 0x320e16489cd3a8606, 0x231b4ea981dd970d4, 0x26137f1400e11e2c7, 0x30038478b246369d6, 0x22cb18da75cc2cfe2,
  0x29d830d3f8a00708f, 0x24df08594dc64a2cd, 0x29d9312bf8a00708f, 0x29da32642ae782ae8, 0x263936119ac90a05b, 0x29db32ac0220472f7, 0x226a34c9a740ba483, 0x300881189d619226c,
  0x32119cc91fd3b865c, 0x319332ec0220a2061, 0x26e94ef199600718c, 0x26e35a09c826ba71b, 0x27204ef99b9e47030, 0x2f238184554dc66e9, 0x319297624c13c0684, 0x30038c64158d142d1,
  0x26b726f1a413c4690, 0x2ecb86a1b2459c2c3, 0x22ce48fa4153c6693, 0x26904f21a62121360, 0x302385500004d66b7, 0x200035a9a4254a69b, 0x226f4f31a720470aa, 0x30238550000d5a6c2,
  0x26c934e89c53ce69d, 0x2ecb8a74844ce06c2, 0x2b1526f19113d069f, 0x26b29ba80009a4b25, 0x20b338d0b309ba9e9, 0x309088019acdd0639, 0x20b326e13793d46b3, 0x30038c60b14dfc706,
  0x2b415741b213d66b4, 0x3375000134859c2c3, 0x226b33818e53d86b8, 0x2b614f69ae60a33c1, 0x27673a49a44e9a740, 0x26bd7f13fd60da765, 0x232418d0c812ba9ee, 0x26bf194c05864c31c,
  0x30160b12ee0a711ae, 0x25384f81b02006329, 0x2b404f89b1dfc51d4, 0x33750001b249a4671, 0x20b85a09c813e46cb, 0x29f336644b8000931, 0x232980b1b24ce2988, 0x232418e0c813e86d3,
  0x30193a69dc8634326, 0x265e4fa9b5065309d, 0x26e93879c5c170690, 0x24de4fb1b560072f5, 0x22ca16213489b04dc, 0x30038800b089b5155, 0x22c326f09a93ee6d9, 0x29f836d40220a3100,
  0x27173871c14c88b2f, 0x22d18c91bd4d6e0b3, 0x265f3909c393f26de, 0x30039b013781653a7, 0x22721bfaaf13f46df, 0x26b51381ab44d405d, 0x300881189d61926b7, 0x20b226c0b253f66e2,
  0x29fc372c4b800071a, 0x22c41640b189bab15, 0x26e6791c0c12082ca, 0x227013909a91509fd, 0x29fe37445804eb0c9, 0x232980b1c80a706e9, 0x247c21327fcdd9003, 0x22722121adc4d837f,
  0x226a3568174904270, 0x305183e1ad4858422, 0x2a003774022047191, 0x200047c02e16106e9, 0x29514c1a804ddf12e, 0x2700088c065726165, 0x30c99cc8176518a02, 0x24845019c0e2c0275,
  0x226a13709b0d6e05b, 0x30f93833b2e29d211, 0x22d18c91c3cdeb2ec, 0x20b23619bf940a709, 0x2f238181c6817066b, 0x20b91661c6940c70a, 0x2a073858b463253a7, 0x266b059cea0d862cb,
  0x2b935041c31e47030, 0x275d1921dbc64c772, 0x26e88861e19fc4fda, 0x27888970000e2e0b8, 0x248798b99c55d0a0a, 0x232505a8b3541678c, 0x27927f1423ca684df, 0x210d29c8dfc9bea0c,
  0x2a0d3cb402219e0b5, 0x216829c843416a163, 0x2ecb86a0c947004df, 0x253905a842d41c797, 0x242c1670df464a66a, 0x2798848433c00a422, 0x232529c8df400aa0f, 0x20b50b1842c858422,
  0x26915081e65e47030, 0x216305a8c90a724df, 0x2a113cd8446032740, 0x26393480174d5b399, 0x2ecb8a74844d3a699, 0x26ad02d9afd42479c, 0x279d8b009d619269d, 0x232405a842c4dea13,
  0x279e7fac33c9be539, 0x269d356937c6faa14, 0x25391920c9c0ba0b5, 0x279f811bfd619e26e, 0x232429c82d4d22a15, 0x27a0088c0661a64df, 0x227213722804e0a16, 0x2a173d0c5804eb0c9,
  0x27673b79d00d2210b, 0x274d3a49d9464c75d, 0x2111896c058dd2779, 0x23262978c714307a2, 0x27a3088c4b602c31a, 0x23260b18c70a66a19, 0x2a1a3d23f89fd431a, 0x23263ae84363d8531,
  0x2a1b3d2844625b016, 0x26b736118e0c8a6a6, 0x205d0030870858655, 0x298850e1e9dd970d4, 0x231a1930c70648320, 0x274150e9eac653016, 0x30161931de0648773, 0x271b50f1eb422312d,
  0x26f43900024ce06e9, 0x30303641c38de070c, 0x32735b0a87cf60f23, 0x30163a49d9ceba326, 0x26e339d2880f6e329, 0x27bf801bfa8b20380, 0x309088018c91e6a21, 0x226a02eca314447d4,
  0x2a233ecc5820a32f7, 0x30ab8c88000c64aab, 0x2b98374a6a54487de, 0x2f238181c807013be, 0x26e30b29ba544a7e1, 0x2a263f1400e65e10d, 0x33601640b3923c8f8, 0x237f322289cfd1090,
  0x205d35689a8d846b7, 0x27f6765c53a4226b5, 0x26ad2428dfcca8a28, 0x32b802e9a74c8826a, 0x22735149fe2011023, 0x2a2a3fcc0220473c1, 0x269934eccb8908271, 0x2a2b3fd3b2e29d211,
  0x26ad1351a746fe484, 0x321135a9a64d6e05d, 0x26395161fedd9714e, 0x26e838b9c3c59c66b, 0x26713489c68dea721, 0x23205169ffde47030, 0x2fea193058c00a37d, 0x29305172005fc4ff5,
  0x2a2f4024242200671, 0x28f826a0b089b84de, 0x315537aa40416a705, 0x26e35182019e47030, 0x312e00023c8170b02, 0x303088f9365462819, 0x26e931c28c9036f23, 0x2825801c6311e66e2,
  0x226d02d9212518a33, 0x2a344143b2e29d211, 0x30c913609c84d447d, 0x226a51aa0a6010275, 0x2275864a3484e426c, 0x205b24228d9055160, 0x314e90889a8d8426c, 0x248423e28dd056ecb,
  0x282c855c644000ae2, 0x314e908aba4d90a38, 0x26c824228e505eecb, 0x2a3a4183b2e1a868a, 0x24da26c13589b8b08, 0x28359ba80009a4691, 0x20b938d1b24012a3b, 0x2a3c421424263c721,
  0x20b338d12149bc4db, 0x22758648b18589155, 0x270637f28f508d003, 0x20b326e1c6a2aa485, 0x2a3e423c1466924de, 0x284f8c8c2ae782aab, 0x30aa811c2c9554a3f, 0x20b332f29010a1376,
  0x22d18c91bd459c70f, 0x258e4d11a2d48287e, 0x20b51be0c98a6c168, 0x265e5212249d970d4, 0x20b526a23e05844de, 0x27053879bc4e2e003, 0x30038800b28dea0b8, 0x22cc16124a9486896,
  0x2a4445342422002c4, 0x26e238d1c84ce068b, 0x300398f0b38dea70f, 0x20b83740b2948a8be, 0x20b538b8b305902c6, 0x2a4646244ba121100, 0x26f538b94e0dd031d, 0x2f238181c3c59c721,
  0x210d1900df948e8dd, 0x25382971d9ca68536, 0x275d1671d34b1c765, 0x2a48474bb2e1a8b60, 0x258e5b014e0a68536, 0x30d41bf043459c163, 0x237e26f29251e2ecb, 0x2ecb86a483ca6c58e,
  0x320f1610c6d4948f6, 0x2721525a411e47030, 0x2a4c483c2420ca2ce, 0x2909801c23ca6c2cd, 0x22c21620b211f2a4d, 0x2a4e4858b463252ec, 0x24df0b294c8216536, 0x25301c094b8a680b3,
  0x2a4f487bc8e06120f, 0x275e26f8c90216533, 0x2910791c0c241e772, 0x24df192042ca62a50, 0x2f23818483cee4756, 0x24df08594bd4a2911, 0x2912791c0c241e756, 0x20b326e0b31256a52,
  0x291f791c0c27504de, 0x32de97602ce6f8a53, 0x2a544953c8e0602c2, 0x269d02d9a648f8484, 0x2a55495c2ae322000, 0x242410b0860434484, 0x2fd683d89ad5c4422, 0x30f023e28de548fd5,
  0x29c1215a70884e9c0, 0x2adf57100214ad283, 0x231a13594d4c70ad7, 0x20008029d24e9a326, 0x2fe37ee3f55fad03d, 0x30378064608cd699e, 0x31418b4448228b178, 0x27a69bcc810908a55,
  0x2b6d16f1904d16645, 0x2872914c5d96d22be, 0x237c004a95c226320, 0x226b02e94d4a6c638, 0x311800040161a631a, 0x30567fcbf8201cfdd, 0x301a87cc724a7299c, 0x2fe57fb3f79fd104c,
  0x30317eac0f62bd1f6, 0x32ee5ad0b4266b0f1, 0x33bf242086c03d334, 0x268b520a68ce72bb2, 0x32a424288d55563ce, 0x2854015214002b0f0, 0x22be3228e30c82370, 0x3176914adb45bcb69,
  0x200826fa9610e509c, 0x2b371358174a6a638, 0x274d1930c69674b2f, 0x313396e000200a749, 0x337894bc7926e714c, 0x226b02ea9654ad0b7, 0x316600040161a71ec, 0x295f82b44620b4ff4,
  0x300e7eebfe5fc02c5, 0x2fde7f44724a7299c, 0x2ff3819c09e29b04c, 0x30d83742824584990, 0x301a87cc455fb0ffe, 0x31c8851acd88c92f6, 0x2a198fac50e2a7089, 0x253150d405606a533,
  0x315e7f2bfd8a5ea18, 0x253446c1a4078d193, 0x237d0c798e4593221, 0x29be26fa960012a57, 0x29cb26aa72a3cc37e, 0x231e135a96934c4dd, 0x2ff400040161a71ec, 0x22c54afc15a23105a,
  0x299c8073f75ff2fe0, 0x304c7ef3fa2392539, 0x29907f9c0ce04f14d, 0x2ffe86c1ba14122c2, 0x301a87cc45600efd8, 0x31c8851acd88c92f6, 0x2ff18fac50e2a7089, 0x2ff698aaef0ea4fd7,
  0x2fd581ec64e2bcfe5, 0x301752ccb72267166, 0x26b71ff1afc80c05a, 0x29be26f8abc6fe1df, 0x2b871819a44596536, 0x315d852ce5e355271, 0x295908a462c644983, 0x24a68e24b6d2aa159,
  0x22f734c0b021c4b64, 0x23f5242295265a694, 0x222e26aa72a638ab4, 0x29a631e09364b0639, 0x266b146997854e4dc, 0x23ac42a8e300108f7, 0x269029ba96cf5086f, 0x231a135016c4dc270,
  0x30053a49d94e9a326, 0x269d1eca2b52f4000, 0x232043945d96da2df, 0x31c44ba84cd2b2113, 0x22d834c0b0170848b, 0x33c3952a2a07786b4, 0x32ef424a1414b89a2, 0x20159774cd043601e,
  0x2a5d002885402c213, 0x306d193254063c959, 0x253452f260e33f09c, 0x26e91351b096d2b6d, 0x30d87f5434ca711ec, 0x2a198264455fb0ffe, 0x253150d405606a533, 0x28ef348a360a5ea18,
  0x22c096d817532c536, 0x28a81de4879fee698, 0x264190901684e097a, 0x28511b84cd65de638, 0x2422212109a6faa5c, 0x242b0f610a43d7331, 0x26a602d89b54c200a, 0x28b604741ec42e64f,
  0x22525638fe09089c5, 0x22173279a980b6a62, 0x226a35b9afcd8466b, 0x209c911a33880d07b, 0x29a2136a9863f226f, 0x28d203d921146c272, 0x23205318f8d5c4243, 0x2000802c34e3d831e,
  0x304c29ca671fcaff6, 0x295f82b44620b4ff4, 0x300e7eebfe5fc02c5, 0x30278a6bf79fd11c9, 0x2a091612641fe7033, 0x30077ec3ffa1b06e8, 0x301a87cc7112b2a5d, 0x24de4fb89ad4b5089,
  0x337359b11925ed1e4, 0x303d88ac5323910a3, 0x29838aebf71faafd6, 0x24a14b7054e316322, 0x32d93a6af58e4875e, 0x26af14cac9c898707, 0x22be31c8b24a68a5e, 0x2fe390919105bc640,
  0x31d68b6c3761452d8, 0x31568b6466230116e, 0x321800c21406dd37d, 0x264e1d1a178086216, 0x32963ab12a96ec2fb, 0x26a7150cd121cf25b, 0x28bf1f781720b6a62, 0x205d53202144d8a02,
  0x32fe00009a8d846a6, 0x226c51ac85916e3f9, 0x266b1094ac54ca08e, 0x26bf3611a98c70641, 0x32127eac1ec4d46b7, 0x30175323f8e2ad16c, 0x337d8cc4759fac05a, 0x221690c00610a036e,
  0x23a3327a9890bc043, 0x26413358848428a66, 0x26b735f9b08d4c638, 0x2fe39093f560f626a, 0x305e532c5b1fb8fd6, 0x2a605300dac84b16b, 0x263832e802042aa67, 0x2028424006c000006,
  0x307c1c080146e886d, 0x2b655c39a98a6aa68, 0x26b735f9b096d2b85, 0x2fdc7eac1ed6c026a, 0x22f63200af8c722c9, 0x265e18099705ae63c, 0x221553399a91ef212, 0x202f4240068424a66,
  0x307c1c680146e887b, 0x3005869c7b063ca69, 0x305688c4169fe8000, 0x2fdd7fcbf8058a95f, 0x2fe88e494e533900e, 0x3033813c536098fde, 0x26e85048b09320ff3, 0x3115803bf61ffd0d8,
  0x2b362324bda0350f9, 0x253350cc2263910a3, 0x2a18298a86a02b035, 0x2bbc3a93f5dfe252f, 0x2fe57fb404a079315, 0x24de4fb89ad4b503d, 0x295952ec7926e714c, 0x29750998c814c71c4,
  0x21674b305792aa158, 0x2b642532e10916977, 0x30e792dca5a38b34d, 0x30175321a9c543344, 0x209c911a33880c05a, 0x28d829aa9a23f226f, 0x2a6a52d94d91de691, 0x26a631c0008cba641,
  0x307b1351adcd7e6c2, 0x2a679093f71faafd6, 0x2a668b6c376144215, 0x2640109a9ac034212, 0x2015000001800465d, 0x20051b6a1b004e850, 0x2212004a9b2016385, 0x23b399acbbcc70667,
  0x221b00f4cd25dc877, 0x226d536801442a04d, 0x307b353016c43264f, 0x23f8242271d16c08e, 0x200232ea9b84a4ac7, 0x26bf3611a98c70667, 0x301753241ec4d46b7, 0x28ce20347e644605a,
  0x2fdc7eabf584de09c, 0x2a6c109a9acc82a6a, 0x316c85108554ce009, 0x20178ab21446db0dd, 0x23a342f0110431282, 0x22724d109b54da64e, 0x224346901ec908a36, 0x265c10929bc7c6ae2,
  0x307b31c1954cce002, 0x31015363f71faafd6, 0x23838eb45b6144423, 0x24270fd4662300a7d, 0x2a709419ab88561fc, 0x2b6d5beae3d63c26a, 0x22c359d2cbd66eb60, 0x200080296382c6538,
  0x2fd581ec15a230fe0, 0x33738a613793eefdc, 0x30175321a9c5431e4, 0x28ad4bd47e644605a, 0x22df1bf86c0d3a3d9, 0x263916494d1490537, 0x23083220b78ca82ee, 0x265d537000cff8666,
  0x202a4240068424a6f, 0x300b1c600146e8854, 0x2000802c34e3d8a71, 0x2ff97f04039fbb118, 0x30f98e494e5339056, 0x2ff47fec11a09901a, 0x2fde7f4405606b05a, 0x30278a6c57858a95f,
  0x30891612641fe7033, 0x31c837428265ed0a3, 0x2fd87ff436166c464, 0x295d09d0c794d3115, 0x216f4b305752da14e, 0x322c9a6cee231697f, 0x2a709a2439e4b7296, 4554904728994410] : List Nat).map (expandReplayWord 5)

def c_S3_1 : List Nat := ([
  0x237f0ef9afc80cff7, 0x29be29b8c249be2af, 0x22ce86994e063aa72, 0x300e7eec169fe8fea, 0x211b824c051ff2fe0, 0x30d88ff1ba148c950, 0x3005869a9cce67112, 0x2fdd7f0415a230000,
  0x299c82d4039ff2ff4, 0x2a7280d43e6392539, 0x295008d0c694e231d, 0x29d7163a7545929d6, 0x311237429163fc2cb, 0x26f505aa9d0e670d8, 0x26fe92cca3058470f, 0x20b83741b88e34706,
  0x30317eac64e0ad07b, 0x302547990a1fb8fd6, 0x32f894942260e50a8, 0x31f5166290e22d058, 0x20f432b83aa2a7143, 0x31d8319830a47e64f, 0x238026f2698cd60dc, 0x31a081bc032304009,
  0x30548a6472123e0fb, 0x24854cc016a02e996, 0x26f553aa8cc4d8a36, 0x26fe92cca3058470f, 0x20b83741b88e34706, 0x304a53a464e0ad07b, 0x22cc50246fa1800b2, 0x22a599f4eac9aa280,
  0x320d26f269a47e4d9, 0x205a80ba65a0a914c, 0x32404bd47e643d223, 0x299682a00024b269d, 0x31f990f488c0b5017, 0x269d35b137d4ee97a, 0x2287987c630e1e6f4, 0x304a21c02cc8b0b14,
  0x22c2387937965ca78, 0x22a38c9c15a31921f, 0x24db153135c5484d5, 0x31fb9d24da20ae458, 0x3143166290e0b0b3b, 0x24d805aa9e534d23f, 0x30568c6487c5844de, 0x308983942a204b193,
  0x31f5166290e22d058, 0x2a7a4db937134d153, 0x318c26f13609ac2cd, 0x323f9bd9355367193, 0x24de9d693714f69a6, 0x31f68c60e042c42c2, 0x295d82b3fcdfb6fd9, 0x2a7c521a4ad4a42c5,
  0x200092c9a74d3226a, 0x23bc90f016a02e996, 0x2a7d02d09c12f48a8, 0x22c81661374cbe2c4, 0x32de1611a741662c6, 0x32747fd29ce3ecfea, 0x2fe684a260e254fff, 0x298384c413a00efd8,
  0x2fdb859c3d620a326, 0x2fd581ec15a230ff3, 0x20ad495290c5949a3, 0x241495923f41dc901, 0x266b1469bb489e6f1, 0x29ad0e6c97d362187, 0x2bbc3a9c2ed6ca2f8, 0x295425348a662afe5,
  0x2a7c34a056cd30117, 0x30e27fbcbd114132e, 0x3286938aad07eb32d, 0x263c126cc70908a54, 0x2a7e47bc848c7222e, 0x26563271974004008, 0x30a27ee3f560f6638, 0x28671cd45b442aa67,
  0x221b01ec5b90be3a3, 0x2a7f90c011042e043, 0x2a737f54b78e2e70f, 0x31f68864462132163, 0x2feb875407a0d0fd9, 0x2fd87f3425203afdf, 0x23264c1c26209d007, 0x3299895c0460971dc,
  0x30e7804c2ce1eb105, 0x31717f9bf6e26b00a, 0x2a757eac0f60ad20b, 0x2fde862441a4ce6f5, 0x24df53bc902401176, 0x2a7926c8a9565ca78, 0x3342872c93416504a, 0x2a7a26b8aae337343,
  0x265e15393714f62cd, 0x33cb16229f4ccc2ad, 0x20e748a838123a0c6, 0x22714e7a4381e0916, 0x3235139a7484de9ce, 0x244a3829110e1a42d, 0x28a050b2c7c8a6b27, 0x22d94e686a0c7226f,
  0x265714ba5b1118b85, 0x322892ecbd0c9e29f, 0x30e25660faa024ff7, 0x224523e89112e848b, 0x248311d920448c47f, 0x23d42422694d68135, 0x27a632e08e24b0ad4, 0x28551c600214fc003,
  0x200954000a8424a6c, 0x270638b8b089ba638, 0x29b797782e0dc471a, 0x2278878c0c60ac2cd, 0x33420594128852b02, 0x202f10929b0ccc2ad, 0x266a1c9219c07287b, 0x229759d0a34cac39c,
  0x2a4348b912a512b26, 0x20b3164aa041ce2c4, 0x2fe67f549b064e6b7, 0x2fdf7f5c3d600efd8, 0x30174cb415220b01d, 0x20ac859c7e644605a, 0x26f120a24541c4901, 0x325f4d8861ce0a444,
  0x2fe591442ed2d888c, 0x3229137a7991783e9, 0x29a234c045c4da080, 0x2a8202da2a0778272, 0x2fea93614e52b86f4, 0x30a9249431220d267, 0x27171611adc166a83, 0x30b37f502e24d8327,
  0x2feb87ac01dfb0fe6, 0x213f990441603afdf, 0x324d82b1bd150495d, 0x30c08668b25503342, 0x321a8f8135c557343, 0x3052166268c9be286, 0x2fea96f1c5d508a7a, 0x2fff93a3fe94e71f6,
  0x2fd87f3425130712a, 0x23264c1c26209d007, 0x311884cbfcdfb70b3, 0x288b89a1c3d4ff10c, 0x20b482baa0e312976, 0x24df155422565e45b, 0x26bf05aaa154f3143, 0x2b37231c63243e716,
  0x24df1581364559025, 0x22c435baa194f30e1, 0x23270598b089bc4d8, 0x2fdf7f5bfa817126c, 0x30077ec3f9a20b01d, 0x2a81990415a1670f5, 0x26f4541257427e2c9, 0x33ab90d46e61810cd,
  0x22cd543a9e85989a3, 0x2a7a9bd46309bc4d8, 0x22c226f136120aa88, 0x2fea05c49b064e0b3, 0x31f082b42cc59aa87, 0x311035baa1923e9e3, 0x22c7544a22e269270, 0x232735f82cc9bc69d,
  0x2fdf7f5bfa859d26c, 0x30077ec3f9a20b01d, 0x29d048a83861670f5, 0x270522209cd3a6271, 0x29e6831c8a12d888c, 0x23c6450285a04c26f, 0x32de16113789b0a8a, 0x30990b1a9ce230fea,
  0x2a847f9bf6dfb31f6, 0x309480ebf7dfd6717, 0x3098827401dfb0fe6, 0x3237984c2cc64c983, 0x32954bf12ddffb074, 0x30f588282ca094a85, 0x24dc53d8b3550f056, 0x2434164834120aa88,
  0x324090025715046f5, 0x31be3874201117270, 0x2a7d163aa24cbc2a7, 0x22714e7a4541c02c4, 0x2444139a7484de9ce, 0x296c446228142c705, 0x2a8b5093fde4512f4, 0x271a37f02cc5844d9,
  0x2b1e14f2ce8515100, 0x290f229ca2459a9b5, 0x26f454603c0588a43, 0x2fea05c49b064e4df, 0x2fe6882c075fbefeb, 0x2a82859c3d600efd8, 0x2a77938490240095c, 0x22c2546c20111670f,
  0x2163539c461fd52de, 0x2ff37edbf663ed099, 0x301d7efbface2ea84, 0x304e803bf61fcd094, 0x33098598c99307098, 0x297e25bbff60e9237, 0x3068059412950b295, 0x3011825c7721d501e,
  0x300987ac41653312b, 0x320b8b8c4d60150e7, 0x2a8a26caa2e07b056, 0x270f53a9bd15184de, 0x2976445c8362690c0, 0x2000802c1902d7240, 0x2163539c7da0ad118, 0x2feb7edbf99fb3099,
  0x301d803bf7dfe6fd8, 0x23264c1c26209d094, 0x271754244161eb0b3, 0x24b77fec1d2613237, 0x20b28252a1652a97e, 0x3134888428c584a8d, 0x332082a46252ec88b, 0x2a8c58a8a189bc9f7,
  0x216534e2a3c86a6f4, 0x2000802c3b064eb86, 0x304b8ee43aa03d068, 0x2fdf7f5ca66257011, 0x30077ec3f9a20b01d, 0x30b30b49cda0370f5, 0x213f7ee3f5607b064, 0x32d221aac5450c95d,
  0x27425e2c2a4924b6d, 0x237c84706c208e163, 0x27a680646120c5366, 0x31aa7ebc00620465f, 0x2996242a64e0a9189, 0x2a3313628d80b5017, 0x30ec3870c9c2caa90, 0x306489bc2cc001005,
  0x2fdb7f3406dfb903d, 0x216939b4026014feb, 0x30f580ec01dfbefd8, 0x32709201a7151f105, 0x21633acaf7e3284b2, 0x33661be42383b313e, 0x30bf9274188cbc6e4, 0x26d081bc03237924f,
  0x269d3611dc8d20a91, 0x32407f50c9d70c164, 0x27595efc650965270, 0x237e37947802d0ffa, 0x269d3b905a5524191, 0x21b11bf1bca6d4000, 0x2b860b21a74d84a93, 0x2fea1c043b11f2327,
  0x26905489dcd1610b3, 0x2bb84a71ba083b1fd, 0x237f4b7858a274a92, 0x216354a1f960d51a4, 0x291e3870c9cd3a6c3, 0x30959ae0528001005, 0x311883244de166bea, 0x30147ee3f55fad03d,
  0x325a819bfc5fbb03b, 0x306a8d50dfc37afd7, 0x31df8314624cbc6e4, 0x21a490d98e031f0bf, 0x26f37f18b341f865c, 0x30540024d3d014003, 0x31d74df073a3331ff, 0x31f380f47ca2b3227,
  0x31878ee271838d0ea, 0x30175114a66257011, 0x297a8fcc87a44605a, 0x31af8a88c9cd3aa95, 0x21655484442146fea, 0x2140832476626f0b3, 0x2bc43901d3092095c, 0x23402c38cf8b0a33d,
  0x335c0a51b0952658b, 0x2a942c18d1d7d5095, 0x32619b5452c2d0ffa, 0x237b2e70ddcb9938e, 0x21b41bf86c61dd2ab, 0x3151193aa58e26383, 0x20bc888428dfd51af, 0x293004f9b8c84c8f3,
  0x2b5b169c2ce231064, 0x213f34eaa542caa90, 0x32d221aac5450c95d, 0x233c5e2c2a4924b6d, 0x2ffa3a1162467e583, 0x296b930c8be296168, 0x311c1bc9736556721, 0x22635a0a7ca21f0fe,
  0x212e990bfde63a6c9, 0x273b2428dfc33c94b, 0x23264c42a5c34517b, 0x2a1c93f4ba65d106d, 0x2326190058c6fca98, 0x303b7ee800200a70e, 0x216987c43de216a97, 0x306a7ee3f5607b064,
  0x2a2d8efc188cbc6e4, 0x265c0d218e031e005, 0x31ec0b1aa64de700c, 0x2a967f546be2a2320, 0x30648ecc442146327, 0x308a84aa7d1fbcfe8, 0x29a84c78df95309db, 0x32108febff8d20987,
  0x315119047b153441d, 0x2a97193aa59fd51af, 0x2a990b4c3e21ef10b, 0x29838953ffe4e8ffa, 0x231a54da692131094, 0x2a967f546be2a2320, 0x30f887bc42d52e327, 0x231c54d4442146169,
  0x273588947f92a011b, 0x31a41bf2a602c4ffc, 0x231b54e0648d20987, 0x211a7f50e00e1c168, 0x31128ff25dc2c8950, 0x2fd77f88589ff8735, 0x23049394714b2235c, 0x30647f546be2a2a9d,
  0x271b21e428d2560d6, 0x310b54b8c9d52d110, 0x231b54e05a61f10f7, 0x21674c10514640a9b, 0x21653a3c09e2ea977, 0x2ff19393fb4b2234d, 0x2b878e512c9faf137, 0x23042c88d7265ebdf,
  0x270f29c2a7d37e539, 0x306d1670e00166bc5, 0x26f41a1c724b209bf, 0x29da1669c6d540a04, 0x292a21e4cbe1d8168, 0x228e335036d67443d, 0x308e0de8df43766c2, 0x29be32f99046faaa1,
  0x2fd683d85a13ae9da, 0x26660ef42fe0c4fdc, 0x305e36eccd9fc71bc, 0x2a9d00040161d937f, 0x303d82b44620c82c3, 0x2959089a620212fd5, 0x21454ae04ed2ea133, 0x29550ac25b429e982,
  0x30c34bb859d2cc15e, 0x31753a61240636111, 0x30275e21c8219134d, 0x21627fe1d1e1a5296, 0x275281abf82078ff6, 0x325b819bfd1fe2bbc, 0x2fd798ac056024fe5, 0x24a69dc2e109171c4,
  0x319b872c72a38ab64, 0x270c16cc2e4a70a9f, 0x242d8911bb05f1148, 0x244f592111650a91c, 0x20e1162831a3708fc, 0x22cc4d19ab05282c7, 0x20ef32002b8cbc0fb, 0x31e61bf422d54263c,
  0x2ff8348261e051002, 0x2ffe8fec18d35098f, 0x224399fc2de421026, 0x2aa347bc84a3b066b, 0x26c24a8424cc70bcf, 0x2000802c3b02c637f, 0x30047eecdfdfbcfe8, 0x296f34829da004fe0,
  0x30758c5c576040327, 0x302180319101a50cd, 0x3035813418e050ff4, 0x2fdc7eabf5a07b015, 0x22a083c496ceac726, 0x26ff2291955436b1f, 0x24445bb8bf522a0e4, 0x2b7d1782598956705,
  0x29834b6127464615f, 0x28f8849aa9029c31e, 0x30ec0b18dfcd84950, 0x337f7ef3fa0001005, 0x2a768013f82008fdd, 0x315d8100c9d2de690, 0x30068f343360eb18b, 0x3026831c0a1fe9021,
  0x2fe57fb19ac4870b7, 0x31d87ee3f55fad03d, 0x30ba551c608c880d2, 0x2a5d18f85752cf3c7, 0x20ae89142e6388959, 0x2aa50004b62424640, 0x3005876058d7d637f, 0x2fe880ac0d6066000,
  0x2fe07eebf95fecfde, 0x31188320b0d53b37f, 0x298f7fc4012005056, 0x269053b2cec51c9a8, 0x296f8fe9c6c87affe, 0x25911a6c841fb0327, 0x305881049ca67f007, 0x31b9866c1d631715d,
  0x22c84d18b3554921a, 0x241448a83892020ac, 0x22f092f9c148886f1, 0x2a5d4b61276452b7d, 0x232734e2a9829c31e, 0x213f859bfaa1d874d, 0x24358c5ac5450c95d, 0x265f164247954f2d2,
  0x20fa16383e22002c2, 0x269d35baaa12fc2cb, 0x2a2282a4bdcd4c6ae, 0x297a911c8780b5017, 0x21635f5aaa412c270, 0x2fd77f8800200b0ec, 0x2ff492d4051fbcfe8, 0x303d8324dfe068fdd,
  0x308e552c0cdfb8fd6, 0x316a85fc77e0c437c, 0x33367f199983bd3a1, 0x2fd885126f9542ffe, 0x30078cc8c9945b159, 0x30ea87ac89e3af01e, 0x29c60e347ce3b91f2, 0x2aa694cc4ae023187,
  0x330f9381add55069c, 0x2aaa54f1c3c8b11c5, 0x2fea1c0058c64e691, 0x32d41bfa5be4b5014, 0x2733889477e3fd06a, 0x30ec0b1a60864eaab, 0x2fe87ebbfc5fd4380, 0x2aaa8829a7154cfde,
  0x31c5987c9c2480691, 0x26a65562a78e1e458, 0x301400040161d8163, 0x312a7ffaaa60c925a, 0x2aab84a4dfe130983, 0x31128ff2541306327, 0x298f1bf422cfcb1a4, 0x30a792e1b083789da,
  0x302482b4460586a9d, 0x30d129c2928634987, 0x308781a4009fc1289, 0x30047eeca9612f03b, 0x30287fa408600d054, 0x31e631ca84604d063, 0x2aa87ee3f55fad03d, 0x29c60e3a2dc7f26ae,
  0x2090137823d64c299, 0x297a139268a30e271, 0x23de454816e0228ad, 0x325855c0f022b6abc, 0x321248b912a639188, 0x2a438510b141cf2d8, 0x26af55683721ba2cc, 0x21631bf92161268be,
  0x30068013f81fd50ec, 0x3026831c0a1fe9021, 0x23f15930a6538c1c7, 0x301132b092a30eace, 0x2706225456d22c0ea, 0x307b32f80123962f5, 0x200883e1e99fb8fd5, 0x27a842a8e310de3ac,
  0x2000802c3b02c6aaf, 0x31188320b0d53b37f, 0x30147eabf5a07b056, 0x27518033f82077034, 0x2aa992d3fd1fba9ac, 0x309480ec29cee6fff, 0x29504c18c9d557098, 0x308b3f2c6922251fe,
  0x300284bc21e3cc37e, 0x30288021a50399021, 0x3054952c0913b498f, 0x231a4c39b08379063, 0x2a9c29c292a4b9026, 0x30e586898e542270e, 0x29be0e79a99559289, 0x326580f456563c2a1,
  0x337e078243c8a71c0, 0x265e07d993c1e82cc, 0x31825638944cd60dc, 0x31cb139824516c3fb, 0x205a13827e957a23c, 0x2ab81e022941188a9, 0x263c126cc715683f6, 0x20040b42ac11ef212,
  0x2aaf00040161d82cd, 0x2fd981ec1926fe163, 0x30077efbf61fd6fe6, 0x309884a40ba04101d, 0x270e548441464c9a4, 0x265e07dc6fa1cb0f5, 0x30a95534c8239714c, 0x21b01be86b93690a0,
  0x30ec29c85a556308e, 0x314b8324dfc001005, 0x311c88f49a24c322f, 0x246a912443e1dd0fe, 0x232650e4ba65d0989, 0x33217fbcc74d9210e, 0x212e1bf8679606279, 0x22d38bd9b8c84e94b,
  0x2ab22429ce8344b5b, 0x2aaf00040161d82cd, 0x25384cec1926fe163, 0x20045580592274ab1, 0x237d3eebfadfb6fe6, 0x312f7efbf606fc800, 0x302e810407600eff8, 0x2a901932692131094,
  0x2aa6990453237c70e, 0x2ab33a1c0ca57474d, 0x311800040161d8005, 0x29304f00b35565056, 0x303d8324dfc2c6aaf, 0x2a0a3380d96038fd5, 0x2b401319b21470ae8, 0x216489d25ace409f2,
  0x2fdb7f3406c6fc800, 0x2fdf7ec3fe2048feb, 0x3094817408203b007, 0x270e5480c99349098, 0x274d5534c822991be, 0x216555a1d0e0652ba, 0x337f00040161d837f, 0x30247f5bf6dfcd01b,
  0x301d803bf7dff0fd8, 0x29a484c425205d020, 0x314c8df1c39520326, 0x303295d1d3554d320, 0x300587605a556a743, 0x2ab655894e13e0000, 0x303d832000200b0ec, 0x2ab30b1aabe6fefdc,
  0x330d962c4e956a005, 0x304b4e3cc1e2f3232, 0x2fd81bfaad20d1009, 0x3007835407a022fdf, 0x324e83143aa25701d, 0x302e81042fe37924f, 0x29a481bc032131094, 0x30f53872a42340326,
  0x314c8df4772533105, 0x31ee02d405d32d054, 0x2a3313628d890a256, 0x23261900c71304ab7, 0x29a484c42520da31a, 0x29b54d880106faab8, 0x324e83140e25709a8, 0x28e58063f72743184,
  0x237e35b1c38702ab9, 0x31348af3f689bc165, 0x2539182407dfaf001, 0x2aba524c730a6e303, 0x32131bf26d5362380, 0x336683526a658b205, 0x29b54d88df5576ab8, 0x20053eec06e570165,
  0x238190f94e1578ab8, 0x317c8e4c7320da0b2, 0x3058870c1ca04b01a, 0x321f38b82e157aa43, 0x310c80d00001644de, 0x2abe14513614f3089, 0x20b226f05882ca381, 0x2ff384cbf6c001111,
  0x2abd38b220ca70abc, 0x2abf4840b3cb880b8, 0x22cd31c99ae77a666, 0x2fdb0004f48a720b9, 0x3041880974e09aff8, 0x26f910a9e2c00f1f7, 0x287b017a150054212, 0x2a871d800120f838d,
  0x2219212885cc88389, 0x290406990ac434429, 0x221337a90ec84c00a, 0x336f32f0ea620ca7e, 0x270f22f40c923c0fc, 0x2767257400a26f047, 0x2ac03ad460e24d240, 0x32dc8b34bdcd7e26b,
  0x26e8560c16c80d2f4, 0x32131c0441c17271a, 0x2721525a4a8884fda, 0x300a804bf65260412, 0x22cc5034af6036fdb, 0x266a06d98e016f04d, 0x31cd4b48df4320fdc, 0x2abf353c6364671ba,
  0x27172332498208666, 0x33229469dbc96b309, 0x30174cb09ad581028, 0x226c51b12153b405a, 0x328c02d89aa360a33, 0x2a3313628d80006c2, 0x231a1bf816c4daac3, 0x2071812406dfb5273,
  0x269d1ec9ad53ca8ad, 0x30c492ecae939a1a6, 0x2133808440dfbd012, 0x2ac44390c9c26a321, 0x32734a80dfc0b669c, 0x2fdb136ab0e040fda, 0x30c495d4092036ff8, 0x232309e4882020fde,
  0x29834aca97464e13f, 0x296d0a79d248de320, 0x275d24dc6192ee167, 0x30878934d2a347276, 0x28a81de44f938874b, 0x33c3138816a009021, 0x2ac54d141504de9e6, 0x237f02d9a7464c26a,
  0x2ff87ed80024e6b61, 0x30018c1c90204901b, 0x297a34ca9f243cfd7, 0x30bb45e820a678270, 0x29c50e23f94d5a3e9, 0x2ac6391ca68ebaa1f, 0x22c247c2d846fe05b, 0x2fda9398e0220e0b9,
  0x2fe6812406dff0fdb, 0x2ac481040ba208fd8, 0x32868c1c38a48069c, 0x31ca7f8407dfaf001, 0x315d9820c9c2d70a5, 0x3271953228265cac5, 0x274943a3ff60e92dd, 0x24668d1c27a30d0a6,
  0x332d164840a10e927, 0x2a2632faa9c908a54, 0x222e92c42366382cc, 0x2104004974e4cc639, 0x30a27f1bf5a5b0667, 0x221753f8ea550e3b0, 0x242b10d10a4432425, 0x269081b002884e213,
  0x320113526580006c2, 0x28f85b08dfd59005d, 0x32731c0441c1722c2, 0x2ff8812406dfb6fda, 0x2ac956381720b6ac6, 0x20009098e025f437e, 0x250b81c00192d306a, 0x310705c8dfd6c2aca,
  0x302480dbf6a4e6380, 0x2ac83740b3058697d, 0x2b93135ab2c8468f8, 0x22ce05c8dfd1f292a, 0x2fdf7f5bf6a4e6380, 0x301b7fc3f6e09d136, 0x22c34bebfde06d024, 0x32719531add3c9166,
  0x3074800ce5e5bb183, 0x31ca7f8407dffafd7, 0x315d9820c9c2d7059, 0x30e616283dcebaa08, 0x274b8190b3148734a, 0x302182398e016e9c4, 0x2acc1f5400890a22e, 0x248112311fc48b0e2,
  0x28a1566269490623b, 0x205b47ca4a84d4485, 0x200026f0b38172690, 0x33ac137817c58697d, 0x222e136268a4e33c6, 0x22c45218b3416e639, 0x22c5566a7349a85bf, 0x29cf000137859c8a0,
  0x22734e909bd39c271, 0x238088382e559ca16, 0x3274902c4449bd213, 0x2fdb8054024ee6fff, 0x29302091c8549701b, 0x32be5f8c8288d1149, 0x306f7fc40906fcac9, 0x3036161a5f6439078,
  0x2b615652ba076aff7, 0x244338d2b0657b226, 0x31b0135ab2e25092b, 0x301c7ea99c044108d, 0x226d02f228559919a, 0x263805b8b326fcacd, 0x241a48002bcc80918, 0x2bc19b491c24be6f1,
  0x2a7c4540ef210f1a3, 0x2ac49e189c40b469d, 0x232709089b9344950, 0x2406356a79919e09c, 0x329a96ea7143886bf, 0x33235043ff602b074, 0x2a8782900009bc0b8, 0x2690946016c4d4ad0,
  0x227013709c8634327, 0x2164902c446426380, 0x23d9136268915a97a, 0x26b54f2921146669d, 0x308d4ae84fc6feac3, 0x30e69b341a92ea135, 0x30623b2921dfacfdc, 0x2fe35ee9c7a06500c,
  0x31844e61cfe08f2cb, 0x2a7c1c143c8cb81a4, 0x20b5162ab443f7277, 0x311126f484c701107, 0x304b80f41a02c9205, 0x2fdb8053f61fcd011, 0x20f048b039e79701b, 0x226f4e709c539e90e,
  0x241e4502b344e69d2, 0x26fe22a1c188966e8, 0x2b7617f2df85eb146, 0x30204b392a2769104, 0x215e18f8574646153, 0x329987a8c99306321, 0x226a5683fde5e91dc, 0x21729384a98d6e9e4,
  0x31263b792d24ec97f, 0x308e0eccc8a27d28d, 0x29e1348c189ce71bb, 0x237e56905ee1ecfdc, 0x2fd97ed484c7006b6, 0x33668353f6e015009, 0x30bf8de493e0c5038, 0x32cb8063f8dfacfdc,
  0x31208814516341178, 0x2ff07ebc006283168, 0x237d569a1ec64e16b, 0x276f193257000c008, 0x30e600044442d0165, 0x2abb0029f7608f032, 0x231d43b42ee0189b1, 0x295c3a4ab510e8fe5,
  0x335d05a8b30ede326, 0x32d38683f6a4e6539, 0x304b80f41a213d0a6, 0x2874833bf61fcd011, 0x296e0a925414ba31c, 0x32c2948c7692cc15c, 0x32f89494702311226, 0x20f216383c45960e8,
  0x205b135ab5548a2c9, 0x32131c0441c16a690, 0x22c556880022224de, 0x2fd98c9cc8c172ace, 0x26b74f24599fbefeb, 0x237e5694e5e4e32a6, 0x2fd783a40065bb183, 0x216b852c165fe0ffd,
  0x3047819439a2ba327, 0x2bc19b4ab521c5002, 0x31ab52a4cb610f1a3, 0x331c92c18e445ce73, 0x32d89093f59faafdc, 0x30dd8eb45b6144fe3, 0x31568b6466230116e, 0x321800c21406dd37d,
  0x286e024213007e216, 0x224732aa308c7839e, 0x29c50e21ab47d4acd, 0x30d15c9a82202b29a, 0x31f5161290e113072, 0x29ca26e8a362a7143, 0x20b21672b5934c4d5, 0x238034809ac0b6539,
  0x200088885882d04de, 0x2ad78252b54172ace, 0x20b84f080009bc2cf, 0x29b126f0e015b05c4, 0x21681931ad936a76f, 0x22cf56b8002222162, 0x23078530df5576fd9, 0x2fdf7f594ac60c52f,
  0x26c38dd47355a4fdb, 0x300181b421e005183, 0x31667ebbfdc4d4a7c, 0x327180fccb61c52a6, 0x31ca9a34a18a6e309, 0x263911739ce356a54, 0x2fd67eabf72639258, 0x316d8513f8e5b1212,
  0x316c8cc46022dd1d6, 0x20184280dba6fb156, 0x204842600fc42d218, 0x265546118f073c86e, 0x21c43568fa959a247, 0x2a0890140565349c5, 0x253517714b45d6b93, 0x309e29c1c50a662e6,
  0x2ad605cab3a1a3148, 0x324d8df4c8e3260b2, 0x22a5592111650b342, 0x20e026b8aae6864d9, 0x24dd14993545202c5, 0x24de56ca6989b6a3c, 0x232635b26d4ede9b1, 0x2164902c4442c4168,
  0x30991c02b6059ead7, 0x317c0592afa258ff9, 0x31939e4448a1810cd, 0x24d5140247d3c7323, 0x24d91324e5667d3ab, 0x24dc4d323e144d324, 0x2e73293c8d44d49f7, 0x226f320099890a9cc,
  0x2fd57ee1910508639, 0x22194e3085d3892a4, 0x30f096c48484369c8, 0x2ada1ba21200350a2, 0x253532f816d560bc0, 0x23810598c98634320, 0x30e68aebf6a4e64df, 0x320d8603fe608f032,
  0x2feb7eb464250d0e2, 0x312c8d19d24e30fdf, 0x2a549969a604cf3c8, 0x331c92c18e445c484, 0x247186eada057f1b1, 0x231d0892e485ce959, 0x232635b2b6d56f136, 0x238137402cc59c8a1,
  0x30688be3f6a4e64df, 82440222] : List Nat).map (expandReplayWord 5)

def c_S3_2 : List Nat := ([
  0x2fe63b9bffe58f083, 0x3134387916261efd8, 0x33467f8407dfaf001, 0x305929b8c0ca72304, 0x2a51299a93e3930a5, 0x25345274c922ba52f, 0x23018c81c5d4131d9, 0x2fd57ee48de46a65e,
  0x32f483a1a444e2fd6, 0x32718684299feeffd, 0x301856d4b4cccc308, 0x231c43a419d6d123d, 0x21524a82974c802be, 0x32918ed25982b896e, 0x265717998e45932c2, 0x33367f1c848c9e2fb,
  0x23a453b8e6e3ad0a2, 0x220e215882a330a6f, 0x26b756e4a0c41e427, 0x238137402cc59c26b, 0x2fdb899bf6a4e64df, 0x205b1ff1a413c8ff3, 0x2a53870ccfe04d1fd, 0x31d829c267609a2cc,
  0x26f04413f59faafdc, 0x20ae7fcc4893688b9, 0x2644069484a19a640, 0x2ae24cf43761452d8, 0x32b23610f952540dc, 0x20b316709ad5ba28f, 0x2fda939937c7026e8, 0x2adb9879add5b9166,
  0x31349381c3c8b0326, 0x28a156f1ca2003276, 0x226a1669904c8a69d, 0x24df3741c18dfc0b3, 0x2fdc7eabf5a09a000, 0x297a9e34eb04de05f, 0x205b1ec89b13448ad, 0x302645b023917c085,
  0x23f93570fbcd203c6, 0x22a15930a663fa6a6, 0x245348b912a67eb1e, 0x20f432b83aa3b090f, 0x30a296c3f8e42464f, 0x2a6f1d229dc7371d6, 0x242710710ac415198, 0x33994692b7e50620f,
  0x200557028d642c000, 0x247e02e9208cd447c, 0x24df3741bf81662cd, 0x2fd680e3f5609a000, 0x319a31c1a30ce0365, 0x31ff91abf8d1f00b8, 0x23c748703d0d22271, 0x24851172c7c8a6ab1,
  0x23fa2402694d4e2a1, 0x25393872b844a0ac7, 0x313789a00027a4381, 0x247d571465095d001, 0x2a34139a6a8001399, 0x269d13600140baae3, 0x26fe05989a859a699, 0x247d57100009bf21f,
  0x23e423fa7711a4adf, 0x2ae092e120d3b66c2, 0x2005572037251266a, 0x22cd34c9a749be26c, 0x200090f9bf816626a, 0x23bc90f016a02eae3, 0x2ae502d09c12f48a8, 0x238137402cc59c539,
  0x226b56ebf6a4e64df, 0x3135805439e01317c, 0x288238b220dfe6fdb, 0x312288626d11726f0, 0x20ae166294dff33c8, 0x30c08669a604ce640, 0x2ade90699101a504d, 0x270e57089b40bc8a1,
  0x2ae657246c4cbca40, 0x20001351a74d3205b, 0x22704bd22a077921e, 0x266b32b94d55ce05a, 0x2fda9398c98634320, 0x22e77efbfae02304b, 0x33b489b2df85e6b92, 0x25375740548638ab7,
  0x26905c38c6864069d, 0x301e8343f6a4e6326, 0x33257efbfae02304b, 0x231c55bc4da4df380, 0x32914b305712dc152, 0x26a717e1abc5e92c2, 0x269d35a816d5d2aa8, 0x28c41e9c87800026a,
  0x200557501b84e097a, 0x31d699898e0cac64e, 0x21ed5378e914ee39b, 0x220e215882a330423, 0x2381575ca0c41e427, 0x2470836ada27a49d7, 0x27307edc68d783369, 0x305a8963fce132163,
  0x33828e48b3e7022c2, 0x210b576282664917c, 0x2b845be2e18c8ab8e, 0x306d0b419016d065e, 0x249c3b29220e92470, 0x276f25a9d9c95c75d, 0x31269a52f74e3d186, 0x29db8bd3fe8e6128d,
  0x29c43a5a730e7f1a3, 0x2aeb1be860e64513e, 0x3004361c6ea39b162, 0x226f4f340da043097, 0x29937fbca96641054, 88106117] : List Nat).map (expandReplayWord 5)

def c_S3 : List Nat := c_S3_0 ++ c_S3_1 ++ c_S3_2

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem seg3 : ∀ a, EntriesSat a c_B3 → EntriesSat a c_B4 :=
  checkSeg_sound c_B3 12 c_S3 c_B4 (by decide +kernel)

def c_S4_0 : List Nat := ([
  0x2fe687404342caaed, 0x301d803bf7dfb0feb, 0x20030b410995dc8dc, 0x30e832729d8844008, 0x3190212882085620a, 0x31568dfc58dfaafd6, 0x32b59294ada67b37d, 0x254153f88514dc20f,
  0x3254929ada457c219, 0x22d732f8e9d0be3a2, 0x22150212df45dcb85, 0x30f05c38c0442e043, 0x23089dacb24c88877, 0x2aed08646c95d8b8f, 0x303581e3fd82c4ffc, 0x2fd780ac049fcaff1,
  0x296c24ea5d0917229, 0x214e8b7c67e1391aa, 0x2b86577a6920b231f, 0x2165576c3a021a641, 0x30f7885aa5e37f163, 0x2fd77f8858a2750f8, 0x2ff680940f1fbcfe8, 0x2fd58c84191fbafe5,
  0x21d78d5197c604fdc, 0x2987806c2960b237d, 0x2ffe8c5c33a2ba690, 0x2b614f6bf60c882de, 0x2fe396c4848c722c9, 0x200531c2bc13050a2, 0x301c7eac6421d010d, 0x2aed7f1c668ce0365,
  0x310b54bc6fe2c6165, 0x30640b144ea1f10f7, 0x22e71be9b361bafd6, 0x29a94c149aa01ab92, 0x2639578cb0d31f027, 0x31630b2abb61d010d, 0x30f887bc42d52f1bf, 0x2fe08033fd02c513a,
  0x322523d2d80593064, 0x237e8459f9535330a, 0x302480140a20431e6, 0x30171e3c18d56022e, 0x30e80868dfd350af2, 0x2a978dfc58c2caaed, 0x216289d43e21ef10b, 0x2ff48013f82043006,
  0x29ac3a8c09a0c7028, 0x2fdd843c0d0d281cc, 0x2af031cabc63cd004, 0x2fd58c83f5dfe2005, 0x298786d40913b498f, 0x29770b23f7e0a831a, 0x23013358b9e38b0a7, 0x23de55e88f239665e,
  0x28a902d09c12f48ac, 0x23f655c0f0114a08c, 0x321231e0936638ab4, 0x210d1bf99115e68f7, 0x31bf8b185955db0e8, 0x313a87c43de216a97, 0x30027f0408600c162, 0x2af2813418e050ff4,
  0x30204a8c319fe507e, 0x30278a6c0b9fbcfe8, 0x309781dc2ddff1033, 0x2ff631cabc6008fdd, 0x2b6d16f3f56320fe5, 0x32dc899c5d84d4a27, 0x295952ecde252f220, 0x264152fc710010a56,
  0x30e80868dfd5e82be, 0x2aed002abc0c72af1, 0x310b54bc6fe2c6165, 0x2fe80b144ea1f10f7, 0x2fdd7fa3f95fecfde, 0x30048f34641fc1006, 0x3026831c00a051021, 0x29518633fca0fcaf2,
  0x3033813c53605d020, 0x265f55719115e6ff8, 0x2aef56b895970e301, 0x2b6915f2318806641, 0x26a653248a44d6093, 0x215d4df073c63ca5d, 0x31e8393cd362b2966, 0x298854bc6fe2c70e8,
  0x30c80b2abb6187064, 0x2af431cabc5fdb0d2, 0x2af60c7c77c6f908e, 0x31e88740df4ce2163, 0x2fe87fb46fe2c705c, 0x2ffe7ef3f9634b1df, 0x2fd8808419d6c02c9, 0x2af709d0c794bb104,
  0x305c8f443a02d037d, 0x2af687b4189fb9190, 0x29bf8b94d922f4ffa, 0x31bc927c2fc00a7dd, 0x2b87180c68259700c, 0x27288009d9c95d102, 0x21624e7a6d4700af8, 0x300d7edbf6657037c,
  0x2a767fc400a00912f, 0x3213001a73c84aaf9, 0x237d57bbf6dfb30e8, 0x2a650fec58e0b91e8, 0x32543228e1d4ea205, 0x336f5be8bb96da2de, 0x30479a540c8eba49c, 0x31581c02be138874b,
  0x22f17fcc039fe7099, 0x2a049c1472459f381, 0x21625c3273d36aafa, 0x2fdb7ecc1b42d037c, 0x300e7f9c264700af8, 0x31c9167ce0460aff9, 0x20035c32bed409382, 0x2fe38c843a2426008,
  0x305c8f40df55eefd9, 0x3194257458dfaafd6, 0x2afa212abe539d2a7, 0x22de8373f7a1889b5, 0x33a69d543ca6a0644, 0x220993bca1c43602e, 0x264e5770864a82a77, 0x2afc020a1787410f0,
  0x237c0b12db136a9cf, 0x2af87edbf660da168, 0x2ff98073fce132380, 0x33828e48b3e7022e1, 0x231a1901dbd5faa04, 0x30e83af002000665f, 0x31ef99bc5a673d2f2, 0x2fd682e47a1fc7190,
  0x30d085346fe2c6fd5, 0x2641345cb4cccc308, 0x263948c2a1875d39d, 0x315681bcbcc42e04e, 0x203a53b082a56324a, 0x2b7e1799958732866, 0x23230a98c742a53b4, 0x29b54ebada15fc9a4,
  0x2af77edbf661d1213, 0x24708b1c1723d037d, 0x300d8c30e055d6749, 0x2ff880140a234712f, 0x2aff53e09ad581087, 0x30e890999113ae380, 0x2af78b1bf660b91e8, 0x30329b7adb45bc37d,
  0x30db7f7c27d5f9047, 0x312f806bf6c637294, 0x226b5603fe2005028, 0x30e2136ab0dfef036, 0x200458008f0908a36, 0x304b7ecc3a2426008, 0x31e81beabddfb7011, 0x300c8b1bf7232105c,
  0x31cb32f0c0570cafb, 0x30478194dbd6da2de, 0x329486dbfbe13eafc, 0x328d3b7abf464322a, 0x2ff384c8e015ff322, 0x22cf9c08b860b4ff9, 0x2a0999245f27051c9, 0x23813741c5ca70b01,
  0x31e87f9bf6e1d0165, 0x33828e4c7322c705c, 0x2381581282664917c, 0x30e80b1059400a9d7, 0x2ff384cbf5a320fdb, 0x2b6116614e160305a, 0x22e731c8b257262e9, 0x205b31c2c0cd1866b,
  0x33310029b0a51826a, 0x23e3571090e1bb1b0, 0x208513628d642c8d3, 0x2acf1f722d811c8be, 0x225232b892d58e3f8, 0x20054ebac115d464f, 0x2fd87f33f661d1213, 0x237d57bbf6e015009,
  0x31637eb46420b91e8, 0x26918e6c5896051bf, 0x2ac083c41bdff1028, 0x2638581bfde06c26b, 0x269d562c4116c02c9, 0x231a18f254160aac4, 0x30688740594844005, 0x2fdf7f5c04609701e,
  0x31637eb46420b91e8, 0x24964c1237205d1bf, 0x31ff8cc99ac5ceb93, 0x31f25bb0bee44f1d7, 0x23210af47cd2ce4a8, 0x33b419126916fc2f3, 0x30e8909802160c153, 0x2fd87f3407a0d0fd9,
  0x31637eb46420b91e8, 0x2b040022c01fc71bf, 0x216e8683ff60e89d7, 0x211d4a82c165a631b, 0x29a48ed0c8c23c321, 0x29660ae18e459231c, 0x22fb32bab9e5850dd, 0x26381092c1d5d464f,
  0x33350042c1a1d1213, 0x31909774cd043601e, 0x2b6915f19054befd5, 0x2af77edc02a012fd9, 0x2a6c8b1c1723d037d, 0x202b5c78c22562667, 0x276f25aa1b808e855, 0x328d32f8eb0c8838b,
  0x27672574c8970e301, 0x31264daabf8702aeb, 0x313e34e86c625f00d, 0x2ac083c41bdff1028, 0x24854c9c0da00826b, 0x2b0851989b146cff7, 0x200858343a2426638, 0x305c8f43f7dfd6fd9,
  0x2a5f8dfc58dfab190, 0x2212583ada457c641, 0x203943d80bd0a802a, 0x266a1c91914718867, 0x22e75b68b78cac39c, 0x304e81944da6deb92, 0x29d757f0c695cf047, 0x276f25a41d12fe16e,
  0x29504da0dfd61272a, 0x31e880dbf6e1d0165, 0x21b17fc40922c705c, 0x2b0a82dab1206c69d, 0x2fe67ecc3a242665e, 0x263858441723d0fd8, 0x2af77edc4116c02c9, 0x24ae5c38c062c637d,
  0x29b557d273a54f194, 0x30999b60e0211cb09, 0x31c9167ce05172ff3, 0x2b0b07b4396649382, 0x319082e47a21d1213, 0x20085833f66038fd5, 0x237931c2c2243b298, 0x31808b72d80592849,
  0x286f1d6472ccbcb0a, 0x204f10c4ab80953b2, 0x2b8f184199c766876, 0x2aff9914a34ede4b5, 0x2539166416a132380, 0x31e8874058d618b01, 0x2fe87fb46fe2c705c, 0x30677ebbf79fcaff1,
  0x287282cc271fe1010, 0x310f8a5c7517beb0d, 0x326188f44721fd0ee, 0x21dd7eba73ceb7123, 0x26b70ed0df8e26383, 0x237f5870d6cb1c5d0, 0x26c90bec52e45f1d4, 0x305b4d44c74d1419e,
  0x31e88b1c6fc001043, 0x2168585858d61905c, 0x29f0930c48e3c114b, 0x30ee87f447223c538, 0x28d08bd8dfd61d10f, 0x26c8085ac4032a741, 0x300f8d5a8e63a868a, 0x32ce9a04c9a55021d,
  0x3261891c3ba29722f, 0x2b0e887c47a2390fe, 0x31e039d068a2f637f, 0x24764c112525ad2a0, 0x231b0a12528900950, 0x211d18f847063a143, 0x23270970c8c23c321, 0x211f335051c6489a4,
  0x28491bca1ec726638, 0x2270139197d6226f1, 0x26b634c084842826e, 0x308d000016c90a009, 0x2ad612ba1bc758fd5, 0x28c7200086c0953b2, 0x20181368250430005, 0x26401b789a9344851,
  0x23be55c089d150057, 0x31d402d9b21090b12, 0x31b25884c86449268, 0x327e97426248d410c, 0x3123877452e6d52e9, 0x310f88f44721fd261, 0x274d0da45ec6feb0e, 0x32a83b39ca57beb0d,
  0x23254674b3a681326, 0x21e24eb9d7c64ca1c, 0x26bf0b9a5fc96c76f, 0x22e15b69244a709f0, 0x269d0a025749206f5, 0x248a3b286a939a740, 0x29b13991c345b4b85, 0x21184ac91c8e92189,
  0x26f11612da48e6699, 0x24b135b85b12ee4b0, 0x27214b59c3c60ab87, 0x31e010ec03e356a39, 0x26f18c045ba5ad2a0, 0x2ae312119ac72687a, 0x24994c18524d863e2, 0x22cc374a87a690b92,
  0x2690090a5408f6b61, 0x33ac137817d1403c3, 0x286e1d5997d6233c6, 0x26441c5a154d9d337, 0x20704568f6d57823d, 0x28a84fe89b134426b, 0x240855c8ef919c09b, 0x266712d990444eadf,
  0x201943b0ec90a036f, 0x26c8589ca0809c21b, 0x314b9b54c863a805b, 0x311c87f49862470ee, 0x317b1bfac3a21f11e, 0x273a0d148bce9a1b4, 0x27295efac365411e0, 0x25384f848924d0767,
  0x334099312114732a8, 0x246a08646c96212ce, 0x23254671c852d6989, 0x232650e49fa5d32e8, 0x24d9518a52c25d118, 0x2b123710b4d6b4485, 0x2ab111698e46f2848, 0x247b4a88484d223c4,
  0x22cc4ef9ba0598b60, 0x2a0058489c25db053, 0x2b138ea016c64eb14, 0x30ee8a5c8be6426c8, 0x311e88e43fa4c3123, 0x21a28bd8dfd61d10f, 0x294b09748924d073a, 0x246a085920131010e,
  0x336a8ea0c9962b091, 0x30fe930c48e1dd14b, 0x237f587443e23d11c, 0x21a29179d3436917b, 0x2b0d96b4a823c073a, 0x32249341d9ce52bdf, 0x2632466b9ce34ea1d, 0x30914670021080fd5,
  0x295023b260892810a, 0x239331c047ccd4147, 0x2b16378a1246f287b, 0x322f1932c563a82cd, 0x30fe930c48e1dd14b, 0x237f587443e23d11c, 0x32249341ce834517b, 0x26c84d381720b6b14,
  0x2480085424621610e, 0x2aaa51f9a2825c94a, 0x2e738d5a8f8c64a23, 0x246929c27c0010840, 0x2b5a2409c84576b99, 0x24779504780dc42d3, 0x249596b1ba0598b60, 0x20b92e9c14a690b92,
  0x22635a0a77a0ad053, 0x322f8f0452c000fd4, 0x326829c27c24c3123, 0x30fe88e44786feb0e, 0x317b96b489221f0ee, 0x232658a9ce83452a0, 0x26c84d381720b6b14, 0x2495085424621610e,
  0x2b6023ba608928b92, 0x33485cc91a56b4481, 0x22d33740b30d84149, 0x22cd58b1c845766e2, 0x2423495910c1709df, 0x20de8cf46763e28f9, 0x2b184d1c1621c22cf, 0x238092c842c64e69d,
  0x29a90c8c035fa9361, 0x21647fd263d3b61bc, 0x29cf57c49013681b1, 0x338339449da003270, 0x2fd49b08e024b210b, 0x29db0de26a432300d, 0x269d58c0591ff498f, 0x30e6862257427f2ba,
  0x237f4958b3d63471f, 0x20dd0b4bfa57300b9, 0x2ffc3a3276837a6c2, 0x313d9e21de21d3230, 0x27f24c411b064898d, 0x27201c0ac6c216671, 0x29e10bf4c640006e9, 0x26e9390058d63872b,
  0x316258dc3b5fa900b, 0x302c8a494e13fc37e, 0x2fdd8033f82077034, 0x3097843c0ae08cff4, 0x2ffd8144012043002, 0x246c81344f60c73c4, 0x298f348c305448988, 0x298482a4e0254a9da,
  0x2a2b31ca8461b431d, 0x301d846ccd5fbe484, 0x30940028dd043a01f, 0x301c193852a13104e, 0x30f194c19054bf031, 0x23c0192842d572226, 0x298b88c0c693488a8, 0x216e9e189c40b46e3,
  0x2a3282b1c3953897f, 0x20c29162af13f48f3, 0x29304f0427a4b02cd, 0x31d5059a7d4cbeaae, 0x23800b1444563a9a0, 0x2fe67ecbf52016b61, 0x30ed81040ba208fd8, 0x30367fc3f6e01b12f,
  0x2ac534e2b12706ff7, 0x316687126d036226a, 0x3271943273d5f12a6, 0x2ffd7ebc1d20032dd, 0x336943a457614aff0, 0x2a54996c21e346bc1, 0x26391174236638484, 0x272058f1430438a5f,
  0x25359c23fa61be6e9, 0x2b1b8a314e13fd0ed, 0x21647fd2c706fd162, 0x30098053f6dfcd12f, 0x306f7fc043529cfd8, 0x2ff788240da0b9078, 0x2e738d3ac755d03b5, 0x2a5f80e4cd5fab1c3,
  0x221b00f4cd25dc641, 0x24851101d24f71298, 0x31a395209a9585186, 0x202a938c21e1e1166, 0x2a543228e3272e854, 0x30e695d257427a69d, 0x23800b12c7ce3f0c4, 0x33847f4c37cdd237f,
  0x2fe6897bf661da535, 0x294e7ec4026014fdb, 0x306f7fc14e13de10d, 0x310481b451a0b9078, 0x31c3816bfdc648b1d, 0x301c99abf555d03b5, 0x201e99a4bb8c82a5f, 0x22203a49ee253021b,
  0x32a41352b0a30c485, 0x3271843c3c22cd1a3, 0x26451c64e5d0a802a, 0x32ba4ae84f4d3aa54, 0x23255901c7e1890e6, 0x2670085c0b6016989, 0x2b2133da2046d2fd5, 0x300b1bf858c438690,
  0x2ff4810c01a004fe0, 0x30047eec09a0c7028, 0x32a5843c0d212f03b, 0x2a2b31ca846403054, 0x2ab911319054be484, 0x33c313881691503c0, 0x209c55e27e84dca16, 0x28551c64de24b08cf,
  0x2b22536084c055379, 0x237f0b18c916c2691, 0x2fde7f43f5dfe2000, 0x30ce7f2bfda02503c, 0x2b2338d3ff8e809ed, 0x2fe08058dfc2c6690, 0x30287fa408600d002, 0x303b8023f7604d063,
  0x3054952c21e069097, 0x201f31ca844438b21, 0x237f1c02c906f0849, 0x2b1f0001b24dd2009, 0x26905919de21d3230, 0x2327086a539ffd0ce, 0x2988233c9ca0b8591, 0x2b255910c95641146,
  0x26e91bf8e04d22324, 0x2fd87ff4362632000, 0x30357ebbfc5ffb046, 0x301281e3f79fd1015, 0x2a8e815c0b1fcaff6, 0x309382e2d8564410d, 0x237f593240864ca17, 0x25358f49b240126e9,
  0x2b238164c64700b24, 0x276e1922c96056690, 0x25333b814c4ede52f, 0x29a198884351b11ce, 0x26e91c09a4464ab27, 0x302b8164c6608700b, 0x27702989dbca5e76e, 0x3311086a36239c533,
  0x26e91c09a456509a1, 0x2fd87ff436263300b, 0x30357ebbfc5ffb046, 0x301281e3f79fd1015, 0x2b27815c0b1fcaff6, 0x2b614f6843551c325, 0x2902193285e12705c, 0x205d45018e090ab29,
  0x300b34e9a64d7e26a, 0x264152f887403f335, 0x205a4540f01572226, 0x2a16456a5ea786271, 0x28cf04e2af07bc26e, 0x337942a8e326f1258, 0x232459529b042602a, 0x27659a71d9cede690,
  0x3091547402c702749, 0x3173808440e0ce10a, 0x287282cc2721a0ff0, 0x213534c045e400326, 0x32a594ac6264506b4, 0x2ae223fa7720c7054, 0x2639508c80604c47d, 0x2a29242aca49069db,
  0x24804d289c5454273, 0x208156689184dc9a2, 0x269d1352cac7d88bd, 0x22ce29bc554d324dc, 0x2fdd000434cd2010d, 0x301a87cbfe5fc100e, 0x205b5731b094f9193, 0x3027900c9aa04d26f,
  0x319e844c1c9fe7033, 0x29f726f8a3e2a7143, 0x2b2c4fb0b1559a2c3, 0x25378aa9a649b869d, 0x30d334819c021a2ce, 0x28a09972cac0006c9, 0x30e25740ed5fef2f4, 0x2b2d52a4a1890a220,
  0x26b724209a8d7e05b, 0x28ce2034cb4000699, 0x222524088915bc407, 0x247f12c89bc138483, 0x29a9136280c8f89a5, 0x25359c23fa61bf164, 0x308e5931c8163d0ed, 0x302c86c4c662bc380,
  0x30357f43f82078ff6, 0x302b7ff4119fe2fdd, 0x30157ef3fe6024fe5, 0x2b287ec3ff5faf00e, 0x276e739c69d654691, 0x327e7eabf7239c52f, 0x313d818c07270b311, 0x253944a44561e321d,
  0x2536523c73270d007, 0x333505ca92e6d71c3, 0x32ee8c9c4e0c82a5f, 0x33d19a9086c03d334, 0x26981600b353251c4, 0x24dd13c4b3e0350f9, 0x31765b68b7cd3ab2c, 0x265f55721547190a4,
  0x266753646a042602a, 0x20304bf85c638b2b1, 0x266a1c948b264a87b, 0x26be184c15090a993, 0x2ff3819c09e2eb1a6, 0x31538a1c67a113072, 0x2ac790081720b6b2d, 0x22c34fb937c51e6c2,
  0x2324597a7d858aacd, 0x26b71c0cf48dea538, 0x20003649ba0d2069c, 0x33828e4bfcdfb71cc, 0x29e226f8a1a6490c0, 0x300b3481b0c6feb30, 0x29da0de858d646fd4, 0x337c29c4e1ce8cfd9,
  0x31cc821cc786fc381, 0x2feb808c12e03d068, 0x290a8af3fcdfb6fdf, 0x2a509c11379492325, 0x252f52894cd49e531, 0x331e3480b3d664a4e, 0x242247c82e41709e1, 0x270f38b9bd49bcb33,
  0x2abd991cc7859d3a8, 0x22c21662cd14080b2, 0x331e1674ea0e1e6f5, 0x33cb80d0b113210f9, 0x216593594e566a41e, 0x2ff37edc02cdd02ce, 0x270e570c5f2417171, 0x2ff938b220d3688b9,
  0x2fdc8268b3166910c, 0x299294c40c6038fd5, 0x24684f085fa292721, 0x22cd59b43a4e5a779, 0x299d8293f68170538, 0x29d829b29320a6324, 0x33a81661bd4e1eb37, 0x22c259a43e663c2ce,
  0x26f559c107a3b301a, 0x26900b2c9ac64a4df, 0x2b327eac0b60166e8, 0x317c95094e566a2cf, 0x2feb7f9bf6c59ab36, 0x300189a1c3d66efdf, 0x3325861407dfe0fd7, 0x20475970aa90de3ac,
  0x245b10d812a764215, 0x31f0860433416504a, 0x313692e49be70120d, 0x2392161290e2ef289, 0x22130179c5d41287a, 0x204f83a086000b237, 0x30d03338ecdffa876, 0x326b192937d672171,
  0x302d8059ba0d20165, 0x321d9c2c73a038fd5, 0x32a129cacd459eb32, 0x30e78048b3566d17c, 0x2b387f9bf6e26b00a, 0x306e7ef43124ce6f5, 0x237f0d8c2925b7010, 0x243832faab9628287,
  0x243693b40fa3500b5, 0x313e161833624c905, 0x325c9c01ad94ef36c, 0x29160738b11487289, 0x2453593912921c0f0, 0x26a71509abc532b1f, 0x265e3878b09674aa8, 0x23819d40b302c44de,
  0x24d9152acb94f131e, 0x2a7b05aa9e49ba2a7, 0x26e832f1c3d677057, 0x33499d40b302c44de, 0x241e851c764584b3a, 0x29b459e415c8ae0b5, 0x232529b80102c44de, 0x302d98f05964d7155,
  0x306e7ef4311fe6fdb, 0x237f0d8c2925b7010, 0x312693b46a0cbeaae, 0x232559eacee6d913e, 0x200086f9a402cb26b, 0x2b358be0b3d665164, 0x2ff37ed8b3566c539, 0x24677eaca8639d02d,
  0x321d892c07270a779, 0x24df59cc12657d170, 0x270f59b9bd20a0b3c, 0x301f7f83f5e003134, 0x20b24fcc72e64b0c2, 0x228426e29ee181327, 0x276f5c3a5709bcb3e, 0x337c29c0c90586162,
  0x33847f49b24d202ce, 0x3346823c0ca1cc535, 0x29e282614bc60f0a6, 0x2537181a6c55b26b7, 0x231c43a42bdfcb0bb, 0x326b59fa438a662bd, 0x25358f4c37cd20165, 0x2fdb7efbfae02304b,
  0x2ff38be0b3d665164, 0x22cd59b4130a72b35, 0x30a39924e0864ab3d, 0x313491bc440e2ea09, 0x2ffd800c1d02c675c, 0x301f7f8429a1a0fd7, 0x30a52978c1c63616e, 0x3047819439a2bb346,
  0x2a4f26f2cfa180ff9, 0x2ae890694d949c533, 0x31fa8b294dd368b40, 0x22df7ef1a743630c4, 0x216229bad0491cb6d, 0x300d7ea4d866f8380, 0x2bde84fabe1368b40, 0x2b87181bf5cd6e1da,
  0x23264bba5756844ae, 0x31a7439416614b00b, 0x2fd5852430a39ce73, 0x2b431b2c072363385, 0x237f02d9a752b8325, 0x3286871410e016165, 0x2fdb837c02a0f1009, 0x31ce816c10a0faff8,
  0x223c9c2bf54c8a13e, 0x2ac234ca952062485, 0x26394f64cf21e226a, 0x2483320a97e177386, 0x24845a21ee1fca10d, 0x31651931a752b8324, 0x30367fc3f6e5ee165, 0x223a24188ee1c4ff7,
  0x300a83c402650c47f, 0x226a5611a654a906f, 0x22379534cf09009a5, 0x26b51ea4b76176ad5, 0x2ffd4e6869a0e8fe5, 0x21328090c710e925d, 0x2ae9242ad1490e975, 0x2fd5338088211b00b,
  0x337c5a319ed102369, 0x30090b4bfa61be690, 0x316259fc3b5fb700a, 0x303683c41bdff037e, 0x2b455740ed5fef383, 0x26b74f209a9584485, 0x2b427f83f5e003183, 0x3002823c0ca1cc95d,
  0x23245a3ad1064ab43, 0x33847f4c37cd20165, 0x31b25a33f7dfd6535, 0x3094827426203a10c, 0x3020817401dfb0fe6, 0x3011825c3aa03d068, 0x2b5b242410a0fb12b, 0x3064876c59214f15b,
  0x300d193269223103d, 0x3299882c2cdfaafdc, 0x303180e1634f011dc, 0x30363718b523110d1, 0x2b455740ed5fef298, 0x29ec95309a9584485, 0x30744bf85ca5ba639, 0x2a80886427a458ffd,
  0x30538290b3137a4dd, 0x2ab65a0098ce42992, 0x21655a441288200b3, 0x304283e80021be690, 0x294b2418432364b46, 0x2633096b9ce34eb47, 0x2b4933ea108700fd5, 0x307b109085090826b,
  0x22174e2086538cfd5, 0x2fe986fc7aa55c9c8, 0x22cf59943b62c8169, 0x2bf09864d89ff8b48, 0x30357f43f82078ff6, 0x237f591c119fe2fdd, 0x30157ef4049fcb02b, 0x232459540bdffafd7,
  0x302d8073fe609317c, 0x3385988bf55fb91ce, 0x336b9c343c627b031, 0x2b37166a64a7a3138, 0x30da29ca63a2ae71a, 0x338880ec29dfbf2a1, 0x2ff743d0e4a06d177, 0x23b510a80c042602f,
  0x226b5a4921568aae8, 0x29c710ba7144d8a36, 0x21635a5cab9392219, 0x30df1929ad0c80983, 0x2fd5816bf50a6b1e9, 0x33858e74e1a1e3031, 0x2ff680a43b62c8fdc, 0x21a67f2bf75fc103b,
  0x336b8178430f7037f, 0x31388073fe6093175, 0x2a3b7f9c0ce7a3027, 0x2b37166a64859f10d, 0x30df19292100b6b4c, 0x30317eac0b42d2fe9, 0x2fdc9c2c73a70d0f1, 0x2ab01e243b62c91ea,
  0x222c24088ac8fe22a, 0x2ad511b11f134a483, 0x2ae235a8f504da9a9, 0x26394f64a9226626a, 0x2a5f1092d24d6e3fe, 0x287b017a150054641, 0x213d3350e48c8a38c, 0x21647fd2d2e34c95d,
  0x2fdb83ec5c4700810, 0x3091241bfce08520b, 0x31258731de48ce10a, 0x2ff9824c11e57d032, 0x22cd4c90b3e21aa3b, 0x32a1387acdca72b35, 0x24ae800ae1c607134, 0x210b29b91f569b194,
  0x300b19292100ba75e, 0x226d4d4ab3849102d, 0x22f41352b88d5c3f0, 0x22125a4ced2548b7e, 0x239c43380e4cae154, 0x30df19292102cab4e, 0x205c82dad302d2fe9, 0x3386878c0c5fab02d,
  0x301b876c5923d51ce, 0x304b7f5bf6e0fafe6, 0x2fdf8213f606fe192, 0x2ff3086920e05f011, 0x32be5f8c8288cf05c, 0x2b35167c435477049, 0x31045b00b2e542539, 0x201e99a4bba66b1c3,
  0x2ae251b91f569a21b, 0x317789b49bcd843e5, 0x203010980bd0f4392, 0x332e3612d3c00a215, 0x247c51bcbfa16f3c1, 0x25375a826a44d8adf, 0x26704214ef93446c3, 0x2fe07eecc78d22006,
  0x22cc937ad80597014, 0x31cc9351d008f4539, 0x30332c88c9a04f112, 0x3049905bfcc7009bf, 0x22cc59bc5f201cff9, 0x26c329cae4d6a2992, 0x326a9a43f526c33be, 0x21bd1c086fe067027,
  0x29cf1350dfd6a508e, 0x205d4d8a73536a9c5, 0x3004810c00a12f3c1, 0x24841352d4d457087, 0x2fd429ac7a61be325, 0x2fd58168589ff8b4e, 0x272c8e74e1a1e3031] : List Nat).map (expandReplayWord 5)

def c_S4_1 : List Nat := ([
  0x336b89ecc44ef10e9, 0x2b98236268ce73138, 0x303481dbf8200cfdd, 0x2fdc9c281720b6b4c, 0x276e2989dbca66770, 0x252b3b614b4eda52f, 0x26c25a7c3b62c91ea, 0x22ba29c1c50a6eb50,
  0x2a3b868ae4d6a2720, 0x23808472d4859f10d, 0x22cd4c94039ff320b, 0x23252420e056a8b37, 0x2ffc5a705a5fd30df, 0x3311815c0b239c162, 0x32a41352d4e05b13d, 0x239243d80bc424b49,
  0x3033813c5d634c66a, 0x336b9c343c6062fd5, 0x2fe07eea68ce73138, 0x320b8b23f7270b014, 0x2a3b7f9c039ff3049, 0x2b37166a64859f10d, 0x2fe986f8c94908b55, 0x2b4c876c0b639c169,
  0x32307fe2d380b905b, 0x2b5389ecc44ef10e9, 0x202f1092d2654826a, 0x266a1c9219c07287b, 0x296e0aa4698cac39c, 0x27248139d78943175, 0x2b544e39d36066bd6, 0x30b7837bfe06fd162,
  0x224823e28dd59e3f0, 0x29884a59a2c700b56, 0x3389806bf526c2691, 0x2bb339cc0b134419f, 0x3091241cc4608502b, 0x30df192858ce34b57, 0x31ce8f50df62b8fe9, 0x3386878c0c5fab02d,
  0x2ae91104e14908b55, 0x302c1c02d58d1496e, 0x31389b5c4f662302b, 0x2ff97f04039fbb3d1, 0x22ce5224592093014, 0x23250b1ad6221aa3b, 0x31ea1bec571fd30df, 0x30f1818bf5605b1ce,
  0x22209c292116ab386, 0x23805ab1a292dcae9, 0x303481640522c8fdc, 0x30497fa3f7600cfe0, 0x300e8ac3fe625902b, 0x31389b5c4f662305a, 0x298e8ab9c696af3d1, 0x319305ca92c59f381,
  0x301a87cc43059a992, 0x311682c4b3e151025, 0x290151793744f130e, 0x226526c8991620418, 0x22ca4fb135934c4db, 0x21697f4c37e5be9b0, 0x31ce816c3b62c91ea, 0x3386878c0c670afd5,
  0x296e5748880908b55, 0x30c10c98e016ac68a, 0x307d0b23fe96b037f, 0x3091241bfce084fdb, 0x2b5b2411de48ce10a, 0x2b3195f14dc5a5125, 0x2a3b1672cd6092538, 0x30df93602e16b510d,
  0x3011825c39e012000, 0x2fdb7efbfae26b00a, 0x2a8e96fbf61fccff3, 0x21938b247a8215091, 0x253959ac1586ff0c1, 0x22cb9c14e1e39304c, 0x30a38ecc412648b60, 0x32358174080e2ea09,
  0x307489a4c3a46f110, 0x300135b2ae44d49f7, 0x30a67ebcb72266ffd, 0x23097f8016c7fd0d0, 0x3378852c09a5a66be, 0x298255bca5c6449a4, 0x22544b7054c8fe259, 0x3388948ae4c92c481,
  0x2acf1f842dcd5e2f4, 0x29a523e8920906241, 0x2b5b4e6137147a484, 0x2a8e96f80021bf26c, 0x2ff37edc590215091, 0x2a3b1672420170b5a, 0x29e10bf14e12e4721, 0x320a2342fc0e5b149,
  0x2fe986f8e04e34b5c, 0x210a848aa3a5be169, 0x2fe80b13ff16b7164, 0x2ff07ebbfc6020fde, 0x2b6116642cc64cb42, 0x2fdd82d3fd0e82477, 0x304980a3fe5fc100e, 0x2b33167c4354771ea,
  0x20b55080b3166e4de, 0x29302063f5607d04d, 0x2b5d1b499c014901c, 0x274038d9b081704df, 0x2a109a78c902c6539, 0x243d81f2cec51c0b5, 0x24d25841361674b5e, 0x2a3a8a9c7d6016691,
  0x266b146b9cca4e4dc, 0x287a1c93f54c7226f, 0x2215018084c05f335, 0x2b5f957007a6692ee, 0x28f85842cedce44dd, 0x26f502e9b0a5d80b5, 0x228c85bbf560166f1, 0x248512198e44de66a,
  0x22661352d3cc82a5f, 0x2b494801062548b11, 0x2a2642a00aa72a212, 0x29054f1991471891e, 0x24dc5b010e562a284, 0x24de05aa3e09a84d8, 0x26f137a9c141702c2, 0x319382b4c8e0b0000,
  0x22655881061202a2f, 0x24d64d30b293ec4db, 0x28f858413616c29b0, 0x26c205c0b089bc0b5, 0x26913789bd4e0a05d, 0x319382b4c8e22d00b, 0x252726e2d81674b5e, 0x238105c2d896bee73,
  0x2a8e96f85a5fd30df, 0x21627fe2d6c215091, 0x2fd77f8c041fbcfe8, 0x2b5c8598c99684ff0, 0x3200882a60d18671a, 0x303594ac341ffb046, 0x3026831c8a22e7015, 0x274123bad84599164,
  0x30068073f760b4ff4, 0x312c81a3fe5fc1158, 0x24df5aec4320ad1ea, 0x30a8812c06a1f3323, 0x29b15928a489b0b61, 0x29142230b2535c2cb, 0x23815b1838458ca45, 0x2b5b8b205a5fd30df,
  0x2b6239044926c4ffc, 0x29312098b392100b8, 0x253635b82e56c80a7, 0x30438368e002c652c, 0x302c7f2bfd9faeff1, 0x2468085424531b02b, 0x253115e407e15eb98, 0x22ba98214e125d1ca,
  0x2b655258b3c1fc720, 0x20b526c2400dea10b, 0x31640b4bfa61be539, 0x30ed870c09622d0a8, 0x300d9c48e056c71ea, 0x2a1096fbf61ffd0ce, 0x32218c52d856444df, 0x303505cad92008fdd,
  0x3202857bf95fed015, 0x2b6058810622910b9, 0x2e7329399004cc4dc, 0x2b6652fbf54c7226f, 0x2fe986f94e4e1e91e, 0x30ed1c0ad8e5be169, 0x2b6159140367131ea, 0x2b648023f7644318a,
  0x2ff48013f8059f10d, 0x3026831c08600d028, 0x24578b23f61ffd0ce, 0x302526fa840169057, 0x22c851343866471c8, 0x20d048082b09b22a5, 0x271a53ca4381e4904, 0x312837f1150de8437,
  0x210c8d92d956ec2fe, 0x24aa361ad4607b1e6, 0x224394b42ddfaa756, 0x307843d0e4a4b666b, 0x2a6410a80c042602f, 0x32dc899ab1c7f426a, 0x23a59bc4a5cc9e252, 0x221b022cde640885e,
  0x33b243b8ecd0de3ac, 0x24d858aad9e43004f, 0x33ab9a793496104dc, 0x210d3532da147533e, 0x30ed96f85a5fd30df, 0x300d9c48e056c71ea, 0x30287fa4009fc11e6, 0x30ce813418e043006,
  0x2fe8817401dfb0ffe, 0x314d8100c9d2defde, 0x224385bbfe2067027, 0x221501821e872466b, 0x2fdd7eac0f442602f, 0x2ac71fd09a94c9004, 0x3297327894a5b9133, 0x3379902217874b378,
  0x23b34378eb0436045, 0x2b6990c013e764877, 0x30df39094e4e1e10d, 0x32df48f2d982d2fe9, 0x33898f543b4702b63, 0x32218c52d8564500d, 0x22cf886ad92008fdd, 0x2fe87ec3ffa19d193,
  0x31e6193a5be2c8fde, 0x3020574ad1607b007, 0x268a4b74c99faafdc, 0x2739878a68833f031, 0x22d45ad9210e771dd, 0x29054f18b353246e3, 0x31594df073cd4cb68, 0x215e8e043aa4cb01e,
  0x30f983ac62d2bb312, 0x335f9a24b3e15101a, 0x2b6726c8a789ba278, 0x200633818ccdc4b6a, 0x291f3789bd4e0a842, 0x274005c1c84a7270f, 0x312198f1a44648163, 0x29e3166a64a327056,
  0x24df508406a1f2905, 0x31169afcb3e151025, 0x2a2f26c2d9c9ba278, 0x2b6b20c2c444c8901, 0x2539387842cdc60b5, 0x31ea1bec571fd30df, 0x2ffd8234e24702b63, 0x30107ef3fa213d0a6,
  0x23265a13fc1faeff1, 0x306e8a4480a02b035, 0x30b9857bf95fed075, 0x300d96fc48523cb66, 0x2fdd910c6296c2b22, 0x2fe0167c4356c9004, 0x302180340a1fe9002, 0x2fd87ff433a04d063,
  0x30a8812937d421164, 0x28f34c51c69667323, 0x24d913aac09461128, 0x214a4ed06f4d84b61, 0x2b6c84a925a1b4982, 0x30df39094e4e1e21c, 0x2b638f50df62b8fe9, 0x2b6980ac0d6712381,
  0x2fe88a44808215091, 0x2fe57fb41d60dcfde, 0x32df48f2d9a1730af, 0x32218c52d8564500d, 0x22cf886ad92008fdd, 0x250a8b23f61ffd0ce, 0x32987ee40c6038e73, 0x304a5b59b896d50f1,
  0x22cc50224c08180b2, 0x272129c9c3d6da0a4, 0x2b6396f85a5fd30df, 0x300d9c4c7aa1da381, 0x2fdd910c6296c2b22, 0x3193167c4356c9004, 0x301581abf61ffd0ce, 0x31647f2bfd9fbcfe8,
  0x30915b4c48523cb66, 0x30b990141ba15e10a, 0x250c10e2db2291075, 0x29054f1cbf2288e72, 0x302526fa8420350f9, 0x24d85b3c45a6bf0a8, 0x24185888991202a2f, 0x2fe986f9c84a72b6e,
  0x237e8b12d8c6fb15c, 0x2ff48013f827131ea, 0x3026831c08600d028, 0x2fd77f8bf61ffd0ce, 0x32df7ef3fa2008fdd, 0x31b225744dce1eb6d, 0x30078f30c9d2de10c, 0x231b54e1a996d103d,
  0x2fd58172ba568b1aa, 0x3326852c53537c1cf, 0x30ea819c07a04f159, 0x32fe85b8c7c2baff8, 0x29a4138a79c4de9e6, 0x215390b19ac486322, 0x275e250a1e872496e, 0x272410a80c042602f,
  0x23f0357c718e9abd6, 0x2657125a2fc7deacf, 0x29a24330e704da085, 0x221901e085c07626a, 0x204a94b886800b133, 0x27215b78eb240886e, 0x32df29ace11fd30df, 0x33898f543b4702b63,
  0x32218c52d8564500d, 0x22cf886ad92008fdd, 0x2fe87f8c119fcaff6, 0x25904df94e56dd164, 0x23613870d70de8343, 0x2a4a18ea91a218716, 0x30af08542451de31b, 0x300b9210af0a6092e,
  0x2b6396fc7aa1dafd4, 0x302c867058a39b162, 0x2ff47eec019fd0fe0, 0x30217ef400a056ffe, 0x3026831bf62051004, 0x32722c88c4ce42b6f, 0x23274b7c4f6789149, 0x26a65b440f600f1e6,
  0x2fd581740815d2b45, 0x31598a6cc9937c1cf, 0x2ff887540ce03d027, 0x30b7190857863e15d, 0x22714f389bd3cd2fe, 0x3216335890c6449a4, 0x24a143d0e492dc153, 0x2215018084c05e75e,
  0x26af8e31d357ac724, 0x224b45f8fbd59e3f0, 0x28661ce09b410a657, 0x203c10b80ec4d49a2, 0x329710d0016266219, 0x2b711d648110dc04a, 0x268a1c09b88dd00b9, 0x28f22158b39210000,
  0x26c829ccef96e40c3, 0x33217fbcc76028000, 0x300e7eec12470096d, 0x31ab4eccaa1ff2fe0, 0x3340993210e15b00f, 0x2894371a6453b698e, 0x22cf886adc5fe66e9, 0x21635b9acdc59a992,
  0x2fe8816490a016539, 0x2b727ebbf7a056ff1, 0x30104c4119c215091, 0x2b745a10c9c21aff0, 0x2b737ea402ca7326b, 0x331d92145c42c8ffa, 0x2b71905c266642ff7, 0x2b754f08b3966a0b9,
  0x300b0b1042c70095d, 0x2ff798ec909fb2fd4, 0x30e9396a7852db321, 0x232559026208ce778, 0x26c3598403625f0ed, 0x29d995441be015383, 0x29775a1087601f1ab, 0x29b557c44fa24d276,
  0x31ee82a1a74363004, 0x232108ec8112a0ac4, 0x204718d21c90de3ac, 0x216e10d812a764215, 0x33229469dbc96897f, 0x23b39bcab7880f028, 0x202f109486009e877, 0x266a1c9219c07287b,
  0x224b571090ccac39c, 0x28bf1f7234c7c6ace, 0x22cd5bb02144d8adf, 0x26c839082e0cbc70f, 0x30538294c9a550000, 0x33c5498829123e0fb, 0x2b778251044166457, 0x270f1661dbc5840b3,
  0x23243908b392b86b6, 0x26c829c8588216326, 0x2fd984f42982d2fe9, 0x20b9525c11e0650e6, 0x32a8808c12e03d068, 0x3391926c3966cb326, 0x2ad99a1c66c9ba260, 0x2874857bf961769b1,
  0x215c4b7054a17231c, 0x31b89614a46244966, 0x29ea162268e381188, 0x300b92c9a74d32b78, 0x300f8d5a766551242, 0x2a7c996bfde63a21d, 0x263852fc59a63826a, 0x27493b7ade445d271,
  0x22ce4ae1ad8e1e2cc, 0x210b1930c90e426e8, 0x21697f49b20a72162, 0x2ad48533f64172a4b, 0x2b7788640fa13c0b5, 0x2fd480594e4216b7a, 0x331d9210591ff4b73, 0x23689934aa2642ff7,
  0x2e738d5a76643a880, 0x26918e6c5896e90ed, 0x272d361acc13c296d, 0x2988233c0ae706bf0, 0x22ba192ac81730468, 0x2b329132d8563a720, 0x295d5ba82e54962cf, 0x30e619084ec636138,
  0x30024e7abe208f032, 0x2fd78711adc3b5001, 0x31ca32faaba03f258, 0x333c34cade059ab76, 0x2b798cfc19dfcb0bb, 0x2a128144c8a51a76f, 0x301594d27143886ad, 0x231f0a70c7429b173,
  0x23271bf9db96f69a4, 0x297f25b4a363f410d, 0x2b7c0ef9afc2e7322, 0x300537a9910e0a0b3, 0x24df55b464e230000, 0x2b7d4f42c9088b0c0, 0x22cc3871adccbe0b2, 0x29f982b4c78170721,
  0x245b5970aaa0344de, 0x321f9760b0816ab7e, 0x2a4382c41ca04a000, 0x26fe3908b30584b7f, 0x210d3740c90e34706, 0x2b7e82b4460000670, 0x336526faad816504a, 0x29ea495a9489ba260,
  0x32427ea402e5c137e, 0x30ad807c6ad3b32a8, 0x33217fbcc74c65231, 0x30767fd2dce681326, 0x3068825bfad767306, 0x301e808bf7e084fd8, 0x300788a8432364b7a, 0x30a75ad9211296483,
  0x302091349962b701d, 0x26e316a0c9425b02e, 0x2ab78e0462209d0d1, 0x2989086c4620c8326, 0x272d82b464d3c296d, 0x22ba5cc11b0ef10e9, 0x22c25bf8b35324720, 0x20b520f2d053d71d9,
  0x26901c02e060ae40d, 0x32e07ea402c16a2cc, 0x25904dfc0361db1cc, 0x2b827fe1a9c2c6b23, 0x20b51661c6d724b60, 0x25331733f5208700b, 0x32429704edca622e5, 0x22cb29b1c523152c8,
  0x31571c02e06628691, 0x2ff65f848c1ff8746, 0x30467f8c0d5fd103c, 0x30157ef4049fcb02b, 0x23245954f11ffafd7, 0x210d5c191b239d13d, 0x21697f4ad85310b98, 0x31123bc91b0e8047a,
  0x27118b80594e6b125, 0x32e0805ad8464ab84, 0x32a8990bfde63b242, 0x22ca950c7389089d9, 0x23c45ad8b46628690, 0x2b8394798e045aab0, 0x24780b22214215091, 0x210b5c29c69fcc740,
  0x32e07ea402ce36b92, 0x2beb3909dcc92b04c, 0x31571c026fcb2234e, 0x2ff17f40589ff8746, 0x2b427f84041faefde, 0x20b51661ba1724b86, 0x30e1812c7325c100b, 0x2b845b02e08e34b7e,
  0x247a08646c970a325, 0x25904dfc44a0c8740, 0x26c838dafad70e326, 0x33217fbcc742d2fe9, 0x30334f04d89ff8747, 0x26e85c406fc70096d, 0x32e07ea402c16a2cc, 0x3326954490a0991cc,
  0x31ab4ecc875100368, 0x271a5bf438604ae73, 0x27737ffae1d724b86, 0x29bf0869260b2234e, 0x2ffc3a3455e0b8380, 0x28a38233fc606a162, 0x2aae7febf5e02a644, 0x21691922821fe065f,
  0x32e08059ba4702b89, 0x302c348aca2633242, 0x2ff181abfa2078ff6, 0x2fde8093f96057046, 0x23245953ff5faf015, 0x313d98a4c465431ce, 0x300b05a8b3171446c, 0x33217fbcc76484fd4,
  0x23815c49ba17110ed, 0x272b3482e053c296d, 0x20b805aae2d020163, 0x22cc5c54b8208700b, 0x2a0b8298c9133b052, 0x2fd480582e059ab8c, 0x31ab4eccaa24852e0, 0x299d31948c615b00f,
  0x210b59b14d9498324, 0x246c89ecc5270d1ce, 0x317089c44966d6779, 0x23250b12e35ff873b, 0x32a19703f520160b8, 0x32423488b2d6c2b84, 0x300f8d5a766551314, 0x2b8c9c318ca4630ad,
  0x332605941297162cd, 0x2fdb83ebf99fb30ed, 0x248382146ba01300a, 0x2b413bc91a0215091, 0x2ff3892937d672380, 0x24dc51ecafa1cf135, 0x2b8e206ad044c1049, 0x22cd5c6402c170163,
  0x31cc97002ca094b8b, 0x3014990bfde63b242, 0x2ff91c025b5fbafe0, 0x20b81c0ae3d40900e, 0x21635c7410dfa900b, 0x2fdb8d73f99fb32e0, 0x22cd5c60c9571b01b, 0x31cc8c982ca094b8b,
  0x30915474aa248504c, 0x2717504c28e64810a, 0x240d91bc4416829eb, 0x29e10bf41d2268721, 0x2fd75f81cb5ffb001, 0x23077f8407e0570a6, 0x2b429a32e608d052f, 0x2b3187314dc57095d,
  0x30477fc409206437e, 0x30bb99e1a656f1002, 0x22bd18e21d215efe5, 0x300b05c2e4121c533, 0x32a892147325c0fd4, 0x20b28252e2e327326, 0x32747fd2e3859ab8c, 0x23815c7c1a2096beb,
  0x234e3901a98b209bf, 0x26ff1ab1c1c6a671b, 0x2260161a7ae723365, 0x292b5290b153d44dd, 0x32e09210001fcea43, 0x22cd2e982e17211cc, 0x298a4982780e42a4b, 0x23813749ba53fc8f3,
  0x2b872c826fce34a06, 0x200981fc10069cbeb, 0x317e5742e4d039340, 0x2b93000453d414670, 0x20004c42e55470ae8, 0x25915cb27ce08114f, 0x23130b4bfa4e406e3, 0x273b8b82ec8666bf1,
  0x331a167058d72effc, 0x33054c51c85497360, 0x3149939164572c6e2, 0x298d89ecf1205702c, 0x24de4952e60fe2324, 0x20b9167471c6fe10b, 0x2ff87edc092037360, 0x2a43161a5f5fef036,
  0x20f79e5a4001542c4, 0x28a0566a49820091e, 0x24663879178de241a, 0x2470984c4de4be717, 0x276f25a9d9c95c749, 0x313e8d1ca3624d186, 0x3054814401210f322, 0x29cf5ccab30908b2d,
  0x21621bfcd786f8638, 0x2fd97eb40b5fa932f, 0x30367fc3f6e04901b, 0x306f80541e2012ff7, 0x3054862401136aaf8, 0x2005581c6c1fbd1ee, 0x2b9a09ec72e021204, 0x336098d0b3864a4de,
  0x21635cba4c13c0fd4, 0x237d4c0c0b46fcac9, 0x26e2982a628e42a4b, 0x304283ebf64b22b96, 0x302480d842a122a20, 0x2fe67fbc0d9ff0fdb, 0x306f80541e2012fd8, 0x271b221a4a9731272,
  0x28f9211ad82588ac1, 0x2fef84fae66387104, 0x2a26982472970d108, 0x292608124101a02c8, 0x246637a90ec9b05c1, 0x24b59b7cc2620c717, 0x3322823ca3606476f, 0x226b560487a051002,
  0x2b9b4e8c6c04e097a, 0x336005c8b3a4b24df, 0x228e58489c058697d, 0x31538a1c7d622cb3b, 0x25c1163970058a5bf, 0x2b9c4d18b2cb842c9, 0x29e07ea4d826342ce, 0x2721525a3cd314930,
  0x2b97939164572d185, 0x301b1bf2b242c8ffa, 0x30427fc4091fb707d, 0x24df5cd842a122a20, 0x23255ceae68648ace, 0x210b4a826092dc966, 0x2fe998d24c46fe162, 0x31c3816bf64013195,
  0x264f0b0195c2a9177, 0x2b991bea605facfdc, 0x2fd780640063049cf, 0x2b9e0b4bfc2341037, 0x314f0004c6a0be37f, 0x32c459914e12e4fd4, 0x314992b24c014eb60, 0x2442495ac69352191,
  0x21bc8941b0c1bc71a, 0x326d83b3fe931e9db, 0x3068804c12d38f307, 0x306f7ef843529cfd8, 0x20eb82e407a0f1011, 0x3136882243c1ea917, 0x309437f1158e0c44e, 0x22fe5bf0bd613104e,
  0x2b9d4b392a2768b76, 0x31bb58c8c99306325, 0x331a82fae7d302e73, 0x25384b93f5229e000, 0x2b328a4c9592600a7, 0x2ac91be423973c6e8, 0x2a24815c77d7e1230, 0x237e5d0268678810d,
  0x21697f4cc69262b98, 0x30e99182b260d5040, 0x23244c6c4f6788778, 0x30409b04c697427f0, 0x29721672e7229efd4, 0x314992b24c014e538, 0x2b9f29b8ae4a5a2b2, 0x33bc8670df9740690,
  0x3004815bf76058fed, 0x27f289e8c916c93c4, 0x2a23004c0fd556ba2, 0x2e72420121147c632, 0x2aab5d142c9746525, 0x30651c08b3d748a3f, 0x29300539a2d74714f, 0x23815d29ba51e60c3,
  0x27215258b3d749065, 0x21625d32c6cdd0908, 0x2fd47f3c1020ca6e9, 0x24231662e84702ba5, 0x25c33909e3e3b08f9, 0x318e8268b3d3704dc, 0x25915cb1b8a60aa21, 0x3149498029628d272,
  0x2fd91bea6046fcba0, 0x2324565042a122a25, 0x31138843fbe13eb99, 0x20fc982430a394976, 0x30408a7c1942c6ba7, 0x22cc5d08e0574afe7, 0x25c33909e3d2600a5, 0x318e8268b3d3704dc,
  0x25915cb1b8a60aa21, 0x22b91bf2e82293272, 0x302c7ee14b4564537, 0x2b649e24012056fdd, 0x27f30019fbe27a324, 0x30408329d3575105e, 0x2ba11c0ae95fcefd4, 0x24dc2e19c84f1e2cc,
  0x2a218c7413459e9b8, 0x2ba72c8ae58dc5305, 0x2a2082141f42c8ffa, 0x2930052c9c8215091, 0x237d4c08df9741149, 0x20b795e9ba574d12f, 0x24df1382c204de638, 0x30a48374040648ace,
  0x2ba921da4101a7075, 0x30400b4c6d207f31a, 0x27213c7c134598ba1, 0x318e49802949b85c3, 0x26e2982a88459e9b8, 0x2ba08a4c9c8b22b96, 0x2ffa5d38df530237e, 0x307d374ae9a25e164,
  0x20b77fc410a57afdb, 0x291881b0435440638, 0x2900057bfde0b8640, 0x3369238497cde241a, 0x30a95d4421e346bc1, 0x2a7c8711a720ef0a0, 0x248452a459a50c26a, 0x2ba50003f8445d271,
  0x20b984dc465752381, 0x2bad886c26dfd89dd, 0x30408a7c464000b40, 0x22cf8e7a4c175c9f1, 0x20003902ebd45d040, 0x29305d73f85680bad, 0x263832f99157609f2, 0x231a1900c9816a95c,
  0x301e8343f6a126165, 0x304d7efbfae02304b, 0x30dd19284fa362fd6, 0x2b9296a90fd2540dc, 0x296e0a90c7156f136, 0x31889614a452cc15c, 0x26570754be25251c0, 737271210228] : List Nat).map (expandReplayWord 5)

def c_S4 : List Nat := c_S4_0 ++ c_S4_1

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem seg4 : ∀ a, EntriesSat a c_B4 → EntriesSat a c_B5 :=
  checkSeg_sound c_B4 12 c_S4 c_B5 (by decide +kernel)

def c_S5_0 : List Nat := ([
  0x274c1c01ba06febb1, 0x2fe77f0bf51fb5093, 0x30470b23fe8e85032, 0x30527ee4136036fdb, 0x30368013fe2049053, 0x30e2987c60dfef240, 0x2fd713681c600321e, 0x30a582cc729fe101f,
  0x2a77059916064e16b, 0x30255b60b860346f4, 0x31d84ae923d23c45c, 0x223c322aec0cbc0fb, 0x2b4995209a946c485, 0x286f0232120034212, 0x2bb283e0e9800a374, 0x2fda8499d307006e8,
  0x303288cbf85fcefd4, 0x27737ffc9d1ff4742, 0x2fd57eb3f8e09b047, 0x337b829c14a47efdc, 0x33661be423976337a, 0x31844d8aae8d6cad2, 0x2aae85d990430900c, 0x30f29a824101a665f,
  0x31027f2a40415d2cb, 0x30af93b886c05d3a6, 0x22192a0cad64a5001, 0x241492a494dfaf0b9, 0x21c24e68691fe00b3, 0x325d19321ee0349c5, 0x279a37a10de15129a, 0x269151d4056024983,
  0x213582a45ce207105, 0x20035d9a6524506b4, 0x2fda8499d30700645, 0x2904069bf9dfa8fe1, 0x2ff283b3fe8e85032, 0x31045b04b11764741, 0x2fdc7eabf59fc704d, 0x33aa8794d420a7052,
  0x24250fe886c05d3a6, 0x26391b949dd4b26ff, 0x241b8784bb4432541, 0x301a964ac214000b3, 0x26f421bced4d20270, 0x33b619384886f8810, 0x295d247c1d16d82e1, 0x2bb45698c9427cffd,
  0x2bc41c01ba56c2005, 0x27427f0bf51fb42cd, 0x31043a0bfca0ecffa, 0x30538293f6e08f020, 0x26918e6a0006fa7dd, 0x22708013fe139eaf8, 0x2a009c1c0da002b09, 0x263805bbfddfae8f8,
  0x315d8528c94240ff0, 0x31662422d104d4ac5, 0x23805da8f1556022e, 0x2fd47f3bf6a12674c, 0x30767fd1d0a064fe1, 0x304d7edc11ce82ff2, 0x32c45d9414e0a4fdc, 0x305e5da4082208b60,
  0x308b0d71915766002, 0x2ff84e7abe0d231cd, 0x3036800ac244e1002, 0x20b320e2c5050f383, 0x301a7fbbf5d1f0a00, 0x26f421c3fc0c700b7, 0x30a5192848090a997, 0x26395db21c92b8b44,
  0x200981fcb10dea003, 0x20b87eb3f8e09afe1, 0x20b520f29606e48f8, 0x303e21219d88561f1, 0x26451c3c3354ca1fd, 0x26f516102d576e0d2, 0x334b387c87ce0c6fe, 0x31197f63f9cd16ba3,
  0x28f3510c63a09afe1, 0x2a3058189e60a7052, 0x30a89bd4dee47e6e3, 0x2a3a9a22c9c899089, 0x22a13578a663c8691, 0x2fda849c4fd4ea6a7, 0x30538293fb1fc2fd4, 0x33648bd3fe8e85032,
  0x23805dac11d37f172, 0x309938b220ce1cae1, 0x310c7fcc39e26aff3, 0x2bb74ae923d6d82e1, 0x30cd1922b9416504a, 0x226a5dc8348c8a13e, 0x26453209a64d3a005, 0x334b90f9c18dfc0b3,
  0x28a156f414e0a4fe1, 0x21655dd01784d8ae4, 0x2fe17ed424c7026e8, 0x306e89fbf9e232fec, 0x323f7eb4136021075, 0x2fdb9bd4dee0a7052, 0x28833872b8601300a, 0x31357f99bc1104716,
  0x20b28252ede2190e7, 0x265e52046f8648ae5, 0x30a48604f22685122, 0x22679b9990015d14c, 0x226a5dcc6c641a698, 0x205b1ff1a41581133, 0x31d899fc099610a3a, 0x292a06e2b8933d0dd,
  0x2bbb147cac8d843e5, 0x26bf0028174e3426b, 0x311905cc26e5880b3, 0x305291fbf5a09afe7, 0x26905604dea6f7053, 0x30dd8ec4cfd610a3a, 0x23e549503715c499e, 0x26fe5de0a3e5646c2,
  0x30931c09ba016671a, 0x30527f0bf51fd8fda, 0x2ff40b13ff1775053, 0x2fdd826cdce68505a, 0x2a4083ac1ba27f00e, 0x31b1322034a19a65e, 0x24458ac401a41b0c0, 0x30268319ab0528b24,
  0x24955c98ba44d6bbb, 0x22679e444b2068773, 0x2ff132002ba244698, 0x2fe57fb4165fe0fd7, 0x2ae4903c042139067, 0x28be0429c1977226c, 0x24485bf0bd538c1c8, 0x20e98c39ab87de916,
  0x23250aa4ed2022656, 0x271a5dea7d064e156, 0x2fda8498e04dd00b3, 0x21627fe2ee9fa8fe1, 0x2ff682cbfc1faeff1, 0x301089fc2720cefe5, 0x2b93174c14e0a5207, 0x21d037f2ef0ee6495,
  0x2b1e2292dd85fc9be, 0x26a6150456521c451, 0x29672544078c9c0f3, 0x29f4193858864a160, 0x30931c09ba0166bbe, 0x2ffc5dd3f51fc2fda, 0x301581abff608c162, 0x2b9296aaef60a7052,
  0x28c359d10f525443c, 0x26c214719a81b6983, 0x214a1928520ee6494, 0x2982193aefd410327, 0x318900025752ee690, 0x271b5e029da20b200, 0x2fd47ed424c7026e8, 0x337b7f3c10e232fe1,
  0x30575df4dea47f052, 0x3025348a8ea1500b4, 0x2ff10b13ff17751d8, 0x2fe57fb4165fe0fd7, 0x33155de1d4a139067, 0x320780844fd2a84a4, 0x298e4c1a30e2af04d, 0x23275df9dcc92810d,
  0x26403dc43086489f4, 0x2bc147bc5dcc7815a, 0x2fd47ed424c7026e8, 0x304d80844fdfcefe1, 0x2ff10b13ff1774fd6, 0x336882baef9fe0fd7, 0x292b95baf023b08f9, 0x3182192266ccd60dc,
  0x23255e12aba1490c2, 0x29504aca5552ee71a, 0x304d7f0bf9e6966e9, 0x31c331e056a4070c2, 0x292a06e4bb4cd48f7, 0x2bc382510fc16641b, 0x2fe17ed424c70271a, 0x2fe57fb4c64dd0bc1,
  0x2ff07ebbfc6139067, 0x29542524c55778752, 0x30203a091d92a28c6, 0x301089fc51a02503c, 0x2b93174c14e0a5207, 0x29f4192af08ee6495, 0x29825df9a453da326, 0x241c05a9e69612270,
  0x29823b90c91789057, 0x276718d1d012ee320, 0x274d4aead84e92765, 0x29ed19327d240e000, 0x2fda849c74577e691, 0x2bc1826c04227efe7, 0x303c7fb4c656c12c4, 0x29514633fc5778752,
  0x30207ebcc56024fe5, 0x2954252419ce82476, 0x28c338d2f0e138ff0, 0x23245e21dcc928983, 0x31c331e056a4070c2, 0x27494a82f191ef177, 0x23801928014dd2767, 0x2fe17ed1de459a74d,
  0x30527eb4135fa9040, 0x32ed8e19d048ed053, 0x237d3692c214010dd, 0x23270914e24d20270, 0x3015809411a06b03c, 0x2b614a8af1d42effd, 0x211f7ea3f68700325, 0x27355dc48948f0638,
  0x2fe081dc0d02c4ffc, 0x21908d23fd1fbb006, 0x3097843c0906fd08b, 0x32a58144012043002, 0x2bc880ba8460a9063, 0x2fda8498c952ee6e9, 0x30404c42e54e40baf, 0x301089fc135fa8fe1,
  0x291e07e46c61850a4, 0x22bb829c149fad1d1, 0x2bc78a31de08d2b98, 0x241b86ecbb6386951, 0x237d3692c214000b3, 0x270e22d1a404e101a, 0x24af7fb2e1860b389, 0x26385e4af19fca766,
  0x2b93192991400a641, 0x2fe37f3bf51fb4e72, 0x30dd8eb45b5faafd6, 0x316c8d3466230116e, 0x30279bec558ee4496, 0x20180b29d1d0a036e, 0x303510b0015fda219, 0x3015437012109803f,
  0x265546145ccc7839e, 0x2b9319282cd794150, 0x2fe17ed0b3470071b, 0x292a21e414e0a4fd4, 0x2746335036d3b4aa0, 0x277224b3fb634c165, 0x20b50b1af2ce450da, 0x2fe17ed424d726325,
  0x30a480844fe086fd4, 0x2ff6826c14e0a51d1, 0x2fd77f2843541aff1, 0x2bc88613fc0c807b8, 0x26385e4c0963626e9, 0x309338d8c957980b8, 0x30437f3bf51fc2fda, 0x304d80844fe3a3128,
  0x2bca852414e0a4fdc, 0x32c57fd2f2c169057, 0x24987efbfadfb69a9, 0x292b06dc5de26c10d, 0x21bd3610a39674441, 0x21af9274d986f908e, 0x28e54d8aae20189b4, 0x2bcd9b49ee2176641,
  0x21654c10010848645, 0x2fe17ed0b3470071b, 0x300c7ee4135fa8fe7, 0x30575503f6e0a7052, 0x2aae7eabf59fc60b4, 0x33a69d543ca6a065f, 0x254195ac9dc43602e, 0x266b3c543c24a8219,
  0x228e59d11052560db, 0x23270a50dfc37a6c2, 0x30014bba1ee20506a, 0x24243352f38e51276, 0x238038dc9cd304003, 0x2fd47f0bf6859a74d, 0x2fdb829c14a09cfe7, 0x2fdf7f582d20aeaa0,
  0x304d903c042015009, 0x228e59d11052560db, 0x23270a50dfc37a6c2, 0x31bc9278c693e906a, 0x310293b46812ee164, 0x26380022f3ceb5126, 0x238038d8c902c4982, 0x2fe17ed0b34e9a6f5,
  0x30528273f52080fe7, 0x30575503f6dfb3053, 0x32078083f7dfd60b4, 0x2bcd81bc031fb904d, 0x320d9afa4141a4645, 0x31cd8459b48cd4bce, 0x2af87fc26d0362691, 0x231a4fa40067069cf,
  0x2bd0256a5dc2c8fd7, 0x271b1920589304638, 0x2fda1669d34dea380, 0x2fdf7f5bf6609cfd4, 0x301080dbf6e015009, 0x20045e7bf5a09b207, 0x30241be9f746fc800, 0x338381b41e20deff8,
  0x226a5818c693e8ff7, 0x276f25a4a992fe16e, 0x21625e89d7a51b2dd, 0x2fd47f0bf6a12671b, 0x313f8e8c4a064abcc, 0x232309e40420eb06e, 0x301b7ecc14e0a5220, 0x2aa07ec3fadfb6fe6,
  0x304e89b4069fbe0b3, 0x219047c02e0c70bd0, 0x312f8069ba083c37d, 0x29839c1c411ff1146, 0x2fd4997858c2cabd2, 0x2abb7edc06e068fe0, 0x29da5e9c23931e37d, 0x2fe17ea3f6a12671b,
  0x2bd1192af3202113f, 0x309c833bf95fec162, 0x287282cbfc1faeff1, 0x317380ac0d6400326, 0x32958683ff608d228, 0x3053829474604d063, 0x226f50982d20aeaa0, 0x29a84c78dfa116a14,
  0x2fd83480645ffcff8, 0x2fda8499c6d7a8b5d, 0x313f8e8c101fa8fe1, 0x2bcc894414e0a5010, 0x2ff17fb05897a2325, 0x309c7f8419dfaefe5, 0x32c35e98c990e5059, 0x26905dfc4d8ee6fff,
  0x237f0de1d016bb105, 0x21908d2c6920d5112, 0x30930b1a76c6fabd5, 0x27205d7c101fc2fda, 0x309e8533ff608cfec, 0x31ca80fbf5dfe31d1, 0x2fe57fb404a078ff0, 0x307583744fce36bd4,
  0x21ba960c6960a7052, 0x2fd84950371ffc66a, 0x30c08df02ca09443f, 0x2a768f248362992b2, 0x2bc85b04b11458690, 0x29db4d4af593da325, 0x2fe77f63f6a126163, 0x2ff6826c465fc2fd4,
  0x271b5ea42e615efe5, 0x308b5eac7460a7052, 0x244092e1b0837837e, 0x2640057448816504a, 0x2fd77f899ac1b9289, 0x307583744fe39501f, 0x33155de1d48cbca40, 0x244f3760be16c84a5,
  0x263847b98f01de8fc, 0x301281e3fc11f00b8, 0x21917ff4dea6f723f, 0x241d58428e9fb0690, 0x29ed192af216c12c4, 0x2fda849858d3b6bd7, 0x31d17f3bfb1fc2fd4, 0x27528e5407dfaeff1,
  0x22f85b2129662abbc, 0x30b9857bf95fec6ec, 0x303b7f04019fbaff4, 0x306e89f9c6d7a9034, 0x2bd5826c14e0a5075, 0x300284bc21c6fd08b, 0x26c20de40a2009021, 0x304a220409a4b9063,
  0x328989119794800b2, 0x20dc32002b91f844f, 0x263847b98f01de66b, 0x32a582a1a46182bd6, 0x21634ed26a17b0a11, 0x298f1be9f95fa932f, 0x263934802cd7b308e, 0x26f13869c14e1e717,
  0x33c88df00009be6f5, 0x2b24222acb085d0c0, 0x320d34c099e299342, 0x33733560a50d6827e, 0x3017508c18e54b054, 0x30930b18df4d20bda, 0x2fec7f0c101fcefda, 0x31847f045a9fbb04d,
  0x31a585fa76d7af1b1, 0x2ff184f4299ffb046, 0x301f8e8c165fe0fd7, 0x3148901405606b1ca, 0x270c16ccf2a02503c, 0x306785cc2bdfcaff6, 0x2b931749c6d7a909c, 0x307583744fcee6495,
  0x30538293f59fc7010, 0x232550702d20aebd9, 0x2bbf4c19e6864c872, 0x30930b18df416abdb, 0x2bda7f63f9dfc2fda, 0x2fe08b53f7609a690, 0x30bf4edaf5e363184, 0x27417f941f97b11d1,
  0x2a0e829c149facfe3, 0x21631beaf71420325, 0x2fe188cc101fb5093, 0x307e5ec276d7af1d1, 0x2ff07ebbfc4e82ff2, 0x313f7f2bfda02503c, 0x31a59bd414a6f723f, 0x2a3a3482f691f00b8,
  0x241d05941297b6b08, 0x29ed192af216c12c4, 0x264131e8014dd0bdd, 0x26bf584817416665f, 0x30b77f3cd2ce346c2, 0x31d8135aeee67f04d, 0x224333523dc908b4f, 0x2fda849858cdd2bde,
  0x2bd84edaf5e3a2fd4, 0x21911bf422d7b89a8, 0x2fd77f8bf61ffc690, 0x2fe57fb404a078ff0, 0x29ed192af2228d13f, 0x2fd47ed424c2c6bdf, 0x271b5ea3fb1fc3119, 0x323f83ac1ba27f1d1,
  0x2ff6826cdea0a537b, 0x2ff15de1d4a00cfe0, 0x30af7ebcc55fcaff4, 0x22f885cc07d6c84a5, 0x2bd84edaf5e3946ec, 0x2ff81bf422d7b89a8, 0x26900c8c0a2043002, 0x2bde8132c21475063,
  0x2a40059412883e6e9, 0x28fc227c33624465e, 0x20ef3220348c800ae, 0x26915f02f7636263c, 0x2fe77ea4465fb5093, 0x30767fd2f7dfc2fec, 0x2fdb8054024e82ff2, 0x307583744fe3a301b,
  0x323f7ee3f59fc704d, 0x2b0851d4dea0a537b, 0x20053eec2fc6f8810, 0x303780646f249f24e, 0x31208814516341178, 0x301f7ebc006283168, 0x2a4019321ee394ff0, 0x241f8ed406a5a80b3,
  0x30933611ba57c32c4, 0x26915f03f51fc2fda, 0x2270829c149fef036, 0x2ff283b3fe97beb09, 0x2bd480dc02a012741, 0x277324aae4c5d271b, 0x3146903c04227f1d1, 0x263805bc4111f0a00,
  0x308b0c80c94241020, 0x2ac483c41be70637e, 0x26b75540c813e869c, 0x300193b460d2ee167, 0x20034e78dfd7c4728, 0x29c64df1a4016a6c2, 0x2ff781b3f866966f5, 0x306f829c149fab04d,
  0x30545970aaa009078, 0x2be34cc46c0e1c45b, 0x266a361000c8489cf, 0x23804e326f8d200b5, 0x304d7f3bf526966f5, 0x31bc9278df211cbe2, 0x20b5193af90da116a, 0x2fd47f0bf9dfb5093,
  0x306e89f8591ff4bdf, 0x2be0804c02a3a3075, 0x20dc495cadd7a8691, 0x31e4844c14e0a466b, 0x26e95f0bf59fb904d, 0x3037806460a3b1025, 0x297686dbfbe13ebe3, 0x30103b992557262e9,
  0x20b55f29e69304bbf, 0x2fe77ea3f85fb5093, 0x21647fd2f7cd22be0, 0x22e938daf52015009, 0x313f8e89dcc92ab93, 0x304d903c0420eb06e, 0x3072829c149fb8fd6, 0x2be18f219ac1b9089,
  0x300c8c1476204a6e9, 0x30db7f7c27d7c7037, 0x23275f20c86455294, 0x2aae86142906489f4, 0x2fe17ed424ccbcbe6, 0x313f829c149fa8fec, 0x20b28252f960eb06e, 0x21647fd2f7e41b0c0,
  0x24ae89b9c3d4811d1, 0x26e41becc2e54f194, 0x30ca0d8a6d55f037e, 0x304d0b4c742137039, 0x307583744fe0a7052, 0x29db8bd3fe97bf1d1, 0x20b28252f94d22be0, 0x320d322034a1810cd,
  0x237e40046c4cbcbe6, 0x29b40d8bfe06fa7dd, 0x3001987a73d5f1240, 0x24ae89bbf5ce1e458, 0x2645002b9c858abe8, 0x33bd26f11f08fc482, 0x2fe7167c73e07320c, 0x2fdb7ee3f55facfe3,
  0x291d0633fde06cff8, 0x2acd47e83b122a0e0, 0x27052221c3485a8a0, 0x2b8516cc9c4dda44f, 0x24885b28be16fa2f0, 0x27452529d74938765, 0x2bbd392cd297ba71e, 0x27534e21d2d39873f,
  0x26940e6408612e9ac, 0x23f55660fa95a83d4, 0x24844d2920446eab4, 0x224732e08e0c7222e, 0x31d68b698f049a654, 0x316e437a30842aa67, 0x316c10d812a765198, 0x324a10c00148526ae,
  0x239f52e883109a040, 0x20052160b10c70be9, 0x2162387cef4d6c326, 0x20b9887473e07320c, 0x3121872c329fa9119, 0x30367fc3f6d254a43, 0x300926f8aa637cff7, 0x32d250241be015078,
  0x22a5823c0ca6deb6d, 0x30dd7efbfae3364d9, 0x307496eca984d4b03, 0x3342926c27a14cffd, 0x22ca4d1935c557343, 0x29b226aa6bd2020ad, 0x24dc4d31bc48284db, 0x27492382ce851b25f,
  0x31a38944618e3443e, 0x2bea0a40c915b3136, 0x226e13918e4c9e485, 0x2ab01174bdcd4c05b, 0x23f84508f1558c252, 0x2beb04809c142c8b7, 0x291f9de9a74588484, 0x2fdb167c73e07320c,
  0x32868713fde06cff8, 0x319b837c02a0f1009, 0x2a541352b0a195121, 0x30bb96eccf254c699, 0x30a6857bff5fcb074, 0x31b8926c48a13d0b9, 0x20057392fb1347343, 0x270f9de9ad864c645,
  0x22cf8e7c0e6418162, 0x2b6d9692812194fe7, 0x2fdb801411e06536f, 0x207490f3fde06cff8, 0x223b87109bc0e4273, 0x31be94311fc474483, 0x30e583c40249be2a9, 0x2be9162afa1fc6fd6,
  0x266b4ed12117d6638, 0x2e735f69b74c9ebea, 0x33d24bbcef4d3a326, 0x252a8cbc16614a000, 0x2bee4392571688325, 0x33bd35b0c99ce4005, 0x31cf81cc8302c470f, 0x2b6d96928121942cf,
  0x2fdb801411e06536f, 0x30098713fde06cff8, 0x26455f641be015078, 0x202a24288f10aa389, 0x2b4995209a9584213, 0x265f1c02f7d39cbef, 0x2fd4167c73e07320c, 0x31ca80fbf5e194fe7,
  0x30329b7adb65a4a04, 0x30090b1af49fe1047, 0x31cd8458761fb700a, 0x3002353c6364671ba, 0x2ff79c1c0d8d6e1da, 0x2bee003c2217db0e2, 0x223c8b4c72c00505e, 0x32a41352b0a3de485,
  0x265f1c02f7d7e0b49, 0x2fd4167c73e07320c, 0x301f7ebc3282c6bd2, 0x336f5b6cb494091ca, 0x2af84e72fbe08f032, 0x31840029f75ce71bb, 0x265f0020df57e2aae, 0x300a804bf9dfa91fa,
  0x31bc927c2fe070fdb, 0x2bf23684b2e018fdc, 0x3039906197c700004, 0x2fe18a7c4642d2fe9, 0x2bd24e74a9d7e0fec, 0x30ca7edc02a012163, 0x2af8348c736116bf1, 0x300483c41bdff09b5,
  0x305481b1a743630c4, 0x308d83746c1feefde, 0x31f08604336397075, 0x33ab26a8a024351b9, 0x24dd142137c50d33e, 0x22c94d74c9c9b09a6, 0x320c32f8e017e69a3, 0x314f004c655fd3039,
  0x301b7edc02a012fec, 0x32a75f8058d7a50ca, 0x237e40000117e49ce, 0x306f8123fe06fa7dd, 0x30364daabe2009078, 0x31b07fbc312641054, 0x2fe37eb41ba11afde, 0x30c086698e1607075,
  0x321a8dcc7c0cd69da, 0x2252993c7fc9be286, 0x28b71fc0b21346ac6, 0x2bea137823c4e69d4, 0x31cf81cc830702bf4, 0x2ae14da22e61942cf, 0x29cf5faa811ff270e, 0x2fd49978588cbc9b5,
  0x237c5fb2be06fa1d7, 0x33847f4c0e64189b5, 0x2bf31c0afd1fce535, 0x309f5fa858d7a465f, 0x31be8e52e1a210fef, 0x30a59ab3fc09ba2a7, 0x303a93316346b5059, 0x300d8653f6dfacfe3,
  0x21da7fc121137b12f, 0x2ff79c1c0da0046b7, 0x3258806438800abee, 0x327794390943fb0f2, 0x325395b4ad64a537d, 0x2ad511c2ae444d254, 0x23d434c8ef559a247, 0x21a699e1ab47d46b5,
  0x325d85da7143889cd, 0x306780ac049fcb29a, 0x214e8b7c67e2e7103, 0x320c4daafdd34831f, 0x2fec004c655fd3039, 0x326632fafcc702bf4, 0x21635e93f59fc703a, 0x2fef84fafd619501b,
  0x3121872c72970d108, 0x20053ee8df17ed19b, 0x300c8c226c557724e, 0x32777f2c3ca177037, 0x325385ccad64a50af, 0x21c24e68692245254, 0x301294d49763709c5, 0x270c16cc80a795015,
  0x20c6942a47085b148, 0x32e24d18b1c1c22c5, 0x30097ea3fb1fb51c7, 0x23815fa4329fb700a, 0x2bf732fafcc2c6bd2, 0x30758373f7a1889b5, 0x319425744dce1ea04, 0x31cd3720df66172a7,
  0x3004353c6364671ba, 0x31b08f73fde06d054, 0x22c926e13797f2256, 0x232602d89a84e065f, 0x2fe77ed471d2ba37f, 0x24d94d74465fd8fe1, 0x29ad5c94b553f72e2, 0x28fd07693553584d7,
  0x2fdb83c40260df00a, 0x2fd67f1c236360ff8, 0x22734ea3f7dfd701a, 0x24505868a689b49a6, 0x2745252ad945f06ed, 0x21cc4d61d4d77a725, 0x226d04522907e8694, 0x23e313726891a4adf,
  0x28cf04e22d811eae3, 0x23f8335890cd5a9e6, 0x29c50e21afc80cac7, 0x26dd94d4b74c9e252, 0x2ffd8e5c0560e8005, 0x26985fd282064a13d, 0x2fda8e38dfd2004df, 0x226799e406a5c4fe1,
  0x2fe53789062176b11, 0x26410022fec8e125f, 0x232602d9214cbe320, 0x200981fcf492ba37f, 0x31cb806481dfb908d, 0x225a19284f4cce68b, 0x26bf2038c693dcadf, 0x276f25a4b752fe16e,
  0x232034caff0e55074, 0x33d24aecef464c6b7, 0x3009837c02801303f, 0x2ff781b3fe1fb7078, 0x2fd67f1c236361054, 0x23bc8fcc88e4091ee, 0x2bfb98e4f0e65a8a8, 0x2ab011718e1606004,
  0x31ff4508f14cd69da, 0x208f56309484dca16, 0x26b7164aff47f08b6, 0x2fda8e3a57677a326, 0x30367fc3f6dfd8fe1, 0x3009837c02a3dcff7, 0x322390246c20a9078, 0x2fdf7f5c06a5c51f9,
  0x29fb26ca6b92020ac, 0x2bfc82744d97252d5, 0x30bb26fafea678699, 0x2fe526e2fe44e69d4, 0x2ab91df42bd1509fd, 0x2b1020c190444f0b9, 0x226a4aeaae17fc266, 0x316532f8594a6c326,
  0x31197f3bf84a6b1e9, 0x32079100c8c278fec, 0x2fdb83c40260df00a, 0x2ff781b4092036ff8, 0x2fd57eb3f8e11b1b0, 0x26991debf61fccfdc, 0x263948c4cf0c82227, 0x300c7f280156070bb,
  0x32f28b4c2be0cf1cb, 0x232509eaaf4479037, 0x253315e94c457909c, 0x269d1ed4e7a66f1ef, 0x32ba4a8260c6349ee, 0x29b94bf85b92ee164, 0x24b493b43123b452b, 0x328d8933f7a31476f,
  0x252f16e4c8a27d06e, 0x322329c1c52051004, 0x24074671018592bfd, 0x30759134b8a194ade, 0x301a9bc89bc1391f9, 0x2a861d74e7604b0a8, 0x291e51341621c3116, 0x29054f1cbcc42e04e,
  0x220a958cd7e495156, 0x24df1434cfa756a76, 0x29a643300e89ba284, 0x22cb4d899587324d8, 0x23ee163268d59c24b, 0x226d04289cd3a68bf, 0x328c13500157fe9a2, 0x2ff781b002607f259,
  0x2b037eb3f8e11b1b0, 0x31ff8cc99ad3b4638, 0x31f2563094a44f1d7, 0x226f047c7cd16e3f8, 0x23ee1392fa959c24b, 0x232613530001108bf, 0x20008b2997c2ca536, 0x30367fc3f6e04901b,
  0x306f80541e2012ff7, 0x31cb002affe11b1b0, 0x32ba34e8f6957a23c, 0x2ab85ff4041fbd0c4, 0x29505624c7064a13d, 0x26546008474640bfb, 0x20008b2859464a485, 0x30367fc3f6e04901b,
  0x2acd123a5b42a0ff7, 0x334a3568fa8eba49b, 0x24856011d2d38a1c4, 0x21655580c94c8a005, 0x302d821802607f165, 0x302480dbf55facfe3, 0x2feb7fbc0d9ff0fdb, 0x316d86e98e445cfdf,
  0x31988c045ba34d1d6, 0x337d8ab45b021a497, 0x29952149ab8ca8c01, 0x20059d32150714a65, 0x26411b72144030218, 0x23bd3a49ee1572226, 0x2c03398ccf230c699, 0x265f1bf85944d695d,
  0x301b7f0bfb1fcefda, 0x30018c19add3c9024, 0x32dd9534295fe0fd7, 0x23270b94341ffb074, 0x2537184c29863616e, 0x31667fbc0d9ff0fdb, 5532469680738929] : List Nat).map (expandReplayWord 5)

def c_S5_1 : List Nat := ([
  0x2fe63b9bffe58f083, 0x2e738d3a7ba40efd8, 0x26660b8c290a7090a, 0x309e9714329fc6fd6, 0x32a4242b00a0351b1, 0x32c94240068424b49, 0x328f5430ec4c70374, 0x2b7e886489a3b52f3,
  0x31998bbc4d97252d5, 0x31f24b3058244f1ff, 0x296e0aa47023e72c2, 0x20f216383c65232f8, 0x329216529163102c9, 0x23264ae12118080e8, 0x30e6004c0fe2ca165, 0x302480dc00a08f032,
  0x30018c1c901ff0fdb, 0x20078442fb5fe0fd7, 0x300a83c4025fef036, 0x2b4495209a958506f, 0x264509f0849692324, 0x286f02321500550c2, 0x2c0583e0e9800a389, 0x31650b28c992b8003,
  0x2fdb812406c01303f, 0x30328733fde06cff8, 0x2484602438a005047, 0x31839200c9427d258, 0x313c5f6bfc1faf001, 0x213819084ec85b041, 0x328721287f61e431b, 0x32b695ac94a6fb277,
  0x223855c889a4a9253, 0x26991deab3448ead5, 0x333c3568fa8d6a3d4, 0x30bb4e2871139a1a6, 0x30158093f9653525d, 0x316f8cfc5ce207067, 0x231c603269063e14e, 0x269d35b2e1c64876f,
  0x33d20b11a4064c95c, 0x2fec7f0bf50a6b1e9, 0x252f183c29a5a70d0, 0x30e69a3cd18a6e303, 0x213819084ee08f032, 0x2fdf7f5c04609631b, 0x28744c12adc6449a4, 0x252d3b425b82a6749,
  0x31865c99258a669ba, 0x31a386894e0e29291, 0x2ad988a4b8a195188, 0x26f453bcc3e0344de, 0x245c94941c9612270, 0x28f85001ba166e91e, 0x2a4d8908b141cf19d, 0x31650b28c992b8c07,
  0x2fe17f6410c01303f, 0x30367fc3f6e04901b, 0x3078804c07a0d0ff7, 0x2fe6837c02a02304b, 0x3032873058d31efd8, 0x31838714902005047, 0x33467f8407dfaf001, 0x20078442fb4a6e303,
  0x232509f4960908c04, 0x226a5ff80120f8c05, 0x30a67fec1d25bb2a6, 0x211b18e3018a5e307, 0x29660ae25b82a4950, 0x25331794b0a5231da, 0x309e9714328a7090e, 0x32f880d4702311226,
  0x22c90790b1c1e3292, 0x297760429145960e8, 0x232618e0c78644324, 0x2c094d242960b2000, 0x200092cca30c8a6b7, 0x31b08f74151fef036, 0x2aae846c81000abff, 0x31650b28c98d6cc0a,
  0x232309e257180e000, 0x2fd7800c60e40f220, 0x2c0829b8c0dfe101f, 0x2c031353002184324, 0x20008b2859464cc0b, 0x30367fc3f6e04901b, 0x306f80541e2012ff7, 0x33208f709ae63ec0a,
  0x25366004aea4091b0, 0x31650b29add818b40, 0x2326605c092036000, 0x2ff87edc2cd2a2121, 0x300a83c4025fef036, 0x29ce0ed058d31f06f, 0x2bff8d84c823dd054, 0x23245624aea408005,
  0x2b991c0a2e46fabf1, 0x20008b2ce28240638, 0x318335bb03064cc0b, 0x2c0e39449da003270, 0x21697f4c59464e690, 0x30ca859bf85fd914f, 0x301f7ebbfc5fdb38a, 0x30758373f79fd1114,
  0x30068013f820350f9, 0x3026831c0a1fe9021, 0x21918023f76020ff0, 0x298f900a60977e9a9, 0x2b9324b1dcdfff2c3, 0x2acd993c3449be79a, 0x23274edb03d3202c5, 0x2fec7f094d63d3165,
  0x2fe87f6ce2a166fd4, 0x2ff186541d60dcfde, 0x2690607445203efd7, 0x22bd857bf95fed347, 0x22d59e5404a078533, 0x252f16e14c457852d, 0x31da7ec3ffa19d2d4, 0x2b9296aacdcdd26be,
  0x214a7ef9b083790da, 0x2327135304092c982, 0x2fd47f614d63d3165, 0x2fe07f6ce29fc2fe7, 0x30287fa408600d002, 0x26c3830303e04d063, 0x30ca8599a4181d0b7, 0x2fe888a407dfaeff1,
  0x301a87cc1d60dcfde, 0x22bd857bf95fed347, 0x22d59e5404a078533, 0x252f16e14c457852d, 0x31da7ec3ffa19d2d4, 0x311698742a0dd26be, 0x310c84f4299ffb046, 0x3148901405606b025,
  0x309781dc011fbb0b9, 0x308d3532990908b4f, 0x21624df073ccd6243, 0x31597f1bf59fb8966, 0x32c28514078006988, 0x24dd137c700c7068c, 0x2c1114f13616c1344, 0x31e98b28c9c008638,
  0x2fec88cbf9dfa8535, 0x30287fa3fb6714fe1, 0x3063810c01a004fe0, 0x337896e09a9821026, 0x2c0f94bc4ce008fdd, 0x30ca859c2dcd87060, 0x2fe888a407dfaeff1, 0x301a87cc1d60dcfde,
  0x2fe57fb4d1cd20c0e, 0x301281e14cc57b0af, 0x253115e14b45ab3ca, 0x2ffe8674b50a5e2dc, 0x30253749afa3b4fd8, 0x304688b4c3a151058, 0x3035886427a14cffd, 0x30c585cc522405015,
  0x2fe37eb3f5601903a, 0x31458bc40dccd699e, 0x248452ac5062d1120, 0x23ae97945a66f3204, 0x32b1979ce7a3dea86, 0x2a76105219807524a, 0x23f0567092ccac399, 0x296e0ab271838e6ae,
  0x32928c44a46023187, 0x229616583a164e44c, 0x24d84fb137452e4db, 0x24185888991202a2f, 0x22c226a13789b8c12, 0x26f137a9c1416a8f8, 0x2a2f26c2d81fc3360, 0x2c1320c2c444c8901,
  0x22cf921bfa62ca327, 0x2fed9c53f9dfc3043, 0x2ff4810c01a004fe0, 0x2fd77f8c09a0c7028, 0x306e7ef3fa268f01f, 0x33ca80940f0a5e2dc, 0x30af7f2bfd8a5a2d5, 0x30462988af0a662bd,
  0x320280ac0d614cffd, 0x314883ac2e61950b3, 0x2c0e80d43e613d114, 0x2fd87ff4b5219c690, 0x30258541ba4d7d1da, 0x3060607cc3a22d10c, 0x2c12135304216e6c3, 0x2639137b9cca4e4dc,
  0x2c118c119ad33cfd6, 0x25391611378c70c14, 0x22cf86ac3e9fd3165, 0x301f7ebbfc5fdb38a, 0x30758373f79fd1114, 0x316f881c04a0790ca, 0x2ff084e419dfcaff6, 0x29ee193b04e021059,
  0x31b18614291ce71a7, 0x30218034009fc1203, 0x3046813418e050ff4, 0x302b816405606affd, 0x24765c9af252a211f, 0x29903742cde1a2741, 0x28a05669a4542e2c4, 0x205d31c9a4182a3c6,
  0x269935a9a74d5a6b7, 0x2c16508c15254a000, 0x2fe98b294e45844de, 0x338a86502e621d243, 0x311480fbf5dfe2fed, 0x30f983ac1b9fbcfe8, 0x3148901405606b01a, 0x2c1385cc2bdfcaff6,
  0x30218034009fc0327, 0x3046813418e050ff4, 0x301281e4011fbaffd, 0x302c843c0d212f03b, 0x269060a98e182902b, 0x26e950bbf61ffd0ce, 0x24dd137c45a04b0a8, 0x20b526f9a4582ec12,
  0x232760985a5fd3165, 0x2ff17fec119fdb38a, 0x2fde7f4405606afd7, 0x302c7f2bfda02503c, 0x241f7ff47f619d02b, 0x24df60c285dfb06e8, 0x310e921bfa62ca539, 0x2ff17f6ce2a1940b9,
  0x2fde7f4445203efd7, 0x303c80d43e60eb06e, 0x2fe57fb45be207012, 0x301082cbfc2139067, 0x2e738d3a7b864ec13, 0x2fe0901c6c61850a4, 0x30287fa408600d002, 0x303b8023f7604d063,
  0x269160bc21e069097, 0x2bc992e18e582b380, 0x253960ccb54880b93, 0x22cf86ac3e9fd3165, 0x2fed9c50c9d82714f, 0x2fd77f8c299ffb046, 0x2fe880ac0d6008fdd, 0x2fe57fb404a078fde,
  0x24df60c427a05702c, 0x29e23742824584c16, 0x31128671d0142e690, 0x30437ed4ef5834733, 0x2fe57fb3fb6714fd4, 0x301281e14c45790af, 0x253960c94b45ab3ca, 0x30678b7c40ca6c92e,
  0x30597f83f5dfe309c, 0x2327609c041fbcfe8, 0x30c285239ce34e9ee, 0x30068013f824071b1, 0x3026831c0a1fe9021, 0x303484bc0ee008fdd, 0x326f31cb056701087, 0x2fec7f0bf6a102bc9,
  0x302c7f6ce29fa9043, 0x2ff181abfa2078ff6, 0x2fde8093f96057046, 0x30af833bff5faf015, 0x2ff080fc042795103, 0x22d58b794c457909c, 0x29ee193b04e0b252d, 0x32038614291ce71a7,
  0x22cd59b14e58331b1, 0x30ce3483068a6c92e, 0x31047ec3ff96c02cb, 0x23810c9c70cdd2a17, 0x25904dfc729726bc9, 0x272137a0d0cee6495, 0x2c1c1a71c6966ebeb, 0x26383359b08d6e26b,
  0x313381d431401303f, 0x23e502d8ff95c499e, 0x26c235309a983b017, 0x30c500043ec42e64f, 0x23c402d405d4c903a, 0x248451b09b54c2ab0, 0x2b925bb14dd83c22d, 0x2043004c0fe1f7282,
  0x31808b6993874685e, 0x30dd7eb40ea18b16e, 0x226a60e9a9c5f9388, 0x23e52422d255c499e, 0x23c47fbaac445a05d, 0x328232a2e4864ac1f, 0x2fec7ea4101fb50fb, 0x264e1d1a178086fe1,
  0x30dd7eb40ea18b081, 0x296d0a80e021166d2, 0x334a3ae926d2cc160, 0x29db9e9cb41ff474a, 0x2c1e9614079fe7068, 0x28b986514e1662537, 0x2b377fc9c395c29b4, 0x253938d1ba02cac20,
  0x30ca05cc43a39f26b, 0x2ff93872b853688b9, 0x253938d1ba1842b37, 0x20b9887490dfd326b, 0x2fe00b13ff18410ca, 0x2c2259bc039ff2fdd, 0x200087e0e05724539, 0x22bb4c42e54e40baf,
  0x2c213bc11a61a2b98, 0x2ff64a8a31a6326e8, 0x30467f8c0d5fd103c, 0x2fe51938488e82476, 0x2ffd7ebc055fbd012, 0x23811931ba5846a17, 0x302c86c4c640010fc, 0x2ff181abfa2078ff6,
  0x30127f2c0adffd046, 0x2fd87febf5e02afde, 0x2538374058d848a17, 0x2baf167c73e4d6324, 0x2fe87f03fda098720, 0x2ff97f2bfd1fe2fdd, 0x306782d3f5e01cfde, 0x309c18ea919fe1010,
  0x2b9261285906349ee, 0x30407ed43ee504654, 0x303a862c205fd8fd4, 0x23808459b4a1bafd6, 0x304c29cb08864ac1f, 0x2ffa6121ba58471c9, 0x33887f9ce1d3b717a, 0x3235851c766649382,
  0x29f735b2ae661d110, 0x232429c309983826a, 0x21697f4c3f0702b93, 0x2c24374b08e099081, 0x33875f5c9b60ecffa, 0x31045b00b2dfbefd8, 0x2ab782740ba041136, 0x30fb0029914c82c27,
  0x30c57ea3f9e080fda, 0x316c8b746022db03a, 0x31988eb3f8dfad156, 0x308b369437610337d, 0x20184280db9faa380, 0x204842600fc42d218, 0x265546118f073c86e, 0x2c26192af25724c25,
  0x2ffc3a3455e690538, 0x30467f8c0d5fd0162, 0x2fd780abf793068c3, 0x31738081dcc928ffd, 0x322819328221a0ff0, 0x3063882c626401295, 0x2b4f85bc0984d6c1c, 0x266b29cb0a0486484,
  0x30817ea4101fb50fb, 0x2b926110e021166d2, 0x21627fe1d1a2af348, 0x28c38233fc606afe8, 0x2ffd7ebc055fbc983, 0x30101928520ee6494, 0x23265044341fe1173, 0x31058c4c80252b228,
  0x30b781309ad839063, 0x2163614890c908b4f, 0x2fd48203f6a1f6005, 0x30dd7eb40ea18b081, 0x25396140e021166d2, 0x2fe87fb1ba584704c, 0x30677ef3f94648c24, 0x2c2a613c292407010,
  0x303f87d8014d8426b, 0x30c58b746022da009, 0x2ae24cf4375fad03a, 0x222d02e8f94908b49, 0x205b6158f11feeab1, 0x28a01e180021f626a, 0x33ac137817d5603c4, 0x248111591fc4553c6,
  0x29a224288b490622c, 0x2c2c4d491f134a26c, 0x30c500043ec00a6c2, 0x226b6154375fad03a, 0x2b4f85b81720b6c2b, 0x2fda87dc910486484, 0x2fd681d4315fa9040, 0x23808459b4a1bb081,
  0x26e9611c130a72c28, 0x33875f5c9d1ff4c29, 0x2c269379b09858fdf, 0x266b617052226c324, 0x30407ed43ed726b61, 0x303a862bf52086fe7, 0x2fd67f1c0de019244, 0x25396140df4da5081,
  0x232461340bd0f438d, 0x211f10a80c042602f, 0x274123b45b234c951, 0x210d23d4df4ee4496, 0x27b80b29d1e56d027, 0x2c2f3984619fda749, 0x2fda87dae4ca70163, 0x3244862bf9dfa9040,
  0x2ff17fb420607500c, 0x2fd77f28df4d9b046, 0x30d07f8419e05effd, 0x2171861480c648c26, 0x2381320b0c0d16666, 0x25371660594dd0325, 0x2fec7f3bf68c70003, 0x30c57f9bf6e232fe1,
  0x236b7eb3f8e06f03a, 0x242653019151caa60, 0x221853a88192ba13d, 0x26671d749521cca87, 0x297f0b8a5b42a1032, 0x276f25a1d74937047, 0x270f59bca36694ff9, 0x315889a4c8938874b,
  0x2b7e7ebc43200305a, 0x30c0992c0fa03e0b5, 0x29e8597a7e1648445, 0x23813b3b0c45544de, 0x25371660594dd0325, 0x2fe1821bf9dfb50fb, 0x22cb88cbfb0e40baf, 0x210d23d3f61fccb60,
  0x264161840324890c5, 0x312c8d1af066d27b8, 0x301f81d3fcdfb7352, 0x213d8e5c30a64aff0, 0x2ff9823c0ca1cc95d, 0x29230592df4e1eb37, 0x33c8891430219a4dd, 0x339599f4ead23e9e3,
  0x2a3a47c28989b2264, 0x23251c0b0c883ab08, 0x26c329b8b302c46e8, 0x2fec7f0bf51fb50fb, 0x2c317f9c911fb6fd9, 0x2b37387420254f194, 0x31fd26f2cf24ce6f5, 0x30e5059412883f25c,
  0x2a4382c448651333f, 0x26c35c994dca70c33, 0x22cb7ea3f85fb50fb, 0x2b369220c9d378b60, 0x326d83b3fe985e2cd, 0x31047efc6b8e83310, 0x2ab782740ba041136, 0x237c5a08e05864324,
  0x327688146a0cbebf1, 0x2b9329bb0d0e51001, 0x30407f3bf6a1f66c3, 0x2fe37eb40ea18afd4, 0x30818bc40de019244, 0x2c2e5b00b2c64e9bc, 0x31418b4448228a66b, 0x2c233740b30a70c33,
  0x21647fd1b346f9162, 0x297743dc408cbebf1, 0x216561a9ca24ed001, 0x2b9338d885843021a, 0x2fd47ed00100066c3, 0x23810dfbfadfb7081, 0x265f5f8c4da0d4fdf, 0x297743dc40864e14a,
  0x253961b1ca24ed001, 0x2fe77ed43ecd86b93, 0x2c347f0bfb1fa9040, 0x2fe37eb40ea18a537, 0x30818bc40de019244, 0x3145335b0a26910ca, 0x2ffc61ac5062d1120, 0x308b366bf75fc0162,
  0x2ff94c1a30e2bc380, 0x29be87c8c9c29500e, 0x31fd80d1ba58464de, 0x30fb361ae4d86e41f, 0x3081821bfb1fa8fda, 0x2c342968b8ca562e2, 0x216361794e586c537, 0x2feb7f33f6464a90a,
  0x2fdf2c78c960d104b, 0x2a5026f292603d011, 0x252f52894cd49e531, 0x2b0959d8589870714, 0x2fd47ed14d97d4538, 0x3081166acd9fd8fe1, 0x20b520fc6b9fccfd9, 0x25904dfc0f8702b31,
  0x30588709c6c69d33f, 0x2bea29c30e5487289, 0x31cf87e1b0ca60536, 0x30812c78d320862cf, 0x2c3892e47f49bca49, 0x301229624ba078162, 0x26c361d122170a2d5, 0x2fd47f0c101fb50fb,
  0x2c37840c911fd9043, 0x22e62988b9676eb93, 0x25371741dcc92a533, 0x2c392c78d317d6721, 0x30d11c0b08a194538, 0x2bb983b3fe8d9b06a, 0x301a7ec197d7e32e2, 0x228f800c2260e5102,
  0x2ff019326f9fae4df, 0x32d42969dcca56772, 0x26be162ab463b5356, 0x20b28128b094866e9, 0x20b51661c68dd0c3b, 0x30251612df859f1cf, 0x30fb8e3ae498780b2, 0x30437ea3f85fcefda,
  0x30c57ec3f9a0352e2, 0x2fe37eb40ea019244, 0x3145335b0a22f1037, 0x308186544822d1141, 0x253317314c45cb3b7, 0x2bf18354344702c22, 0x301f7ebc00620465f, 0x277319321ee68eff0,
  0x26e935f476a5a852d, 0x237d26e9bd187ac3b, 0x301a9713f85fb51c7, 0x22859b7ac54871106, 0x27434da86ba064645, 0x28f826a13789bac3e, 0x221810d05946fa65e, 0x2fda31c000ca72216,
  0x3102870bf85fd8fe7, 0x32e288a407dfaf001, 0x303781d431619501a, 0x2b2f153bf55facfe3, 0x2c3d482a78d23c45c, 0x33503220a126be6f4, 0x32779d519051cb0f2, 0x30f05888999362183,
  0x2fe592a4b261772b5, 0x33b6857a7143853b5, 0x241880ac1d217329a, 0x30a68dc4809ffa900, 0x205d61fa90a13d148, 0x26c243d1adccbc6a6, 0x31688a0bf9e0f6424, 0x226a53242ddfc7120,
  0x2ad712b44cc908a55, 0x30fb35f816d880403, 0x28ce20309a9856000, 0x25390b11dbd88209a, 0x2fe77ea410dfb50fb, 0x3244862bf86232fec, 0x30377f1bf5a07500c, 0x31208a299ad851178,
  0x2fdb840bf66283168, 0x31620dfcd21724c3c, 0x301a971197d7e237c, 0x2fd7800c408a562e2, 0x25333bb0c990f6ff0, 0x27749a3407ca5a2e3, 0x31da96a3f61fcc52f, 0x31168544094dd26be,
  0x26b6569137587d30e, 0x26c361d432a03d068, 0x2c4094ac27a1a10a6, 0x216235330fc0b905b, 0x334497c4702584966, 0x229d16483c858e0f1, 0x22ca522936453c4d7, 0x216262126c89b4a3a,
  0x2fd47f3bf6a1f6539, 0x2fd681d40324890c5, 0x266b61445e206efe3, 0x2fd589045a2283145, 0x30098053f6dfb3081, 0x31620dfcd21724c3c, 0x276f620c6f249e37c, 0x339d333077a64528d,
  0x285e0214ac442604c, 0x220f5378e888506cf, 0x25390b18e04852c43, 0x20b9887473e1f8003, 0x300e7eebfe5fc10ca, 0x30107ef3fa20350f9, 0x316f881c04a079220, 0x2ff48cfc19dfcaff6,
  0x312c81a456200d05a, 0x2a610f5bfc1faeff1, 0x265f1d3cad94fe214, 0x2a15193302064a115, 0x30a8374a31a5a84df, 0x22ca521445a219025, 0x226648082b49b8c12, 0x30fb29cb110830b11,
  0x2fe17f63f52080fda, 0x2fe37eb40ea18afe7, 0x2fd58bc40de019244, 0x3145335b0a2195081, 0x216262145062d1120, 0x2fe081e40edfed034, 0x2ff47f8bf7600cfe8, 0x2fde8093f946fa6cd,
  0x3010881c19e05efd7, 0x2ff938606a2258ff0, 0x316f8cfc16a01d158, 0x2429621c06a1f3220, 0x213d3228e1d4ca995, 0x24df50a8c99810325, 0x30258541ba518d2d4, 0x228426e304a22d10c,
  0x321a8dca410872b15, 0x31691642914cbca42, 0x2b2c218c7bd23a0c7, 0x2c4553399704fb2b1, 0x2fd48203f6a1f6163, 0x30c59224130a72c44, 0x26cd7f8bfa210303a, 0x3010817bf5dfbc37d,
  0x23246121ba5846ff0, 0x23256232aba1490c2, 0x2fd47ed43ec702644, 0x2c440b1b115fd8fe1, 0x2b368d73f99fb2539, 0x303e93c3fcdfb62cd, 0x213d3b3b0c670f081, 0x303289f439a24c95d,
  0x21b237aa81208f00e, 0x2fda87d8e04cbec47, 0x2c457f63f85fa8fe7, 0x2fe67ec94e5888163, 0x2ff37ed8b3566d1ae, 0x300a873c02607d278, 0x303a8629b0d875135, 0x30378064911fc6fd6,
  0x33378b4c72e103178, 0x30a38eccc9064ac46, 0x26b655ccc3a221235, 0x266b60e44cc4d49f7, 0x312081345140b63fe, 0x2a3d242295616f141, 0x2381161b1213964dc, 0x2fe17ea3f9dfb50fb,
  0x2163622997d88efec, 0x31ae7f33f64a72c44, 0x32787f9bf6c59ab36, 0x303a8629b0d87503e, 0x30378064911fc6fd6, 0x3235851c766103178, 0x29f735b2ae661d110, 0x23fe335b07226626a,
  0x3168890409a28a05b, 0x248452aca5e16f141, 0x2fda87d8e05892256, 0x2fec7f0c10dfa8fe7, 0x2fd929cb1102c6c45, 0x2b367edbf6235cfe6, 0x300c92240ea18a2cd, 0x2ff3840bf59fc7037,
  0x303e5b00b2e4f1387, 0x2a53161b12021a47a, 0x26416181d9d862324, 0x27b89a94498c88c46, 0x24dd491c4fa1e4749, 0x24de53dc03a4ef186, 0x312c8fec39656b1a3, 0x21508914cfe337254,
  0x275d24dc6e20b096d, 0x2915070cd2858c9a3, 0x21c5382911138874b] : List Nat).map (expandReplayWord 5)

def c_S5 : List Nat := c_S5_0 ++ c_S5_1

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem seg5 : ∀ a, EntriesSat a c_B5 → EntriesSat a c_B6 :=
  checkSeg_sound c_B5 12 c_S5 c_B6 (by decide +kernel)

def c_S6_0 : List Nat := ([
  0x2fd47f3bf6a1f6c4a, 0x2fe37eb40ea18b081, 0x2c448bc40de019244, 0x317a7fd3116098539, 0x30bf1be45898929db, 0x30018a2c408cbebf1, 0x287b7ebc5062d1120, 0x2fe17ed474895a977,
  0x237d6262f9ca70b36, 0x30407f0cd80d22639, 0x33bc0b1a02a582fd4, 0x30393489ba589a711, 0x2c4a8e942042d2fe9, 0x2c221c0422d898638, 0x2ffc3a3455e690b92, 0x29514630c99846162,
  0x2fe981c9a4589c122, 0x30818e902e621d243, 0x2380845b130c70c4a, 0x2b863844d21724c22, 0x21627fe1d1a229157, 0x312c7fa4019fc1034, 0x301a87cc16a2b0ff9, 0x30258544430dd2c4d,
  0x2c1226e89be61d116, 0x3039869a59cdfec4f, 0x2b7617f26f83a0000, 0x2c503939d58951159, 0x32e184dc0e61a66e8, 0x2ff07ebbfc5fd8009, 0x2fe08073f763a5059, 0x301281e406a1f2ff9,
  0x30677f2bfda2df103, 0x2ff48083f79fd109c, 0x271a6109a4589d05a, 0x30584c1a30e04b10c, 0x2e738d3aadc64ebbf, 0x2fe37eb42922ef0c2, 0x32278ebc7fe3331b1, 0x21548f9c7c92cc160,
  0x20f197c1bfd89e96e, 0x22ca4d18b241e42c7, 0x21c8383112d22c0e8, 0x24a08c3adf85ea9c6, 0x2950192b144e4875e, 0x295d4b6a5552ee10c, 0x2fe729ac7a4e92975, 0x21343201ee218502d,
  0x215a32a054214865c, 0x2fd67eabf7238663c, 0x2a67437a30a362fe3, 0x204a9d9475a2da215, 0x2218002c6622dc21b, 0x236e9bea14403116c, 0x20b984dc0e61a6c52, 0x31d2348b139fd914f,
  0x30357f43f82078ff6, 0x30467f8bf75778752, 0x30157ef3fe6024fe5, 0x30677febf5e01d315, 0x24a48b9c0421f3103, 0x322080d4341fe0954, 0x28c6086a250dd0c50, 0x232652e8c958a2951,
  0x2bbf94ac8a2401189, 0x271b461c18e700982, 0x228f900c2260e5026, 0x2a439938b1559a4df, 0x21697f4c0e4702c53, 0x29db9e9cb41ff4c52, 0x271b62a06fce34c21, 0x21698da40fe072162,
  0x30888ddc5898a7081, 0x2fdb7ecc0326cc007, 0x324e80dbf8dfad0bf, 0x2bf18b445162f1037, 0x2fd7800c40a24065f, 0x2feb19321ee282ff0, 0x331f5691a4589cfdf, 0x3136361b0d625026b,
  0x30e67fba57577f036, 0x3047242895a0651ee, 0x26b54f2c6104d8a36, 0x248793ba5d426b0f2, 0x32535ee9c7a4a4765, 0x295c62a869139873f, 0x2fe1004c0fe072162, 0x32e27ecbfb229efd4,
  0x30728449c6d8a901a, 0x30888ddc5898a7081, 0x30bf7edc0326cc007, 0x3037927406dfc6fd6, 0x265f5f8c5a228b178, 0x2ff07ebc006205120, 0x26916270c990f7141, 0x31d27ea89ae63ead2,
  0x30478191a742810e6, 0x335085dc611362aba, 0x33aa7f292153270f2, 0x211792943c20cf277, 0x21a49dac94e592698, 0x301283a497676c9cd, 0x26b409ac342206ffd, 0x2adf02dacb654b295,
  0x32013610f9204c8d2, 0x3327162ab349be28f, 0x309b81c85898aca43, 0x2fec7ea453c0132e1, 0x313c8ddc5898a7081, 0x2691627001e3ef041, 0x26b65694d99fb31d2, 0x2bf19713fadfb701b,
  0x2fdf85fc93a01865f, 0x3178800c0de20501a, 0x31688903fc228afd7, 0x2c5419321ee6ad141, 0x2bbf4ae31552572b7, 0x2ad1993937cf34982, 0x2fe77ea3f6a4f337e, 0x30818e93f85fd9040,
  0x31bb8b1314cd22c4e, 0x216262b108e1e704f, 0x30357f43f82078ff6, 0x30127f2c695fe2fdd, 0x2fd78b54055fbd184, 0x306e80846c6207067, 0x316f8cfbfc203f173, 0x301a87cc4520eb220,
  0x3189193302064aa0f, 0x320035a04d4d30117, 0x2ae602eb0560a9228, 0x2fda0b19a418b105b, 0x32798373f79fd1043, 0x253115e42bdfcaff6, 0x252d16acf2a02503c, 0x301581acb6ca6c92e,
  0x2ffd8231ab05df202, 0x205c82dc5f46130a6, 0x322080841322df103, 0x2ff07ebbfc6139067, 0x2e738d3a69233f059, 0x26b416c46c61490c2, 0x3203992c07cd302c0, 0x2bc993798e582b380,
  0x2fec7ea4101fb527a, 0x30818e941324f2fe1, 0x2ff47eec019fc1034, 0x280a31c3128d20c58, 0x31587fcc4b070108b, 0x30f9374b08e0b500e, 0x3116812c2a203510c, 0x2c5a60913744df30e,
  0x20b9887490dfd30fc, 0x3279808c12dfb327a, 0x300a804bf6235cfe6, 0x2c4a840c74a098fdb, 0x33871c0422d898638, 0x2b60165c39e26aff3, 0x212081740fa209278, 0x33889922e4d84c325,
  0x323538ba8261471d9, 0x24dd137cc3a46f110, 0x29f735b2ae60e9134, 0x2ffd800921547a26a, 0x205b1ff4341faf133, 0x2322604409a5a6ff0, 0x247c51ba5b82a70b7, 0x26af17a2b38491291,
  0x326b3b38c918b63f0, 0x30a57f8453c2d2fe9, 0x2fe67ecc9ea4f3059, 0x332580fce1e1031ae, 0x269d5744130d22c5a, 0x32678731bd565f15d, 0x265f3a6b170e87032, 0x2fd47ed14dcd6e325,
  0x2c5a7eb3f8e05afe7, 0x301e8343f664f4691, 0x30107efbfae02304b, 0x33808d8cb6e14906e, 0x31ff8ccc5de26d26f, 0x31f24b3058244f1d7, 0x21543538bf23e72c2, 0x22f49489ab955096e,
  0x2639739197c006c5d, 0x2372216c10620303f, 0x267621587c62d2a58, 0x26f910a94ea3de424, 0x2fda31c9d9c84ac5e, 0x2fe77f0bfb229efd4, 0x219080dbf664f5081, 0x30888d3b16c70108b,
  0x307c62ec309fe0007, 0x31d28d73f9a4f2004, 0x338781f49e1fe6fdb, 0x30a0854b17264b01f, 0x31b990d4334de9050, 0x3068348b16a1811f0, 0x2a8b100c04609701e, 0x221529d29b841b1f2,
  0x221237c99387491f3, 0x202f4b305812dc154, 0x266b1c84b0a52287b, 0x2aa83538bf0d5e2f4, 0x29a3993937c50c69d, 0x2c5f49293714f62c8, 0x2fe77ea3f68c72767, 0x327993d3f8629efec,
  0x2fdb8e946b9fccfd9, 0x23808458642037081, 0x2c5a9c3c0fa4f0ff3, 0x2c5b992bfc203e691, 0x2fdc947c309ce71a7, 0x30a0854b171fc6fd6, 0x307c62ec300de9050, 0x238f54548d98bc004,
  0x2a018d313753d266a, 0x24df1434c82710b93, 0x2639335b1814f7327, 0x32797f0bfb1fa8fda, 0x30818d73f99fb327a, 0x33871c0422c32101b, 0x319462fbfcdfb71d2, 0x26f559b9c3a1012a7,
  0x32db8373f7a189267, 0x2a53890c39607d278, 0x269162d46fa51e324, 0x24de53dc6989ba9e9, 0x2a769c44531726a01, 0x2fec7ed18e400ac61, 0x266b6303f9dfc2fd4, 0x31ae7f33f664f5279,
  0x23808458642037081, 0x2c5f7f9bf6e3a5387, 0x2b37387420254f194, 0x306e7ef43124ce6f5, 0x3121872c0fa4f12db, 0x302d8524040648a53, 0x319b482a78dfacfe3, 0x32278ebc66626b00a,
  0x23a98f9a9f84251f2, 0x24df53b9add8b865e, 0x292458409bc9b8a7b, 0x2b2614bac5050a2c7, 0x20e882c245c89533f, 0x2fda31cb1893f82cb, 0x327a7f3bfb1fc2fd4, 0x2fdb8d73f99fb3279,
  0x308b0c842063a501b, 0x2c5f81f49e1fe6380, 0x2b37387420254f194, 0x30c4890c99e1ca6f5, 0x3010816bf78648a53, 0x2c618523f8dfacfdc, 0x30f252c0dc800505e, 0x21fd21219d88561f1,
  0x20041c08b08e9ac63, 0x30d587d46d207f35e, 0x2fe67ecc9e64f42cf, 0x32787f9bf6e3a51ae, 0x30c595098e58c503e, 0x29239a9190586100c, 0x303781d13794f64dd, 0x3010348b169facfe3,
  0x265f5574b6e14906e, 0x325293b49de3510f2, 0x297509a44fa4a7126, 0x26f559b9d9490f00e, 0x33805ee9c78d6ca77, 0x270c0d4497139873f, 0x22c4521a47085b289, 0x20041c08b098c80c6,
  0x30d587d46d207f35e, 0x2fe67ecc9e64f42cf, 0x32787f9bf6e3a51ae, 0x30c595098e58c503e, 0x246f9a9190586100c, 0x3122896468d783369, 0x30a0854b18e72b1b8, 0x31b98f84334de9050,
  0x335e0020e058ca9a3, 0x314f167c3561f4fe9, 0x303a86298e58c4fe7, 0x2fe3950c9e606f00c, 0x327a348b169faafd6, 0x31ae7f34046096fd9, 0x26416183fce3a4fdb, 0x3369237c0fa6a5278,
  0x2c649e444b2346bc1, 0x311038ba8261462c2, 0x2ffd800c1d2269237, 0x2ff080fc34214cfd7, 0x332533305c4d7c309, 0x23ae9ce89ad5810c2, 0x274d62e13793c4a86, 0x204e10981325e5169,
  0x303234c099e5e6217, 0x3047925455a73d337, 0x20357fca9d84152b1, 0x23948602198074865, 0x21509069958732655, 0x205b57325b82a896d, 0x334a8134a44eba49b, 0x32015588f1cd5e2f4,
  0x23ef5678fc138874b, 0x3158136817a72e8bf, 0x2088242892c906249, 0x2b2422291fd3b8273, 0x2a16138a8a89009a5, 0x2acd1231ab052826e, 0x20046330fb117a081, 0x2fd993d05a5fd335e,
  0x2bf11be45898cb081, 0x3276800c6a220465f, 0x2fe99af1c3d8ce728, 0x32a193c8b3e1ab0fa, 0x2c627efbfadfb327a, 0x2c667eb40ea18a639, 0x2b9324b469a1ba004, 0x2fdb8e946b9fcd388,
  0x32787f98e01001081, 0x3135805439e01303e, 0x30e537aacdcd22c5a, 0x306e7ef4312243267, 0x2a7b26fa9de4812db, 0x2a43944ace851a4dc, 0x290e07824581ce2c4, 0x229758f914d64e44a,
  0x2c68575193c53e657, 0x2fe18a785a5fd335e, 0x303a86298e58c4fec, 0x2fd993d1a458b4fd6, 0x31ae7f349e5fbefeb, 0x2c66950c2063a4fdb, 0x2ff386e8e01000004, 0x303e5c9925a4f11a6,
  0x300189a1c3d8cf388, 0x30c2992bfc203efd7, 0x305085042a58b9320, 0x22868f8430219a6f4, 0x2a4326e29ee64e4df, 0x2c6921f2ce851a92a, 0x2c68167c90dfd326b, 0x2fe67ecc9e64f4325,
  0x2c5b7f9c749fb71ae, 0x313e992449a704767, 0x2fda635115e01d0a3, 0x304c93cc205fcefd4, 0x26396313f6dfb327a, 0x2c697f1bf5a0750c5, 0x265f5f8cd986f9162, 0x300181bc40a0190bf,
  0x31207f84515faf178, 0x2000809a1ee283168, 0x22c226e31b2364c6a, 0x270637f0b301664de, 0x2a52167c35613671a, 0x265e636cdf93d492b, 0x32599461d9c1664dd, 0x2ff781b04325c6327,
  0x270f22c2cbc54f0b3, 0x31ee82a4626355137, 0x2b6c34e31b84ad1b0, 0x213f809c7e864e37f, 0x30c43a6924a57495d, 0x2e7210909ad8de71f, 0x2c704e188516933c1, 0x306d95627381664dd,
  0x2fd7800bf52026fe7, 0x2fdf7f5c01dfb0fe6, 0x2ab7817408209d01d, 0x2ff781b44161ea326, 0x304b8ee43aa03d068, 0x303d859ca66257011, 0x265e636c192018fdc, 0x300d8b4c72c6fa1d8,
  0x32d221ac7bd62a284, 0x223c8711a718dcb6d, 0x2c7163789a9584485, 0x2fe1836cab139c2cc, 0x2fd7800c04e29efec, 0x2fdf7f5c99603d068, 0x30077ec3f9a09d01d, 0x30b31932ade05d020,
  0x31888adc0460971c0, 0x321083243d61a30a7, 0x2c7026faada07d278, 0x29e28518b098d84dd, 0x24b289bc9c22206b7, 0x276726f82d4e1cc72, 0x313785984325c6327, 0x26b715546a965e45b,
  0x306d95627398e616b, 0x2fd87f33f9dfc3013, 0x304e80ebf7dfd7007, 0x30f51932ade05d020, 0x301e8343fde06d105, 0x3011825c702167265, 0x30ea868c29e31115b, 0x32108324a662571dc,
  0x2fd7800c031fb903d, 0x2ab6829c148598c71, 0x3292495ce926d1057, 0x20ea33583723b12f8, 0x31a081b993c1e8657, 0x31c838731c923e0fb, 0x22568d847ba0a914c, 0x20030b2a73c59ac74,
  0x2fd47f3bf8602706d, 0x2fdf7f5c99603d068, 0x30077ec3f9a09d01d, 0x30b31932ade05d020, 0x31888adc0460971c0, 0x306487ac4161a30a7, 0x300a804858d7a5210, 0x305755b414e0a503d,
  0x32f894924ae749368, 0x265707519ac1b91d8, 0x2be38d040dcc9e0f4, 0x29b55fa8df43ae6f5, 0x2c6e34e86c601b106, 0x3259946273ccbcc75, 0x21d77fbc0d9fa932f, 0x31ee82a40106fd08b,
  0x306d95631d84ad1b0, 0x2fec7ea404dfc2fe7, 0x30648063f7207b14f, 0x2bd2834412dfd6fe6, 0x30117efc841fb0163, 0x315b80ec29e00f01e, 0x302e81043aa4cb12b, 0x30f58598c9956f04e,
  0x3188868c772533105, 0x22cd63a27398e71c0, 0x2c7526faada07d278, 0x300d8e58df57e265e, 0x269d0d8c01136aaf8, 0x24dc6362db18dd327, 0x2c7721aac54509075, 0x304083d800c2c637d,
  0x2c7862ec5aa34afdd, 0x2fd47f3c1b4008327, 0x300c7ee40f60c9013, 0x308b63b8589ff8c76, 0x29510909a4555437e, 0x265f63c8468634987, 0x237f2429a74d5b32e, 0x2fdc7f3bf520f6004,
  0x2a288b4c72dfab00c, 0x28641ca4cde3de654, 0x203610a80d54e8395, 0x221a002909c40c217, 0x26ad02e9a418f46f4, 0x248535b9a64d6a69d, 0x2fdc7f3c1ec00837f, 0x32a582a3f59fc700c,
  0x2ae2241a76cc72c15, 0x225632fb1e606e47d, 0x297a8fca318806ad7, 0x28e592c2af07bc8ad, 0x328755c889a1e4641, 0x205b13927fd1503c0, 0x30438368010640c7b, 0x2fec88cc04dfa8fe7,
  0x30640b13ff18ecfe1, 0x308b63bc031fb903d, 0x30218034009fc037e, 0x31e6813418e050ff4, 0x303b8023f75fc6fd6, 0x2fde7f40c9d8f1097, 0x30ce34831ea10f034, 0x302e810401dfb0ffe,
  0x29887fc40ce04f14d, 0x32f29024a5e26626a, 0x32dc81b98e58bb39e, 0x32f35430eba6f3378, 0x31697eaa9d841524a, 0x22170274e763df337, 0x239943300ea563156, 0x26ae1f82b38496656,
  0x312b808c61d38c1c7, 0x32215b0ac88646153, 0x31cb8c4456ca708ef, 0x301581abff608d210, 0x214e8c58c7934915d, 0x33b883aa5fc2de96d, 0x20b35be427a29122c, 0x2a10812c2a203510c,
  0x311659391325244df, 0x229616583a2647058, 0x24d84fb137452e4db, 0x20ab164a6b9202a2f, 0x22cc05ab1f148a2c7, 0x3043809bf9e0da004, 0x2c767f64465fc2fd4, 0x2fdc83240f42c4ffc,
  0x31e61bf422d8ef00c, 0x303b843c0d2008fdd, 0x30218034009fc1097, 0x2c7a813418e050ff4, 0x30ce910ad85644690, 0x3020817401dfb0ffe, 0x2c7b80ac0d4a708ef, 0x31489dc25b429e320,
  0x31c44ac844dfcaff6, 0x232763c3f8dfad0b9, 0x3033813c535fbcfe8, 0x329789989a9310ff8, 0x263962ece7a5e5204, 0x23ae9bccde25b9037, 0x2a76105492a5e6a86, 0x339d8f7ccde2d2fd5,
  0x203a958c55842e04e, 0x2ace1259958732866, 0x31874e3071cd5c3f0, 0x30a890846222b7011, 0x244c949137d421025, 0x20e882c438622cb27, 0x24dd14b936c52c2cb, 0x228237ab0489b09f6,
  0x200416631f4870b14, 0x2fd4821c04dfcf06d, 0x21627fe31d9fd8fe1, 0x2c778063f720c903d, 0x30047eec7986fd08b, 0x2fe084bc0ee10f034, 0x30287fa408600d002, 0x2b2234831ea04d063,
  0x2fd87ff433a442b61, 0x2538477c08205d007, 0x216719031edfaeff1, 0x301581ac45238a977, 0x2ff68a44ee12da14f, 0x30b98e22564226fe5, 0x328587282ca094c7c, 0x22c5070466e243122,
  0x2c7e4d1c6e058e0e1, 0x2fe7821bf520da004, 0x2fd67f1c0f5fc3013, 0x2c768064191fb8fd5, 0x2fe081dc0d02c4ffc, 0x2fde7fa3f7600cfe8, 0x30048f30dfa116c77, 0x3028810c00a12f087,
  0x2c7a193b1e204d063, 0x2ffe5b0ac8a19c690, 0x302e810401dfb1221, 0x3033813c534a708ef, 0x28bf04209a9310ff8, 0x32049bc4a5e5b9133, 0x32f28b498e58bb379, 0x31ef81baa1875d39d,
  0x32f310b813a73d337, 0x2a761054ac6495156, 0x224b32b0e650cc03a, 0x22cc63e9ab87e0ace, 0x2a10059aab60a7052, 0x253905a858d8ff04a, 0x2fec8203f5265e4df, 0x31a51be4239419013,
  0x2fd47f0c1b665086b, 0x2fd681e80118fd013, 0x25384cec14e0a5064, 0x2ffa63f82d20aeab6, 0x2fdf9082fae4db076, 0x30dd868c76214f025, 0x20b50b2b2041b9072, 0x3064994404dfd906d,
  0x32102c89a9dfd6fe6, 0x30a738d30ee4e4fdf, 0x20b529c9c699042ea, 0x2fec8a7bf5202706d, 0x2c7f0b13ff1903064, 0x2fe08033f75fe84df, 0x31468391ba1877328, 0x308b3f2a6a661494e,
  0x3028802408600437e, 0x3026993c18cd22b22, 0x2c83566c804588a43, 0x2fd47f3c1b416a539, 0x2ffc640c04dfd9040, 0x2fe381e80118fc162, 0x326a5c94b55905064, 0x29824d42f62067027,
  0x2c84435c6946f908e, 0x2fe17ea3f9e0da0b5, 0x2c7e994453dfd9013, 0x2c818323f8e07a004, 0x2c837eebf802c4ffc, 0x237e358164137e539, 0x298f8024009352982, 0x298786d4e020489da,
  0x22c25251c6c69c31a, 0x2c8514793793c5089, 0x2fe1809c1b42c6538, 0x304a6423fa1fe2fec, 0x2a9f2c826fe0c80b2, 0x271a1bfb2186b870f, 0x30137f3c1b42c691f, 0x2c85890c66dfd8fe1,
  0x2fdd7fa3ff608c538, 0x2c8481a40edfc1006, 0x332826faad816504a, 0x2fd67f1c0f4008c7e, 0x300284bc21d352982, 0x338081240a2009021, 0x216e8130c6930f063, 0x322c31cb05640297f,
  0x2a0784f437458aacd, 0x2101163268e49a2cb, 0x271a1be89a80bac87, 0x30407f3c1b42c62c2, 0x2c7e809bf51fc2fec, 0x303d3330779fe8004, 0x2fe032a070a00d1a5, 0x263c0e5a6b0ea3184,
  0x26f910a811d0de8c2, 0x32f35430ec6592212, 0x33288b53f76743034, 0x20b28253210d2280a, 0x32017eb3f8c9beab6, 0x2a5295924aa6fcacd, 0x29db0dd19ac51a4dc, 0x3159913a6f9543199,
  0x21c687547ce03d1f2, 0x2a2d8c38c842bc9c6, 0x2a22895c772022326, 0x271a35bb2202ac6ae, 0x2fe182041b42c670f, 0x2c84832404dfd8fd4, 0x308e643439416504a, 0x30077ec3ffa3be37c,
  0x2c85348a02a651020, 0x2fde7f42e4c5d2538, 0x32078bb2db65a4a04, 0x301281e405606b121, 0x305426faad9fcaff6, 0x31f9911816a02ec87, 0x213f34e8f6515a97a, 0x23204f7163c684327,
  0x2a5b4b6853ca6c9be, 0x26ad4f34ee271026e, 0x269d02d89a99122ef, 0x2fe1836858d23e327, 0x31218cdc879fd9013, 0x2c847f2bfd8a70c85, 0x332826faad816504a, 0x211713825e8d32ae6,
  0x22c54e78b1d3a0959, 0x20ad85c8b293471c4, 0x269d02db228828901, 0x216348f9a40c72327, 0x319b7f6404dfc306d, 0x2ffd82314e190b121, 0x2fe57fb4c55778752, 0x30e299402ca094c84,
  0x248311d91fc475286, 0x3271953228265cc89, 0x322c24288b92fe172, 0x309e2402694d32a54, 0x324d55a89312b2117, 0x30b99a19a547eb1c4, 0x2b6425344892aa15b, 0x22c44d19bb05f11b8,
  0x271a64583b11f844f, 0x2fd4809c1b42c670f, 0x2fde7f43fb2080fe1, 0x304a6424ca0a70c85, 0x31765b6cb494080b2, 0x2ff15c30c162430e5, 0x308e64341909beab6, 0x2c888d29a4501437c,
  0x2537181963c6b66b7, 0x305b645480064c9be, 0x2c8c997321e40205c, 0x2fec7f3c1b42c670f, 0x2c85809bf52080fe1, 0x2fdd7fa3f79fd0538, 0x33280594129909034, 0x2fd67f1c0f4008c7e,
  0x31068729bd5409064, 0x326a5c94b55917176, 0x29824d42f62067027, 0x31a5348a0286f908e, 0x29be550c2fe74316a, 0x301e913c75e2b3199, 0x23210af47ce1d51f2, 0x318719328b538c1c6,
  0x205b64540463b9200, 0x2a22900ca6604d12b, 0x2690135017591b32e, 0x307b0b18df4cbe327, 0x33a181a404dfa9040, 0x23c73612b1dfe91a5, 0x222e4c1052a402ab1, 0x2a298ba89b40bc485,
  0x29be550c0ce04e273, 0x23f98ee43aa03d159, 0x227104809bc11e8b7, 0x306d0b18df991c9a2, 0x2fec8a7c101fc2fd4, 0x2538642bf5dfe3013, 0x30a58d544dce1ec8c, 0x303c7ef3fa202b035,
  0x20b28253211fbb012, 0x306481ecca09beab6, 0x232654c1978dc906a, 0x3054993c624d2280a, 0x31f9911816a02ec8d, 0x213f34e8f6515a97a, 0x31f0866c1d631695d, 0x20c7164268e4351b9,
  0x22734ea24541c491d, 0x22d93829110e1a42d, 0x2974245adf45e0b85, 0x322835a04d52d849d, 0x226e4d122f07d32a5, 0x2fe7836858d91e081, 0x303d00231fa026fd4, 0x2a9c387b2320c8fe3,
  0x30c14c10df991c31b, 0x306d162324130e691, 0x2fec7f0c04dfa8fe7, 0x2ffa64782ca094c84, 0x304e4c1c4a9fff274, 0x302e810401dfb0fe6, 0x2c7e80dc2cc64cab7, 0x30241bf20020c8004,
  0x30097fc3f6e0df00a, 0x26b74f209a97ff078, 0x31c57ebc006307270, 0x3011825c66e1cb114, 0x326580f41a231115b, 0x30a7994137d56d1c0, 0x32a63b72dee4210d1, 0x310c84f48b12fe172,
  0x303d9a1c9349b8c6c, 0x29a3495290dfacfe3, 0x228d48b03a25642ca, 0x22978ccac9c89466b, 0x2a771cdc89e3ae657, 0x210c9723fa60d6208, 0x2c7e7eb40f60c8fe1, 0x20b28253212650004,
  0x21647fd323c9beab6, 0x2fdb7f3406c6fc800, 0x3068804c12e014feb, 0x2fdf9083f61ff1024, 0x300780f41e202306f, 0x226a5ffc56e03b0a7, 0x2ab782740ba041265, 0x276e5bdc2ce54c326,
  0x31c08c443452fe172, 0x24dc636443213d22c, 0x2916073cf2c588c90, 0x2b2722548d521c0f0, 0x229731c89bd63e453, 0x311a575193c53e657, 0x3329295b24e34f329, 0x3329296b250ed8324,
  0x3329297b254eda324, 0x3329298b258edc324, 0x3329299b25cede324, 0x311a920b260ee0324, 0x311a000087593250b, 0x250d88d00025ca50c, 0x268d7f3c4680012e6, 0x2fe782f1c302c6c9c,
  0x303b7ea410202706b, 0x31620d448b86fe7f3, 0x306b809c1782cac9d, 0x2fdf7ec3fadfcd2e5, 0x268c8bbc70e03b007, 0x2fe782f18e4166c9e, 0x2fec7ea41ae027040] : List Nat).map (expandReplayWord 5)

def c_S6_1 : List Nat := ([
  0x21627fe3276232fe1, 0x328f1c04238fe722e, 0x26e90ca46922251fe, 0x30348073f760b4ff4, 0x2ff97f0456200d12c, 0x2a0459610b8e18c9c, 0x337b9bd13644f82cc, 0x2bd947c02e247f053,
  0x266a64fa8ea46a690, 0x32e57ea4101fcf05e, 0x2fec7f0c04e0d72e6, 0x322e7fa0589ff8c9d, 0x268c82d0e0211c7f3, 0x31d7947c7fe332638, 0x31f28ff25982c1227, 0x31a494b47ce22534d,
  0x26e90ca496d2dc154, 0x2724886439cebc4a1, 0x2c9e383cb64e9abd6, 0x32f894923e66d1057, 0x22cb0740b34171058, 0x29a316483c858e0f1, 0x30407f3c178c72ca0, 0x2fe17f6404e0d6fd4,
  0x27f39170589ff8c9d, 0x31a6335327c70108e, 0x2ff47f9c0ce04f175, 0x31fe059b27a51f05a, 0x31f18d241ca22501a, 0x2194166837233d19d, 0x22cc47c328548a6e9, 0x30588708b3e39e92a,
  0x305e05a8b15944a43, 0x306b809bf52080fe7, 0x2ffc64e98e59412e5, 0x23808471fce45c162, 0x244b48703c122c0e7, 0x29c60e41bf88a8706, 0x30118acc61d37c1d0, 0x26570aa43aa25701e,
  0x2656651aba8c9e160, 0x2c97297b2560bc0b2, 0x2fec298b25a086533, 0x32e6972c1adfa9040, 0x2fe110eb265fcf013, 0x21627fe3276235119, 0x23808471fce45cff4, 0x31a6335327e03505a,
  0x30727f9c0ce04f175, 0x22c29bf328859a0dc, 0x300e7eeacd88c92f6, 0x2b377fcbf823910a3, 0x228d8449a451b06e8, 0x2ca08fac50e2a64dd, 0x316c8c045ba2da639, 0x2a771cdc6623ad156,
  0x21602158828c9caea, 0x22192a0cd3667a966, 0x30e792d885800b296, 0x229c81b4d10d86a05, 0x314c26f2699fee4d5, 0x2a6282a1a9c543373, 0x30407f3c178164ca4, 0x2c93296b251fc2fd4,
  0x252f64a94c592c52b, 0x306b7f6410ca66c97, 0x2639650404e5cb119, 0x27f39170589ff8c9d, 0x31a6335327c70108e, 0x2fdd7f9c0ce04f175, 0x307280d3fe5fc100e, 0x31438fa8b341b9089,
  0x26e859b937451b153, 0x2714348a360a72894, 0x30a31614df9944536, 0x296e0aa19599471c8, 0x274d5eb1c90ebc4a1, 0x22955939130e0f2d9, 0x314c8f2137934c4d5, 0x2ff782a40d8d5e299,
  0x22a15bb0bf0d4cb03, 0x26fe22a9d58954b1e, 0x2ca53aa26f83a1296, 0x306b7ea4101fcf05e, 0x2ffc64ebf85fd9013, 0x237f3f9bf75fc0162, 0x2ff98179c3193922e, 0x31758d319a993f00e,
  0x26396503fce067027, 0x2a0459610b8164ca4, 0x307a13e46fa1802cc, 0x314c906a4a81b84de, 0x2a76348b0b23c92b2, 0x2fe7002b2940011b5, 0x21631c0b29e482c98, 0x2005652c469fd92f5,
  0x30cd8073fe5fc0fdd, 0x20d232f2900598a04, 0x22cd32232a155c644, 0x2ca7809c1ae5ea163, 0x295d09ebf79fd0381, 0x32d221a462d20a0d2, 0x2ca94df9644686539, 0x2ca588d4bd42c62cd,
  0x2381653c04e0d6005, 0x2aae32232a1faeff1, 0x31c548f83ee35065f, 0x2163387b2a953d110, 0x32e57f3c46a5ea638, 0x2fec809c1ae36b2e6, 0x30351c0b29c59aca9, 0x301281e3f79fd1015,
  0x26f550240ddfcaff6, 0x319b89096446870e5, 0x28e585245da20d272, 0x31c493bcd4a1e4641, 0x3254929c2e656b252, 0x296d0a825d4269122, 0x22d99dc2e109171b8, 0x328548e10b629070c,
  0x29a3163838458a0c6, 0x304097a98e02c6cab, 0x306b809c6d6232fd4, 0x3034002b296234fe7, 0x30358033fa1fc103b, 0x322e8233fd1fe2fdd, 0x2ca77febf5e02afde, 0x3004810c0086fd162,
  0x270f655409a0c7028, 0x31aa2c88d7170ea9e, 0x213d8b4c72e185272, 0x22143fac62e3de95d, 0x2394860219406b075, 0x31489dc25b42a0655, 0x22aa26f27a1648445, 0x24b79849c5d3f0b2e,
  0x2a861d719982e297e, 0x248563c89acfef2f3, 0x23803872f7d958b52, 0x2a9e7eb84325c6976, 0x238038732b4964b87, 0x2fd41924ca42c465e, 0x2fdb8054025fb31a8, 0x26e41becc2e54ecac,
  0x26a78c6c8ce3751cd, 0x332f387af7995cc75, 0x25911ae9d9ce53013, 0x2caf182c9c970e4b1, 0x2fe90b119787009cf, 0x2fdb80540242c913a, 0x32338dd47361161d7, 0x26b665831d4d4f18d,
  0x2b2f1610b309b8b87, 0x3068835c04e5ea165, 0x315b808c12e4cb01e, 0x24df154c29dfbefeb, 0x30d129c2428a6e303, 0x2539658b1b2381188, 0x2fe788d4bd4c70380, 0x306b8dacb9a5cafd4,
  0x30370b1b2adfd9013, 0x317780ebf7dfd6fd9, 0x26570aa44ae02304b, 0x264f0b043aa03d068, 0x270e656a73d95f1a0, 0x22cd07dc4861cb1be, 0x2fef65746a09ba2a7, 0x21da35b32c238a766,
  0x32d2520466c6f908e, 0x21af85225710f8b6d, 0x2aba87919051ca9b4, 0x325285dc9de6a49b1, 0x31c492a494dfcb2b5, 0x21c24e686912ea134, 0x325d85ca5b42a09c5, 0x31b880ac04a24529a,
  0x270c16ccee170848b, 0x20c6942a47085b148, 0x2cb24d18b1c1c22c5, 0x2fe78dacbd4c70380, 0x2fd4809bfb20d711a, 0x2c96295b24ca5ac94, 0x253364b94bd92a531, 0x32747fd32ae06f043,
  0x304b8bba60e254fff, 0x306832b8552257011, 0x31a032785821d501e, 0x2fe6853c56e4cb1a8, 0x30e538732b622afd8, 0x20fb8909bd54811be, 0x2fef657137454e2cd, 0x2cb04e7b2be38a766,
  0x2cb11be42383b46b6, 0x253638a164137e539, 0x33883488b2d78a343, 0x30473538bf0d5e2f4, 0x26b765986b8c8ac09, 0x3036000197a4b328c, 0x22568d847ba0a8ff7, 0x32f531c0df8a6ecb4,
  0x2fd4835c469fcf1b5, 0x317a7fd32adfc3013, 0x30997f98e019649db, 0x317780ebf7dfd7037, 0x26570aa44ae02304b, 0x264f0b043aa03d068, 0x30a78adc9963511a0, 0x2691165c455fb0fe6,
  0x26a717e1abc5e9388, 0x24b25c38c0cd6ecb3, 0x30e59b6273a54f194, 0x24df1548b341f71be, 0x32f531c0df996ab3b, 0x32e6972bf9e234fd4, 0x2cb2809bfb20d71b5, 0x32747fd32ae06e380,
  0x304b8bba60e254fff, 0x306832b8552257011, 0x31a032785821d501e, 0x253848514dd9691a8, 0x2a40872cdb139c88b, 0x22cd07dc66e2426f5, 0x2641472c2912b8a82, 0x325495ac9de6a50f2,
  0x328538222312da150, 0x29a3163838458a0e0, 0x26f120a240415a2ca, 0x247485dc97d362187, 0x2fd497a98e196d369, 0x2c94835c6d5fcf11a, 0x253164b14ad92652d, 0x3043299b25ca5ec95,
  0x32c57fd32ae06f013, 0x304b8053fadfb69a9, 0x301e808bf7e0d1009, 0x21548bbc3aa25701d, 0x31a88d0193c2c0657, 0x30241bf32d4700cb2, 0x26b7659c1e20deff8, 0x2fd729ca22e003183,
  0x2cb7181c714a6c714, 0x30138dacb9a5cb2f5, 0x328f31c32d9fa906b, 0x242b0f8c7f94b0372, 0x237d3ebc448848676, 0x237f3f68589ff8735, 0x2cb700048562c4ca7, 0x263965ca681fc20b3,
  0x200029b858c7026b7, 0x2fe18dac1ae5cd2e5, 0x300682d3fd2027215, 0x312c81a3fe5fc1158, 0x2a581b94a3dfbcfe8, 0x242433b10ac3e31fe, 0x23878d229943fb112, 0x295d09e9ba4328645,
  0x310c854409459abb6, 0x226f88b1c6987718b, 0x24de609455e5b64dd, 0x33807ef9a444e30da, 0x2690361b2e85d10a7, 0x25370b19c3c7026b7, 0x2fe18a7c8542192e3, 0x326f7fcbf820a8fec,
  0x30897f9c0ce04f26a, 0x2990993cc8c9be28f, 0x226f4e709c539e2c4, 0x29a24502b344e69d2, 0x2ff746981e25e826c, 0x270f1c09a419763e1, 0x200981f9978a6e163, 0x30138dacb9a5cb11a,
  0x31c57ebbfc635106b, 0x2fe881b98e5973325, 0x2cba82a404a078fde, 0x2b6d16fc0da6406c3, 0x225685247ba2ecff7, 0x327713628da1e4485, 0x2b8516c4948d6a9e5, 0x2cbc09a25d0917253,
  0x332932f14dc6fc163, 0x253164b3f52080324, 0x2c95299b25e027043, 0x311a90abf85fd852f, 0x2fe081a46a1fcf1b5, 0x322e7fa3fc5fbb006, 0x312c8e2c0bdfaf36c, 0x2cb9992c16a2b0ff9,
  0x26e946c1a41976639, 0x330e88b4432151025, 0x2901056cc8c594a42, 0x241826e304920a0d1, 0x22663220a126beb10, 0x25371bf32f51ca640, 0x2fe10864b91fd265e, 0x2cbc8d4485608706b,
  0x2beb8bcc8ca0ecffa, 0x30117efbf620d104b, 0x32658adc29e22b01e, 0x26af17a4e20d222cb, 0x230335bb2ccd4e2fc, 0x29ce953c650964b87, 0x25391828e0195f36c, 0x22cc61dc225fe7099,
  0x216565f282e0a7143, 0x30131924ca4cbc537, 0x2fdb80dc6a06fccbd, 0x306f7fc409201300a, 0x23038c19add967078, 0x2cbf8ca12ca002b87, 0x29b54e2a73c0ba690, 0x311a0000dfd3629cd,
  0x3002810c01000aca5, 0x248563d415210f097, 0x32e332f14dd980b52, 0x2cbe1bf32f5fa810c, 0x2fe081dc0d02c4ffc, 0x30218013fd1fbb006, 0x269065fc09a0c7028, 0x247a7ff2d805970ce,
  0x205d36109a9983225, 0x20001bf9ad4d5a6b7, 0x24845a7c6d65cd2e5, 0x265e1bfa6a5984988, 0x32e57f0c1002d2fe9, 0x31b57f3c04e42b06b, 0x290a29bb3025cd11a, 0x2fe081dbfb6778538,
  0x26393f6bfd1fbb006, 0x30977ff137d41922e, 0x30378144012043002, 0x31158bc418dfb1323, 0x2c3b9130864fe9026, 0x30b7361ad457252d5, 0x266b4cf44cc4d4cc1, 0x3120242895a28b297,
  0x29cf0b1b30d4ab141, 0x303482a40100013bd, 0x300284bc019fc103b, 0x2cc482daba40bacbf, 0x21697f499786fe9cf, 0x2cc38021a46182cc2, 0x29bf8b94d922f4ffa, 0x2cc5659c1e20deff8,
  0x2fd41924ca4cbc37f, 0x25376604855fc3013, 0x29cf66246a0a7090a, 0x2fd935b87682c6758, 0x2fdf1c0a22dfd6fe6, 0x30d18539c3995b210, 0x30538a18b31877089, 0x2cc622e4c3d23e0fb,
  0x2fd41924ca4cbc9ce, 0x2cc090ac465fc3013, 0x27588d414e1214537, 0x304b5f5c9b60ecffa, 0x30117ef8e05117068, 0x30a738732b642101e, 0x3188868c2a24cb15b, 0x244c16630ee1131c0,
  0x31538a1c7d6688b27, 0x229948f83ee47f053, 0x269151d1a9c5426af, 0x22a935bb2ce3911e4, 0x30fa7f499782c4cc7, 0x237f662c8562320b9, 0x336c1c0422e616cc6, 0x30098053f6e132fd9,
  0x3089873c4d5fe70a8, 0x33445939130598c3b, 0x323f829c54e2871f5, 0x22a13578a6523e0fb, 0x31c88f21a454746a7, 0x265e6640aa4d6ecb3, 0x2fec809bf50649329, 0x32158dac469fcefe1,
  0x253848514dd9812e6, 0x237d985b3186fecc5, 0x303b0b1331e05f36c, 0x28944eda639fe8fe0, 0x305a7fc9c303506e9, 0x24de599c2a204aff3, 0x26911388b31877089, 0x303648f83ee3b11e4,
  0x226a4ccbfde391037, 0x2645664824e44714c, 0x20056529979990000, 0x200031cb32955d11a, 0x2c5d8dac468cbccc8, 0x265e66400010dcccb, 0x20004aeb33074d1b5, 0x2ccd09ec1acc8acc9,
  0x2fe731cb328000425, 0x22136671a3a2351b5, 0x2ccf02321b9996000, 0x2049437332c000219, 0x24256668001514cd0, 0x2690668a02e5cb2e6, 0x22cd361137ce1e70d, 0x3215322b3240006f5,
  0x2ccd973084d99d11a, 0x3036135266636a425, 0x2cd24cbbfdc908c6f, 0x2fe14aeb33219e2cd, 0x3013821c1accbccc8, 0x318b7ef3fa2233215, 0x30539bdc14a6f503b, 0x2538505a4781f923f,
  0x238063fc1d4e1c45a, 0x21a8374a2513b698e, 0x2a3a844c2a1fe670c, 0x2484669b3463c8691, 0x311a0001b080b626c, 0x2c6f13528d8426cce, 0x2000361016cd3acd4, 0x20718714878c8acc9,
  0x2cd5669921447826d, 0x3215809c33c702539, 0x28944eda63859acd2, 0x26c266b30edfe66e9, 0x305b66a40da5ee69d, 0x3040867937cd20cd7, 0x2c947ea257599906b, 0x253164b14ad92652d,
  0x3043299b25ca5ec95, 0x318b7ef3fa242b013, 0x2380847330dfbb22e, 0x32db29b1c50a72cd5, 0x326a92e49bcd84cd6, 0x27458abc09ce34440, 0x306b820433c9becd8, 0x2c9782194c592d215,
  0x2fd480994bd92a533, 0x241f8fe9a419af22e, 0x2bb84a70e051b06e8, 0x238066c864a34900d, 0x2cce7ea410219e691, 0x2ccd973446a42a213, 0x306b809886599e425, 0x322e166b34a36afe7,
  0x303b7f04019fbaff4, 0x300284b8850feb00d, 0x201686740a2009021, 0x2ffe831a120036850, 0x2fd88134bb8436019, 0x322138d30ee22b210, 0x26c35a8c4a0a7090a, 0x248452a89a99830b7,
  0x22189bc1098fef2dc, 0x269166d0eba6f2a87, 0x2c9782194c592d0cf, 0x264566494bd92a533, 0x2a8a66846d60d7013, 0x2cce10eb265fc2fec, 0x2c9890a886599e213, 0x2cd87f398e5994007,
  0x2fdd7fa0b359a44df, 0x2cd981a40edfc1006, 0x270c0d444b201c380, 0x26e946c416a2b0ff9, 0x30a8812c430e34b33, 0x24dc609436a22d157, 0x243980eac54508fdf, 0x314590d46e62ee904,
  0x20c78a0c480590a45, 0x2a6759610c656291d, 0x30cf26eb36c4fa65d, 0x253364bc10d2baccc, 0x2c93298b258a5ec95, 0x301382014b592852b, 0x3215322b325fa906b, 0x2cd27f64468426cce,
  0x269166d3f7645c2cd, 0x253966a8e0211ccc3, 0x318b7ef3fa0a6c714, 0x326a9379b099ad2db, 0x2ca18393fce067027, 0x2cd87fcbf8233a8f8, 0x290421cac545084df, 0x226a4fb8b0949b1f0,
  0x29cb24231bd1a6077, 0x30cf66e416c7c205d, 0x2fd44aeb33208106b, 0x2c96295b24ca5ac94, 0x253364b94bd92a531, 0x2fe188cc856027043, 0x2fe87f64468426cce, 0x2cd28c5bf7a45cfdd,
  0x269166d137d9b02cd, 0x253966a8e0211ccc3, 0x26c266b4b6ca6c714, 0x2ff3819c09e4d526f, 0x28f8650c676113072, 0x24dd66dc54e2871f5, 0x2a4d162a6ac9a89a6, 0x248463789a93ee2c2,
  0x2cdc00005919ba9ca, 0x2beb66f1c45fa8163, 0x2bd766fc9d19ba000, 0x2ce03a785919ba000, 0x27560b23374000bcf, 0x2fff66f0000ee6ce1, 0x308366f8000ebece2, 0x30ba6700000eaece3,
  0x27736708001306ce4, 0x20004b7b39492f013, 0x2ce6250c04cebece2, 0x30133abb38c000967, 0x2ce400019ad9ce4a9, 0x265767405220d6983, 0x2154835a5bd9ca000, 0x29676730000c9ece9,
  0x2ce900033a82c106b, 0x265e664195d9d064f, 0x31b5212b334cd6ce7, 666829541351] : List Nat).map (expandReplayWord 5)

def c_S6 : List Nat := c_S6_0 ++ c_S6_1

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem seg6 : ∀ a, EntriesSat a c_B6 → False :=
  checkLast_sound c_B6 12 c_S6 (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F := fun ⟨a, ha⟩ =>
  seg6 a (seg5 a (seg4 a (seg3 a (seg2 a (seg1 a (seg0 a ha))))))

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 (fun x : Fin 5 → Bool => (4008356512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t →
    6 ≤ t :=
  size_of_unsat2 5 5 fn rows (by decide) unsat

end PEqualNP.Outside.V_meta_77787__k7.Cofactor

namespace PEqualNP.Outside.V_meta_77787__k7

open PEqualNP.MetaComplexity

def fn6 (x : Fin 6 → Bool) : Bool := (17215835218375256736 : ℕ).testBit (tableIndex x)

def arranged (x : Fin 6 → Bool) : Bool := fn6 x

theorem depends_on_last :
    ∃ x : Fin 6 → Bool, arranged (Function.update x (Fin.last 5) (!x (Fin.last 5))) ≠ arranged x :=
  ⟨fun i ↦ decide (i.val ∈ ([0] : List ℕ)), by decide +kernel⟩

theorem cofactor_nonconstant :
    ∃ y y' : Fin 5 → Bool, arranged (Fin.snoc y false) ≠ arranged (Fin.snoc y' false) :=
  ⟨fun _ ↦ false, fun _ ↦ true, by decide +kernel⟩

set_option maxRecDepth 8192 in
theorem cofactor_eq : (fun y : Fin 5 → Bool ↦ arranged (Fin.snoc y false)) = Cofactor.fn := by
  have h : ∀ y : Fin 5 → Bool, arranged (Fin.snoc y false) = Cofactor.fn y := by decide +kernel
  exact funext h

theorem lower : ∀ t : ℕ, HasCircuitSize 6
    (fun x : Fin 6 → Bool => (17215835218375256736 : ℕ).testBit (tableIndex x)) t → 7 ≤ t := by
  intro t ht
  by_contra hbad
  obtain ⟨C, hfan, hcount, hcompute⟩ := ht
  have small : HasCircuitSize 6 fn6 6 := ⟨C, hfan, hcount.trans (by omega), hcompute⟩
  have hArranged : HasCircuitSize 6 arranged 6 := small
  have reduced := Restrict.gate_elim 5 arranged false 5 depends_on_last
    cofactor_nonconstant hArranged
  rw [cofactor_eq] at reduced
  have impossible := Cofactor.lower 5 reduced
  omega

end PEqualNP.Outside.V_meta_77787__k7

theorem PEqualNP.Outside.V_meta_77787__k7 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215835218375256736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215835218375256736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_77787__k7.upper, PEqualNP.Outside.V_meta_77787__k7.lower⟩
