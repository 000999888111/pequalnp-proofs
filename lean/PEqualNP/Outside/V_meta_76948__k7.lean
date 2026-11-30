import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_76948__k7

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

def upperWitness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩,
   ⟨.or, [6, 2]⟩,
   ⟨.or, [7, 3]⟩,
   ⟨.or, [4, 5]⟩,
   ⟨.and, [1, 9]⟩,
   ⟨.or, [0, 10]⟩,
   ⟨.and, [8, 11]⟩], 12⟩

theorem upper :
    HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215272259831769768 : ℕ).testBit (tableIndex x)) 7 := by
  refine ⟨upperWitness, ?_, by decide, by decide +kernel⟩
  simp [upperWitness, FanInTwo]

end PEqualNP.Outside.V_meta_76948__k7

namespace PEqualNP.Outside.V_meta_76948__k7.Restrict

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

end PEqualNP.Outside.V_meta_76948__k7.Restrict

namespace PEqualNP.Outside.V_meta_76948__k7.Cofactor
open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn (x : Fin 5 → Bool) : Bool := (3907578024 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def rows : List ℕ := [11,5,6,25,26,3,28,21,31,22,14,12,0]

def F : List (List ℕ) := enc2 5 5 (rowFun 5 fn) rows

def c_Kw_0 : List Nat := [
  0x1005004003002001, 0x100a009008007006, 0x100f00e00d00c00b, 0x1014013012011010, 0x1018017016015000, 0x101c01b01a000019, 0x102001f00001e01d, 0x1000000023022021,
  0x1000027026025024, 0x102a029028000000, 0x102e02d02c02b000, 0x100003000000002f, 0x1033032000031000, 0x1037000036035034, 0x100003b03a039038, 0x104003f03e03d03c,
  0x1044043042041000, 0x1046045000000000, 0x1048047000000000, 0x104c00004b04a049, 0x105004f04e04d000, 0x1054000053052051, 0x1059058057056055, 0x105d05c05b00005a,
  0x100006106005f05e, 0x1066065064063062, 0x1069068000067000, 0x100000000006b06a, 0x106f06e06d06c000, 0x1000000071000070, 0x1000000073000072, 0x1076075074000000,
  0x1000079000078077, 0x107e07d07c07b07a, 0x108208100008007f, 0x1087086085084083, 0x100008a089088000, 0x100000008d08c08b, 0x109100009008f08e, 0x1094093092000000,
  0x1099098097096095, 0x109d09c09b00009a, 0x10a20a10a009f09e, 0x10a60a50a40000a3, 0x10ab0aa0a90a80a7, 0x10af0ae0ad0000ac, 0x10b40b30b20b10b0, 0x10b80b70b60000b5,
  0x10bd0bc0bb0ba0b9, 0x10bf0000000000be, 0x10000000000c10c0, 0x10c40c30c2000000, 0x10c90c80c70c60c5, 0x10cc0cb0000000ca, 0x10000000000ce0cd, 0x10d10d00cf000000,
  0x10d60d50d40d30d2, 0x10da0d90d80000d7, 0x10df0de0dd0dc0db, 0x10e30e20e10000e0, 0x10000e70e60e50e4, 0x10000e90000000e8, 0x10000ec0000eb0ea, 0x10ee0000ed000000,
  0x10000000f10f00ef, 0x10f40f30f2000000, 0x10f90f80f70f60f5, 0x10fc0000fb0000fa, 0x11011000ff0fe0fd, 0x1105000104103102, 0x1109108107106000, 0x110e10d10c10b10a,
  0x111211100011010f, 0x1117116115114113, 0x100011b11a119118, 0x111e11d00011c000, 0x112312212112011f, 0x1125124000000000, 0x1129128127000126, 0x100000000000012a,
  0x112e12d12c12b000, 0x100013213113012f, 0x1000134133000000, 0x1000000000000135, 0x1138137000136000, 0x113c13b00013a139, 0x100013f00013e13d, 0x1144143142141140,
  0x1000148147146145, 0x100000014a000149, 0x114f14e14d14c14b, 0x1000000151000150, 0x1000000152000000, 0x1000155000154153, 0x1000000000000000, 0x1000157000156000,
  0x115a159000000158, 0x100015e15d15c15b, 0x100016216116015f, 0x1165164000000163, 0x1169000168167166, 0x116d00016c16b16a, 0x100016f16e000000, 0x1174173172171170,
  0x1000000177176175, 0x117a179000000178, 0x117f17e17d17c17b, 0x1000000000181180, 0x1000000000000000, 0x1186185184183182, 0x1000000000000187, 0x1000188000000000,
  0x100018b18a000189, 0x100000000000018c, 0x100018d000000000, 0x100019119018f18e, 0x1000000000000000, 0x1000193000192000, 0x1000196000195194, 0x1000000000000000,
  0x119b19a199198197, 0x119e00019d00019c, 0x11a31a21a11a019f, 0x11a81a71a61a51a4, 0x10000000001a9000, 0x10001ab1aa000000, 0x10001ae1ad0001ac, 0x10000000000001af,
  0x10001b0000000000, 0x10001b41b31b21b1, 0x1000000000000000, 0x11b5000000000000, 0x10000001b81b71b6, 0x11bc1bb1ba0001b9, 0x11c01bf1be1bd000, 0x11c41c31c20001c1,
  0x11c81c70001c61c5, 0x10000001cb1ca1c9, 0x10001cf1ce1cd1cc, 0x11d21d11d0000000, 0x11d51d41d3000000, 0x10001d70000001d6, 0x11d91d8000000000, 0x11dd0001dc1db1da,
  0x10001e11e01df1de, 0x11e61e51e41e31e2, 0x11e7000000000000, 0x11e90000000001e8, 0x11ec1eb0001ea000, 0x11f11f01ef1ee1ed, 0x11f41f31f2000000, 0x11f80001f71f61f5,
  0x11fd1fc1fb1fa1f9, 0x12012001ff0001fe, 0x1000205204203202, 0x120a209208207206, 0x100000000020c20b, 0x121020f20e20d000, 0x1213212211000000, 0x1000000216215214,
  0x1219000218000217, 0x121c21b21a000000, 0x100022021f21e21d, 0x1225224223222221, 0x1229228000227226, 0x100022d22c22b22a, 0x1000000000000000, 0x100000023022f22e,
  0x1233232231000000, 0x1234000000000000, 0x1238237236235000, 0x123b23a000000239, 0x124023f23e23d23c, 0x1244243242000241, 0x1249248247246245, 0x124c00024b00024a,
  0x125125024f24e24d, 0x1254000253000252, 0x1258257000256255, 0x125a000000000259, 0x125d00025c00025b, 0x125f25e000000000, 0x1264263262261260, 0x1000000000000265,
  0x1000000267266000, 0x126a269268000000, 0x126f26e26d26c26b, 0x1273272271000270, 0x1278277276275274, 0x100000027a000279, 0x127e27d27c27b000, 0x100000000000027f,
  0x1280000000000000, 0x1282000000000281, 0x1284000283000000, 0x1286285000000000, 0x1289000288287000, 0x100000028b28a000, 0x129028f28e28d28c, 0x1294293292291000,
  0x1298297296295000, 0x129d29c29b29a299, 0x12a12a000029f29e, 0x12a62a52a42a32a2, 0x10002aa2a92a82a7, 0x10000000002ab000, 0x12ae2ad0002ac000, 0x10000000000002af,
  0x12b0000000000000, 0x10000000002b1000, 0x10000000002b2000, 0x12b62b52b40002b3, 0x1000000000000000, 0x10002b7000000000, 0x12ba2b90000002b8, 0x10000002bd2bc2bb,
  0x10002c02bf0002be, 0x12c32c20000002c1, 0x12c82c72c62c52c4, 0x10000002ca0002c9, 0x12cd0002cc2cb000, 0x10000002cf2ce000, 0x1000000000000000, 0x10002d12d0000000,
  0x1000000000000000, 0x1000000000000000, 0x10000000002d32d2, 0x10000002d50002d4, 0x12d70002d6000000, 0x10002d90000002d8, 0x10000000000002da, 0x12dd2dc0002db000,
  0x10002df2de000000, 0x12e32e22e10002e0, 0x10002e72e62e52e4, 0x12ec2eb2ea2e92e8, 0x10002ee0002ed000, 0x10000002f12f02ef, 0x1000000000000000, 0x12f30002f2000000,
  0x10000000002f4000, 0x1000000000000000, 0x12f60002f5000000, 0x10000000000002f7, 0x1000000000000000, 0x12fa0002f90002f8, 0x1000000000000000, 0x1000000000000000,
  0x10002fd2fc0002fb, 0x1000000000000000, 0x12ff0000000002fe, 0x1302000301300000, 0x1000000303000000, 0x1000307306305304, 0x1000000000309308, 0x1000000000000000,
  0x130b00030a000000, 0x130d00000000030c, 0x1000000000000000, 0x131030f30e000000, 0x1000000000000000, 0x1000000000000000, 0x1000312000311000, 0x1316315000314313,
  0x1319318317000000, 0x131d31c31b00031a, 0x132232132031f31e, 0x1327326325324323, 0x132c32b32a329328, 0x133032f00032e32d, 0x1335334333332331, 0x1337000000000336,
  0x1000000000338000, 0x133b00033a000339, 0x134033f33e33d33c, 0x1344343342341000, 0x1000000000000000, 0x1346000000345000, 0x1000349000348347, 0x134e34d34c34b34a,
  0x135335235135034f, 0x1357356000355354, 0x135a359000000358, 0x135d00035c35b000, 0x135f35e000000000, 0x1000360000000000, 0x1363362361000000, 0x1368367366365364,
  0x136d36c36b36a369, 0x137137000036f36e, 0x1376375374373372, 0x137b37a379378377, 0x138037f37e37d37c, 0x1385384383382381, 0x1000389388387386, 0x138e38d38c38b38a,
  0x100000039139038f, 0x1395394393392000, 0x1399398000397396, 0x100000000039b39a, 0x139c000000000000, 0x10003a039f39e39d, 0x13a53a43a33a23a1, 0x13aa3a93a83a73a6,
  0x10003ae3ad3ac3ab, 0x13b20003b13b03af, 0x13b53b40000003b3, 0x13b83b70003b6000, 0x1000000000000000, 0x13bb0003ba0003b9, 0x13c03bf3be3bd3bc, 0x13c33c23c1000000,
  0x10003c73c63c53c4, 0x13cc3cb3ca3c93c8, 0x13d13d03cf3ce3cd, 0x13d63d53d43d33d2, 0x13da3d90003d83d7, 0x13df3de3dd3dc3db, 0x13e33e23e10003e0, 0x13e50000000003e4,
  0x13e73e6000000000, 0x10003eb3ea3e93e8, 0x10000003ee3ed3ec, 0x10000003f13f03ef, 0x13f63f53f43f33f2, 0x13fa3f90003f83f7, 0x13ff3fe3fd3fc3fb, 0x1403402401000400,
  0x1407000406405404, 0x100040a409408000, 0x100040c00000040b, 0x100040e40d000000, 0x141000040f000000, 0x1413000412411000, 0x1417416000415414, 0x141c41b41a419418,
  0x142041f41e00041d, 0x1425424423422421, 0x142a429428427426, 0x100042e42d42c42b, 0x143343243143042f, 0x1437000436435434, 0x143a000439438000, 0x100000000043b000,
  0x144043f43e43d43c, 0x1443000442000441, 0x1000000445000444, 0x1448447446000000, 0x100044c44b44a449, 0x145044f44e44d000, 0x1454000453452451, 0x1459458457456455,
  0x145d45c00045b45a, 0x100046045f00045e, 0x1463000462000461, 0x1000465000000464, 0x1468467000466000, 0x1000469000000000, 0x100046c46b46a000, 0x100000046d000000,
  0x147046f00000046e, 0x1000473472000471, 0x1476475474000000, 0x1000000477000000, 0x100047a479478000, 0x147d47c00047b000, 0x100047e000000000, 0x148000000047f000,
  0x1483000000482481, 0x1000000485484000, 0x1487000000486000, 0x1000000000489488, 0x148c48b00000048a, 0x148e00000000048d, 0x149149048f000000, 0x1000492000000000,
  0x1494000000493000, 0x1497000000496495, 0x1498000000000000, 0x100049a000000499, 0x100000049d49c49b, 0x14a049f49e000000, 0x10000000000004a1, 0x10000000004a2000,
  0x14a74a64a54a44a3, 0x10000000000004a8, 0x10000004a9000000, 0x1000000000000000, 0x10000000000004aa, 0x10004ab000000000, 0x1000000000000000, 0x10000004ac000000,
  0x14ad000000000000, 0x1000000000000000, 0x10000000000004ae, 0x10004af000000000, 0x1000000000000000, 0x10000000004b0000, 0x14b1000000000000, 0x14b2000000000000,
  0x14b50000004b44b3, 0x10000004b84b74b6, 0x10004bc4bb4ba4b9, 0x14c04bf4be4bd000, 0x14c34c24c1000000, 0x14c64c50000004c4, 0x14cb4ca4c94c84c7, 0x14d04cf4ce4cd4cc,
  0x14d54d44d34d24d1, 0x14d94d84d74d6000, 0x14de4dd4dc4db4da, 0x14e34e24e14e04df, 0x14e84e74e64e54e4, 0x14ed4ec4eb4ea4e9, 0x1000000000000000, 0x14f14f04ef4ee000,
  0x14f64f54f44f34f2, 0x14fb4fa4f94f84f7, 0x15004ff4fe4fd4fc, 0x1000000000502501, 0x1503000000000000, 0x1508507506505504, 0x150d50c50b50a509, 0x151251151050f50e,
  0x1517516515514513, 0x151c51b51a519518, 0x100000000051e51d, 0x1000000000000000, 0x152252152000051f, 0x1525000000524523, 0x1000527000000526, 0x152c52b52a529528,
  0x153153052f52e52d, 0x1536535534533532, 0x153b53a539538537, 0x100000000000053c, 0x1000000000000000, 0x153f53e00053d000, 0x1000542541540000, 0x1000546545544543,
  0x1000000000000000, 0x1000000000000547, 0x1000000000548000, 0x154b54a000000549, 0x154f54e54d54c000, 0x1554553552551550, 0x1000000000000000, 0x1000000000000000,
  0x1000558557556555, 0x1000000000000000, 0x155d55c55b55a559, 0x156156055f00055e, 0x1000565564563562, 0x156a569568567566, 0x156e00056d56c56b, 0x157357257157056f,
  0x1576000000575574, 0x157b57a579578577, 0x100057f57e57d57c, 0x1581000000580000, 0x1000000582000000, 0x1000000000000583, 0x1000000000000584, 0x1000000000000000,
  0x1000000000585000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1586000000000000, 0x1000000000000587, 0x1000000000000000,
  0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1589588000000000, 0x100000000000058a, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000,
  0x1000000000000000, 0x158c58b000000000, 0x100000000000058d, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000,
  0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x100058e000000000, 0x100000000058f000,
  0x1000000000000590, 0x1000000000000591, 0x1000594593592000, 0x1000000000000000, 0x1000000000000000, 0x1000000000595000, 0x1000596000000000, 0x1000597000000000,
  0x1000598000000000, 0x159a599000000000, 0x100059b000000000, 0x1000000000000000, 0x100059d59c000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000,
  0x1000000000000000, 0x15a059f59e000000, 0x10000000000005a1, 0x15a2000000000000, 0x10000000005a45a3, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000,
  0x1000000000000000, 0x10000000000005a5, 0x1000000000000000, 0x15a85a75a6000000, 0x10000000000005a9, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000,
  0x1000000000000000, 0x10000000005aa000, 0x1000000000000000, 0x15ae5ad5ac5ab000, 0x10000000000005af, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000,
  0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000,
  0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000,
  0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x10000000005b0000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000,
  0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x10000005b25b1000, 0x1000000000000000, 0x1000000000000000,
  0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x15b55b45b3000000, 0x1000000000000000,
  0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x15b6000000000000,
  0x10000005b95b85b7, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000,
  0x1000000000000000, 0x15bc5bb5ba000000, 0x10000000005be5bd, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000,
  0x15bf000000000000, 0x10000000005c15c0, 0x1000000000000000, 0x15c55c45c35c2000, 0x10000000005c75c6, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000,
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
  0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 281474976710656]

def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 12 c_Kw

def sharedLiveWords_0 : List Nat := [
  0x1008006004002001, 0x105e05c05a002000, 0x10b40b2003000060, 0x12120060000b80b6, 0x121c21a218216214, 0x126e26c26a007000,
  0x1000276274272270, 0x12c82c62c42c2008, 0x10002d02ce2cc2ca, 0x142842642442200b, 0x147a00c00042c42a, 0x148448248047e47c,
  0x14d44d200d000486, 0x14de4dc4da4d84d6, 0x18582130100004e0, 0x1000858215011000, 0x1013000859217012, 0x121b014000858219,
  0x184c213015000859, 0x100084d215016000, 0x101900084c217017, 0x121301a00084d21b, 0x184e21501b00084f, 0x100084e21701c000,
  0x101e00084f21901d, 0x121301f00084f21b, 0x1875215020000874, 0x1000875217021000, 0x1024000874219022, 0x1217025000876215,
  0x1876219026000877, 0x100087621b027000, 0x102a000849219029, 0x121302b00084921b, 0x187b21502c00087b, 0x100087a21902e000,
  0x103000087a21b02f, 0x121b03100086d215, 0x186f21303700086c, 0x100086e215038000, 0x103a00086e217039, 0x121b03b00086f219,
  0x185e21503d00086e, 0x100085e21703e000, 0x104000085e21903f, 0x121304100085f21b, 0x185b21504200085b, 0x100085a217043000,
  0x104500085a219044, 0x1217046000843215, 0x18b026b047000843, 0x10008b026d048000, 0x104a0008b126f049, 0x127304b0008b0271,
  0x18b027504c0008b1, 0x18a426b04d000649, 0x10008a526d04e000, 0x10500008a426f04f, 0x12730510008a5271, 0x18a52750520008a5,
  0x18a427505300063c, 0x18a726b05400063d, 0x10008a626d055000, 0x10570008a626f056, 0x12730580008a7271, 0x18a627505a0008a7,
  0x18cc26b05b00063f, 0x10008cd26d05c000, 0x105e0008cd26f05d, 0x127305f0008cc271, 0x18cf26b0620008cc, 0x10008ce26d063000,
  0x10650008cf26f064, 0x12730660008ce271, 0x18ce2750670008ce, 0x18a026b068000667, 0x10008a026d069000, 0x106b0008a126f06a,
  0x126b06c0008a1271, 0x18d326d06d0008d3, 0x10008d226f06e000, 0x10700008d227106f, 0x12750710008d2273, 0x126d07200066b8d2,
  0x18c52710730008c5, 0x10008d826d075000, 0x10780008d826f076, 0x12750790008d8273, 0x126b07a0006718d8, 0x18c626d07b0008c7,
  0x10008c626f07c000, 0x107e0008c727107d, 0x127507f0008c6273, 0x127508000065e8c7, 0x126b08100065f8c6, 0x18b626d0820008b7,
  0x10008b626f083000, 0x10850008b6271084, 0x12750860008b7273, 0x127508700064e8b7, 0x126b08800064f8b6, 0x18b326d0890008b3,
  0x10008b226f08a000, 0x108c0008b327308b, 0x108d00064a8b3275, 0x108e00064b8b2275, 0x127109000089b26d, 0x189b27509100089b,
  0x19082c3092000632, 0x10009082c5093000, 0x10950009092c7094, 0x12cb0960009082c9, 0x19092cd097000909, 0x19082cd098000648,
  0x19082cf09a000649, 0x18fc2c309b0006a1, 0x10008fd2c509c000, 0x109e0008fc2c709d, 0x12cb09f0008fd2c9, 0x18fd2cd0a00008fd,
  0x18fc2cd0a100063c, 0x18fd2cf0a200063d, 0x18fc2cf0a3000694, 0x18ff2c30a4000695, 0x10008fe2c50a5000, 0x10a70008fe2c70a6,
  0x12cb0a80008ff2c9, 0x18ff2cd0a90008ff, 0x18fe2cd0aa00063e, 0x18ff2cf0ab00063f, 0x18fe2cf0ac000696, 0x19242c30ad000697,
  0x10009252c50ae000, 0x10b00009252c70af, 0x12cb0b10009242c9, 0x19252cd0b2000924, 0x19242cd0b3000664, 0x19252cf0b4000665,
  0x19242cf0b50006bc, 0x19272c30b60006bd, 0x10009262c50b7000, 0x10b90009272c70b8, 0x12cb0ba0009262c9, 0x19272cd0bb000926,
  0x19262cd0bc000666, 0x19272cf0bd000667, 0x19262cf0be0006be, 0x18f92c70bf0006bf, 0x10008f92c90c0000, 0x10c20008f92cb0c1,
  0x12c50c300092b2c3, 0x192a2c70c400092b, 0x100092a2c90c5000, 0x10c700092a2cb0c6, 0x10c800066a92b2cd, 0x10c900066b92a2cd,
  0x10ca0006c292b2cf, 0x10cb0006c392a2cf, 0x12c70cc00091d2c5, 0x191d2c90cd00091c, 0x100091c2cb0ce000, 0x10d00009302c30cf,
  0x12c90d20009302c5, 0x19302cb0d3000930, 0x16709312cd0d4000, 0x16719302cd0d5000, 0x16c89312cf0d6000, 0x100091f2c30d8000,
  0x10da00091e2c50d9, 0x12c90db00091e2c7, 0x191e2cb0dc00091f, 0x165e91f2cd0dd000, 0x165f91e2cd0de000, 0x16b691f2cf0df000,
  0x16b791e2cf0e0000, 0x100090f2c30e1000, 0x10e300090e2c50e2, 0x12c90e400090e2c7, 0x190f2cb0e500090e, 0x164e90f2cd0e6000,
  0x164f90e2cd0e7000, 0x16a790e2cf0e8000, 0x100090a2c90ea000, 0x10ec00090b2cb0eb, 0x10ed00064b90a2cd, 0x12c70ee0008f32c3,
  0x18f32c90ef0008f3, 0x10008f32cb0f0000, 0x10006328f32cd0f1, 0x10f300096031b0f2, 0x131f0f400096031d, 0x19603210f5000961,
  0x10009613230f6000, 0x10006489613250f7, 0x10006499603250f8, 0x10006a09613270f9, 0x10006a19603270fa, 0x10006f99603290fb,
  0x10fd00095431b0fc, 0x131f0fe00095531d, 0x19553210ff000954, 0x1000955323100000, 0x100063c955325101, 0x100063d954325102,
  0x1000694955327103, 0x1000695954327104, 0x110700095731b106, 0x131f10800095631d, 0x1957321109000956, 0x100095732310a000,
  0x100063e95732510b, 0x100063f95632510c, 0x100069695732710d, 0x100069795632710e, 0x10006ee95732910f, 0x10006ef956329110,
  0x111200097c31b111, 0x131f11300097d31d, 0x197c32111400097d, 0x100097c323115000, 0x100066497d325116, 0x100066597c325117,
  0x10006bc97d327118, 0x10006bd97c327119, 0x100071497d32911a, 0x111d00097e31d11c, 0x132311e00097e321, 0x197f32511f00097e,
  0x197e325120000666, 0x197f327121000667, 0x197e3271220006be, 0x197f3291230006bf, 0x195131f125000716, 0x1000951321126000,
  0x1000638951325127, 0x1000690951327129, 0x100069195032712a, 0x112c00098231f12b, 0x132312d000982321, 0x198332512e000982,
  0x198232512f00066a, 0x198332713000066b, 0x19823271310006c2, 0x19833291320006c3, 0x197531d13300071a, 0x100097431f134000,
  0x1136000974323135, 0x113700070d974329, 0x131d13800098831b, 0x198831f139000988, 0x100098832113a000, 0x100067098932513b,
  0x100067198832513c, 0x10006c898932713d, 0x10006c998832713e, 0x100072198832913f, 0x114100097731b140, 0x131f14200097631d,
  0x1977321143000976, 0x1000976323144000, 0x100065e977325145, 0x100065f976325146, 0x10006b6977327147, 0x10006b7976327148,
  0x100070f976329149, 0x114b00096731b14a, 0x132314c000966321, 0x196732514d000967, 0x196632514e00064e, 0x196732714f00064f,
  0x19663271500006a6, 0x19663291510006a7, 0x19623251530006ff, 0x196332715400064b, 0x19633291550006a2, 0x194b3251560006fa,
  0x194b327157000632, 0x194b32915800068a, 0x19b83731590006e2, 0x10009b837515a000, 0x115c0009b937715b, 0x137b15d0009b8379,
  0x19b937d15e0009b9, 0x19b937f15f000648, 0x19b837f1600006a0, 0x19b93811610006a1, 0x19b83811620006f8, 0x19b83831630006f9,
  0x19ad375164000751, 0x10009ac377165000, 0x11680009ad379166, 0x116900063c9ad37d, 0x116a0006949ad37f, 0x116b0006959ac37f,
  0x116c0006ec9ad381, 0x116e0006ed9ac381, 0x137716f0009ae375, 0x19af37b1700009ae, 0x163e9af37d171000, 0x163f9ae37d172000,
  0x16969af37f173000, 0x16979ae37f174000, 0x16ee9af381175000, 0x16ef9ae381176000, 0x10009d4373178000, 0x117a0009d4379179,
  0x137d17c0009d437b, 0x137f17d0006659d4, 0x137f17e0006bc9d5, 0x138117f0006bd9d4, 0x13811800007149d5, 0x137d1820007159d4,
  0x137f1840006679d6, 0x13811860006bf9d6, 0x13831870007179d6, 0x137d18800076e9d7, 0x137f1890006389a9, 0x138118a0006909a9,
  0x138318c0006e89a9, 0x137d18d0007419a8, 0x137f18e00066b9da, 0x138118f0006c39da, 0x138119000071a9db, 0x138319100071b9da,
  0x137d1920007729db, 0x137f19300065c9cd, 0x13811940006b49cd, 0x138319600070c9cd, 0x137d1970007659cc, 0x137d1980006709e1,
  0x137f1990006719e0, 0x138119b0006c89e1, 0x138119c0007209e1, 0x138319d0007219e0, 0x137319e0007799e0, 0x19cf37d1a30009cf,
  0x19ce37d1a400065e, 0x19cf37f1a500065f, 0x19ce37f1a60006b6, 0x19cf3811a70006b7, 0x19ce3811a800070e, 0x19ce3831a900070f,
  0x19bf37b1aa000767, 0x164e9bf37d1ab000, 0x16a69bf37f1ac000, 0x16fe9bf3811ad000, 0x16ff9be3811ae000, 0x17579be3831af000,
  0x164b9ba37d1b0000, 0x16a39ba37f1b1000, 0x16fb9ba3811b3000, 0x17529bb3831b4000, 0x168b9a237f1b5000, 0x16e29a33811b6000,
  0x16e39a23811b7000, 0x173a9a33831b8000, 0x1000a694271ba000, 0x11bc000a684291bb, 0x14231bd000a6942b, 0x1a5d4251be000a5c,
  0x1000a5c4271bf000, 0x11c1000a5d4291c0, 0x14231c2000a5d42b, 0x1a5e4251c3000a5f, 0x1000a5e4271c4000, 0x11c6000a5f4291c5,
  0x14231c7000a5f42b, 0x1a854251c8000a84, 0x1000a854271c9000, 0x11cb000a844291ca, 0x14251cc000a8442b, 0x1a874271cd000a86,
  0x1000a864291ce000, 0x11d1000a594271d0, 0x142b1d2000a59429, 0x1a8b4251d3000a59, 0x1000a8a4271d4000, 0x11d6000a8a4291d5,
  0x14251d7000a8a42b, 0x1a7f4231dd000a7d, 0x1000a7e4251de000, 0x11e0000a7e4271df, 0x142b1e1000a7f429, 0x1a6f4231e2000a7e,
  0x1000a6e4251e3000, 0x11e5000a6e4271e4, 0x142b1e6000a6e429, 0x1a6a4291e7000a6f, 0x1000a6b42b1e8000, 0x11ea000a534271e9,
  0x147f1ed000a5342b, 0x1ac14831ef000ac1, 0x1648ac14851f0000, 0x1649ac04851f1000, 0x1000ab547d1f2000, 0x11f5000ab54811f4,
  0x14851f6000ab5483, 0x14851f700063cab5, 0x147b1f800063dab4, 0x1ab647d1f9000ab7, 0x1000ab647f1fa000, 0x11fc000ab74811fb,
  0x14851fd000ab7483, 0x14851fe00063eab7, 0x147b1ff00063fab6, 0x1add47d200000adc, 0x1000add47f201000, 0x1203000adc481202,
  0x1485204000adc483, 0x1485205000664add, 0x147b206000665adc, 0x1ade47d207000adf, 0x1000adf47f208000, 0x120a000ade481209,
  0x148520b000ade483, 0x148520c000666adf, 0x148120d000667ade, 0x1ab148320e000ab1, 0x1638ab148520f000, 0x1639ab0485210000,
  0x1000ae347d211000, 0x1213000ae247f212, 0x1483214000ae2481, 0x1ae3485215000ae2, 0x1ae248521600066a, 0x1ad547d21700066b,
  0x1000ad5481218000, 0x100065cad5485219, 0x1000670ae948521f, 0x1222000ad747b221, 0x147f223000ad647d, 0x1ad7481224000ad6,
  0x1000ad6483225000, 0x100065ead7485226, 0x100065fad6485227, 0x1229000ac747b228, 0x147f22a000ac647d, 0x1ac648122b000ac6,
  0x1000ac748322c000, 0x100064eac748522d, 0x122f000ac348322e, 0x123000064aac3485, 0x123100064bac2485, 0x1485233000aab481,
  0x14d7234000632aab, 0x1b194db235000b19, 0x1648b194dd236000, 0x1649b184dd237000, 0x16a0b194df238000, 0x16a1b184df239000,
  0x1000b0d4d523a000, 0x123c000b0c4d723b, 0x14db23d000b0d4d9, 0x1b0d4dd23e000b0d, 0x1b0c4dd23f00063c, 0x1b0d4df24000063d,
  0x1b0c4df241000694, 0x1b0f4d3242000695, 0x1000b0e4d5243000, 0x1245000b0e4d7244, 0x14db246000b0f4d9, 0x1b0f4dd247000b0f,
  0x1b0e4dd24800063e, 0x1b0f4df24900063f, 0x1b0e4df24a000696, 0x1b344d324b000697, 0x1000b354d724c000, 0x124e000b344d924d,
  0x14dd24f000b344db, 0x14dd250000664b35, 0x14df251000665b34, 0x14df2520006bcb35, 0x14d32530006bdb34, 0x1b374d7254000b37,
  0x1000b364d9255000, 0x1257000b364db256, 0x1258000667b364dd, 0x12590006beb374df, 0x125a0006bfb364df, 0x14d925b000b094d7,
  0x1b094dd25c000b09, 0x1b094df25d000638, 0x1b3b4d525e000690, 0x1000b3a4d725f000, 0x1261000b3a4d9260, 0x14dd262000b3a4db,
  0x14dd26300066ab3b, 0x14df26400066bb3a, 0x14df2650006c2b3b, 0x14db2660006c3b3a, 0x1b2d4dd267000b2c, 0x1b404d326800065c,
  0x1000b404d5269000, 0x126b000b404d726a, 0x14db26c000b404d9, 0x1b414dd26d000b40, 0x1b404dd26e000670, 0x1b414df26f000671,
  0x1b404df2700006c8, 0x1b2f4d32710006c9, 0x1000b2e4d5272000, 0x1274000b2e4d7273, 0x14db275000b2f4d9, 0x1b2f4dd276000b2e,
  0x1b2e4dd27700065e, 0x1b2f4df27800065f, 0x1b2e4df2790006b6, 0x1b1f4d327a0006b7, 0x1000b1f4db27b000, 0x100064eb1f4dd27c,
  0x100064fb1e4dd27d, 0x10006a6b1f4df27e]

def sharedLiveWords_1 : List Nat := [
  0x10006a7b1e4df27f, 0x10006a2b1b4df280, 0x10006a3b1a4df281, 0x1000632b034dd283, 0x100068ab034df284, 0x1287000b7152f286,
  0x1535288000b71533, 0x1537289000648b71, 0x153928a0006a0b71, 0x153928b0006f8b71, 0x152d28c0006f9b70, 0x1b6452f28d000b65,
  0x1000b6553128e000, 0x1290000b6553328f, 0x129100063cb65535, 0x1292000694b65537, 0x1293000695b64537, 0x12940006ecb65539,
  0x12950006edb64539, 0x152d296000b6752b, 0x1b6652f297000b66, 0x1000b67531298000, 0x129a000b67533299, 0x129b00063eb67535,
  0x129c00063fb66535, 0x129d000696b67537, 0x129e000697b66537, 0x129f0006eeb67539, 0x12a00006efb66539, 0x152d2a1000b8c52b,
  0x1b8d52f2a2000b8d, 0x1000b8c5312a3000, 0x12a5000b8c5332a4, 0x12a6000664b8d535, 0x12a7000665b8c535, 0x12a80006bcb8d537,
  0x12a90006bdb8c537, 0x12aa000714b8d539, 0x12ab000715b8c539, 0x15352ac000b8e52d, 0x15372ad000667b8e, 0x15392ae0006bfb8e,
  0x15392af000716b8f, 0x15372b0000717b8e, 0x15392b1000690b61, 0x152f2b20006e8b61, 0x1b925352b3000b92, 0x1b925372b400066b,
  0x1b935392b50006c3, 0x1b925392b600071a, 0x1b855372b700071b, 0x1b855392b80006b4, 0x1b995372be00070c, 0x1b995392bf0006c8,
  0x1b985392c0000720, 0x1b8752b2c1000721, 0x1000b875312c2000, 0x100065eb875352c4, 0x100065fb865352c5, 0x10006b6b875372c6,
  0x10006b7b865372c7, 0x100070eb875392c8, 0x100070fb865392c9, 0x12cb000b7752b2ca, 0x15352cc000b77533, 0x15372cd00064eb77,
  0x15392ce0006a6b77, 0x15392cf0006feb77, 0x15372d00006ffb76, 0x15392d30006a3b72, 0x15912d60006e3b5a, 0x15912db0006f8bc9,
  0x15852de0006ecbbd, 0x1bbe5872df000bbe, 0x163fbbe58d2e1000, 0x1696bbf58f2e2000, 0x1697bbe58f2e3000, 0x16eebbf5912e4000,
  0x16efbbe5912e5000, 0x1665be458d2ed000, 0x16bdbe458f2ee000, 0x1715be45912ef000, 0x16bfbe658f2f2000, 0x1717be65912f3000,
  0x16e8bb95912f5000, 0x16c3bea58f2f8000, 0x171bbea5912f9000, 0x1670bf158d2fe000, 0x1720bf15912ff000, 0x165fbde58d304000,
  0x16b6bdf58f305000, 0x16b7bde58f306000, 0x170ebdf591307000, 0x16febcf59130a000, 0x1000bca58730d000, 0x1000858649003313,
  0x1000a68649003314, 0x1000859648005315, 0x1000a69648005316, 0x1000858648009317, 0x1000859649009318, 0x100084c63d003319,
  0x1000a5c63d00331a, 0x100084d63c00531b, 0x1000a5d63c00531c, 0x100084c63c00931f, 0x100084d63d009320, 0x100084e63f003321,
  0x1000a5e63f003322, 0x1a5f84f63e003323, 0x184f63e005324000, 0x1a5f63e005325000, 0x184e63f005326000, 0x163e007327000a5e,
  0x184e63e009328000, 0x184f63f009329000, 0x187466500332a000, 0x1a8466500332b000, 0x187566400332c000, 0x166400532d000a85,
  0x166400532e000875, 0x166400732f000a85, 0x1874664009330000, 0x1876667003332000, 0x1a86667003333000, 0x1877666003334000,
  0x1666005335000a87, 0x1666005336000877, 0x1667009337000a87, 0x1639003338000877, 0x1639005339000a58, 0x100933a000a58848,
  0x100333b000848638, 0x100533e00087a66b, 0x100533f00087b66a, 0x1005340000a8b66a, 0x1341000a8a87a66b, 0x134200087a66a009,
  0x134300087b66b009, 0x134400086c65d003, 0x1345000a7c65d003, 0x134600086d65d009, 0x1000a91881670003, 0x134a000670007349,
  0x134b000881671009, 0x134c00086e65f003, 0x134d000a7e65f003, 0x1000a7f86f65e003, 0x100086f65e00534e, 0x1000a7f65e00534f,
  0x1a7e86e65f005350, 0x100065e007351000, 0x100086e65e009352, 0x100086f65f009353, 0x100085e64f003354, 0x1000a6e64f003355,
  0x100085f64e005356, 0x1000a6f64e005357, 0x100085f64f009359, 0x100085a64b00335a, 0x1a6b85b64a00335b, 0x185b64a00535c000,
  0x185a64b00535d000, 0x163300335e000a6a, 0x163300335f000842, 0x1633005360000a52, 0x105b361000a52842, 0x105b3620008b06a1,
  0x105b363000ac06a1, 0x1364000ac18b16a0, 0x13650008b16a005d, 0x1366000ac16a005d, 0x1000ac08b06a105d, 0x10008b06a0061368,
  0x10008b16a1061369, 0x10008a469505b36a, 0x1000ab469505b36b, 0x1ab58a569405b36c, 0x18a569405d36d000, 0x1ab569405d36e000,
  0x18a469505d36f000, 0x1694061370000ab4, 0x16950613710008a4, 0x169705b3720008a5, 0x169705b3730008a6, 0x169605b374000ab6,
  0x105d375000ab78a7, 0x105d3760008a7696, 0x105d377000ab7696, 0x1378000ab68a6697, 0x106137900069605f, 0x106137a0008a6696,
  0x105b37b0008a7697, 0x105b37c0008cc6bd, 0x105b37d000adc6bd, 0x137e000add8cd6bc, 0x137f0008cd6bc05d, 0x1380000add6bc05d,
  0x1000adc8cc6bd05d, 0x13820006bc05f381, 0x13830008cc6bc061, 0x13840008cd6bd061, 0x13850008ce6bf05b, 0x1386000ade6bf05b,
  0x1000adf8cf6be05b, 0x10008cf6be05d387, 0x1000adf6be05d388, 0x1ade8ce6bf05d389, 0x18ce6be06138a000, 0x18cf6bf06138b000,
  0x18a069105b38c000, 0x1ab069105b38d000, 0x18a169005b38e000, 0x169005d38f000ab1, 0x169005d3900008a1, 0x169105d391000ab1,
  0x105b392000ab08a0, 0x105b3930008d26c3, 0x105b394000ae26c3, 0x1395000ae38d36c2, 0x13960008d36c205d, 0x1397000ae36c205d,
  0x1000ae28d26c305d, 0x10008d26c2061398, 0x10008d36c3061399, 0x10008c46b505b39a, 0x1000ad46b505b39b, 0x10008d86c905b39c,
  0x1000ae86c905b39d, 0x1ae98d96c805b39e, 0x18d96c805d39f000, 0x1ae96c805d3a0000, 0x10006c805f3a1000, 0x10008d96c90613a3,
  0x10008c66b705b3a4, 0x1000ad66b705b3a5, 0x1ad78c76b605b3a6, 0x18c76b605d3a7000, 0x1ad76b605d3a8000, 0x18c66b705d3a9000,
  0x16b605f3aa000ad6, 0x18c66b60613ab000, 0x18c76b70613ac000, 0x18b66a705b3ad000, 0x1ac66a705b3ae000, 0x18b76a605d3af000,
  0x1ac76a605d3b0000, 0x18b66a705d3b1000, 0x16a60613b2000ac6, 0x16a70613b30008b6, 0x16a205b3b40008b7, 0x105d3b5000ac38b3,
  0x105d3b60008b36a2, 0x13b7000ac28b26a3, 0x13b80008b26a2061, 0x13b90008b36a3061, 0x1000aaa89a68b05d, 0x100089a68a0613ba,
  0x10009086f90b33bb, 0x1000b186f90b33bc, 0x1b199096f80b33bd, 0x19096f80b53be000, 0x1b196f80b53bf000, 0x19086f90b53c0000,
  0x16f90b93c1000b18, 0x16ed0b33c2000909, 0x16ed0b33c30008fc, 0x16ec0b33c4000b0c, 0x10b53c5000b0d8fd, 0x10b53c60008fd6ec,
  0x10b53c7000b0d6ec, 0x13c8000b0c8fc6ed, 0x13c90008fc6ec0b9, 0x13ca0008fd6ed0b9, 0x13cb0008fe6ef0b3, 0x13cc000b0e6ef0b3,
  0x1000b0f8ff6ee0b3, 0x10008ff6ee0b53cd, 0x1000b0f6ee0b53ce, 0x1b0e8fe6ef0b53cf, 0x10006ee0b73d0000, 0x10008fe6ee0b93d1,
  0x10008ff6ef0b93d2, 0x10009247150b33d3, 0x1000b347150b33d4, 0x1b359257140b33d5, 0x19257140b53d6000, 0x1b357140b53d7000,
  0x19247150b53d8000, 0x17140b93d9000b34, 0x17150b93da000924, 0x17170b33db000925, 0x17170b33dc000926, 0x17160b33dd000b36,
  0x10b53de000b37927, 0x10b53df000927716, 0x10b53e0000b37716, 0x13e1000b36926717, 0x13e20009267160b9, 0x13e30009277170b9,
  0x13e40008f86e90b3, 0x13e5000b086e90b3, 0x1000b088f86e90b5, 0x100092a71b0b33e6, 0x1000b3a71b0b33e7, 0x1b3b92b71a0b33e8,
  0x192b71a0b53e9000, 0x1b3b71a0b53ea000, 0x192a71b0b53eb000, 0x171a0b93ec000b3a, 0x171b0b93ed00092a, 0x170d0b33ee00092b,
  0x170c0b53ef00091c, 0x170c0b53f000091d, 0x170d0b53f1000b2d, 0x10b93f2000b2c91c, 0x10b33f300091d70d, 0x10b33f4000930721,
  0x10b33f5000b40721, 0x13f6000b41931720, 0x13f70009317200b5, 0x13f8000b417200b5, 0x1000b409307210b5, 0x10009307200b93f9,
  0x10009317210b93fa, 0x100091e70f0b33fb, 0x1000b2e70f0b33fc, 0x1b2f91f70e0b33fd, 0x191f70e0b53fe000, 0x1b2f70e0b53ff000,
  0x191e70f0b5400000, 0x170e0b9401000b2e, 0x170f0b940200091e, 0x16ff0b340300091f, 0x16ff0b340400090e, 0x16fe0b3405000b1e,
  0x10b5406000b1f90f, 0x10b540700090f6fe, 0x1408000b1e90e6ff, 0x140900090e6fe0b9, 0x140b00090f6ff0b9, 0x1000b1b90b6fa0b3,
  0x1b1a90a6fb0b540c, 0x18f26e30b340d000, 0x18f26e30b540f000, 0x16e20b9410000b02, 0x175110b4110008f2, 0x175110b412000960,
  0x175010d413000b70, 0x175010d414000961, 0x175110d415000b71, 0x1111417000b70960, 0x110b418000961751, 0x110b419000954745,
  0x110b41a000b64745, 0x141b000b65955744, 0x141c00095574410d, 0x141d000b6574410d, 0x1000b6495474510d, 0x100095474411141e,
  0x100095574511141f, 0x100095674710b420, 0x1000b6674710b421, 0x1b6795774610b422, 0x195774610d423000, 0x1b6774610d424000,
  0x195674710d425000, 0x1746111427000b66, 0x1747111428000956, 0x176d10b429000957, 0x176d10b42a00097c, 0x176c10b42b000b8c,
  0x110d42c000b8d97d, 0x110d42d00097d76c, 0x110d42e000b8d76c, 0x142f000b8c97c76d, 0x143000097c76c111, 0x143100097d76d111,
  0x143200097e76f10b, 0x1433000b8e76f10b, 0x1000b8f97f76e10b, 0x100097f76e10d434, 0x1000b8f76e10d435, 0x1b8e97e76f10d436,
  0x197e76e111437000, 0x195074110b438000, 0x1b6074110b439000, 0x195174010d43a000, 0x195074110d43b000, 0x177310b43c000b60,
  0x177310b43d000982, 0x177210b43e000b92, 0x110d43f000b93983, 0x110d440000983772, 0x1111442000b93772, 0x110b443000982772,
  0x110b444000974765, 0x110d445000b84765, 0x1111446000975764, 0x110b447000975765, 0x110b448000988779, 0x110b449000b98779,
  0x144a000b99989778, 0x144b00098977810d, 0x144c000b9977810d, 0x1000b9898877910d, 0x100098977911144d, 0x100097676710b44e,
  0x1000b8676710b44f, 0x1b8797776610b450, 0x197776610d451000, 0x1b8776610d452000, 0x197676710d453000, 0x1767111455000b86,
  0x175710b456000977, 0x175710b457000966, 0x175610b458000b76, 0x110d459000b77967, 0x110d45a000967756, 0x110d45b000b77756,
  0x145d000b76966757, 0x145e000967757111, 0x145f00096275310b, 0x1000b7396375210b, 0x100096375210d460, 0x1000962752111462,
  0x100094a73b10b463, 0x1000b5b73a10d465, 0x100094a73a111466, 0x14b5000006e734b4, 0x1e724b6000007e72, 0x142de724b700021d,
  0x100005eecb4b8000, 0x14ba00005feca4b9, 0x1eca4bb000277eca, 0x10b6f234bc000487, 0x10000b7f224bd000, 0x14bf0002d1f224be,
  0x1ecb4c80004e1f22, 0x1ecaf234c9000e72, 0x1000275e734cc000, 0x14ce000485e734cd, 0x1e734cf0002cde73, 0x12cfecb4d00004dd,
  0x1000325e734d2000, 0x14d4000535e734d3, 0x1e734d7000327ecb, 0x137fecb4d900037d, 0x1000381f234db000, 0x1008e724232134df,
  0x1e724232154e0000, 0x1e724252154e1000, 0x14252174e3000008, 0x14232194e5000e72, 0x14252194e6000e72, 0x14272194e7000e72,
  0x14292194e8000e72, 0x121b4ea000008e72, 0x121b4eb000e72425, 0x126b4ee000e72427, 0x14ef000060eca47b, 0x14f0000eca47b26d,
  0x1000060eca47d26d, 0x1000eca47b26f4f1, 0x1000eca47d26f4f2, 0x1060eca47f26f4f3, 0x1eca47b2714f4000, 0x1eca47d2714f5000,
  0x1eca47f2714f6000, 0x1eca4812714f7000, 0x147b2734f8000060, 0x147d2734f9000eca, 0x147f2734fa000eca, 0x14812734fb000eca,
  0x147d2754fe000eca, 0x147f2754ff000eca, 0x14d32c3503000eca, 0x12c55040000b8f22, 0x12c5505000f224d3, 0x15060000b8f224d5,
  0x1507000f224d32c7, 0x1508000f224d52c7, 0x10000b8f224d72c7, 0x1000f224d32c9509, 0x1000f224d52c950a, 0x1000f224d72c950b,
  0x10b8f224d92c950c, 0x1f224d32cb50d000, 0x1f224d52cb50e000, 0x1f224d72cb50f000, 0x1f224d92cb510000, 0x1f224db2cb511000,
  0x14d32cd5120000b8, 0x14d72cd514000f22, 0x14db2cd516000f22, 0x14dd2cd517000f22, 0x12cf5180000b8f22, 0x12cf519000f224d3,
  0x12cf51a000f224d5, 0x12cf51b000f224d7, 0x12cf51c000f224d9, 0x12cf51d000f224db, 0x1274555000f224dd, 0x14dc48437c3242cc,
  0x1556000e7258c534, 0x15364de37e3262ce, 0x1328557000eca58e, 0x1000f22590538380, 0x100047a26b061559, 0x100048427506155e,
  0x10004d22c30b955f, 0x10004d42c50b9560]

def sharedLiveWords_2 : List Nat := [
  0x10004d62c70b9561, 0x10004d82c90b9562, 0x10004da2cb0b9563, 0x10004dc2cd0b9564, 0x10004de2cf0b9565, 0x100052a31b111566,
  0x100052c31d111567, 0x100052e31f111568, 0x1000530321111569, 0x100053232311156a, 0x100053432511156b, 0x100053632711156c,
  0x100053832911156d, 0x100058437516956f, 0x1000586377169570, 0x100058e37f169574, 0x1000590381169575, 0x1000275009061576,
  0x10002cd0090b9577, 0x1000325009111579, 0x100032706111157a, 0x10003290b911157b, 0x10003810b916957e, 0x100038311116957f,
  0x147b42526b213580, 0x1581000484274e72, 0x1e7247b42726b213, 0x1213582000484274, 0x1e7205b47f42726b, 0x1213583000484274,
  0x1274e7247f42926b, 0x126b213584000484, 0x1484274e7247f42b, 0x1e7226b215585000, 0x1217586000484274, 0x1000484274e7226b,
  0x1274e7226d217587, 0x126b219588000484, 0x1589000484274e72, 0x1484274e7226d219, 0x1e7226f21958a000, 0x121b58b000484274,
  0x1000484274e7226b, 0x1274e7226d21b58c, 0x126f21b58d000484, 0x158e000484274e72, 0x1eca4d347d2c326b, 0x126b58f0004de2ce,
  0x12ceeca4d347f2c3, 0x12c326b5900004de, 0x14de2ceeca4d3481, 0x14832c326b591000, 0x10004de2ceeca4d3, 0x14d34852c326b592,
  0x15930004de2ceeca, 0x1eca4d54852c326b, 0x126b5940004de2ce, 0x12ceeca4d74852c3, 0x12c326d5950004de, 0x15960004de2ceeca,
  0x1eca4d547f2c526d, 0x126d5970004de2ce, 0x12ceeca4d74812c5, 0x12c526d5980004de, 0x14de2ceeca4d7483, 0x14852c526d599000,
  0x10004de2ceeca4d5, 0x14d74852c526d59a, 0x159c0004de2ceeca, 0x14de2ceeca2c326f, 0x1eca2c526f59d000, 0x126f59e0004de2ce,
  0x12ceeca4d94852c7, 0x12c726f59f0004de, 0x14de2ceeca4db485, 0x14852c726f5a0000, 0x14de2ceeca05d4dd, 0x14852c726f5a1000,
  0x14de2ceeca0b34dd, 0x1eca2c52715a3000, 0x12715a40004de2ce, 0x10004de2ceeca2c7, 0x14d94852c92715a5, 0x15a60004de2ceeca,
  0x14de2ceeca2c3273, 0x1eca2c52735a7000, 0x12735a80004de2ce, 0x10004de2ceeca2c7, 0x12ceeca2c92735a9, 0x12c32755ab0004de,
  0x15ac0004de2ceeca, 0x14de2ceeca2c5275, 0x1eca2c72755ad000, 0x12755ae0004de2ce, 0x10004de2ceeca2c9, 0x12ceeca2cb2755af,
  0x131b2c55b00004de, 0x15b1000538328f22, 0x1538328f2231b2c7, 0x1f2231d2c75b2000, 0x12c95b3000538328, 0x1000538328f2231b,
  0x1328f2231d2c95b4, 0x131f2c95b5000538, 0x15b6000538328f22, 0x1538328f2231b2cb, 0x1f2231d2cb5b7000, 0x12cb5b8000538328,
  0x1000538328f2231f, 0x1328f223212cb5b9, 0x131b2cd5ba000538, 0x15bb000538328f22, 0x1538328f2231d2cd, 0x1f2231f2cd5bc000,
  0x12cd5bd000538328, 0x1000538328f22321, 0x1328f223232cd5be, 0x13252cd5bf000538, 0x1538328f225354df, 0x14df3252cd5c0000,
  0x1538328f220b5537, 0x14df3252cd5c1000, 0x1538328f2210b537, 0x1f2231b2cf5c2000, 0x12cf5c3000538328, 0x1000538328f2231d,
  0x1328f2231f2cf5c4, 0x13212cf5c5000538, 0x15c6000538328f22, 0x1538328f223232cf, 0x1f223252cf5c7000, 0x1f235e4000538328,
  0x1328ecb5e6000383, 0x131a32032231c31e, 0x1486484ae85e7000, 0x16bd05c47b5e8000, 0x15e9000eca274697, 0x12746976bd05c47d,
  0x105c47f5ea000eca, 0x1000eca2746976bd, 0x16976bd05c4815eb, 0x10615ed000eca274, 0x147a47c48047e6bd, 0x126b5ef000276274,
  0x100005e48305c6bc, 0x14d24d84da0b95f0, 0x16c97214dc4d44d6, 0x142ca905f10002d0, 0x12ce9258ff5f3000, 0x137d5f40002d063e,
  0x15f600066558c162, 0x15f800016937cbe4, 0x16956ec6ef0b84df, 0x1b405f90000b6696, 0x14de4dc4d24d84da, 0x12ca9305fa0004e0,
  0x12d02ce2cc2c22c8, 0x10001683735fc000, 0x15ff0001683795fd, 0x138037e3829b9009, 0x16bc06160000021c, 0x1601000276274696,
  0x14846966950608a7, 0x1909602000eca274, 0x170f6f96ee4ddb0f, 0x16ee4dd603000f22, 0x1f2264970f6f963f, 0x12ce0b4b0f605000,
  0x170f6f963f6ee716, 0x1327606000f22649, 0x1b867677466966b6, 0x195637d005609000, 0x100032632810d977, 0x137d00466487460b,
  0x137d21316560c000, 0x132632810d977956, 0x153053232960f000, 0x100052c52e11052a, 0x16b76a76a105b610, 0x1274612000eca65e,
  0x16bc05a26c26e272, 0x1275613000eca696, 0x1614000eca63e696, 0x153474676710c6b6, 0x18c7615000537b66, 0x127627426c27226e,
  0x1322324111616000, 0x1328b6632631a320, 0x163d64f003617000, 0x1219619000e7265f, 0x161a00066437d168, 0x166465f63d218002,
  0x165f37d61b00063e, 0x161c00063ebbc664, 0x14e04d64d44d2b0f, 0x106161e0004dc4de, 0x148547e47c6976bd, 0x137c74661f00063f,
  0x1000169380374376, 0x116937e37c745624, 0x137e63e325627000, 0x1000e7221821a169, 0x168b48469526f62a, 0x116962b000eca6bd,
  0x148495597d956962, 0x11659b862c000e72, 0x162d00038110b539, 0x138110b5391659ce, 0x15391659e062e000, 0x19a862f00038110b,
  0x100038110b539165, 0x17140b2b0d4dc630, 0x15346bd32437c58c, 0x10b5631000e72484, 0x16ee7146f92ceb18, 0x15396330002d0648,
  0x132832632410c31a, 0x10006ee6ed70e767, 0x12746a1694484634, 0x16350006bc6966b7, 0x165e6966b7060ad6, 0x1adcab66360006bc,
  0x1110637000486484, 0x197c32632453910c, 0x116937d639000163, 0x111132875163a000, 0x163b00097c326324, 0x197c326324538111,
  0x16642ce0b363c000, 0x163d0007156ef2d0, 0x163e000538110327, 0x1000747110750321, 0x174711076432363f, 0x116332610b641000,
  0x164200032832497d, 0x132497d16310c326, 0x169726b643000328, 0x164700005e0606a0, 0x110d52c52e536534, 0x1751745767757326,
  0x100053832832497d, 0x197d32631a97e648, 0x12c5649000328324, 0x10000b60b86ed716, 0x10b86f971a2c764a, 0x10b86ef64b0000b6,
  0x19832ca2cc2ce2c8, 0x132453897ff22381, 0x164c00032697d328, 0x10b92ce2ca2c82c2, 0x12c364d0003812cc, 0x12c964e0003810b9,
  0x12cb64f0003810b9, 0x15386500003810b9, 0x132631c31e328324, 0x16b6651000f222cf, 0x126c27047a47c480, 0x1000eca06026a05d,
  0x1000eca060275652, 0x1380bb2767110655, 0x1656000f2270e6e3, 0x174676c536664111, 0x126e05d6570000b9, 0x16a027406048426c,
  0x1696060484658000, 0x10006a06bd695274, 0x1695274696060659, 0x10006a06bd664649, 0x174776d53910b65b, 0x12d06bd6650b991f,
  0x12748cd8d865c000, 0x1671ae865d000276, 0x16c88d865e000486, 0x13749b965f000eca, 0x1380382372378376, 0x11626600006a037c,
  0x16bd66537c380168, 0x100021c880661000, 0x176c32611010b663, 0x10006a0163715665, 0x1671649664485664, 0x16650006c96a06bd,
  0x16ee4dfb18b2e0b5, 0x1000f2270f6f963f, 0x16976b626a6c8666, 0x166700005e65f060, 0x10b46f970f6ed0b8, 0x16ed0b96680006a0,
  0x165f72163d3809ad, 0x10b82cf66900005e, 0x110c32766a000f22, 0x166b0006a0536751, 0x1214216424426666, 0x166e000e72008005,
  0x13809b837c38237e, 0x116258637766f000, 0x197f9b8165671000, 0x19e0672000960956, 0x153253438110b6c8, 0x116552a52c52e530,
  0x1f220612cf673000, 0x12ce4dc0b9674000, 0x16a04dc675000381, 0x16f92ce6ee0b2714, 0x10b9676000381648, 0x10003812ce721671,
  0x148447cac1271677, 0x1215678000eca060, 0x163e666003422428, 0x1428217679000e72, 0x167a000e7266a003, 0x165f63e66666a003,
  0x166600567c000e72, 0x100021c63e212218, 0x121c21221886e67d, 0x163e65f64867e000, 0x121b67f000e72002, 0x1000e72008424426,
  0x1ae3380168162680, 0x1eca63e665adfadd, 0x176776c325681000, 0x100064966565e751, 0x12732cb4da4de682, 0x1000eca2ce05d485,
  0x111010c539b8d683, 0x10006656bd76c10b, 0x1006881a91670684, 0x1746110685000008, 0x132032232632410a, 0x110a68600053931a,
  0x116468700011010c, 0x131e688000168162, 0x132232631c324328, 0x137e68900031a320, 0x137a37837c380374, 0x168a000376372382,
  0x153453252a536538, 0x168b00052e52c530, 0x175168c000750bc9, 0x1744bbd68d000bc8, 0x1000746bbf68e000, 0x1690000bbe74768f,
  0x176d69100076cbe5, 0x1be676f692000be4, 0x1000740bb9693000, 0x1696000bea773695, 0x1bf1698000764bdd, 0x1bf0779699000778,
  0x1000bdf76669a000, 0x169c000bde76769b, 0x175369d000756bcf, 0x1bb273b69e000bca, 0x10001639b869f000, 0x16a1000bc81636a0,
  0x16a20001659b8bc8, 0x11636a30009b9169, 0x1bbc1636a40009ac, 0x11659acbbc6a5000, 0x10009ad1696a6000, 0x10001639afbbf6a7,
  0x16a90001659af6a8, 0x11696aa000165bbf, 0x1be59d56ab0009ae, 0x11659d56ac000163, 0x1000165be56ad000, 0x16af0009d41696ae,
  0x16b00001639d7be7, 0x1be76b10001659d7, 0x19d61696b2000165, 0x10009a81636b3000, 0x16b5000bb81636b4, 0x16b6000165bb89a8,
  0x1beb6b70009a9169, 0x19db6b80001639db, 0x1165beb6b9000165, 0x10009da1696ba000, 0x16bc0009cc1636bb, 0x1bdc6bd000bdc163,
  0x11696be0001659cc, 0x19e01636bf0009cd, 0x1000bf01636c0000, 0x10001659e0bf06c1, 0x16c30009e11696c2, 0x11636c40009ce163,
  0x1165bde6c5000bde, 0x19cf1696c60009ce, 0x10009be1636c7000, 0x16c9000bce1636c8, 0x16ca0001659bebce, 0x1bcb6cb0009bf169,
  0x19bb6cc0001639bb, 0x1165bcb6cd000165, 0x10009ba1696ce000, 0x16d00001659a36cf, 0x11696d1000165bb3, 0x131d52d6d20009a2,
  0x152b31f6d3000110, 0x100052d31f6d4000, 0x100011052f31f6d5, 0x16d70005313236d6, 0x13256d800052b325, 0x152f3256d900052d,
  0x10005313256da000, 0x16dc0005333256db, 0x16dd000110325535, 0x13276de00052b327, 0x152f3276df00052d, 0x10005313276e0000,
  0x16e20005333276e1, 0x15376e3000535327, 0x13296e4000110327, 0x152d3296e500052b, 0x100052f3296e6000, 0x16e80005313296e7,
  0x13296e9000533329, 0x11103296ea000537, 0x137d58d6eb000539, 0x158d37f6ec000168, 0x10005873816ed000, 0x16ef00058d3816ee,
  0x13836f000058f381, 0x15913836f100058f, 0x10001683836f2000, 0x138197c3261116f4, 0x11646f86f5000539, 0x138197c326110328,
  0x121621a86f6f6000, 0x17176f700021c214, 0x100038153916310d, 0x1eca0606976c86f8, 0x11101636fa00063e, 0x16fc000b70b64954,
  0x176d5390b97662c3, 0x105c0606fe000110, 0x1000eca6976a06bd, 0x195498869763c6ff, 0x132897697d320960, 0x1272274327701000,
  0x1976960954276061, 0x1954988325702000, 0x1766705000976960, 0x12c511053910d9ce, 0x17060000b82ce0b6, 0x1707000eca16937f,
  0x19cebdf382eca169, 0x165e27469570d000, 0x1000eca6bc6966b7, 0x147a48048427370e, 0x126d70f000eca060, 0x106047a48048405b,
  0x1710000eca6966be, 0x16bc6966c26be6b7, 0x1eca3723789ae380, 0x126b7110009ce382, 0x1e7265f63e666484, 0x1060484712000274,
  0x1274e7265f63e666, 0x16966be27227026e, 0x1218002713000eca, 0x163e00621c664008, 0x164f00871500065f, 0x1e7265f63e666664,
  0x1060695485717000, 0x100005e65f63c6b6, 0x165e21821a00971b, 0x186f71c00066421c, 0x100621c65e37d21a, 0x126f71e000168664,
  0x100005e6966be6bd, 0x127426e06005d71f, 0x1eca65e6966be6b7, 0x12746bd060720000, 0x166465e6966be6b7, 0x1665380722000eca,
  0x116238237e6bd37c, 0x153910a9ce723000, 0x10b82cef222c5110, 0x110decb165724000, 0x164f213727000328, 0x1275729000664008,
  0x172a000eca6bc664, 0x169606069563c8a7, 0x18a672b000eca274, 0x172c0002762748cc, 0x165f63d21821a003, 0x163e00872e000e72,
  0x172f00066465f63d, 0x11650b34df3276a0, 0x173100053910d381, 0x12766bc27469605d, 0x105b8a6695732000, 0x1b2fb0eb36664274,
  0x10004e04d24d4276, 0x16bc664696325733, 0x10b3b2fb364d6955, 0x153910d381165eca, 0x17360004e04d24d4, 0x16bc6966656be4de,
  0x1eca0b3b2fb0eb36, 0x12ce4e02c54d24d4, 0x16b76a105b737000, 0x16c8738000eca695, 0x13811650b33274df, 0x106173900053910d,
  0x10002766bc6966c9, 0x111053910a38173a, 0x10000b82cef222c5, 0x1b6416532769473c, 0x174400010d9cf380, 0x16966be6b76bc060,
  0x1b64165b0eb36325, 0x110d9cf380ecab2f]

def sharedLiveWords_3 : List Nat := [
  0x17460004e04d24d4, 0x132831c31e32497c, 0x137c163747000326, 0x13803723783826c8, 0x10b8b2f165748000, 0x110d2ce11010a2c5,
  0x16bc74a000eca539, 0x1b2fbbeb66956b0e, 0x10612c59cf380163, 0x132616974b000eca, 0x174c000eca539111, 0x1f224de6647142cd,
  0x12c42ca2c874d000, 0x12c238171a6f92cc, 0x12cb74e000f222ce, 0x10000b63817146f9, 0x1328326538164750, 0x13810b34de324110,
  0x131e2c97510002ce, 0x116532432610b31c, 0x10003810b3328538, 0x10b84d64da2cd752, 0x131e753000f224de, 0x132832432631a31c,
  0x1754000163752772, 0x100074675111031f, 0x16b705a6c24de756, 0x1eca2ce2c763f696, 0x16b765f061757000, 0x16c2758000276696,
  0x1eca63f69605a060, 0x1eca745169759000, 0x16ed71a2c775a000, 0x10b975b0000b66f9, 0x17210092ce2ca2c2, 0x12cd75c0002d0381,
  0x1924b34eca69605a, 0x16b775d000f220b8, 0x1e726646bc695696, 0x19242cc8fe75f000, 0x126f7600002d02ce, 0x1eca0606b665fad5,
  0x1bbf16876100005b, 0x17620006b66ef63f, 0x172070e6f82ce0b5, 0x10097630002d063f, 0x176400063f66521c, 0x12766656976bd061,
  0x16ef169381765000, 0x105b766000eca63f, 0x10000606bd697eca, 0x12762748a78c6767, 0x165e648005768000, 0x184f87576900021c,
  0x121c00376a00021c, 0x110b76b00063f665, 0x176c0006e238373b, 0x110c328539324326, 0x132776d00016376c, 0x176769774610cb67,
  0x16ed32976e0006b7, 0x116311176f000745, 0x177000032874676c, 0x1746767110697327, 0x163e7710006ef10c, 0x1e7263d65f64f008,
  0x152c530697772000, 0x196795598952e532, 0x132874676711031e, 0x184e7730006ef10c, 0x177400021c21a86f, 0x1e7200842842a217,
  0x126a4de2c3776000, 0x1eca2ce27426c26e, 0x110b696325777000, 0x16ef32874676c163, 0x163d66a215778000, 0x127406177a000e72,
  0x177d0002766966b7, 0x100065f63e21c009, 0x16966c905a6bc783, 0x12ce4df784000eca, 0x16c97216bd714381, 0x17860006ef0b6696,
  0x1000f226c97212cf, 0x172170f2ce0b9787, 0x12cd7880002d06f9, 0x17216bd7140b8670, 0x12cc930789000f22, 0x14df78a0002d02ce,
  0x10b66966bd7140b8, 0x1b34b0e78b0006ef, 0x14e04de6704d64da, 0x12c22c84d578e000, 0x1f222ce0b82cc2ca, 0x14d64da4dc790000,
  0x14de2cc2ca2c22c8, 0x16f96ed7142ce0b8, 0x10b84db792000f22, 0x17940000b66f9714, 0x10b66ed7140b82c9, 0x17140b82c3795000,
  0x12cb7960006ef0b6, 0x10000b66f97140b8, 0x10001639ae37d79a, 0x100665f63c21379b, 0x186f84d79c000008, 0x1000008e7263c665,
  0x164f63c66586f79e, 0x179f000008e7263e, 0x110b32737fb8f6bf, 0x165f6667a0000163, 0x1000008e7263e64f, 0x106026c26e47b7a1,
  0x12717a5000eca274, 0x14de2c82c22ca2cc, 0x12727a6000eca2ce, 0x126e47c47e47a64e, 0x16a727027405d26c, 0x17a70002764866b7,
  0x12c82c22ca2cc273, 0x17a9000eca2ce4de, 0x1000eca6c9671275, 0x132874676c1637ac, 0x163f7ad0006ef10c, 0x12cc4dc274ab6e72,
  0x1000bbe162534324, 0x1bbc63e65f1687af, 0x10001623763806bd, 0x17b3000be41697b0, 0x127426a27226e8a5, 0x16490037bc000276,
  0x1e7221863d214008, 0x16662180057bd000, 0x1ab57c000063e664, 0x148647c47e47a484, 0x14846914807c1000, 0x105d26c47c47e26a,
  0x1000eca27426e060, 0x169653632737f7c4, 0x13277c500010c165, 0x1376168380696536, 0x137d7c600010c162, 0x100010c76c162325,
  0x137f27410b65e7c7, 0x17c9000165696325, 0x12762748c726e8ce, 0x14824848cf7cd000, 0x127406005b47c480, 0x126b7ce0006966be,
  0x1000e7227486f484, 0x148426a272adf7d2, 0x16be27405b47a482, 0x164e7d3000eca6c2, 0x169632537f27410b, 0x110b0087d4000165,
  0x116569632537f63e, 0x132537f63e7d5000, 0x100010c746165696, 0x16c26956a72747d7, 0x100069663f6a16bc, 0x19ad9bf27437f7d9,
  0x17db0009d46969b9, 0x1168bbc9cf63e37d, 0x19cf63e7dc000162, 0x1168380696bbc9a9, 0x131d7df000162376, 0x100010c74676cb67,
  0x1f224de63f2cd7e0, 0x16f92cb7e10006ef, 0x17e20000b67146ec, 0x16ef0b67146f92c9, 0x12ca2c82ce7e3000, 0x16c26b72cc6952c6,
  0x16964de2c263f6bc, 0x1f224de2cf7e4000, 0x164a6640027eb000, 0x14d37f600063e65f, 0x1000f222c22c62c4, 0x15364df0b92cb7f7,
  0x174676c162380f22, 0x14df0b92c97f8000, 0x176c162380539536, 0x137d7fc00010c746, 0x10001621689bf9cf, 0x1324e72ac764e7fd,
  0x158cb1f2cc274534, 0x1ad765e7fe00037c, 0x12cc274534324e72, 0x17ff00037c58cb2f, 0x10b510b37c9086a0, 0x13781653805394df,
  0x1805000376382372, 0x127206048027063f, 0x19bf9cf05b47a482, 0x19d49d69da380696, 0x13763823723789ae, 0x137f8fc694806000,
  0x11655394df0b510b, 0x100032953880c000, 0x1590380f2253880d, 0x12746958a780e000, 0x100069663f06005b, 0x106005b27469580f,
  0x16bc63fe7266566b, 0x142665e810000696, 0x1e72008005212422, 0x12744808cf811000, 0x16966be66706005b, 0x137f111325813000,
  0x181400010c165696, 0x1e7263e66a008005, 0x100386f665815000, 0x10b5819000e72008, 0x14de2c22c46f870e, 0x10b381b000f220b8,
  0x10b871571b6e34de, 0x12cd81c0006eff22, 0x1821000f220b84de, 0x127426e27226a8c5, 0x1bdf58f82b000276, 0x1be6bea3806969ce,
  0x13823723789aebe4, 0x16a66bd274832000, 0x1000697eca6b6694, 0x1eca65e6b6275833, 0x1274694061834000, 0x18360006972766b6,
  0x163eeca6b6274060, 0x116216883a000697, 0x16b683d0006ef10c, 0x16bf6c3e72218003, 0x183e000697eca6bd, 0x1e7200366a64a217,
  0x163e66621583f000, 0x121b840000e72003, 0x14df841000e72008, 0x16b770e63e2ce0b2, 0x16ef6970b62d0715, 0x100370e275842000,
  0x16bf6c36a3664218, 0x110b715eca3276bd, 0x16ef697f22756539, 0x16bd274061843000, 0x147f844000697276, 0x16bf27405d8a6272,
  0x1482484845000eca, 0x127406005d8a6480, 0x1847000eca6bf6c3, 0x127426a2702728cd, 0x105d26f84a000276, 0x1000eca6bd68b664,
  0x127426e26c8cc84b, 0x14848a684c000276, 0x16bf6c327406005d, 0x148484e000697eca, 0x105d26e47a48026c, 0x1eca6bf6c3274060,
  0x18cd8a784f000697, 0x1008850000276274, 0x1000664218002214, 0x100066463e219855, 0x121866400263e857, 0x106085900000621c,
  0x1000697eca6bd05c, 0x1000eca05d6c885f, 0x186e00016937f867, 0x1000696746538327, 0x10b54df2cd53886f, 0x1871000696328746,
  0x116332876d326111, 0x131e324721895000, 0x198831a32032231c, 0x16c8899000539111, 0x116369732876d111, 0x110d11174689c000,
  0x110d11176c89d000, 0x105b0604858bd000, 0x105e32563e5376b6, 0x147b8c000010d163, 0x18c2000eca274060, 0x16c969627405a8cc,
  0x15385363258c4000, 0x18c600011052c52e, 0x175197c697324746, 0x18c900010d328110, 0x121800305b47a6b7, 0x13255376642746bc,
  0x100010d745757696, 0x105d47a6482738cd, 0x18cf000eca6a1060, 0x16b76a7e7266463e, 0x16c96966a1695691, 0x105a63f0608d0000,
  0x16c96966956b76a7, 0x16b76a73258d1000, 0x197c6966a1695691, 0x16b70618d20006c9, 0x18d30006c96966a1, 0x106005d26c26e65e,
  0x197c69637f326324, 0x18d400010d328163, 0x1e7266565f008003, 0x166b6674858d5000, 0x197c37f32632405d, 0x18d600010d328163,
  0x126e47c47e484480, 0x16916a706005d26c, 0x147e4848d7000eca, 0x106005d26c26e47c, 0x1eca6956916b76a7, 0x153832637d8db000,
  0x17579af956b6631e, 0x19bf6c8751745767, 0x110d3289ad9e19cf, 0x16b66a60618e4000, 0x18ea000eca697694, 0x18f7000169eca767,
  0x11118f9000746169, 0x1000746163328536, 0x10000b80b40b28fc, 0x12c22cc2c62ca8fd, 0x18fe0002c42ce2c8, 0x14d84da4de4dc4d6,
  0x13298ff0004d44d2, 0x13819af900000957, 0x1000539b67901000, 0x1903000bbf591902, 0x19040000b38ffb0f, 0x10b59050008ff0b5,
  0x10b98fe906000b0f, 0x10b82c34d3907000, 0x10004d32c5908000, 0x10000b82c54d5909, 0x190b0004d32c790a, 0x190c0000b82c74d7,
  0x12c990d0004d32c9, 0x14d72c990e0004d5, 0x10b82c94d990f000, 0x10004d52cb910000, 0x19120004d72cb911, 0x14db9130004d92cb,
  0x14dd9140000b82cb, 0x14d99150000b82cd, 0x12cf4db9160002cf, 0x10002cf4dd917000, 0x1000380590538918, 0x15383282c731d919,
  0x13282c931b91a000, 0x12c931d91b000538, 0x12c991c000538328, 0x191d00031f328538, 0x10005383282cb31b, 0x15383282cb31d91e,
  0x131f5382cb91f000, 0x15382cb920000328, 0x131d921000321328, 0x19220003285382cd, 0x100032831f2cd538, 0x13213285382cd923,
  0x15382cd323924000, 0x1325535925000328, 0x10004df3285382cd, 0x10b55372cd4df926, 0x1927000325538328, 0x132553753810b4df,
  0x131b9280002cd328, 0x19290003285382cf, 0x10003285382cf31d, 0x132831f5382cf92a, 0x13215382cf92b000, 0x12cf32392c000328,
  0x12cf92d000538328, 0x192e000328538325, 0x10002ce63e8ff925, 0x14da4d24dcb4092f, 0x19309300004d84de, 0x12ca2c22ce2c82cc,
  0x170f909b0f931000, 0x16499320006f94dd, 0x100070f63f4dd6f9, 0x163f2ce64970f933, 0x1000b0f0b46f9716, 0x10b52ce714b18934,
  0x13249350006486f9, 0x176753932831a326, 0x19360006ed10c70e, 0x10006ed0b87162c5, 0x10b86f971a2c7937, 0x14dfb1870f938000,
  0x10006f963fb2e0b5, 0x193a0000b82cf939, 0x16f993b0000612cf, 0x17142ce6a04dc0b2, 0x12c593c000381648, 0x12ce10a5391100b8,
  0x18a6b2f93d0009ce, 0x166469505bb364d4, 0x10004d2b0e276274, 0x1539325955b3693e, 0x1664b2f4d66966bc, 0x110d3811650b3eca,
  0x12c593f0004d24d4, 0x16656bc6964deb36, 0x14d4ecab0eb2f6be, 0x19400002ce0b34d2, 0x110a1105392ce2c5, 0x1b369410000b8381,
  0x16bc69610d6b76be, 0x1060b0e165325b64, 0x14d49cfb2f380eca, 0x16644de9420004d2, 0x171a9430002cd714, 0x12c22ca2ce3812c8,
  0x19440006f92cc2c4, 0x10003816f97142cb, 0x16f96ed71a2c7945, 0x12ca0b92c2946000, 0x10003817210092ce, 0x1eca696b34924947,
  0x19480000b805a2cd, 0x10002ce2cc8fe924, 0x10006c97212cf949, 0x16f92ce7210b994a, 0x16bd71494b00070f, 0x10006702cd7210b8,
  0x10002ce2cc93094c, 0x1b0e4da670b3494d, 0x14d594e0004de4d6, 0x10b82c82c22cc2ca, 0x17144db94f0002ce, 0x12c99500006f90b8,
  0x19510006ed0b8714, 0x10006f90b87142cb, 0x17146ec6f92cb952, 0x12c42c64d3953000, 0x14df2cb9540002c2, 0x10b9162380536746,
  0x12cd4de95500076c, 0x19306719560000b8, 0x131b9570002ce2c2, 0x15382ce2c82ca2c2, 0x12c26ed959000328, 0x12cc0b32c42c6714,
  0x17142c295a0000b8, 0x13242cc0b32c42c6, 0x131e10d31c3260b8, 0x195c000163328539, 0x105a3285397200b8, 0x174637f1636976c9,
  0x12746bc06195d000, 0x16be95e0006c9276, 0x105d4804828c7648, 0x1000eca6a1274060, 0x127497d06064895f, 0x110d3260b92cd324,
  0x137f1636a1328539, 0x165e66786f960000, 0x100000863f00642c, 0x163f00664e219962, 0x164931b963000008, 0x116353910d0b92cd,
  0x10b99312cd964000, 0x132853911010a326, 0x174637f1636c96a1, 0x127405d31a965000, 0x131e10d31c326324, 0x196600037f163328,
  0x12c22c82ca2cc91e, 0x12cc3239670006b7, 0x175174553910d0b9, 0x165f2c79680006a1, 0x153910d0b932563e, 0x12c62ce969000163,
  0x110d0b92cc63e274, 0x137f1636c905a539, 0x1eca6c9275974000, 0x165fe7263e97a000, 0x10b397b00063d64f, 0x170f6f96ed6ff0b8,
  0x197e0006972ce2c8, 0x12742ce26a4de2c3, 0x1649664985000eca, 0x100063e65f667212, 0x100863c212665986, 0x12748ccadc63e64f,
  0x163d6c298b000276, 0x105d8ccadc63e649, 0x198c000eca274060, 0x14d24d64de4dcb3a, 0x10b365e9900004d4, 0x176753910d3252cd,
  0x14d84dc6ed99a000, 0x10b30b82c22cc4d2, 0x15399a1000697714, 0x11636976c96a1328, 0x19a200074638037f, 0x16ed6ff2ce0b80b3,
  0x19a50006976f970f, 0x138037c3763749af, 0x137437e9a6000746, 0x100016838037c376, 0x19a800016837b9a7, 0x19a9000746b66329,
  0x137f6969b8b66111, 0x12ca6ec9aa000746, 0x16952ce0b80b52c8, 0x16c96956b79ae000, 0x1000eca6966bc6c2, 0x19b30006962cf9b1,
  0x16f96b670f4dc0b3, 0x17140b59b40002ce]

def sharedLiveWords_4 : List Nat := [
  0x17479bb0002ce63f, 0x110d9be00010b162, 0x19269c10000b510b, 0x19c40008fe2cc2c2, 0x10b5eca05a696714, 0x16ff4de4dc9c6000,
  0x19ca0000b56ed70f, 0x19cc0000b510b327, 0x116237638063e321, 0x19d300010b168696, 0x1000eca05bae96c8, 0x16a12cd70f65e9d5,
  0x10000b56966bc274, 0x127405b6a16b79df, 0x19e00006966bc63f, 0x10b563f6b670f71a, 0x12146490099e5000, 0x100063f65f21c63d,
  0x169448063d26f9e9, 0x1eca6c206047a05b, 0x10056336489ec000, 0x105b9f4000e72008, 0x12762746a16bd6b7, 0x16b76a76bc9f8000,
  0x19f900069627465e, 0x147a6a76bd64905b, 0x1eca6646716a06b7, 0x1be45387159fb000, 0x16961629fc0009d4, 0x1a000000b510b746,
  0x14df2746a16bd71a, 0x10000b569663f70f, 0x169616353937da04, 0x1a050000b510b168, 0x163f2746a006005d, 0x12706bda06000696,
  0x106066405b48026a, 0x1eca6496712746a0, 0x15392746a0a07000, 0x10b510b168696163, 0x16a197c380a08000, 0x116869616332537c,
  0x1324326b87a17000, 0x100010a74676cb66, 0x110a74676c31ba19, 0x105b65e6b7a1a000, 0x16962746be6c2060, 0x116363e37da20000,
  0x132710d37fa24000, 0x1a29000696163274, 0x1163746328326111, 0x137c97c380a30000, 0x1a38000696163325, 0x19ad9bf2746bc37f,
  0x1ad6a400006969b9, 0x10006962746c26b7, 0x1000163325111a4c, 0x16a76be66465ea4f, 0x1a500006962746b7, 0x163fe7263d65f003,
  0x1214002008a51000, 0x1a5200066466a006, 0x12746b76a76bd05b, 0x186e84fa56000276, 0x1005664a5700021c, 0x1a58000008214002,
  0x100621c42c00865e, 0x137c380a6100063f, 0x138237237837a163, 0x1538169a63000697, 0x197c3242cba65000, 0x1a79000326328538,
  0x170f2c3a7f0000b5, 0x163e7140b9a80000, 0x14d891ea830002ce, 0x1a850002ce63e70f, 0x163e168b8610c37d, 0x1a86000326b66162,
  0x1326b6616532410a, 0x1eca380169a8d000, 0x10b8a8e000326539, 0x12ce4de70f65e6ff, 0x163e70f0b9a8f000, 0x164e6ffa930002ce,
  0x12c20b82c84d24d8, 0x1003a950002ce4de, 0x1a9a00063e65f64f, 0x16b765f2c26ed0b8, 0x1a9c0002ce4de70e, 0x16bc6be6c26b765e,
  0x16f9a9f00069663f, 0x12ce63f70f4de0b8, 0x12c82ca4d7aa3000, 0x10002ce2c20b82cc, 0x12cc2c82ca8feaa5, 0x110aaab0002ce2c2,
  0x1000326b6616563f, 0x16bc6a06f94dfaac, 0x1380aae00069663f, 0x1000326539162696, 0x138116510b6ecaaf, 0x14df10bab0000539,
  0x169638116563e70f, 0x19546ecab1000539, 0x100053938116510d, 0x10b82c22cc10bab4, 0x1ab8000539381165, 0x165e70f6ffb0f0b8,
  0x170f0b9ab900063e, 0x1165abd00069763e, 0x1abf00069738063f, 0x138116570f0b810b, 0x137cace000539697, 0x100016363f696380,
  0x106005b6b76a7acf, 0x14dead100063f696, 0x12c84d24d82ca4da, 0x100063f2ce2c20b8, 0x170f2ce0b810bad6, 0x1539751745757697,
  0x105e0b910bad9000, 0x174577938063d65f, 0x12ceadd0005399ad, 0x170f6f96ed7216ff, 0x1326539adf000697, 0x131a10a324aeb000,
  0x14deaf0000326165, 0x163e71671a6ff65f, 0x12c20b82c84d24d8, 0x169505baf30002ce, 0x169663e65f6b76a7, 0x16a769505bb04000,
  0x100027627427226e, 0x16b66c205a060b05, 0x1b0700069627465f, 0x163e65f32511010a, 0x131e324b0a000165, 0x116575731a32031c,
  0x1009275b0f000326, 0x1325111b12000eca, 0x1b1b00076c63f757, 0x19ad9bf63e2ca381, 0x12ce2c20b391f9b9, 0x15381636f8b1d000,
  0x16b76a1381b1f000, 0x19ad9e19bf63f4df, 0x170fb210006960b3, 0x1324b22000326696, 0x13812ca2c22c82c4, 0x10003262ce0b3165,
  0x11653812c9324b2a, 0x131bb320003260b3, 0x126fb34000165767, 0x12746bc65f6b6695, 0x170e163b4f000696, 0x169505bb51000538,
  0x100069663f6b7060, 0x176765f6b6325b58, 0x1b5900053874663f, 0x131a324320757b67, 0x10b8b60000326165, 68722779798]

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
  0x3fffffffffffff])

noncomputable def c_B2 : List (List Nat) :=
  selectReplayEntries sharedLiveEntries (replayMask [
  0xffb7fdfdcffffff, 0x79fdf31ff7fffff, 0x77fffffffffffff, 0xffffffc2fbffffa, 0xfffff7ffffcffff, 0xfffffffffffedbf,
  0x23cffbfffefffff, 0x1fefeffffff5ff8, 0x3f7f7fffbfefef7, 0x7ffff97ff9ef9dd, 0x3dfffffdfffffff, 0x99eede7fffff9ad,
  0xfffffffbfbbefff, 0xf7ddffffff7f7ff, 0xfff0fffdfdfffff, 0xfffffffffff8f7f, 0xfffffffff7fffff, 0xf5f11efbceef8f5,
  0x426fe03dffffbfb, 0xfffee03fffffffe, 0xfe7fffff7bde9ff, 0xfffffffe68fffff, 0xfffffffffffffff, 0xfffdbffffffffff,
  0xfdf7effffb7ffff, 0xfffffffffffffff, 134217727])

noncomputable def c_B3 : List (List Nat) :=
  selectReplayEntries sharedLiveEntries (replayMask [
  0xfe978dfcc7ffedb, 0x60fdf01ff7fefdf, 0x37fbfdfeffbfffc, 0xfff5ffc2fbdfce2, 0xbdff7779ff8ffe7, 0x7ef7e7fffbfedbe,
  0x23cfcb957e7fbfd, 0x1f6faffbfff5ef8, 0x3f7f7ffbbb83ef4, 0x79fef97ff9ec1d9, 0xd7ffffdfffff27, 0x99ee967ffdff9ad,
  0x5ffffbf9f99efff, 0xe7917ffe135f7df, 0xfef0bf35f5f005f, 0xdf717bfeff78d7f, 0x7fe87feef7ffdff, 0xf5800000004d081,
  0x4260e03dfefe3fb, 0xf1f0a030000007e, 0xce6f1eeb63c41ff, 0xff7eeffe68afddf, 0xfff6deffefeefff, 0xff3c9f8979ffe7f,
  0x3dd6ac4a3a43eb8, 0xf947ffffdbdf800, 0xffffffff9ccc7d7, 0xfffffffffffffff, 0x1ffffffffffffff])

noncomputable def c_B4 : List (List Nat) :=
  selectReplayEntries sharedLiveEntries (replayMask [
  0xfc9785bcc7fecdb, 0x60fdf01f774efdb, 0x37fbfdfe7f3fef8, 0xfff5ffc2fbdfce2, 0xbd3f7679bf8ffe7, 0x7ef7e7fffafedbe,
  0x2207c3117e7fb75, 0x1f6fac1ba165ef8, 0x3f7f7ffbbb83ef4, 0x79fef97ff9ec1d1, 0xd7bfffdbfffb27, 0x996a947ff9cf9ad,
  0x4fbffb99b19efff, 0xe7117ffe115f7de, 0x7af0be35f5d0053, 0x8f7173feff78d7f, 0x7fe87feed7fedf7, 0xf1800000004c081,
  0x4060e03582fe3fb, 0xb1f0a030000007e, 0xc66f1eea23c41fd, 0xff7eefdc68afdd7, 0xfff6deffefaefff, 0xff3c878979fb83c,
  0x3c46a4423a42e98, 0x7947aebed9d7800, 0xbdffffff1cc4795, 0xfeffffedbfffdff, 0xe2607cdfdfdff2f, 0xfffffffffff])

noncomputable def c_B5 : List (List Nat) :=
  selectReplayEntries sharedLiveEntries (replayMask [
  0x7c97053c81a28db, 0x60fdf01f774efdb, 0x373bedfe5f1bef0, 0xfbf5fbc2fbdfcc2, 0xbd3f0279bf8fcc7, 0x7cf5e77ffa7edbe,
  0x200582117e7fa75, 0xf67881ba104e48, 0x376b3ffb3803ef4, 0x79fec97ff9ec151, 0x87bffe9b36a007, 0x986a005e18459ad,
  0x439ffb99918c705, 0xc7113ffe015f3ce, 0x7870a2347450003, 0x8f7173feff78c7c, 0x37e87feed7fe5b7, 0x81800000000c001,
  0x4060e02582f83c3, 0xb1f0a0300000042, 0x466f14ea23c403c, 0xff7eafdc68addc5, 0x7ef6deffafaefff, 0xed1887816933020,
  0x3c46a4021a40e98, 76693323722348544, 0xb9d47eff1cc4394, 0xfeffffad8f2fddf, 0xe26078d3df55b27, 0xffff017d40b9d5f,
  8388607])

noncomputable def c_B6 : List (List Nat) :=
  selectReplayEntries sharedLiveEntries (replayMask [
  0x7894051c01a20db, 0x60fdb0056040fc2, 0x171189ce5f192b0, 0xd370f842bb9f802, 0x3d0e0071a30bc07, 0x7cf5e73d9a08db4,
  0x200182117e3aa15, 0xc42001ba104848, 0x332b3fab2003894, 0x1940c12fe900141, 0x5bdfe9b32a005, 0x9068005618418a4,
  0x31e7919918c705, 0xc1113eb20146148, 0x780082344440001, 0x8f7173feaf78c3c, 0x35e87fead7fe597, 4503599627419648,
  2589442, 76281926301777984, 0x426f142201c4008, 0xff7eafdc68ad4c5, 0x7e06defeafacfef, 0xe90006006120020,
  0x3c4424001800498, 4582805335267328, 0x31447efc1cc4384, 0xfe7f842d8f2fdc2, 0x420078d3dd45920, 0x899e01594098c5f,
  0xfffffffffafe87f])

def replayPairs0 : Array (Nat × Nat) := #[
  (1209, 631), (1205, 541), (1207, 3787), (95, 1207), (887, 95), (1678, 1863), (806, 0), (1203, 3699),
  (1689, 1894), (1707, 2517), (1206, 1069), (7, 1203), (1704, 3007), (3007, 1678), (806, 7), (2299, 178),
  (2680, 181), (1680, 1901), (3038, 1689), (1775, 0), (1210, 1159), (1708, 3045), (1777, 899), (0, 2680)]

def replayPairs1 : Array (Nat × Nat) := #[
  (1676, 1860), (3045, 1680), (1711, 2519), (1674, 1872), (181, 0), (1632, 2176), (1703, 2479), (1719, 2523),
  (1554, 629), (2480, 719), (3787, 1209), (2360, 719), (1224, 3875), (1691, 1878), (1698, 2476), (1670, 356),
  (1204, 7), (3004, 1676), (1520, 2704), (3699, 1205), (1695, 3016), (3016, 1674), (1730, 2510), (2307, 2303)]

def replayPairs2 : Array (Nat × Nat) := #[
  (1, 90), (1212, 183), (1699, 3004), (1731, 3038), (1213, 721), (1684, 1907), (381, 1725), (0, 887),
  (1531, 883), (2309, 185), (1532, 889), (365, 885), (2782, 1337), (1535, 97), (1208, 95), (3022, 1691),
  (1, 92), (1694, 2488), (2303, 2309), (3786, 0), (185, 2360), (1720, 3051), (1669, 268), (1681, 1903)]

def replayPairs3 : Array (Nat × Nat) := #[
  (3051, 1684), (1840, 93), (1047, 2388), (2304, 2919), (1159, 1209), (1732, 3038), (889, 1531), (1101, 2422),
  (93, 1), (841, 9), (541, 1632), (1672, 894), (883, 1777), (0, 4), (1686, 806), (218, 713),
  (1019, 2862), (2388, 717), (1067, 2429), (1735, 3022), (1916, 9), (2239, 1147), (931, 2246), (3787, 1224)]

def replayPairs4 : Array (Nat × Nat) := #[
  (1712, 3047), (1727, 3056), (1069, 1520), (1048, 2916), (7, 1205), (2059, 809), (2686, 707), (2955, 806),
  (541, 1206), (3047, 1681), (2308, 2831), (366, 887), (1018, 2334), (1233, 3699), (1102, 2950), (397, 1731),
  (1687, 1912), (2291, 3875), (1062, 273), (1058, 2391), (1736, 3022), (357, 897), (627, 1241), (357, 0)]

def replayPairs5 : Array (Nat × Nat) := #[
  (267, 181), (547, 1153), (1669, 266), (3056, 1687), (2511, 1732), (420, 1718), (0, 2291), (97, 1840),
  (1734, 2494), (1505, 1426), (1913, 97), (3787, 1554), (1700, 3004), (1846, 91), (711, 1806), (0, 806),
  (2132, 537), (1337, 806), (377, 891), (268, 1775), (262, 797), (1687, 0), (897, 0), (362, 1772)]

def replayPairs6 : Array (Nat × Nat) := #[
  (389, 1815), (1617, 629), (1676, 3005), (360, 1684), (2134, 2), (631, 1208), (505, 1151), (85, 623),
  (504, 1149), (1040, 2400), (273, 1669), (2517, 381), (1041, 2928), (624, 1235), (387, 1727), (422, 1806),
  (84, 621), (1109, 2406), (164, 709), (361, 1670), (1700, 2476), (631, 1718), (2391, 1062), (1686, 181)]

def replayPairs7 : Array (Nat × Nat) := #[
  (422, 2511), (3699, 1206), (837, 1648), (252, 797), (361, 1777), (2956, 3787), (165, 711), (1240, 3787),
  (658, 1772), (2111, 539), (1110, 2934), (885, 2743), (1732, 2510), (346, 887), (256, 1596), (1149, 505),
  (585, 1247), (1686, 0), (1501, 3963), (355, 885), (1238, 3699), (352, 1784), (1680, 3044), (1086, 2435)]

def replayPairs8 : Array (Nat × Nat) := #[
  (1686, 357), (383, 1813), (1726, 2528), (2243, 1334), (355, 895), (873, 2212), (932, 2774), (324, 1630),
  (2, 180), (355, 0), (718, 0), (1689, 3039), (1075, 2431), (184, 1686), (181, 2299), (2470, 891),
  (2848, 1807), (91, 1), (348, 891), (319, 795), (1706, 2517), (2950, 711), (717, 1790), (2519, 389)]

def replayPairs9 : Array (Nat × Nat) := #[
  (1875, 799), (1337, 2059), (2658, 361), (1484, 1960), (721, 1212), (1223, 3787), (428, 2495), (681, 2956),
  (2579, 267), (1486, 1951), (385, 1639), (266, 2391), (1592, 893), (399, 1819), (2176, 1520), (373, 897),
  (2202, 268), (2471, 809), (268, 2391), (2517, 383), (962, 2828), (1696, 3016), (1697, 361), (649, 1784)]

def replayPairs10 : Array (Nat × Nat) := #[
  (631, 1707), (2479, 365), (1598, 184), (2590, 354), (0, 1501), (0, 2), (884, 2215), (3698, 0),
  (332, 1614), (579, 1239), (717, 2935), (1657, 1631), (1752, 1327), (1481, 359), (322, 801), (396, 1643),
  (2704, 1205), (121, 619), (621, 85), (888, 882), (1337, 0), (1691, 3023), (658, 2917), (1671, 804)]

def replayPairs11 : Array (Nat × Nat) := #[
  (668, 1335), (2495, 1736), (2523, 397), (1751, 1325), (1678, 3006), (1598, 357), (897, 357), (278, 1637),
  (1677, 3007), (686, 1815), (2517, 377), (2523, 1711), (1901, 1704), (1247, 2388), (583, 1245), (2505, 807),
  (357, 1686), (1487, 1989), (6, 618), (2176, 1206), (80, 627), (1640, 719), (670, 2918), (1027, 2846)]

def replayPairs12 : Array (Nat × Nat) := #[
  (1094, 2440), (1725, 1535), (2519, 387), (1706, 3045), (1687, 355), (2510, 422), (428, 1790), (1807, 422),
  (2997, 897), (167, 715), (940, 2230), (1214, 1249), (704, 1323), (651, 1325), (1702, 3007), (413, 883),
  (1878, 97), (410, 1824), (1736, 2494), (1879, 90), (1337, 357), (896, 1686), (2309, 2302), (224, 2319)]

def replayPairs13 : Array (Nat × Nat) := #[
  (97, 1), (1862, 0), (1697, 2489), (362, 2477), (1684, 1846), (427, 1702), (537, 2134), (1479, 4051),
  (808, 1337), (3787, 1210), (166, 713), (181, 2), (887, 365), (5, 530), (1266, 1151), (254, 801),
  (1718, 3051), (267, 1599), (2774, 931), (356, 1703), (2479, 366), (418, 1630), (1860, 1047), (1337, 808)]

def replayPairs14 : Array (Nat × Nat) := #[
  (740, 1425), (2523, 399), (3875, 1212), (1686, 360), (1026, 2318), (2157, 1336), (354, 1337), (9, 0),
  (3, 0), (941, 2758), (555, 1155), (1560, 537), (711, 2951), (324, 2423), (1729, 2529), (269, 1337),
  (369, 893), (541, 1916), (2110, 533), (1325, 1752), (3044, 1706), (1862, 1678), (1737, 1687), (2390, 795)]

def replayPairs15 : Array (Nat × Nat) := #[
  (711, 164), (1485, 1948), (630, 0), (883, 2743), (263, 799), (359, 1596), (1523, 1637), (549, 1157),
  (1648, 841), (245, 803), (3875, 1213), (1070, 2428), (961, 2300), (357, 889), (1667, 1648), (326, 1718),
  (2215, 885), (1421, 1523), (509, 1157), (267, 1669), (2, 837), (184, 718), (1047, 1861), (693, 1819)]

def replayPairs16 : Array (Nat × Nat) := #[
  (2916, 1047), (2334, 218), (184, 1807), (77, 621), (276, 803), (124, 625), (578, 1237), (450, 1061),
  (1770, 1421), (895, 1672), (258, 1684), (269, 0), (1241, 624), (1229, 3699), (1894, 1102), (2510, 420),
  (894, 381), (2150, 895), (2294, 361), (228, 715), (2419, 629), (637, 1702), (1337, 2658), (357, 1598)]

def replayPairs17 : Array (Nat × Nat) := #[
  (0, 1209), (0, 1484), (891, 346), (369, 1599), (3874, 0), (451, 1063), (132, 627), (11, 1156),
  (3699, 1223), (1265, 1149), (1872, 1041), (272, 795), (96, 628), (1628, 2792), (1629, 2264), (882, 898),
  (1710, 3047), (1900, 1680), (1670, 354), (804, 1233), (1076, 2959), (280, 1725), (267, 2390), (2488, 1697)]

def replayPairs18 : Array (Nat × Nat) := #[
  (2155, 361), (2476, 362), (1878, 1731), (1068, 2957), (178, 1019), (1026, 1791), (2958, 631), (345, 885),
  (1503, 811), (713, 167), (584, 2831), (2, 178), (1901, 1067), (1686, 3786), (842, 2158), (981, 2341),
  (1046, 2401), (0, 1505), (1114, 2934), (268, 1058), (215, 2335), (1059, 2919), (893, 1672), (891, 1532)]

def replayPairs19 : Array (Nat × Nat) := #[
  (1894, 1101), (1926, 185), (418, 2511), (3039, 1732), (2060, 1336), (2105, 354), (2478, 1702), (2476, 355),
  (2488, 352), (184, 706), (612, 1731), (2334, 1019), (2794, 266), (628, 630), (360, 0), (661, 1325),
  (1556, 2247), (5, 0), (1599, 0), (712, 714), (645, 1327), (1061, 451), (109, 2258), (97, 1617)]

def replayPairs20 : Array (Nat × Nat) := #[
  (2476, 360), (1860, 1695), (179, 2), (981, 1812), (90, 1737), (1830, 1615), (1336, 670), (1907, 1712),
  (361, 2105), (2862, 627), (1023, 2862), (2653, 1686), (0, 2955), (1482, 901), (356, 887), (347, 889),
  (1155, 11), (712, 706), (711, 7), (1069, 1205), (662, 1327), (808, 0), (479, 1065), (1571, 1861)]

def replayPairs21 : Array (Nat × Nat) := #[
  (649, 2929), (804, 806), (275, 801), (243, 799), (1336, 0), (1900, 1862), (734, 1415), (355, 1670),
  (2477, 1700), (1834, 2214), (706, 718), (623, 504), (1894, 1727), (1912, 1699), (693, 2962), (2928, 649),
  (706, 1246), (1598, 896), (1630, 1696), (1812, 681), (893, 2150), (2305, 1425), (0, 2307), (1614, 2425)]

def replayPairs22 : Array (Nat × Nat) := #[
  (2483, 1812), (1686, 354), (2554, 1813), (2613, 1862), (631, 2480), (2865, 795), (3042, 354), (0, 1479),
  (1240, 1234), (344, 883), (0, 1210), (1639, 396), (893, 2253), (622, 620), (1050, 2389), (0, 1205),
  (653, 1329), (646, 1331), (1235, 627), (1646, 887), (1674, 3017), (2476, 357), (0, 1233), (915, 2787)]

def replayPairs23 : Array (Nat × Nat) := #[
  (2934, 717), (2479, 373), (2517, 1708), (1696, 2488), (1861, 2428), (1108, 2423), (2422, 326), (1596, 1336),
  (1000, 2347), (2510, 413), (93, 628), (1150, 1148), (1945, 2478), (2375, 2340), (2919, 668), (1087, 2963),
  (2493, 269), (0, 2782), (714, 897), (2914, 1686), (1502, 271), (215, 707), (169, 717), (619, 124)]

def replayPairs24 : Array (Nat × Nat) := #[
  (72, 623), (1106, 2950), (182, 2342), (352, 2489), (1095, 2968), (982, 2869), (1066, 2429), (1671, 798),
  (1705, 361), (1739, 2491), (269, 807), (1672, 892), (304, 1731), (85, 2214), (936, 2774), (883, 1532),
  (885, 1719), (92, 884), (1686, 267), (808, 1775), (248, 1696), (1945, 893), (268, 0), (1895, 1689)]

def replayPairs25 : Array (Nat × Nat) := #[
  (989, 2343), (2289, 1775), (2381, 1237), (2388, 1246), (895, 0), (2375, 716), (220, 717), (268, 1067),
  (804, 1751), (1686, 1337), (1599, 357), (1819, 1711), (367, 891), (412, 1913), (11, 1154), (163, 707),
  (27, 535), (623, 6), (147, 711), (541, 1204), (709, 2951), (1558, 3), (843, 2686), (476, 1059)]

def replayPairs26 : Array (Nat × Nat) := #[
  (1719, 1686), (79, 625), (1387, 273), (718, 897), (1046, 273), (1705, 2478), (1774, 1423), (269, 1669),
  (269, 2390), (1436, 623), (184, 0), (988, 2871), (1106, 2422), (1149, 1266), (629, 1630), (629, 1245),
  (895, 896), (1617, 96), (1058, 269), (899, 1531), (1702, 2479), (314, 1648), (3007, 740), (3786, 267)]

def replayPairs27 : Array (Nat × Nat) := #[
  (681, 1813), (316, 1736), (1398, 9), (1860, 1048), (1946, 531), (1951, 1638), (1952, 1147), (714, 706),
  (1325, 653), (2758, 940), (667, 1335), (1669, 272), (1085, 2963), (897, 1672), (2109, 535), (1862, 1686),
  (2516, 1706), (719, 2308), (2327, 896), (1598, 1686), (1772, 962), (1235, 1018), (184, 357), (2753, 354)]

def replayPairs28 : Array (Nat × Nat) := #[
  (2803, 273), (663, 1329), (664, 1331), (83, 619), (87, 627), (149, 715), (807, 9), (1550, 809),
  (1703, 1719), (864, 2224), (544, 1147), (1153, 549), (2704, 837), (954, 2312), (155, 709), (804, 2655),
  (0, 1224), (1701, 2477), (2704, 1667), (1667, 8), (805, 1671), (95, 1209), (1805, 627), (567, 2841)]

def replayPairs29 : Array (Nat × Nat) := #[
  (1001, 2875), (807, 1686), (1925, 719), (899, 1730), (360, 2477), (1686, 896), (420, 2511), (1686, 268),
  (716, 1702), (0, 2289), (2306, 2303), (184, 2309), (178, 1018), (999, 2875), (1686, 585), (2514, 1736),
  (2591, 893), (0, 2590), (2619, 1337), (1327, 266), (185, 2299), (1807, 1686), (1492, 2000), (889, 2215)]

def replayPairs30 : Array (Nat × Nat) := #[
  (317, 1737), (91, 621), (349, 1608), (267, 805), (1067, 1900), (803, 2127), (26, 533), (1147, 547),
  (801, 704), (12, 1244), (210, 715), (1631, 1598), (1101, 267), (383, 2516), (799, 1671), (895, 1571),
  (1907, 1086), (631, 1247), (1230, 3699), (128, 2231), (93, 96), (371, 895), (891, 1703), (258, 2389)]

def replayPairs31 : Array (Nat × Nat) := #[
  (1631, 418), (531, 1155), (916, 2259), (178, 1637), (9, 1667), (1100, 2441), (267, 355), (2388, 258),
  (2916, 658), (1025, 2335), (883, 1698), (892, 1238), (1958, 627), (886, 354), (1101, 1895), (2, 1657),
  (1598, 895), (2014, 797), (848, 7), (216, 709), (1894, 1699), (1837, 1636), (2259, 3), (1337, 355)]

def replayPairs32 : Array (Nat × Nat) := #[
  (711, 2300), (980, 2869), (1903, 1708), (2894, 355), (2957, 95), (3002, 1687), (0, 1486), (1, 96),
  (622, 85), (625, 6), (540, 0), (2477, 356), (807, 2126), (539, 5), (86, 625), (379, 1637),
  (533, 27), (10, 1066), (1385, 803), (1059, 479), (1097, 2441), (1384, 801), (1052, 2916), (705, 1329)]

def replayPairs33 : Array (Nat × Nat) := #[
  (620, 93), (713, 210), (1069, 1632), (354, 0), (1727, 397), (1755, 1333), (686, 2958), (287, 1639),
  (302, 1643), (1236, 1234), (2831, 579), (622, 109), (2258, 1265), (357, 888), (332, 2407), (426, 2495),
  (814, 7), (2406, 332), (1861, 1676), (961, 1773), (917, 2787), (593, 1725), (354, 1694), (1648, 1628)]

def replayPairs34 : Array (Nat × Nat) := #[
  (1862, 808), (656, 1684), (1337, 807), (702, 1824), (356, 1707), (891, 365), (1415, 1646), (1922, 90),
  (1630, 1916), (575, 2829), (217, 711), (585, 2830), (1872, 1875), (2272, 809), (712, 184), (2301, 1244),
  (2420, 97), (2300, 716), (97, 2239), (717, 2375), (797, 254), (2919, 2471), (533, 1657), (2340, 981)]

def replayPairs35 : Array (Nat × Nat) := #[
  (3006, 2305), (575, 1684), (706, 1686), (1480, 3188), (274, 799), (279, 1724), (629, 1209), (707, 166),
  (2478, 367), (970, 179), (896, 360), (1534, 9), (625, 87), (0, 1213), (581, 1243), (1637, 385),
  (1546, 2164), (709, 165), (804, 808), (319, 2423), (1630, 2489), (209, 713), (715, 1529), (3007, 734)]

def replayPairs36 : Array (Nat × Nat) := #[
  (885, 366), (2391, 262), (1769, 809), (804, 267), (849, 2158), (164, 2302), (1806, 621), (289, 1727),
  (1903, 1075), (600, 1727), (2253, 1834), (803, 1671), (706, 714), (1598, 267), (670, 1337), (1912, 1094),
  (1684, 3050), (573, 1596), (2400, 248), (1922, 1724), (1940, 707), (1967, 361), (128, 619), (1980, 5)]

def replayPairs37 : Array (Nat × Nat) := #[
  (2519, 1532), (0, 1670), (246, 1608), (97, 1879), (719, 1707), (1048, 1861), (1239, 578), (2422, 319),
  (1731, 1727), (885, 1694), (2488, 348), (1862, 1736), (1863, 268), (706, 184), (2951, 1106), (2271, 360),
  (1807, 711), (179, 2299), (634, 1243), (1030, 2846), (2831, 583), (730, 1772), (2469, 894), (383, 897)]

def replayPairs38 : Array (Nat × Nat) := #[
  (1648, 2110), (719, 165), (797, 1671), (807, 2493), (897, 1598), (2327, 1424), (2623, 2774), (357, 806),
  (3045, 2554), (2687, 185), (181, 887), (2722, 1239), (1894, 2865), (1806, 2686), (0, 2956), (3035, 1687),
  (0, 1480), (357, 4), (660, 1323), (806, 268), (92, 623), (874, 2740), (326, 2423), (802, 2655)]

def replayPairs39 : Array (Nat × Nat) := #[
  (1598, 0), (1228, 3699), (513, 1153), (631, 1535), (74, 627), (329, 2407), (2422, 1102), (795, 322),
  (1249, 1213), (7, 716), (889, 355), (629, 1535), (797, 263), (1679, 3045), (1733, 2511), (1671, 806),
  (1397, 9), (1451, 629), (357, 712), (2919, 670), (1052, 2388), (2862, 631), (356, 1708), (902, 2255)]

def replayPairs40 : Array (Nat × Nat) := #[
  (1114, 2406), (354, 1698), (1336, 808), (1529, 716), (1894, 2246), (1401, 97), (331, 803), (1878, 1109),
  (1718, 2523), (1872, 1040), (334, 1702), (2440, 316), (426, 1614), (2479, 1945), (1109, 1879), (3005, 1700),
  (1599, 1686), (2017, 713), (1110, 1879), (891, 1672), (1402, 185), (806, 1686), (709, 217), (9, 2111)]

def replayPairs41 : Array (Nat × Nat) := #[
  (627, 2118), (2127, 532), (2528, 410), (1681, 3046), (1710, 2519), (1365, 1334), (809, 2271), (2290, 183),
  (2303, 2479), (2306, 2831), (2310, 1235), (715, 2300), (808, 90), (706, 1719), (1598, 583), (2300, 710),
  (1631, 2109), (431, 1611), (804, 1598), (355, 1686), (2501, 1246), (893, 2469), (1069, 2647), (1247, 714)]

def replayPairs42 : Array (Nat × Nat) := #[
  (806, 2956), (1223, 3698), (1504, 1339), (1509, 3787), (800, 794), (628, 3786), (265, 803), (273, 797),
  (1396, 1424), (4, 356), (707, 218), (1686, 1862), (2523, 396), (90, 1719), (90, 619), (1327, 661)]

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
  0x24a763b9278001113, 0x2c6b24e31a4940c63, 0x24c3633926d8ca49f, 0x279e238bde8994166, 0x24a6791132421c4bf, 0x20b625d9d1884ac75, 0x23cf6399295d944c8, 0x24a49e2817896e6ee,
  0x20062599a586eec71, 0x249a31f0c998de4a3, 0x2fd38f5cc7c944c6c, 0x24c47e9c7ae1a24b2, 0x25cb262bf4e3d71c1, 0x30af2633f4e3d6595, 0x337489e92758e9374, 0x2c749ba42d4942c74,
  0x24a863a4dd21da4a6, 0x24a963a4dd0f8e5d0, 0x24aa63a4dd0f305d1, 0x24ab63a4dd0f965d2, 0x24ac63a4dd0f785d3, 0x25d5256b1d26e92a2, 0x25d625731d26e87be, 0x25d7257b1d26e87ae,
  0x25d825831d26e87ab, 0x25d9258b1d26e8793, 0x30ed7e9c7adef6583, 0x30af868c704f7c5d5, 0x33c57651321e444c9, 0x24da1bf93606fa4d6, 0x2be41738e0c9b8381, 0x253d1ba94f17be301,
  0x237b2a10de4a7e377, 0x20090b192302ca475, 0x29b80ac05a0008372, 0x31eb7bd9614bb4469, 0x30af868c2d627afd3, 0x2f22264960cbb31c1, 0x237d26b4f15d944c8, 0x24dc1c093686fe4d8,
  0x2bbe16eaef45b0383, 0x25431bc95006ee53e, 0x3375238058c8d637b, 0x23732b6a6e48d2168, 0x2f7b2c3976c01318b, 0x30d185ac2bdfa71eb, 0x25d92c2976a38313d, 0x2eca2643c88992583,
  0x237f26c0df49ad3c5, 0x22d31c193707024da, 0x23792a0aef85bcbc9, 0x24700b1919c6f6544, 0x256d4d691b42d1375, 0x20098e10dd4adc373, 0x2fd38f5bdecb125dc, 0x31c1857c3461db13d,
  0x25d92c29768b0e5db, 0x2eca2643c88992583, 0x237f26c0df49ad3c5, 0x22d91c193707024da, 0x237b2a2af905d4bbd, 0x21689ba91d42c646b, 0x256e1b995b5372469, 0x20098e18ddcade375,
  0x30af2ca972c00108e, 0x24c98e0c2d61a30ed, 0x259326e8e0c9b8f22, 0x24db1c09369d944c8, 0x24d91bf936278a591, 0x258d26b8df49ac58f, 0x25db2c29768b065d9, 0x258a0071624bb8587,
  0x24675f20bad7922d4, 0x24720b44dd48ea163, 0x23752b70dccada9ae, 0x32381bc95c06ee56f, 0x24c07bdc322420009, 0x33c6260bdee19118c, 0x30c882a9309ef70c8, 0x25572ca972e226f7b,
  0x25852a6160ca96382, 0x254f2c49538b0e54d, 0x258f2a89634aa058b, 0x2b982f10038b22552, 0x2eca2644f18000f23, 0x253726a14d49a53c5, 0x22b92958ae0a724d5, 0x253115d94bc57452d,
  0x2f232f18034a662bc, 0x31138769e7e5b4383, 0x25539e34842545055, 0x247691ca784914168, 0x29ae2391db03009d4, 0x24c808895f8e8c176, 0x24d49e294e49aaeca, 0x2b982f114d49a4537,
  0x2420085000c21a44a, 0x32759bb2e30852b66, 0x252f15094b4541276, 0x238308594e0bc800d, 0x30558899e7e5b4590, 0x21682a9cf1a11d0ed, 0x24293b606013a8476, 0x252d15014bc542b8c,
  0x24203a305d935c472, 0x25e39bb49d64ecb66, 0x31142ab0e04ae8f23, 0x33c700694dca74535, 0x33c81910c7063c328, 0x2327269cf16318000, 0x2ae82f3002064a4d1, 0x247b10c800090c484,
  0x221c23f886c8fa21a, 0x247b2f3c71043a481, 0x316c9e49a5cd7a05c, 0x24ee55b87dc0bf069, 0x227127989bc9e026d, 0x30ee02d8dc84e64f7, 0x25e81c123300b52db, 0x33c934b9af40b847d,
  0x30127ea11ecbce000, 0x24f413793c55ba1ff, 0x30a51bd89cc9f0271, 0x200695189acab0060, 0x205c23f97a40a826c, 0x25e80004f24d2e6bd, 0x30127ea11ecbce47d, 0x24f913893d55ba200,
  0x255803042946f6273, 0x200695189b4ab226b, 0x26bd02e1204bd52dc, 0x247f2f48002792697, 0x2fd423d979c8fa5e8, 0x227327d2adc3f5012, 0x226b2ac018214a372, 0x238213795684da559,
  0x25eb02e89c000c8cd, 0x29574bea620650e73, 0x210818d8416318000, 0x33c79904f2e794321, 0x2275265c049fa8fe8, 0x2008192934490a4cc, 0x25e69524c84d2d377, 0x247b2f3817473eae8,
  0x25ea23f97a48fa5e8, 0x237255b87ee474481, 0x255913595600c10a5, 0x22712ad89bcab426d, 0x205e139001919a382, 0x248023f1af40c25ec, 0x255800046a48f447c, 0x226f2ad09b4ab226b,
  0x20064668e084e255b, 0x26c835e97b40bc272, 0x205d1cfc05d5d2483, 0x21ee23f87c956a1f4, 0x247d0f592043daac1, 0x306999114008f61ea, 0x24fb02d4430bd805f, 0x28d91cea3306f4273,
  0x207613581ce6f12a5, 0x205c35e09acbdd2dd, 0x2ac10f700000bc483, 0x205a56e08088f61ea, 0x30a51be0184ab08cc, 0x24d68f613681725ef, 0x22d03649c849b84d4, 0x22c52af8b0cabc000,
  0x2562164958458e560, 0x22cd2b1a4c47f22cb, 0x242c7ff035859c007, 0x24250ec108c3ae000, 0x21db214876884e1d9, 0x221a44017c401442b, 0x2213018cb7842c218, 0x28ff2f9001442a032,
  0x200016818f859c925, 0x323b16282b458e0ae, 0x200716682a21fb116, 0x26652c605886fa5f3, 0x29d40bdc3461da000, 0x25f49ba91d02d2572, 0x30ed00005a57c8381, 0x33cc38a05f93a8476,
  0x21691be2f90bea2ee, 0x30b589ec2be1da000, 0x237b99211ca383055, 0x29b92348dde5be46d, 0x29d423b47b63171c3, 0x25f41c18600eda2f0, 0x26bc0be0df8012381, 0x237f2fb0bb4b1c573,
  0x279f96d4f24908169, 0x24764f0922a5450ed, 0x25e67f426b88e49d4, 0x26bc0be1a582e4ae8, 0x25ed02e8e7cd92199, 0x247d2f411ecbce483, 0x200b24097a88fe5e9, 0x26ec37782e09be5f7,
  0x318e00002d8d2c695, 0x31171e2cc95618240, 0x24dc8f613696805f8, 0x24d513400009c04de, 0x29302fc80309ae269, 0x22d01670b3238a2ca, 0x31c60680b1419e000, 0x26659930df93705fa,
  0x30d1857c155fa71eb, 0x23832a9c7061db0b5, 0x2163233470e3171ed, 0x29d523a26bc8df3cd, 0x20091be85ee0bd03f, 0x27be2eac3b635500c, 0x29cf0cea7502ef0d1, 0x20040b1922c2ca474,
  0x30d1876c4f635500e, 0x246a4ea05e135a165, 0x29ae2fecdd48e8163, 0x23801bf0e09372009, 0x313d889c70615f2de, 0x30a680640382d2469, 0x32a61be002601f089, 0x285918b9634a8d16f,
  0x2215008084c01f2e0, 0x22169708074432012, 0x231f43a8081098016, 0x29ad0b3999065e63d, 0x29b999391a82c45f3, 0x30af96f0e006fc382, 0x27bc2e9c4f61a30b5, 0x300e0b491a63832a2,
  0x29ae2fec22614d00c, 0x29ac235058a6ea46f, 0x308f4f0121d398483, 0x263e0b84a986f8009, 0x23173380658cb8191, 0x286d1a2213c650859, 0x323c10c8049102349, 0x26bc80897c4436030,
  0x28a61bc0002352696, 0x327897149dd198381, 0x28a7300001a6f12a5, 0x33c92421a58d2a060, 0x327702fc1a60411ee, 0x205a8120dd24f12e2, 0x21f18abc4fe6f3099, 0x24830fa12043e647d,
  0x247a00589b800d06a, 0x24dd587a424c024f0, 0x23cd8b81c3cdf26ee, 0x30058040b3ca380b5, 0x251605c8f024f323e, 0x304047f8f2e31e2cd, 0x2602003c0ae423076, 0x270f37c98fcddc4dd,
  0x2236802c0222e0649, 0x2b0e1238b3ca38b18, 0x23cd26d88d09ae233, 0x22c3048a424c020b5, 0x23ba164825058a092, 0x20b80010b3412e0b3, 0x2007165958858e560, 0x22ce05a1369210603,
  0x30088b81924df2716, 0x22c50490b0c123005, 0x20970598ee8592094, 0x22cb2b102e00042cd, 0x20b7163001d24c3e0, 0x271616702d161e604, 0x26493879be4c7e6ee, 0x26039954016011170,
  0x20b91e049e647c908, 0x307682023fc79718f, 0x2605003c0ae423212, 0x2b863b3cf3cd6c327, 0x30be085913a420000, 0x2003086914a08d37a, 0x29561be8014c7e606, 0x32a27ed0ca021a977,
  0x30ed82ac3463190b5, 0x30903e59748f8e5d0, 0x21973380d1dffcfde, 0x31407ea85a49149e0, 0x29ae0b8c29e1a5060, 0x232200405948df2a7, 0x211d4be04502c4004, 0x2433954260825897e,
  0x2be41781dc887c76e, 0x24735f50be57cc2f3, 0x29db23fa75c8ee9d5, 0x2875196434e16d2e3, 0x201e43d8cf50ee334, 0x221b0110864042213, 0x200510b80b042a023, 0x29561be9630cca607,
  0x30ed7ed0ca021a977, 0x30d28304502319055, 0x21622f9a7502f70a7, 0x297d8c80bc17ca473, 0x26080040c9422d158, 0x210d4bba5586fa005, 0x3090889ca89fb4328, 0x26701a3bf55ffcfde,
  0x25460b492293c0197, 0x32aa95498fcc0c58d, 0x28751961994c0f23c, 0x200510c808442601e, 0x200310a982404421a, 0x313d0000df42d0008, 0x30903e3974216b0d1, 0x284e00d213402afde,
  0x24e0211937d0ec023, 0x29ad0b398f4630425, 0x29af237cf342c646a, 0x337b85b45bd3ae478, 0x24290e6c5c550e333, 0x266499600288561ce, 0x30af87680006fa004, 0x29d50bd1f2cba50d1,
  0x2fd57ef42402d2476, 0x2219010884c03cffc, 0x20028958cbc436022, 0x201110b001442a609, 0x2423270a1e8058859, 0x2312213938c84a4e2, 0x216323326e42ba649, 0x233c335cf409013cd,
  0x242b0ea90a43a8a8b, 0x237d1098594c1600a, 0x2fda19404352ee956, 0x20368c641561db0b5, 0x2ffc848213c03286f, 0x30d2830450000a608, 0x2be523aa6bc8df0a7, 0x302e93d1db45e116f,
  0x200832f8d2a2b10c9, 0x22190b19830288324, 0x313d3d445b46fa004, 0x309042c004909a017, 0x29ac23526e08ccffc, 0x23180048c5e2832a6, 0x20040b40864c1b12c, 0x30b5868bf4e3d637d,
  0x2ffc7ef4240b1a546, 0x24e443a008509e01c, 0x242727310949ca423, 0x246f8a14f342c660c, 0x24e7864c9ea2de9af, 0x21ca972aa14656429, 0x211029514c0a6527b, 0x33c67bdc320a5852e,
  0x253b29b94e8a6a539, 0x26a102d983c01a539, 0x2fd47f4405ccbd27c, 0x327d896c3fa135032, 0x207e8acc355580361, 0x304d93f0184756275, 0x21ec90a44ba2e5143, 0x247c00589b000c47f,
  0x26bc9e8a31cc204ef, 0x30127ea405ccbc696, 0x23ab13a81fa2b30d5, 0x205e86547c00b910c, 0x261100341ae0e8273, 0x26bc02d47c44e4274, 0x301102fc1a62d9191, 0x32dd02ecf4a3e1014,
  0x2fe880b98f8d2cff4, 0x24fd23d93f114e058, 0x248127f91fc9fc47d, 0x31730308de0906500, 0x27670861ad8c26501, 0x30c829bad98a68746, 0x269714e4632420f7b, 0x324019494ea3571c8,
  0x26050859138a662c2, 0x231d2b30440006327, 0x23252b54b9863e567, 0x210818d84152ac426, 0x227213746b0010321, 0x315986a800235226c, 0x23221920444c2a006, 0x318c8e4ad9864d3c8,
  0x256718e959a3571c8, 0x263d327c90401031f, 0x31927eabf7a19665f, 0x32424260c610bc353, 0x203910980d94b8319, 0x221b01f80246a4219, 0x21bd8e5490c42a015, 0x221600290ac380425,
  0x286f30b938c84c00a, 0x2fe29be1990cbe002, 0x203910980d9faafdb, 0x32a900244ac6a4219, 0x202291e4aa90ea32c, 0x26641be85a225f2e1, 0x2004306a1d0042000, 0x263d10c0008c3232c,
  0x2fdb7f14df0cc865f, 0x221501ba1bcc2efd5, 0x221297080e842e038, 0x231f43a0079098014, 0x237d30d46b4658009, 0x30b59be2ef0cc865f, 0x2fe20b191ae27b0d1, 0x29af0b83f55fbcfdb,
  0x29ac2364f342d2472, 0x3192001186625f141, 0x2a5c18cc909098318, 0x20150048d48426036, 0x31ca921886c030215, 0x2005215870084a1bd, 0x261b2719098014216, 0x24e026b13509a4b0f,
  0x24d912200009b84de, 0x2e721be987001932a, 0x32a28769e7e5b4169, 0x248a7fe3f55ffcfde, 0x29ae23927508ec9e1, 0x257b33205e8c7c170, 0x31ad1a399c432e009, 0x284e19021d0652002,
  0x201c10b8081102345, 0x261d2f8886c03a219, 0x247e23e1a5cd7a061, 0x2fd4858cdf635c485, 0x21f724087e956c1fd, 0x205913a17b254647b, 0x23741bb0df0e8c61e, 0x30b53d445b42d2380,
  0x237b99211ca383055, 0x22e58f6c70d372469, 0x237e0048e0c2ecbbf, 0x22e22c715ccd2c172, 0x206002f18f890a61f, 0x25017ea4184d90eca, 0x30a51b92adc3f8275, 0x28d91cf22986ec05c,
  0x226d03a49e25c5277, 0x248413a988247a075, 0x24fd23d93f1fd1017, 0x248127f91fc9fc47d, 0x221a4401886388500, 0x25f110b80ce5bc218, 0x221a08698f0706622, 0x200019298f82d2218,
  0x2fd5820ca88f305d1, 0x247e4f09229100621, 0x218b7fe3ff9fbc9a9, 0x32e84a890e6472741, 0x234733884ecc72127, 0x32e000444b068a005, 0x20194240ce509831e, 0x2217013885402a213,
  0x21691bf0df2396005, 0x305585ac4f4f5116d, 0x246d1bdcc908e51c1, 0x31c34dc91a46ef2df, 0x216c5de0b723db18b, 0x26ed0b58e00012383, 0x232508698905b53cc, 0x221810d05a46fc63e,
  0x30af9511e60ba30cb, 0x261c82ac70616b13d, 0x237b99211ca39637d, 0x29b92348dde5be46d, 0x29e124547b63171c3, 0x30ef310bf5535247e, 0x21018f93ff1521036, 0x23800048e0cc4463d,
  0x33cc3748628e4219b, 0x22f65f88bf97722f4, 0x295121c9de4600741, 0x267109d98e424f2e8, 0x20088960d1400a347, 0x284819ca13063d2e0, 0x202710a8054426019, 0x210c1c0989400a217,
  0x22180b49d10c7c325, 0x25d63df175616b0cb, 0x261c85bc8420aa7ae, 0x276c177af90bea37d, 0x24724e7923937e492, 0x26ff0d69bb82e89ae, 0x2bbe1724f30e1e1a7, 0x22e55e78c257be306,
  0x27571859d9c610746, 0x241d088000c21641f, 0x2976229a5f485e954, 0x309b871c2292cc45b, 0x262630b0008c330cc, 0x221a0b48df8c7c325, 0x30b589ec2be196218, 0x31cb1be98724211c1,
  0x32df2368dee648472, 0x318b8e1a6e48d2377, 0x2625086989216f1ed, 0x23820049d18c3c381, 0x200308895f821641f, 0x24282150850cbe627, 0x30cb10c0868006424, 0x328081b43bcc42fd5,
  0x20369214648013144, 0x200a10b0016486213, 0x242a10b98a09c6426, 0x2fde8658020848428, 0x200a213938c8464e1, 0x268b2421a544de629, 0x204e8093fa202e6bd, 0x289b04723340b88a4,
  0x20611b845d48f64f0, 0x23b888d017214a37a, 0x31c41189204460aaa, 0x297d4ab25882d262a, 0x313d857c32c908955, 0x30b182ac840f565d7, 0x246d4dc91a44ea620, 0x237d30e26e892c9ad,
  0x25f58e1462c6fe5f6, 0x241a3b60bbe396be4, 0x210a001844485e10d, 0x261e3a99174e8e41f, 0x26fa0d8af2c61c380, 0x21654dc18ac61b3cc, 0x3055857c188216539, 0x31cc5e411a0df2161,
  0x21654e718b22ec2d6, 0x27be2eac188216539, 0x270f0d3af7891b055, 0x262d22744c0ecc307, 0x306208594e42ca9e0, 0x219b5f812260ab2a2, 0x2b9915f1de05fe721, 0x25390b2a6a0c5c447,
  0x30553cc17460c410b, 0x22f5374862977047d, 0x262f21c2d84560740, 0x258c38a02c961a4dc, 0x248429a1af464837c, 0x24d911d936c4790cb, 0x227531042c49aa239, 0x22cc2aa40161feff8,
  0x256326b944c9a6511, 0x225184e13780180b9, 0x2b1805a98c07acb34, 0x26483771c50df22ce, 0x23bf47f8f300002d0, 0x327984141da326908, 0x20af16182b059a096, 0x248402e98c400e2c9,
  0x20002431a58d78694, 0x308755a8db55ba37e, 0x24831014df88f61fe, 0x2632005c1b08fe1f2, 0x23288e68430634539, 0x20003771bb4e1c767, 0x2b6714ead90527210, 0x244e89814cc51d1f4,
  0x32e9973044000610b, 0x26a134a1210c66615, 0x23800001af2488274, 0x2fe8030cdfdfecfd7, 0x236193e816a048631, 0x338090a426a064ac0, 0x261424187b88fe1ec, 0x247d277c1364fc26c,
  0x32440302b58c6800b, 0x2fd71c00000d7865e, 0x261002e4294748ecb, 0x2adc55b18d47508c7, 0x2483101000090c484, 0x306a83611ec3fd37e, 0x25390860440c6c00b, 0x313d857c2752f91cd,
  0x31588c6484211d055, 0x22db5de11ae2ef1ce, 0x275016b2f208ce744, 0x306d085000c65253b, 0x263700441fe39f01e, 0x297c8e68444650163, 0x318c82ac4f4f5116d, 0x2bc8233c5de39d158,
  0x22db3a80b5977846b, 0x20f24aa907a328744, 0x30b80040c7c1fa31d, 0x263930e4240000169, 0x297c8e68444650751, 0x3055876c344f5116d, 0x2be41781db085d18c, 0x20040b198dc2ca475,
  0x256f2c38ba6170168, 0x23752b716145d0377, 0x31778e74561372469, 0x231d07946517902d7, 0x24274ab041c63c008, 0x21619e60e00c3c747, 0x253808898e85aa6f9, 0x30ed2c946552f91cd,
  0x31ce8ac444e3190d1, 0x276c2170ca4ad9177, 0x22e92c28ba17c82f0, 0x216331b85948ea587, 0x256f1ba95b82d0004, 0x24153a898e6170377, 0x20fc18e002239e960, 0x274420ea55820c955,
  0x261e1bf188ce8e427, 0x263b2a51638ae6380, 0x26ef168199059c0b3, 0x23d247f0f24000715, 0x20ad87ec45a476924, 0x22cd0588b1c15c2c5, 0x31d00880c9cc78007, 0x252e29594b678d08e,
  0x253129814bca5e52d, 0x253329a94c8a66531, 0x275019098f401a537, 0x20f49080000e8e110, 0x210d209255c210960, 0x232331f000c21641f, 0x32100001d1c220764, 0x241f4ba04d12ae109,
  0x263f001843488810b, 0x253899725f4dde169, 0x30553de174e15f062, 0x24699e5cc8242118c, 0x25f49e6273490c9b9, 0x270d0ca1be42c2be4, 0x22d53b60bbd77c2e4, 0x2746172af745f4bc9,
  0x22fc3a88b5c22242f, 0x232131e8c9cc78765, 0x20f118d002064663e, 0x210d209255c20a960, 0x210b320000c21641f, 0x316d99725f42c6326, 0x30553df175627a7a8, 0x2766183af7891918c,
  0x24673a20b6d77846b, 0x33cb9901d405acbc8, 0x311b8a2c08e03d06d, 0x21639bb99040110a7, 0x25d33d445b665c97d, 0x24848c648420aa7bc, 0x2bc82339d905f6bdc, 0x26409e5cc80ea02d6,
  0x24458ca044000610b, 0x232107a0c6c1e2975, 0x226b3210020646134, 0x200002f0180d40697, 0x2363453814d160046, 0x205b321c2946e205d, 0x301735e8180d2e26a, 0x23724530dc5fa8fe8,
  0x28cc1bd2b706f6ab6, 0x21fa23d87de4f12e2, 0x247d0ff920c3f6481, 0x31739bc4a948fe200, 0x296032214044e8006, 0x210d29614b8a6c534, 0x31d099725f4ea2326, 0x33cb9904f1a11d18c,
  0x241419083d06360f1, 0x25258fa8c88010b70, 0x264500694c4a4c52b, 0x252c29714d8a68321, 0x308e8e81d1421a110, 0x252b291a5541fd3c6, 0x2532006cba8a62524, 0x252e29b14d0c8c28e,
  0x27673ab8c9821a52c, 0x31d099725f4ea2745, 0x242f9544f1a11d18c, 0x29603224f2e640111, 0x231a0040c84c8b145, 0x3215295947a70332f, 0x200d2998b2a5d7196, 0x297d1930c692fc647,
  0x33cb990463000132e, 0x2008191847464211c, 0x20b83769c5858a648, 0x321647e826c0000b6, 0x264988b8f741663c1, 0x20b605c1be4e342c7, 0x292a061a424126000, 0x264a88b8fa01663ba,
  0x22cc1670b201706ef, 0x297f7910e053062ca, 0x30b57ed25f665c538, 0x30ed82ac4f615f0d1, 0x30083e59748f8e5d0, 0x216931fa6b82eb005, 0x29b8233058a6ea46f, 0x3091086190535846a,
  0x243e3b710ce551063, 0x2be6179af905e0772, 0x24774ea91cd7d42f9, 0x306484aa76c8fe9d7, 0x31c63248b14c910b9, 0x292405623fc1462c2, 0x264b88b8f541663c9, 0x22cc05c8b3a35e2c2,
  0x257d876c346545062, 0x25f9168c5189b4169, 0x29e10cd1c847f2930, 0x30bf23a4f342c6487, 0x22c5056a4907b0715, 0x20b9161993238c0ae, 0x257d868c2d615f062, 0x28ff051a420122169,
  0x32173770f40df23c0, 0x246f0b1919935c175, 0x306205c8b24c9b375, 0x21692bec34616b0af, 0x23c047f8299210094, 0x217590b9bb87a06f9, 0x3375237858c8cc9ae, 0x30b583102e459664e,
  0x21692bec344f785d3, 0x23d048e03351fe0a7, 0x29ae0ba9c347e26ee, 0x24830b291bd39a193, 0x332e29c193c008163, 0x31701678c9863831e, 0x231b2e08c8cb8b18c, 0x26b632800206425c4,
  0x32ec13811e88f8480, 0x2fd47f4405c0c026a, 0x22224638e995ae3a7, 0x226f03d920c44847f, 0x227400345cc4e607d, 0x250180b81820ca501, 0x2ac01399948c40485, 0x24810f6c05c0c0484,
  0x2fe823d87a88fa1eb, 0x26538e213ec8fe4f9, 0x26e339d1d9c220539, 0x22d2898484000070e, 0x210d232042c89cb5a, 0x2bb23b38440ca8003, 0x30558b81c38dc6380, 0x273b188964462108e,
  0x25341941558a72653, 0x252f29b14b4a6a52b, 0x260e29994e0a62537, 0x31d129b1990222655, 0x24268a3c6300000b9, 0x33209e58ca4af4956, 0x210818d841464a115, 0x256b1930022794321,
  0x317824247c40ba656, 0x2ff67eb8d980006a0, 0x2ac11b222c46c6277, 0x265213881244d6046, 0x2060242195c00c273, 0x26a035e9a544e8696, 0x302088abf5c6cc000, 0x306b83a229cc00277,
  0x2adc1bd816a048656, 0x220023e87fe133379, 0x24830fa12043e647f, 0x30ee23d002e1e1245, 0x227434b0180cb04ed, 0x26a035e9990c92695, 0x248432b817c6cc000, 0x236456e880d5801f0,
  0x29d432cc2946f605d, 0x26bd3328df0700162, 0x30d1889c1561da000, 0x21781b985de3830b5, 0x217d0b491da0bc379, 0x25fa9e68e0caa637f, 0x300f844a6bc8de9b8, 0x276d29c842ccb4009,
  0x26bd33282e523e747, 0x2429908c0ac0002d0, 0x27141542d98840b8c, 0x23d14928f64ddc29d, 0x22cf05a0b2c1608ff, 0x200784141d859a0b2, 0x20008d4a3351b065b, 0x207613581ce54b378,
  0x317900309cc0ee271, 0x24842f3000090c671, 0x2fd480b9b222f421f, 0x207513681d04d6073, 0x227303b89c40ec26f, 0x265113a00180c23a1, 0x238286b8dd86e9330, 0x31c10001a806f8380,
  0x265f0048dfc2bd0a6, 0x26651be0e002d0162, 0x2659876c3440006bd, 0x32de7f891d279a9d4, 0x203510c80d042e033, 0x2ac10309984be221b, 0x21ee00019c44ec6c9, 0x22732ae11fc3d8483,
  0x207346c8e884de55a, 0x227103b09b40e826b, 0x210b33100184ea078, 0x27153329db064c110, 0x313d3d445b4d40163, 0x308e8c64154f7c5d5, 0x2766183af789193c6, 0x24673a20b6d77846b,
  0x30428119d405acbc8, 0x30a781bc1c203d06d, 0x31458e7cbae2010d2, 0x253714447d636107f, 0x211619200224f7101, 0x2b8d21514d4a5897c, 0x24853318aa4a7000d, 0x26a035e99c4c92664,
  0x2ff67eb8d980006c9, 0x2add101ab003e0277, 0x237b03099840ba364, 0x2b1859702d4cc90a5, 0x270f37c98fcddc4df, 0x307647f8f32011170, 0x251d90902e47a1082, 0x291e1ffa42077e2cf,
  0x2665003c0ae423279, 0x206034b9ad84d46c8, 0x30657eb00000bc65f, 0x30241cf45e9fa8fe8, 0x28a61b8aba473a05a, 0x222693c4b889085e6, 0x226d03d231c74aad6, 0x26ed05c199a47a07b,
  0x200035002d0df270f, 0x30ff791c0cdfae366, 0x2b181ddc63e00b008, 0x30c08a44102059281, 0x223726d88d09ae233, 0x22cf04c49e647c4df, 0x3282815c846095071, 0x25169c2cab49aa239,
  0x23804d69bb4172667, 0x31eb02f197ce4263d, 0x30d1857c4f60aafd3, 0x300c0b491b63830b5, 0x31491bd8598706553, 0x2fe88043fe1fad08f, 0x209a4988fe51fa3c8, 0x32ae9988b341402c3,
  0x2577364835859c5f9, 0x21688bd1a54144061, 0x239d02d409073c37f, 0x267132e1210bccae9, 0x32ee81e40e069137d, 0x31ad1a3000e5010ba, 0x286f1a926e4bfc008, 0x20370b1919909a31f,
  0x221b01d085c070215, 0x2218002cf34426014, 0x303f1be983535e46f, 0x30ff8b802e21e2009, 0x2518269945c9be51d, 0x24d928d135ca324d5, 0x200c26e94709b651b, 0x25363a8843064e669,
  0x296107c48400006a0, 0x266a001842c821246, 0x221410b109084c666, 0x2fd57ef432c010005, 0x20255438cd50ee334, 0x24290e6886c04c219, 0x242200544648561ce, 0x23821bf2efccd64de,
  0x27a88b68e0137037c, 0x24668e0c4f61a30b5, 0x22df8f6c62e386163, 0x246d0b44dd48e058b, 0x20098e10decae29ad, 0x237c1c10df86ec66c, 0x30553d445b47009b8, 0x2bbf335c3b61a31c1,
  0x31c30b19198e8e2e6, 0x20090b4987a3db18b, 0x24744ea05e679a37a, 0x29b81be0e086fc66d, 0x30d185a9ea22da380, 0x258799999ac2c6466, 0x256f4d705b86ec66c, 0x25868fbcdd48de169,
  0x29ae0b7434616b2ef, 0x266f9ba91bc2d256f, 0x337c0031920004213, 0x231442780650b000f, 0x216533800024f4005, 0x32da4b025592fe9b8, 0x30558579f1cba079f, 0x2be723caefc8e1210,
  0x22f33a38b99790468, 0x24338231d405ac76f, 0x2671001842c82010d, 0x25341c0842cd909e0, 0x252a29614b8a60532, 0x24899e3415654504b, 0x277817f94e4c5abf0, 0x267215ec860a6c00d,
  0x20b92bbc5c00c22cf, 0x324726e02e4ce6668, 0x22c93268b0cc98000, 0x2563166192c59664e, 0x20b238a1a809b8674, 0x30623241be459c6ee, 0x300580443fde464da, 0x2b0f1e6c270172673,
  0x24df11bc865630630, 0x224a866c5689b224c, 0x2675006136c4684d3, 0x20009239c84ce20b9, 0x23f9165993859264d, 0x22c33260b341a8931, 0x247c56089c4cec64b, 0x24830f7405c0c0484,
  0x247b279bfa08fe1ec, 0x221533b802c9024f6, 0x263e333000c844428, 0x2ffe7ef3fc5fab0cb, 0x2023427006a04b07e, 0x23339bd90949c0876, 0x200a215873a2e2a87, 0x266a00190a042e678,
  0x2ffe7ef3fc5fab0cb, 0x24e243d00b204b07e, 0x242a3142a2c678425, 0x2666335000ccf21d5, 0x2ffe7ef432ccbe63e, 0x32428c941f9fe2fd5, 0x221901c884c06d025, 0x267810a99de395243,
  0x2425274886800a217, 0x200a21593b084e4ea, 0x200231f192043267a, 0x201c42c0048000006, 0x200093d001462884f, 0x221210c199800a67b, 0x287719a4aa65bc63e, 0x267c970809a4792aa,
  0x203796f084843086e, 0x32e101d085c070215, 0x30cb0014abcc9067d, 0x2213337bff1faafde, 0x235243719f043267a, 0x2315941caa400912b, 0x31718adc8f2554a69, 0x21ba10d00148461b8,
  0x267e00510ac9d8429, 0x30cb004109084c21b, 0x2429275908c9d0fde, 0x216233f80288564ec, 0x2adf56eab8c700168, 0x3055889c05cc7c665, 0x27c72e843b616b0d1, 0x300c8074704f965d2,
  0x33cd8093f50706553, 0x24784ea91d135e46f, 0x303f807a76c9009d7, 0x237e0048df42f705e, 0x307234b85ccd7a659, 0x30117fa01746fd043, 0x28cf1c2a3346f9004, 0x227102ecf491a6393,
  0x206d13681884e605e, 0x27673b60c94d0123d, 0x20003249994cbc751, 0x2116898a5801ef210, 0x210d215cac249097c, 80748547] : List Nat).map (expandReplayWord 5)

def c_S0_1 : List Nat := ([
  0x24851398b2c9b44de, 0x250f7fc405c59c05d, 0x24d5286935ca1c4d9, 0x25a9956c3fc9a650c, 0x211008614e571a682, 0x31953329af4ed810b, 0x2be5177c3b61a2592, 0x27141544868b1a2ec,
  0x2636193846064a116, 0x21692fa8df4be6163, 0x2474958cf3470065f, 0x2008003220552314a, 0x312c1a2801468c000, 0x31cd0851d18220684, 0x32108474362790322, 0x31970018ca4a7718c,
  0x304e0040c7e711335, 0x2003908000022010c, 0x2004868c6a82c4ffb, 0x232618e0c9065121b, 0x20088c60002790322, 0x23781be0e006e9027, 0x20001bb0dc870437a, 0x253629c1a240131c1,
  0x252c29814d0a6452a, 0x31f8006cf1800052e, 0x268b16b164a32a750, 0x22d72c94655790751, 0x22db2c94654e89066, 0x2fd9172c15621b0e4, 0x3389173164a32abbe, 0x2fe5177964a32a76c,
  0x301b178164a32abe4, 0x2692179964a32abe6, 0x22f52c94654e80bb9, 0x25928caaee0e82693, 0x25928caafaa0122f6, 0x31953b22f74d2a2f9, 0x2bdc3b29a585f6592, 0x2bf134b8bf0b25195,
  0x269817f964a32a778, 0x23002c946557e0779, 0x23072c946557befdc, 0x25928caaf78ece69a, 0x25928ca9d5a1b2308, 0x31955e51d4cd3830a, 0x2bb239d9a7461e592, 0x309d80a8c44b25195,
  0x2bc80b19a7c8cd0af, 0x29b8860919cf5116d, 0x29b986111a215f04b, 0x216335111a4f5116d, 0x26a323544f40009ac, 0x246b89e8001778163, 0x246c89e80023f3058, 0x313d00026b42d26a5,
  0x30b584ea6be20446d, 0x246f85ac12dfe446e, 0x321c23842d6096fe0, 0x30a82391e7e5b49ae, 0x2fdd239c3b613abe5, 0x304b7f491d21db04b, 0x29d40b49ab48eb0ed, 0x29d78be11da1da000,
  0x2fee23b9f1cba109d, 0x303423c1f1cba104b, 0x26b123c9f1cba104b, 0x27c72e800013ac169, 0x20004d4058cd6447a, 0x216335991ecf305d1, 0x247c3cc1744000bb8, 0x25d1825aee13506b4,
  0x29a90b49ad48fa798, 0x311c23f1e60ba2000, 0x247f3e5974a13a9db, 0x24803e5974a096ff3, 0x24813e5974a097019, 0x25d200027682d26b9, 0x29cc0b19ae89047cb, 0x26bb2419ef0ba6000,
  0x27bc2e980017b8163, 0x304b4e62f70d78484, 0x216935e9214f785d3, 0x24863de174c0009cd, 0x32a200027802c66be, 0x20005f8058cd7e487, 0x29e05f81b009112a2, 0x2169360922654504b,
  0x26c22454a880009e1, 0x27be2ea800139c163, 0x20005ef058cd8648b, 0x21658109230f7c5d5, 0x248d3df17540009ce, 0x25d5000273c2d26c5, 0x29be0b19b1891c7be, 0x26c72479eb8bac000,
  0x27ae2eb000179c163, 0x25d6825a6fa090490, 0x29bf0b49b249227ae, 0x26ca2491eb8bac000, 0x27ab2ebc275376bcb, 0x27ab2ebc12e43a493, 0x25d7825af2cd98494, 0x29ba0b49b3492a7ab,
  0x26ce24b1eacbae000, 0x24973c997620969a3, 0x27932ec412d7666cf, 0x20004d105a4da0498, 0x252d3689264f265d8, 0x251f7bdc32022031d, 0x2f7b86414ac63e6d2, 0x30c82968c7cda6520,
  0x252f18f9b50a42f7b, 0x26d52913dee190110, 0x25267bdc320a62323, 0x2f7b86414ac64a6d6, 0x30c82968c94dae527, 0x252f1929b60a50f7b, 0x232536c94a5ef70c8, 0x26da2953dee190531,
  0x252b7bdc320a66325, 0x2f7b864044064b2f1, 0x30c82958c9cdb852c, 0x252d1939b74a5af7b, 0x232736f14b9ef70c8, 0x26df297bdee19052f, 0x25307bdc320a62327, 0x2f7b86414cc64e6e0,
  0x30c829a8c9cdc2531, 0x232729b9b88a64f7b, 0x26e3299bdee190110, 0x25347bdc320a56329, 0x2f7b86414b46526e4, 0x30c82978ca4dca535, 0x25311949b98a6cf7b, 0x232937394ddef70c8,
  0x26e829c3dee190533, 0x253a7bdc320a6e329, 0x253b8474360221336, 0x2546889c6a86fb15c, 0x2fd38f596346fe6eb, 0x31eb2c38e04dd8547, 0x258d1c09bb4a90fd3, 0x23813771525fa71eb,
  0x26ef2a53f4e3d658f, 0x25517e9c7acb1e383, 0x2fd38f596447066f0, 0x3055889c6a9fd4552, 0x23260889be4de4553, 0x317d217436070297c, 0x29b80b08594d58be4, 0x30008bf43096e028a,
  0x263719483ea328fef, 0x264907b94d0ad4324, 0x297c1930444de6287, 0x31778e745621b0381, 0x21653562f922fa42e, 0x269e8e6485cdf26f2, 0x216834314b4508163, 0x26ad924ca1463a566,
  0x217437685ae7989d4, 0x2bbe1721c502fc6ee, 0x268d194846a1e50da, 0x295721394bc518746, 0x256a31fccde564567, 0x216437c1bd0532534, 0x30624be0c98220328, 0x321792545de39d158,
  0x29a935a85a23a669e, 0x30b89c544c939a6bd, 0x25f49e61d16566573, 0x270d0ca1ba4314be4, 0x22d5387869ce4219b, 0x2bb917a1db0d1ebc9, 0x23065f88bf97ba2fa, 0x210b2141d44d16bdf,
  0x26983b29a58e82693, 0x243980d1d9cd34779, 0x245097425d4888951, 0x21234b0904a3e4977, 0x2e738bfcac826631d, 0x263d08099241ef0e3, 0x2ffc32f8514ce213b, 0x32877ff3fc5fbcfd5,
  0x231e42c0c590e832f, 0x202010a807e67084c, 0x221900b886c026217, 0x286f37a8014426036, 0x203696f085042c21a, 0x26f60028864072213, 0x306229c858c21a717, 0x276e21a275830b2f2,
  0x26973641bdcd2317c, 0x30127f44df1d94060, 0x205d1cf1214c3f17a, 0x26f81cec0115d05e6, 0x2eca35f8180d2e05b, 0x26434670e0c0006bd, 0x21100b19be40c226a, 0x30000002dc16c8954,
  0x210b208bfb1fdf006, 0x26971bf9bea49641c, 0x29d6358c4ca02e169, 0x26c90ccc0493a86ad, 0x218235e05f00c257c, 0x239e02d9be22f46be, 0x20b93b30b0cdf7024, 0x20ac0000440eda539,
  0x240038a8f66330924, 0x2b861642e3455070e, 0x26fc9259144216429, 0x29764b02620c78325, 0x303683ebf7c63a000, 0x265f0a2a20204d0d4, 0x328733884ecc920f7, 0x285818b213063d338,
  0x201510c80e4426036, 0x2217008886c030215, 0x26bd02e0180dfa005, 0x2642809405cd2e6a0, 0x263c37f190e00826b, 0x23204b02551310697, 0x231f0a0c7252ec97d, 0x20f118e8500646143,
  0x328837e3f5278e31b, 0x21039909a841f2326, 0x317a35b851e548695, 0x32a30301bf40ba39e, 0x23aa4520dbd160367, 0x20519c041ae0e88c6, 0x298834b9bfcc28275, 0x23204b025512cc963,
  0x231f0a0c7252ec97d, 0x20f118e8500646143, 0x263c37f3f5278e31b, 0x26a107c8c9a510101, 0x32a4353853e499321, 0x25eb351054cd6e147, 0x205d1cf3ff22f4e73, 0x28b01b3ca8c0c06fd,
  0x23aa45b0ec519a382, 0x306b83a22cc76e8c6, 0x263f02c89d0c29380, 0x26650304e30cbc07e, 0x32413258230c9c085, 0x285b1ad8860c33029, 0x227213a0c9ce00043, 0x29764b025504ec061,
  0x26950819a841f2000, 0x236f4580d9cd6e147, 0x315790a23187548a4, 0x29544c40c94e02614, 0x263d08080012ec960, 0x226e13a016ce046fc, 0x313e35e9b0c4e4270, 0x32a54690e4519837a,
  0x238338180184d606b, 0x29be4dd82cce8e97d, 0x29764dc26b13b69e0, 0x20e884f0b14221133, 0x2b731681bec81290b, 0x22b438d8f952560c2, 0x231f0a08c8c286b93, 0x27510b14cd863a140,
  0x21ae3b90640e8a16c, 0x263d91c9d48366757, 0x24408f92584824321, 0x2962230259c8b0982, 0x30129e38c6c1e32e8, 0x32883809a5cdfefd4, 0x26c2097cc852af377, 0x229d8bd2d988492a4,
  0x24df1242c387946ee, 0x324d13896884e65a6, 0x205b3810184e0138d, 0x29ce3b31c1204839e, 0x22ce05b0b14221133, 0x237b0d0858cd8524e, 0x20d81ba86786ee19f, 0x245184fa49415a91e,
  0x338e36225dc8a0b87, 0x20b51fe85a0d0c70f, 0x29d4356c92650b10e, 0x29bf364c4c93b46b9, 0x31ed8c7c2e13746cd, 0x27151e92f90beb1c3, 0x22a81c085f8ed868f, 0x297c2169d18c3cb8d,
  0x2172841c09c706703, 0x21691bf9c14df4696, 0x26fa34b05ca493017, 0x2bdf1c13b282d2706, 0x23012c48c080009ce, 0x23770cf8dec342583, 0x23732b6c2e06ea19e, 0x23808ae9c146f2570,
  0x27071831c3c34f3cc, 0x295658716386fc697, 0x321e86e4279d94b66, 0x29551929c20aab08c, 0x29564be25f9304977, 0x32f3871c475ce71fa, 0x26797fe422a1372f4, 0x221830c9920cfa003,
  0x231743a00850b0012, 0x2696384c6b4658009, 0x26bc13909b84e865e, 0x30117ea405cd6e695, 0x28a7300450d5ac634, 0x23a38d60168c23074, 0x2eca37602cc70270a, 0x211029c842939c767,
  0x321684f138058b2f5, 0x2bde34d058cd8501a, 0x216483b9c187061a8, 0x324f872c602037034, 0x333926c89509b6255, 0x26ef14f4665fb2fe0, 0x2fe986d135e5ec3cb, 0x31778e7456205cfe5,
  0x3047850424e013019, 0x270f0d3c43d23c0d8, 0x2fec5978ff2261058, 0x26841929c22721250, 0x22788c0c57a296326, 0x324d95689ccb4c4df, 0x2696384997c4ed38d, 0x269634a89b8e1610d,
  0x26b77651af04e865e, 0x28a502809c8e12000, 0x261002d8da518c07d, 0x324432f09d0d2a70c, 0x2634808bf5202e6bc, 0x306b4539802286ad6, 0x247a240121251470b, 0x247d27c3fa202e060,
  0x333a8e213ec8fe4f9, 0x206023d120090805b, 0x2054243c7ba3226be, 0x247d277a3380c48a6, 0x22098352b7c70b13f, 0x26c235f1adce1f1c4, 0x30d74d70e00d78696, 0x30208f72738704eca,
  0x219f1bd86840bf069, 0x315d0d28dd433c377, 0x2ff48b7997c34637c, 0x304d93f2b58c69011, 0x30243189a54e19143, 0x261499d4a2a06405a, 0x31fb23fc9465f12f7, 0x24841359c4042723a,
  0x2274739197cc7c666, 0x22192c3801e47f1f3, 0x258a10a961042e585, 0x234a88ca1bcdea21b, 0x2648337a16001e003, 0x315b9418012256317, 0x20602421c44cd5171, 0x2274739197cc7c666,
  0x319135f09c84e026e, 0x226b388017e0d316c, 0x206245301504d8006, 0x30241ba11ec9dc8ce, 0x2adf1c29200e1c05a, 0x200810c0008e24208, 0x265f31f0018438664, 0x267c814a1bcc2e000,
  0x271300f21d4658212, 0x2666332193c010218, 0x2ffc7eac32ccbe63e, 0x266a33cc908004712, 0x233a5370d510bc353, 0x203f8e52a2867687a, 0x221501590ac3ca21b, 0x200838a189c84a1d2,
  0x265f31f1998cc864f, 0x202110c1c4dff90cb, 0x200519621bc072874, 0x23801939c5625834a, 0x31334e71d9dd940b3, 0x321684f138058b2f5, 0x21a85ef1a682c66c2, 0x30340b241dce0c383,
  0x2255927c39630101b, 0x2fe099c93644a84db, 0x23cb3778a7a332fd9, 0x3093804c0649af2f6, 0x30478173f95fd30a0, 0x21a17ea403201cff2, 0x23750cf0ddc33e37b, 0x333b9101a5c21b181,
  0x270e8549814d6e70f, 0x25a2139969a56b02c, 0x32b69c6c93655a271, 0x266712b18fc48f252, 0x237e8cd068dfab011, 0x30ee1369668908711, 0x32b746601680b4611, 0x22043538eb15ba37c,
  0x29670a726fc356665, 0x30f38554659ff3048, 0x23520041c50c9c27b, 0x203810a80de5c086f, 0x221300c886c074217, 0x248538b001443201c, 0x265f31e1ad80c0695, 0x21f556b089800005e,
  0x30a51b5017474eab5, 0x26b613a47c40b4717, 0x30117ea405cd78696, 0x23a61391846029012, 0x232532f9c600fa8c7, 0x2eca1b94be56c8380, 0x301b81a457d39c382, 0x30477ecbf825e70a0,
  0x3093804c06608311d, 0x2fdd7f740b9fcafe9, 0x237b0d0c049fa8ff2, 0x21451ba86786ee19f, 0x29553840df4346976, 0x263d0809d14839027, 0x21a534b85ce0e500a, 0x301183c3fd20cc6b7,
  0x28a73001214e2d067, 0x309902d1c5e0d7074, 0x295438c9c461e1245, 0x315f0b2ad9064a37d, 0x306631e8404e8a41c, 0x221a0049c6a3a8167, 0x20003320870cbc218, 0x221301b21d065f338,
  0x200510b808042a01f, 0x265e1be88690de71b, 0x312f8d5199000c21c, 0x20028d68d3401271a, 0x22170100854c1332c, 0x26be35b9af0e386f5, 0x238019299789be696, 0x29ce1c13b282d00b3,
  0x33928e99b08001133, 0x219f871a5f6320fed, 0x23798cd8686018377, 0x237c8ae86946ea19e, 0x311d823bf65fc112f, 0x2ff27fe3f56082ff4, 0x26c2387c049fa8fe8, 0x2ad631a1a54e19011,
  0x2631945450e09b27e, 0x30325710e480b5024, 0x226e30a11f442133a, 0x222b91d086cb1911a, 0x2b1f13e9a9c75aac7, 0x200938d4338dfe403, 0x201e10919f10de71b, 0x31ad196217c076874,
  0x32fb97d193c6a6002, 0x271d34dc120eae45a, 0x205e34b1af8d7a26f, 0x20634668172442000, 0x205b1bd01746e88cf, 0x226e95c1c7a218389, 0x265e34b1af8d6e274, 0x30878653f51fd1017,
  0x306c83a4e4d5be387, 0x2483104920441106a, 0x31ac13981944e2064, 0x314323d93b64450ee, 0x227435e8180e3e00b, 0x266432f1a58d7c6b7, 0x2fd41379c76025017, 0x2adc1bd816a04871e,
  0x2203819426919837a, 0x2614826c9fa54a485, 0x29ce7651c80e1a272, 0x2f221628440a7210a, 0x270480d401649c2ce, 0x2bde34d0e0c350766, 0x24d52824cd82c66c2, 0x30ff99cc8589a6503,
  0x300c0b49c19fa9012, 0x30347f4bf81ff700e, 0x30478ccc06dfcafd9, 0x30603778a7a30102e, 0x30e58ac473a2ef140, 0x318f376992016a3cc, 0x30cd927ac3c7970da, 0x270a26d89549b2254,
  0x311d86d8c9ce2a381, 0x3215898997ce310e3, 0x24de006494e05905a, 0x2ff483cccf4d2e249, 0x271f1379c74d7871c, 0x28c71d5a2986f0060, 0x226d03d49e25c5277, 0x237c3328e00e42006,
  0x266d9778e086fc6bd, 0x272235085a0cbe9b8, 0x22c508814e42149ce, 0x250480d493859cf22, 0x291e06c134ca064d5, 0x216336140161ff216, 0x21a85ef1a68ecc704, 0x205e25bbb28e40383,
  0x325426c137c9a13c5, 0x24dd26700189666bc, 0x27213320cb86fa4d6, 0x20b51fe9c3c34e380, 0x21692ba463cb22306, 0x24d71393fed65e3fc, 0x24d80063fb89b6274, 0x27231ee2cd84a9064,
  0x2fe08e48435d96165, 0x302e823bf95fb2fe9, 0x31588e745de281060, 0x31331c0858ce485e5, 0x26f67fd493816c2c5, 0x26bd39299220c6717, 0x2982597ac3966c955, 0x27465b32e312f897e,
  0x253908516393a8eca, 0x31778e7456213c110, 0x22a78093f5208f01a, 0x232708c0dfc2fa537, 0x268434b9c1c9bc555, 0x30e388ec1e667a324, 0x2ff41379c752ee708, 0x23780301c7ccbe145,
  0x32e293ba31c7568a6, 0x272600309b40f5278, 0x20003320020c9e213, 0x285f01da1d003d2fc, 0x27278960d4c00a32c, 0x269626f9af8d6e325, 0x2eca059a554d78664, 0x2fdb97e0002267049,
  0x3093804c065faafde, 0x2fe57f4c282037034, 0x2fe8823bf65fc102e, 0x2708979c476024fd4, 0x265f0a2bfd2114977, 0x2ad631a1a54e19011, 0x2631945450e09b27e, 0x261499d40c80b5024,
  0x311a10c96262ea26e, 0x200938d48e843658c, 0x227d3538eb558e22b, 0x30b28671bfc806b1f, 0x27268664e51ff3048, 0x31ad33da1b8cf8213, 0x2a5c18ca9fc698002, 0x21de21287754dc354,
  0x24290df90ac3c0427, 0x227539400288461e1, 0x205f92ac05cd78664, 0x263c4539ca47028cd, 0x20009e49a580c0695, 0x248430001746e9012, 0x31d51b52ad43eb004, 0x227302f00023528cc,
  0x306b83a4f484e205d, 0x221810d000ce56006, 0x31ca921432ccbe63d, 0x201552e0c65098318, 0x242b0e0109437a215, 0x263e0040860e58627, 0x32fc0001990cbe63d, 0x23180011c49faafdb,
  0x272d00c0868e5684c, 0x266432f98f4c7c008, 0x201710c1cb25f8000, 0x200318c21d004284d, 0x23273501cba35a32c, 0x2000899c1241664df, 0x26f91ddca2d2c20f8, 0x30c13a8905242f1cc,
  0x2695350816ce5e68a, 0x309981900023526b7, 0x30f08abc5661ab27d, 0x227434b407400d214, 0x272a8f8432a27c6bc, 0x227402da298d2a731, 0x2276597ac3966c664, 0x307483580009c12f5,
  0x2fd57ff3f79fb72fc, 0x304a866936c4aaff1, 0x30ee87849166f3099, 0x32ad95a9adc7471ac, 0x266712b18fc48f252, 0x272d31e07d4908710, 0x234597019c4692008, 0x273230c8864038003,
  0x295535e1990d2c325, 0x2eca059acbd66c4d6, 0x20002704bd6267049, 0x300980cc1289b6255, 0x2fe9850406e069093, 0x30477ecbf8205cfe5, 0x325332f85152ee708, 0x272783cccf49bc00c,
  0x295535e1990d2c733, 0x3114086c124166b2f, 0x272384f138058b2f5, 0x2ff299c89d4e50ecb, 0x24d797b0f2cdde175, 0x2fe9927c191fdd216, 0x31778e7456205cfe5, 0x30608a0411dfb2fe0,
  0x300480ec046024fd4, 0x30998af0c9a510732, 0x30f0922c55d14c731, 0x28b102409b800d277, 0x272e3508d809bc59c, 0x2b664ab2c38d2e734, 0x32b984f163935ceca, 0x266535f1378e6a707,
  0x2b2f5872cd8d78696, 0x24e0162cbd5d940b3, 0x304a866936c4ab09e, 0x25a2139969a024fd4, 0x3011956ce3649a271, 0x263f123c94a56d01d, 0x2484388c010cce256, 0x237c13696695b8204,
  0x26a182c816a1dc8cd, 0x30997ea405cd2a6b7, 0x27378d98dc04e872f, 0x30490598c9c9be6c8, 0x213c5a089b8001133, 0x2b9915f1c847e6989, 0x26c03bc912d3c219a, 0x26963648184e7104f,
  0x338c13a17fe27c6bc, 0x2078739932d1b23a2, 0x2ff17ef3f55ff8671, 0x210a1c09ce4d06ffe, 0x22ce7910b14220539, 0x2169362a738e4524e, 0x250326a941266d01a, 0x300587fcce642c4d3,
  0x311f8e99c920e724a, 0x2fee7f4bf75fc09af, 0x21757659c8e033034, 0x30647f2c255fb26ef, 0x229d7ea404a01301b, 0x22a882382d4798b67, 0x30a0376992205cb8d, 0x31778a0418231f093,
  0x302c887c36a2b11ce, 0x2fec82c493d61e3cb, 0x269739a1af4e4b390, 0x23269440458cc8733, 0x307926f1cd62bd33b, 0x26c839bc164d4072e, 0x273080a09d6366738, 0x26b70302ba4d2a73a,
  0x2eca059859464e4df, 0x301200044ce1af326, 0x31818173f95fd2fd4, 0x2697086c11dfb2fe0, 0x2ff2819401203b065, 0x265e3863faa01f03f, 0x30f08ab9a84e5f099, 0x226e30a4a2d2c20f8,
  0x26008e64884df23bb, 0x241489f98f0e52484, 0x21fd338087a6fa751, 0x216334fbf563f063f, 0x30251be1979fe31ff, 0x269439d9cb628515c, 0x29cf1c02d902ca327, 0x303f7f94179fbb15f,
  0x21a01c1c200d8b00f, 0x32fe20e4aee206379, 0x216883c058cd46bbd, 0x31218a145706f915d, 0x26b70301cf0c3516f, 0x20b30b28c9cd2a4df, 0x2000899c35e64ceca, 0x2697086c11dfb2fe0,
  0x2fe88c0c0b9fcafe9, 0x2ae939d4196024fd4, 0x24842f31978e1901d, 0x23489bec010ce265c, 0x2fd59bcc266064007, 0x263c0fac3c22aefde, 0x32871371851ffcff1, 0x284d18fa1bc6a5221,
  0x221701c085406f13f, 0x21fd109805043603a, 0x201c970086000a63f, 0x21651939a549be73d, 0x30d79933b2965e0b3, 0x30477ecbf80001133, 0x302e7f2bfa4d2e10d, 0x303f7f94179fbb181,
  0x273c83cbfa9fa900f, 0x22742ffa2986f0060, 0x226e31f0160d92738, 0x23f389a2624278b41, 0x21985cc8afa04e721, 0x304f3601de48969e1, 0x2b2f059859464e73e, 0x32f5899a73c700eca,
  0x303490b42789c02c5, 0x2255927c39630101b, 0x31997ecbf826724db, 0x24d797b0f2cdde29e, 0x30478173f95fd30a0, 0x304a86d4bfd1fa09b, 0x21a00b49b16024fd4, 0x2697086c606206379,
  0x24df39e9a50e7733b, 0x324d13896884e65a6, 0x30113329cd655b38d, 0x263f123c94a56d01d, 0x2484388c010cce256, 0x3277136966914c731, 0x2b361929378e7e006, 0x2eca597ad902cab0e,
  0x32f5086c35c704380, 0x2fe57f4c2789c02c5, 0x30cd26d89561c702e, 0x301b81a424e013019, 0x2fdd823bf65fc10a0, 0x304a807c0fdfe505e, 0x3252956ce36024fd4, 0x241c4aa9c212ec145,
  0x237d38c98f4202745, 0x217380541e204f066, 0x272980ec0460ce697, 0x26bc3a01cc60088a7, 0x2b36192c9100c0695, 0x29564be25f9304b0e, 0x20002704bd5d94b2f, 0x30127ea438dfe911d,
  0x21458021978e1901d, 0x29553842298e62976, 0x26bd3a08404c78729, 0x2b640b2ac3966c325, 0x23821c03b2965eb8c, 0x309e08814e42150d7, 0x3034849c02603301a, 0x302e7f2bfa614101b,
  0x305e7eec665fb2fe0, 0x237f0bec03e07eff2, 0x321f4aa9c94b1e2ed, 0x232534a2550e84719, 0x30d71c10e016c8165, 0x303f7f94179fbb15f, 0x237d38c9d1483900f, 0x27430b441e204f066,
  0x269635f1adcd78060, 0x2b640b2ac3966c325, 0x210d4e78e01d94b2f, 0x2fe013bc5b09c12f5, 0x301d7fa447608efd9, 0x301b81a424e013019, 0x2fdd8173f95fd30a0, 0x2ff3807c0fdfe505e,
  0x23838401b16024fe8, 0x26953a0440c6f21a0, 0x304d93f40ca135004, 0x21454bb9c212a8742, 0x328a813c50c6fb2bc, 0x32f897b985208733a, 0x221391d47ec8ff251, 0x2eca59782cc2ca744,
  0x211029c842939e380, 0x209b84f138058b2f5, 0x2925056c36a5fe8fd, 0x2fd45c68aa0e2a3d2, 0x23790d00e0e1006c5, 0x2fe099cc85a035103, 0x301b7f2bf66068fe9, 0x229e8c040ba08f199,
  0x30e58ac473a2ee6ef, 0x232739f493d61e3cb, 0x24de39f98fe66e684, 0x2ff483cccf4d2e249, 0x25ff0301d0cd7a741, 0x232818e0c78649200, 0x26878ac473a2eefda, 0x23823640df02c6746,
  0x2ffa80a80007010d7, 0x2198847c29a113096, 0x20b85978594e8f15d, 0x313316704402142c5, 0x27221c09ce5ff1017, 0x24d32819354a089ce, 0x27447f040161ff339, 0x23cc8ccc271fb20b3,
  0x26bc34b1d2053c6ee, 0x22c54e78e002c6b2f, 0x23838401b1602e061, 0x26727fc440c6f21a0, 0x273813a17fdfa82cf, 0x237c3a31378b566c9, 0x207f4638eae243079, 0x2b664ab2c38d78749,
  0x29cf1c0058d65ebbe, 0x2ff884b405c0c22c5, 0x28cc1c0bf5059e672, 0x308c2c78b88d2c748, 0x26c80cc4e346fc707, 0x21693a50e891b065b, 0x310e80b94e4222326, 0x237f3828e0cafd0b8,
  0x26f35f217d470066d, 0x274b2179db0d1e97c, 0x317026f1990e282cd, 0x24d5289134ca230ff, 0x251526c94509ae513, 0x23d8956a4941624db, 0x22c48d79d30a2c0b9, 0x31d61c09c68df22cc,
  0x22c6003c016011170, 0x22cb3a6992417264b, 0x200005b0e04e286f9, 0x264e49202c1212095, 0x31171ea82cc7740b9, 0x232629c0590df074e, 0x32178310c90220328, 0x21688e99a792f86f4,
  0x274f0ba1bbcc7f249, 0x21101940c98a70164, 0x309e1c082cc9bc324, 0x274e80443fde464da, 0x23bb940a6e02c26f8, 0x23c093cc8fa184b18, 0x24db11a135c4660b9, 0x3073831c009ff517e,
  0x209d82040b2181148, 0x316011d93544722c9, 0x3385956ca0a4224d3, 0x231c18f0b24ea0516, 0x33960b28c9064c10b, 0x209d791936a0c40b3, 0x310f97f8c6cb648fd, 0x20ff88dc079fd9058,
  0x24d626d0b34ea333f, 0x251187fc5c09bc0b8, 0x24d928a1354a244d3, 0x231e3a900309ba516, 0x27729970c9863431c, 0x210c320c80213a752, 0x23210a8c24d2c645f, 0x275108842b267e12c,
  0x2956083a5841e710d, 0x2754342c958216410, 0x205a36109c04e5178, 0x2fd47f4405cc7e696, 0x3300843c32a029012, 0x314e83541b20d7074, 0x200b8774af4902212, 0x26c226f1d549da47a,
  0x22ce16398fcd2d3d1, 0x25a7138968dfa9017, 0x20603aa09d4b58273, 0x32774638ead14c378, 0x310491e81ec4da07a, 0x28a61bc44fa48865f, 0x327897149dd18e3ab, 0x207f13781ec4da07a,
  0x20603611d5c00c275, 0x301280b98fcd2c05a, 0x22710374afa0cb014, 0x21693ac1d504e606f, 0x32b3382c2e202e745, 0x26f93769c6858e759, 0x264947e02700000b6, 0x334005c9d687900b8,
  0x22d01c09c840122ce, 0x22c9326a4c47f2000, 0x22cd3ad97e459a576, 0x20b84922cd232205a, 0x24db126c049fa9170, 0x32bf26f1d449ae513, 0x301180e89d4e51301, 0x26bc34ac910eb8001,
  0x27287ea42c6196664, 0x3004808c04a03a275, 0x2ffe7ef455e1e1099, 0x303232f1c31fe2fd5, 0x2484300229a5b8614, 0x263f0fec4fcc78729, 0x32e03388d2401072d, 0x261910c8070006345,
  0x32de43a886109e75d, 0x201910a807c42e020, 0x28fe3af4b8403a213, 0x20001680b392482cc, 0x20ac16482bc5960b0, 0x275f003c20a0ec2c3, 0x206035b197d5aa26f, 0x248110b80000b6eca,
  0x28c603dbfa08fa216, 0x2ad71d2c4688f64f0, 0x200b2428898906224, 0x26ef31faefc2d0760, 0x2fea0b29aa00006b6, 0x2ffa80ac5fa01d00c, 0x308f85342264b1002, 0x268889a42ec6fe1a4,
  0x270e37c0b3816a761, 0x23f50000b40c7e720, 0x29091dea47c7fa931, 0x33979574cc45860ce, 0x3161324825cce20d4, 0x303c81c0d20cbe0dd, 0x23280044a1a1752ee, 0x32aa99c216062c84f,
  0x276237a886c02723c, 0x23288d71994438009, 0x323c95521d466084f, 0x202210c808442601e, 0x269735e8184ec72e1, 0x32a34668e0a27c665, 0x23813b21ca84ea060, 0x26d080b98fcdde169,
  0x29d6358c4ca7149a2] : List Nat).map (expandReplayWord 5)

def c_S0_2 : List Nat := ([
  0x30087fc44393a86ad, 0x219b8093f51fd1005, 0x27140bf1c3c34e721, 0x218405c95f4df2161, 0x27618789b8836a716, 0x23da4920f48165117, 0x2b0e1e523c8818926, 0x263b59a0f4d60440d,
  0x22c305a8b1c15c664, 0x332a16583bc5920ee, 0x338516282b49ae281, 0x269612445849bc751, 0x2fde7eabff0d78250, 0x33039601d89ffcff1, 0x2b411fa24c01a8ae8, 0x205d1cf45e8d9226f,
  0x27658861d8c0b639d, 0x206035e9a5dd9405b, 0x28a61b889a8c86000, 0x20008d4a29e730053, 0x226d03d49de5c5278, 0x26480029d9e47a07b, 0x234d42c8c525bc65e, 0x2219009084c01e86f,
  0x32de427a1d4ed067c, 0x20033b4807043075d, 0x2874194c6b8cca21c, 0x210b3b51da109c320, 0x26f00001b8870673b, 0x2b5a23194e0bc8591, 0x31231920c98ed62d1, 0x297d320c274ed810c,
  0x23273b618d822242e, 0x276734b9d18218b67, 0x324c4bb051c0006b7, 0x276d8a79084222454, 0x26e30001d14dda329, 0x252f37294b4dc852b, 0x21042999b9ca626e6, 0x276e20f0440c1c954,
  0x30078e4c7442c6111, 0x2fec803411206afdc, 0x31944ab1099fdf000, 0x3147900cb052aa41e, 0x33ca1908420636105, 0x20fd18e83c9ce65eb, 0x338b8588c94e0231f, 0x210c9521a841f3399,
  0x317a02e1bf6642696, 0x211034b8c9cede39e, 0x304e000417ce8c767, 0x338f3b6480e297023, 0x265f3278020c7c770, 0x3029920bff219663d, 0x315b954ca0dfaafde, 0x221b33f48f2555171,
  0x324353f0d3d0de6f5, 0x21e552e87025cb1ca, 0x285e1aba130638a6f, 0x200510980ec432017, 0x253229614c0d2e771, 0x231e4b3a55531252e, 0x200082fcc10ece110, 0x30d2811c13a73507f,
  0x23273b7c4020850a7, 0x309b978c22a0830db, 0x30257f8bf564b30cc, 0x338f210a55a682770, 0x284e3b91a261b8539, 0x323c9554b7843486f, 0x2428215085cee66f5, 0x2628212938a196008,
  0x26ed3320b18166774, 0x30087f3bc88d2c2ce, 0x314847f0f2561c3ca, 0x323b26f8920e2a63b, 0x22cd3a5ca0a1fb116, 0x226a26f0b0ceea007, 0x2fd480b8b384e91f1, 0x277696e96844e65a5,
  0x32278e8858e44c325, 0x339a83abfe605e000, 0x30ac0889db9fdf000, 0x30a7869408dfb9007, 0x33c783fc079fd9006, 0x2fd4802c0221feff8, 0x31f481bc402085012, 0x30358d847d60e1101,
  0x30157fd425a1e9044, 0x32f184541062490e4, 0x2fd57fe496619909b, 0x3029812bfc6482fde, 0x338f210a55a682770, 0x23802ab0b3cb8c539, 0x3105831c244a6c689, 0x33053500a20d6c2c5,
  0x306582cc410172675, 0x30878651b08eaf014, 0x30745c90accd78730, 0x321a5c60a9e29d06b, 0x2a85196a1d46590e3, 0x202210c8084426726, 0x24290e4908c38c21b, 0x200510b9dcc8561ca,
  0x226b2c210949c0214, 0x233e545074c84c00a, 0x277221ea60825c66a, 0x22c73acc2e6739344, 0x320494602d236c774, 0x226026c897c9ae25e, 0x24dd131137c4c84db, 0x20c716583145920c4,
  0x22c40038b0ceea2cd, 0x200c26a94109a6503] : List Nat).map (expandReplayWord 5)

def c_S0 : List Nat := c_S0_0 ++ c_S0_1 ++ c_S0_2

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem seg0 : ∀ a, (∀ c ∈ F, ClauseSat a c) → EntriesSat a c_B1 :=
  checkFirst_sound F c_K 12 c_S0 c_B1 (by decide +kernel)

def c_S1_0 : List Nat := ([
  0x30cb31e99a842a777, 0x202b4268055ff8fde, 0x200318c108c9be87b, 0x24252700012256340, 0x21d4213874d51633e, 0x277800510ac3aa429, 0x200821210a8850005, 0x22173b9c32ccd4214,
  0x233d5458cf9faafde, 0x2219016909c3a687b, 0x3119211002843602e, 0x313e92209d20ac4de, 0x27664638ead14c378, 0x2b3431f199967477a, 0x24e026f4bd561a65f, 0x24d911d936c478000,
  0x334595b4ab49ae25e, 0x272d332893ccd6262, 0x2619970000ccf2008, 0x2e723321dec038218, 0x31f332f98f8ccc64f, 0x232f9700020e2821d, 0x263e10e40c0ed0874, 0x286f1a94b8000065f,
  0x267c10c8070426019, 0x324726f02e058a77d, 0x20003b64b0a323306, 0x30008a5c08dfb9007, 0x2fec80348a20dafef, 0x308481bc1662bd01e, 0x2ff89cf41d5ff302f, 0x30127ea3fa200b0ff,
  0x2504269940d1fa09b, 0x22732d31c58c904d5, 0x23c19c6c9344e25a2, 0x309c979275830a0b3, 0x243280dac3078d17c, 0x30ca80a415a67697f, 0x265e38f1af0e61087, 0x306a83641d15be387,
  0x220924088212f8118, 0x32b75c690aa1dc483, 0x2ac61d849708f64ed, 0x220b31f87f6433173, 0x2b3a3bd1938458667, 0x2fd538d0fa5fc537d, 0x300988e276831f1da, 0x2215980488130643d,
  0x2770818000ccf266b, 0x233d4268c6a05263d, 0x202d109805255287b, 0x286f3b9086c05c219, 0x24de1654714efc67c, 0x32c28c8cc1a48e2cc, 0x30237ee401c00076c, 0x3228836bfbe00114b,
  0x30598af4079fd9006, 0x24383a01a497706b3, 0x30c38381ba0560b60, 0x2ff89cf41d5ff302f, 0x2fd47f440160110ff, 0x22c53be82e4c97012, 0x31da163001ce3474c, 0x20be484824d3b418f,
  0x24d5283134ca0a8f9, 0x25a7138968c9ae507, 0x23ba88e09d4b58273, 0x301484e40260ac0b3, 0x23e458c0efd30643d, 0x26bc398421e194b08, 0x24d912d136c469220, 0x211883541b20d7074,
  0x32ad98018fceae97c, 0x22125c690aa1dd1ac, 0x32b79114ada57a481, 0x2ac61d849708f64ed, 0x222c32f0896433173, 0x26663bd999449e64e, 0x23de56f082d66c256, 0x29d60c29af870e716,
  0x24328be25f82432f2, 0x24de1649dfcd2276e, 0x26b729c9bb40b5247, 0x31269421db24b728d, 0x28fd04ec049fa80b7, 0x25ad05c99352480af, 0x309c82b02cc782275, 0x30b335e1cc236f014,
  0x22c33c010a92f8118, 0x3191983016a48e4de, 0x30057fc3f9ced810b, 0x264c49202b11fe0a3, 0x226d2ca09bcb360b9, 0x23c913a96a84e65a5, 0x211884e1af0c220b3, 0x22a95c690aa36e97c,
  0x33069238b309bc781, 0x30077f39db2585191, 0x2fef800452e046fdc, 0x301e7f6401a45106d, 0x307084240de0b315e, 0x30127ea4015ff10c3, 0x277e1619e0059277f, 0x27143a689d4b5c2ca,
  0x273090d4052167056, 0x31918dc4d1c2306bc, 0x31b339c017e0d316c, 0x24df3c19cc2028275, 0x26c93909af4e29247, 0x226f8c73f9c16c696, 0x23d6992acd04a2b40, 0x267333899d4171117,
  0x33069239e104d84dc, 0x30357f39db2585191, 0x2fdc803c9761e9044, 0x306d7f7c002297023, 0x315e80f3fb200d228, 0x242a4be046268f059, 0x2ff8983c8624b8b8d, 0x22cc3c0937cf07005,
  0x24db28a935ca27161, 0x20b83a8bf79faaffc, 0x325e33899d5ffcff1, 0x31703649c8651c683, 0x24d528c134ca2f008, 0x251b26c94689ae519, 0x20b83341374a384db, 0x27213878b3a33a5ef,
  0x29091e000005a06f9, 0x22c3048cb152623f9, 0x31611664cca5da094, 0x267106a192412f25e, 0x2fde7eabff0cbe0dd, 0x30c97ff3fc400a767, 0x20b83380b34f0e345, 0x30058b81c84d7a714,
  0x20d326d94549ae513, 0x20b31f91378ea2931, 0x27881eb4271668251, 0x20001680b38598930, 0x25f99574cc45860ce, 0x26bd38a02e09be789, 0x22518c73f9c16c696, 0x278a88b8f5a64ab34,
  0x267026b1369668b0e, 0x24d912600009c04de, 0x2fff7ef8d209a624a, 0x200894340da1df026, 0x2247332893e55b15a, 0x276897021d065e63f, 0x24de1bf98fc58e78b, 0x31469424b0a323306,
  0x30c38383fbe0002d1, 0x3007983c862089035, 0x325d87a416a084fdc, 0x306d8a5c08e33b28e, 0x315e80f3fb200d228, 0x275538d192600b059, 0x21304ed06363b46c2, 0x26943b910f6238982,
  0x20b559a2c3c9ba78c, 0x237f0048b305951c5, 0x32c28c8cc189bce72, 0x304481abfe043b1f3, 0x328e983c8624bb0f4, 0x30008a5c08dfb9007, 0x2fec80348a20dafef, 0x2bdc35dc1662bd01e,
  0x22b75c2110cec8695, 0x2fd4804421206e70c, 0x263e123199449f012, 0x202010a807d0e832f, 0x209b1624718f16217, 0x22732d324741948fd, 0x23c69c6c9344e25a2, 0x334582b2cb07e0b0c,
  0x284d18fc050cb8266, 0x2014843c3290da344, 0x314e83a086c060213, 0x278d2c3c3b8430005, 0x31511660b2a38a4d5, 0x25061629412011170, 0x24da26e0b1cf1d1c6, 0x271405c13789a84d6,
  0x2093802c3fe2e06f9, 0x20b31dd134ca0a909, 0x2b3412642709b000c, 0x24d626d1370f1e3d6, 0x315126f0b305951c5, 0x278d8b81be4dda714, 0x278e802c0221fe4d5, 0x250347e826c5891c6,
  0x24d800602cc7824d3, 0x27901eb2cd049909c, 0x237f16547149ac4da, 0x31919831c509bc670, 0x304481abc8e5092c2, 0x300792ec3d260f218, 0x2fef800452e046fdc, 0x301e7f6401a45106d,
  0x30708044d1e0b315e, 0x319d947416a0850c3, 0x2fff7ef8d2059a787, 0x200894340da1df026, 0x278f802c3fe109037, 0x31b61f9ad044d84dc, 0x278c5871e2a4320b4, 0x26f938a02e09b6791,
  0x224d58c88d00000b6, 0x31171eb02cc776b34, 0x26701bf8b2a38a792, 0x31911924c18e284de, 0x304481abc8e5092c2, 0x300792ec3d260f218, 0x2fef800452e046fdc, 0x301e7f6401a45106d,
  0x30708044d1e0b315e, 0x319d947416a0850c3, 0x2fff7ef8d2059a787, 0x200894340da1df026, 0x237d0cb4258b1a2fd, 0x2535370936cf23005, 0x223326b1e42024fd4, 0x2b40134ac30474b19,
  0x226c0598eec58e507, 0x24843178b1000e4dd, 0x25999c6c9344e65a6, 0x322280a46b20ac26d, 0x263f0fe997844b087, 0x271405c0b24f2677c, 0x28fd04e800016c6ed, 0x23d50598f052480af,
  0x20b638a02e2691117, 0x292405623fc146fe7, 0x279588b8f541663c9, 0x20b637c9c501702cb, 0x2924058242412a000, 0x279688b8f541663ba, 0x330638a0e023b8670, 0x31269424b0a322324,
  0x30c38383fbe0000b7, 0x330790c411206b008, 0x30f482d4109fb9007, 0x22cb3cac67651d25d, 0x279384240ddfd9006, 0x30027f5430a02a2c9, 0x30a6847c525ff5103, 0x27921be865a12d089,
  0x31f12422420f2f15d, 0x22cc739193c010274, 0x315126f0b205840b5, 0x2ff87eac05cdf2714, 0x24d53c68b2cf2b005, 0x2fd4804136cf23219, 0x200758c0efc58a092, 0x22712d1935c4662c6,
  0x30ee26e1e384e65a7, 0x258510a9610cca24f, 0x22192c3886cb14217, 0x237e3cc0014426726, 0x20b826f0b205840b5, 0x26f902d1c5059c380, 0x29ad4e7a6fe32327c, 0x32198c9bc8e5089b9,
  0x22cb3cac01459a75b, 0x30c28093f51fd1008, 0x30a6847c526206fea, 0x33a0890c24243f089, 0x3065993c411fab141, 0x308786518f8ee1014, 0x314e83541b20d7074, 0x22c4003c8f9210797,
  0x31ac13896884e65a6, 0x32ab276cade4450ee, 0x222b91d2b18760481, 0x300282a427535d229, 0x31419d04486120ffa, 0x32603b840c1fab16f, 0x20000040018cbe63c, 0x231a43780d9098014,
  0x284d3cdc4b0694005, 0x200873918f0cca86f, 0x221500a801e47f1f3, 0x26f50028c68436018, 0x232943a8082192216, 0x2665437885800679c, 0x232942f0d4e5bc64f, 0x221500f886c07e874,
  0x263c332a1bcf3a6f5, 0x31f300439c8c7c64f, 0x20164269e6c00f23f, 0x328300244b0f38217, 0x221a3b945c62b72a9, 0x237f5c79afcf3c67e, 0x29d60c18002584327, 0x276e21945f12fc121,
  0x263e327997e4c2691, 0x27707fe0000010e72, 0x26643bdbf564c063d, 0x267c0018d290de79d, 0x233443b0096052218, 0x2fd480bc5e23e3262, 0x24ed13993dc4e24f3, 0x263c2421e8400c26b,
  0x200873909d23e264f, 0x31dc05a8b30b1837c, 0x253437c9bb4e29151, 0x2795802bfe202e324, 0x25548040b24f262cb, 0x2b0d11ea420f2e4dc, 0x22c4003a3f078d23e, 0x31f1327997cf4409b,
  0x237c00439c8c7d206, 0x27148ee02d459837f, 0x26eb84ec96c649306, 0x2fef8004015ff058d, 0x304481ac022187070, 0x30427ee401e60f218, 0x319d94749761e905a, 0x30377f64018596795,
  0x24db3c88b24f27084, 0x326131e9dc0a6a6e1, 0x238756f082c9087a1, 0x23de872ae3cf3c6be, 0x24dd12b0b14c90b37, 0x250726b1e3c58c007, 0x200873918f8c9e7a3, 0x330638a477016a37f,
  0x30070004b0a322324, 0x2fef800452e046fdc, 0x301e7f6401a45106d, 0x2ff47ea404a0b315e, 0x3074835c32a029056, 0x30087fc0df6742172, 0x321882240d6187070, 0x325d87a416a085307,
  0x275b90cc64e33b28e, 0x30371659e5600a2cd, 0x265f3d10b24f27084, 0x30e55c79e78d7c71e, 0x2093163001c58a648, 0x24843cb89ccb4e909, 0x27a41d42b5c44b1ac, 0x24de164498c598271,
  0x25a28043fe202e2ce, 0x22723d2c718b462c5, 0x32068f8c81c8f464e, 0x31ac89f121a4f8270, 0x23b0826cade4450ee, 0x200b24288b225cac6, 0x24de164498c5992c8, 0x25a68043fe202e2ce,
  0x22743d3c718b4e2c5, 0x31dc05a8dfc010e72, 0x32c28c88c9260c714, 0x30f482240d5e47284, 0x30059474c1e43125d, 0x300884240ddfd9006, 0x3007861c1c1fdf000, 0x27938cec16a084fdc,
  0x30238c98b2cf2a2c9, 0x315e80f48a20db14b, 0x32c81669d6e433059, 0x30757fcc0bc4e27a4, 0x30568093f51fd139e, 0x306b83a421e195014, 0x326287746b20d506c, 0x304d3271e9656f222,
  0x312e31f1e8d58c3b0, 0x267113a9ea001714e, 0x28d803c495602e6c9, 0x20b51bfb9ccf523a2, 0x31919831c523b8060, 0x3000168c51a5092c2, 0x304481ac30e0e0fef, 0x30427ee401e60f218,
  0x319d94749761e905a, 0x3228836c52e047193, 0x30598af4079fd9006, 0x27958028b34eb7219, 0x22c93c9c21206e2cb, 0x24ce00312cc9b6791, 0x24d63c798f864c4dd, 0x218d59d0978d84757,
  0x271a1f4a6082609da, 0x27aa21ec0263b511c, 0x330638a0e023b80b5, 0x22778b64b0a322324, 0x30358a5c08dfb9007, 0x26703cb49761e9044, 0x30057fc41584ea7a8, 0x300884240ddfd9006,
  0x3218861c1c1fdf000, 0x319d947416a085307, 0x301e91441b4592793, 0x30757fcc0be0b315e, 0x30157fd400a0a939e, 0x221d7ff9ea46fc798, 0x27ab1a4bfc40107a7, 0x200082f8ca23a2163,
  0x302f803c0d600d000, 0x2ff97ee4111fd8fef, 0x307082742b022276e, 0x3075811c10a431037, 0x31f58d843d203d06d, 0x339a869429e3e9101, 0x3008802bfe278f07f, 0x23269441dd8d2e771,
  0x315e92ec80e297228, 0x305982d4c1e1090c3, 0x2b8d21525f0231347, 0x319d1c09e1251d25c, 0x279326d9e449be789, 0x27aa1659e566902c9, 0x2b181ddca04165117, 0x328226b88ce47d148,
  0x263f3d6001c59a751, 0x22cc26e09d156ce72, 0x20005df0588a68324, 0x237c2aa4538b1a2e0, 0x2ffb4d705c42d2638, 0x2e7231f1210f5a6a7, 0x320655b09ac8f4480, 0x23278c10e012fa955,
  0x208710ec7ce592eca, 0x2fe883641aa56e8b3, 0x258510a96115b8635, 0x22192c3886cb14217, 0x221356f082623323a, 0x2ac3116ab1c456ae2, 0x23b53538ec109e019, 0x21534b3853a4f46a3,
  0x30d90b498aa744963, 0x267f7fdc03a018fea, 0x21a98dcbfca20c665, 0x21aa8078dfc35637b, 0x2bbc95785a0f5d19a, 0x2fea0004b247006bd, 0x2fdd7f93fee01d00c, 0x237c8ae85f60bd00f,
  0x2be49a4986a28515c, 0x26a63d817d6170000, 0x214e8258c9c21637f, 0x30489d126fc356967, 0x23271bf9a80f6269b, 0x29b90af48a82ca536, 0x27b23454304ea2669, 0x31a913509c84dc8a5,
  0x27b300349162ae000, 0x309429b0c9c4e837f, 0x2fd67ec413a48d22a, 0x301d808c029fbafd4, 0x334a87f1a98f61004, 0x321493ec5c8d407b1, 0x329034a8da514a7b2, 0x27b4346454a0b12bb,
  0x266410c016d1628a4, 0x3380825ca3668237d, 0x2fdb7f1434dfe7214, 0x2fe87fa3f59fb0fd5, 0x236f95d9a546d2fd4, 0x261a83c419a2a4061, 0x22153bbc67a28265f, 0x309a8a5c08dfb9021,
  0x26148a1c1364fd032, 0x247d277a2980a826c, 0x313f10b961843658b, 0x31b98350024e35119, 0x304856388ae5f723a, 0x29670a73fe4d4e3ad, 0x221802da2c4f6a455, 0x304b946cd046fa664,
  0x2fd57edbf8a16cfee, 0x32147ea3fd1facfd8, 0x27b28aba290f69380, 0x26b71d1cade35826a, 0x29670a74de8d4e3ac, 0x308886cc27e7452ca, 0x27148184e82243106, 0x206032499c44dc7b6,
  0x205b13509b04e06a0, 0x328d085c7746fa664, 0x31157ebc02e2f72f9, 0x2fee869bfce2f2487, 0x20067f93f51fe90b6, 0x207745281424c4272, 0x26951b492049f48d8, 0x32bb2421c34d9039d,
  0x221456f8828d7a663, 0x239235f8e122a4ae3, 0x305095e186a0cc6c3, 0x337a7ee1adce1ebde, 0x247a9039978f6e44d, 0x237d332016c01026f, 0x2486193842c00c274, 0x2fd57edc4be354165,
  0x314b811bf7204319e, 0x221b2c6450e09b09a, 0x2ac7115a1bce3723a, 0x31b93538eb442467c, 0x30489d14bed2ce14e, 0x237d332016cf7069b, 0x216884a14d864f1dd, 0x2fee869bfce25f22a,
  0x27b37fa3f59fb10b6, 0x2ffe7ef3f6dfc437f, 0x2fe88274919fe2fd5, 0x28b13dabfaa01900e, 0x2049136811c4d6046, 0x27513349a846c0271, 0x33278ffc7e00c2367, 0x24f01371eda2952a6,
  0x265e3dbc46a2ea47b, 0x205a1379ee6596712, 0x304b946cd046fa664, 0x207b910a29009cfd8, 0x23ab03040906e88c6, 0x32bb9bd1a546e06b7, 0x3088833427e2a52ca, 0x247a4529eea57861a,
  0x26b702eaad84d897d, 0x31828ee89d04dc65e, 0x2fdf82dcb25d94327, 0x236c8784915fa8e73, 0x2954081c6b21dc694, 0x27bb3d6c50e09b222, 0x263d10a0020c92003, 0x23187eabf7a196218,
  0x2858189297063284c, 0x21bd10d80614d0313, 0x242b0e010a437e425, 0x311921386e442e011, 0x22189a5937884400a, 0x2fdb7f14df0cc8666, 0x28751960848cf6fd5, 0x24854581920f7a01e,
  0x23274ab0df40ba97f, 0x2ac10f7a6e42bb04b, 0x20f83508d952c0670, 0x32ec4bfa29090a7be, 0x226e004000c42865e, 0x318213a39c86fa218, 0x30218cf412c4ec327, 0x2ad7112c52e046fdc,
  0x204a139185118c3a8, 0x263d3dd9920f7a8b1, 0x236e4d6859d56a1f5, 0x24177f64aee0b0695, 0x320723d121156a7bf, 0x21f424087cc000486, 0x24843489200f811c4, 0x226e0304bb240e26a,
  0x2fd47f449880013c9, 0x220d138001a47528a, 0x27c11c822840d4ab1, 0x221421110a085465e, 0x221802d09b8010003, 0x2165946842e3ba37d, 0x242d83ebf7e0b72c9, 0x2fe885f3fd1facfd8,
  0x30237ee408633cfd4, 0x308786540520ad14b, 0x307435f1c78d78730, 0x21214be04620d506c, 0x204c4529eea4c497e, 0x2ab53df9214f7c26b, 0x30668a94aecd2a36e, 0x21bd52e0c66283078,
  0x2a590e79098014425, 0x26b44d4861cc72337, 0x295021b9d00d24bb8, 0x24fa2401f00d20128, 0x31dd3e14b749ec273, 0x322a964c49ca6c327, 0x2ffb7eb3f6209d246, 0x2ff3807bfca0bcfdd,
  0x2fe27f5403201cfee, 0x315d3d9bf55fb6ff4, 0x30d385b450a2b837c, 0x226f3dc816cf7112f, 0x327a4279da265934b, 0x2a85195885403f0c9, 0x21ca21487248461c6, 0x27c333c9978f8242b,
  0x322a84a14d864e37f, 0x2fd47eb3f6209d246, 0x325513a1ece014fdd, 0x213c4f08660d92738, 0x27792232fc0d80989, 0x329129b0c9cf88697, 0x2fdd7fdc8aa592168, 0x300c807403dfe505e,
  0x27c21be4574f86fea, 0x23251be9f142e263e, 0x2fd5820c8a8ed8162, 0x2ff37fdcd26712ffc, 0x316f8a14571fe4fee, 0x312f4be84561a70b6, 0x332c8274d2c22242e, 0x30cf864c9e909e768,
  0x2699965408626319e, 0x237f13a042ccbc7c6, 0x2ff67ebc02e128325, 0x3024829c3d60df0c4, 0x30437f9c1c9fdc05a, 0x308884fcb2a262fe8, 0x304d93f40ca135051, 0x333a94545661ab143,
  0x247f928cbe25ee006, 0x226f3e3884e4751fb, 0x205b32f8020006ad7, 0x2eca192cb300c010b, 0x31ca92149fa09b04b, 0x3041821bfce325243, 0x28b10243fa1faafde, 0x26a11b0446a2eb1b2,
  0x30c195ea6e42bd1fb, 0x306d3358855fdf173, 0x334e10b99e0ccc679, 0x231342c0c4950c332, 0x221b009909c398a68, 0x26f521200288561bb, 0x226e4671f209c0214, 0x226d03100023528c7,
  0x24853e498504e6065, 0x210b02d997c010ade, 0x220b820c12c64b2cc, 0x222c97d193cf3e667, 0x30d93538eb6744ac7, 0x200335b9f2a1ba1ab, 0x3094192cb30216008, 0x27c613ac15dfaf00b,
  0x30118053f75fa865e, 0x309a8393fba00901d, 0x315986ac1364fd032, 0x23854671f204de7c7, 0x333a9451214f92adf, 0x248446791e8f96006, 0x317802d91f0900482, 0x2061137818e11a6be,
  0x2fd47f43f59fb026b, 0x24f599d4a288fc00b, 0x2482242233cf992dd, 0x26be8bc016c8f8480, 0x226f031bf59fb108d, 0x27a013693b88f47cb, 0x227443792104d67cd, 0x258510a9611fab0cb,
  0x27ce37a886cb14217, 0x32cc08580210deade, 0x30577ebc02e128325, 0x2fdd7ea1978f8c275, 0x2fee802407602300a, 0x247d1033fa2083072, 0x27c92418824902208, 0x226d031233cf98485,
  0x27cd13981944e2064, 0x247b27809b800c26b, 0x22722421f3c01711a, 0x200323d11f84d8270, 0x3178085816ccbe008, 0x3192825bb2864b2cc, 0x2fd47f44106086ff3, 0x32f897b80184d67cd,
  0x22248fdab5cf8e47d, 0x27d00059204424483, 0x2325966042c010003, 0x227582bbf5e017094, 0x300a7eebf50cbc7c6, 0x30727f7401203b011, 0x2ade3e71adcf95192, 0x238523f881c8f6205,
  0x227103209b40c48cf, 0x22262421f3c4e6065, 0x28a73b3231c74aad6, 0x220456e8df119872a, 0x295508018f4e5a665, 0x30669484548d2a716, 0x226a1392b7cfa26a4, 0x227402d91e8904484,
  0x2fd47f4405cd846be, 0x20624678e148fe207, 0x32f897bcb740c826d, 0x2212240002e3f647d, 0x237f13a042cc9c7d2, 0x2ff67ebc02e128325, 0x3024829c3d60df0c4, 0x30437f9c1c9fdc05a,
  0x310686cce8a5f4fe8, 0x247b113c3fa25b111, 0x31729a5121445912e, 0x220823e88195be7d1, 0x24f599d11f8016481, 0x20083e9c8f49e4271, 0x300b84a0c9659810b, 0x264e3e909d60aefd7,
  0x300a7eebf50cbc7c6, 0x2fd5820c01203b011, 0x328300244b0fa0ffc, 0x221b33f45c62b72a9, 0x210031e9dc10de772, 0x221833e454a4c0955, 0x30999bcc19e0f1066, 0x315724287d514e729,
  0x226b2c3c1ae1e1245, 0x3094192cb30fa8006, 0x2fd87eac106454746, 0x304e8233fd216efd6, 0x277c0041f4ccbc7c6, 0x231c1900c88a727d5, 0x31d134b1c5063c31a, 0x21633d580020be328,
  0x30bb7f93fee693389, 0x300c807403e0bcfdd, 0x30f28fbc74a1c8fea, 0x23273e2499971a2a8, 0x27d41bf4668f8b0db, 0x21108a790852ad341, 0x266408a94d0ad5147, 0x269535389d0fac2a5,
  0x300b9d21a84d786c2, 0x205a9a7cdfdfecfd7, 0x338090a43fa13327d, 0x27d70034d2a48b157, 0x31dc4dca6b537e63f, 0x30d74d727513b4696, 0x2fd67ec3f9c6ec382, 0x300f82f42ee010ff8,
  0x3043805477a04f134, 0x325513a1f5a223067, 0x25ae16496b459e672, 0x31c62d60b14b562cb, 0x24db28a935ca262cc, 0x23d105c1d451fc0a9, 0x29ad4df89d06fe7d8, 0x2fd7805a750d2c9b9,
  0x26a00af40284eeff6, 0x300480ec046223067, 0x338090a43fa13327d, 0x27d90034d2a48b157, 0x32c989394ca3b8323, 0x2ffb765bf5e01705f, 0x300f82f3f76176ff2, 0x2fea8064039fdcff3,
  0x21094aa83fd2c20f5, 0x29670a5a5f823a957, 0x304e4dc19c0222569, 0x307886cc19a745152, 0x2ff47f118fcfaf106, 0x237c8ae9f61faafdb, 0x30d385b450a2b9327, 0x27779a5c4be2832a6,
  0x237d3ed1eee192215, 0x32ef0b42ef139e63e, 0x27db30d448628515c, 0x32915de26a539e63e, 0x30780b24d36592168, 0x305e7eebf51facfd8, 0x2fea806403a01eff2, 0x26bd8b24668fb4ff4,
  0x30118289a40311067, 0x28a01c5c26600901d, 0x226f034c3c22af032, 0x269135b89d0fb8614, 0x300b9d21af0d84695, 0x205a9a7cdfdfecfd7, 0x31578192280717099, 0x27dd30a09bc0d30f0,
  0x32c989394c23b8321, 0x3146819bf5e01705f, 0x2fdd85dbfc9ff62d1, 0x300c8073fce01f05e, 0x2951092a5541fcfea, 0x210a83715a12ee142, 0x30669651d0486f152, 0x26b483c427d772692,
  0x313431f1f6e1109a8, 0x2188833c10e015027, 0x325513a1f720a2690, 0x25ae16496b459e672, 0x31c62d60b14b562cb, 0x24db28a935ca262cc, 0x23d105c1d451fc0a9, 0x210691547456cf2cd,
  0x210b210a5f4222956, 0x263f1669f7e0dc42e, 0x24d7289bf9de444de, 0x275147f02a49b6515, 0x26f91659f807a20b8, 0x209e00002d8e286ec, 0x33a51e382e0f2a8fd, 0x20947f382d8e286f9,
  0x2924057a3fc14c908, 0x23d50598f241723c0, 0x22c68d78b38fc5117, 0x26bc3611adc598695, 0x2fd67ec42363b863f, 0x22c4003bf52010ff8, 0x3107808ce3649b2c8, 0x20791351eca065099,
  0x26688b8137859e7e3, 0x27570859f90ac80b8, 0x31d134b1c50644320, 0x312487200020be328, 0x2ffb9a4ce242c67ab, 0x2ff87eb3f62176ff2, 0x2421966ad9a374556, 0x231b0a4c5020ea957,
  0x23221900444fca7d5, 0x305f1944744d2c714, 0x21633d5c4921c8000, 0x30bb7f93fee693389, 0x31ba2ab3fe1facfd8, 0x25658a3cdda59ab66, 0x27e60890c78faa31b, 0x227013909b84e863f,
  0x29d64ed4a4537e9cf, 0x23761c1435d35c9d4, 0x305e13bbfd9faf00b, 0x3043805409e26900f, 0x312d888c41e023072, 0x20069a511ec44f0fe, 0x309a45301520a226c, 0x27e7387453a09b13f,
  0x226e13a18f8d786b7, 0x232626f26fd7bc272, 0x2fd7805a758d2c536, 0x205a812414e6feff6, 0x27e37fc3f55fb6fe2, 0x303284d163c60a2cf, 0x27c8826c9f86fc555, 0x311183909b0c288ce,
  0x312d56f8e1490870e, 0x220b32708b0cbc225, 0x237d3f41e7e060667, 0x32ef0b426fd39e63e, 0x315c7f73fedfb6fe2, 0x277b9d0448616d142, 0x2bde13809c858a7e9, 0x329129b0c989bc9bf,
  0x30880b24d36592168, 0x33503f1bfe1facfd8, 10709] : List Nat).map (expandReplayWord 5)

def c_S1_1 : List Nat := ([
  0x2fee7f9c03dfe505e, 0x338d926bfaa01900e, 0x31648cd1fa0c7e7e6, 0x20023f51f9e0a26bd, 0x2fdf82dcabcc94664, 0x271200244ae26afff, 0x27eb021a16c6b6218, 0x29bf5ef09c858f0c6,
  0x25361931c509bc10b, 0x300b96485a2522539, 0x24d7283bc8e066fd7, 0x250613a96b059e7e3, 0x28f905f134ca0a4d5, 0x30ff8443fed212093, 0x305e7eebf51fd1005, 0x300e7f7487601eff2,
  0x237d3f43f89fd500c, 0x300a7ef3f5604efdb, 0x3011828c444d461b0, 0x204880209b8fcf01d, 0x28b2044a2840d28b1, 0x312d88d45d48f64f0, 0x26911c59a846c109a, 0x215e826c4b95863b3,
  0x30c18b9a6a43109b9, 0x222c32f08957706b4, 0x24db2cf1364b3a64e, 0x27403493fbcc9622f, 0x2b6021c41c255b030, 0x26e8158430c1665a0, 0x23e458c0efe43309c, 0x264811a999449eb08,
  0x23120011fa8c7025b, 0x2a5819ba9a0626858, 0x2217008c6494dc354, 0x21bb21386e4436013, 0x24230f090a43a042b, 0x24e021200284286f5, 0x2bde1660b205947ec, 0x232638a47702169bf,
  0x2ffb7f3cb2624e539, 0x27e37fc3f59fb1088, 0x2fe8804499a1e42cf, 0x300f82f3f76176ff2, 0x2fea8064039fdcff3, 0x22c53f4cb204e27a4, 0x25ac47f029458c007, 0x263e3f582e47a2275,
  0x322181389b8fcd134, 0x317523d93c119a05c, 0x2381828c44608700a, 0x312d88d0168eaa061, 0x314e826c4ba27f09a, 0x29e14e698fcfda00b, 0x29d4948a6fd39e274, 0x300b1bb0e0a1ae9ae,
  0x305e13bc08222afd7, 0x3111805409e26900f, 0x26b40c91b20331051, 0x239a4620e66617011, 0x207181943fa25aad4, 0x248110b91f442c26d, 0x26148b944b88f6227, 0x317389fc46914d2dc,
  0x265d333800cfdc1fd, 0x285e1a9cb78cbe64f, 0x286c1a121d8663192, 0x202f10b809043603f, 0x29311659fbcdea215, 0x271426f042d37e9cf, 0x2fd87f3cb2624e539, 0x30051679f8dff0fd6,
  0x30bb7f93fedfa8fe8, 0x2ff390ec03e0bcfdd, 0x28ff053bfaa01900e, 0x25ae48e03352480b0, 0x31171ea82cc792275, 0x270d1f89c847f20b8, 0x24475c28add7322be, 0x2bf134b9d94886779,
  0x26bc4f01b017ba695, 0x27e87f118fcfda9cc, 0x300a7eac09dfb637d, 0x30518889a8c361043, 0x301135a0648d90198, 0x2ad41cd231073330b, 0x2071819426a1fd12d, 0x248110b91f442c26d,
  0x26148b944b88f6227, 0x311a45902251a52f7, 0x22258b9ab0c7671fb, 0x266b10a993845865e, 0x303032e0860c9622f, 0x27ee9304984c7a770, 0x233d3321fa800912c, 0x2219016a1bcf3a87b,
  0x29b94f098f8fe067c, 0x24de4dfaf784e4274, 0x32c90b44a44a6c326, 0x2fd67ec42202c934d, 0x2fee807bfca0bcfdd, 0x319a3f43faa01900e, 0x2198828c02a3bc37e, 0x204898589b8fce6c8,
  0x2bde1661fc46c08b1, 0x232638a47702169bf, 0x2ffb7f3cb2624e539, 0x27e37fc3f59fb1088, 0x3005804499a1e42cf, 0x300f82f3f76176ff2, 0x2fea8064039fdcff3, 0x27ec1659fbd260788,
  0x2924057a3fc14c2c8, 0x27e113a96b44e65a8, 0x20b51ea82cc7926f9, 0x275120882e00051cc, 0x31f826c1584e423f9, 0x2779223c7fd7322be, 0x27f04f01b017e2697, 0x30274d69f5e26863e,
  0x30518051a542d31de, 0x330b24218ccd90198, 0x226e3f349f44e25a4, 0x269638a4770fe4048, 0x30e4000417c6511d1, 0x33499c4858cf57124, 0x2fd67ec42edfe4ffb, 0x32cd5b346e8aacff8,
  0x23273e2499a3ef1d2, 0x2fdd7ea3fa24eb276, 0x300e7f73fce01f05e, 0x27dd1919f65fd500c, 0x242108541b8fca321, 0x30d98a01d5cfc8957, 0x32ca997c4186347d5, 0x31611661fc611109f,
  0x274b26d94549ae513, 0x2fd57fe18fcfbe664, 0x237d8a68bb0170751, 0x302792f3fd0d7a65f, 0x3051888c10e03b011, 0x222784d43fa25b004, 0x27e7826c5ca25c47b, 0x31fb23fc9465f12f7,
  0x264e11619ac42b173, 0x279d31e9dc0cbc225, 0x267c0018d2a4c086f, 0x233d43d00b6052218, 0x31d134b1c509bc7f3, 0x30337ebc02e0be328, 0x22cf3f1bfa016f126, 0x2594137966c5847f2,
  0x226a3ba89d4b5426d, 0x255e453814c170794, 0x24832c801846f04d2, 0x258e23e963490a591, 0x200b9311204b1e47f, 0x253638a137c5867f4, 0x305f8e8858816c539, 0x2ff27fdcd26712000,
  0x2fee807c179fbb0bb, 0x31d28723faa01900e, 0x28fc04d24201231f7, 0x23c837c8f00170794, 0x30da8e61348abc6ed, 0x217d35e094166824a, 0x31428ae39ce58f15d, 0x312f7eabff216d16f,
  0x332c8274d2c222655, 0x221500fcd44ea2411, 0x327a83347e109e768, 0x314195343260f11ff, 0x22c6162134cfea7bb, 0x22c928440222e02c2, 0x2517166944459650c, 0x20b91659fd800e2cf,
  0x21621c03c88a6c4df, 0x2ffb9a4ce240011d1, 0x26cf807bfca0bcfdd, 0x300c8073fb9fe6bb3, 0x20db8fbc74a1c8fea, 0x24da2b123cc1de91e, 0x224d371103ce1e401, 0x315d0be9af04a0b34,
  0x316f8a14571ce72c7, 0x312f7eabff21a70b6, 0x276732a4d2c222655, 0x30884279da213f32c, 0x27f733cc32624327a, 0x253929b137c1722c9, 0x338991547442c4380, 0x2ff282f3f75ff7349,
  0x2fea8064039fdd00f, 0x290e071c7de3a50e4, 0x224c37f90209b0561, 0x217d35e094219cb34, 0x31428ae39ce58f15d, 0x312f7eabff216d16f, 0x332c8274d2c222655, 0x2217010085403f3a6,
  0x310693d436509e768, 0x272642f0d4e7410c9, 0x22cd3fc4b8407e213, 0x21621c0137c172925, 0x2664058cd24000be4, 0x237d8a68bb09b8563, 0x225035e997d66824f, 0x31d134b1c501727f9,
  0x21633d580020be328, 0x30e4802bfe1facfd8, 0x2ff27fdcd26713124, 0x32665b346e8aad0bb, 0x318e1619fd09bc7f3, 0x31f78e94b362b50cd, 0x305e7eec02064e7c4, 0x300c8073fb9fe700f,
  0x22c72b024907b0fea, 0x27f71659fd858a55f, 0x22ce0038b34ff02c9, 0x32c78ae85f4d780b3, 0x30b68b7c50a2b8e73, 0x2fd57fe0c94f8b0d3, 0x304e9a58444cab12f, 0x221500fa55c84332c,
  0x320093d450109e768, 0x2fdc810c67a19f0c9, 0x23223eac34a14f023, 0x20ff4b083d52fc647, 0x32a68a926e0ce0955, 0x216783c18f4f77066, 0x31d134b1c502227fa, 0x312487200020be328,
  0x2ffb9a4ce242c67ab, 0x2ff87eb3f62176ff2, 0x327593b2d9a374556, 0x237d3fd9f965d32e6, 0x2ffb97785a137e9cf, 0x264e3fe1fa22deff2, 0x227429a0c91ce4ac7, 0x20001be163163e2cc,
  0x255426e89ec90a22c, 0x23247392b5ccbc7fd, 0x258c5978b304e8534, 0x2554929c50c00037c, 0x304c1be2420d407fe, 0x317b97c8e00a724df, 0x328b807bfc8000376, 0x31cc8609be477f330,
  0x26a131f1ffc822fef, 0x26a735bac7d65e2cc, 0x30945b39af06f837f, 0x26eb8393fba454746, 0x2fe27ea3f59fb058d, 0x23253ea14d4532ff4, 0x30047eac076022fdb, 0x264e3fe40ca13512d,
  0x273693080266187fd, 0x321424218ce4fa695, 0x23854671f215bc20b, 0x26b735098fc0b6800, 0x29da948a6fd39e6a7, 0x238286ba6b93a89d6, 0x30fe765bf5e016376, 0x20611d945ca4fb032,
  0x28013f34196429159, 0x237c58facbc5986a1, 0x32915b39af137e9cf, 0x322a3a30dda2f72f9, 0x302782f3f7601eff2, 0x2fd8821bfce223051, 0x263e3ffbfb9fa8fd6, 0x25ff0301d5c0b6800,
  0x28b11b4197ceac274, 0x338c3321ca1ce64cb, 0x27697ea99240972ce, 0x22cc40146b4ece003, 0x210b4dfa73c6f82c4, 0x22ce35e02d45902ca, 0x329129cad9c9be2c2, 0x322a3a30dda2f72f9,
  0x302782f3f7601eff2, 0x227e888acb84f1051, 0x30087fc3f59fb0b1e, 0x323e4841ff8d42801, 0x26a735b8b35006007, 0x2b3449223fd37e9cf, 0x29d64ed0e021426bc, 0x23761c1435d35c9d4,
  0x2fe8791c0cdfaf00b, 0x20a802d1d6e57efd4, 0x30fe89689d4e5063e, 0x247b113c04606509a, 0x27e68acc1362e512e, 0x313f88d45d514d2dc, 0x227031fa0103fb173, 0x247a24109c80c0480,
  0x29da948a6fd39e05b, 0x238286ba6b93a89d6, 0x3065765bf5e016376, 0x31754534b70fccfe8, 0x28050fec5ce27f11a, 0x24df8260dfd1f8694, 0x23c69484c34001108, 0x24187f6436a0b06ed,
  0x2b1f1661a540b6806, 0x2b6735e26fd39e37c, 0x27461bb45ee5f3291, 0x305e7eec03dfe522a, 0x258d375c4460a3027, 0x2fee7f9bf51facfd8, 0x3099819426a1fd12d, 0x23b28b944b88f6227,
  0x30658abc56609a061, 0x270c1371850c7e804, 0x27d429a8a65fc465e, 0x264e3fe3f6e442325, 0x20083b83f54c78729, 0x27141900c8900e77c, 0x200082f8ca23a2696, 0x33890b19eae2490e4,
  0x2fd885dbfc9ff7349, 0x2b668dd1559ff0fd6, 0x2957210842a0dc7fa, 0x33258c71378fe7140, 0x319384e02e4ff3005, 0x23ce16482bc5960b0, 0x2b351281af4f128fe, 0x32cd1619fd24cd0f1,
  0x2ff3807c179fbafd4, 0x31d27f5403201cfee, 0x27573f20c68fab1f7, 0x309f8834b2a1b332f, 0x31111bf4668ff7088, 0x22cd401ac784fd051, 0x280547e826c588802, 0x26c93c1016d00c694,
  0x25ff030409073d17a, 0x28b71d9197ceac274, 0x2612739932d14a370, 0x32ce9c61990e5063e, 0x2fd531e8148c9e086, 0x286f1a68012258769, 0x203742f8d5509a31a, 0x221b01d085c070215,
  0x200510c80f8426014, 0x28ff085a558646808, 0x22c21671af016a924, 0x23768bdcbe6522539, 0x22c90578b2c160000, 0x30198043fe1facfd8, 0x305e7eec06e069009, 0x20ff4b083d601eff2,
  0x298209625f823a955, 0x31524dc19c12ce14b, 0x30669d149a171e432, 0x322c83c43662a70e5, 0x20c316282da20d204, 0x263e0544afc5991c6, 0x315d3ec44d04ea728, 0x23288e89a58e28809,
  0x27ab892439000105f, 0x2ff27fdcd26712163, 0x25567fc3f59fb10bb, 0x300580449996cd1ba, 0x2fdd80dc0d2013019, 0x2fea806403a01f05e, 0x318e26f1fce3ef1d2, 0x20b93fc8b0cfe9325,
  0x319384e1af4f130f1, 0x20b016482bd1fc3ce, 0x242108541b8ff42cb, 0x23204038c8d010957, 0x21254bf04712aa0fe, 0x29770a12608256951, 0x274121bae3c865152, 0x2692872c19a595268,
  0x322c83c427e2a6bb9, 0x20b684448113506b4, 0x263e3ed8b1c1862c5, 0x302795fc586269385, 0x25394051d720cf051, 0x305f0b1449c6fe10b, 0x2fe18743fb672534d, 0x30f281fc2edfe4747,
  0x27c44ab908659b266, 0x2809194843e280327, 0x33373a2c8697191df, 0x232929c202cfa863f, 0x252b3718444ad8000, 0x26e62979b94a5a6e4, 0x31a030714ccdce531, 0x25560001640700f22,
  0x2695453a035016328, 0x300b9d201800b6274, 0x248430044fdd96fd7, 0x205b13a1a5501c1fd, 0x263f7391994cd6060, 0x27627eabff211a6bc, 0x2fde00244b0ed2009, 0x33797ea3fa1facfd8,
  0x24810f991f43e3099, 0x30f0922c55c9061f4, 0x28cc39541ad14e80d, 0x220456e8df24c50ee, 0x22192c391f8016485, 0x202a10919f10de7cd, 0x24292c1109cb0287b, 0x233f2119378856583,
  0x280f0e91090014a8a, 0x2005109108884c65e, 0x234d7eabf7a196008, 0x221833e29fc69c86f, 0x24e7215878084a1dd, 0x2480467a040014429, 0x26be33381800b6274, 0x247d1032b7c70b08d,
  0x27cc242882c906209, 0x237f088937c652811, 0x26ce992c639fcf094, 0x2b031419a2c3689a3, 0x2b1b13f9a8c36121d, 0x2ff359b895e0e4fee, 0x300a7eeacec4c7043, 0x269d5d99b3d66a250,
  0x2bcb36625288ca73b, 0x30194b11184ea669c, 0x301b81a2608883009, 0x31477f2bfa52fc436, 0x30058043fe1facfd8, 0x271408ccea1fa8fe8, 0x215438d04c4e2c122, 0x309c8789b882ae6fa,
  0x240b4950fa924c3df, 0x28fe1e723c881c90a, 0x20b716182d52483d7, 0x22cb0750b141842c7, 0x338531f17c85920ee, 0x266605d1990163161, 0x2fde7eabff0cd40c6, 0x2ff10019da4012762,
  0x293006a40a6294ffe, 0x244c4c404f8e403f5, 0x29e03602fc4d2e779, 0x330b0309ce0d90198, 0x329034aa0384ea7a8, 0x23c43769db5fd9058, 0x284d18d18f41408fd, 0x21bc10980514ba31b,
  0x265e407909c37c423, 0x21483870ff523c0dd, 0x31638cfc8ac8a8976, 0x304d93f40ca1346b6, 0x28a696e1f2119e810, 0x31fb89fc46a2eb1b2, 0x2325409002e57b14e, 0x301991542506fe111,
  0x301b81a2608883009, 0x31477f2bfa52fc436, 0x2fdd821bfce0e4fee, 0x2fd47f43f59fb100a, 0x266408ac105fb2fe0, 0x211e00495e0c7c7d4, 0x2fd57fe19a825a666, 0x2ffe7f8800ced2fde,
  0x244c4c404ee295029, 0x29e03602fc4d2e779, 0x330b0309ce0d90198, 0x329034aa0384ea7a8, 0x21014aa9079fd9058, 0x2a5d18da13463463d, 0x21be21186f0426014, 0x29760a2997901e427,
  0x26b68b1c67e456454, 0x2810826c9fa06509a, 0x31b24534b70f908cf, 0x314e8fdc4fe235175, 0x2008002a04c0172bd, 0x32a9941c32cc7c66a, 0x21d4955456d51633e, 0x28143bc10ac3aa429,
  0x30cb004000d0de665, 0x2a8419521d0652fd5, 0x21c8212871d09e768, 0x281533f0868ee4427, 0x20b51640b189ac70c, 0x30f18b802e23b82c4, 0x2b2d1f7a4747dd008, 0x338526d89945960cd,
  0x242410a199d02c751, 0x30cb004000c424218, 0x2a8619921d8662fd5, 0x267e213873042e024, 0x26f80042b5d02f2e1, 0x22c21621214c7c66a, 0x237f0888ca40b68c7, 0x28137fe4df5fcf094,
  0x2ff87eb3f600051ad, 0x2fe926fa0461e33a8, 0x2fdd38a046628efe5, 0x26b61d2c01601100a, 0x221301b4648cbc225, 0x263b332a050432039, 0x329084e1a54eb80b3, 0x22c904a41612123bd,
  0x28fd1e21bb4edafec, 0x223a163827161a3c5, 0x297409a9c3102a4d7, 0x26bc5ee9a54eca445, 0x2ad41cd1ad03249cc, 0x234253e0d0ccb8218, 0x221501790943ac86c, 0x20b540c19e4cce816,
  0x20b88ee0b10df070e, 0x29091dec0221e3170, 0x20945978ff923e3fd, 0x2272165836e61c2c9, 0x27519c2936c4e84d7, 0x232913a2ba44de819, 0x238286bc2506f8111, 0x2fdd7ea3f59fb0fe7,
  0x30bb81fc17a01eff2, 0x300480ec046015027, 0x24df408c3c6750ff8, 0x271408cc51dfcafe9, 0x2fe8802c022086ff3, 0x207b8d94885162048, 0x259b8ba91ec9e08c6, 0x236088d0b14b382c3,
  0x221299847ee27e6a1, 0x2fef8b9c30657a481, 0x266b10a98fc3fb37d, 0x20fa7eac650ce021e, 0x2ad740bc095fe26f9, 0x2fdc810ca48d6e3a4, 0x311740c1c3c291201, 0x29241e923f87920b2,
  0x26e326f02cd0345f2, 0x2fe779102e0e2a71b, 0x23c95870f2a0110f1, 0x28f220624a87ca8fe, 0x311691dcca96683d3, 0x22c70768b141850fd, 0x20071669d449ae24b, 0x317005c137859a81b,
  0x275126d94549ae513, 0x2633216109000681c, 0x2a521af29786431ae, 0x21c521487108461c1, 0x281d005109c3d042b, 0x242c3351990010424, 0x312c40e46b8c66006, 0x2a8b19f2a1465a004,
  0x21ca21487248461c6, 0x281e005109c3a642b, 0x2ae91370b1238a2c6, 0x2111194937a2f005b, 0x2ff87f38595d9437f, 0x2fe98028b350373a8, 0x301938a046628efe5, 0x271a098a608883009,
  0x246539d9a757666cf, 0x31b640d1b882ae94a, 0x2fdd821bfce1e20b4, 0x27f57ea40221ff00a, 0x28ff0538b2800e4d3, 0x20ef48f036d2380cd, 0x24d72871354a1a8f3, 0x23fd3860fb961c3ce,
  0x24dc30dac0881c70e, 0x32b64bb05212e8135, 0x24453190a08c7c246, 0x2fd57fe1d9c8a8765, 0x2ff184faf74d2afde, 0x26b40c942213986bc, 0x2ad41cd2310733051, 0x221713681c606509a,
  0x205013918524fc481, 0x28d2037a3300bc8a5, 0x237c34a8da490870d, 0x221e33588563f6add, 0x2204948197844a670, 0x276d7f6416204a665, 0x263d11f2c3478a6ed, 0x2217271109103b260,
  0x24e010d93a44324e5, 0x226e163a07c00a215, 0x232926f02d44e89e1, 0x329129b0c986fe111, 0x30337ebc02e2f72f9, 0x300a7eec3c6750f23, 0x291c065bfba07eff2, 0x25a7487038923c0d9,
  0x270e1fe9c307dc273, 0x21484ba04d4dfc405, 0x2765222a5982a0976, 0x26953ab9170ece454, 0x29cc35e436613ebdd, 0x263e3f3c14620d088, 0x227213523150407ed, 0x226d038800235226e,
  0x2ac7138a0865ba072, 0x2ae931fb9c8c66ac1, 0x301735e1b080c005b, 0x205d7fe3f79fe2fd5, 0x247d27a23480dc8cc, 0x31fb56e8df0908676, 0x222c3380878cd6215, 0x2726812999440864e,
  0x2217271109103a213, 0x24e010d93a44324e5, 0x22c4161208800a215, 0x211119489d15d22c6, 0x2fe71c1435e12837c, 0x2fd47eb3f604de819, 0x303f82f403dfe4fdd, 0x301d808c02a04f0bb,
  0x2fe9802bfe2751004, 0x301938a046628efe5, 0x271a098a608883009, 0x246539d9a757666cf, 0x24df4089b882ae94a, 0x2fee87882d236c81a, 0x27f587fc10dfe7072, 0x290804a0b2103c4d3,
  0x20ee487038d1fe0a6, 0x24d72851354a128f3, 0x23ce37c0ef44e65a8, 0x2b022071bf880ab0e, 0x224626e186d2c00fa, 0x275120b25982a063e, 0x275722e18c85052b6, 0x31de88347fe1b31f8,
  0x30fe896ab006c3111, 0x32dd410cd288f6227, 0x28ce03122980a826c, 0x22088a72b7c70b13f, 0x2008212a08ce1c481, 0x21bd0000018c7a65e, 0x200318ca9f83baa5d, 0x2ae9161a09235a34e,
  0x30941be0444652274, 0x226f40cbf9c7050d7, 0x2ff27eebf51facfd8, 0x302785dc0fe0bd00f, 0x33a8802407602300a, 0x31477f2bfa600aff8, 0x2441804c064e28119, 0x2bb33679c68262982,
  0x21574a51194e7669d, 0x31b640d137d0226e2, 0x243680dc0d21e20b4, 0x2fe887f9c5824497e, 0x20a347e0269210091, 0x292b060a49c16a8ff, 0x25a513696511e60ec, 0x24d328109a8eea273,
  0x23ce3760f10df03bd, 0x2b3a1f52cd87beb0e, 0x205a8d6498960440e, 0x296007d120cbdc8cc, 0x332a26c8910e8a76d, 0x23a326a89749ae253, 0x275120b2b746f86b7, 0x31f89bf4a4a55b066,
  0x22463190a0a56d078, 0x31ff81099a84c263e, 0x2fdc7ef3f55ff9067, 0x2ff1332a03a6f31de, 0x247d0f8ab006c3201, 0x317323f87b0e1e148, 0x21f5338087965e3fe, 0x2823812997c4ec63c,
  0x232c00244b1038425, 0x221300f21bc69a875, 0x22c541299f0432021, 0x23260888ca49bc0b5, 0x2fd897785a2522536, 0x2ffb878cea1ff0fd6, 0x20e148f036207eff2, 0x22712d109ccb4c90e,
  0x214837f1014e1c3fd, 0x276722a25982a0976, 0x27e986cc27ceae45c, 0x232916209d104d0dd, 0x317b97ccea46f8111, 0x305e7eec03dfe4fe7, 0x2fd89d4409e17703f, 0x2fe57f4c015ff0fd6,
  0x300980c9c50233147, 0x26cf38d04c5304441, 0x294a2329cecd3abb3, 0x281a26fa044dc4157, 0x281b878c0201691b6, 0x27201faa4c0f102cd, 0x26973bc913131013e, 0x26c80cc2780d80bf1,
  0x30f28d04491fc100a, 0x300480ec045fa9266, 0x2824137a0655d039c, 0x28274110b1d03e2c3, 0x334d82f858a24e37c, 0x2fe085d8dde24111f, 0x31a07fc3f59fb1124, 0x2fd91939f124cd0f2,
  0x327593b4b35fcafe9, 0x26cf7ea4016011376, 0x300980c9cecd3abb3, 0x300c807403e0bcfdd, 0x314f405402a04efea, 0x24654c1110628e110, 0x231b2b2cba65cc94a, 0x33a81944a21025320,
  0x215738d04c4e28119, 0x281a878937d0226e2, 0x2788166a06c1691b6, 0x298809f1c807ea930, 0x28255f89a5cef244c, 0x26c80cc2780d802c5, 0x28288d99ce04e8826, 0x22ca26a13589b42c2,
  0x20b826f02d45882c6, 0x22cd40dbf9de4463e, 0x24d33fac0221ff0f1, 0x250b47f8298590007, 0x2246956ac3879c4d9, 0x305f0b1449c6fe829, 0x2e73963a09c2c934d, 0x2ff385b3fba2deff2,
  0x312f8a14571ff90d3, 0x284f3b44cb1fab34b, 0x30218cf433e19327a, 0x23253e2bf95fd2fdc, 0x2fd88923f8217703f, 0x32668794681ff0fd6, 0x3276966bf6464e7c4, 0x300580443fe6ed275,
  0x32e68a3844229e80a, 0x20b932a8c6cacb2e9, 0x30f11941a1e641201, 0x281138a0464e1e148, 0x282505a46d8c764df, 0x2b2f1ff247c7fa2c5, 0x24d51388b2c1b730e, 0x282826d89d09ae272,
  0x24d328123fc1462c2, 0x224626e186d61c3ce, 0x32914e72f7cb1e82a, 0x30d74d72f917ccbea, 0x22ed765bf5e016382, 0x26b61821afc5e26bd, 0x23294159c3cd862f7, 0x266431f1d9c6fc58e,
  0x31247f03f9c2cb3a9, 0x2ff87eb3f62176ff2, 0x3005804499a1e51a0, 0x2110374bf65fcafe9, 0x211990082e4cab147, 0x263b38785221e2714, 0x32cf48f8ff41691b6, 0x24de2aa8b2c1b730e,
  0x311691da3f879d18e, 0x2111416001c59a0a8, 0x253218e473465052e, 0x32e99730000a54530, 0x282d959159c636565, 0x33929a6c17c2c5127, 0x2fd92c8c96a1d0fed, 0x2ff380cc0fe176ff2,
  0x2fea8064039fdd034, 0x30f28d03fe1facfd8, 0x32cd93349da4eb376, 0x2e73963a09c64e7c4, 0x30d385b45be28515c, 0x2fd57fe44bc64a7c5, 0x327a4279da265934b, 0x2fdc810c67a19f0c9,
  0x282b2c7a0a86fe829, 0x22a15c6477d012329, 0x242108541b905852f, 0x282e3a2c502434957, 0x231c0018c9865010b, 0x232410c08516ce008, 0x316f7f9424209637d, 0x30cf869bfce16cfee,
  0x2fd97f03f7204319e, 0x30a78a0408d2ae421, 0x26874bf191e4010d2, 0x295507fa5841ea322, 0x30669534549370670, 0x282f0b3c1e0c7a7bb, 0x2b67004000c64c328, 0x21651be8c90430214,
  0x2fe57f4bf65fc122a, 0x282e9bb49d64ed2cd, 0x32e9973451c22114f, 0x2830343cc80636565, 0x313e35b1a50d4d206, 0x23ae4528db118e3a6, 0x226f03d89b40f48b7, 0x208313581304e607d,
  0x26a635e89d10632dd, 0x2fd4830bb28d6c694, 0x247b2f38175061012, 0x25e923e97a09025ea, 0x30a53b28184bd847f, 0x301732f1ad84ea832, 0x28331d5231c0fd255, 0x227635b09d0d28061,
  0x236f4630eaa547061, 0x27b287843560d68a4, 0x248635b018118e834, 0x30241d34184c7c05e, 0x2ad71d2aad86e405a, 0x21fb24087e88f61f7, 0x247d11092143f8483, 0x317841a802c8fe222,
  0x2fe883098f9d946b6, 0x207a463a0d2024fd4, 0x28a73b309bc0f626d, 0x23a702e42946e3262, 0x247d110aad86ecad7, 0x21fa24188908fe222, 0x283600592143f8481, 0x266410c0c98652536,
  0x30907f38594d2e37d, 0x2ff385b3fba2deff2, 0x332c7eacd2dff90d3, 0x30cf864c9e909e768, 0x31247f03f7204319e, 0x26e98d03fe21630bb, 0x2fe93878522402110, 0x201f38a046628efe5,
  0x32b97ea4016010215, 0x20b932abf64b1e2e2, 0x31b631d9378aab0f1, 0x26b713c2cbc7fc0b4, 0x32a303020d44ea832, 0x307434a20cd18c3aa, 0x227230a2c3048106b, 0x276d4588128dd83c5,
  0x22388331a806ce745, 0x314137c0efa0f0b18, 0x24163249eed2c00fa, 0x26a08fc26e42ba751, 0x22183778c98652837, 0x28368259a5c6fa664, 0x221819320e0dd0536, 0x216534b8df4cc8324,
  0x2ff27fe424000105f, 0x2fd59a5c2d9fdd16f, 0x30c993d213ced132c, 0x2ff8858c2ee248fe0, 0x282f10a807e1e51a0, 0x21620b420e506e328, 0x300e8063fa800105f, 0x2fe97eebf81fe4ffb,
  0x30bb81fc03dfe6fee, 0x282d7f2c17a248fd9, 0x315c848487e572696, 0x27c5869c2da2df142, 0x30b17eabff225e325, 0x27688d04cb1ff134b, 0x30cf864c9ea1e484f, 0x232641c3f7204319e,
  0x28320881dbcd6e76c, 0x317841d20d6732275, 0x26bd73908600066b6, 0x2fde7f8bf560c2eca, 0x2fd47f440960fcffe, 0x205b3b298f906b012, 0x301452f0c8509c320, 0x21c110d8074426019,
  0x242b0e290a4388423, 0x267c4638e995ae3a7, 0x247d110885cee686e, 0x207a24188908fe222, 0x28a73b309bc0f626d, 0x2ab61bb49884286f5, 0x200a24087e884a4e0, 0x222653f077a2e6426] : List Nat).map (expandReplayWord 5)

def c_S1_2 : List Nat := ([
  0x26b613a20ec69865f, 0x2eca35eb9c8430003, 0x32a303020e9fa9061, 0x200335b20f267c382, 0x2eca35ecd51ce4218, 0x247d27e89d1077061, 0x24842aec9548fe4fe, 0x238a31f9874cbc832,
  0x2667033234c7308cf, 0x264a93519e4cd6070, 0x285a021432c00666a, 0x21e65358d68850678, 0x30cb00198f8ccd136, 0x2333211937d0ec023, 0x30850e690a0ceea87, 0x24ea21293a6196008,
  0x20b226fa100cfc427, 0x271535b9c38c7c2ce, 0x330f7f39a5c16c2d0, 0x23fe26e891965c278, 0x23d947f8f44171117, 0x28413af0b34ac6925, 0x266410c000ce1c275, 0x2eca1939af66a86a3,
  0x2f223ab14e4216715, 0x2fd57edcbf1fce697, 0x302583f3ff9fbcff1, 0x30058041ad9079085, 0x325523f93f88fa4fd, 0x267231f987490855d, 0x28d31cc233c7142cf, 0x206605998ed1663b7,
  0x264b04619ac0e0667, 0x20858dcc46626d26a, 0x29660a79a987628b7, 0x284037f8b396ee457, 0x22c52d58b0cb544df, 0x25ae16496b458e5ac, 0x281b487839670a2cb, 75555000] : List Nat).map (expandReplayWord 5)

def c_S1 : List Nat := c_S1_0 ++ c_S1_1 ++ c_S1_2

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem seg1 : ∀ a, EntriesSat a c_B1 → EntriesSat a c_B2 :=
  checkSeg_sound c_B1 12 c_S1 c_B2 (by decide +kernel)

def c_S2_0 : List Nat := ([
  0x227635e89d00c2842, 0x284399f0e0a547061, 0x26bf90322984e447f, 0x22077ea41d20d7017, 0x28ce1c409c49eaadf, 0x248224221100c30ee, 0x335413a4ae114c480, 0x2fe893141d20d7017,
  0x200b23fa10e514fd4, 0x227127a2b8c42047c, 0x2845035c3b91a4396, 0x221800189d25708a6, 0x2eca9aa1a8cd16e72, 0x2ffe7ef3fc5fab061, 0x30747ea421604b07e, 0x24810fd2ad86ed06b,
  0x21fc24221109061fb, 0x2a5e190a13864063e, 0x21c52148710426019, 0x22173b9a1b8cf842b, 0x204143d80ac4286f5, 0x266b19d210c08885b, 0x22143198d74c96359, 0x2aab1192b0c45cae3,
  0x23b84590ed51a4396, 0x227304509ac0d689a, 0x2272466a11a5ba08f, 0x32a500046a44d4270, 0x2484136a11c00d378, 0x30173519a2c0bb207, 0x289b046a2cc110fe8, 0x23b85610ed48f64ee,
  0x2481118120c45aaaa, 0x266410c000d09000b, 0x232735ecd50d4668b, 0x275629c842ce2aeca, 0x32fc7f39a5de44766, 0x26b641e4049fa8fdb, 0x22c85c3913d2ec147, 0x206142109d508270f,
  0x28a6422817214a765, 0x28cd42349e25c5277, 0x220023e87fd5b837f, 0x226d423921440647f, 0x262945201384dc006, 0x205d137a1246d8695, 0x204e80b9af4d16664, 0x26941b623340b88a4,
  0x220324218a55b837f, 0x31a913709b119884a, 0x205e13881767a4000, 0x2484453212c00c273, 0x30617654d504e92b8, 0x21fb24087e956c376, 0x226e56ea131088483, 0x26a334599904e92b8,
  0x21ff7ea4185d95354, 0x248510191fc40047d, 0x284b46621284da847, 0x284693c4b8a4ee8a6, 0x247a24009b090884d, 0x2eca9aa09d257026e, 0x328a453212dfa9061, 0x28cd453a138c29398,
  0x327897149dc0011a9, 0x200210a002109e846, 0x2fdb97e0000cc8218, 0x28751964216052fd5, 0x21c9109807950a32d, 0x221600290ac394429, 0x26f838713790a0773, 0x2f2238a9990e4063f,
  0x22cf3f1c016010fe7, 0x276105998ec59a7df, 0x23d947f8f44171117, 0x20b41672144ebc925, 0x20b61681c54cc84dc, 0x23d105c46d8c76fe7, 0x22cd2b1a4947b28ff, 0x26977910b3d0a475e,
  0x28fe05582e0cd0fe7, 0x268b33202e50a63d1, 0x2eca1939af66a86a3, 0x275629c842ce2a71b, 0x32fc7f39a5de44766, 0x3008167a149fbcfdb, 0x23ec4928f651fe3d1, 0x263f0548b30ebc92b,
  0x31ad40999ac18f25e, 0x28740108861090002, 0x24e621293948464e4, 0x2a8519590a49ce427, 0x266431f41703952e5, 0x201c7ef3f6e5f8000, 0x242327221d004284f, 0x327a213939884a4e5,
  0x30c9214939c00a32c, 0x28550e52a146572e5, 0x221c10c1990c7c008, 0x265f3890000004006, 0x20374378d3675b029, 0x22183320008c7c856, 0x200842a800000c21c, 0x221a38d4b80cbe77c,
  0x268b33218f90ae01d, 0x2eca1939af66a86a3, 0x27663ab14e4216715, 0x2fdb97e3f9cd2ef22, 0x2856001a1220b8fd5, 0x2eca35e81700c0858, 0x28598529d96025061, 0x306113b1af4c7e061,
  0x285a02c89d10852a3, 0x26bd9aa1a8cd16664, 0x210b38a9c6dd94327, 0x2f223b31d58ef0539, 0x2fd4167a149fce697, 0x285305998ee00b008, 0x285931f215e1380b9, 0x284902e21604eb1b3,
  0x28cc1bfab7509826f, 0x213d3640e791b065b, 0x272115fae64890988, 0x20ce5a08fd92623f5, 0x226f9cbcaba6622c3, 0x2720166a16d0364df, 0x2fe77911994c7e6c9, 0x27df47f02a62c3005,
  0x23d17ef3f55ff84de, 0x27627f8ad004de0b9, 0x314a05a8fd9ffc009, 0x285c1fa24c01a918f, 0x271b3649c812620b8, 0x23f57f3bc88dc6715, 0x24de40d463e00a0b5, 0x26c942e89bd6823f4,
  0x271b1670c9ccca63f, 0x277829c842cdc6715, 0x298809ec021fcef22, 0x285b3908afd732448, 0x20b842e24c0f102cd, 0x275e4928f651fe3d1, 0x317a80b8174d9085e, 0x266538702e50be39e,
  0x274716814e42166bd, 0x240048f996800076d, 0x294b38dbb2864e860, 0x210b371a5fd306963, 0x2f223b31d58ef0539, 0x28527f39db4d2e747, 0x22a85c610a5fa82cf, 0x300580425f0850714,
  0x26c20979af8241321, 0x285a3450558d44153, 0x285813ac6ccec6664, 0x298809e9b210bc05c, 0x28355cc9120c7e85d, 0x29760a39c8457e6b6, 0x285f3878b2170e44f, 0x22c306724c50b80b9,
  0x28ff0544e5e55d331, 0x28400598f249bc81b, 0x266531f9c80d92861, 0x2f223719c54e362ce, 0x2788166a16e010fe7, 0x28ff1e882e10b8930, 0x20b94311d7924a3d9, 0x2fe71681c5459c4dc,
  0x25634928f651fe3d1, 0x237e1c0218cebc2cd, 0x27af000417c2d2697, 0x31c29429db0d1ebe4, 0x29a236842e231710e, 0x338a4df9b253746cd, 0x29da35ca734d7b132, 0x266d3a318793ac6b1,
  0x2591378163cdde382, 0x21863a88589e465e3, 0x27650ca9dc832076e, 0x21b33ab86b8ece1a8, 0x21112bf1ce836e752, 0x263d8d0402200b239, 0x33368270c8cc7c321, 0x24285c610a52ac41f,
  0x297e2181b88ed497c, 0x245d5c910f130443b, 0x231b082a5288c4962, 0x22b49904f2ce282a8, 0x2fe87ea404a78e71a, 0x30db193a18059e852, 0x263e085199022b041, 0x27627f8bf79faaffc,
  0x213b8bcc529ffc009, 0x272115fae64890988, 0x205d1cfc5e8d92861, 0x26bd3b1818214a39d, 0x226e26f1554a6e2a6, 0x24dd136acd44a0b41, 0x309c05ca1881663d3, 0x333116183392623f5,
  0x22cd432035272f2ae, 0x24da7f385a4d2e381, 0x30058040b3d0a4f23, 0x257d38a05f93a86ad, 0x338a37685ae50a0b9, 0x27210cdc4c8e1e1a7, 0x2fd48589379037161, 0x23c947f82a0c7e764,
  0x23f684e1add0800b3, 0x2b0d1e2a47c7fab41, 0x224032f8374d9226f, 0x22754190180dee695, 0x216934b8e050ca833, 0x26b98992688da0fe7, 0x2f2326d2750d5a9da, 0x217e05c95f4e4219b,
  0x26e20da9c6831c714, 0x2864167a14a011005, 0x20b51faa4c0f102cd, 0x205f1d0463cd9285c, 0x2fd64920f491fc3c9, 0x21698b29d90c7c5f2, 0x26974339c16106000, 0x28658b280020be169,
  0x272005c21a10c6381, 0x26962c714d864c671, 0x2ff87eb3f61fce37e, 0x24de2aac3c600b008, 0x29311fac27264b18e, 0x33979574cc45860ce, 0x305f0b48e010d20d4, 0x2fd67ec1a5d0ce000,
  0x30b87ea3fa2010ff8, 0x268f5f21ebe397165, 0x318b887470a50a76c, 0x26b94e69af626538a, 0x274630f2758d629da, 0x26f02c79bbc70466d, 0x276e0c31d442c4591, 0x21a83b28654ee4190,
  0x31a091c8444afc767, 0x304e19198f864263d, 0x24294ab107e1e5336, 0x297e21825f0850b8c, 0x243c4c110ed71c431, 0x210c18d84164ccb92, 0x33209e59c50550327, 0x30db38d0ad0e2c2ad,
  0x263e085199022b041, 0x2ffc33504b4ccc11e, 0x27690049d89fbcfd5, 0x30298a53ff9fe2003, 0x22bf5cc912131013b, 0x28ff1e882e10d0721, 0x23ec4938f8524a3d9, 0x275e90924c07f092b,
  0x20613391b201aa2ce, 0x20c935f82f4d7a0b4, 0x280e98589d4f506c3, 0x26ec1e3a3f4142695, 0x21014aa90656c8293, 0x2a5d18da13463463d, 0x21be21186f0426014, 0x29760a2997901e427,
  0x24003878b2170e44f, 0x303284d1ad81bc91e, 0x27c8467a04209b27e, 0x311a8bac6c914d2dc, 0x200b95ec53a3f713f, 0x271538d9b8c16686a, 0x2ff87eb3f61fcf0a1, 0x224826f206961c3ca,
  0x26ad88700020bf184, 0x338a8992768d729d4, 0x2fd834ba19d3446d0, 0x28698044015ff0fd6, 0x270f0d39c84336380, 0x217e05c95f4df2161, 0x26e20da9c6831c714, 0x31b643543c4c7e764,
  0x22c306724c47ea0b4, 0x33979574cc458a0cf, 0x318e47f82a09bc818, 0x253829a0c950d83ce, 0x317019402d49be2cd, 0x26d9868437ca566d6, 0x25372df94ccdb4531, 0x326b29c0c9d0da689,
  0x242685f0440c78000, 0x20b526f8b34a7086e, 0x2ff87eb3f6211b304, 0x25bb19096f06365b9, 0x23232de8c74b7431f, 0x25352df436c64e86d, 0x32931c094e50de86c, 0x2fec8034686308fe7,
  0x21751949db60c6ffa, 0x317d3d59d1dfc31a2, 0x22a88791c5617f138, 0x21108a790a64ccb8d, 0x26f319395ad2fa42f, 0x23283b68c98222870, 0x304481abf7200f09d, 0x242f7f7c001fd9006,
  0x295520f465240297d, 0x28713808c90c732c1, 0x31f190392108f42cc, 0x31af93e09d09bc05d, 0x27a47ea3fa202f1d6, 0x32b78d643ba590271, 0x312e826ab18761222, 0x305f8508e050e400b,
  0x30f1791c0cdfaf00b, 0x302f8d0c611fa9005, 0x304481abf7200eff9, 0x2ffa7f7c001fd9006, 0x3063848a6b82eb015, 0x27ab7ec8ca4edb102, 0x334838ac2fe27117d, 0x2539437ce9459674d,
  0x210a83721c064e86d, 0x30424be10a1718429, 0x321880f40de0e1023, 0x2324320421a0eb0f4, 0x31002978a84a5a2a0, 0x30cc84547d61372eb, 0x2536344cbc64b3041, 0x26c815e9ad858afd5,
  0x22a694a4c14d40288, 0x22753d44411fe26bc, 0x3014812937cf13059, 0x3074843c328c7c770, 0x32628a741aa0d906b, 0x25374399f7c598871, 0x305f8848b349be0b5, 0x20a847f0f3a31c000,
  0x31847fc3f59fb063e, 0x23293743f7200f1a1, 0x259040614e671e29b, 0x25bc18d96e4e8c86e, 0x231d2dd0c7cb76321, 0x22e419296fc6465bd, 0x27609c5842c840bbe, 0x24544bb051e4ce6b6,
  0x30a126f9adcb22874, 0x2fd81c0a1c800105f, 0x31a18c24015ff0fd6, 0x3089853405611effa, 0x2bbe1723faa01900e, 0x30278ef4d5e453258, 0x29d40becd1e0b3067, 0x287517743dce28789,
  0x200094994d8e8e327, 0x28768a7907e48d0be, 0x305f8508b34d6ebbf, 0x2872791c0cdfaf00b, 0x259143a1379036381, 0x309c992c63a00b1a0, 0x20a847f0f38a6e873, 0x2ffc7f8bf562c263e,
  0x302f8d0c611fa8fe8, 0x304481abf7200eff9, 0x3015847bfe9fd9006, 0x2fea806403a1130a6, 0x3357914c960e8c68d, 0x26ec2fbc19e04f1de, 0x217d9a38ca4edb059, 0x30b387b9c50f129d4,
  0x33373b58c9d0eafe5, 0x302308541b884e956, 0x266534141d61e901e, 0x3104866496611509b, 0x301492089d4f51025, 0x2875196421e195029, 0x314e83541b20d7074, 0x2ab53dfc988432021,
  0x226b2c222906dd3ad, 0x232608821dcf650f0, 0x276731f94e56ce746, 0x333682748a8ea2745, 0x242180f41b60470ac, 0x307f8a2c34a14e957, 0x274619321e0d0f2a7, 0x276731f9c3ca72b67,
  0x32769151d44e8a779, 0x320108821de6ed275, 0x2565960a55483d194, 0x231d0a04b9a5d231b, 0x2701194852063e141, 0x30a11669add0f3288, 0x2fd81c0a1c800105f, 0x300526f206dff0fd6,
  0x2537439c27264b18e, 0x316131f02a11fc3ce, 0x30078d0c611fa8fd5, 0x2fec803411206afdc, 0x30157f7c00211effa, 0x300c807400a1130a6, 0x270e1ff2cb84f0fea, 0x28768794680b22874,
  0x29579bba1e0e8efe1, 0x2329087c918d40669, 0x309280f1db0f5704e, 0x332185445792f8428, 0x33271be45742fb059, 0x3085890c50625f2e3, 0x27579d6c41000672b, 0x298209819a8eee6c2,
  0x23e94ed0631674264, 0x243d804c76a23871a, 0x200082fc28459a87a, 0x2ff87eb3f60702872, 0x2fdc803c686309005, 0x2ffa7f6401a089035, 0x30a680abfbe00108f, 0x2fea806403a005089,
  0x309c992c6389bc81b, 0x287331f02a11fc3ce, 0x2bbf3b01add0f2537, 0x321f8923f646fe1a4, 0x291e06ec3ca2431a0, 0x324619321e0e1c3fd, 0x232743d913609d37a, 0x2fd7805c17e212bbe,
  0x30f28d04491e47033, 0x31847ea3fa1fb3266, 0x304481abf7200f1a1, 0x3000847bfe9fd9006, 0x3054844c29a02afef, 0x2fea806403a12d002, 0x210f9231a80cd30be, 0x30233b61eae09c329,
  0x30924be10a21e901e, 0x30a8990c9762bd14b, 0x2e73963c5742fb059, 0x21968a098f82e1208, 0x2fd5971ce82242670, 0x312f920c4104ea7a8, 0x30878654eb6029327, 0x314e83541b20d7074,
  0x226b2c22ad4f7f262, 0x287c3d943c114836e, 0x200082fc42577c110, 0x2ff87eb3f6064e87b, 0x31847ecc3ca341124, 0x2fdc803bfe605f1a1, 0x30547f7c001fd9006, 0x33368273faa02affa,
  0x306d81198fd0ef0ac, 0x2fe23b61eae0eb01e, 0x307f8a2c34a14eff4, 0x2fd5854436dfb7092, 0x237f3ec433211509b, 0x30a15df21f4ee1327, 0x3146819bf5e01705f, 0x2788166a1ea1e22d1,
  0x300587f8e050e4930, 0x30357ee401e343184, 0x308f7fd3fb200d044, 0x30898534055fdf000, 0x2fea806403a12d002, 0x32759bb43ca341124, 0x211043e0c9d0f7276, 0x32c14aa907a329201,
  0x21409734ba4636565, 0x32883808c7c28231d, 0x31171fa9c8427c328, 0x2b411fa2c387940b2, 0x332a26c89109a6241, 0x32b626e17e09be248, 0x2ffc33889b4c7c246, 0x2ff11be8659fbcfd5,
  0x3051833ca1e04effe, 0x275c38a98eccca762, 0x29d40bea5f42326bc, 0x287e34843dced842e, 0x2fe79ac1db064c111, 0x30357ee401e343184, 0x2fef8003fb200d044, 0x241e8ca48052ae427,
  0x2329087c51e582955, 0x232643f990464a701, 0x31a18c200020bf0a1, 0x30151c0a1ca11effa, 0x2fea844c03201d0a6, 0x3027914c96177c87d, 0x30518014d5dfacfd8, 0x217d9a3c1660cf1de,
  0x311182a1db5fdb26c, 0x30077ea3fa0e8c68d, 0x2fec803411206afdc, 0x210a83721f9fdf000, 0x30234ab107d6cc420, 0x30f480f40de0db070, 0x231b082c9da4eb376, 0x31cf8d84f28642108,
  0x309b86dc9ee0ff101, 0x27a888218f8215259, 0x3074843c32a028275, 0x32628a741aa0d906b, 0x30f04520db956a7bf, 0x322295bc6b04d47b2, 0x200b897413558c3b0, 0x3184000417e142880,
  0x2fef800423dff51a1, 0x2fea806403a113015, 0x268d5df21f4702872, 0x287f8ef48a64b0746, 0x253643aa5801f2326, 0x328d0882204dc5248, 0x320382742f800105f, 0x30e41c0a1bce8e41f,
  0x200082fca3510487b, 0x2ffa7ee401e343184, 0x3002844c29a02b08f, 0x288185f3faa01900e, 0x30e09009d1884c110, 0x237f0d24960d6e147, 0x21114419a224530bb, 0x2880193a209fcf293,
  0x23292bd46863080b8, 0x287e3a31eaceda870, 0x253432f98f4e8e884, 0x2fe70b19a5817210b, 0x3000880c0ddfd9006, 0x30078d847d60e0fef, 0x30358804bae084fdc, 0x30e07fd3f62431044,
  0x30bb93349616cc420, 0x2667983c210a70689, 0x31a18c23f9e526885, 0x30357ee401dff302f, 0x2fef8003fb200d044, 0x28807fc3f59fb1096, 0x306e4418c9d1040b8, 0x306d838408e08410a,
  0x310083ac3d203d037, 0x31f58d8434a14f2eb, 0x327b83fc40628b1cf, 0x308a84dcbc60830db, 0x30257f8bf56199259, 0x2747442255a682770, 0x238043e2d9c8430e4, 0x25c616719d620b342,
  0x2885000417d35c886, 0x308f7fd4686308696, 0x300c807422614d015, 0x268895cc8a6176fea, 0x200082f94e4220887, 0x31a18c249d64ed0f2, 0x28853a3bf86344886, 0x2fdc803bfe605e696,
  0x30007f6401a089035, 0x307099b42b209cfef, 0x31b083ac3d203d037, 0x22c24982220ee3101, 0x33310000b4059c671, 0x2931444835272f2ae, 0x20b627002e0e4063e, 0x20b288b8fd5fce6c9,
  0x22415a08fd161c3ca, 0x224699513644884d3, 0x288a2fc137c4de4dd, 0x24e08a89c80cbe63e, 0x2fe27f39b2416c2d0, 0x30307f8bf79faafdb, 0x20ce498a226294ffe, 0x20d49cbcaba6622c3,
  0x20b35878b08ce288b, 0x26c9168138059c720, 0x2930444134c482000, 0x226926a89a16823f4, 0x24dd136937c4de4d7, 0x22ca33824c511861b, 0x265f059c7b09b51c5, 0x22d02700b38e1c720,
  0x23f4166834c0006c9, 0x24dc2fc137c4deb41, 0x32cf48f8ff165c276, 0x272032fa23400f30e, 0x26b77914544e1c6f8, 0x300580443fdfce6c9, 0x20b288b9d84c7c88a, 0x224147f0f2561c3ca,
  0x323b99513644884d3, 0x288c338a22e1fb116, 0x20dd26f206e72e931, 0x288e1fe2cb84f091e, 0x20b837c19780122cd, 0x203999c3f9cd42f22, 0x30057eabf6e59c219, 0x23be58c08e09bc81b,
  0x23bc47f0f24165117, 0x264904b98f8150909, 0x271a42c0c58cca762, 0x265e004a23c02621a, 0x2f228a89bb0df0720, 0x2fdb9673f9cd926a1, 0x3338802c0221fefd5, 0x2788166a238432039,
  0x263e44482d47ea930, 0x2b0e1e51994ec518f, 0x271a5a08fd11fc3c9, 0x24d9122134c48221a, 0x226f87ec45a47732a, 0x284d00c21640264df, 0x231e3240c589b85f8, 0x2b0c11f2c6046c63c,
  0x209247e8f0d2123bc, 0x20b344847181382c5, 0x22d02700b38e40671, 0x23c95870f29fce6c9, 0x28910518b091168fe, 0x3184000417c70037c, 0x259192d468910d1a1, 0x2fdc8039a5910afd9,
  0x2ffa7f6401a089035, 0x30a680abfbe00108f, 0x2fea806403a005089, 0x3051841c09e3bd357, 0x285287fc02200aff8, 0x32759bb43ca3402cf, 0x21104438c9ced9276, 0x32c14aa907a329201,
  0x21409734ba4636565, 0x32883808c7c28231d, 0x276d3878522750328, 0x272109f1be41f46ed, 0x2fd57edcb38cbe88d, 0x32c0447bff9fe2fde, 0x23f505a46d9120670, 0x32ae9988b0c19c931,
  0x272016122481a9397, 0x3184000417c7000b8, 0x31211be22460051a1, 0x325a8d12219fb9007, 0x31a07fc42c6120591, 0x23250a2c804220887, 0x30f218e850063e141, 0x3376974c9d65cd276,
  0x31417fd3ff0636565, 0x219684b4906741054, 0x3029812bfc5faa670, 0x30ff167a148d2c885, 0x2fd48bcbfa200b008, 0x30357ec98f82e1012, 0x2fef8003fb200d044, 0x20b288b8fd5260888,
  0x23f447f0f2561c3ca, 0x24d31209b25120b41, 0x30fd88b4ca89b2244, 0x205d42f45e89ba26d, 0x20608528e749bc5f8, 0x26bd42cca8c64e579, 0x306b1941a1ce1e878, 0x23d359a89404ea059,
  0x317d21725f4232715, 0x33ad897cb8d3ab138, 0x23343351ddd0ec023, 0x29d60c0a768318666, 0x244180dc0262f911c, 0x271a098a5f886c982, 0x23da4950f94e2c122, 0x22c50612cd87b6926,
  0x338535f095c58e0b7, 0x27c848f037519e38a, 0x26b61d52cbc7f88c7, 0x238005c1c81126278, 0x3174963a24400105f, 0x22c244902de24d033, 0x23c949803391fe0a3, 0x272144a445c7ea0b3,
  0x33c81910c7063c324, 0x2b9815fc360222988, 0x256b9524e2c65213e, 0x305f1c0225457a536, 0x31a24434686308000, 0x2696442bf64b2325a, 0x300082240d5fb9007, 0x2e73963a246004fef,
  0x31a07fc404a163121, 0x32759bb044110f0f2, 0x2565960c652403276, 0x231d0a04b9a5d231b, 0x2894192851463e141, 0x23292bd02e1126721, 0x20f99521adced938b, 0x2665135990a7326a1,
  0x276d364197c222896, 0x205f1d000021f0328, 0x32017f7c001fb9007, 0x26a107c8c990e1194, 0x226b3214e64d6e147, 0x200082f844112e665, 0x2ffa7f6401a343184, 0x23293b6c18c700895,
  0x28853a3bf86344886, 0x2fdc803bfe605e696, 0x304e7f7c002089035, 0x301e81bc1c20850ac, 0x31f58d84bae0eb0f4, 0x21113642260ee3101, 0x287000043e065076d, 0x32017ee401e732326,
  0x241e7f64018d6e147, 0x2fef8001a54206955, 0x2fd71d01a841f3194, 0x285e8bd3fa04eeff6, 0x2832967197d12c05d, 0x2fdb80218f906a275, 0x2fd55748e7514c371, 0x24842f3233509cfde,
  0x32877ff3fc4ce265c, 0x221a3b9213c651338, 0x231642680610b2013, 0x2ac00f818f063c648, 0x236b4588d895681f6, 0x226f02709b408e8a5, 0x200082f85a113284a, 0x2fec81ac019ff51a1,
  0x31a24431a5910b044, 0x30631c02254e8efe1, 0x28973b61eac65276d, 0x289819321c2582110, 0x31847f3c2f027a6c8, 0x315f0889d19136899, 0x21113b6227084d047, 0x211144e90ae28f15f,
  0x289b8af85a06506c9, 0x317e0b29aa177d139, 0x28708221db1139035, 0x232744f04f6582326, 0x216836484402c69d4, 0x30a680ac23dff4fe7, 0x2fea806403a005089, 0x30f2901bb2c9a70bc,
  0x30bb92c2efa272423, 0x26970b9c09e3bd229, 0x278282cc02a0a3067, 0x26c90b1a75135c89f, 0x3015847bfe9fce168, 0x300c807400a1130a6, 0x30278ef48a6176fea, 0x30518339a5c2e7083,
  0x24844501e0a0b300a, 0x200802ec7c640e47a, 0x253719299904e8218, 0x31d68d79adc9bc2cc, 0x27a47ea457ceaeeca, 0x2fd5820c3ba590271, 0x267c353a1c50de7cd, 0x33948dcaddc598212,
  0x25374c4a5f114214c, 0x31d68d7cf449bc2cc, 0x2757193255863c696, 0x2fd67ec457c6506c9, 0x2fd47f409c4f492c8, 0x3259739c5fce8b060, 0x2fde7eabff21c711d, 0x30567f8c1704ea7a8,
  0x30ca842c05204b068, 0x306a83641ae0e9087, 0x2484450488a359262, 0x27729214648cbc225, 0x315b9bdc72a48684e, 0x235453787965cb171, 0x31963539e965f464f, 0x200831f21bd1442cc,
  0x32068f8c81c8f4e72, 0x253713809c92fa65f, 0x23818a8c6bcd6e2cc, 0x231c29c09d890cf22, 0x20009139d5c64c31e, 0x30bc7fe3f55fbd085, 0x20028d68c8d09c772, 0x21159bdc908cca814,
  0x31718adc72a486325, 0x264f1aa29bc3cb2e5, 0x33945bb8b30d4e7a5, 0x297e323ce68636149, 0x212b4c19928640687, 0x22cc4bea59c6488a3, 0x25387910e062a31af, 0x20009138c9863c31c,
  0x297e3238c6c29339a, 0x212b4c19928640687, 0x22cc335999c64a8a4, 0x21637910e063ad1af, 0x3015839c00a01115f, 0x2ffa8cec41612d091, 0x211f4c104ba00b063, 0x276e2199dc887c97e,
  0x30b99d84e7275f344, 0x28a53240b10e99064, 0x320723d39c801063e, 0x25374be997e40d1f1, 0x238138a0b38d6e4de, 0x232618f0c70a70eca, 0x200091384402c6164, 0x3015802bfe1ff8fde,
  0x30081659d3674b091, 0x319d882c25a0e7002, 0x27a49640b35037348, 0x30637fd136cf22271, 0x30bc7fcc0bdfa8fe8, 0x203810a80dd0de8a2, 0x328300244b0694217, 0x315b53f0d3ccd4813,
  0x2666335472a487171, 0x2664196aa103952e5, 0x28a30599d3c64a8a4, 0x329490cc65a138967, 0x278f24221c49ba24f, 0x2b3a12f2b8842a4d6, 0x22b338d0fa4d84395, 0x277221fa76831eb92,
  0x247a31fa298d2911c, 0x25374bec81956d1f1, 0x32479acc6bcd6e4de, 0x23264ab0c78a70eca, 0x306c835000244e757, 0x30bc8300b35036ff8, 0x28714b3a28e29d2a7, 0x2e724538b3232c6a7,
  0x32068f8c81c8f463e, 0x26b726f14dd2fa65f, 0x25387650e04e282ce, 0x21630b20c9863c31c, 0x200989ac7ce44e110, 0x26ef23d18f91508a5, 0x297d32fc81a3e3207, 0x27141671adc9bc537,
  0x231e18e14e1d94381, 0x31c9088058c2c8326, 0x28a9259bf89ce48a7, 0x33d126f14dd2fa65f, 0x253834b0e04e282ce, 0x21630b20c992ac31e, 0x30337ebc02e44e110, 0x33a5848c05416f126,
  0x3073801402059674d, 0x2fd49a4467620b096, 0x30658823fe605f060, 0x306b83a421e195014, 0x263f453498a0d506c, 0x227232f09d11548a8, 0x31d68d7cf44598537, 0x2fd88af858cd2c381,
  0x30738014021ff0fd6, 0x319d882c25a123015, 0x2fd47f440160c6ffa, 0x3074843c32a029056, 0x31ac93141aa0d906b, 0x2b8e1564888d7c71e, 0x323a3b710d228704d, 0x23959d82b884273af,
  0x26485c90ace0c86c2, 0x271a3a61dc887e2c5, 0x28ab35b276831f344, 0x33d116614dc4e465e, 0x216334b0e045851af, 0x2ff87eb3f622be6c9, 0x2fdb9674a3a20b096, 0x28aa7ff3fc5fbcfd5,
  0x338c3389ea24aa274, 0x238138a4f45158683, 0x295618f14e0d2c37e, 0x26c9088058c2c8326, 0x2f23819bf5e017227] : List Nat).map (expandReplayWord 5)

def c_S2_1 : List Nat := ([
  0x274d9d2c24602b005, 0x3096839c00a0102cb, 0x324a9a4467651d105, 0x334785e3fe605f060, 0x33b1166a06c9be783, 0x297d45499791572c8, 0x30414c4a284648745, 0x2fd57fe19c427711d,
  0x26837ff3fc6060fde, 0x252e29c1af12f88ad, 0x276d1930c7863852c, 0x2b8c216c57c650110, 0x26d629b8a98648745, 0x253336d14c4db252b, 0x2955192a2b8d132f1, 0x275702d921655e537,
  0x308a8183f566fb15f, 0x2ac71164be8c9e770, 0x28af1661a9c75b196, 0x3396791475a35e31b, 0x25b016296bc5a3329, 0x28b00038b34b722c7, 0x31518d78c686482cc, 0x231e18e14e1e44381,
  0x2647900000244e326, 0x2983325259d14697e, 0x28b199f84b064214a, 0x31518d79bbc634324, 0x231e18e14e1e44381, 0x25bc16622c2392326, 0x22cd4594cfcb7a321, 0x2fd7805c89e79f0c6,
  0x319985e02de24d033, 0x20b54371379037342, 0x28b31e4c63d1fe0a8, 0x248013509c04e8966, 0x269619294dc0b647a, 0x2fe87eb3f622be757, 0x3294327853632cfd4, 0x248511644ba1fd12d,
  0x313f4534cf908d172, 0x248445a002e0d506c, 0x247a240137c16b207, 0x26ed8eb46bc59805b, 0x323a00012185a06f9, 0x236a56087b956a7bf, 0x328b9869a846c2695, 0x32824840efd1f83c6,
  0x264f242a2d400f23e, 0x263e29b816d5aeae9, 0x2fd5820c57c2c6325, 0x2fec8033fe605eff1, 0x302532f0894ce021e, 0x32ea31e9dc12aa8ae, 0x28b61b54c1556a1f5, 0x247a240121240e4df,
  0x22ce9acc6bc59805b, 0x2fd87f39a58df26ed, 0x2fe8802c021ff0fd6, 0x28b745a427264b18e, 0x26961bf0e045986b7, 0x295618f14b0a5c538, 0x26c9088058ceda326, 0x2fd67ec4180001227,
  0x3008947441612cff8, 0x319d848c0560e7002, 0x274d84ac2a2125005, 0x231b457cd2274a2cb, 0x26da2959b586488b1, 0x268997894c4db2533, 0x2ffa26d9e4623a536, 0x21653563f51fd1063,
  0x205a45642f1ff302f, 0x327e5740e7206509a, 0x31b31d5c5661ab04d, 0x28b53274bf5166275, 0x28a699f211a514485, 0x306a8361a54c0113f, 0x263335e8de89be8b6, 0x26664be22b64746a1,
  0x224f90c999022a0b4, 0x31c62839358f1e4dd, 0x2006136965e49a2c4, 0x248113813789ae8b8, 0x31af16609d04d4272, 0x30087fc405c59d359, 0x324d1624718a0efd4, 0x24dd45c80184da596,
  0x2fe705b1c5218c665, 0x332559a093d61e246, 0x24dc26f22ea22e3d6, 0x227413509c8902270, 0x27141674d6635e2cc, 0x30057fc405cdf26ed, 0x278f26ba2e09b6791, 0x206023d481c9088bb,
  0x263e29b8b30cbe05b, 0x26ed38a4544594325, 0x2fe70b19a58dd26f9, 0x2fd67ec40c1fab041, 0x33489d2c015ff0ff4, 0x30067fcc0bdfd1008, 0x236a55a9efe178fec, 0x308a9c82d94520695,
  0x319697d193cee12d1, 0x334a89743fa25b294, 0x2ab11061200017172, 0x28b93488e304e24f6, 0x330d8c713791744dd, 0x23c684e4c9561225c, 0x20be94123e07c88fc, 0x205b03012151791c6,
  0x205e19298f8a6e6b6, 0x32407ee401e2be163, 0x30067fcc0be137250, 0x2101975255515cfec, 0x247f45e9c5a60a63d, 0x22cc32f816c0c0484, 0x23818eb46bc64a63e, 0x2fd5820c57c2c6696,
  0x2ffc7fa3f59fb1030, 0x220755b07e5fa8ff8, 0x227327c89c49eaadf, 0x23844538dcc4de4f2, 0x30ee3331c460e86bf, 0x28134379f34cd68a4, 0x226b45f44b0694005, 0x263e16609d0cbe484,
  0x2f221c0c75a35e325, 0x30307eac1062be163, 0x266638821bcf9affc, 0x3029335a29000634a, 0x24ee80bc5e2062813, 0x28c03d009bc9e026d, 0x263e29b8b30d6c05b, 0x216334b0e04e28325,
  0x30bc7ee401dfce6c9, 0x2fd67ec426e4a1240, 0x309180ac015ff0ff4, 0x30028040b2ce9b3a5, 0x319d947441612d073, 0x29a8359418dff5348, 0x28d81cdbf50dd0189, 0x28bd242a2f00c23a2,
  0x28bb81889ad17c47f, 0x227127a09bc9e247c, 0x24f813900184da4ef, 0x269613a01691988c1, 0x22777fb3f5e0166c9, 0x23a203040906e91d5, 0x226f03a89b40e88d9, 0x23264d79a5918484a,
  0x322736484402c676d, 0x31997ecc40a178000, 0x3060823c6ae391342, 0x309289242b1fdf000, 0x30968013f7200f0a8, 0x2fd61bf85c9fb1015, 0x280c8044015ff0fd4, 0x3095839c416122380,
  0x22cb3a6cd2233b28e, 0x23244588c6d15f3a5, 0x26da2989b64a566d6, 0x2536344c4765e2533, 0x2ff435ba2dc59a8b2, 0x205b460426e4a1240, 0x27a4964137cf07347, 0x20611c12331182271,
  0x248445f40504d4846, 0x232546188995ae3a7, 0x211029614b8a70536, 0x253136c94acdac000, 0x28c4344cbc4a666da, 0x21681941b242c676d, 0x2fdc803bfe605efe7, 0x30027f7c001fd9006,
  0x211144ec2f202b096, 0x289f193a27a151092, 0x30478921d1dfc31a2, 0x31c88d5c182159199, 0x28c386e1a59185342, 0x24d229a191a400325, 0x300805bc49a067174, 0x3091167a14870080c,
  0x22cb3a6c2560e7105, 0x334818d22c633b3a5, 0x26971921d1918a8af, 0x315f1940440ea297c, 0x274590f4182159047, 0x2fe70b443e135c8c6, 0x3089853405611effa, 0x322985dbfaa01900e,
  0x297c34ba31cd112b9, 0x2fe70b40ca0220163, 0x31a246342f1fdf000, 0x2324462c664e8efe1, 0x28c386e4d0a3911ab, 0x200302d91e8d6e8c8, 0x253733209d0d78218, 0x315f3a29d5cd2c325,
  0x2ffe7ef3fc5fab041, 0x26953ae421604b07e, 0x304d5b28a4206509a, 0x2966459ce422b30d5, 0x23194260c6219908a, 0x221500a884ce4ca5c, 0x200521587008521bf, 0x2b8c935a324ee6216,
  0x322736484402c697c, 0x302f13bbfd9faf00b, 0x2fec8033f7200eff9, 0x3199823c2f1fdf000, 0x33428e446ae0c10ac, 0x2e738bf9d1464e86d, 0x2fd57fe438e12f11d, 0x305c35e8a9dfe8fde,
  0x206139c3ff9fe3068, 0x28c8812c0c60fd30b, 0x3250242a2f24806b7, 0x21008c918f4e5b09b, 0x330597509acf9a955, 0x27b2878229cc01099, 0x226a31e09c91952dc, 0x26918bc23340bb207,
  0x2fd4952cde202e695, 0x24f64529ec84e0846, 0x24843e02ad06dc481, 0x320713518f11961f5, 0x2695348c5e119a05d, 0x2050139232a063017, 0x2ab41b712049f48a5, 0x227346607d490870d,
  0x3017350cae08f4648, 0x236524093e916204a, 0x28cd0f79210e1aac0, 0x3178466817640e26a, 0x269135bb9c8cc863e, 0x2ff17eac05cd42695, 0x306882e3ff1ffcfde, 0x3031952cde204b07e,
  0x265f39698f1196fd4, 0x27bb10a8055098318, 0x31ac1384eb1198649, 0x24843e048889024f6, 0x2e7233218f919c225, 0x26963509a54d2327c, 0x2fd57ff3f780006c9, 0x30597eb3f61ff8ff1,
  0x305682e3fd1fa8fe8, 0x303180a41a11988c1, 0x3025843c1fa6f12a5, 0x226a466c2160d506c, 0x20794520131160046, 0x3222922ce0256e8c7, 0x304d3271e9558c3b0, 0x2a6e1aa084ce4d12e,
  0x24230f0a1b8cf9173, 0x277232f08948561e5, 0x315b8e54dee48484e, 0x263f030233c015171, 0x26c934b1a564f805a, 0x22778104455faf00b, 0x28cc460c0c6029065, 0x306a8364de254b087,
  0x28a41b72ad4f7f14e, 0x31ac135211a1e1245, 0x304d5630ec24452b7, 0x327c192a34001712e, 0x297c34b1a84d2a691, 0x3059765bf5e0166c9, 0x2fd57fe438e082fd4, 0x263e4673ff9fe2fde,
  0x338c13a1de40c08cf, 0x20614689a0cce27a8, 0x300b3649a58d426b7, 0x22743bc89ddfecfd7, 0x28b11b44e30cbe756, 0x32ce3389ea1ce64cb, 0x27677ef3f54c9204b, 0x2345864bff9fe2005,
  0x31cd95c47c4cbc8d2, 0x23280b1a5f0d2c37f, 0x2fd883641aa10f15f, 0x305180140c60cafd6, 0x218335f1c79fa8fe8, 0x211b850406e2f89d6, 0x29820950c78e8a31d, 0x30439ce4d10ee443e,
  0x221213981be6012be, 0x32228b9c6b257a481, 0x266532f80225a4225, 0x28d41a521bd0290cb, 0x31cd02e99accce485, 0x315f194058d2f837f, 0x239556f082d5c4215, 0x29da0c69af870e6c2,
  0x30098be44713ac183, 0x231f095428212701b, 0x248046a9d1463a11b, 0x26a795c47c640e484, 0x2fe8818c19602e691, 0x2ac711589a8f8123a, 0x320724223587612b7, 0x2695348c9f25711f1,
  0x2fd47f440c60cb017, 0x28d54520db956a7bf, 0x31ac56b888e1e0480, 0x2328364858d1ae3a8, 0x211144ec2f1fce168, 0x2ffa80abfaa01900e, 0x308982a40093506b2, 0x297d8c8231211f0a6,
  0x2fd67ec1a5d18f187, 0x30bb92c2efa2728c9, 0x31de813a75113f229, 0x26900c4419cd7817c, 0x30591938462223051, 0x22758d9a34464a8d0, 0x28cc46098fd19f014, 0x306c9bc4a95fc5087,
  0x26644673f55fb706a, 0x30302422358cbc8d2, 0x2813954ca0e0532d2, 0x323c95545c62b666a, 0x216546c19a8cce8d4, 0x2fe07f942f0001227, 0x31247ecc2edd96723, 0x28d914f4682332ff8,
  0x28d87f385a0650380, 0x23a0364a35e2fc165, 0x300c8073c8e066fd7, 0x32081be1d1a178fea, 0x31a08ccc491fb3102, 0x25381930df51b429e, 0x27574d7a5596cc31e, 0x29bf3641d44e8a767,
  0x315f19426b53c29cf, 0x2fd71d041823571c8, 0x2fe88bd01750bcecb, 0x314131f05c2120fd4, 0x2ffc9d04484ce0196, 0x317929a8a6a54efd5, 0x205b1cec801fe3241, 0x302996d94d8c8d025,
  0x260835b9d58d2e29c, 0x297d46d914a480977, 0x26c81c09a5859c6b6, 0x2fd71d0000244e163, 0x30738010b4628d033, 0x319d882c25a123015, 0x27477f0c6882eb0bc, 0x263c9a1466422289b,
  0x3060823c6ae390327, 0x3007802c2b1fdf000, 0x3092954411206afdc, 0x33a51659d3612b0a8, 0x317f4588c6d15f348, 0x266408ac47612ee73, 0x32405cc8af5faaffc, 0x2988225bfc459a8b2,
  0x32d2812c26e4b3250, 0x266a409caa6507029, 0x28a491e4aaa2e315b, 0x206135b2370cd4667, 0x32270b19b20702696, 0x2fd71d022986f0000, 0x30bc16799c9e47033, 0x289b3a3bf86344175,
  0x232731e4d0a332111, 0x3000830411e3571c8, 0x2fdc803bf52158fef, 0x28db7f6401a089035, 0x3097739c5fce8a97d, 0x2fde7eabff223b0e3, 0x2ff482e49017322bd, 0x30689282620896ff1,
  0x319284dc96519a84e, 0x30858e5490e04b242, 0x21004271dc8c7a72d, 0x31718adcbaa6f6955, 0x21bb4528dc25cb305, 0x264918989bc09ca69, 0x20474b083d84d884a, 0x26a11b42dc08288b0,
  0x238134b01851ba288, 0x30bc000489c2c66c8, 0x289b3a3bf86344175, 0x232731e4d0a332111, 0x30ac7f7c0020c1047, 0x3015882c25a0e7002, 0x3146819bf5c741091, 0x22cf3393f5016f0b0,
  0x22743bc9ad91b919d, 0x32a89000c96682612, 0x22cb3a6c256151092, 0x28af18d22c66913a5, 0x21637910e046488de, 0x31a20bac2f0001227, 0x3199088a26ce8efe1, 0x30608238c9cc79342,
  0x307380142b1fdf000, 0x3008848c05620b096, 0x32a8167993e401005, 0x274d84ac2a212519d, 0x231a458cd2274a2cb, 0x2fe70b40ca11be8af, 0x30358bf05951b10bc, 0x2fd71d01de22748d7,
  0x285e8bd3fe090f115, 0x31a20ba8e011b205d, 0x211144dc664e8efe1, 0x232446f4d0a3911ab, 0x2988225ae6457b097, 0x206146ec964d2e29c, 0x2fe79888e76009179, 0x252d37214acdc70bc,
  0x26e72989b98a5e6e5, 0x2110307255821e533, 0x2381470909ce8c422, 0x23210844f29fce957, 0x31cb8b2c2e26b7311, 0x20fd08890763e50bc, 0x31329c50c6c1f631f, 0x27210cd85951b110e,
  0x33cc37c8584e1e1a7, 0x22fe5e48b54d2e865, 0x23270862f7c60cbf1, 0x269a3bc9a60ea268b, 0x296120925f0de8767, 0x27019e5a5dc8a12e8, 0x2fe74aba5f51c5288, 0x30b89adcc461793ca,
  0x231f07ec7ca397165, 0x310e18d83ec642108, 0x31ed8e1c8e249318b, 0x2382934a386385285, 0x20f24b09048ea2162, 0x32e891cc4ca78e31d, 0x29772281d9c35138a, 0x285e9520c9a510701,
  0x27570d726fcd9205d, 0x2147353853d2ce458, 0x26960861a542066b7, 0x285831e1bfa642fd4, 0x263f42c89d1062060, 0x338c32f20c8cca763, 0x26b635301851c672d, 0x32a37ea405cd2e694,
  0x23b14520dbc4e8833, 0x265e41939cc9968b6, 0x263c028ce30c7e059, 0x29574721dc0c9c085, 0x30b89adcc46178fe7, 0x231f07ec7ca397165, 0x268f5f21ebc6360fb, 0x31c2942c8e249276c,
  0x26c98f6c62e38710e, 0x232108444ca7149bf, 0x26f01c149a51c33ca, 0x27510b13c8cbc6591, 0x32393ab86b8ece1a8, 0x2b71209c02200b1a0, 0x24505c391452c2412, 0x2b99225259c8b0977,
  0x231d0791be45152e8, 0x22bf1929c04e1e2c8, 0x2fe88094e2e78e721, 0x26a107c9a582192a4, 0x214f35b851cd2a103, 0x285202ea17a2f46a7, 0x2b8c216a5f51c42cf, 0x22758d9a38ce282a8,
  0x226b3214010c7c835, 0x26655748e7416a761, 0x267132e1210bcc65f, 0x2ff17ef3f566fb2ce, 0x23283329d8a50effe, 0x285126f214267084f, 0x20139458868ee44dc, 0x28e518b192446c859,
  0x33354723f9ce8e697, 0x316585c4d6e62231d, 0x211120ec7ca1791cb, 0x324918d83ec63e0fd, 0x31c3887470a50b238, 0x26bd8994e2a3db18b, 0x268890f0e050ca9cd, 0x27650ca9d442c4382,
  0x296120948e4ece1a8, 0x245019198f864263d, 0x28e6380c36e5d0977, 0x30417f3a5d864a988, 0x2ffc7f8bf55ffcfde, 0x331185e44752ae8e4, 0x31f28e5c59617135b, 0x334e33884ed2c0701,
  0x2012970216462f287, 0x28e7313086c03a219, 0x2fe73a38c992ec325, 0x2b66212255d1c90bc, 0x22e18704998d2e8e5, 0x3238924cd6e62258f, 0x318b8e1c43a385285, 0x28e689942e22cb1ed,
  0x219c92c9de0892988, 0x27210cd8e00d10383, 0x232147421a017257d, 0x30b89adcc45fce747, 0x241d8f942f2397165, 0x31c2942c8e2492111, 0x31328f6c62e38710e, 0x24493a818f5310139,
  0x2bf034c0e0c2c4778, 0x33cc390866c700688, 0x21697651d9d1d22fe, 0x21a85ef1a6a714000, 0x274719323a8e0c383, 0x28e59adcc46178fe7, 0x2767474bf59fb0697, 0x28e8191850d2ee450,
  0x30b818eccd51c8321, 0x231f07ec7ca397165, 0x28eb944239c6360fb, 0x331185e3f9ce8e381, 0x2fd67ec1a5d1cb35b, 0x30b85c39144ece8e9, 0x211120ec7ca397165, 0x270f164480c64c8ea,
  0x29a23684016010ff8, 0x26ad4ed1ae626538a, 0x2161390866e21c9d4, 0x27140bf02e4afa6f9, 0x276437106d4e3418e, 0x286a1629c121e263f, 0x20ce4988fd41691b6, 0x28189cbcaba6622c3,
  0x23ce8c723fc1504de, 0x2fe73a3c31961c8ec, 0x2ff87eb3f60d2e8e5, 0x316585c4d6e6230f1, 0x211120ec7ca1791cb, 0x310e899480c64c8ea, 0x31ed8e1c8e249318b, 0x2382934a3ae385285,
  0x272115fae64895239, 0x23f584e4c9600b008, 0x22c306723f879c931, 0x28ed0544e5e55d331, 0x2697472bf9ce8f0c6, 0x3311878bfe1facfd8, 0x30bc8e5c59617135b, 0x2326475044483b1f2,
  0x32498c5c43a265203, 0x31c2942c7b6387238, 0x244a91c8e0a4d28eb, 0x300887f9c8457eb99, 0x24d3120ac391d9005, 0x24df1244ca89b2244, 0x25f8166a06c9ba246, 0x20b51fb24c0f10b40,
  0x274705c23ba36c3f4, 0x2fd67ec1a5d1cafe7, 0x335b988c2f064c8ea, 0x32498b2c62e21d132, 0x31c2942c7b6387238, 0x32391c149a51d70b8, 0x31cb02ea17a5492e8, 0x244a901844483b1f2,
  0x27510b11c8457eb99, 0x241237c8a296e2413, 0x276e0c32758d62961, 0x22c85c39144ece8e9, 0x30087fc25dc8a070f, 0x268f5f21ebdfa9005, 0x22c538243c671476c, 0x20b288b9d84c7c8ed,
  0x224847f0f2561c3ca, 0x281b87ec45a4764df, 0x200796409c4f482cd, 0x292705ba49415c2c6, 0x23da38a8f484ea5ac, 0x2b8d1540184e00717, 0x297c216c01171e2ad, 0x26be0904c852fc435,
  0x28464670e0d19837a, 0x2fe73a3a3bc0c226a, 0x31cb8b2c2e26b7311, 0x241b08890763e50bc, 0x276c347af90f5eb65, 0x310e8e14a16471249, 0x29bf364c7b63171c3, 0x2fd67ec1a5d1cb132,
  0x24513b3a3a6010ff8, 0x22939018c991d4b87, 0x32694759c3c5906ed, 0x245991c9d5c35c382, 0x22ce9742e64894b77, 0x28ee9521c8457e6ff, 0x22c337da3fc7a20b8, 0x240047e0f1d2603f8,
  0x308283b243880e91e, 0x209e164827459e0d5, 0x209f92f458670a2cb, 0x264e07299781b863c, 0x32274781dc0c7e0a9, 0x30b8942c43a6b6000, 0x30e43a3a3be38518b, 0x322d2ba449070061e,
  0x32959d9a3c2622000, 0x33b3000411479e6ef, 0x31468290b451e84bb, 0x24be791c1489c28f5, 0x31d287248b621b166, 0x256e85c4924b0a2dd, 0x23810ba0ddcade375, 0x221a5c304351ee61e,
  0x22cd05999c001286f, 0x27793b3c48d73021c, 0x30478869a5cea2745, 0x3140830494131044b, 0x30d28538c9427521e, 0x20ff4b083d4644687, 0x30c39752dc0828955, 0x264804b4522503084,
  0x231f42c8c5cc7809f, 0x221700b085402084d, 0x232829b04451f06f5, 0x256b3b61dba21a163, 0x30c6166a3e50e0327, 0x27793b3c48ce4010d, 0x3045886c4e8ea2745, 0x2fe2168a3d276722d,
  0x2ff17eabff9fbcfdb, 0x24de40dae6457d0f1, 0x31171e6ad004df30f, 0x22c306724c47e80b2, 0x265f3be4a1cce2888, 0x201d48f83726712e0, 0x30a947b9c3c7f421b, 0x31230881c8218c8fa,
  0x27513a29de4ece757, 0x28f59d9c11621b13a, 0x22be8788b451e84e1, 0x29578cbc53c88eb99, 0x2fdb7f1262089721e, 0x28f97ff3fc5fbcfd5, 0x31171faa4c0f102cd, 0x24d3133ad047e80b2,
  0x226f26d89ac9b226a, 0x26711369370bf04df, 0x265f3be0c94275287, 0x335a9ae0fed65e275, 0x23223420c86707353, 0x214b4aa83fd2c20f5, 0x31969752dc0828967, 0x3148940c2aa1090c3,
  0x209d94149e647d128, 0x2fe30038b0c1c02c9, 0x28fc0014ece49c0b4, 0x22c81610b3058c2ca, 0x22d147a00005882ce, 0x24de26e13591fa007, 0x28f500013523d84da, 0x2957194a3f80184e1,
  0x30629da0438ddf295, 0x322d86c407c2e922d, 0x26ef94aaefe3c229d, 0x3295059a3fe76a2e3, 0x28ff05aa40c7966ef, 0x20b54820f30ddf295, 0x310a1e69bbe52ab0f, 0x33b61e81bbe52a0b9,
  0x2907281411649c2c3, 0x2503791c1489a62c5, 0x30459270b149aa908, 0x30522698b1d212504, 0x22c726ba428a0af23, 0x22c9485941e08b24e, 0x290c2843c8e0a44d3, 0x2509791c1489aa2c9,
  0x2f23829135c59290d, 0x324e164936521c50a, 0x24d5165a43ca17045, 0x22cb4881435e47052, 0x29112873c8e0a44d7, 0x250f791c1489b22cb, 0x30459270b2c9b6912, 0x324e1669375226510,
  0x22cf26ca450a2d045, 0x24db48a9469e47052, 0x291628dbc8e0a42cf, 0x251c791c14859e4dd, 0x30521c01640a70917, 0x22c718ea461018f23, 0x29192d8c1163a0328, 0x30458e80ca059231b,
  0x23281648c752345b2, 0x22c948d96ce08b1d0, 0x25b4791c14863f396, 0x31d01940b2c63691c, 0x22cb18ea474b6b045, 0x291e2db41163a0328, 0x30458e48c7ca702cb, 0x23219cb0b2d23e5b7,
  0x231d49016e1e47052, 0x25ba791c14a72c2cd, 0x31c918f8b34a70921, 0x3396166a488b77045, 0x29232de3c8e0a4321, 0x2f238294e5859a323, 0x22cd19294d52485bd, 0x25be791c1489bf396,
  0x20b529b8b349be925, 0x2f238290c94a70328, 0x2538085937d24c5bf, 0x30521668ca064a537, 0x22cf18da49cb80f23, 0x29282e0bc8e0a5396, 0x2f238294e5859e31d, 0x231f29c0b3d2525c2,
  0x22cf495170e08b1c9, 0x25c4822c724642538, 0x31d01940b3c64692b, 0x2325167a4b0b8b045, 0x292d2e33c8e0a5396, 0x28f484f18f91fe925, 0x24dc5a024b8be42d1, 0x200026c13789b44d2,
  0x293049797e09c28f5, 0x20009a00b385902cc, 0x2b0f49817e45a28f4, 0x329537c9374e1e909, 0x2649498980608a6ef, 0x329538798fc9ba6f9, 0x270f499180a08a6ef, 0x26f938b18fc59c649,
  0x3045377ca5561e0b4, 0x22ce38a2c61266604, 0x26ef94a9920df20b5, 0x31cd49a18c05a28f4, 0x210c3871d9e22831a, 0x29353191bbe52a6ed, 0x200037682e0e2c2c5, 0x271a163a4d8c913b3,
  0x2937324cece49c6f9, 0x2b2e05a937d63070f, 0x3045377ca54df263f, 0x2668822c939fee664, 0x2f23829018459e939, 0x24dc0591be5274672, 0x30623241c5059c6a0, 0x20b8162a4ecce922d,
  0x29ce1670428a72110, 0x2b2f49e1c89e47052, 0x269502dacd89a88a6, 0x20002692c3a352664, 0x2b3649e9cc49c28f5, 0x269635e14e464a955, 0x20b3765199165e4d6, 0x28f50004bd421b049,
  0x2b36162a4f8e644e1, 0x26be3329af0d2c4de, 0x20b397abb2961cb2f, 0x293f39a93851eb09e, 0x210a08814e459c2c5, 0x294039cc11649c381, 0x26960869adcd7cb36, 0x2b0e0b28c956c86bc,
  0x29cf5978e01d94060, 0x2743270a3d40012f5, 0x22cd38a19909bc941, 0x271a4a11d2de47052, 0x22c49318b387022c8, 0x274c791c148df22cc, 0x306237c9c50596943, 0x271a163a510e9b3b3,
  0x27599d98000df26ed, 0x22ce16502e4584945, 0x22d147a4188e42009, 0x319159a249128c75a, 0x275b822c9380b42cd, 0x28f484f0b311fd209, 0x2721167a520ebc2d1, 0x29493c2bc8e0a46c9,
  0x270f37c8b38e420b9, 0x294a3c30b451e8000, 0x22cd39082e0d7a714, 0x294b3c3bc8e0a4670, 0x22d147a4278598930, 0x24da3382cd1298788, 0x28f500013789acb0e, 0x22cc16548b8f144e1,
  0x278d822c27a6242c2, 0x26f905c1c509b694e, 0x22c94a79e46766000, 0x33b30001bb4170714, 0x20b838a0b2d2a0793, 0x29513cacecc0006f9, 0x200038a1bb0df22cb, 0x22c6269a548fc13b3,
  0x27f5791c1485842c4, 0x25363a3137c596953, 0x30523b602e42c4380, 0x324e166c8bcfecf23, 0x2930338a555037045, 0x2888168a3d00011d6, 0x33961670b2268113b, 0x23234aba2bde47052,
  0x22cc1620b18e282c2, 0x30067fbc2762660b8, 0x296107abfbe000fec, 0x32ea5b810512aa0ff, 0x294f165a5421090c3, 0x22c2376a5611f82c9, 0x22cc0598b1058c714, 0x22c94a7c521fef24e,
  0x2714161256676e09e, 0x232416602cc5882c6, 0x231e0868c7064c0b8, 0x2ff9817bfde13b123, 0x29577f64019fb9007, 0x339086d1bb52b0323, 0x33819978c68d0f11b, 0x3040855416a32d215,
  0x295a47e459e057128, 0x20b831f8c90d782cc, 0x231e3900434638326, 0x2ff784ebb2a371123, 0x23f5498252e024fd4, 0x22675a08fd01650a2, 0x24db13593644d44d3, 0x226d26e24b89be26f,
  0x2348587091e56c671, 0x2ff194b10b6079038, 0x2762943c20a0ecffe, 0x2b3512709d4e50665, 0x25941612564e2a3d3, 0x28cc42509bcb3626d, 0x23a202e8df51b065b, 0x312339002e12b710c,
  0x30358868dfe1f11b8, 0x210b223ae6457d044, 0x319783723e21b901f, 0x2fef800418243c957, 0x2fdc803bfe605f0ac, 0x334147d420dfd9006, 0x30a88494aa2400325, 0x20a99178b312b500a,
  0x290205aa40e61e8fe, 0x31a935e01852b935d, 0x238146c8e880006c9, 0x264835f2574cb68cc, 0x227495c12009048c7, 0x2fd47f440c602e6a1, 0x247d1034e4d5be387, 0x311a45881204dc7c8,
  0x295e0f7c5cd580365, 0x232413a25f40c0648, 0x23288998c981722cd, 0x2fd484180021306a1, 0x300280542a21252a8, 0x301282cc19dff5051, 0x237e9cc47563e1014, 0x31619bf120c404add,
  0x2ffc7eabf7a10b25e, 0x2fdc80398f815110a, 0x317c4eb060cd7c95d, 0x2647872c28230101b, 0x20ba997a4987c031a, 0x20dd962c16a42a666, 0x232000146b4ece65f, 0x2876198a97864284e,
  0x201c109806550c332, 0x24290e2108c382219, 0x21cc10b80908561c5, 0x2424005085000a427, 0x265e333a1bd2be4e0, 0x200000418fc00c42c, 0x2a5e190800a35a34d, 9010] : List Nat).map (expandReplayWord 5)

def c_S2_2 : List Nat := ([
  0x24230e0a9fc698a86, 0x21cc21587148521c4, 0x296000510943ba427, 0x200831f9978c9c213, 0x284f00cbff1fbd0cb, 0x20048960c808464de, 0x21dd5378d594fe34e, 0x242b0f0109c3bc425,
  0x22194b080288521e4, 0x200000418fc00c64e, 0x232042f00f909e01c, 0x231b4b146b46aa003, 0x309d89982e459a649, 0x310a7fe3f55fbd161, 0x2ff9817c978c7c0a8, 0x32159c0ccbdfb9007,
  0x2408962c2aa0b5196, 0x264f073197c1ba90f, 0x267c10ca584426960, 0x232100146b469a86e, 0x2a7f1a629a0626a5e, 0x21c521487108461c1, 0x24250ee909c37242b, 0x20b94988b352c600a,
  0x26a18918440214326, 0x301a88544361306c9, 0x30ac7f7c0020c1047, 0x30677fd4146005083, 0x263e0544049fa9059, 0x22753d44a9cce00d3, 0x300a854424a551200, 0x31d58f8017221895c,
  0x290804b99212bd398, 0x296020a4730df23c0, 0x23203420c6d2c5145, 0x24334c104ad2fc647, 0x33449d79dc887c76e, 0x3393821c1ca7393b0, 0x231a4b24bdcf912be, 0x231e0868c7239b206,
  0x2fd48418002130328, 0x300a854424a551200, 0x297e323ce623ab1f0, 0x30729d84ebcedc433, 0x20894694bdcf91393, 0x26a21da1b087288b2, 0x311c4dd06c13b418d, 0x275334e40257966ca,
  0x22ca16624792ca752, 0x330e9678000d6f1c5, 0x23234b323f059e0df, 0x27513a2c4cc1722cc, 0x311687ec4280006a1, 0x295507fa5841eb23b, 0x3084861cba96e0414, 0x209247e8f212123c0,
  0x32d404e0b3c1322c5, 0x20b9192cabc58e967, 0x30307eac10613b133, 0x209c7f64019ff302f, 0x26ed1e424381c48fc, 0x33908674368dfe408, 0x29683b84332115394, 0x22cc31f09d058c2ce,
  0x200084c46e22660b9, 0x2ffa91dc45a1fb10a, 0x30127ea3fa2107067, 0x2b8c8ef8f6124a92d, 0x26bd837c4e22fa42c, 0x31f0818817221895c, 0x24831014df95ba37e, 0x223926a157c5888fc,
  0x284a926937c480b0d, 0x24852cc11f49de26c, 550503441813] : List Nat).map (expandReplayWord 5)

def c_S2 : List Nat := c_S2_0 ++ c_S2_1 ++ c_S2_2

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem seg2 : ∀ a, EntriesSat a c_B2 → EntriesSat a c_B3 :=
  checkSeg_sound c_B2 12 c_S2 c_B3 (by decide +kernel)

def c_S3_0 : List Nat := ([
  0x313a350c48ce40969, 0x28f886e407e21b098, 0x2ffa828c00a106111, 0x30547fcc0be0b3067, 0x304481abf7200f111, 0x22be7f7c001fd9006, 0x29578cbc53c88eb99, 0x32974adc87931044b,
  0x311691da4c07f08fe, 0x291e4b28b352c70fd, 0x33839a9cd6a6b8401, 0x317f3420c8d2cc321, 0x2fd584dc96623ae73, 0x22c74b3c0c04ea7a8, 0x20e747e028859c968, 0x26ff2041bb479090e,
  0x308a9ca4e4219d0da, 0x263d32fa5a8ee10cc, 0x210d13709d064a63e, 0x323f7ffc7ea1311b8, 0x30127ea3fa2106007, 0x297c08b4b4a5a3030, 0x3092335204e551029, 0x277221f42a130412e,
  0x339c030a57268900a, 0x237e8f8410e063014, 0x337e136212a600add, 0x22112428810906202, 0x296b00591f49de47f, 0x26493279af801005d, 0x227213709d064a65e, 0x221d7ffc7ea130270,
  0x3000828c009fb9007, 0x20629c9bf52106fef, 0x28cc425231cf9026d, 0x314335e0df64450ee, 0x25874379f353a817d, 0x2fe510919f21ee219, 0x20614b61a00cc8726, 0x2956162ac384e8b2f,
  0x23800b1bb28d2eb66, 0x284280109de2d8bbe, 0x2274192a5b4e926bd, 0x22c526a09c04e426e, 0x30f88dc44cd2ac0b8, 0x2fec803000177d254, 0x30a2481cce51fa09b, 0x33b59c8436a5fe0b2,
  0x23d249282b619b08c, 0x301f90b134d20e715, 0x30027ee401dff302f, 0x2fd4841bfbe001051, 0x296a8454476083012, 0x302c82d485626265f, 0x225526d23f64a704a, 0x26f94a72c7c4f4b36,
  0x31cc37f900ce2c3dc, 0x24344b0105219d2f2, 0x30cc9d7cd3a72876e, 0x205c88625b20e53b0, 0x226d03100212d7393, 0x32228774ce118e7c8, 0x31af4b708949087cd, 0x210d4ab0b326b22c6,
  0x31b88918c7859c326, 0x30600002efa4a90f8, 0x30067ee401dff302f, 0x28fc8093f52106fec, 0x333947e826e45c2c4, 0x30a2481934d20f216, 0x308c866cbfe76a0b2, 0x324d96409c4f490da,
  0x232307fc46e72138d, 0x231a343c80064a96d, 0x32158494e0665f2a8, 0x300a855416a151196, 0x304a030a5721e702c, 0x32b68f84c4e02935e, 0x325232709ecc7e247, 0x20628183f544d884a,
  0x225635f0e1a4c28ce, 0x27161ee2758306b36, 0x296f21a406e5e517c, 0x3133164c8184e40b5, 0x20b84950310001098, 0x2fd4841a49015e926, 0x271a1f41c587bb1b7, 0x276c216476a5e50b3,
  0x30923b910fcedc434, 0x339c9d842a26893af, 0x33938f8410e0e500a, 0x206213881767a52be, 0x20b34b848f40da26d, 0x21101930428593206, 0x20da886c262370539, 0x304780d23f413a91f,
  0x23fa7f64019fb9007, 0x325086d44c25fe70f, 0x232307fc34a14f390, 0x308a88eb9ce2fe684, 0x296a8183f55ff909b, 0x239496946ca5a226e, 0x28134ed06360526c2, 0x30094c104ba23866a,
  0x20b8164c8192e243e, 0x25390880b3864c10a, 0x301a8868dfe1f11b8, 0x303e05a4d752e1083, 0x29722d442304e496f, 0x232608502e0592274, 0x30f88dc14e42202ce, 0x30127ea420e21a37f,
  0x26bd4210182048971, 0x24cb80b9b262d095c, 0x2ffc3389ea24aae73, 0x2ffe7f8ce31fbcfd5, 0x200089d46a6628683, 0x210a4baa570d7a842, 0x31b829c844059c2c9, 0x301605344346ff0f8,
  0x297280d45a21060b9, 0x22c94bb043608e326, 0x30f88dc448c59c6bc, 0x31687ea420e21a37f, 0x31d58f84052629012, 0x24831012b746fd398, 0x30dc80fbfbe00137e, 0x302f818c2b02228f8,
  0x2fec8033f7200eff9, 0x28ff05323f413afe8, 0x290b48f836924c0b8, 0x24d748693552184d3, 0x210a4ba936521d00d, 0x301e81bc1b6047042, 0x3145869429e0b5075, 0x20b49ae8fea0ff084,
  0x23c68df1c587bb03e, 0x24db11e4bca118b0c, 0x325231f891e56d313, 0x264f3b840c1fab345, 0x24851020c942992d1, 0x2adf1c39afcf3d38b, 0x226e3e411f440d393, 0x226f4bb93c88fc00b,
  0x210b19382d49bc2cc, 0x309802e94e459c2c8, 0x308383b42091ff1e2, 0x26c21ca0b0cb371b2, 0x218d4c104c05948fc, 0x23e888e24a818a9da, 0x297821ec76a01271a, 0x22c808582e064e0b5,
  0x30f890314e459c8cc, 0x33988eabf52107230, 0x308c84141da07d003, 0x226c42509bd2ef02d, 0x2386161965119c7c8, 0x2b8f3cf0b291f86be, 0x29791eec39524c0b9, 0x263d327997dce463e,
  0x277c7ea8020ee0000, 0x26ed37f82e016697a, 0x30611670b20e1e6f9, 0x32118a44a06251040, 0x322f98aca0a47d167, 0x209f32f0370c9c0e5, 0x263f054ca5a61e63c, 0x24dc16125ed2f3161,
  0x22c416313509ac4de, 0x2952816c2785900b8, 0x24d94888b291f84d3, 0x210b4be23f49b6912, 0x231e3908b391982c8, 0x33d291843e240d123, 0x30067ee401dff302f, 0x3042841bfbe000fec,
  0x301e81bc1b60e1023, 0x30d2853c16a10d075, 0x30aa83fc21228b0c3, 0x20b49aea5e8172949, 0x3076193a5e207d003, 0x30db84643362b5082, 0x2979866426e115041, 0x259416125ec9bb3ba,
  0x297d3ba89bcb3626d, 0x33c916709a89bc2c3, 0x226f2cd89b4b28000, 0x24d626e0b192fc775, 0x210d4ab02e23b84d4, 0x31b88918c7859c2c8, 0x302d0002efa4a90f8, 0x22ca4b70b112f721e,
  0x2b0e4bf839121c0e1, 0x210d4ab18fc1711dc, 0x31b88918c7859c2c8, 0x302f0002efa4a90f8, 0x3168841c87a0c0ff9, 0x32a780a4c51fa9012, 0x30aa8cb4e04634964, 0x305a90accbdfb9007,
  0x22c64bf43aa19b15a, 0x2903269a4251fc0a5, 0x304a879acba3110a2, 0x20b826f26011fb35e, 0x226a16404352ac63f, 0x30f88dc448c63c2ce, 0x2ff9817800177d254, 0x30128b4420e43d060,
  0x2964953c052628fd4, 0x302d855465a70231a, 0x290458725fc58697d, 0x316794b44a01650a2, 0x263f05c26052dd082, 0x22ce35e0b2021a956, 0x325487c46e224631e, 0x30607ee401c000bbe,
  0x2fd480945a210721e, 0x231a4b24a9e029314, 0x33d28f8416a42b32f, 0x2b351284c3c9bc980, 0x329648f4a62144904, 0x308283b4844e2a3d3, 0x26bc31fa6092b3212, 0x238084c44e8d43123,
  0x211147c437203f10d, 0x2ffa828c00a2d1083, 0x33147ea404a0b3067, 0x29698563fbe001014, 0x29768f80b3d290720, 0x29578cbc53d2f82c9, 0x28c5953c3920c121e, 0x32974c08c692c897c,
  0x30fd91da4c47f28fe, 0x2962324257859892f, 0x22c831f0b08172983, 0x23f98850000e422ce, 0x292f16682a21fa931, 0x26671091924cc8984, 0x31357ffbf7e0b72af, 0x267c82e3f784373ab,
  0x32424271dca0d086e, 0x337b5340c4d50c332, 0x21bb2138732395243, 0x26654c2802a2b642b, 0x263e3278020c78212, 0x2fdf82dc6a5198adc, 0x22044379e7443afff, 0x226f2c48860cf8485,
  0x231b4c321284da588, 0x24d405993489ac4de, 0x25394662b7021a63e, 0x2fe289f1d9ceae274, 0x3381997bf55fbcfdb, 0x302c855416a32d215, 0x3252989cd7a0950f3, 0x263d4bcc0c0c9c27b,
  0x26654c2c9824c3085, 0x277283421b8cf905c, 0x23545430cca48484e, 0x21cc8e5490e6f6a6e, 0x200a8ad90ac3ca427, 0x20b31929374c78987, 0x29550800000e8b133, 0x26ed1e14ba961a23d,
  0x24de26e89bd310292, 0x32b823d0b395b82c7, 0x2fe89bf120c405017, 0x200b242967e235175, 0x20b326f0c949ba989, 0x22ce56e0434c7c2c7, 0x200084c46e00c0539, 0x301480940c62d1083,
  0x29877f64019fb9007, 0x265f4b509bd31063c, 0x23fb90aacbc4eb131, 0x264931e9b0931535c, 0x33c995c23315b863e, 0x30d481b41f5fbf05b, 0x337e2418809101026, 0x330095f3f51fd1031,
  0x284a23f88444de06d, 0x22048b991f49de26c, 0x277782e19ac42a665, 0x20083ddc1fa0d0215, 0x24de26e2ce9316349, 0x225f00013509a44d6, 0x298c47e936c4c04d9, 0x22c808518fa34a8ff,
  0x31b88918b39198adc, 0x30dc80fc4364a90f8, 0x321e4abc65e0dc8f8, 0x227302f4df8906202, 0x30838563fbe0013d2, 0x3012818cc51fa9168, 0x2fdc803bfe605f014, 0x2ffa3a01a497706b3,
  0x290387ec391fd1067, 0x22c64b70b341500b5, 0x20be484824dfc722e, 0x24d3484a4a81868f9, 0x26f91dd4ed49ae90a, 0x22b08e64230dd23e2, 0x295021d2580828b61, 0x231b4c30c8424b145,
  0x24dd4c4cd38648684, 0x31da38d0f9d67498b, 0x30439ce4d10ee443f, 0x206d31ea62a6012be, 0x226c42511fc42226f, 0x236e23e93bd14a7b2, 0x22cb4c687d62e6ab4, 0x263e8d28b1864a4dc,
  0x28cc56e0b2021a956, 0x30f88dc448c63c2ce, 0x3012841800177d254, 0x300680a4c522d0fd4, 0x290904abfbe000fec, 0x290f49503151fa09e, 0x24de4bf135d2204d5, 0x23ba059428920930f,
  0x241486d47325fe6f9, 0x298a8454d3a720960, 0x2b3a132276831a6c2, 0x31da8049c687cf11c, 0x24df0599c6d31c43f, 0x23e68ed0002131133, 0x26c21319dc887eb3a, 0x298f35b276831b344,
  0x31331928b3416665e, 0x313148f8370000767, 0x2990163c854e1e3fa, 0x263e1928020cbe66a, 0x3178240120918e10d, 0x2e737efc16e1306a1, 0x30677fd4146005083, 0x31ad409c052025059,
  0x2665469c648ccd2cb, 0x243310980d92fc11f, 0x295d9d7992530876e, 0x22cd4c8860e7606be, 0x248208698f8170325, 0x317829c9c85198480, 0x2fdb7f148c21f06a1, 0x31d57ea420dfe2fd5,
  0x2ffa828c00a063398, 0x300780a404a0b3067, 0x2904987c8bdfd0fdc, 0x20d34980fc81650a2, 0x298f38da638013144, 0x292a06399a932065e, 0x206d9804afa34d299, 0x248510a91fc42226f,
  0x24ef23e002c4d884a, 0x23254871374166992, 0x2fdb7f1427626663e, 0x30067ee401dff302f, 0x30ce31e261e312fec, 0x313132fa5e6199394, 0x335c1fdc85565e275, 0x22c21620b1864a993,
  0x2adc16404352ac63e, 0x26a18918c78e428cc, 0x20005df0e0213113a, 0x308305ca60c59e948, 0x22029cc47562d0fd4, 0x2ffa828c00a6fc483, 0x301498a404a0b3067, 0x20b916523f059a991,
  0x290f07224a818a926, 0x20b49aea6489b898d, 0x32f238d0fa0e2c3dd, 0x277221f9db88691da, 0x30729ce4ec26893af, 0x32f73e44afa727043, 0x31a51620b1816a994, 0x2539167231c59010d,
  0x2fd4841c8c21f1206, 0x22ca47e40b611903e, 0x23dd495031524c0b9, 0x31da9791c687d0716, 0x33af3b910fcedc434, 0x30438394e72761344, 0x299597b9f2257d393, 0x313a350c48cd782c2,
  0x263f4c14434701098, 0x2fde7f8bf55fb6fe2, 0x3083088a3e21b901f, 0x30677fd4146005168, 0x301498a3f52025059, 0x27204b4c2b1fdf000, 0x22c94bb47c059e948, 0x321e4abc65e29e97c,
  0x2add1bf4e623ab060, 0x30e47ee401dff302f, 0x307647fa630172983, 0x231a4b20c95327082, 0x305a8cb485670332f, 0x23f205942893290aa, 0x296e8b3c102250930, 0x264e07299c01a62cc,
  0x263d4bcc094cbc0dc, 0x26654c2c98210b261, 0x200233ec170c92984, 0x2a6e1aa49090dc67c, 0x32434271dc950c332, 0x24270e610ac3cb1ca, 0x29960e1109001537b, 0x309889d1a862466bc,
  0x294839025a621a380, 0x30dc80fbfbe0002cf, 0x3002841c2b02228f8, 0x301282cc19dff5051, 0x302f80a4c522d0fd4, 0x237e8f83f7200eff9, 0x22029bf47567a4add, 0x297c164a5da730483,
  0x298290f255e32f14f, 0x29957eabf6dfc463f, 0x310b8cc23fc1462c2, 0x2904987c0349bc97d, 0x270f1fd46241650a2, 0x21499284e522610ce, 0x2324342434a73431b, 0x263d4bcc0c21370cc,
  0x29854bf047e4c1261, 0x276e2199925308665, 0x29d60c1cebcd7c95d, 0x20030598b0d32e6ae, 0x26bd0868c94e2863e, 0x26973b3c818a722ce, 0x319849202b2083017, 0x24df1289c3c7f52d5,
  0x205392809a92fb130, 0x319255b0dda1368a7, 0x265f4cc1f3490a1fc, 0x232533218f81671c5, 0x2fff8fd4b4c59c10d, 0x32fc54840da1df026, 0x3085812c1fa0d105c, 0x272d7f7c001fd9006,
  0x2955080490a32463d, 0x32ea8e5490d09c772, 0x31488b8c56e10937b, 0x209f165827a5052e5, 0x23139dda9a43762cd, 0x296107b2424126649, 0x29998ed9050df23ba, 0x335916647b09b86ed,
  0x31488604184e280b3, 0x328226d88f09aa239, 0x290a47f029458c958, 0x224926f23f676a4d7, 0x271405982e238a99a, 0x22ce086a55864a664, 0x325487c46e224631e, 0x30ef8133ffe3f4bbe,
  0x305c88ecbf1521036, 0x300790f40960fd068, 0x2fef8003fb200cfdc, 0x22cd4c7c4c4cbe998, 0x304a838c0b20b5215, 0x339086d1bb5333253, 0x221500aa13063108a, 0x24144b083d8c927bb,
  0x3281165a544df11db, 0x20b34cd824c58c96e, 0x31b88919c84d7a10d, 0x321e823c4364a90f8, 0x30dc80fbfbe001060, 0x326c0bec2b02228f8, 0x23243a2a5f6320fed, 0x311d7eac1065f90e3,
  0x294892e461e0d105c, 0x31687ea404a1062cf, 0x30067ee401e029314, 0x23f94980fca1c8fec, 0x22c84cd0b0d32e0b9, 0x3037376a53c214975, 0x271405902e1338292, 0x300305a23ee0c22ce,
  0x2954918c23232703e, 0x31233909af421a99d, 0x217d886c9521f11b8, 0x22cf4a41db5fdb26c, 0x28f886e407dfdf000, 0x3187817411e158111, 0x325c1921d1643d060, 0x32974ce02cd33711d,
  0x299e496a4907b08fe, 0x20b805a93789b82c2, 0x315a866c0fa13c6ed, 0x24d34a941da105003, 0x290e47e827459097b, 0x24da47eac3078c4d9, 0x210c05c02c933e23c, 0x25390880b38d7a76c,
  0x304e7fcc0bc0010f8, 0x30377f6401a155086, 0x30c38383fbe001084, 0x307582d4109fb9007, 0x27144ce408e0db01e, 0x268281f42cc1688fb, 0x308c866c56a434665, 0x232431b0c9c2312fc,
  0x30cc8454d3a136fdb, 0x299e26ea4c4c7c979, 0x31be9db442e3302c2, 0x29a047ecd7a09535f, 0x238084c44e8d43123, 0x2ffa828c00a10710d, 0x30077fcc0be0b3067, 0x2fef8003fb200cfdc,
  0x2969088a3e21b901f, 0x26bc4cb0b3d290720, 0x299d3b6bfb64d817d, 0x3037838410821524b, 0x30aa842430e0b5086, 0x291e94c267c172949, 0x20b34d0836859097a, 0x26f93879bb4dff151,
  0x20da16425ea081061, 0x28cc56e13745969a2, 0x309813a4ae0b220b5, 0x300631f891e07c000, 0x308337c0b56001361, 0x20c547e8279212095, 0x2b0c1e32c6077e92a, 0x334532408d4e343e8,
  0x339c36126297d42f8, 0x313a350964534618d, 0x3051801420c001098, 0x2fd480941660ceffa, 0x3007817c052629168, 0x26f816ac00200d035, 0x33613870c18e402fe, 0x2949167a520dfc309,
  0x27144ce02cd3420b9, 0x30035f20bb81688fb, 0x308c84141da15103e, 0x2add1bf47c205b00a, 0x24831014dfa3ab3d2, 0x24dc4cf4e6058697d, 0x22c89dba688c7e247, 0x20c449302e11fa09d,
  0x27161eeac3078c92a, 0x2be61794d14e343e8, 0x30729ce4ec17d42f8, 0x29a44c519212bb043, 0x23801be0dd86e89af, 0x2fea806403a2cd10d, 0x317e8138594d4f238, 0x31de9abc054d2c172,
  0x301f29c245cb229a3, 0x26e38e446ac6509a0, 0x253337394c4dcc52b, 0x242608818392ae8fe, 0x33261be0dd86e9362, 0x266d7f5403201c000, 0x30a30ae0de8d109b8, 0x29d40bca6e42b91aa,
  0x26860b29aac2c669e, 0x31ab8e444356cd0bd, 0x26e72989b98a566e3, 0x2110307255d1fc533, 0x29b85b30445350426, 0x31c885ec4346fe696, 0x21648e99a7a2cd1ab, 0x3194086a26dfdf0c1,
  0x256718e95992ac426, 0x231b0788c9502431f, 0x23270864f286420f4, 0x22c81651bb1352687, 0x28ff8f11a562a20b5, 0x23c547e8f120ed082, 0x24df1200b0c134b0d, 0x22ca26f26a92a9315,
  0x26958a882d566c2c8, 0x227488a0c682191cd, 0x26ec4d4c8c02ca05b, 0x303e26c89509b6255, 0x3076841400e2b50cd, 0x302d7ea420e014fdd, 0x297d9db46605848fc, 0x205a453814e62626a,
  0x224795b231c0f28cc, 0x2add1be199c4ac63f, 0x2fdc810ca48d6e3a3, 0x293c92946f8e1c934, 0x29ab1021210e20664, 0x20b5376937d23c6b6, 0x216588a0c682191cd, 0x302159789de525230,
  0x29ac49a3f70e1e3ff, 0x269535b997ccd463e, 0x2fd57edbf8a11a6bc, 0x302996940c0cc875c, 0x26c934a9add35a813, 0x330b0004644d786c2, 0x27387ea455e1e1099, 0x265e38640ca2d0061,
  0x26008d9229a5b8614, 0x29ac33588563f6484, 0x20b28a8a6b901a63e, 0x337799b9c58d2aad5, 0x26964dc1b2622831a, 0x20009930df06ec37f, 0x306f984474cd3d083, 0x26b74d6c10dfe66bd,
  0x3157922c3c213330b, 0x2fd4861c1c1fdf0c1, 0x30727f745a00c2738, 0x2fea8064038d4215f, 0x23de916400c1688fb, 0x22c905c420a0ecb37, 0x29aa37626a45960b9, 0x22774841ffa5164de,
  0x23fd908a479356b2f, 0x316131fa4de62a70e, 0x20bb3240258cbc0dc, 0x248438889bcebe667, 0x28b00232b003e10ee, 0x2ad50590b3935e362, 0x231a9bbccdce2c695, 0x237f34b26e0d93114,
  0x269e0004c986f8376, 0x300a7eec20c2c91d3, 0x329235ba6b6086ff3, 0x30c182d4109fb9021, 0x32974d7430e0e0fef, 0x29261f024247808fe, 0x22c504943f622d23b, 0x316198acb1458e0b7,
  0x265f06e98f815125e, 0x2ffc33302e8c92097, 0x295f0029d9dfbcfd5, 0x20194270c8219286f, 0x2ff533e0864038213, 0x301605502e127108d, 0x33c81914dde66e9b1, 0x26964dc1b2622831e,
  0x20009930df06ec37f, 0x2fef86085923a669e, 0x2fdd8b4420e187070, 0x3034821bfce61700a, 0x2fd47fac1c9fdd01b, 0x211b4aa83f0638687, 0x24328a925d426497e, 0x30e58331d94884b8f,
  0x29cc35e41e17ba695, 0x239a84c9ad0325067, 0x329235ba6b62aead4, 0x29af82d4109fb9021, 0x23bb940acba34f298, 0x20b9200c0ae422b18, 0x327991f4ad6095071, 0x302d26d88d09ae233,
  0x32169898b111f922e, 0x284a927ac3d26124d, 0x28a7427199527c8cc, 0x270f26e02cd36493c, 0x302c8204278df26b6, 0x302b908ac60777281, 0x32b582541c4172401, 0x24db11a135c467279,
  0x29b34a693511fb02d, 0x300384f18fce280b5, 0x26954da251e425193, 0x210b37c8c94c7e649, 0x26963500594d92539, 0x2ffc7eabf7a083230, 0x27c63271f4a2d1083, 0x27388053f75fa865e,
  0x30437f9cc2c8f7316, 0x2ff57f2bfa6037034, 0x26b74d6c2666f2fe8, 0x21f323e87c514e80d, 0x32458ab920c3e8481, 0x30ee810c1ae5250f0, 0x236282122c008cfdc, 0x293124287c20b4ac1,
  0x22192c3a1bcf9a4dd, 0x267c0018d288fc00b, 0x24272c0a16001e212, 0x2317215960c852582, 0x24de8149990e4c009, 0x242400525f022c423, 0x325c543072d71a42a, 0x24324bf047cccc335,
  0x29b3059a6ca1cab8f, 0x29091e023fa52f0a2, 0x323b166958d24c3e0, 0x20b7162824a1fb116, 0x210d0b18c9d36b2d4, 0x301e7f6401800010b, 0x31cf836bfbe00107f, 0x30a7811bf7200f11b,
  0x30708fa440606f145, 0x32488d844020851f5, 0x30757fcc0be78f27b, 0x2bb8359c3d2089035, 0x30154a810dce80692, 0x2ffa881c009fd50c2, 0x3054844c29a11f149, 0x2690094457a451203,
  0x305980fce7a29725d, 0x210d8239d1c841168, 0x28cf9a381851a2697, 0x32a87f125f023063f, 0x28ce5c610a6124fdb, 0x217b38a0aa2150664, 0x26889b18dfcfb037d, 0x31e282604342c69b6,
  0x3000587c9b6031016, 0x302f803c0d600cffa, 0x2ff97ee4111fd8fef, 0x321880f40de0db070, 0x31f58d841d6047042, 0x31f4880c92228b1cf, 0x327b853c40223707f, 0x23274dabf520253c7,
  0x30cc84dc22a0830db, 0x30ea8f2255a682979, 0x2b662102efa272422, 0x309793714e52011e1, 0x22bd34b0a6e563063, 0x22c59829a805106c8, 0x30598b442321ee6b6, 0x318798a0b0933cfe5,
  0x26bd153c0504d497d, 0x26b64db8df519805a, 0x21651bb137ccbc91e, 0x304c1938e0a1ae37a, 0x22779bd403dfe4000, 0x309f3878ffe594b2f, 0x237f0d20df4345088, 0x232734b26e24d21a6,
  0x3115269800209810d, 0x30030b1a6d84ef020, 0x274720fc2f9fef00d, 0x2fea8e944a62cd0e4, 0x31f77fdc28e01d00c, 0x301b7f2c066068fe9, 0x30a08c0461e05d009, 0x30e592e460612720b,
  0x263f4d9c8822a733b, 0x2fe290248b2433193, 0x2fdb335831e462ff4, 0x294633382ee45f011, 0x305c818bf5657e05a, 0x29b748f837219f068, 0x3143826c0ca1346b6, 0x20069454cea2b30d5,
  0x31fb23fc9465f12f7, 0x210d193a6e442723a, 0x26964dc00002160b5, 0x21112139d1884524c, 0x29ba480480d6cc420, 0x30e0000042c2c4747, 0x31e10b29aa16cc420, 0x25740b41a18a72900,
  0x29bf1c0a6ed22e381, 0x252e194275064ab76, 0x300d801bfc022052c, 0x253916742561f4ff7, 0x30e9492c8c612f193, 0x2000826043464a9bc, 0x31663a3a6e82c69b6, 0x275334e2f2cd98ffb,
  0x3093804c0652c645f, 0x2fe57f4c282037034, 0x30e47eec03dfe502e, 0x31c885ec6663ef1d2, 0x2fea806403a1471ab, 0x304188ec11c22289b, 0x2ffe7f8bf79faafe2, 0x264b0a94bd25e70e3,
  0x30cf89b41fa0d105c, 0x32ca842c4c604b26a, 0x32fa84446e613f119, 0x245986cce886fa1a2, 0x237e934a6ee20cb77, 0x304c9061f4cd2e173, 0x23274dc858d36c000, 0x3199823c598e8e9ba,
  0x2fe57f4c2f60c0ffb, 0x231e3a28c9537902e, 0x23273a3479537c107, 0x2ff37fdc59800104c, 0x31f78e94391fbafee, 0x24d37f5403201d0a3, 0x300390609de041115, 0x26e282342f9fef00d,
  0x306484a8e00f88537, 0x32198c998fd3670b9, 0x32049462cdc7bd22c, 0x266b063c8c5fe8fe2, 0x294633382ee45efdb, 0x333d980bf5657e05a, 0x303183440460b91a6, 0x26b64dba47c1b90cf,
  0x30d58a1c13606509a, 0x32f70034a2a675159, 0x323a8fd91fe4a32f8, 0x2003353816d37e213, 0x269729b0df4430274, 0x2000085843064e165, 0x316f7f9434dfe7090, 0x30218cf433e16cfee,
  0x2ff17eac52e046fdc, 0x3136812c1f9ffcfde, 0x237113bc08222a4d3, 0x26a1307aad86e48a6, 0x21f70308de64f1277, 0x275133492143f847b, 0x263d3ddca9a3ff1f8, 0x32c38913ff63a8167,
  0x247d0f8c2666f2694, 0x24f21371ec88fc7bf, 0x28fe1660b0924c9c0, 0x30768413fde01a000, 0x29c19db82e45920b8, 0x277226f14e4d79206, 0x30168f1413064e76e, 0x22777fb134e05a0b9,
  0x33d28f841da104ff7, 0x29c09cc0b0d2fb1d5, 0x24329791c587ba926, 107440511] : List Nat).map (expandReplayWord 5)

def c_S3_1 : List Nat := ([
  0x23944694bdcf91393, 0x315393426082606c2, 0x33b70628b24189204, 0x304c1939d182c49c2, 0x300c807428e2cc000, 0x2ff6269c74a1c8fea, 0x26e029a9b840bf069, 0x252f36f14c4dbe533,
  0x320c2959b70a5a6dd, 0x2ffb81f3fde01b003, 0x2fee7f4bf75fe51f7, 0x300f90ec065fe7034, 0x329a4df4026036fe5, 0x2421816cae64984df, 0x26898dbc372412b67, 0x321f90d4d8e166538,
  0x316f8a14572121181, 0x2728897cef61a70b6, 0x30687ef3f55ff8275, 0x313683f3ff9fe334b, 0x319e812ccb24d50cf, 0x21c6810c21550a32b, 0x242b0e510a4392423, 0x32fb811c6e5fb9119,
  0x339e83abfe609114b, 0x206081227040b69bf, 0x238145b8ec918e3ab, 0x227104189cc0fa8cc, 0x21fe23d15604d4846, 0x24252bf9214406adc, 0x27144e1802884e580, 0x30037f83b280b4696,
  0x323190cc64dfef00d, 0x304c193cf3d388946, 0x21624e13b2c9a6000, 0x316892ec3d2089035, 0x30008a5c08dfb9007, 0x2fec80348a20dafef, 0x320392441662bd01e, 0x26b39cf41d5ff302f,
  0x295021b9d00d24bb8, 0x3015847bfe8d20128, 0x300e851c59a0a9089, 0x2061468cd1dfd500c, 0x2fe231fa33d2f8118, 0x31df4e1999119cfdb, 0x29d589c45f4854b8c, 0x33631be85ec6fe7d8,
  0x26ff26f137138a688, 0x300d801bfc0dda70f, 0x299e8ad433607cff7, 0x31be9db442e3302c2, 0x29c647ecd7a09535f, 0x26c98919a5c6f8380, 0x308f7fd44342c66a1, 0x300e851c59a113015,
  0x29c78aea681fd500c, 0x31e28260c9ce8c381, 0x26964e20b3e031016, 0x30377f640182c49c2, 0x320392441b5fdf000, 0x305a8213f7200f084, 0x30708554219ff302f, 0x27144ce02cd3430c3,
  0x32288a5c08dd964d3, 0x303580941662bd01e, 0x2fd48b449761e9044, 0x302d84640fa029314, 0x299f7f2c3de56320c, 0x22c34becf4a3e06bd, 0x218538b0f7524c9c0, 0x27724e0c06e2f89d6,
  0x22b49ce2e48879344, 0x23273a3272031e71a, 0x26df2999b8000104c, 0x252d36e94bcdbc531, 0x21624e140f8a566dc, 0x302f803c0d600d000, 0x2ff97ee4111fd8fef, 0x308682143d206f06d,
  0x320393dc976451248, 0x329a4e242aa0b5084, 0x263f123937138a4df, 0x32081be27187029c7, 0x29c800041321d6170, 0x2b66210255883e746, 0x263c29ca400222427, 0x237f13a26e46469ca,
  0x20ff7ee80002170ec, 0x33a28a9259c296955, 0x27d888341e21b3066, 0x3127964c7746429cb, 0x295507f059269a10b, 0x31524bb85092a2125, 0x26928334b28e82437, 0x30884d41ad213ebb9,
  0x20034ab1a853987db, 0x2e721900b34cc8218, 0x30ec88a0dfc4e8324, 0x2fd5830450000104c, 0x302583f3ff9fbcff1, 0x2fd8917c036007085, 0x30118053f75fa8fd6, 0x29b80afc3ae00901d,
  0x33819978c6a67e9ca, 0x308886cc27e7452ca, 0x26953ae44460a3106, 0x272b47e2014cbc60f, 0x20034ab273413e63d, 0x2e721900b34cc8218, 0x31141be0e004e8324, 0x31f382605a21d8376,
  0x314494040da1df026, 0x2fdd917c036006009, 0x2fea806403a01eff2, 0x3060875c02a04f0a3, 0x27fe9981a85399140, 0x2fef324025a182908, 0x332f18d1a1e28b06d, 0x275c828c22213f2ca,
  0x263c04fa3f100a695, 0x201510a1eed098318, 0x205b4922b0463a9ce, 0x304c243442259847a, 0x2fdb7f111fc3d8000, 0x30037ff3f79fe2fd5, 0x305c95fc8c5fef00d, 0x301b81a40960fd068,
  0x31524bf046d2aa0fc, 0x3078872c19971e432, 0x337933382ee0cf22c, 0x24843df91f43e3136, 0x27bb31e07d4c901ef, 0x237f26fa5dcecc9cf, 0x244f84f8002099108, 0x30513878b22110b87,
  0x26b74e809e165e3fe, 0x263e3321a84cd4480, 0x2fd67ec4234d786be, 0x300480ec045fe8fd4, 0x2fd57edbf8a42927d, 0x275c819426a0d105c, 0x2484319a338f90695, 0x267932f0894cce810,
  0x292418d0c88d429d1, 0x30ec88a0dfe77c320, 0x30267ffbf7e0b704c, 0x300d801aa4206d0ef, 0x306882e4afe462ff7, 0x2fd8917c21604b07e, 0x2ff48053f75fa8fd6, 0x2fee818c01203b011,
  0x30eb7f44026033072, 0x338090a2b006c327d, 0x29510920c7a6cc9ce, 0x24374bb050530412a, 0x31535dc9a4a4d0741, 0x26900c448113506b4, 0x238c4500e2ccd60c7, 0x248110609c40d4ab0,
  0x29d038742a62c49cf, 0x291e1ffacbc4ee6b7, 0x319231e9caccbc0dc, 0x28cf4084980ccc679, 0x21ef1368188c92984, 0x2ae994d9f361dc485, 0x29d31cec5ea02e05b, 0x216229c8df23ba924,
  0x30e48b300020993cf, 0x2fe2190a72e3ef1d2, 0x2ff17eabff9fbcfdb, 0x2fdd7fdbf51facfd8, 0x2fea806403a01eff2, 0x30117fa402a04f0a3, 0x23253ea483200901d, 0x3003875bfa217b01f,
  0x305c95fc8c5fef00d, 0x29564e6c5e60fd068, 0x26a14e8cf28636105, 0x261594dbfbe183330, 0x265e4ea26c6158111, 0x26bc13a1a8459a70f, 0x322f05cc05a3c507b, 0x301d808bf51facfd8,
  0x30798df247c1b9004, 0x26338a19a54e6d09a, 0x29253508c7c59a9d5, 0x30197f8489a2112cc, 0x31539342608255009, 0x2fdb7f125d8283204, 0x2fdd7fa3f59fb0fd5, 0x20b1917c03600700a,
  0x31624e799ac18e664, 0x20099862750e1d0a9, 0x24df4eb46b50272d2, 0x291e376800ccc8534, 0x33be18d1a849002cc, 0x304c87644506f837f, 0x30ef8133ffdfbf05b, 0x221b9d5c512501036,
  0x300a7eebf51facfd8, 0x23618024076022ff4, 0x258d375c1c9fdcac0, 0x309a35b26ae4190eb, 0x29d034a9d7165c278, 0x24843199978ffa66a, 0x26480f7c6490f433a, 0x26f542c0c4842a02b,
  0x2003332275c022216, 0x26a159d12005982c3, 0x31141be0dfe77cb8d, 0x2fff7efc16e0990ec, 0x314494040da1df026, 0x26ec1e223f0134009, 0x2fd88cc4eda01b003, 0x2ff48053f75fa8fd6,
  0x2ac01b0c01203b011, 0x2fee8bbc869fcafe9, 0x303e7fbc8321d7072, 0x29d629a8a922b50cd, 0x226a4be93713164df, 0x329235ba740cd6262, 0x31be38724d1fb9021, 0x26798c918f4e5b252,
  0x29842421f364c0666, 0x265e26fa7603de649, 0x231a4bb8b3123c6ed, 0x237f13a0c91ce405b, 0x2000826059622837c, 0x29cf90643acb1a6eb, 0x309a8211ad9356766, 0x27fd29a8b0d65c278,
  0x2b3a1660b0ccbc9d9, 0x2324739016c634977, 0x216588a0df06fe274, 0x23c447e0269fe125b, 0x31989db40360066ec, 0x30cd81f3fde4190eb, 0x24dc4c5937d3b115a, 0x207959789d44d497d,
  0x26b71d19c3c7fe8c7, 0x26c484fca48ece934, 0x22cc161997c0069da, 0x33be5c69a85674480, 0x304c87644506f837f, 0x200989abffdfbf05b, 0x231f4eda34ccc89d7, 0x237c1bfcef924a6a1,
  0x2fd7805c1321d9114, 0x2ff435ec1be188ff6, 0x321493ec01203b011, 0x321a859c6ddfcafe9, 0x2fee7eabf6dfc5177, 0x320c875c026033072, 0x30cd81f3fde01b003, 0x295109241da10515a,
  0x24374bb050530412a, 0x31535dc9a4a4d0741, 0x21889024a313506b4, 0x22cb0628b24188690, 0x29d5240883156038c, 0x28fc04d0b091f82cd, 0x29d93760f1276d198, 0x2004896276801330c,
  0x315b335204e553283, 0x24dd13148f2555171, 0x281026f262cccc66a, 0x28c73e41ad93568cf, 0x23204929a853b83a3, 0x30ec88a0df06ff3be, 0x31b77f2bfa400104c, 0x2fd88bbc5624350b3,
  0x2ff48053f75fa8fd6, 0x3034818c01203b011, 0x300390643adfd101b, 0x2ac01b0c9f5fef00d, 0x32b24ed91fc3d9214, 0x297e08da5541f831c, 0x30e58332e3c865152, 0x306759b8f7a459078,
  0x273616582e45920b8, 0x26ec4d4c2666f26b7, 0x27bf23e87c49bc9aa, 0x284a48f26ae2ae484, 0x29c056e8df24228cc, 0x29dd05899944082cc, 0x33cf0b114e46f91dd, 0x2fdd7fdc59800104c,
  0x31f78e9439201eff2, 0x3027851bfaa01900e, 0x301b81a42f603f00a, 0x2fe87eb3f61fcafe9, 0x300d801c8321d6fd4, 0x23253ea3fd1fc4ff7, 0x2fde7eac076022fdb, 0x23214e5bff9fe3004,
  0x321a5c6477e6369d3, 0x29dc08890ba2b1177, 0x30ac7f7c3066606a1, 0x20fc364a6c4638687, 0x239d8bd25f8236955, 0x265c5c790ca2a4ae9, 0x3078943c3960cc671, 0x265f3be2cdc7bd22c,
  0x22cb05c8b24171067, 0x29aa37626a4d6e70c, 0x3232908a4793564de, 0x205b3509add3bc9c0, 0x327d8469af0c7e274, 0x2fd47eb3f62429380, 0x226c30a1a54e6d032, 0x21fd4530150908633,
  0x270f38d277c6e6ab6, 0x30ea81f3fc0c7e6b6, 0x30cd7fbc036425003, 0x320494641da10515a, 0x22c29db83145920c4, 0x24de4c5c6fa76d198, 0x2274350937d3c0277, 0x2ff091344206fe63f,
  0x2ff37eb3f62014fdd, 0x29de883c045fa9043, 0x30427ee40865246b7, 0x29b80af9c693bf05a, 0x30827fbc036425003, 0x2b2f13bacec4c7076, 0x20c148f0ffd2543ea, 0x209e16523f05933ce,
  0x2694402a43c1c88fd, 0x27d83539f59358169, 0x24068242c7c4fa9bf, 0x29e122b4339ff26ff, 0x227402d8c789bc324, 0x216588a0dfe790322, 0x30eb80dc0d000104c, 0x26877fbc03600720c,
  0x297e08da5541f831c, 0x30e58332e3c865152, 0x306759b8f7a459078, 0x29aa16582e45920b8, 0x247e35b0c94c789e2, 0x21651bf81808f405b, 0x3021949000021605e, 0x2fe87eb426e046fdc,
  0x307883345492aa100, 0x21f12429c5a6f3067, 0x24de376a78cf7e47d, 0x237f26e09d00b670f, 0x300d801bfc24b7108, 0x26ff4e28b0933cff7, 0x33a695bc3384d497d, 0x30dd0d5c364d4e3ac,
  0x263d10a19240129e4, 0x284f19446b8cbe21c, 0x23174268c7d0de352, 0x201410d80ea478859, 0x29e50028864024213, 0x31141bf98fc4e86a1, 0x2ecb7ebc02e0990ec, 0x300a7eebf52086ff3,
  0x2fe57f4c0c620f011, 0x30b38f23fde01b003, 0x303e8bbc73a2b121a, 0x23617f440260330ea, 0x26b74ef11fc3d8ac0, 0x30238213f72043292, 0x243d8ed1c693bf05a, 0x24df4f00c7c254983,
  0x27d284db9ce2fe9e1, 0x2fd57fe4bd21c664e, 0x22153bbc904c789e2, 0x30669a8c368dda9e3, 0x247d0f8cde60cf078, 0x29e432407bc9087bf, 0x233d10c213c00912b, 0x2649376279805a87b,
  0x22743501be49bc325, 0x2ff091344206fe63f, 0x2fd4821bfcdfacfd8, 0x303e883c046014fdd, 0x2ff7806c00dfd10ea, 0x30da83b420a2b50cd, 0x22c304d4d451fa3c4, 0x25a883c0b212f7066,
  0x28a7406c2660ce273, 0x306b922c55cd929b4, 0x25e68772ba473b17a, 0x2ac00f822c008c484, 0x231e37c93793ce362, 0x31141bf98fc4e8961, 0x26a14f280020990ec, 0x2fd4821bfcdfacfd8,
  0x2fe9883c046014fdd, 0x31e47fbc036006fe5, 0x31778e745624350b3, 0x334e19227861d503e, 0x29e31612678dd89e6, 0x207989809a92fa70f, 0x26b71d19d9c89c8c7, 0x226f4f41b1252509f,
  0x247a02d9a5090063d, 0x204e7f4405cd84060, 0x236b88d45d63648a4, 0x32bd24287da3f6ab5, 0x2b181650c953d200b, 0x237f31f89d0df24df, 0x2fd67ec3fc244d108, 0x300a7eebf52086ff3,
  0x2fe57f4c0c620f011, 0x30b38f23fde01b003, 0x30828393fba42521a, 0x30e332f1f1a083076, 0x30a98b1273d2ec145, 0x309a35b4e4526e70e, 0x30d58269a54eb9032, 0x305847e2016521159,
  0x22c247e3fb059209d, 0x226f4f4422a21701e, 0x220656f8e1519c7c8, 0x24843e6120c41247d, 0x30744538dcd56c1fd, 0x23ac45b82104e4006, 0x2b1f13ea6fc3566a7, 0x30ce7fc9bfc80d048,
  0x237c1c009d13d4456, 0x20008264f3c2c4539, 0x30037f2bfa5ff7166, 0x31e431f2775fef00d, 0x315808890ba4350b3, 0x300f7f93fce2ef1ce, 0x300c80747de3a50e4, 0x2fee821c09e146fea,
  0x30bd80fc029fbb072, 0x30eb7ea3fa1facfd8, 0x3107808c56a07d20c, 0x2fef860ccc0d429e5, 0x29e7861c2b20db070, 0x2b3712bacd44a04de, 0x24d31252420ffd28b, 0x29b118e4a213d3279,
  0x29760a025541f86c9, 0x29cf8a92ba473b17a, 0x267132e1210bcc766, 0x2ab60fecdf6085066, 0x2fd582d41e000e348, 0x2937833a29c6e6fde, 0x266449e3ff9fe2b2e, 0x263332427acec5287,
  0x2fd5842c32c010005, 0x200f5348c550b2314, 0x22190090854020213, 0x204510b00148521ba, 0x2a521af90a8ee6843, 0x25391be0e013d81e9, 0x301f000413279e162, 0x301b81a3fee2cd0bd,
  0x26ce807bfc9fcafe9, 0x31f78e94391fba9a3, 0x300e851bf51facfd8, 0x300390643adfd500c, 0x21b4805409dfef00d, 0x32128f218f93ba68b, 0x31588e745de4350b3, 0x24cb13a27a822242e,
  0x2ffc3321ca24aae73, 0x276944d0ee6718fd5, 0x20908148c9422c003, 0x28b002599213d6632, 0x2fef860ccc0d42368, 0x295507e0c70d0f0ac, 0x2b8f21945492fc11b, 0x306791641e21cb066,
  0x29c016582e45920b8, 0x26ec4d4a2946e02c2, 0x263d0291378b55198, 0x231b4268c68d6c9ab, 0x221300a197ceaca5d, 0x280f21386f88461bc, 0x2ff091344207029ed, 0x2fd67ec3f75fdcff3,
  0x29ce3163fde01b003, 0x307337c4690c57095, 0x319331fa6ce173064, 0x2ff47f14812459219, 0x20c795fc8bdfb7231, 0x2fde7ea999c17666b, 0x30687ff3fc60b9301, 0x29d4812c33e26d07e,
  0x31be945a47c1b86a1, 0x263d3ddc1e4c90933, 0x330d47e827cd2a70c, 0x305886d443cdda3c6, 0x26a11bfa7b8d19351, 0x232410c0c80006322, 0x200082643b222837d, 0x316f7f9434dfe7090,
  0x30218cf433e16cfee, 0x305a821429e046fdc, 0x307e7ff3f79fe2fd5, 0x2fd889b278032f025, 0x2fdd804c065fe8fd6, 0x2ff7806c00e4190eb, 0x26c80cc402a0ed082, 0x29d44dc057cd6e1a5,
  0x263d3ddca9a6162cd, 0x315492fbff63a8167, 0x212a90dc1fe108954, 0x20c4902454e4d0982, 0x31981614edc18a2c9, 0x29e3929937d3571be, 0x23223508df89bc9ef, 0x265e2c71d9cc9cb77,
  0x31083320c904e8320, 0x30a781180020993cf, 0x30bd80f94d4587042, 0x2fd880dc0d2013019, 0x320c875bf51fd0fd6, 0x33b1816bfde01b003, 0x31b794a1ad8c27209, 0x3031859816cc1f056,
  0x30878651af054d014, 0x306c835c1d0d7c71f, 0x297f2192e3855906a, 0x29820950c7a6cc11b, 0x206e95f1b0c567268, 0x29f03d289cc0de271, 0x232018d0c8859891f, 0x3019000413221132e,
  0x3003875c06e069009, 0x321183b4209fef00d, 0x22ca47e249938102b, 0x32f24950314e2c3dd, 0x31da4bf90c8e343e8, 0x321b4c190f463a11b, 0x26a126f9af13e212a, 0x232032f1c3c634322,
  0x2ff0913442265c274, 0x29d4808bf51facfd8, 0x30798df247d3e02cd, 0x263356b18d0d2a70c, 0x232248fa7c844a484, 0x31089970c80cbc31a, 0x29f34f848c800104c, 0x31a93509af4d6e05b,
  0x30324660dea4fa000, 0x29f430a4a96701214, 0x237d3320c906406a1, 0x3090000413279f108, 0x2fee8b7bfca1a6ff3, 0x306882e3f55ff90b6, 0x30427ee408633d0cf, 0x30a7811c2f603f05a,
  0x302583f3ff9fbcff1, 0x308589b49aa77b21d, 0x2ff98244bee373119, 0x31be48fa7ca735075, 0x300e8063faa2cd086, 0x23814f6c066068fe9, 0x2ff47eb3f60b1e82a, 0x30eb7ea3fa2037009,
  0x29f126f27bc6fe9ee, 0x26be38fc15a0f26bc, 0x27161ef2cd84b1031, 0x336608da5fc8652f2, 0x3153934260825431e, 0x3225852a7ce34d28c, 0x30749804af956f14c, 0x2273037c1aa0d906b,
  0x31738d64af4902212, 0x24dc26f27d444b222, 0x332e1900c686451ec, 0x300980c8002099108, 0x30cd81f43ae037034, 0x2b3a4c593691fb15a, 0x23de38d0fa566c255, 0x298321ecbca3b4716,
  0x211b18f84a92fe432, 0x2322165243d3ed366, 0x31089970c80c9c31a, 0x3034804c06400104c, 0x2ff7806c00e1d701b, 0x20e516183820ed082, 0x22c847e24993802cd, 0x32f24950310e2c3dd,
  0x31da4bf90c8e343e8, 0x321b4c190f463a11b, 0x265e93e1af13ee12a, 0x2fd47eb3f6211a274, 0x263480ebfa2063056, 0x30328a1c136008ad6, 0x312e8acc35651512d, 0x306c89fa29a67c846,
  0x264902da7e001706a, 0x26a035b91e8d4e6bd, 0x31797f4405ccc8671, 0x312d84d2b706f729b, 0x220023e87fc90a663, 0x29f9005c4ba09a47f, 0x20008264f3c2c4539, 0x3034804c065ff7166,
  0x2ff390ebf95fd301b, 0x31f78e94391fe4fee, 0x320c875bf51facfd8, 0x29ec1c0a7b617b01f, 0x316f8a14571ce72c7, 0x23253e2cef61a70b6, 0x2ff482e3f79faaffc, 0x30687ff3fc46429cb,
  0x3025935433e26d07e, 0x2fdc88cc08610b19e, 0x305a97dc08e0851b9, 0x2ff982404448a90a7, 0x29f28554e6a10d075, 0x30718df0b2c1b691f, 0x29f59299a853e904a, 0x29f6818c15a0f24de,
  0x26bc4fbc5a66be90f, 0x23de59b0960d7c71f, 0x211b4bf90ca5e4716, 0x27534c104a863d366, 0x31ff8a9c7e24d0751, 0x30a54fc469a54d28c, 0x28b11b1caf914f225, 0x206f13881ba0d7074,
  0x31e600309ac08c273, 0x336300027517c8538, 0x21624fda45cb222ee, 0x30038b300020993cf, 0x2fe97eebfedfef00d, 0x31938f30ca615a9f9, 0x26644fe21ba45f231, 0x32d31be89d0d406bd,
  0x2ff67ebc02e099127, 0x30aa8433fe605e277, 0x303e82d4109fb9007, 0x303788dc079fd9006, 0x30707f7c0023e9101, 0x3248836c6c22011f5, 0x30238e7c5161d727b, 0x309b820c36e0ff0a7,
  0x33ba4bcc3320eb08a, 0x328b861cf021084dd, 0x303182b1ada722937, 0x304481ac9e52103bf, 0x30257f8bf564b30f4, 0x300d9a74906425003, 0x2658897c1da104ff7, 0x266a3bbcc3675a695,
  0x212e4ed06311f83c6, 0x28fc88e0b2413a982, 0x335f934442e0122c2, 0x205b4fc4a322d3153, 0x26a0332a7f4eaf1a6, 0x210b193058ce2a37d, 0x3248836bfbe000000, 0x30924ea05eced8662,
  0x237d13a1a813fc6aa, 0x302f000413224f2d3, 0x2fdc803c2aa10cff9, 0x2fec80340fa0b5042, 0x31f4880c0de23701e, 0x31008fac1c1fdf000, 0x30eb93dc9220db1b0, 0x307f853c08e39f145,
  0x3075845426e0830db, 0x308426ecee92f30cc, 0x3035920bff21873c0, 0x2ff17eac9661e9044, 0x2ff7806c00e053025, 0x328b7ea3f59fb11e4, 0x303182b1ada722937, 0x26bd4fe44bccca9fd,
  0x202334a9d7203b3ad, 0x233480219a8eee876, 0x29820972768318666, 0x211f4eb060606509a, 0x30098be413623897e, 0x31535c790ca4d101b, 0x31a659b8f7a5190e5, 0x28cf40809bd3d133d,
  0x26a135e9c693fe7c8, 0x2ff09d21c3c9be274, 0x29df9463f51facfd8, 0x205b4f9c15a34c6b6, 0x237d5c999ad400757, 0x218c000042c2c6325, 0x243d88e260825c9da, 0x26a135ea804d28772,
  0x2ff09134b4c6fa274, 0x30078554219ff302f, 0x300681f416a084fdc, 0x310181bc46e03cfec, 0x31f58383fbe0011f4, 0x327b92441b6361100, 0x30a7811c73e28b0eb, 0x308a84dc1061b707f,
  0x24dd9dd25e6199075, 0x2ff7806c00e781084, 0x3035920bff21671e4, 0x2ff17eac9661e9044, 0x271a4ffc832053025, 0x22153bb99ad4011da, 0x284f10c80b50f633d, 0x29d40bd9db0d04664,
  0x237d332a808d55092, 0x2000085858c64ab8d, 0x242a4ea05ed2f8116, 0x237d5019a421ee76c, 0x302f000413224f2d3, 0x2fdc803c2aa10cff9, 0x2fec80340fa0b5042, 0x31f4880c0de23701e,
  0x31008fac1c1fdf000, 0x30eb93dc9220db1b0, 0x307f853c08e39f145, 0x3075845426e0830db, 0x308426ecee92f30cc, 0x31e47fbc0360073c0, 0x325987a411206b0b3, 0x2fd8920c095fe2fd5,
  0x312f332a809fa8fd6, 0x2b9350019a8eef3ad, 0x31a635b277e519153, 0x26a04ff419620f104, 0x32b85022778d7aa01, 0x30ca0004e904e86a0, 0x26568a741ae0e9087, 0x248013509c0d7aa05,
  0x22743500180cc805b, 0x31797f4405cc92671, 0x28cc1bd3f5206329b, 0x270d139211890a663, 0x312796989d0d40a06, 0x302f1bea80c00104c, 0x2fdc803c2aa10cff9, 0x2fec80340fa0b5042,
  0x31f4880c0de23701e, 0x31008fac1c1fdf000, 0x30eb93dc9220db1b0, 0x307f853c08e39f145, 0x3075845426e0830db, 0x308426ecee92f30cc, 0x300d909400e1873c0, 0x30f482240d63c8ff7,
  0x3015847bfea69d259, 0x2fd47f43f59fb1089, 0x30768413faa01900e, 0x2937958ca2c70065e, 0x307987ba42077eb2e, 0x26653314411fcb279, 0x309a02d4091409031, 0x2a058acc35609b032,
  0x23c69869a54eb86bd, 0x22c247e0b2413a8fc, 0x30fe896c5a66bf10b, 0x28a699f211a2e512e, 0x200b8a741aa0d913f, 0x237c350a5f0700a07, 0x308f7fd46aa77e325, 0x26b28014152113015,
  0x2fea806403a1469a8, 0x2188833c14604f357, 701189203600] : List Nat).map (expandReplayWord 5)

def c_S3 : List Nat := c_S3_0 ++ c_S3_1

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem seg3 : ∀ a, EntriesSat a c_B3 → EntriesSat a c_B4 :=
  checkSeg_sound c_B3 12 c_S3 c_B4 (by decide +kernel)

def c_S4_0 : List Nat := ([
  0x32d34c18e04e36a08, 0x29da0c7c76800010b, 0x2a0934a4470ee443d, 0x270f26f89d0d4271a, 0x2fd7805c1eccbe63f, 0x26b64efca304eeff6, 0x29de8824698d7a9ff, 0x271b3322828eae05b,
  0x33bf19294e46f86a1, 0x2ffc739c7e8216168, 0x300786641d5ff302f, 0x2fec803426e046fdc, 0x304481ac90611501e, 0x30257f8bf564b30f4, 0x287519625f422b029, 0x2a0810c8084700a07,
  0x2a0b3bbcbd275a983, 0x29bf38a8df04e89d4, 0x308f000449d3729ad, 0x2fea806403a147089, 0x2a0c3444d8c6fe7d8, 0x2000826449e5a6274, 0x30867fcc0bc6faa03, 0x305a8213f7200f0aa,
  0x311b80f3fb200d03e, 0x2fef80047d2203037, 0x306d8d844023eb070, 0x31cf8a2c3ae4f7248, 0x304186dc1fe14f023, 0x297986641d611509b, 0x30039e042109bb3ba, 0x3054859c791fef00d,
  0x2a09350281a02affa, 0x297c08b199141471a, 0x30f73b610a93a8a0b, 0x304c893cb4d41a690, 0x301e7f6401a07c000, 0x30008fa440606f11b, 0x2fdc803c7d60e0fef, 0x3248836c6c2201042,
  0x30238e7c5161d727b, 0x309b820c36e0ff0a7, 0x30cc83abfe605f08a, 0x30869a71376774979, 0x3084861bf51facfd8, 0x22745064f0215505a, 0x26b73ab22c0097255, 0x328b59789dcd42368,
  0x20008264f3d41c937, 0x2fd67ec48321d7166, 0x300680005893f6fd4, 0x2fec7f7c0be00f035, 0x306d8383fe5fb9044, 0x3023821486203d037, 0x31cf8fac6c210d075, 0x307f8fa4406491145,
  0x30db93dc29e20111b, 0x308a866426e5e3041, 0x2b67210a55a682979, 0x26b6309c25ca72a0d, 0x22bd9829a80511294, 0x2a0f467c1662086c8, 0x24de2c71c55d94165, 0x2fdd7f9427864c697,
  0x33b129c27ea572fe9, 0x271531f284053901f, 0x23260b41a5c9bc58e, 0x30b17edbf8a13c10b, 0x300680045f82caa0f, 0x2fdc7f63fbe05f007, 0x301e81bc1b60e0ff9, 0x31f58d841d6047042,
  0x31f4880c92228b1cf, 0x327b853c40223707f, 0x297984543321370db, 0x269738a98fc2c4a11, 0x300c807428e354586, 0x2fdd7f947ddff6fea, 0x26889b1c4d257300f, 0x30eb0004130e8ca12,
  0x30e481f3fde01b003, 0x24df94d283a3a5166, 0x31b7904c0b4b1e2e2, 0x21625089376774a10, 0x2fef817c01e00d000, 0x306d8383fe5fb8fec, 0x3086811c10a03d037, 0x32488a2c73e3eb1b0,
  0x310088dc1fe3e9101, 0x3182978c36e4f70a7, 0x253834494de414421, 0x30b44e2c2aa0b5084, 0x313950943ae07cff0, 0x2b66210255883ebbe, 0x231b082c7842c49ba, 0x232947f4f28642108,
  0x300029ca400222427, 0x326e82a400a00cffa, 0x30fa831c1cdfd8fef, 0x31b080f40de0db070, 0x210a86dc1fe2031cf, 0x269614dc3aa12e63e, 0x231a088a8504933c0, 0x310d5b30c9064c530,
  0x295621346ae3910bd, 0x32e918f959c63a566, 0x253018d2854d0f3ca, 0x210a8e8ad98648326, 0x3197837285217a000, 0x31ce8a0418205c957, 0x23265c3a858d0f158, 0x200008547456cc324,
  0x211018d28565d7100, 0x324b2158444aca97c, 0x2b661920c98634a17, 0x2a1585e80002151d1, 0x232336aae30544530, 0x2956213044249642c, 0x231b50c0420640615, 0x295708280002151d1,
  0x324b215c1192f8110, 0x206002d9978d6ea19, 0x2fd884689d0d7c6c2, 0x309a7ea3fa2062fd6, 0x328a99d450e09b032, 0x247f928cbe25ee614, 0x232750d084e4751fb, 0x326b0b28dd8c7c539,
  0x2fd87eabf6dfc4ff0, 0x3034804c065fe8fd6, 0x300f7f93f95fd301b, 0x2fea806403a147166, 0x2ff7806c00e168fd4, 0x3187817406a08d0be, 0x3181849c82e141180, 0x32208a9ccee1cb25c,
  0x322c02d270e327011, 0x20c795fc8be463204, 0x306882e199c17666b, 0x26b750ca47c1b90cf, 0x2b879ae0ffd65e277, 0x21a24e7467e456605, 0x32690d30dfc34837d, 0x21651bb18f8a72a1b,
  0x2fd57edbf89fe126b, 0x2fe985a3fd1facfd8, 0x300980c8c6d430fe5, 0x3166807bfca037034, 0x2fd47f5403201d0a3, 0x2a1a80fbfde01b003, 0x304685b8c9142e327, 0x30a08c0461e05d01a,
  0x30e592e438e12720b, 0x319382e4bd22a72f3, 0x2b371ef0169387219, 0x322f867c8c60d128c, 0x333d980a47c1b9131, 0x227735ba8660231a6, 0x322b9ad4d707feb2f, 0x21a41be868939d19f,
  0x253850e49a434c37f, 0x30037f849ad3a8be4, 0x31938f340e5fef00d, 0x274650ea1ba45f231, 0x300385a00020f6162, 0x31d28b34391fef00d, 0x2ffb851c03a018fea, 0x300f7f4bf75fe51f7,
  0x253850e0c6d430fe5, 0x31348f218f943701f, 0x210d216409e167363, 0x281229b8a9a4cf00a, 0x30c750b8c9cad6325, 0x30b4765bf5e01707b, 0x21653542efa272a1d, 0x2168343163c5c31e1,
  0x29cd35ec4386fe573, 0x28e93a29d62171132, 0x23823368e04ae8767, 0x21953a88588a70917, 0x301f91c8444afc765, 0x333619198f864263d, 0x31f24ab10925d101a, 0x21364b090492ee450,
  0x231f09c0c7426e31b, 0x329c9441c0464e10c, 0x2a200b8482213a63e, 0x326f38a0e0442865e, 0x2ff17eabf6dfc4ff0, 0x300d801c64dffcfde, 0x306882e4afe462ff7, 0x3301917c86604b07e,
  0x30637fd431c9ba913, 0x2fd8848c0560e7002, 0x29d448f8371fe8fd6, 0x293a8df02cc7f46a1, 0x275c31e9eee0f2648, 0x23c6986a3f413e695, 0x311431f0c98edaa21, 0x2fe294e058a53b07b,
  0x2ff47eb3f61faafdb, 0x31038013faa185015, 0x3089853423e292ffa, 0x2ff7806c00e169054, 0x301a85404450e1092, 0x268838aa82c6fe7d8, 0x323138b9bda326380, 0x305c33382ee57f22c,
  0x267932f288226d068, 0x271a1f424a818e66a, 0x277221fa76831f1da, 0x263e1932888d2911c, 0x301f7f849aca72324, 0x2a183b6a8861690bd, 0x321e1bfa88d42e31b, 0x2ffa82a000277e274,
  0x217c5f2c9b0fb1015, 0x242b4be0461fca6bc, 0x309d8998e04e36a24, 0x277221fa76831f1da, 0x292a38a2894d2911c, 0x2fdf82dc1ee6d0926, 0x2ff7806c00c43afff, 0x266705dcafe463193,
  0x31368344170cd60c7, 0x232431f28994410cf, 0x3015863bfc24d6539, 0x2ffa881c009fd50c2, 0x2fd8844c29a11f149, 0x2a2294e3fd2168fd6, 0x2a2308641ba0f5377, 0x322c38b9bd870115d,
  0x2714512c810e36a24, 0x317d21643de1672b1, 0x23261be89d0220a27, 0x30907f849aca72324, 0x30029d0415218effc, 0x3015920c505ff5121, 0x2fea8610dfc2e5208, 0x30299938e051fefd5,
  0x219684b3fa1facfd8, 0x300d801ca995d1303, 0x30b38f218f944cff7, 0x30bd80fc84a1d503e, 0x30007ee401dff302f, 0x315a866c2d1fa8fef, 0x276c216411e15901a, 0x320084925dcc11060,
  0x312f971c16a151215, 0x266a3bba1d80473ad, 0x21814ed0630ccc334, 0x301b804c5f22389d6, 0x30e58a9c28230120b, 0x26b64efca30634647, 0x30569c0acdc7bd22c, 0x310b818c6585849c0,
  0x24de4c5cd7e1553b6, 0x31a699e9a85413169, 0x29f8819426a537107, 0x29e88269a5535a6bd, 0x2a283e4233d02026f, 0x309d3a30ca064c111, 0x237d514a1c0ed876e, 0x2ff093594e4648326,
  0x2a267fbc0360070c7, 0x301f85a42ce3c863e, 0x242c08641b94510bd, 0x3015823a75627117d, 0x30547ee401dfd50c2, 0x2fd47eb3f61ff5002, 0x31419d04486411090, 0x21721c0a3fdfaaffc,
  0x2a27814cc9e48237f, 0x27564bb98224aa274, 0x29df971c16a42a6b7, 0x243f9d6c76a25e71a, 0x218c9a219a8eee772, 0x232419328a8d6c9da, 0x300d801bfc24d6539, 0x30b38f218f944cff7,
  0x30c280ac31e17b01f, 0x31497fd440e004fea, 0x2a2885a3f59fb1054, 0x31388be90b021906e, 0x2a0b9b18df54529d5, 0x270f515a5ce6ae274, 0x271a3611af89be274, 0x263d32499c4cc8667,
  0x2fd87f84e91ce465f, 0x2a0935b277dfa8fd6, 0x309a883c0c60ac6a1, 0x28108acc35609b032, 0x226e3e41af540a8cf, 0x270e51627a0d2a75c, 0x2ff093594e464e4df, 0x23fe8983f7200f0c7,
  0x2a2d13c1ad8c0ab2f, 0x2ff093594e464837d, 0x263e5133fde01b003, 0x2a2a85a42ce18f1e4, 0x242c08641ba0f5377, 0x303e1c0c2fe27117d, 0x2fea86140564250ea, 0x2fd87fd425a005054,
  0x30908ad4335fa8fd6, 0x32a68a0ce82243208, 0x2fd57fe4b8cce0196, 0x3327897c9046fe172, 0x277743b008e0533ad, 0x29da0c6199866866a, 0x30098be44713ac181, 0x30a08c0424e41701b,
  0x328c99dc396441153, 0x298b9db0b0938122c, 0x26b64ef9c394584de, 0x2a2e328c4104e8a2b, 0x30c77f849aca72324, 0x31038013faa185015, 0x2fd67ec4152292ffa, 0x2a267fbc0360070b4,
  0x337751542ce3c863e, 0x317d21604320dd07a, 0x237d5168e0617f138, 0x2a2f4b9cd5c4e8a0b, 0x33bf1928df12f8380, 0x30027f5430a02a000, 0x3089847c525ff5103, 0x253919328c140f1de,
  0x301f19228b9fe126b, 0x306e51442d218f0bd, 0x2a2194e44752af197, 0x2a2f92e461d2fb190, 0x271b5121c5cdec380, 0x2539518a89640922c, 0x30c280ac31dfe126b, 0x31497fd440e004fea,
  0x2fd882a422614d08f, 0x2a3019228ba168fd6, 0x256a85f14d4dc2326, 0x329c7fa406a23a111, 0x271737b0e022baa23, 0x2a2590248b0e36a24, 0x242c4ea282d7191df, 0x22cd5191a421ee76c,
  0x2329856a8c5fe126b, 0x2a3343748be01b003, 0x33bf3a314e0e2a63e, 0x2327436c0e400010a, 0x31c88cc84320dca28, 0x2fdc803bfe605f1ab, 0x30548614055fd9006, 0x2fe27ea3f59fb0ffa,
  0x2fde7eabf6e538ff4, 0x2fed936282dffcff1, 0x31878170c6d43076d, 0x305c84bc38c648a17, 0x301d808c1a0d7a2a7, 0x28c8812c01206307e, 0x325092012151786b7, 0x27cd31e9cb632509b,
  0x3305975255420026b, 0x27b2878229ce53099, 0x2ff09358df54692dc, 0x300329ca8c605f0c7, 0x331b98ba8c9fef00d, 0x2327436c0e6168714, 0x2fef80004320dca28, 0x3341519c18208f0ac,
  0x30a88494aa2400325, 0x300737f0c266d3363, 0x300687540f8e1c306, 0x253514d4666781361, 0x31c88d5bf71fd8ff9, 0x2fea8614054a6c646, 0x2fd87fd425a005054, 0x33a0890c822120fd6,
  0x32e3338065a54d141, 0x21727eabff0d908da, 0x33278b444be48237f, 0x277743b008e0533ad, 0x29da0c6199866866a, 0x30098be44713ac181, 0x3180905c06ce362f8, 0x2a2b35f8ab0d862b3,
  0x31839814a760f71e7, 0x31f9963481651f080, 0x2fd882a3fbe000379, 0x2ff7806c00e168fd6, 0x23274368ca615aa31, 0x304785604320dca28, 0x271498dcc5d465060, 0x32a89000c96682a33,
  0x237d51a4d8e151092, 0x2a364b9cd5c4e8a0b, 0x200083d94e639a111, 0x31e7863c6ae39101f, 0x30c280ac8a64b10e0, 0x304481ac40e004fea, 0x30063b21a557b86bb, 0x3000847c525ff4fec,
  0x300384b422614cfef, 0x256718e9599fef00d, 0x32c14ba911632831f, 0x213419083d06360f1, 0x23283439c85128323, 0x276d4988fd470219a, 0x29a99574cc604e6ed, 0x26bc1bfa8dc2d0695,
  0x308d4dca6b537e274, 0x211051c05f13a87d8, 0x300b83d94e464c63e, 0x31e786389d60aefd7, 0x30c280ac8a64b10e0, 0x31497fd440e004fea, 0x30b482a422614d08f, 0x301a99b3fde01b003,
  0x319392e461cedaa21, 0x2a37980c8be463219, 0x2a2438b9bd870115d, 0x2a39512c81245871b, 0x329d83d94e464c111, 0x304481abf7200e162, 0x31947f7c001fd9006, 0x2a36900cb052aa41e,
  0x253919328e8e02324, 0x30e08f3858a53b07b, 0x2fea8614056453258, 0x30548a4bfea207002, 0x300d801c2d1facfd8, 0x2a3808641b9472ff7, 0x317d21642ce3c863e, 0x22745058e0617f138,
  0x329d83dca792e7357, 0x322992c43823ce162, 0x31038013faa185015, 0x308f8a4bfea089035, 0x30b484b4225fdf000, 0x252b36e0c9947501f, 0x26e12999b80a626df, 0x24248a0418217c535,
  0x2565960c65022124b, 0x23252b54b9a5d231b, 0x265e390a250d420f9, 0x31cd08628f0334380, 0x303900004282c6538, 0x2a3d31d25f4c83267, 0x26bd33219c4c926a0, 0x2fd67ec42344e927c,
  0x30a54fc40c60acfd4, 0x3074364217914f225, 0x2a3e32b1214cc706b, 0x24df3610b0ccbc664, 0x2ff09d4cef822076c, 0x210c51e4a7a18f0b4, 0x30547fa3f59fb1187, 0x30fa93747861c11e7,
  0x307380145a66bf10b, 0x26bc4fbc1e637d198, 0x303182b3f50a6e2a7, 0x229f2988a88a662a3, 0x2fde7edbf8a05c52b, 0x300081cbfc5faaffe, 0x26be38fc171fd0fef, 0x23de83f2cd84b1068,
  0x30854eb061604a716, 0x22aa850460203717c, 0x231e3a28c7423652d, 0x24142979b512c20f3, 0x264814394d0d12b70, 0x313642c0c48cce2ab, 0x2a3d8dcc46442e011, 0x314c912c2953e66a0,
  0x306c835c1d257cab7, 0x227303789c40dd06a, 0x22743611ade6d47a5, 0x30567ea3f59fb108d, 0x32be453c89614a3a4, 0x206f835c1d118c3a8, 0x22c332f2900c28273, 0x21103b6137cd842cc,
  0x2fd67ec3fc27533be, 0x30e08f3c00a18eff4, 0x3198839c9ba53d1e1, 0x2a3c85a4daa0f31be, 0x26ed7edbf8a30e10c, 0x266451f48a64b058d, 0x25345208a94a687fd, 0x26a70301990c9c6bd,
  0x2e721921b08598b1f, 0x200002f0df0b18274, 0x25547ea3f589ba27b, 0x2add101ab1cff8484, 0x23b095f017214a3ad, 0x227103723306fe8b6, 0x2a424234d284e606f, 0x21104be18f0c90535,
  0x300084e8ca239a10d, 0x2b65147adc450efef, 0x31cf4aa1be52c0414, 0x265f332290ce8b07f, 0x26c21662c7cd4e060, 0x23269df043422097c, 0x305b9df8df065058c, 0x221b9d5c4d5ffefdf,
  0x2fd47fa3f59fb0fde, 0x319283418f4e5b05c, 0x31ca921a138ee5242, 0x21bb972c5c62b737b, 0x2649189a9bc3caa69, 0x27fc29aa908c9e354, 0x205b1d69af5482ac7, 0x271a166291000301d,
  0x33a99df0440ed84df, 0x20c41658316408ff0, 0x30c785a469a5182c9, 0x22a38c3843147929e, 0x252b14f94c4544533, 0x2fd87eabf6dfc502e, 0x30e08f3c151fe8fd6, 0x307380143ea4dd1e1,
  0x30392c69bb6123015, 0x300d801bf52453258, 0x3198161250a0ecff7, 0x316983ccd7e37d10b, 0x330c52041366d5056, 0x25351529991486009, 0x2813954ca0e0532d2, 0x323c95545c62b666a,
  0x255433319a89ba262, 0x30241caab8842a484, 0x206d4698e4e06405a, 0x26be4082338f9026f, 0x218538b0f7966c258, 0x30a08c0406e2f89d6, 0x211b29b8ab0a5a2aa, 0x231e3a294b8d1231d,
  0x31cd4be0b3548a6d4, 0x292118ea4820731d0, 0x276c26fa918e8a31f, 0x329e7f84ea677c110, 0x297d919a8f218f0b4, 0x2533151c61c59aa45, 0x2fe22958a7ca622a2, 0x2ff17eabff9fbcfdb,
  0x31e782a3fd1facfd8, 0x300287d49ba3c30e0, 0x2fd47f6401a073073, 0x30768413fde01b003, 0x311c4ed063ce34a44, 0x252f158c24e417009, 0x20fc18e1d1463e12a, 0x22c948d25f8236955,
  0x32ea2969b4459691d, 0x33af16123f0edc433, 0x33b0885c6612560c1, 0x30649afc6f96743ea, 0x23de8b4c1e4d84263, 0x333d82b14dc566b37, 0x228f3328a94a68689, 0x302583f41a20b863c,
  0x271f35e27dccbe72d, 0x326f1661374e34a47, 0x2fd57ef3f6dfc4ff0, 0x31e1870479e0a90c7, 0x307380143ea4dd29e, 0x2ff7806c00e123015, 0x266b1314812519076, 0x294216583145920c4,
  0x335f8df442e3302c2, 0x326181819384f7252, 0x319200146b5027085, 0x2a8619929b86a9242, 0x21e58e5490d09c772, 0x200a9bd909c39842b, 0x21103b62920384424, 0x30c785a3fc27533be,
  0x2fdb7f1043147929e, 0x31e1870479e0a8fd5, 0x3002831bfea1f526e, 0x2ff7806c00e073073, 0x22cd522c0ba0ed082, 0x2a4726e27149bea46, 0x300988e276831e71a, 0x231c3a28c7c255093,
  0x291d164a4692fc11b, 0x22c247e1db88662cb, 0x31be9d8442e3313af, 0x264e13dc94a0c935f, 0x2256930c0c166e3de, 0x329d83dc734e28a49, 0x31e1870479d359395, 0x309180ac18e4dd29e,
  0x31937fbc036007039, 0x20ac164a53c596943, 0x232149144ee4622c3, 0x2921191a48c63a920, 0x2ff09d4cef94952b2, 0x326e94f47861c11e7, 0x2a4908628f21690c7, 0x289c7f2c3de562714,
  0x2325088a92d490111, 0x304481abf7200f09d, 0x31947f7c001fd9006, 0x2701900cb052aa41e, 0x329e7f84ea4c7ca4c, 0x323452542d218f1e7, 0x306e525a55e53f137, 0x229b5b3109212e10c,
  0x2ff09d209d0e34a4d, 0x31e1870479e0a90c7, 0x307380143ea4dd29e, 0x33c087540fa0c6ffa, 0x2fd8848c056425003, 0x2ff7806bf51fd0fd6, 0x26b64efc812519076, 0x22cb0628b241891a6,
  0x3031161250a6d5056, 0x335f819442e09b107, 0x30fe896c5a62b30d5, 0x28a699f211a2e512e, 0x200b8a741aa0d913f, 0x327c35f1990cbca4e, 0x2fd47eb3f6211a274, 0x2a4f38f9af13ef056,
  0x31ae73918f4cbe003, 0x201d10c807109c320, 0x20020042940e5621b, 0x200033219a800c214, 0x287b19e886109f029, 0x327c35e816d4a202d, 0x237a87f40c80011a9, 0x28468b945661aa8cc,
  0x26be3241938d7aa52, 0x2fd7805ce904e927c, 0x2fe8818c1584eeff6, 0x3225852a9444de71d, 0x3393350281156f14c, 0x227346641aa0d9074, 0x22745299e944e2064, 0x31e70b14a760f71cd,
  0x30039374a7a3c30e0, 0x31e431f2931fef00d, 0x2a3c85a3f961ef2b1, 0x22a22998a8e30e10c, 0x211144e14ac53e531, 0x307380143ea0a902e, 0x33c087540fa0c6ffa, 0x2fd87f6401a073212,
  0x2a4d83b4209fa8fd6, 0x300988e276831e71a, 0x212a2978ac612720b, 0x295507e0c70e8a31f, 0x291d164a4692fc11b, 0x243397514b4da22cb, 0x20c19d78b091f876e, 0x23ea9d8442e33092b,
  0x22638324d7e37cb3a, 0x2b371ef45a60f26c2, 0x268999ec158a6e2b3, 0x2665152b9cc9a4534, 0x2ffc3358ac8c7828f, 0x265e5270854eeefd5, 0x23280042940006a4f, 0x284d18fa1bc6a484f,
  0x221b01d48f0c929e4, 0x203e10c0014426014, 0x26bd529193c6b085e, 0x28d21c8c0ca00901d, 0x315986ac3f95c4392, 0x317224288504da06c, 0x286f52a16244dc006, 0x31ae00310b001065e,
  0x2a5e190800a35a34d, 0x21c421187054fe34c, 0x24250ee90ac38a429, 0x284f52a802884e1de, 0x201c10980665bc86e, 0x20053322958cf8219, 0x284f0000020428002, 0x2a57010a1d4658218,
  0x200610e10b001065e, 0x284f52aa1bd4a91ae, 0x2a7f1a70012258320, 0x21de21287754bc325, 0x24230e090ac3c0427, 0x31cd52c00288521c4, 0x30e08f3858a53b07b, 0x300d801c9ba53d1e1,
  0x32b18f218f9498ff7, 0x300287d4151fcb0f7, 0x30ea81f418dff5073, 0x2fd67ec40e64253c0, 0x2a3c83b420a168fd4, 0x24cb13a294d2fb233, 0x2fde7eabff24aae73, 0x26b73ab19794af38c,
  0x321148f0ffd65e277, 0x231d48e8b291f902b, 0x28fd52c9d1463e91e, 0x300d00023f85982c2, 0x22c904ec1da104ff7, 0x2ff09d4a96a76e09e, 0x31e1870479e0a90c7, 0x30637fd43ea4dd29e,
  0x2fd47eb3f620e7002, 0x303e7fbc0360070b4, 0x263e52641da10515a, 0x33c0958c3aa4251e4, 0x313791a2961fcb0f7, 0x309708641b949652f, 0x30e335e8a9e30f02e, 0x224a13a9ca166a250,
  0x301d8089c6949a4d3, 0x300988e40113b418f, 0x2b3b1319b0c56720b, 0x29c016183052543ea, 0x29d60c29c587ba926, 0x26bf156460203717c, 0x23c647ea96566e257, 0x3099453a03663ab0c,
  0x3245597a4f20d7074, 0x32b748f0ffe1dd0f0, 0x22ca47e1a9c75902b, 0x2406487839163e27d, 0x2fd7805c1ec9bea5b, 0x30c7193296890f115, 0x211031e4a7a089035, 0x285e9ccc5ea5492c1,
  0x265c5748e740b5024, 0x2147900bf7200e671, 0x295520f3fb200c6b7, 0x31947f7c000d2a103, 0x30e08f3bfe8d420f9, 0x3073801418e4dd1e1, 0x3003848c05620b096, 0x328b83b4209fef00d,
  0x2b2f13bad044dd30d, 0x23f747e0f192103bf, 0x209d93ca4787fe930, 0x28fc9088b341a62c9, 0x3054863bfc24dea5c, 0x326e94f47861c11e7, 0x30637fd41ce0050fa, 0x300326e27149bea5b,
  0x2fe87eb3f6205b00d, 0x263c82240d464ca5a, 0x33998bd4a92582110, 0x2ae91ce816a04885e, 0x25e60038d20ce265c, 0x2fde7f8bf566fa484, 0x2ff7848c05650effe, 0x32e032f9df20ed082,
  0x2b2f13a886c03b338, 0x2a59815c84523c3ff, 0x2b0c1e30b291f88fd, 0x2b181dfcd15212095, 0x201632408d509a31f, 0x221437aa16462e217, 0x30c781f3fc237e010, 0x30e08f3c152004ffa,
  0x3063839c9ba53d1e1, 0x24dc4e2937d4b70fa, 0x2eca9b5a97a774a5c, 0x303e7fbc036006ff0, 0x31b7904c0b61191bf, 0x2a5f171163941efe0, 0x2ff07650c98a6c169, 0x300d801c23237f03e,
  0x316585c492621cff7, 0x266d2c715547028ff, 0x237c1c02980dde382, 0x30611c1435c6f4163, 0x3027844c05611effa, 0x31394d22efe344173, 0x2ff031f0c98a6ca61, 0x216552f42c5fb6fe2,
  0x300d801c23237f03e, 0x322392bc2014beff7, 0x2a6094e45fa146379, 0x237e2aaced2494380, 0x3249887474215c173, 0x266d1c0a3fe2cb0b8, 0x210c5319bc26d2382, 8547] : List Nat).map (expandReplayWord 5)

def c_S4_1 : List Nat := ([
  0x3267000042864c538, 0x22cb532292c648a3c, 0x291d7ed4e592f8324, 0x2a653a28c7d23c31d, 0x300d801bfc059491f, 0x2ff7816c23237f03e, 0x28fc815c8460ed082, 0x232613a197c586a66,
  0x2fd57edbf89fe063e, 0x2a5e85894d94c3030, 0x29005b30a7237e165, 0x300d801858a0ef16a, 0x3209816c23207cff7, 0x30a38074031fd51b7, 0x30f79588e014c129c, 0x3187086298e168fe5,
  0x300287d4150d7a2a7, 0x24dc4e2c18dff5073, 0x335f13525f6217012, 0x2061466016914e053, 0x205b1b899384f68cf, 0x225696dc9840ba37d, 0x27161ef1af8712b36, 0x24344eb061571c2ac,
  0x23245339a462f876e, 0x2fe27f818f864c274, 0x31bf0b2a97a162fdb, 0x29005b30a70a6ca61, 0x300d801858a0ef16a, 0x3209816c23207cff7, 0x30a38074031fd51b7, 0x30f79588e014c129c,
  0x297d919a98e168fe5, 0x2ffa839c00a1f5054, 0x2329374137138b063, 0x2a65165a9920ed082, 0x22c3533494a37c91f, 0x291b18ea4685908fc, 0x200848fa9a0e8a31f, 0x26f93769374430003,
  0x303e806c00dfe0e72, 0x2a65908c0b61191bf, 0x290904aa3f54b22ca, 0x334558c0efd6183c6, 0x27bb4260c60c90235, 0x232613a29a402a214, 0x30b17edbf89fe063e, 0x2536530c6fc2caa5e,
  0x30778b524016cc29c, 0x303e7fbc036006162, 0x2fea8dbc82605b08c, 0x2a6094e428e01d00c, 0x30b47f2c3de562380, 0x30fa82a25f6466a63, 0x29c5831bfea0e7002, 0x2ff17eac24602a4dc,
  0x305c8718c914cf0cd, 0x24db126c1a166a24e, 0x2a6810dceae28894c, 0x22c3533494a37c91f, 0x223d47ea964c7a72b, 0x2eca13aa9a878cb0d, 0x31bf81f4036006ff0, 0x30768413fde05b08c,
  0x25ae16496b45865aa, 0x23270b114e54d73b7, 0x300d801c93237eff0, 0x3209816c23207cff7, 0x27201faa4c12971b7, 0x30b35cc0afe03f0b4, 0x276c216406a48d0dc, 0x30923a31088ef044a,
  0x26868f08594d590e0, 0x31328870e04ae8168, 0x266d1c186722cb0b8, 0x30037f80c9c2c4a6c, 0x308c8dfc0f9fef00d, 0x316a535c6de41302d, 0x2a6d9b647fa611077, 0x2fdb7f13fc0c7c539,
  0x232653489d54d50b1, 0x2ff7806c00c2c4a6c, 0x3209816c23237f03e, 0x2ffa881c00a5391b7, 0x2fea861429a02b149, 0x2fe587bcac4700a60, 0x242c86e42ce03f0b4, 0x263e5371a1648c10d,
  0x303e7fbc036006ff0, 0x31b7904c0b61191bf, 0x227553542c5fb6fe2, 0x232947f493064ca69, 0x30027fd26e2604a6c, 0x31038a4c30a14d29c, 0x30f79588e014c0fea, 0x211031e14e54dafe5,
  0x2eca5379db8e8e427, 0x2a5e7f80c98a6c162, 0x238053841dd4be165, 0x21621bf1af46f8665, 0x23823908000214b99, 0x313208895f82d065f, 0x312a538912a47301a, 0x30dc80fc6fdfe0326,
  0x308c81f3fde01b003, 0x27201faa4c129702d, 0x320931f29b97302bf, 0x24b776529be1691b7, 0x26bc92a136278a05e, 0x232e1be935800c4b3, 0x25873760e014e0664, 0x2a7235485a14233b4,
  0x2a717f84175d94380, 0x3205947c202307302, 0x30968530de63f32c6, 0x308c81f437203f1bf, 0x237c5303fde01b003, 0x258f1713f66205208, 0x26a00af0df8aab0bd, 0x2eca539a680d90198,
  0x30dc80fc6fdfe105d, 0x2ff7806c00e11903e, 0x25559da4928700a72, 0x2ff082ea9d02e637e, 0x31bf26ecee94dd03e, 0x2ffa4dc4c094e308c, 0x30c285342260a9002, 0x2a737f5440e29308f,
  0x24d61bf936278aeca, 0x30fa839c18c70119a, 0x2ff00b196454ea9c5, 0x2a6e81f401a00f02f, 0x230684646fc9bb3ba, 0x29c537f0c266c270e, 0x303e7f814e02c6a76, 0x308c8df9376774a6e,
  0x259153ac152004ffa, 0x29c587d41ce0c726e, 0x263e5373fc0a70a77, 0x31bf81f3fde01b003, 0x30ae8dbc82605b08c, 0x258650885923a6a76, 0x31e27f20c317966cc, 0x30b47fbc03607c8ff,
  0x31b7904c0b61191bf, 0x2a74859c07ca70a77, 0x216253649321b8326, 0x301a8013fea02b246, 0x242c881c5261850a6, 0x30927f51d1884476c, 0x32299b1c9621510e0, 0x270f3768b0d4f2a60,
  0x319847e026816afeb, 0x2a7a9ae8fe81723c8, 0x270f26e043058491e, 0x22ce1c0137c2ca536, 0x2fe57f482d5fd712a, 0x20db9874b3dfb2fe0, 0x256305c4d747f42cb, 0x2a7b47e0b24fee2cd,
  0x266426e04302166ed, 0x24df0b294d8e1e37d, 0x2fe27f243623cb1dd, 0x2ffe7ef3fc5faafdb, 0x2ff3812c1fa0d105c, 0x2fee9354ef643b0d3, 0x31b988cc21626d0b6, 0x30aa8433fe60912fb,
  0x2fe87fa3f59fb10cf, 0x2a7a161a9e5feafd4, 0x323205c9004593155, 0x30c0879c4a2058fe3, 0x331d8b4c59e0f3148, 0x33bb35e27de0ad282, 0x2909049816d4a3031, 0x26f91dd40511f20be,
  0x285e843c328dd23e2, 0x306b5b08ac23986c8, 0x24383a890460d506c, 0x31ff5dc9a4a3f0741, 0x26380c3ca993506b4, 0x238f348a338d40a3d, 0x2485107a28471cab1, 0x236e55a9efc4d6067,
  0x22c353e1eca1e08a4, 0x209105abface1e6f9, 0x23fa05c8f02330908, 0x237d26e04314fb35d, 0x31dd26f85a0a6c70f, 0x2ffb05abfae0bb1e5, 0x2fde7f8bf55fb6fe2, 0x306882e450a2b8ffe,
  0x321d869bfce04b07e, 0x313685b3fba4d53bd, 0x304897dc6e6233085, 0x2fdc810c67a19eff9, 0x2fd97f0407d70c2c8, 0x2fe57f4c06e0690bd, 0x2ff47eb3f6207eff2, 0x210a50b0c94f8aff5,
  0x308683ac08c6429cb, 0x30aa9cd04448a90a7, 0x30669a8c368ddaa7b, 0x215d3249eee283078, 0x30ac8383fbe1829b9, 0x297e08d8c70d0f0c3, 0x22c353e439571e432, 0x20b92008b262aaa7a,
  0x3281879c4a1fc7232, 0x323e8b4c59cd6c9b2, 0x225816223f0d7ca4e, 0x270f81d0f7242cb36, 0x319847f828c16afeb, 0x27149b6cd747f500d, 0x29241ec442a13c63e, 0x2213327043550092d,
  0x24df0b29c3c6fa65e, 0x32fb05abfae0bb26f, 0x2fdc810c679ff3048, 0x30bd7ecbf8203f03a, 0x2fd87f2bfa6013019, 0x2ff57ea3fa1fe8fd6, 0x302e088a26e08f187, 0x306092e25dcc1720b,
  0x23243a2cac22a7140, 0x2fe39b6c2aa32d2fa, 0x3128816410058a93b, 0x30798158b3531f0f3, 0x29f782b4eee2d3167, 0x2a51818a4a81866bc, 0x30878d3405253205b, 0x304d83541b260136a,
  0x237d540802e57b143, 0x31dd26f85a0a6c70f, 0x303a05abfae0bb1e5, 0x2fd97f03f95fd2ffb, 0x30cd8c73fb9fe721d, 0x2ffe7ef3f6dfc515a, 0x31428ae3fd5fe2fd5, 0x306882e4ef61a70b6,
  0x3025935433e26d07e, 0x210d54046e6233085, 0x23fb59789d49b8a7d, 0x22cb4a9a3fa52f35d, 0x2560162957c5927f7, 0x2a8247e0b341502c7, 0x309e31f1c3c9b091e, 0x20db9874b3e074fe4,
  0x28fe94bcd747f42cb, 0x28fc16682a0592561, 0x24df0b414d8e1ea83, 0x20b57f5c1763cb1dd, 0x2fd97f03f95fd2ffb, 0x2fee7f9c03e07eff2, 0x2fdb7f1456a31cfdd, 0x2fd87f8bf55ffcfde,
  0x2ff57ea3fa1fe8fd6, 0x33c1540ae1859101f, 0x2250821c1c8d7b164, 0x2b3712bc076022b35, 0x300426c89309a624a, 0x3188950100523ca82, 0x2a194e70694d6d391, 0x329b5744c0e58130c,
  0x3058986ca40d2a9ad, 0x241886d3fb0dda3c2, 0x210c3ea0c9142c10b, 0x2b860860df5508940, 0x2fda5b30588c7c168, 0x2fd97f03f95fd2ffb, 0x2fd57edbf89fdcff3, 0x27c5869c2da28515c,
  0x319e867c1a20b8325, 0x2a180859139fb9021, 0x23240852a1542e31b, 0x2fe57f4bf696cc165, 0x2a1718da861fb2fe0, 0x21651942e1821aa86, 0x301900040aa3ba168, 0x2fe57f4c06e069009,
  0x300f81fbfc9fb2fe0, 0x2fdb7f13f75fdcff3, 0x2fd47fa3f59fb0fd5, 0x3060849c28205d047, 0x32f38718c90e8b140, 0x3131867c1a20b92f4, 0x21a24e7467e456452, 0x30438391af62c93c1,
  0x30a550cc076023051, 0x31dd26f85a0a6ca87, 0x301f05abfae0bb1e5, 0x2fe985ebf65fc0ffb, 0x2ff3807c0fdfe4fe5, 0x315a866c639fbafee, 0x2fd57ff3f79fb6fe2, 0x2fe87fa3f59fb0ff1,
  0x2b879ae2a0dfeafd4, 0x31649e0aa1021aa86, 0x23253ea410e0e46bd, 0x2a8580ec04566a250, 0x24d9126134c49410a, 0x31638cfc8ac89d004, 0x33039604c314326b6, 0x329034aa6b6536ae8,
  0x308481bbfb20b130d, 0x295347f4a5e6ba3c2, 0x22c72b00b14abe2cb, 0x20a8164958458655e, 0x210c1beaa211f82cd, 0x25375c38b0923e0b3, 0x302b7ed44aa4de168, 0x2fe57f4bfecd6c2c5,
  0x2fee7f9c875fb2fe0, 0x2fd57ff3f79fb6fe2, 0x2ff57fa3f59fb0ff1, 0x30d385b450a2b901f, 0x2a1682e0c94f8b3bd, 0x30cf89b41fa0d010a, 0x3119842c8ca04b26a, 0x30867fcc1225f71b9,
  0x26be52744a25290aa, 0x2b8e156459cd789f7, 0x22a838b0ab57182a7, 0x29241e924987b4714, 0x28fc16282b458e0b7, 0x22c248f82cc218a89, 0x31e58ee85a0a6eb87, 0x22777fb3f5e01705d,
  0x2ffb82b1ad858aff4, 0x2ff27ecbf81fcafe9, 0x2fdd7f73fce01f03f, 0x2fd57ff3f79fb6fe2, 0x33c1544407dfd0ff1, 0x27d4821c1c8d7b164, 0x3004085285a03a325, 0x2ae8981cb02618a19,
  0x22909481a5535b29b, 0x2a8a3464d460b0b65, 0x31e58ee937c2d070f, 0x253654382d5fd705d, 0x30bd7ecbf81ff701f, 0x30193a99a717966cc, 0x2fe57f4c06e069009, 0x2ff47eb3f61fb6fe2,
  0x303a5c30b21feafd4, 0x31bd13c4158d6c2c5, 0x32a0200a4795044d9, 0x30478c384315120b2, 0x3093905c28230102e, 0x306035e8a9d2c645f, 0x22ac8ac473a2ef140, 0x30db80e9b0c5666bf,
  0x215297a4bce1c7004, 0x200333c997943264b, 0x31dd26f85a15167ea, 0x2ffb80f80020bb1e5, 0x2fd981fc03dfc0ff2, 0x335c54514d950f0bd, 0x210d5431adc58cb87, 0x23253ea0dfa782a84,
  0x244e810842950b292, 0x2eca1c005a551922b, 0x3285887407c00105d, 0x30b88992734d7b249, 0x27453ac1d191ed165, 0x31ed0889d28ece8e9, 0x268891c470a38718b, 0x216299b042c840382,
  0x301a91c9d9432a751, 0x263e4b0904864263d, 0x31f297425d4888323, 0x20f218d83c52ee450, 0x32883808c7c26631d, 0x270f32f1bfc170a8d, 0x2fe381d3f9213c4de, 0x30f389440b208102d,
  0x3167929c12a0e302b, 0x224326b23f645d35e, 0x28fc94b0b1d214b0e, 0x270f05caa381482c4, 0x32c588540ea13c63e, 0x32cf16682a21fb116, 0x210c1beaa3d1f930e, 0x22ce0b418f89bc70f,
  0x22c805caa39fb512a, 0x2ffe7ef3f6dfc4b86, 0x2fe57f4bfedfe2fd5, 0x2fee7f9c875fb2fe0, 0x30d385b450a2b901f, 0x2a1682e0c94f8b3bd, 0x30cf89b41fa0d010a, 0x308537faa3604b26a,
  0x30d98dcce9a2330ce, 0x210b32f2a40d912fb, 0x30ec13a137a2ac37f, 0x2fd47eb3f61fc90d8, 0x300480ec046014fdd, 0x2fe38393fba086ff3, 0x303a816c1c609502c, 0x2a199299bfd51aff5,
  0x33a637ca6ca19c6b7, 0x31063a890461b31cc, 0x2ffd8ea1f623ff1f8, 0x314858649c258925f, 0x2a5926d88f09aa239, 0x22439da93591fa8fe, 0x270f1bf842cd6ea91, 0x336e7f5c8d61c24de,
  0x2fdd7fa09ddfecfd7, 0x2fe8802407602300a, 0x2fd57ff3f79fb6fe2, 0x2a9005caa39feaff1, 0x329b5744c0e58130c, 0x30727f7410dfe7031, 0x3040838c12a058fe3, 0x30329b540ea05b02b,
  0x30589484134d2a9ad, 0x3148860421206efec, 0x328226d88f09aa239, 0x24d74850b1a76e09e, 0x226f4f44b4668b313, 0x2810814a338f912d2, 0x31718adcaa6506667, 0x26ff54919aa4792aa,
  0x309e8ee4c4a3d864e, 0x30f38943f8e05afe4, 0x322e26e89ee6bd167, 0x290a587090c9ac8fd, 0x20a416223f252c2c7, 0x31ec1bf842cc9ca93, 0x30d887609d23b9312, 0x300a7eebf51facfd8,
  0x2ff3818c01203b011, 0x2ff57f441c9fdd043, 0x30d99d34338dfea92, 0x312e87f44b6223106, 0x27d18b94d2890a22c, 0x248110411f440cadf, 0x227127acce88fc00b, 0x264f001aa5247a4f2,
  0x31357ffbf7e0b72af, 0x31927ef42164c2009, 0x2a8619929b86a9242, 0x21e58e5490d09c772, 0x200a9bd909c39842b, 0x2272163aa54384424, 0x210b23d016c432638, 0x227473902cc6f837f,
  0x30d87650e022f72f9, 0x2ff28393fba086ff3, 0x2909049bfa201f03f, 0x23e237c8ee91f20be, 0x24115b08ac23986e9, 0x26928fc1d04870751, 0x31de4d41ad23febb9, 0x238c5600d84d20188,
  0x24830f711fc3d8ab0, 0x200b242883890220c, 0x2adf3e889acb0e47c, 0x221931c0b2952c206, 0x237f085997cd6c63c, 0x31dc0598b3059037c, 0x31098bdcbe44e8e72, 0x2fdd7ea3f59fb10d8,
  0x3031802407602300a, 0x22c496a2a56590ff5, 0x30da97fc9351fa09b, 0x3099833c1e20cd351, 0x25871351ec890a716, 0x31e58ee9c3c218a97, 0x2a8e7fa82d5fd705d, 0x32718b046f63112a0,
  0x2a8c7eb3f60593155, 0x303a166c3a5516169, 0x2fde7edbf8970c2c8, 0x2fe57f4bfedfe8fd5, 0x300f81fbfc9fb2fe0, 0x301f7f5403201cfdd, 0x27d435ec592782a8f, 0x330c548042942c325,
  0x31e35499add522009, 0x200354a49824c263d, 0x26644c240a4c9067d, 0x286f3cea974637283, 0x267c21186f22e315b, 0x2429273a124050218, 0x263919c29643a32e5, 0x209e4848254594a96,
  0x26f91dd243c1c88fd, 0x30ce86d47323132ff, 0x31f89d34d44ea2411, 0x310683c47fe1b3066, 0x31e58ee9c3d530a37, 0x2a8c765bf5e01705d, 0x2fdb7f1137d516169, 0x2ff47f8bf55ffcfde,
  0x30bd7ecbf81ff701f, 0x30193a99a717966cc, 0x2fe57f4c06e069009, 0x2fee7f9c03e07eff2, 0x2a8e7fabf51fd0fdd, 0x302e4abc65d52e0b9, 0x30604b1917e1270a0, 0x30db8ac473a2ef140,
  0x264b0a94bd25e70e3, 0x30cf89b41fa0d105c, 0x308537faa3604b26a, 0x245a97d46e62330ce, 0x33c10d5441a1b2757, 0x3111821c1c8d7b164, 0x312d80240c603b011, 0x334a24288b225d0fe,
  0x247d1032b7cfa3172, 0x333a23f002c902208, 0x2a9991e93c84e24f5, 0x26b732f8b08dda0b8, 0x2fe37f242789bc70e, 0x24d511cc52218102d, 0x328226d88f09b223b, 0x2965165827859209d,
  0x29095978ff277691e, 0x24dd13b135d2144d3, 0x305d8f2c7755348fd, 0x2a8c7eb3f6203e000, 0x30bd7ecbf802c9077, 0x2ff27f2bfa6013019, 0x2fdd7f73fce01f03f, 0x2ff47f13fd5fa8fe8,
  0x2ffe7f8bf79faafdb, 0x2b879ae2a609bea8b, 0x31649e0aa1021aa86, 0x23253ea410e0e46bd, 0x30040852a1603b011, 0x26b68b1c67e45644e, 0x30d581840c8cbca19, 0x329b8bc8b0d2fb14a,
  0x2fec82c4a40d2a9ad, 0x2a9983fc21203d037, 0x23c838a29fd1fd297, 0x22cd05443f622c8fd, 0x28fc90d0b1c1390b3, 0x292b0610c78e8a2c4, 0x326838d0fad30412a, 0x26c235b99795362b5,
  0x2fd7805ce90d786be, 0x2fd57edcb384eeff6, 0x26653b100214aefde, 0x205b50c818670e728, 0x270f26f82cd538757, 0x2ff30004176213236, 0x2ff20b4aa31facfd8, 0x30439b144d207f00f,
  0x2fe08053f760e4fee, 0x2fd47f5403201cfd9, 0x265e54dc1e605901f, 0x26a14ef441e0cb104, 0x30c1088a6a2517330, 0x24118e63fbcdf23bb, 0x30471922a1421914f, 0x3236387937d53a10b,
  0x303a05abfae0bb109, 0x21695463f59fb0fdd, 0x336289a40fe01eff2, 0x2b351284639feb00a, 0x24d912643aa19b15a, 0x20b89aeaa709b624d, 0x2563163958058a55f, 0x33b72b10b24ac22cd,
  0x270f26f02e0df2a9e, 0x302c7f1bf9213c63f, 0x302d815c1020e304a, 0x327958c0eee50303a, 0x322e26d88d09ae233, 0x22c754fcd81261313, 0x226e13939c89a8270, 0x20b88f609d064810b,
  0x30d88f2c8d86fe4de, 0x30437f9bf59fb0fe4, 0x3107808c029fbafd4, 0x253514d407dfc702d, 0x24d748523f814afe0, 0x28fd55b1eb21d53b5, 0x2b1f13d229c6e64da, 0x30ce8771bfc807074,
  0x30d93538eb274d2b7, 0x2e721652a821ba1ab, 0x2324085a6e44dc272, 0x22c226f4c4a3d8274, 0x2fe486c479646c37f, 0x2fd67ec3f75fc702d, 0x2a9f1389e9245cff5, 0x333947e826c5892d4,
  0x30ea866c36a76b2ff, 0x227a83313691fb351, 0x27d837f900e0f0b1f, 0x269b9d3412219c9bf, 0x2274085a6e4596aa1, 0x2fdd86c43b06fe0b3, 0x32ff48783911fa09e, 0x33a69a8c33a1b5189,
  0x27d888341e21b3066, 0x31a51660b2059536f, 0x2b0e121bf8dfc909e, 0x22c447e4a5858e90a, 0x315613a0c915460a4, 0x2fd87f23f6a255109, 0x307754618f9534fd6, 0x303f807bfc9fe6164,
  0x2fdd7ea410e6c5134, 0x2a9d7fac41e02300a, 0x2fe38e61be553c4df, 0x302b82041c609502c, 0x2fe95c30b2207502d, 0x300c8073f65fc0fe5, 0x2411085285a03efea, 0x327d8ef47fe3f0751,
  0x322e165aa86701214, 0x336f26e9339ce4aa0, 0x227a58688f09b48fd, 0x26ff2019bb4784b1f, 0x30669d34d4619d0da, 0x2aa43ec441a0f10d9, 0x31d61660b205948fe, 0x2aa547e420a0ec000,
  0x33128f62dc04e810b, 0x323591b0dfc5844de, 0x2fdd7f1c0b416afeb, 0x31ff8fc1d44822ff5, 0x2aa49b7c8b8596aa1, 0x24da47ec3aa76a8fe, 0x23c258f89e961a23c, 0x30ce86d1bfc8066ed,
  0x307886cc19a74d351, 0x315613a2a98fb1106, 0x2ff57f23f6a255109, 0x2a8c7eb3f60c7ca9a, 0x2a9e26faa742c9077, 0x304a8163f8e3986f9, 0x2ff281d40ae081071, 0x301f9b144d207f00f,
  0x2aa37ecbf80a6a29a, 0x256a085aa952ad337, 0x31565539a164ac111, 0x2fd87f23f6a255109, 0x2a9a0b241dd518fd6, 0x2ff581d137d53a63e, 0x2aa6815c10205afe3, 0x22c52d58b1cb58274,
  0x3109387aaa276e5ae, 0x2ff531f2a69fb512a, 0x32c547f4a5d54f03a, 0x33159874b3e1fb116, 0x2ffc32f83764bd161, 0x210b554a95dfbcfd5, 0x32361bfae196ec274, 0x2fd7805c4247050d7,
  0x2fdd7ea410dfe6ecb, 0x2ff2818c41e02300a, 0x33a63b39139fdd03f, 0x305188342221b309f, 0x30fe896c0ca6d5111, 0x28048b944ba2b304d, 0x2fda5b348d8214aaa, 0x2a857ecbf80a6a29a,
  0x325608895a92ad337, 0x26a037c937d556685, 0x2ff505abfae7486bc, 0x30cd8ad2cd44a118e, 0x24d9126134c4950ea, 0x335d1ddca2c9b624d, 0x22c52af8b0cabc0b8, 0x2561166958c58e560,
  0x20b85564edcac42c9, 0x237f387042cdfe6f9, 0x2fd79b73fae46b236, 0x2fee35ec1be188ff6, 0x244e898410dfe7072, 0x2a9b35b458e33f22b, 0x31077fac19620865e, 0x303226faaacd429de,
  0x302d7f18b0d2fb0d5, 0x30da940c4a0ddaa99, 0x30788334d4647d167, 0x280d84c8b20fc5067, 0x32dc3d909ccb508a7, 0x2fd87ed44aa212aad, 0x301f7fabf51fd0fd6, 0x2379911c95e100a8c,
  0x2fe97eebf81fe4ffb, 0x2fd981fc03dfe6fee, 0x313431f2a6a17afe5, 0x2aa8821c1ca015362, 0x244e0852aa970f35c, 0x2a9b35b458e33f22b, 0x2aa9883c19620865e, 0x30aa8191a853bcb76,
  0x30c1088a6a21ab330, 0x2aab861c1c2158fef, 0x32975560b0d2fa4df, 0x30fd88b243c8108fe, 0x22cc96a038858a0e1, 0x2ffc327839a4bd161, 0x22194b0c215fbcfd5, 0x314a7ff3fc464a7d2,
  0x329034aa6b6537179, 0x308480f40ddfd9058, 0x20a090023f479107f, 0x325c9302e3485463d, 0x281433225050dc67c, 0x2016814a134f36003, 0x2214002a17c6aa217, 8252] : List Nat).map (expandReplayWord 5)

def c_S4 : List Nat := c_S4_0 ++ c_S4_1

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem seg4 : ∀ a, EntriesSat a c_B4 → EntriesSat a c_B5 :=
  checkSeg_sound c_B4 12 c_S4 c_B5 (by decide +kernel)

def c_S5_0 : List Nat := ([
  0x30d8824842cdd8aae, 0x268c82c4d4621f0da, 0x30e1387937c216aaf, 0x2ff505abfae46a381, 0x302c7f1cdb612afdd, 0x2fdb7f140ea081079, 0x30647f742e5fe6fd5, 0x262d4dc18adfacfd8,
  0x22c749b44161229e0, 0x22375a00fcd6303bb, 0x32705571b204dc6a0, 0x2958162a4d6290b0c, 0x20dc31e027e63a2cc, 0x32d19a3c0c20b265e, 0x23d449202c9668251, 0x3049086a550dd8ab0,
  0x274520e443e1b50d8, 0x23251652ac4d19058, 0x32351c0c384e1e4df, 0x30957eebfd416afeb, 0x2fdb7f14101fc736d, 0x2fe0085aabe013019, 0x309380d411a16efd9, 0x32f3850406e0692f4,
  0x30e38173f95fd2fd5, 0x2ff1919433e0d105c, 0x3136812c1f9ffcfde, 0x22c53a3c0b1facfd8, 0x303182b41e5fa8ff4, 0x2fe885cbfce07502b, 0x292a0619be52853bb, 0x31a6860ca66399217,
  0x304d4b010526d4fef, 0x263d3ddca2a69d143, 0x2b0c9382ac12aa100, 0x28a73949af0e1931d, 0x29f335f1c7cd40657, 0x2843980421c0b90a5, 0x2ab2005caf60d847f, 0x32351c0c384e1e4df,
  0x30957eebfd5fc8fda, 0x2fee838c0b1fc736d, 0x2fd97f03f95fd3064, 0x315a8c7407dfacfd8, 0x2324542842d55f0cd, 0x30e3817406a08d0b7, 0x20b047e8278594ab1, 0x32d597fa498172924,
  0x293d980a55156124f, 0x30499ac8b30216ab3, 0x30b97f9bf8dfc90d8, 0x262b84abf760c8fee, 0x29358489bb155c9b8, 0x2ab449b0b192b02c5, 0x2fda91a8e061c270f, 0x2fd57ff3f79fb6fe2,
  0x336d84abf75feaff1, 0x30193a99a717966cc, 0x2fe57f4c06e069009, 0x2ab281d407dfb2fe0, 0x2a85085aacc59b0e9, 0x302e80d411a16e324, 0x30e34b1917e1270a0, 0x305c325854a5e92f3,
  0x326a867c4da0fd068, 0x30ce8429bfd51b025, 0x2ff98dcc1222330b2, 0x2381870aad48b52fa, 0x269c5e59b31fb5235, 0x301b81a4026032753, 0x301f7ecbf81fcafe9, 0x2b879ae2ad1fb6fe2,
  0x2fdc08598b204307c, 0x301a82342dc648a85, 0x296322fc24e14102e, 0x215297a4bce1c7250, 0x27ea00199e613664b, 0x20b57f5c1763caab6, 0x2fd47eb3fd5fb101f, 0x2ffb90e4ed0700aad,
  0x2ab585cc255fe6fdd, 0x29ce316042955463e, 0x262d4d418b937062b, 0x30918399bb155c9e0, 0x294981d4414dd0189, 0x26667f18b315660b9, 0x30c08b0937953c6a0, 0x2b081f1c0b2081148,
  0x30794980fc96803f3, 0x263c04fcc75faaffc, 0x226e3480970cbc0dc, 0x2ff188219c01a66c8, 0x30258b4000d49f059, 0x26c23ab9a9d19f347, 0x2b34128a331183014, 0x308759d099158e3af,
  0x22284928f526f12a5, 0x248111511fc45247d, 0x27c095fc5392563e7, 0x221452819ac18e26a, 0x26ff58782e156e584, 0x22447f24df0cbc70f, 0x2a827f1bfde0744d9, 0x3232815ca5a25091e,
  0x270f05caae1549167, 0x30b17edbf8a0c263e, 0x206149c8b3951d2c5, 0x2ab941ac194d6e0df, 0x21620b28df4c9cb76, 0x2ff98244bedfb4b66, 0x2a850859159fcafe9, 0x245a97d0430f8a324,
  0x258e32f1bfce1eaba, 0x2fda34b94d8c7c37e, 0x301855c42c5fb6fe2, 0x24de2aaac3d56e2cf, 0x2fda8954775576249, 0x2fe286e1a5956d01f, 0x2ff1858bf79faafdb, 0x322392bc201518ffe,
  0x2fe07f93fee146379, 0x303f807c875fe6fee, 0x321f2c78b89fb32b9, 0x30d385b450a2b90bd, 0x313683f41a20b93bd, 0x30858cf40964d50cf, 0x2ab98dcbf72233021, 0x2b879ae2ae8dfd1fc,
  0x260b928255e32ea84, 0x30611c018fc2caabc, 0x321c81fc03dfbaff2, 0x21781b985de2692b9, 0x2abd3443faa0bc379, 0x269655b3f6a254380, 0x216555e18f957701f, 0x3249942c4382d0686,
  0x28f68b2c2e139a6bd, 0x318b8f6bb29518746, 0x238234448e23851c3, 0x216208895f8216420, 0x301a99b1d9432a751, 0x263e4b0904864263d, 0x231b078a5d4888323, 0x25e518f84cc63a0f2,
  0x2697824c558216abe, 0x262b7fbbf8dfc90d8, 0x29a18489bb155c9b8, 0x30489d342ca19c6ff, 0x312a31f1c3d57e69b, 0x2ffe7ef3f6dfc4fda, 0x33b41c02af5fe2fd5, 0x269c5e59b31ff721c,
  0x301b81a4026032753, 0x2ab67ecbf81fcafe9, 0x30dc80fc92a572696, 0x2a85085aaf8172ab8, 0x302e80d411a16e324, 0x30e34b1917e1270a0, 0x305c325854a5e92f3, 0x326a867c4da0fd068,
  0x30ce8429bfd575025, 0x2ff98dcc1222330b2, 0x312a31f2b008b52fa, 0x321c9da0e0157afda, 0x275334e2f2cd98ffb, 0x2fe980dc0d2013019, 0x2fe280fbf65fc0fe5, 0x307c5c3cd7157efdb,
  0x2a857ee042cc59021, 0x302e80d411a16e324, 0x32504b1917e1270a0, 0x264b0a94bd25e70e3, 0x32733f5000ccf309b, 0x269655b407c00105d, 0x2ffb90e4ed0700abd, 0x2aaa31f2b0212afdd,
  0x29b8315a738c5810a, 0x3105848c1cd3c062d, 0x29494848f00170abe, 0x26a104ca4907b02ce, 0x2948030a4e5d964cf, 0x205c37e9af01666c9, 0x305d31f042d58485e, 0x302f939b9cdfbf05b,
  0x2fec8033f7200eff9, 0x2747210407dfdf000, 0x30bd83ac08e03d06d, 0x30a788dc1fe28b1cf, 0x2979866426e1150db, 0x276c1921c84218ac3, 0x303593980020ba10a, 0x213e9338ca0ed7044,
  0x276c192ab10898988, 0x2a2f84e8df0215109, 0x324b215844549697c, 0x20b337c0b089beac5, 0x309e3509b24c92720, 0x23bc5a009bd630238, 0x22c904a24c47e8909, 0x2ac6497cab859a097,
  0x23241399db8c9210c, 0x26a13648174ed8485, 0x20b57f5c174c7c2ce, 0x30b17edbf88216ac2, 0x23283b5bfbe001273, 0x31949d41c85587267, 0x20fa7f1a5f886d147, 0x27160911c502326f9,
  0x292d4930f692483d2, 0x30e95628b0c16a8ff, 0x22ca5520b24b502cd, 0x265e5639a049b6912, 0x32730004174c7d109, 0x2fdb7f1042d58529c, 0x2ffa80ac151fe90b1, 0x30028a4bfaa18508f,
  0x27d8813c29a113103, 0x23255621db5fdb26c, 0x2061468cd5e3bd051, 0x28c180a404a0b3067, 0x306c843c44654a8cc, 0x337834806213506b2, 0x2ff581892111ad06a, 0x2ad71129af8e3cfd4,
  0x317c4630ea13ac183, 0x2648466406c4e4614, 0x302e088a270218ac6, 0x276e0862b211a5336, 0x26c93b60c90ce2649, 0x2feb82e842859c6a1, 0x276b7f7c0024e60b5, 0x33a8390ab0e4ce328,
  0x20fa7f1a5f886d194, 0x29261ed1c582446f9, 0x225216182d566c3db, 0x29304aa937d58a4d3, 0x226b26c89a96823f4, 0x2ac949713744da4db, 0x2fdf82dc174c7d109, 0x2ac27fa89d60af174,
  0x2fd57ff3f7a02410b, 0x30c280aca724e6ff1, 0x31497fd440e004fea, 0x26b282a422614d08f, 0x30519abc09e3bc9a8, 0x29d43ec419cd20188, 0x30f782c81851a3111, 0x28cc460c050cc88ce,
  0x306c9bc4a9610efe5, 0x232556212111ad06a, 0x32d23384b02618ac7, 0x32a9941c0a4c9067d, 0x32aa8b8c56ccd4813, 0x2ade1059998cd523c, 0x317c4eb060cd7c387, 0x211144e043159101b,
  0x2aca3748ca11a902e, 0x20b57f5c174c7c696, 0x300282a49cdfb6fe2, 0x2ac97fac055ff5096, 0x3073882c18e122380, 0x2fe381d02e52930fa, 0x302b8944522503040, 0x20dc98aca0a4f323e,
  0x31e307298f013e65e, 0x20b57f5c174c7cacb, 0x30027f5430a02b273, 0x30548534525ff5103, 0x23805301a5959529c, 0x2ab887d41ce0c7091, 0x2acc4d0bf8c59f018, 0x2fd87f23f6a46a10b,
  0x263e565bfd5fa8fd6, 0x2fdc803bfe605f273, 0x30007f6401a089035, 0x30703a3908203efef, 0x302390c407a06f06d, 0x31cf861c2f610d042, 0x330788dc1fe109145, 0x294986dc2aa0b50a7,
  0x26a03333f8e1360b9, 0x23f386040b09bca9e, 0x226e98ec1e61e6b40, 0x28cf82cc4122d26c8, 0x309d31fc4246f8acd, 0x2fea8614055facfd8, 0x308f8a4bfea207002, 0x30278ef41521130a6,
  0x28d1888c19e0a3357, 0x327c567233e0b2061, 0x309a8d71a580c005b, 0x2fd886ac56606504d, 0x2fd47f440c60cafd6, 0x28468b944ba1fd12d, 0x306a83644fd14d33e, 0x26b726fab3c01714e,
  0x20b358f8b20594060, 0x31ae98f19ace34716, 0x2fe8818c195facfd8, 0x275702dab3a2d2ff5, 0x308759d09920286c2, 0x314e83541b12563e7, 0x28fc166831c58e0c3, 0x238799ec93e42c2c4,
  0x31c41049204410adf, 0x31ec16513689bcad0, 0x2fe37f246ba3ad312, 0x322e9b7a3f954902d, 0x20b8568891e6273b5, 0x270f3359c68e2c6ff, 0x303a7f246b8d2c65f, 0x2fe37fabf51facfd8,
  0x302b879c4a2059040, 0x2ad09af459e095071, 0x27560302b3e0f24de, 0x200082ec424e1ead2, 0x237c566c9ccc7cacb, 0x210b5663f66205208, 0x319783728a217b01f, 0x30ac7f7c00254e957,
  0x30027fe4242401060, 0x2003527c505ff5121, 0x21727f5430a02afd5, 0x2ff595340a664e37f, 0x303a5c30b21ff302f, 0x32e34eac4e22faa16, 0x277743b008c428a56, 0x29da0c6199866866a,
  0x30098be44713ac181, 0x3153850460241701b, 0x31969c08c68c8f0e5, 0x32c547f4a5d5a30aa, 0x32cf87ec45859a962, 0x305d884ab4d1f930e, 0x263e565842d598000, 0x30077f5430a02b273,
  0x2acd80fbfea004fdc, 0x31218a0c821ce72c7, 0x237f0b94409faaffc, 0x30bd993bf64006a4f, 0x304780d40a4222a28, 0x3215387ab492ee608, 0x2fe47ed48d55a82c7, 0x300282a49ccc7cacb,
  0x2ff57ec4055ff5096, 0x30638488e015a6fd6, 0x32a04a4c3ea0e7105, 0x26a0333137953c0b2, 0x2b401f9c3021e702c, 0x26c81374c762d3079, 0x2ad546781851a3059, 0x275734b9c3e2a210b,
  0x2fe37f24360ea2745, 0x308681bc1c2057040, 0x2ad64bd42aa1090c3, 0x2feb82e9c3c6fb151, 0x32087f7c0024e60b5, 0x2a2885ec07dfb3102, 0x2acb7fe4242158111, 0x31417fd448600463e,
  0x26700cb4258006a4f, 0x303a814c095fe2fd5, 0x302f34b2b5170c2c8, 0x30407f1bfb200cff9, 0x2ad582541c605702c, 0x32a718eccd632f14f, 0x29d589c45f542d200, 0x287601188514ad2e3,
  0x317c4eb0604ccc334, 0x338118d191e14101b, 0x3167879c4a2155196, 0x329698793795a135e, 0x237d1672b5d549212, 0x300293980020ba70f, 0x28fe94bab5a075121, 0x330e967c3f622d2c5,
  0x210b56c23f059a0dd, 0x238031e997c0bc0b9, 0x303786c26b4e8a779, 0x2ad9333cc1e109218, 0x31a93619afc4d405b, 0x28d21c8a2986e3061, 0x206c93c4b8919c383, 0x205b56d48f40c626d,
  0x2371830c6a4d866bf, 0x2adb02989a95b28a6, 0x303a0004174e1e380, 0x2acb34b2b5170c2c8, 0x2fea86140564e663e, 0x3035881c009ff302f, 0x31497fd3fb200d044, 0x301f84b4299fdf000,
  0x314190439ce58ea60, 0x2fd57fe4484ce0196, 0x2ff1001a93e2050b1, 0x30bd812bf65fa9012, 0x2ad785640a4222a28, 0x24db48a93652282ce, 0x293905c24e09ba916, 0x22cb2b10b24ac2061,
  0x2965832cb1459a563, 0x33358cbc53d5b06b7, 0x317d50b480254e31d, 0x221452b4b8d3ab138, 0x23343351ddd0ec023, 0x29d60c0a768318666, 0x320b80dc0262f911c, 0x2647872c54e141180,
  0x29261f024a87d631a, 0x26be05e1b08191381, 0x20e74879022155196, 0x23a702e42955b46a7, 0x2ac71d7a31c74cad7, 0x27662428898906224, 0x2adc42212044548a7, 0x26f93769c84dfe2ce,
  0x32a04a4bf920c270f, 0x305d387ab753420b2, 0x30359399a595a8000, 0x309682a3fb200d044, 0x30911c02b6e02affa, 0x23293b6c3ea20b063, 0x2938765933c59cadc, 0x26c94a401852720b8,
  0x205a8122179fd1012, 0x20b3574a748d7a858, 0x31df1ec19c4cb8925, 0x242c7f2c3de562b8c, 0x21115258c90ed610d, 0x3010223413931213a, 0x2ffa80ac9ce03efda, 0x30c2853401e005096,
  0x2acb7f53f72207149, 0x335c56e9a595a863e, 0x210b2270e0434cb87, 0x314190439ce58ea60, 0x2fd57fe4484ce0196, 0x2fd97f8800d49f102, 0x3029088a8a217b025, 0x2adf304494208f01a,
  0x31560b118f8b2237d, 0x30197fd82d5fd7127, 0x271717940d0e362f8, 0x2fd57ff3f79fb6fe2, 0x321d7fa3f59fb0ff1, 0x302b8203f8dfdcff3, 0x2ff57ea3fa207502c, 0x33bd869c2da28515c,
  0x30cf89b41fa0d105c, 0x3119842c8ca04b26a, 0x26fe184c1225f71b9, 0x316726f2a361e7128, 0x29f735f293a0f3169, 0x2a5159b09620ac6bc, 0x30144938f7206205b, 0x306c9ddc21c58a0b6,
  0x31a694ca4a818706a, 0x32bd8a1c13660136a, 0x237f37fa6b15c000b, 0x2fe484f455a1c2591, 0x31678944d7a1e6fe3, 0x307182540b1fb6fe2, 0x26950b4c0ea057040, 0x24d511cc3026c3058,
  0x265e5468b361d223f, 0x263d4bccdbcc9ca92, 0x26ff32f2b8447b313, 0x227435f1b080c005b, 0x302c7f1bf9211b156, 0x24de5469add432ff5, 0x25911bf9bfd5c4277, 0x2fd87f242362ad0e1,
  0x300a7eebfd1fa8fd6, 0x30437f9c01203b011, 0x2fde7edbf8a0e4fee, 0x302c7f1bfc5faaffe, 0x303a815c1020e304a, 0x26948da2b81feafe8, 0x2ae187849162af099, 0x329b5744c0e58130c,
  0x31e35494ad4d6e9ad, 0x3260930800d52863d, 0x267d4539ca490a716, 0x279d8359991308648, 0x258710c19f21dc86f, 0x25911bfa6fccbcae3, 0x2fe4846c5582ca274, 0x300a7eebf51facfd8,
  0x30437f9c01203b011, 0x304a8163f8e0e4fee, 0x2ff581d40ae081071, 0x29b235ba8664a7232, 0x31ff5e48b5656a6f9, 0x30c09b0aef23a87d8, 0x24db11e1354473148, 0x2aa226b23f459609e,
  0x237f4df9b2535aae4, 0x2b2f9c71c504e8591, 0x2fd47eb3f6211b1a5, 0x300480ec046014fdd, 0x2ff39a545ca1fd111, 0x2ff538d8be2033043, 0x29ad84ca6e546f067, 0x32b51371eca1826b7,
  0x302d1629670df02d5, 0x2ae596a24d8596950, 0x26968ab0588c7c380, 0x2fde7edbf89fc91d0, 0x2fd67ec3fc5faaffe, 0x2fe97eebfee15cff4, 0x3019807c0fdfe51e6, 0x307182540b1fc7034,
  0x2fd47f440ea057040, 0x2fea806403a146ff5, 0x271b17c1c5c5e5369, 0x305387ac592334adf, 0x230937fab880b5024, 0x32c09862b8e20cbcf, 0x29ad5724a6d5d1303, 0x30c09b0c160d2a169,
  0x24d511c8b1526b148, 0x209e26f88fc9b623c, 0x33139ddcdbe05a2cb, 0x32d194ccd152540c3, 0x31ad409cb48cd6262, 0x271a37f9bb0cbcae6, 0x2fe4846c5584e8716, 0x3040879c59e250fe3,
  0x2fd67ec40ea05902b, 0x24de546c8c9feafd4, 0x26bc4fbc15a2d3079, 0x306b453c89614aa51, 0x225835f1c7919872a, 0x22c505b249c7b8b36, 0x292a061a3f01393bb, 0x26951204a6561a3c3,
  0x204c95f22946d91a6, 0x33ac03789c40dc26b, 0x274531e1d04216ae7, 0x301e81cc041fb431a, 0x20ff88dc1fd2a0437, 0x32b20920c94200323, 0x30e1332842864aae8, 0x2fd97f03f95fd2000,
  0x242b82325f022d0b7, 0x24df93e016d5d324b, 0x336818d1d14cbe47a, 0x2fdf82dc0a8166165, 0x2fd87ef002626afff, 0x2fe07f2bfa5fe8fd6, 0x30398083f51fd0fd9, 0x30d587f44b6135032,
  0x28468b944ba09b159, 0x306a83644fd14d33e, 0x2a9431ec78c459173, 0x264833ec9824c2003, 0x231b9419991309029, 0x31718ada1bcf3aa5d, 0x267c53f0d3c8461bc, 0x32e542480a2394218,
  0x220e31c8ce14b21d1, 0x2b0912e1a44718ab1, 0x26b44d48624dd23e3, 0x210b5739d00d24bb8, 0x32755b32a1464aae8, 0x32679668434847276, 0x321b4be18ea5cd2e9, 0x231a0850c915d4112,
  0x2fe07f2bfa400136b, 0x2b66542c0e6020fd9, 0x32cd086908e4ed275, 0x297c31d4b9a5d3267, 0x26bd0852bac22521b, 0x2fe57f4bf6a1c231a, 0x32345754041fb2fe0, 0x210c83741ea53f137,
  0x26be5760a9e30f097, 0x247a93e01763e3207, 0x2fe280b98f84e865f, 0x2fd47f440c1faafdb, 0x24811044e4d5be387, 0x20651388190906209, 0x220b3271e962e6273, 0x22c418fabb4f3e667,
  0x31d08eb4e3a41c110, 0x30397ecbf82172ff3, 0x31f8166a484ea2753, 0x2aee0b047fcdf2942, 0x26ff3a2997c0c04df, 0x331e059acbe71d368, 0x30317fa3f59fb0fda, 0x30108183f55fb6fe2,
  0x313b8b3c4a1feb039, 0x2fe57f4c191fdd0f3, 0x30a5574c5a60f2fd4, 0x26bc3982ade299225, 0x2aeb83541b20d7074, 0x307f880c07a06e10a, 0x211120f0c8c1ff11b, 0x23dc59b0960d7caec,
  0x32b25768b1416c927, 0x32d184bc22a1a0324, 0x242a4be04597182a7, 0x271a37f997c9bcaef, 0x31d698947b0c7c716, 0x2fd57edbf8816afeb, 0x31289af43cdfc7030, 0x336f3272a4a05b167,
  0x3313930800d52922e, 0x266a409acd84ad029, 0x20b659d098924e3dc, 0x20c39dda4ac7ce2c5, 0x21659b41bfd358af0, 0x2ff305abfae055156, 0x2fd67ec4191fdd0b9, 0x307182540b1fc6ff4,
  0x2ff57ea40ea057040, 0x2ae67f64160dda16b, 0x2aee83c93795de65e, 0x26950852bc4eac060, 0x305b81543846346b7, 0x2aeb1922ba9ce6fdf, 0x2af23ae19955d06bd, 0x308d957c9f0d2a05b,
  0x2fe28823f51facfd8, 0x30fe896c0c9fe8fdb, 0x32dc3d945ca1ab099, 0x248430018f0e528a6, 0x232493a08b0c9e979, 0x30398083f68e8c31a, 0x33cb4ab10992f863a, 0x26879e50c84211320,
  0x320e1624cdc598af4, 0x30107ed475816738e, 0x327489dc0e5fb2fe0, 0x294285cbfcc63eaed, 0x28f905f485e7766f9, 0x26e91f1430463a918, 0x26b4836a6a4312fef, 0x26873a01a4a28abb8,
  0x2af5092a54086e320, 0x20b39c74838589337, 0x313b81cc041fb51d6, 0x231f576c9d1fb2fe0, 0x2920190a488598af4, 0x265f57b4cfd24631d, 0x338e9b41bfd61a2c4, 0x20b57f5c0aa34ab2f,
  0x31287f1bfd6073010, 0x30b97f9c3ce277167, 0x2fd57edbf8a0c8fee, 0x301b81a3fd1facfd8, 0x304a7ecbf81fcafe9, 0x24de577c0c1fa9071, 0x310498ec5a60f3085, 0x210a5789d155dd031,
  0x2ab78a6489614aaf2, 0x306c835c1d0d78730, 0x323457a9af95d906a, 0x3097088c1ea53f137, 0x22a75b20a4459a926, 0x26f94a12e38558b8c, 0x297f21948692aa419, 0x32f387198f4203217,
  0x30687f7c1724c10c1, 0x26f589b41b50dc67c, 0x231242c804669c216, 0x31560b2cda0dfeaf7, 0x30b97f982d5fd702a, 0x2ff47eb3f620c8fee, 0x303a81640ae080fe3, 0x30f38943fd5fa8fe8,
  0x2b0c93846155e1167, 0x323232fabd858a935, 0x316983cceec9bca8d, 0x26bc4fbc1592540c3, 0x31a602da946063299, 0x2211843cdaa601014, 0x314395e920442447f, 0x27451922be001706c,
  0x338e9b41bfa78665f, 0x30398083f6a3ac0b3, 0x2fe27fcc12216513b, 0x32748d43f65fc0fdb, 0x303783ac218588af5, 0x252b164a4381c301e, 0x31f4880ce68a662ca, 0x321b58f901223707f,
  0x22cc2979b50d4e27e, 0x263c14794d0d12537, 0x23250852be63c62cb, 0x30e118d1adccbe745, 0x3010868437c00102a, 0x309782342ddfb2fe0, 0x2af18183f55fb6fe2, 0x229080d19955d0695,
  0x21009c818f4e5ab65, 0x33c335b997ce8aafa, 0x331e059ce3a6d06fe, 0x313b7fac0e6020fda, 0x2fdb7f13fe60910b2, 0x30750852be4648af8, 0x2afb4bcc22a19901e, 0x336837f4f0cd6e6ed,
  0x20b57f5c0aa34b38e, 0x30b289dbfd6073010, 0x2fe38323fb9ff3048, 0x2af198e8b1526b0c0, 0x30758430c915ea10a, 0x309708891721a10df, 0x227e9ddca5059a926, 0x2afc20224381c4b1e,
  0x227435b9978d4205b, 0x309a7ea3f59fb108d, 0x314335ea7ccd2a736, 0x274532f0c915fa633, 0x22741c09d5e7866b7, 0x2fd87ed4c7816738e, 0x30398084159fa8fd6, 0x2fe08323fba276ff5,
  0x22c457ac9d2350fd9, 0x307f9cd485a03d075, 0x275399ec86e49f11b, 0x23bb848c7fe3f0751, 0x30a557e1a8046eb18, 0x2afe96e1c7914f225, 0x26b732f0440a6e10a, 0x2fd7805c0aa1c231a,
  0x301982b3fd04eeff6, 0x26bd575c06e069009, 0x3004905c60203b01a, 0x2a193618accd7e2ac, 0x21659b41bfa786aff, 0x2feb815469523eb2f, 0x302b7fac0e60200b5, 0x2fd87fcc12216513b,
  0x2fe37ecbf81fe8fd6, 0x30588879bb55f7079, 0x2afd919197d5f4fec, 0x211183d4a7e26f234, 0x329484304295fd097, 0x20e1487901163c27e, 0x23245804b501c42c5, 0x26fe1651378cbe6b7,
  0x331e98947b02cb368, 0x2ff47eb3f61fc8fda, 0x302d7fac0c60acfd4, 0x32c81389e926df22e, 0x304885944ee073010, 0x2fd97f04191fdcff9, 0x2af593a46a1fd0fe3, 0x20e190b41d610c2c4,
  0x22c9376a4d649a90e, 0x324f9cd14cc59452b, 0x24db12ac43d63e404, 0x264f13e3fb2627058, 0x310129a8b2e03d037, 0x26d490dc46e0ff1f4, 0x330594a14d8d1252f, 0x2ab78a6489614aaf2,
  0x2b013d2c1aa0d9074, 0x231a32f9adc64a745, 0x2fdf82dc0aa1c2757, 0x301e83a84295f2e73, 0x26b758125e61150cc, 0x336837f0b289bc65f, 0x2fda98f4c4a3d8165, 0x30307eabf6dfc4fe4,
  0x30109b7c8ba05aff5, 0x2ff982442ca277039, 0x32fe5808c91600fe3, 0x223c58649c230b3a3, 0x264f4bccd166264db, 0x24550852ba25f52d1, 0x226e3539a540b6b03, 0x309987f0002352272,
  0x205a0302c10f6534a, 0x308d13a197cd6c6c2, 0x3014818bfa1facfd8, 0x306c9802b5c74f087, 0x2485113120c44906a, 0x2324582802c902212, 0x22ca26f197cd6c537, 0x31a59c709d0702757,
  0x2ecb7ebcdb9fd702a, 0x30398084b2205aff5, 575894573371] : List Nat).map (expandReplayWord 5)

def c_S5_1 : List Nat := ([
  0x2fd47f1c026032717, 0x30758430b115eb1a8, 0x339a94a1bb526b24d, 0x301e81bbfb20b110f, 0x212a90dc46e0ff305, 0x2b033618ace4d0982, 0x28c61d5018160805b, 0x206c13618511a4397,
  0x32af1928440214b06, 0x30197eabf6dfc504b, 0x2665574406e069009, 0x3068849c2820b901a, 0x265f58399e65e92f3, 0x33684e79bf85944de, 0x2fda98f4c4a3d8165, 0x336f91740b5feafe4,
  0x2fe29253fe60910b2, 0x2fe37fa3f59fb0fdb, 0x33b11bf8690d6eb02, 0x232458294d4589240, 0x30750852c1822256a, 0x295508018f52f30cc, 0x30c0831c1e20cd152, 0x28fd26e88f49b623c,
  0x33684e79bf8594b08, 0x302a8d2a47d65e165, 0x2fee85cbfcc16afeb, 0x2fe3815c1c6095064, 0x336f166c3a55feff5, 0x28fd929997d60f22e, 0x2b3612aace93164da, 0x20c34938f712563e7,
  0x2b0947e0b1416c2c7, 0x27579e40c7063c324, 0x31a8194c2b641b36b, 0x2b0a0a5c1d4644687, 0x2b3659d1d1464a4df, 0x2b2f8709d5c634b34, 0x332282bbf5e01702a, 0x31a699ecc060f2277,
  0x2a1980e997d603056, 0x31560b118f96170a5, 0x30ae80802d5fd702a, 0x2fe08f33fa5fbaffb, 0x302c7f1bfb9fe6fd9, 0x303981d41020e304a, 0x2380572bf55fb6fe2, 0x2af785cc19139c1a7,
  0x2b087fcc1221646ff, 0x292405823f413c2ca, 0x20c547c830124c0b9, 0x24d7488135521e92a, 0x291d190a47c63691c, 0x24db4890c7d23c31d, 0x26e91f1493e5ab2ff, 0x30584d4862621f299,
  0x27403493fb17706b4, 0x2b0a82342dc648b09, 0x2665127c94a6264df, 0x263d396842960d030, 0x26943a28c91618ae7, 0x2fd97f03f6a46c31a, 0x303793a46a2073010, 0x253314747d220301e,
  0x20ff88dc1fca6e290, 0x26d24ab041c63d33f, 0x2b6721094bcda852b, 0x265f5868a68a68689, 0x216218d0e049be6ff, 0x20b28513fae055156, 0x301083cc0b22d30f3, 0x2fee85cbfcdff70ae,
  0x300980c98f9617064, 0x2fd47eb3f61fb2fe0, 0x30a556719ad5a3104, 0x26954679b210bc05c, 0x30588879bb478530d, 0x252f89bc8d1618fec, 0x244192b260c25b182, 0x229081bc25c21506e,
  0x325580b80244eab0e, 0x238126f9bfd61e575, 0x2feb81545582c431a, 0x301035b4e463110a2, 0x2fee85cbfcdff70ae, 0x2fd67ec18f9617064, 0x265f586c5a61e6fd4, 0x2a577ef3f55fb72ce,
  0x2ae682b09d561c008, 0x3014860016d59c6ec, 0x2b104679b210bd31d, 0x22ca1c0937cdfc324, 0x2fe47ed475a625236, 0x30647f73fe60910b2, 0x2fd97f044ee073010, 0x22c457ac9d2350fe3,
  0x26ed49aa4381c3086, 0x24042998b28a562c9, 0x305835389fa21eb1f, 0x301e81bbfb0a6e2cc, 0x2b0988dc1fe3e9101, 0x252f36a255820e31e, 0x229a29a1a256ce421, 0x263f3ab8c94222b11,
  0x323f8e3c1f63f476c, 0x245c00495e228e007, 0x214d842999022a967, 0x22194b0800ced264f, 0x2a6f1ab217c6ab029, 0x21e210b80f442a03c, 0x24290f2109c3c6425, 0x284f52ac4650de6f5,
  0x32e552f0c948464de, 0x22ca1c0937d6241c5, 0x20b57f5c0aa2ac162, 0x30407f1bfd6073010, 0x263e585c4ee07502b, 0x2fe07f2bfa5ff70ae, 0x30488591bfd61efd9, 0x252f89bc8d1620ff9,
  0x3097088ac464ad182, 0x32948430b3524d04e, 0x20e1487901163c27e, 0x2381589cb501c42c5, 0x2feb81545582c42ca, 0x30ae80818f96160b5, 0x302c7f1bfb9fe6ffb, 0x303a815c1020e304a,
  0x30e958942e60c8ff5, 0x2b3612a93695a02cd, 0x23e74938f71674260, 0x32d40618b1416c92b, 0x32361c016449beb14, 0x2ff27f9800224eb2f, 0x300c80744d1fd500f, 0x2fee821c09e14703f,
  0x2fd67ec4029fbb072, 0x310432f2a6e0f2fd4, 0x3330350a77a20f065, 0x2b1516ac304df2aab, 0x2feb81545582c42ca, 0x30ae80818f96160b5, 0x302c7f1c0d2032ffb, 0x303a815c1020e304a,
  0x22f29b48e05626ff5, 0x30e958a1c6c5f0717, 0x2b3612a93695a02cd, 0x23e74938f71674260, 0x32d40618b1416c92b, 0x24df35b9af0702b16, 0x292b9e40c7063c6fe, 0x200081502ce46c927,
  0x2ff37ecbf81fcafe9, 0x30107ea3f59fb0fee, 0x3299927c2ca173064, 0x2a9b7fcc69a67b048, 0x30df8820c9161265e, 0x3107088ac463050d0, 0x26a7567413a12f256, 0x24df58b91596ee2cc,
  0x33c818e0c796686fe, 0x20b3597c8d924e92b, 0x30790b4c5aa41b02a, 0x2b149b48e0562d301, 0x24dd32f9990702b18, 0x231e37c1bb0dd06fe, 0x20b391b24ae79031c, 0x2fe97fe3f5656cfda,
  0x30b97f9bf65fc0fe5, 0x30b24d4862621f217, 0x2bb835a4162183299, 0x2fec7f799ac4c5048, 0x3337584bfe4e80692, 0x304e92b0445622956, 0x2a4f9a718f15cf06d, 0x20094f20854eee003,
  0x302a8ab0589632a50, 0x31608dec622144feb, 0x30107fabf59fb04d3, 0x2fea806403a1470ae, 0x2fe97eebfc9ff7039, 0x263e585c79a07f00f, 0x28fd04f0b2962b134, 0x20c049302e52480b0,
  0x290f07224a818a8f9, 0x291c26ba4409aa90f, 0x231d48e8c8523e31b, 0x295026da44863e91e, 0x26e91f14b565fe6f9, 0x25ae989937d62f189, 0x2b18332893e4a4275, 0x2bc916ac09e6d2381,
  0x300a5e78c2577a2da, 0x2b1a51bc41a0f11ff, 0x29ad4df98f8594381, 0x305b8eb02cd23e9b9, 0x3063848c0adce6fdf, 0x323e89445225030fa, 0x209f32f037262b282, 0x22ca58dc78c1ca63c,
  0x291f0b198f89be6b7, 0x2fdb7f1474263c0b3, 0x2ffa94e3fd1facfd8, 0x26b282a422602b08f, 0x2ff5815c00200c9a8, 0x2fea806403a1470ae, 0x31de813cda4702b1a, 0x30679b09be05ab357,
  0x26bc51bc444d20188, 0x328133223393a87d8, 0x323e87bacd04a3148, 0x23d498a9c545dd282, 0x216337c2c70164925, 0x23810b040560011d0, 0x263e58ea45cb222d5, 0x31d034b469523e163,
  0x328137c2c71fc6fe4, 0x3015847bfea47d279, 0x302b803400a0a9089, 0x300c807428e15cff5, 0x33691c0ac6a538fea, 0x2b1b8a441466c3027, 0x2b1e47e40b65044df, 0x263f26f9adcd42381,
  0x308d059a6b53c29bf, 0x310587d418dfacfd8, 0x331d5a00fce1e70c0, 0x28d182c9b204dd169, 0x302a8ab2c7d19e061, 0x2fd67ec40e816afeb, 0x30407f1c041feafd4, 0x30064d64e5563302c,
  0x302f82a400a06b096, 0x2b1d58c0eecdf0b1c, 0x223783c937953c63e, 0x2acd9b48e0563c6a0, 0x22fe37f0c266c237c, 0x23f3879c302242720, 0x226e8b4cc76208b40, 0x302a852233e0b26c8,
  0x329758fc0e9fea000, 0x311631f2a3a58a8fe, 0x316198acc3a59f0fd, 0x2fd57fe197c1bb25e, 0x22c41922c854aefde, 0x22ce059859641d1c5, 0x31a889dc0e6020fda, 0x265f35b0c95644af5,
  0x2fd97f047422d6767, 0x2b0682342de1a10df, 0x2b23162c10a12e10a, 0x211019014a8a6c745, 0x277218d197c64810b, 0x2fd57edbf89fb463e, 0x301e81bc0e6021030, 0x307f2998a3a3e9101,
  0x29820950c7a67e0ff, 0x2534344c9a0a5e6d4, 0x281331e0a3ccd62b2, 0x2b24469c3265a2005, 0x27671654714cbe6b6, 0x2fe47ed0b3a18d0e2, 0x30647f744ee073010, 0x2fe37ecbf82013019,
  0x2b2193a46a064ab22, 0x3100869410a0462c4, 0x29353a2ac8ca6e2c5, 0x2b25352443e0cc6ed, 0x30c68714f0e38a65f, 0x307c85202d5fd702a, 0x2b247fabf8dfb9021, 0x291f1fe2cb84f06b6,
  0x2b2f593259459a0dd, 0x33c31611a9c59065e, 0x320d81502ccc7d0e2, 0x30a489dbfd46530ad, 0x2fd67ec3f7204307c, 0x32cf83ca47c7f8ff4, 0x2aeb1922c84d789f7, 0x2324593913626210a,
  0x27671654714cbc6b6, 0x30107f23f6a2a30e2, 0x2fe08323fba277039, 0x2b2193a46a1fc6fd9, 0x26ed49ac10a0462c4, 0x2535161cbae2010d2, 0x2fec82c443ca6e2c5, 0x2533147440603d037,
  0x252e3448c8c1ff07f, 0x26a71642ca0da921b, 0x302a863438a7862c2, 0x302183e429016afeb, 0x2ff57f1bf65fc0fdc, 0x2b2f593197d64b010, 0x313791a2c9cd6e278, 0x32b082344c52af29f,
  0x2b292294902035097, 0x2fda059c388592324, 0x291a18fa46e073010, 0x27508d40c6d23231d, 0x247a02d8c94cbeb2a, 0x30e226f9a9c634745, 0x30a400040a816663e, 0x2ae98083f7204307c,
  0x22c2353acad6446b7, 0x2feb815431a1c53c3, 0x2fdc810c1f21480b5, 0x2fe08f33fa6020fdd, 0x2fe37fa3f59fb0fd9, 0x20af1642ca2072fd4, 0x26ed4a78c6d232924, 0x301182c4c0621f2d5,
  0x2b2980240c5fd901d, 0x211183d4a7e26f234, 0x2b2a5b38a6e12f2f1, 0x26138989add3ee65f, 0x26b7596114a48010c, 0x263e8714f0e38a65e, 0x2329856c8360540b3, 0x302183e4292276ff5,
  0x291f1fe2cb84f0fdc, 0x23245908b312cb2cf, 0x30df2959b58a6a924, 0x253336d14c4db30d0, 0x25363448444ad5131, 0x33c38e2acb55fd2b0, 0x20b57f5c0aa18d0e2, 0x2fe07ee40860f90a4,
  0x2b258083fd5fc6fd9, 0x32345939add65865f, 0x3046898a55e53f137, 0x2452920406a12f2b0, 0x30c68714f0c584b2e, 0x307c85202d5fd702a, 0x2fee85cbfcdfb9021, 0x31e67f4c041fbb064,
  0x2b2b81cbf8dfb2fe0, 0x26ff201ac7c4fa6a7, 0x22c8596bfe60910b2, 0x20c449302e12480af, 0x26ed4a78c6d23292a, 0x3299927cb54648b29, 0x305885bc3421bf10f, 0x2b0a84bcbc5fd9046,
  0x26b713c2d9c536b2f, 0x3240086184ccbeb22, 0x252a4d62cbc8a5131, 0x24df47e997c6493c8, 0x2fe07ed02ccc7d0e2, 0x300980cc6a24e8fd9, 0x2b0d1e1c160dda16b, 0x2b2381b9a54480fec,
  0x232418d2cc0520536, 0x206002d9d5ccbe6b7, 0x20b331f43889be8fd, 0x30a486ac0c800102a, 0x2fd97f03f7204307c, 0x2ff47eb3f61fb6fe2, 0x302393a46a2020fd4, 0x32eb880434a10d042,
  0x32708c2acbca662ca, 0x2af23509cda63ab0c, 0x25371664a2e1326a7, 0x26f91dd89b8f650f0, 0x30c131e1ca642f221, 0x2535165bfbcc9e979, 0x231c584c6c2159070, 0x27678f49b44a58689,
  0x2fd97f03f95fd304b, 0x2b32226842943132f, 0x206002d9d5ccbe6b7, 0x20b331f43889be8fd, 0x302183e429000102a, 0x30107ecbf823d2fdc, 0x295794fc4de468b30, 0x2b068334118e8ab01,
  0x329484341e212e10a, 0x223f8601a555e5063, 0x265f35b1a544deb33, 0x2fd67ec42344e86bc, 0x32218024076022fd4, 0x23a5242180118c07b, 0x2744297acd044cad7, 0x336b18d1d5c648320,
  0x2fe993a3f65fc0000, 0x2b6614b2d90518fe5, 0x32cd086906c63e6d4, 0x269513598f166ab09, 0x20068bc197c0106b6, 0x32607eabf6c00005e, 0x25874379f3490a716, 0x275732facd8cf8219,
  0x30e226fa3f523c6bc, 0x2fd7805c0a816663e, 0x301d808bfd04eeff6, 0x2fdc810c1f2149004, 0x2fdb7f11634ddb1e9, 0x30301be868e020fd5, 0x227735bacc859a0dd, 0x24dd13b0c95644b2f,
  0x30d2843410a0471a8, 0x2b0c938461565f100, 0x30f0922c55e13331d, 0x28cc42509aa47ab33, 0x297931e2cd55ba37c, 0x220429a8b2e5a264f, 0x27511922cdcaa8485, 0x20009b59d9ceae745,
  0x32748d43f65fc11e9, 0x307f86942b203d023, 0x275732f1add670b09, 0x20b331f43889be6bc, 0x22777fb3f5e01702a, 0x30a48024076022ff4, 0x2fe08f4bf7204307c, 0x2afc34a9c32020fd9,
  0x26ed1e14a2e61a6a1, 0x305890bc43cdf23bb, 0x323459bbfbdfd90c1, 0x3046898a55e53f137, 0x274559cabfa12f2b0, 0x232029514c0a68536, 0x20009b58c68eae324, 0x2fe02998b2a10d1a8,
  0x301e81bc0424e8fd9, 0x2b092971a260ff101, 0x26b61922ce8da831e, 0x20009b59d9ceae65e, 0x31a88083f65fc11e9, 0x30d2843410a047274, 0x22c529a8b0e5d7100, 0x274559c94cc594537,
  0x26d32961a24a5eb34, 0x2b3b5848c74da231f, 0x2feb815431a1c53c3, 0x2fdc810c1f21480b5, 0x2fe08f33fa6020fdd, 0x209a1612cb9fc6fd9, 0x310b8cc24901588fc, 0x30488594c063132d5,
  0x26b759c197d66cff9, 0x295794fc4de468b3a, 0x301a84bcac208d131, 0x26b71922cf08a5240, 0x21659071378cbe2c2, 0x2fee816bf91fb50a1, 0x2b297fac291fc7064, 0x291e4b2cdbe45c2c9,
  0x32165978ff0588b21, 0x227626d89d09a6907, 0x225426c23f649e4dd, 0x320e32f8b08d6eb3d, 0x2fd67ec3f6a14316b, 0x2ffe7ef3f6dfc4fe8, 0x31798a540c1fe2fd5, 0x302183e42909beb3b,
  0x300980cc92a3d2fdc, 0x2ff57ea3fd1fcafe9, 0x26ed54cc1586fe1a5, 0x2b3c7f6416221f3b1, 0x301e81b84295f2324, 0x21169694b46115305, 0x28135c690aa05297c, 0x29820971af454e66a,
  0x26c3159c0124d101d, 0x265f1612cf935b29b, 0x2fe47ed42862d720e, 0x2fe37ee40860f90a4, 0x2b2235bacf6020ff5, 0x2b3f5948b21648325, 0x22c32692cd0eae6b7, 0x2fd87ed49be1c44de,
  0x226a4bebfd5fe8fd6, 0x224d0308de114e053, 0x28c703c93644984db, 0x20464520131140067, 0x22732d289b4b288b0, 0x302183e42904de59b, 0x2fdb7f1492a3d2fdc, 0x33b102d8e8c6fe1a5,
  0x285e8439af0c23014, 0x26941b61a806c66c8, 0x210a575c888d2038e, 0x329484341360d506c, 0x224f2422354cc88ce, 0x24d72c99354b244dd, 0x316b907197d6808fd, 0x30e959dbf91fb50a1,
  0x2fdc810c1f21482cd, 0x30192c69bb64951e9, 0x31e67f4c041fbb009, 0x2fd57edbf89fb2fe0, 0x2ff57f1bfd1facfd8, 0x22c259f40c06fa1a3, 0x226a4bec42d2480ac, 0x259413996944de59b,
  0x20538c4cb5676c26d, 0x237885923300b48a7, 0x26b759fbfe6090061, 0x302393a46a064ab22, 0x22c5880434a10d042, 0x27455918df8aaa537, 0x307802d18460cd00a, 0x263c59ac19d5ba37c,
  0x2535165cb44c9e979, 0x255424288109ba24f, 0x22c235b94dc648b41, 0x30a113a059641c65e, 0x2fd47eb3f61fc8fda, 0x302183e4292063056, 0x30198323fba3d2fdc, 0x30107fabfa1fc7009,
  0x2b218d40b25653039, 0x30d2376a4d60462c4, 0x303780f3fb20b110f, 0x321b9828c8c1ff07f, 0x32684c104a8d7870c, 0x3143826cda8d862b3, 0x205c852abf0d40657, 0x32bd83541b2601087,
  0x30e29a01add68400b, 0x265f5a000020550c6, 0x302183e42909beb3b, 0x2fd67ec492a3d2fdc, 0x33b11bf8695feaff4, 0x2b4129a8b0d70c2c6, 0x32b008895aa262324, 0x22c235b0c91686afe,
  0x31518711d9c59465e, 0x22c8593bf8dfc8fda, 0x30c68714d01688b29, 0x30a432fad0000102a, 0x2fd97f03f7204307c, 0x2b4335bad0a020ff5, 0x31314abca7e26f234, 0x324080d425e561046,
  0x30a18b5c83968a452, 0x302183e4291fc8fda, 0x31e67f4c041fbafdc, 0x24df59dbf8dfb2fe0, 0x20ac1612d10cbeb40, 0x318996aceda216924, 0x26b759fbfe60910b2, 0x295794fc4de468b3a,
  0x301a84bcac208d131, 0x232532fad188a5240, 0x302a8b59d9ce8a757, 0x26b7580c0423d2000, 0x302a863438968eb22, 0x2fe98083f7416afeb, 0x30a47f1bf65fc11e6, 0x2b458f4bf7204307c,
  0x290f07223f413c2ca, 0x32178c4cbfcdf2943, 0x304882c430616510f, 0x323459bbfe5fd8fef, 0x3097088c1ea53f137, 0x301a95844c4cbeb46, 0x2b48162c854d6eafe, 0x25914e7997e4c691e,
  0x31278630588e28380, 0x303f7f93fec16afeb, 0x20dd9874b3dfeafe3, 0x22c847e1bb52b02cd, 0x27db47c82fd77a2da, 0x2bb835a1ba47c49a9, 0x265f35baef16922f4, 0x31aa93785887009cf,
  0x30567fa3f51facfd8, 0x2ffe7ef3f6dfc4fe8, 0x31798a540c1fe2fd5, 0x2ff3807c0fdfe4ffb, 0x30787f5403201d0a3, 0x302735e9eb86fa7da, 0x29ad802419e08701d, 0x265f9dcad293a46c9,
  0x30c60b11c50700591, 0x20b28513fae24e70e, 0x2b494e7467c60cffb, 0x22cb04f45226c2bbc, 0x2b2e13c1379532ff5, 0x26b75a5ad2123e3fc, 0x216238a0e00b2265f, 0x20b57f5c49ce1d0c6,
  0x2ff24e7467c60cffb, 0x2fd67ec3f7601f03f, 0x30a37fabf51fc6ff4, 0x2b4982b3faa01900e, 0x22c25a543026c2bbc, 0x31065e78c2631310b, 0x311135ec5923347fb, 0x269557940ca00901d,
  0x2b4c4be937c47f0d5, 0x216238a0e00b2265f, 0x21649a6c49ce1d0c6, 0x303f7f9273a33e306, 0x2fdb7f13fb9fe700f, 0x26b75a59634606fd5, 0x31421be26946fe1a4, 0x267983441721a70b6,
  0x300b81543182c4b4d, 0x2fd485209d60aefd7, 0x300c807428e15d010, 0x2fe97eebfc9ff6fea, 0x31e681fc03dfe6fee, 0x319f1834da4702b47, 0x237e8cd4af16989ce, 0x3056821c1ca015051,
  0x270e96bc29543301d, 0x23810d3401e0051d0, 0x24df5a7a45cb22306, 0x2fda8508e04cbf3b9, 0x31047ea3f59fb0fe4, 0x2ffb96bc29215d010, 0x2ff38f4bf7204307c, 0x2fdd7f198f969b0b9,
  0x2b2e13c40e63ccfe9, 0x20dd165836d23e3fc, 0x29240578b212ca2cd, 0x291a495031124c0b8, 0x23245948c7d23631d, 0x31a6980c60a5332d5, 0x310737f2c58642108, 0x2b5013e9a9d59d0f3,
  0x33a435b8180d2a05b, 0x2fd4832bb2dfaf00b, 0x30d584ca29d01b032, 0x23255a89eca1e106b, 0x29554c112112f826b, 0x308a820c6b8cbe274, 0x32f4001a93dfaaffc, 0x2008528438c42a777,
  0x258510c961c43658a, 0x202a88ca1e8680217, 0x30a11c0997e772b52, 0x31047ea3f59fb0fda, 0x21a583e4292063065, 0x2b4d96bc04249437f, 0x300980cbfee15c63e, 0x30397fabfa1fcafe9,
  0x33b1376aa649beb4f, 0x2aaa82c2d9c53710f, 0x307f81bc079fd810a, 0x26c23ab816d6a1305, 0x30878652e48567014, 0x306b4c190f4d78730, 0x2b8c153c53a0d506c, 0x321a55a9efc63e12a,
  0x226a3d943c114836e, 0x24df5a99d1464ab51, 0x238135b8181668757, 0x2fd67ec3f91fb50a1, 0x32d785242ba021065, 0x31e97ee40860f8ffb, 0x2fe57f4bf8cc7cb4d, 0x301d980bf51fb2fe0,
  0x23c29869a556a1004, 0x2b0c7f6416221e6ed, 0x2b118c114be26f234, 0x2290827425e4ac111, 0x265f35bad50830b65, 0x30a47f23f6a142381, 0x2b4d96bc04249507c, 0x2fdd7fdc2b9fc663e,
  0x2fd47eb3f623ccfe9, 0x30658820dfc34aff5, 0x310b49202b0584b52, 0x2ff982442ca3132d5, 0x33b113525f49beb53, 0x229b46381e514804c, 0x210a555016c746b67, 0x236c364217a10d014,
  0x27455aaa33e528694, 0x210b19014a8a60536, 0x2fda3a318fc634324, 0x303780f40e6021274, 0x228e8808c8c1ff07f, 0x26d44ab041e436533, 0x2534344ad9c84252f, 0x26b61610c916ac29a,
  0x30107f23f6a142381, 0x307c7fdcb5e1490ae, 0x30647f747a5fb9021, 0x2fd97f03f8cc7cb4d, 0x30238d40b25652ff5, 0x22c5975c4021a5042, 0x31859d1cbf96aa537, 0x209e162a4d62906ec,
  0x26b6192ad5d6422cb, 0x31d03a318fcece65f, 0x29760a2c60a1a10df, 0x32f108541b88a9256, 0x2b58309ad9c843097, 0x231a1920c80eaeb67, 0x2fe57f4c6a000136b, 0x24234ab9085fb2fe0,
  0x2b59584c50259a10d, 0x2fe47ed428470265f, 0x2ffb96bc29215d010, 0x2b4d8f4bf7204307c, 0x2b547ecbf81fc663e, 0x2b568d40c956ae6b7, 0x30d2885c10a0462c2, 0x318929b8b165d7100,
  0x2ff982442c8e8ab55, 0x253316514bd669086, 0x253514d46ad6ceb58, 0x22c219224796b4689, 0x316a906c0a8166381, 0x2b297fdcb5e148169, 0x22cb06dcb3dfea2c9, 0x23819dc8c916b6b21,
  0x307c8523f91fb50a1, 0x30107eb3f606fe1a5, 0x265f5ac98f969b2d7, 0x2a577ef3f55fb72ce, 0x2ffb85709d561c008, 0x2fe392547a5fb9021, 0x30397fac799fd2fdd, 0x291e5ad434a0471a8,
  0x33b126f89e165e3fc, 0x291e18ea474594b41, 0x297c5321be528631f, 0x297e323c85c644687, 0x26704ab84252c20f5, 0x263f3b3997864ab5c, 0x2fde7eabf6e59d10d, 0x2578898c608010a57,
  0x2b5d342cac24ac111, 0x2fe47ed42847026b7, 0x2ffb96bc29215d010, 0x307c31f2d35fb2fe0, 0x2b5c32fad65fb9021, 0x2fdb9673f59fb0325, 0x2b0e004295dfbcfd5, 0x2fe97eebf8e670275,
  0x2b5b82b3fd5fa91e6, 0x32d5885a4901582c2, 0x2b537fcc122165189, 0x28c703c89a92fa4df, 0x21fd02d8e8c9087cd, 0x23815af0dd6028ab6, 0x30a48083f91fb50a1, 0x30ae7f198f969b2d7,
  0x302183e3f65fc0ffb, 0x23255ae197d6b2fdc, 0x2b563abace8d6eb5d, 0x3189883442e1b22c2, 0x30107ed42856be1ac, 0x2ff27fdcb5e1490ae, 0x2fdd7f73fce01f03f, 0x30a37fabf51facfd8,
  0x263e5a6bfaa01900e, 0x30279b48e056bd134, 0x304383940297be306, 0x310432f2a6e0a3088, 0x3032350a77a20f065, 0x329086accc0d2ab50, 0x336137c0b560b10c1, 0x297d1612a649beaab] : List Nat).map (expandReplayWord 5)

def c_S5 : List Nat := c_S5_0 ++ c_S5_1

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem seg5 : ∀ a, EntriesSat a c_B5 → EntriesSat a c_B6 :=
  checkSeg_sound c_B5 12 c_S5 c_B6 (by decide +kernel)

def c_S6_0 : List Nat := ([
  0x2fd87ed4910702b60, 0x20b85afc291fa8fd6, 0x2ff588b442923c400, 0x2fdd7fdcb5e15d010, 0x20ae4920f623ccfe9, 0x323b16282b61fa2c7, 0x306588219781b9315, 0x2ff17eabff22c325e,
  0x29304aac529ffcfde, 0x292081cbf94e423f9, 0x23214910c8d24631d, 0x20b11924ac924313b, 0x210d215a5f022c664, 0x20048961da4c7ca7f, 0x26d92999b692ec145, 0x252b36b437e1a0531,
  0x2248587091c9b8563, 0x307c925268cd9c4df, 0x30214f08668dc61b6, 0x2fdc479103c6fe1a5, 0x211122a18c81e13b1, 0x20978274bc4c909eb, 0x26c8338ae34854908, 0x330b35e8a9cdf23c0,
  0x22888609a853bd217, 0x32445b09045fdeb71, 0x32d785242ba020fda, 0x2b5f81cbf95fd2ffb, 0x2fdd7fac4591fd297, 0x22c705724907b11e6, 0x331591d8b1415b0fd, 0x2922191a48c63a920,
  0x23249592486276321, 0x242b4be0458cc80b1, 0x265e06e247880010d, 0x2ff286fc3412ec145, 0x300f81fc4d0c7ca7f, 0x2b607f5403201d0a3, 0x2bdf183409e6d2381, 0x30973b39a68222812,
  0x320f227ae1858d04e, 0x300e851c2ba020fda, 0x30a47fac0e5fd500c, 0x2fdd7f03fc9ff72d7, 0x31e67ecc0fe01efe9, 0x310a4920f60170b5f, 0x20ad31f29fd23c400, 0x311691d8b1c15c2c5,
  0x292289dcc562690fd, 0x23234918c75240321, 0x30db32f037063e921, 0x319f915ad5cd6eb61, 0x2b638ae86907030f9, 0x2fe90004dac64810a, 0x231b50c3f65fc0fe5, 0x30491920b2d6c8aea,
  0x30398084255fbafda, 0x291d190a47c63691c, 0x26f94a18c7d23c31d, 0x32171911a1d2f8a64, 0x21094b083d52fc647, 0x23241612d94ce0957, 0x2fe47ed0e064e52af, 0x2fe30852d8c596b64,
  0x30b17edbf88592b29, 0x30647f742e5fe6ff7, 0x30109254ae676920f, 0x333989d8b11643039, 0x26ed49a934d20f216, 0x2254846443e49f3b5, 0x26ff577cec60b04d9, 0x301e8592d98538fec,
  0x2b665ac3fe6237048, 0x2fda1c0c9ca55e324, 0x30307eabf6dfc4fe4, 0x301b81a4026032fe3, 0x2b650852d8e02120f, 0x3189387a9fa2162c2, 0x2fdc824408616507c, 0x3086821408e3d2ff9,
  0x25331654bae2010d2, 0x30dc8e446ad6ceb58, 0x2a943270b2ca68689, 0x2b8e155c0a64c2003, 0x22b24bf90c8cd4813, 0x298321e8c74236b92, 0x24df5b384a863cb09, 0x23819394abc58470f,
  0x304a8163f8dfc8fda, 0x23245b340ae081071, 0x2fd97f040421bf0d0, 0x210a583425e08d0b7, 0x30957eebfddfb6fe2, 0x22cd4934c3e07320f, 0x26ed4ccca589ba246, 0x290f072443c594aa4,
  0x301e8593fb2313058, 0x264f4bcbfe6115048, 0x22c2387ada0299075, 0x2fe47ed0e064e52af, 0x30b77ecbf80648b66, 0x2fdb7f1042960d046, 0x2fee85cbfcdfeefe3, 0x3040907c255fbb064,
  0x2b6782541c605702c, 0x30b237fabbc59b0e9, 0x297986641d5ff3048, 0x30668a9255420063d, 0x24dc4ccc3020c7078, 0x26b513a016d6d223d, 0x28a61b8c1844ec691, 0x32774620e6514038b,
  0x2b6a41009bc0d3278, 0x263d32489d00b4060, 0x2fdb7f14df0d786c2, 0x237e8f840520250b1, 0x26a713a2dad314add, 0x26a231e9924d226b5, 0x2fe283098f8d786c2, 0x205b5b4bf52162fdb,
  0x28d21cbca8c0c0b6a, 0x307445b8ec91643b6, 0x227304509ac0d706b, 0x22c226fadb25ba083, 0x2fda35b8e064e52af, 0x23245b31c3d6d0fe4, 0x2fd97f040421bf0d0, 0x210a583425e08d0b7,
  0x30858183f55fb6fe2, 0x321d7fbbf8dfbd0b1, 0x2fdd85cbfccdf61b2, 0x2278987c0e641f095, 0x24d31208b3524cb2e, 0x329626e89189b2244, 0x3076376a66523e3fc, 0x310f165836e413082,
  0x330182c0b211f92d5, 0x20cc49503111f20bf, 0x23e27f624281d291d, 0x240a3868fb65326e9, 0x31a64d4862603cb1b, 0x308a3518a0139a193, 0x29795ee1af17706b4, 0x26953a01a4a5a264f,
  0x2b6021c4b4a5f4764, 0x264833ece89708443, 0x26b415b1a4055f029, 0x285f1aacaa65070d9, 0x31718adc4194de356, 0x203e4379dca4792aa, 0x234f87d10a43c8219, 0x2040921c3ce232a7e,
  0x2a6b0f3cb962d285b, 0x325513a2dacc9635c, 0x22c85b68ed916608b, 0x271a9ac9378c9c6ff, 0x30f30594289fd6716, 0x312826989e49ba27b, 0x322e9b7bfde05b167, 0x225459d262c9b0a92,
  0x29271ee24ac7ceb36, 0x28fc16282d858e0c3, 0x23819394abc584b6e, 0x23245b33f91fb46b7, 0x2b0682342ddfb2fe0, 0x2ff77f1bf6dfc410a, 0x2b688323fba172ff3, 0x26ed54c937d6d870f,
  0x308a80f3fb20b110f, 0x30d99d14be8c9e979, 0x24d313cc3ce1f5106, 0x20c41642db49ba27b, 0x24d7486935521892a, 0x227402dadbd317299, 0x237183089d8d2a691, 0x32774500e2e1328a6,
  0x323d034c55e4f12e2, 0x22123329af240cb70, 0x2fe29be0020c9e63c, 0x237e8f83f52162fdb, 0x269113a2dc530aadd, 0x266535e1b08d44695, 0x2008353993cc78212, 0x30b17edbf8a0c263e,
  0x2b7002dadbe024fd4, 0x28d21cbca8c0c1024, 0x307445b8ec91643b6, 0x227304509ac0d706b, 0x3272957adca5ba083, 0x2fe27f23f68d6e381, 0x2fe37eabf7a162fdb, 0x30193a99a717966cc,
  0x30957eebf95fd3009, 0x3030808483dfb2fe0, 0x307a94fc4de468b66, 0x2b6e84b842960c111, 0x33b6885a4901582c2, 0x224d26c89323132d5, 0x30867fcc1221644db, 0x263d4bcc332529075,
  0x21009304984006a94, 0x29848149920cfa955, 0x266a409ca0e2a4664, 0x279d4be04594ba31b, 0x315b833137449e86f, 0x24230de260825d171, 0x267c53f0d3d71a42a, 0x26bd153c9a20f0218,
  0x285a021a1240511ca, 0x235b9729b0c567063, 0x215252c874618064a, 0x263919c1354472962, 0x22cf4a884996e645e, 0x2bb93491d0486e6a3, 0x23e337406253506b4, 0x24de47e935c4b2b08,
  0x22745b89a404b931d, 0x2b731d5a3180ff255, 0x304905999786482c3, 0x301090784296c6fda, 0x307c8c49c3d4fd10b, 0x2ff97ee41220430b2, 0x30d2843410a0471e9, 0x22ca29a8b0e5d7100,
  0x31c88d5ad9d6b0533, 0x265e1922dd0d130dc, 0x2fe47ed0e064e4eca, 0x2fe98323fb9feefe3, 0x33b4907bf65fc0fe5, 0x2b2981cc0424952b9, 0x22cb5b204296c62c9, 0x313b1622c84586b73,
  0x310f9da9bb526b339, 0x229c7f64ec60b108c, 0x24234ab908603cb66, 0x232307fc46e59a10d, 0x205a13a2dd4d0f140, 0x263d35e1b08d4e649, 0x2fdb7f14184d6e63e, 0x32a30302da9fa90b1,
  0x23b24638ead1a4397, 0x226b035c1ae0e88b7, 0x2b7696e820c4e607d, 0x325580b98f4d2a275, 0x24df5bb8dc1148052, 0x3049863197864a537, 0x2fdb7f13f920c26b7, 0x304685bbf65fc10b1,
  0x210a925908d6cc29c, 0x308884fcb2a262fe3, 0x304081d41c6059073, 0x325384abf76095232, 0x2fec82c443cdda999, 0x2b76982c0de11501e, 0x30b97f9bfde056275, 0x2aa437faade52d30f,
  0x292a062c2ca4122ca, 0x32998244b54df2943, 0x30c18d33fe6603217, 0x306d8384a51fdf086, 0x2b7582ccd38d40288, 0x31ec26e1378594b78, 0x271638d02e238a2cc, 0x336f7fb82ca144feb,
  0x2b3a4c593691fb22e, 0x23dc4958f9d66c255, 0x22c505b0b1c186927, 0x271626e13796f28fc, 0x271a05c47145991ec, 0x24d54878b296f0000, 0x28fd26da4489ae910, 0x2fda35bc12618cb7a,
  0x2fee85cbfcdfc6fe4, 0x3010907bf65fc1064, 0x265f5b942c5fb6fe2, 0x295794fc4de468b74, 0x2b6614e425e08d131, 0x309f965042a496423, 0x302c82040ea0e7088, 0x325382541c646502b,
  0x22c35bdade49beb77, 0x2fda82482ccc7e324, 0x310b808483c214b63, 0x30b283e4624e1ea7e, 0x31e97fcbf72091021, 0x3100869421a085023, 0x2b675ac14cc5952eb, 0x30dc29a8a6a3911ab,
  0x20b831f8b156f8689, 0x33397f1bf920c2716, 0x24d5484134d20f216, 0x308c875433649f3b5, 0x28fd26d89549b2254, 0x20b331f8b10648b7d, 0x22c9594bf6a0922ce, 0x2b21161adec596b64,
  0x263f1928b08222b7e, 0x30417f24184703272, 0x2ff77f1bff1faafde, 0x2fee39d9a757666cf, 0x25788a3bf95fd3064, 0x2757588a5288ca009, 0x215532f295ccc8115, 0x21450019da61b2632,
  0x276722a40a620c976, 0x312884f99213d70fa, 0x316784425801ef0f3, 0x275120b4d789a6279, 0x31ff81641023f1073, 0x24de568424609502b, 0x21105bf892561e932, 0x32567ed1d1864a957,
  0x3097808483e1bf0d0, 0x2b80210ad9853904e, 0x2fe47ed1adc703272, 0x2fe07f2bfa60c8fee, 0x2b7a7f1bfde41efd9, 0x33375be8b156f863e, 0x275758884416fe956, 0x3106885c364584b7e,
  0x31cd167ae04359189, 0x23234958ca615b20d, 0x2928190a4a8636927, 0x23245c14ac925231d, 0x22c33263f687020b9, 0x3010164993459664e, 0x22cc3258b3d703039, 0x231d4900c8524513b,
  0x2b839592484646923, 0x30398083f68d6f049, 0x2b8084abf65fbafe0, 0x22cb3270b24c9a0b8, 0x2e738bfae0858664c, 0x2fde7eabff059e92c, 0x2ff1166192cc7ca7f, 0x2b7f8a5497a304ffe,
  0x298809d9c84cea110, 0x26c03bc91313c219a, 0x30107ed0b3d70904f, 0x2b855c08c95259039, 0x22cf5c23f68d6e381, 0x21655c1c2ba02120f, 0x2b1c82a4259ff517e, 0x31058319c3969c6f8,
  0x23800b2ae195b90fa, 0x2b849b4c041fc8fda, 0x2fdd7f942ba41e2cf, 0x30197f9c0d1fdcfe9, 0x303f80798fd57921d, 0x22f838b8bca3cd2b9, 0x237c4d2cdb5fc471b, 0x30d385b4b8dfc6fdb,
  0x2ff182e3f79fab3bd, 0x30cf89b41fa0d0ffe, 0x3021842c67a04b26a, 0x303a8dc9c3860d119, 0x3232815cbee059040, 0x2b79824494e095071, 0x2ab79879bf86124de, 0x22cf5c23f68700b87,
  0x2b869b4c2ba02120f, 0x302f81ac01a2fc165, 0x33613872d38df0b1c, 0x2adc37f0c24e402fe, 0x20b57f5cdac648b88, 0x2b858323fb8700b87, 0x2b84765bf5c7526b7, 0x2b7405cae0a41e2cf,
  0x2b7c31f2d99fc665e, 0x2fda870ae256fa2c5, 0x30df8680c91710fe4, 0x2fee85cbfcc700b87, 0x2fd97f04255fbb064, 0x320f167ae10d6eb85, 0x30467f1c2de6db010, 0x24239202d98539097,
  0x319f915913821524b, 0x265f5b40b0e6e30f9, 0x307191940ae059040, 0x2b8a5bccad64a704a, 0x2b851c02e1c00136b, 0x320f765bf5c7526b7, 0x22cf5c2492a5733b4, 0x317f5c43f65fc1010,
  0x2b897ef3f55ff8e73, 0x256a0882dfd2ad341, 0x265e52b8024af0534, 0x309f5c30b10eceb57, 0x24de2aac220a6e2c5, 0x227681d2cbc4ef073, 0x303b33982e16fc4dd, 0x2b8490785a62d520d,
  0x21655c50e0170e2cf, 0x2b1c82a4259ff517e, 0x31058319c3969c6f8, 0x23268e042055b90fa, 0x24b8765cdca5b04d3, 0x24875c7bfda6e518a, 0x270f26fae4222b372, 0x20b57f5c1264de6b7,
  0x30957eebfd6077081, 0x30be7ecbf81fc736d, 0x2fe9804c066253046, 0x297d919c53d55efe5, 0x32208c09b20e6f093, 0x2ab0986caecd2a9ad, 0x33b932f9c3d723270, 0x308105abfae09326f,
  0x24875c7c62a0772d8, 0x2fdd7fac0c60acff4, 0x2fdb7f13f8e6db095, 0x312982342f9fb2fe0, 0x2fee85cbfce013019, 0x302c8203f95fd3064, 0x30e95c8412a0e302b, 0x26ff57793716f22cd,
  0x301a8594338216ab3, 0x31817fcc24e05d048, 0x339e9b54076729220, 0x3032896c3fa09b004, 0x312e8b94d28d2aaf2, 0x2ab0466a11a577159, 0x334589fc3023aa6ec, 0x3173327a5e60d506c,
  0x326f9dc997d72422c, 0x24875c782d5fd7049, 0x2ff481dc2065b118a, 0x2ffe7ef3f6dfc5056, 0x30957eebfd5fe2fd5, 0x30be7ecbf81fc736d, 0x2fe9804c066253046, 0x2b918bcc52a060fe5,
  0x32338a798b139f0fb, 0x301d910460612697d, 0x32bb34aa6b6537004, 0x30c026f2a64dd8ab0, 0x326f9dc9c3d72623f, 0x265f5c902d5fd7049, 0x2fe39b6c255fbaff5, 0x30408323fba172ff3,
  0x3232815937d72102c, 0x2b945bcc94e095071, 0x2ecb9b941264df3b9, 0x30567fa4b6231503b, 0x312982342f9fb2fe0, 0x2fe980dc0d2013019, 0x30fb5c9997d724fe5, 0x297d919c53cc589cf,
  0x322099dc6061270a0, 0x26b75cac29543301d, 0x318a05abfae09326f, 0x2fdd7fac2060772d8, 0x2fe07fa3f8e6db095, 0x2fe9894c11a17cfd9, 0x310b1612e520acfe5, 0x30ce83e4624e1ea7e,
  0x301a824042cc590b2, 0x339e8c0ce5205cff9, 0x303280219793ef01d, 0x297d95dc354d2aaf2, 0x23c29869bb15604de, 0x26bc02d9a9cd2ab96, 0x318a84689d0d6c65f, 0x2b03137acce2e50fe,
  0x30499378b08e1eb97, 0x303b8c53f91d97372, 0x2fd57edbf88d6eb95, 0x2fe39b6c255fbaff5, 0x304685f3f65fc0ff4, 0x30b97f9c026033129, 0x30407f2bfa60c8fee, 0x32b582541c605702c,
  0x210b55993716f302d, 0x3030162a4fe035252, 0x30ce849c0b8dfeaef, 0x301182448823030b2, 0x339e9ca3fe40b4b04, 0x32705584aecd2ab96, 0x20c39a28b192b0b0c, 0x22629694a665a292a,
  0x270e5cc204e05266b, 0x2fe081dc18a1286b6, 0x260583e44c2252fd9, 0x326f5cc9a66042767, 0x2b9835bae540010e2, 0x210d5cd2e5c587371, 0x304992202cc4e84df, 0x263e5ccbb2e7891c0,
  0x2fe57f4c4a5fb2fe0, 0x26a03971b20e6f02e, 0x24df5cda77a617181, 0x31c0824c9122ac274, 0x263e5ccbf8dfc8326, 0x312982342f9fb2fe0, 0x29b8315842a496b9a, 0x30913762ab93c062d,
  0x2b1e350199935816b, 0x2ff937f86b579d0dd, 0x31560302e708ad0ce, 0x303b840c18a1293b9, 0x30be7ecbf80c7cb99, 0x300980cbfd6253046, 0x30e95cdc195fcafe9, 0x210b5599be553c2cd,
  0x302e860c06a42f1cc, 0x24149104605fdf093, 0x2b9d4ef48a220e960, 0x318a0004e90d6e061, 0x265f3ab4e304e8779, 0x2fde7eacb39ce64cb, 0x30949dc9c3d73ca57, 0x20615ce98f9733062,
  0x22c932682e1738ff5, 0x24dc339cb1459664e, 0x20dd92f4ad859864b, 0x2a577ef3f55ff865f, 0x3372824c91234ab9f, 0x2fd97f03f92076ecb, 0x30fb5cf411a17d129, 0x2b99086453cc589cf,
  0x300980c818573a63e, 0x26955a8441e441093, 0x2fe57f49bb15612bb, 0x30a080dc0d230302e, 0x2ff5832997953733b, 0x2ba05cd1379532fe3, 0x318a81dc18a1293b9, 0x263e5cc921d71f081,
  0x2fe081889d6366b9d, 0x2ff5894c11a17cfd9, 0x2fee80dc0d2013019, 0x262c4e7c3ed73d064, 0x333b849c28021914f, 0x3032826c41e6d5220, 0x264e1649934170b9f, 0x22cc325a4987c02cb,
  0x27c8467a040ccc0ba, 0x311a8bac6c914d2dc, 0x200b95ec53a3f713f, 0x20b57f5c126488ba1, 0x2fe031f2e66077081, 0x3019894c11a17cfd9, 0x22c25d0018573b009, 0x270f53f02e4c9910b,
  0x210b31646260f8fe3, 0x3093824406a1650ce, 0x339e883ce52440ff9, 0x2feb824c285744ace, 0x303b96c462a1020b5, 0x22c39b8ae60d6eba1, 0x30be7ecbf80c7cb99, 0x30b97f9bfd6253046,
  0x2fdd7f2bfa60c8fee, 0x302b8164101fc7095, 0x2b79816cad6095071, 0x2b0e123842d5664dc, 0x332a162a4fe035252, 0x30821652b4205d296, 0x22752d7243c1c9181, 0x30118c4c074dda958,
  0x30b286740112a8ab0, 0x2ff9353ae5a09115e, 0x30945d191692ce14e, 0x2ba131f2e65feb062, 0x2ba2161cdc57306b7, 0x22cb3270b24c9a0b8, 0x22cc3259370ce72c5, 0x2ffc32f83764bd2b6,
  0x24df5d2295dfbcfd5, 0x20b835ecd50d4665f, 0x271638d1be8d2e63e, 0x2ff70594289fd6714, 0x2b34128cc3dfb6fe2, 0x228059d099166c258, 0x23dc4928f5252cb1a, 0x290b20524ac7ce927,
  0x20c733382ee57f231, 0x200333c992c1d666b, 0x335402e9a9974a7ea, 0x318a840c184c7c060, 0x23ae5638ebe063065, 0x226d04092044548b7, 0x284a24221344de082, 0x28a74272adc3f88cc,
  0x26a337f997d74c376, 0x263e9ac9c3cd7b354, 0x271438b1c68df4697, 0x31608dec622144feb, 0x2ba47fb8b262ab271, 0x270f088ae9d5de4df, 0x303b840c18a1c3359, 0x2bcb3661a59746ff7,
  0x26fb0d94874ea669c, 0x303485cbfce013019, 0x2fe57f4c191fdd01b, 0x24368a3ce6612afdd, 0x2962230a60888297e, 0x26c20979af8241321, 0x2ba502e2160d44153, 0x275722e259829e6a6,
  0x265f5d343ea20d0d9, 0x2249587aadc9bca8d, 0x3062870cd64e1eba8, 0x26965d1bf65fc103b, 0x3203088ae9e4ad24c, 0x29774e72ea557d04e, 0x2fd97f00c9a381049, 0x302192b4930d2cba3,
  0x304e90184448a8fdc, 0x304938798f975462c, 0x2ab834b2e8e074000, 0x26bd26faead7500b9, 0x2feb38a1a5cc7e0b8, 0x2251987bfdc1650a2, 0x32124928f5252cb34, 0x30498ab0445758947,
  0x318a96c40ec16afeb, 0x307182540b1fc7081, 0x263e5d53fde057040, 0x2bb33679a5974703a, 0x2fee85cbfcce7669d, 0x30957eebf95fd3064, 0x30654a5119628f399, 0x205c42c1a282ad321,
  0x26f954f0b361d2bab, 0x2b0e123c85c9b8b79, 0x2ad07f7ca5a6550c1, 0x20f996ac6524122ca, 0x226b321199449e6a1, 0x2047137a125162363, 0x248432b09c409226d, 0x31565d69a044e4006,
  0x2fd97f00c9a381049, 0x2bac92b4930d2cba3, 0x2bae55f413a406111, 0x214719347020926b7, 0x22c39b8c3e5752976, 0x264d05c2eb4c7cbaa, 0x29659628b2cc9c2c9, 0x265f06ec97a2c22cc,
  0x2baf52bbf79faaffc, 0x2bae840c0ee0c50e1, 0x2ba37ecbf826f46b7, 0x30fb5d5495a498696, 0x21108a7c671fcd050, 0x21115d820d60cb399, 0x318a193470209270f, 0x22cb32702e175b081,
  0x26b75d718f975f03a, 0x3034804c064d2cba3, 0x31479ccbf95fd301b, 0x30654c111052fc436, 0x26c20979af8241321, 0x23a736421780b8858, 0x298809ea31c74cad7, 0x284b3bc913114e766,
  0x22269beafc4d2e484, 0x2fd57fe2780d8065f, 0x2948004295e20afde, 0x3049387aec528a2cf, 0x2fd97f03b2e7891c0, 0x2fdd92b4930d2cba3, 0x29241ec02e175b095, 0x262b827480c222bb0,
  0x3105848a780c5a9b8, 0x20b3030a4e459c949, 0x205c42c1b252906bc, 0x26ed16502e176485e, 0x272116719c04d4271, 0x271434b98fc4e86bd, 0x294a26faeadd97372, 0x22c34be8b2529e2cd,
  0x318a00041257667a4, 0x2fe97eebf8210303b, 0x2fe584abf66033034, 0x324c34b2e8e01301b, 0x2baf9bd1add75d256, 0x2fe682843ed76263e, 0x31479cc844229f19c, 0x30654c111052fc436,
  0x212f35f0482643031, 0x26c842f01710b06c2, 0x213d4638e995ae3a7, 0x226d03d11f4442988, 0x284b3bc913114e766, 0x2bf134baad86ec484, 0x24810fd197c44d37d, 0x2fde7eabff13c06c0,
  0x2948004295dfe3105, 0x232899c19c46922cf, 0x28590098868ee484f, 0x231643b009909a018, 0x266719b18f063c648, 0x220a55a07d95801f0, 0x26941b69a806c8adf, 0x21034b003e519c388,
  0x275120b09ac0c2954, 0x31f81381940e8a41e, 0x3063848c1e23ff066, 0x264c05c2ec8596943, 0x306234baed128a2c3, 0x2bb390e4ed2077081, 0x300287d41522fc165, 0x310584b411206b073,
  0x2adc848c0560c6ffa, 0x206149c82e12702ce, 0x213c02ea178d92948, 0x210b2231af50b0989, 0x23d849282cd2fa117, 0x242e7f2c3de562714, 0x242c859c06a406111, 0x321c9da02d5fd70fc,
  0x2ffa80ac5f82cabb3, 0x3063848c152005096, 0x26975da40ea0e7105, 0x26660594a81292ff5, 0x3279940c0b20806a0, 0x2b1e26f2a78c7cb1a, 0x2bdf3872ed84ee6b7, 0x2fdc81dc3f20c210c,
  0x301f29c245cb22306, 0x3246085913a1b9130, 0x263e3b3844576e685, 0x32019ccc206077061, 0x2bb841a9adc28f065, 0x265e3271c3cdfe0b8, 0x2ff781d3f920c263e, 0x3071815c0b2080fe3,
  0x24de5492c3d56f04a, 0x270f34b9bfd772249, 0x20b85dc4df0cbc64e, 0x303b87e412e5b2ab8, 0x303f90e3fc9fb2fe0, 0x2fdd7f73fce43b00f, 0x325631faaf257324c, 0x32e38483f886f89a5,
  0x2fde7eacef61a70b6, 0x307e8343ff9fe305c, 0x319e812c9aa19f136, 0x31b97ee4466043085, 0x270e5db3fe60912fb, 0x3086827480c222bb7, 0x2b8635b2eed7730aa, 0x2fe096cc0ee09637f,
  0x30213b39816524fd9, 0x226a37682e1778699, 0x270e35b997c4e8694, 0x30c07f1c205fc909e, 0x2a99161a5f49be23f, 0x30fc00048d8e1cbbd, 0x32d97ecbf8210303b, 0x273b34eaeccd9f129,
  0x304685f487207eff2, 0x2163566c4d0a6e6e2, 0x22d25ad91902187c4, 0x3153905c0260326e3, 0x2ff392e461dfcafe9, 0x23790bc3f75fd500f, 0x3043813c1786e6177, 0x31307fac02a0e4fee,
  0x21a5030ae74d6cbbb, 0x310783299795369ce, 0x26955a840c8d429de, 0x273b86accc12c20f8, 0x24147f7c212182b64, 0x294405c2ef0df11db, 0x23c0885137d5562c7, 0x33234bea3c881e909,
  0x3315162824859718d, 0x2941324825e4bd161, 0x29eb7fe18c81e0664, 0x265e5df00025a4005, 0x271638d469523eb2f, 0x20009d21af0d7c6c2, 0x26b754dc0ae0e304a, 0x2bbf5bccad64a7232,
  0x30fc00048d96c8694, 0x321c81fbfca5b303b, 0x26e282342f9fb2fe0, 0x27c40b1ab36268537, 0x21787eebfaa01e10c, 0x302782f0dcc2ee379, 0x30583a290725212bb, 0x323605c1ad978068c,
  0x318a840c3f016afeb, 0x300f7f93f765b303b, 0x21771bc85e1fd521c, 0x302789a417a07e373, 0x30437f9c1c9fdd00a, 0x301b81a44a5fb2fe0, 0x2acd29b9b8a08d0be, 0x30e58c00430f88163,
  0x2bbd8a9c82e013019, 0x302c8203f8c587371, 0x302b838c128cbcbbe, 0x2fe93b3114570c2c8, 0x337a7fac97230efe5, 0x293b816cac256b292, 0x2b0e12393716f22c5, 0x30821652b4252d32a,
  0x295813a96b921e0e4, 0x30ce86d40463126ed, 0x2b9634a2efc0b4b04, 0x29bf0d5a59c29c6a7, 0x2bc134dc120eae45a, 0x30fc765cdca46c0b8, 0x2ff33872ef5fc903b, 0x2fdd7f5487201eff2,
  0x303f1b985dc6f2178, 0x300a821c09e26905e, 0x304685f3f65fc12d9, 0x27c40b1ab34a6e6e2, 751655264524] : List Nat).map (expandReplayWord 5)

def c_S6_1 : List Nat := ([
  0x29ce0d2818573a6b6, 0x2b50350a77a20f065, 0x273b99825841f0695, 0x26667f7c212182b64, 0x32365e1476c8286f9, 0x33715debfd65b2000, 0x32c547f4a5d7822c3, 0x33159874b3e1fb116,
  0x2ffc32f83764bd161, 0x26b65e1a95dfbcfd5, 0x30fc81dc12d70c65e, 0x321c7f93f65fc12d9, 0x2bbb3b3981601f03f, 0x30881be269613e37f, 0x303b82584317881a2, 0x30be96cbf65fc10fc,
  0x321c7f914dcdc5046, 0x27c41bf9f0e01f03f, 0x2bc53cc8df134a162, 0x303b96c412d70c65e, 0x263f5e14b66315081, 0x32335e23f95fd2ff4, 0x300480ec04630297d, 0x3034910424e013019,
  0x26b65e1ccee14101b, 0x304b32f8df578ca19, 0x321d7edbf88c7ebc2, 0x30b6971bf75fdcff3, 0x27ea00199e677b0d3, 0x32d800049c8e1cbc7, 0x30fc840921d71f18a, 0x2ff431faf0a5b303b,
  0x297d919af11fcafe9, 0x30198024076023181, 0x2fdb7f14882127009, 0x2fe07f8bf55ffcfde, 0x321c7f93fd6252fd9, 0x23790bc4179fbafea, 0x3130807c0fc6e6177, 0x2ae8981cb02618bc5,
  0x2bbb1bf466978d29b, 0x29ad819273834a6b6, 0x2bbc5b21cee1aa695, 0x327232f2f205246ed, 0x318a840c0ee5b0000, 0x302c3872f1dfc6fe4, 0x303a815c1020e304a, 0x2fe97fa18fd7852d9,
  0x31814bec8cd788fe5, 0x300980cc01203b011, 0x31297ecbf82441093, 0x30a080dc0d22a720b, 0x26b750cc39630133b, 0x2bc95bccad64a7232, 0x30fc00049c8d6c6ed, 0x32d97ecbf82076fe4,
  0x210c5e24026033129, 0x22c39b8af1e2a720b, 0x307181640ae080fe3, 0x318080dc0d20952b5, 0x2ff226e2de605b0e5, 0x21787eebfaa43900f, 0x305e81f8dcc2ee379, 0x237e8cd2f18cbcbc8,
  0x22c882342f9feb292, 0x32b09bd1d988a2b86, 0x2fe231faf0858a93b, 0x2fe57f4c0c1faafdb, 0x22c64ac43024b9187, 0x3299968a4a8187345, 0x281381499ac4c52d2, 0x304b1bfadd8d4cbca,
  0x29670a7043178903b, 0x30483ab916937e1ab, 0x20009391ad979669b, 0x30fc7f2462a1032d8, 0x2fea90e403dfe503b, 0x23730bb8de42f0fdd, 0x2bc632f2f220bd03f, 0x270e5e3bf8c6fd19a,
  0x302b82041c609502c, 0x2ff431faf0a5b303a, 0x297d919af11fcafe9, 0x2fe08024076023181, 0x320b804c066252fd9, 0x30e58c0406e069153, 0x30ce37fabbe56aff5, 0x26a65e54368ddabc9,
  0x241c9484aecd2ab96, 0x32725e61a320b0745, 0x24875c7bf925b0000, 0x32d9840c62a0770fc, 0x2fe57f4bfd0c7ebc2, 0x30118c0a5f6466bc4, 0x300980cc0c600901d, 0x31297ecbf82441093,
  0x30a080dc0d22a720b, 0x2fdb7f1439630133b, 0x2ff57f8bf55ffcfde, 0x305e7eebfaa438ff2, 0x303f1b985dc6f2178, 0x22c39b8af1dfc700f, 0x304a838c0ae059040, 0x237d5e30026618bc8,
  0x2bcb94dc5e604f14a, 0x30329b52738e1e6b6, 0x315986ac134d2a9ad, 0x314858649c258873b, 0x302d16582789be23f, 0x24dc5bccb20dfeaef, 0x2bca9a2a33508d0ce, 0x226f4f4193d2f26a6,
  0x226c425121445912d, 0x2fe081dc12d79a70e, 0x2ff596cbf95fb2fe9, 0x210c5e218fd785129, 0x2a7f05c2f324b9187, 0x2bcd0001c38a70bce, 0x2bcf3434b5e15c165, 0x2bcd81dc184e1c10c,
  0x30dc80f94e179c165, 0x24205efaeda09d246, 0x26868b3058cd86747, 0x26393351ad8e1cbd0, 0x21655e6c1844e863d, 0x24875c7cb620770fc, 0x25385e74dea315081, 0x322b229043179f130,
  0x310e0b4474cd86bdf, 0x316585c44c93526b5, 0x218b8f90e08cdb1cb, 0x243934a840e472741, 0x2129030a0ce5d0951, 0x302442f40c6548691, 0x2ab61b922986e205a, 0x21fa466a1395d29d2,
  0x2ae310a1210bcc481, 0x238d3618e4956020f, 0x226d03409bd3d08a1, 0x29765b3042d7a284a, 0x2747210059579a000, 0x26c38bf427e2cd2ca, 0x2bcd83099702d0bd2, 0x300e8063faa1f8165,
  0x2a604e61aea2fd0a3, 0x263f32f2f4c32237c, 0x32ce92640ee103061, 0x200852bbf79faafdb, 0x2275587213c651338, 0x20294268060434772, 0x286c01821e805c849, 0x234131c0ce4c7831e,
  0x21685e9197468866b, 0x25385311d191ed10e, 0x29ba0b19a78ece8e9, 0x245008641b884e10b, 0x26b70a3ae1c8a2977, 0x25385ea2f40e1e2c8, 0x324c81d859579b061, 0x211031e42b86528fe,
  0x276e81a9d1c84f17e, 0x32c1364226208876c, 0x265f35b05a57aa13d, 0x32d8840c0ee1f9061, 0x324686e407ca70bd4, 0x310e086453d7a337a, 0x316585c26fcd93132, 0x21628f90e08cdb1cb,
  0x21033ab86ba472751, 0x24589742584824695, 0x214f9521a841f2967, 0x226b32101851c66a7, 0x306132f9ad97ac665, 0x2bd487e059579b03b, 0x324c923437203e538, 0x31398cbc53d7a337a,
  0x322392bc2017aabbe, 0x237c53045fa146379, 0x265f0862f5cf33258, 0x30fc0b2af36077061, 0x30dc80f94e17a92d8, 0x24203872f3e09d246, 0x300e8063faa2cc747, 0x30067fd40022fd0a3,
  0x2fef1be298205f035, 0x2ad87fcc111fd9141, 0x265f5ec2b5459f018, 0x21655e6c206077061, 0x214735b2f5a4990fc, 0x24503a3465d7ae976, 0x325784023a61c0766, 0x2a608bf428c6f3223,
  0x21685ec9e664b037c, 0x2bd887e059579b061, 0x300c7f518fd7a665f, 0x237c53045fa14700e, 0x3081830ad997b4a1f, 0x2bd892343721f903b, 0x21685ec98fd7a665f, 0x30b84df9b2626510e,
  0x28e98e59d191ed165, 0x210b2100e08cda767, 0x32e880d1d5c35d239, 0x31f24bb91412ce458, 0x26b70a39a9c29f2a4, 0x28e30301bdcd2a103, 0x301f29c2f50001373, 0x33730000b3d7b8bda,
  0x3373000255d7ba9b0, 0x20000b4af7821903b, 0x30b8887255d7bb0fc, 0x25385311d191ed165, 0x301f085907c70466d, 0x2bdf925909022257e, 0x2be08402f78000383, 0x25fb0b4af78000373,
  0x21695ef00006f2be1, 0x21695ef00023d45fc, 0x29b85f19a182cabcd, 0x2bc85f21a7a3d4000, 0x29ac5f29a7e3d4000, 0x2bbc5f31a8a3d4000, 0x29a85f39a8e3d4000, 0x2bf05f41aca3d4000,
  0x29ce5f49afe3d4000, 0x2bde5f51b0a3d4000, 0x29be5f59b0e3d4000, 0x2bce5f61b1a3d4000, 0x23775f69b1e3d4000, 0x2bee0ad26e17c6000, 0x2bef800af90000750, 0x2bf08d1af94000375,
  0x2bf17feaf98000744, 0x2bf2827afa0000778, 0x2bf37f32fa8000766, 0x2bf4809afb0000756, 0x2bdd8f543f235c10c, 0x27665f91d417dc957, 0x2bf33bc2fc4e88bf0, 0x2acd9b9c206076756,
  0x30467ecc40a41037c, 0x26a0334c138a6e6e2, 0x314b83ac3d203d023, 0x20615cece7a4bb15e, 0x206002d2fd519f059, 0x23835efa6e17c71ae, 0x30fc4e72fa5358be5, 0x303b9b9c62a5b1081,
  0x2acd0862fd20cb1ea, 0x3141890bff1ce72c7, 0x21729043f54006a4f, 0x26c23abc0a664e37f, 0x26bc3982608261014, 0x33444be0460ee443e, 0x30a8869c24a7392a8, 0x2bf652b4b8c42a777,
  0x22c298947b09bc6ff, 0x2fe3167af71fc91ae, 0x2ad09af459e1e7128, 0x33128f61378ddabf7, 0x22cf5ee3f9235c2c2, 0x24db11e4522180fe3, 0x205b5fc2b4059609e, 0x20003509a9cd2a274,
  0x321484cc3fa4fb18a, 0x20b85fc9eca695380, 0x2bdd4d62f9635c6b6, 0x2fe487e1d997e4957, 0x2bf33a82fb859ebdc, 0x3373840c0ee3d4756, 0x31029040df159b18a, 0x33718549816252fd9,
  0x314182304317e82c3, 0x3071815c0b2080fe3, 0x31cc37caa7a56b04a, 0x26ff5fb1a8268c414, 0x26ed5fbce7a7290ce, 0x2b7634a4b0cdf30da, 0x20605fa816d7f0275, 0x23b24588da114c378,
  0x204793c4b8a4ee8b7, 0x26b65fd48f410426d, 0x31ea87e27397d31ae, 0x2bdc81d9d997e5373, 0x31029040df159a2cf, 0x30a9302c486252fd9, 0x28fe94bafe4587371, 0x330e967c3f622d2c5,
  0x20b95fda3f059a0dd, 0x27565f9a6f97d71ae, 0x2bdc9b9c0ee3d50fc, 0x31029040df159a2cf, 0x2bfa0862fd2252fd9, 0x205a5fa818573a6b6, 0x31964b38538d4eace, 0x290f204442a7410aa,
  0x22c5070c3f622d23b, 0x28fc166839858e0e2, 0x29ce5f4c3f235cbfc, 0x2bf381dcdce1031ea, 0x2bdc7f21d117e0756, 0x31219040df159a2cf, 0x210c5fa44a5fb3102, 0x22758d9ae74d6cbfa,
  0x3032353ab380b4bf5, 0x30d54b38538d2ab50, 0x30848554baa32d2bb, 0x270e5de02ca540bfb, 0x303a879c4a2059040, 0x335e8b3c12a0e302b, 0x237d5feab409be27d, 0x2a1f31faff23d4000,
  0x23755f78000d40bfe, 0x23735f043f06eebed, 0x2be11c1af7d370be3, 0x2bff32f0df57fa379, 0x232631faff0000007, 0x263f5fe00004eac00, 0x237e600984a103373, 0x23775f68df57fa000,
  0x21695ef43f06eabef, 0x2bfd0001b218049a5, 0x2be11c1af7e1f837d, 0x27468f50dcd7c0379, 0x26a05ff00012c0c03, 0x2000739b0101f303b, 0x2c018afb015fbebff, 0x31ea81d89d580037e,
  0x200035b3019447373, 0x2c078b1afa46fcc01, 0x2be51bf3004000694, 0x2c010001a418111b4, 0x2c090c426a17ce37e, 0x2beb1bf30040006a6, 0x200035e30283569be, 0x2beb4dc2f8c6fcc01,
  0x227560026b17ca9be, 0x20004ea302d46f373, 0x2be54df2fac6fcc01, 0x2be39b989d58009ac, 0x2000088b030fb09b8, 0x24163a82fb92c0c03, 0x210d6028000214c0d, 0x2000332303a0dcc0c,
  0x2c0835b3018d4cc09, 0x2c0431faff26e6690, 0x26946039b21804e73, 0x2be5607a338d40bfe, 0x26aa8f52751816000, 0x303b088b0323a0c10, 0x2c0d0002dc182263c, 0x2b6460945d97dc10a,
  0x325f5f8042981a000, 0x210a6068001730c13, 0x2b8660a111cef0bf1, 0x31625f9042981a000, 0x210a60680016ecc15, 0x276d60b1158eacbf3, 0x26f860bbfb581e000, 0x25386082dc1822000,
  0x2c120001bb1830289, 0x2c1914914e1820b64, 0x2c105cc304c000720, 0x2000387306857c538, 0x22c729c304170cc14, 0x2b7660a8000dfcc1b, 0x2b8d60e0b34a70c10, 0x210a6069db582c000,
  0x2c0529c3040222c0c, 0x26bc605199181c10d, 0x2c1900002e583a682, 0x22cf5ee1be182e720, 0x22c360f2524e1cc1a, 0x271560fcdc5834000, 0x25386082e35838000, 0x2c1d00002c98402a9,
  0x22cb610a3edfc80b9, 0x26f860b9c5583e000, 0x22c96112540172c1d, 0x20b960e9c5583e000, 0x291e611a53cdd8c18, 0x270e60d02c9840000, 0x2c2000024398483fa, 0x2c252011bf98360b2,
  0x2c1805930800008fc, 0x200048430987826ec, 0x23ba37c305c164c20, 0x28fc612800058ac27, 0x2c260000b1d85009b, 0x200016630a4126908, 0x2c1e165b08458ec28, 0x22cf5ee0b258442c3,
  0x265e61523f058ac27, 0x291e6118b31852000, 0x2c2900018f18560dc, 0x2c2c04fa3f184a2cc, 0x2c2416630a400064e, 0x2c2c00030b41ca90e, 0x265e61518f185664e, 0x2979739b010c7ebfc] : List Nat).map (expandReplayWord 5)

def c_S6 : List Nat := c_S6_0 ++ c_S6_1

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem seg6 : ∀ a, EntriesSat a c_B6 → False :=
  checkLast_sound c_B6 12 c_S6 (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F := fun ⟨a, ha⟩ =>
  seg6 a (seg5 a (seg4 a (seg3 a (seg2 a (seg1 a (seg0 a ha))))))

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 (fun x : Fin 5 → Bool => (3907578024 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t →
    6 ≤ t :=
  size_of_unsat2 5 5 fn rows (by decide) unsat

end PEqualNP.Outside.V_meta_76948__k7.Cofactor

namespace PEqualNP.Outside.V_meta_76948__k7.Relabel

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
    rw [he, hw, PEqualNP.Outside.V_meta_76948__k7.Restrict.getD_snoc_eq, PEqualNP.Outside.V_meta_76948__k7.Restrict.getD_snoc_eq]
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

end PEqualNP.Outside.V_meta_76948__k7.Relabel

namespace PEqualNP.Outside.V_meta_76948__k7

open PEqualNP.MetaComplexity

def fn6 (x : Fin 6 → Bool) : Bool := (17215272259831769768 : ℕ).testBit (tableIndex x)

def wiring : Fin 6 → Fin 6 := ![0, 1, 2, 5, 3, 4]

def arranged (x : Fin 6 → Bool) : Bool := fn6 (x ∘ wiring)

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
    (fun x : Fin 6 → Bool => (17215272259831769768 : ℕ).testBit (tableIndex x)) t → 7 ≤ t := by
  intro t ht
  by_contra hbad
  obtain ⟨C, hfan, hcount, hcompute⟩ := ht
  have small : HasCircuitSize 6 fn6 6 := ⟨C, hfan, hcount.trans (by omega), hcompute⟩
  have hArranged := Relabel.relabel_size wiring fn6 6 small
  have reduced := Restrict.gate_elim 5 arranged false 5 depends_on_last
    cofactor_nonconstant hArranged
  rw [cofactor_eq] at reduced
  have impossible := Cofactor.lower 5 reduced
  omega

end PEqualNP.Outside.V_meta_76948__k7

theorem PEqualNP.Outside.V_meta_76948__k7 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215272259831769768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215272259831769768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_76948__k7.upper, PEqualNP.Outside.V_meta_76948__k7.lower⟩
