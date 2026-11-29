import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_70589__k7

namespace Restriction

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers

section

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

end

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

end Restriction

open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn (x : Fin 3 → Bool) : Bool := (23 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def rows : List ℕ := [0,1,2,3,4,5,6,7]

def F : List (List ℕ) := enc2 3 4 (rowFun 3 fn) rows

def c_Kw_0 : List Nat := [
36116792321511425,
36204796222388230,
36292800123265035,
36028797018998800,
36363048553844736,
36028985997568020,
36029011867992087,
36028797132263424,
36574154912229404,
36028797161637920,
36715218847473699,
36785621968175104,
36856025088786476,
36926428004059184,
36996367478007860,
36028797262350392,
37119512809693243,
36029355633276928,
37243242252599362,
36028797019109446,
37331245851476040,
37348210972295168,
37400987853545472,
37472052395014144,
37524132832911443,
36029561892419670,
37665660976758874,
36028797421811806,
37806467218346081,
37841668354867200,
36028797463775336,
37964874239924224,
37999121856165888,
38034306228258816,
38104675463176307,
38176083602028544,
38245412985102459,
38316889843431424,
36029948628312195,
38403742134960128,
38492897645185160,
38528098618048512,
36030051757883535,
38614848367493120,
36030094728538260,
36028797018963968,
36030120510619800,
38792110907850752,
36028797690378398,
38878731158159521,
38913915530248355,
36030223640166400,
36028797728145575,
39073722673748138,
39125021763139758,
36030326769713152,
39214528881230003,
39267331209539584,
39300943623225529,
39336127995314363,
36028797816268800,
36030437696471040,
39478541335005376,
39548944455706624,
36028797866625024,
36028797018963968,
36030549365620939,
36030567405322240,
39723156965327055,
36028797019398355,
39812955264516309,
36028797924933632,
36028797933766656,
39936160696819931,
36028797954293760,
36028797958488064,
36030756476621025,
36030790853144805,
36028797018963968,
36028797996236800,
36028797018963968,
36028798000431104,
40198145111974123,
36030868200323310,
36028797018963968,
36028798033985536,
36028797018963968,
36030884373069824,
36028797018963968,
36030892963004416,
40391660194476277,
36030954141122809,
36028797018964220,
36028798089031933,
36031014300025088,
36028798105288704,
36028798114209792,
40692995167105024,
40745796391403786,
40796279437553933,
40831463809089808,
40884241521217536,
40919425901133824,
36031210791158039,
36028797019541504,
41060163423625499,
36028798227511296,
41130532183998464,
41183308755310592,
41256218895399206,
41326621999323434,
41397026373501230,
36031452601227570,
41555433395697974,
36031521354274816,
41696239637100862,
41766641398849859,
36031623108116807,
41872246054060362,
41925049778700288,
41960249933955072,
42030654459740498,
36031743367229440,
36028798470900056,
42189061482010624,
36028797019685215,
42291616740479329,
42382670063939941,
42470673964816746,
42523474765283695,
42593879425286514,
42646680197902336,
36032044015011840,
36032071377879419,
36028797018964350,
36028798630361088,
42819380832897024,
36028797019758979,
42910691836821893,
42942526134419848,
36028798671519744,
43030488730591627,
36032243260457359,
36028798705074176,
43157102700528019,
36032293122343318,
43245108291698688,
36028798742822912,
36032354984976384,
43368312013125632,
36028797019822498,
36028797019826596,
36028798788960256,
43470291715751936,
43509118220107776,
36028797019838890,
36028798814126080,
43575844832018432,
36028797018963968,
36028797018964398,
43649926235684864,
43737930137442738,
43808333257245111,
43857319809638843,
36028798898928062,
44001941840073153,
44072343052368326,
44142748081475584,
44230751982352846,
36032836256309715,
44336354691121152,
44424360564281817,
36028799033211358,
44512362450911232,
44600368366035427,
44688372266912232,
36028799096156653,
36028797018963968,
36033076890960368,
36028797018963968,
44842484325390336,
44934783189367286,
36028797018963968,
44969982626365440,
45018404088705533,
45053588460797952,
36028799184280066,
45198794891997701,
45251597231456256,
36028799230439949,
45357199697904144,
36028797018963968,
36028799246139392,
36028797018963968,
36028797018963968,
36028799250333696,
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
36028799259813888,
36028797018963968,
36028797018963968,
36028797018963968,
45462804353777664,
36028797018964505,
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

def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 11 c_Kw

def c_P_0 : List Nat := [
54275501722204697,
43355952847526306,
58198843129199615,
43981102625546637,
46340897579553994,
43515717181587894,
36138063302863881,
43334004931312040,
36037681268734980,
37950977082948121,
45532431206369280,
43938814770544927,
58815290742295069,
45493395687272898,
36034090697038858,
46905442686751258,
45620167703580672,
43531952522789485,
54223738774975010,
45493395733420459,
36034185207309322,
47098999716467226,
45708197353279488,
44073073198459848,
44113851509526980,
44037220709853635,
40360315515169012,
58216368452950465,
58815293380700160,
45513452874314270,
53062760158787693,
43973406080850333,
41011338218984616,
44745133438593486,
37879267669803285,
38000066761887751,
58216385637788434,
58815293380700160,
45599884791984670,
43862054067561066,
43981385968271910,
40976140488023242,
39989488948664780,
37879267669806011,
45113144124862467,
45757337193134355,
45551575040525549,
37950977848963529,
43982932688464417,
44037220005213386,
44141227668750787,
43966816884511173,
45723012386669094,
43910192732127677,
36082477128603874,
40871083901743214,
36154339450464773,
58217293854956074,
45757276955433404,
36032415714372845,
44020435949939241,
58815296031508480,
44827331710044701,
43932002575952317,
36226204420676087,
45598947423349294,
44020439509420650,
44913497541413411,
46409435656794222,
45287312515967369,
52408972938205261,
36064592824256863,
45616539609397807,
44020439509420653,
44913497541407266,
46391791926939758,
45287321139458446,
52356170622861389,
36064609987344738,
45792460593224240,
40272642314422523,
44580705996872161,
45898065974874359,
45475802821224866,
43439885252652303,
45283233891838505,
43334357725839437,
36207152012782126,
40413491186516384,
40273343523740099,
45481094602031389,
47063806858325263,
43242540308257322,
49877191403811612,
37278505860479093,
37315984738157296,
40308534369466742,
45481111786094877,
47028613896301839,
43172171564079658,
49912410127239962,
37331282418616445,
37316036269366002,
40343727331490160,
45481137560092957,
46975828748233999,
43101802819901994,
49930045258750745,
37436835534884997,
37280877654487797,
51866617780521324,
42662691836002831,
39462546872981696,
45637371378551167,
44316565331510474,
39780022341257425,
44303283569192965,
52462349294569514,
44020434078582860,
45692183653153305,
37968275716526709,
37988386175748481,
37315941079763525,
37986408761276796,
43984280913580480,
45108832594034972,
40941467674355987,
36154358270319112,
45563762316974649,
37950977878329958,
42755798666348650,
46056369283684457,
46835054995009813,
37912099490589217,
37879261222402833,
40941921790810507,
45656999278411886,
49839591235050097,
43136943727890572,
40398112598005867,
37192039699317248,
40339467734751473,
39780854704617541,
43804548393873960,
42700334510825857,
36193337413986782,
46130826568118654,
36556563498312397,
39741024028915919,
45845546938791941,
48730733300236840,
41834554710214714,
36663913428813867,
36820445559865900,
36717532433988306,
39745704670878021,
57601217451680296,
42805585552930816,
44356111733705144,
36787925489209721,
41098621357207553,
46198576803498870,
36030618983109330,
36118553434683436,
36032036603689539,
45586690677625376,
51722582207027816,
39203019104704690,
45072694647306757,
38041092823230585,
37914554391081746,
40977183472318853,
45669315860920697,
37950977857354355,
43718121749825994,
39111983849675101,
36311749481564691,
42102631014910636,
44194509135469072,
45249516744499208,
38023552247535874,
37879292718007059,
45671720615553027,
45479703091348015,
46870249161680143,
44913789536279076,
40906729970583837,
38054320805558843,
37879295607352083,
39675378884893080,
36737228398993451,
45604239904342228,
41082395584170602,
37125680272013849,
42647842179906266,
46237085284247848,
49877189383039257,
45271482411559305,
40902855909146907,
44897698356705408,
43387150062875077,
46011599032205513,
36787709469434439,
44906385002987726,
57618336649939397,
41119100176873913,
52464773136534050,
37143385388187871,
46302677503705297,
46501130196659097,
58217293854890269,
45777026491644441,
40308535389691979,
45901906744674866,
40356527370891682,
36072006768281939,
49472485091375174,
37176807855151439,
39653157885934153,
46870250533220352,
45692243793891872,
58815291946230389,
45777026491574825,
49877192213792843,
43318749760629129,
40867611441916702,
36154339450464375,
43387151639888156,
45952879664007730,
46250813085239541,
36136491101088270,
52236217778059510,
36615490764871881,
37315933143970304,
42720392015654914,
45882338965668774,
37388430452641857,
36795793172926880,
40413744933722112,
45442688967227907,
46355462795346163,
45810054607999897,
43296063796683173,
36208301717649606,
39779523558697548,
40449208419960832,
44518772436191686,
40378251298676979,
45425085976660459,
39776303767683661,
45759434302948554,
37388430812996845,
36208268989487664,
40378259888613790,
45442688967231980,
37917915088957683,
45792461167857947,
46870253246957819,
43973122622108205,
42665141582288075,
36190401464097245,
43352206062057854,
45460281153276397,
40356527345809653,
42859281564983785,
46269445173754812,
37319496273236005,
43384762187424335,
45759434302947541,
44020436669891821,
43815084994415046,
42700334510825857,
44458735527782878,
40413487927814186,
45442723335342614,
37370004668166387,
41349868007012476,
45106728245086928,
41012471231125856,
45510985478392769,
37914565145593965,
36088360179300877,
52941684933939304,
46958226067335686,
44016570267298331,
42665145113910441,
44441119534877114,
36771785013741949,
42962532633573886,
46478581765916777,
36030628823576994,
45838478873188907,
46958231499622854,
45566229431413275,
57618288360698470,
44405986555937341,
42735527481239929,
46390957386231817,
40273101926132128,
36136456917850647,
49346777959057654,
43003550037594471,
43984812806144107,
38252209586629112,
37984949625944339,
36152835687627323,
46497087307378968,
36033197385143062,
45479703092619809,
41082393436675343,
38265367408357918,
41008520007282965,
36083972564380153,
49824353407219816,
43350668610805869,
45792460454814110,
40378491833702651,
45073270152071680,
37366716195418357,
45757276795961862,
46835055453068525,
46479202099016237,
49245443226300834,
46119661366233542,
42665143850932776,
44441119534877114,
36771785013741949,
38304977563056638,
37986558813571353,
42292508617758960,
46234244611831881,
36086711767412738,
45616539306916365,
47063807575530093,
43973122621766172,
42665141582288075,
36190401464097245,
48836432622451070,
44212163250846027,
42102104152623447,
38886170755256328,
48044374675743579,
40659949638938906,
48642680942627335,
41117759145329213,
52444206728385058,
39871797161441503,
43366630126180765,
46531996013091038,
49947610400798826,
38252260351334804,
41008520702982419,
36154356710029452,
36033324956246615,
37825270593870379,
40374969942882547,
41031549462953990,
36033197415412633,
45516390669365805,
46905443495243885,
42736403486407196,
53060184595446354,
40008471710394592,
44000189492959681,
46039706743560605,
40941922940997907,
42896485687443459,
41008443410311956,
45775522681243655,
45163541972464163,
45785702314541583,
46835056900139083,
45639467234716187,
52479407730778734,
44727317869412553,
49245443377445113,
36064610974425687,
46499414328115270,
40417455697455466,
37879270538185673,
40342706145077477,
43964996522586559,
46058707683080760,
37893595680856341,
38322586116471179,
46619354334511385,
45163541930528844,
58217293855238671,
43973122621692459,
42665141582288075,
36190401464097245,
48642678057793918,
41928450269843745,
43352207643560497,
45425148132051437,
40343487825098993,
45779919419136006,
45620440579703303,
46975829465438829,
42985983624935964,
49965256265212695,
38318161149859966,
41008555071136025,
37986718020331658,
57020174800693698,
43807783654939075,
42735527481239937,
45001174688722953,
46677095867234511,
41027332655853673,
46835054995833382,
42751479665349152,
40973140906226448,
36121963479488635,
58815290741794991,
45674685974931995,
40449205035166323,
44212163252144582,
42805590544488791,
44441119534860764,
36771785013741949,
36172499989318153,
51036266762148186,
36333774137835548,
45284720694553262,
40466461395792137,
48695542519724545,
41627846507405365,
40413744199815723,
40097575589083708,
37986719882484666,
46058707683437049,
37881174635436309,
43232292096921603,
46427860202871751,
42597203714410739,
40339624531055352,
37719734615521368,
48256872104341745,
43973122621178069,
42665141582288075,
36190401464097245,
36191602226428286,
44209225484396981,
42115763557798231,
36028842512154792,
46729985113241602,
57020174800693425,
44405986557319619,
42735527481239929,
45194688735211529,
42066929796360201,
36172517182458324,
36033257531464289,
45832981282261539,
41082398411114950,
38252243154680203,
37984949625944339,
38564468988889218,
46760091832011035,
46290069066248269,
40449203129899530,
42227716179085835,
49402065642552051,
37543812683761735,
46777675267893493,
46254919057040118,
45774870236191277,
37280944239069259,
42010758759283260,
43387376982793112,
40288220207063257,
45040989500498160,
37352970849966080,
41941867500632636,
37295454781890631,
45828555641399666,
36789661247560202,
37950980705273856,
45604239905600030,
41082395588366954,
45761178069338659,
41046909725533421,
46076317053524537,
49824352669014295,
42915555364950399,
40973141636055998,
40132776683512038,
40989856079776328,
40294397020524688,
43263996170801743,
37526203360850531,
40396917234120947,
44705311626160619,
46830486908006817,
48149841121919321,
44021020486533333,
42805590544489641,
44441119534860764,
36771785013741949,
45005572056459316,
51212265923610831,
37036045305393416,
37916394528582359,
46327047966126693,
45072669284264216,
45657059420537045,
57020176005128817,
44405986557319619,
42735527481239929,
45194688735211529,
36155680407529481,
36351331951532044,
48202790228503216,
40535344941482011,
45055744541720581,
41119097908381965,
42115763558101538,
39026873863952546,
45214273953610594,
46483299577655578,
52215337818655138,
39497988956064079,
43366449737511325,
46004230432831711,
49947609650080029,
38265367408728468,
40938220703457557,
39112721006381198,
46713215471583445,
44015650378267241,
42805590544489641,
44441119534860764,
36771785013741949,
46726385560996361,
39054688113606833,
38811362134768080,
46900838169639257,
45651723679352939,
46958228706241137,
45601413805931033,
37352971701414506,
43973122623760937,
42665141582288075,
36190401464097245,
36155679119964542,
46726385560996361,
39054688113606833,
40522151443305063,
51229880297193475,
41858064328974616,
45108601991529007,
36350190694072363,
48730769833085616,
41013364378388791,
50018058576353806,
38265367409084829,
40973318455324949,
44917963031623820,
49910089552771357,
40131369440768392,
52444208862499400,
39673910859196620,
43331437172525469,
36064645315967324,
49490093153415240,
45705410339101271,
45479703091347968,
41046908416875791,
46076317053524537,
46941149713144087,
46870247957244015,
46726385563421126,
39054688113606833,
44413219318534759,
42700334544310649,
44458735527782878,
49877189789741098,
51040266542957129,
43973122621178069,
42665141582288075,
36190401464097245,
36191602226428286,
46867106591250868,
42066903283277999,
38758550029920693,
39776837198430555,
44020439509420032,
45533871161422366,
36155683947557151,
44405986557319619,
42735527481239929,
45194688735211529,
39147837380730889,
46849468922165864,
36083767597812226,
46959411528212480,
37986857581536085,
46041132681443899,
48660314212780307,
42826116944177448,
41008374690835218,
36030628131731463,
45617476978059813,
44020439509420653,
45757922470853148,
39181548537132269,
36100671585749600,
36155681828540588,
44405986557319619,
42735527481239929,
45194688735211529,
51075418233714697,
40690760680478975,
45759950399570438,
46058707683080812,
41046909129971989,
42978621052373614,
40989854791897879,
38056615531147302,
52338559122830099,
39656335856175313,
46498299264166299,
38900842838212635,
45179065258558300,
37108139703689496,
45865674614633176,
39783947983544923,
37280953525525409,
44719955408742996,
47011469690923257,
44016588046729429,
42172224501556393,
44405986557319619,
42735527481239929,
45194688735211529,
39112721720082441,
46938900660576260,
37893594951151727,
36172500627544687,
36028844968950385,
44216499992631732,
45073389002332335,
44197446926295044,
45036368267055112,
36039330595168814,
46128560494520944,
48803518106634957,
36998182149210442,
47059141486825681,
39781292766048986,
37156492486801470,
36119749880457427,
47063804953188696,
45621909417863717,
44020439509420653,
42979542780410396,
41046908424975127,
38265401827187092,
50088493875196181,
43973122538924440,
39814905352537291,
36172483477113274,
51265094038137178,
38531406935118099,
40989857389062425,
38654817938262148,
36717763666166319,
46162215402132083,
36767678292162769,
36844240810446853,
36029717584816757,
43723910189605492,
39163925602600104,
40467894891446525,
45669315422538358,
47028614630287987,
45838770864613921,
39781293970481606,
44913806125087115,
40938222851498269,
43279140430325887,
36138064330670879,
41047020744001994,
45832877098678798,
38654783529572812,
36752862138909231,
47062406647953849,
36682563536923354,
46146101706832205,
39723199214127311,
48049680530444598,
36258981546557618,
47147093701193903,
45669315420799151,
47028614630287987,
45838770864613921,
36122162222916038,
47131005842442870,
39814910327003819,
43772667858702963,
36155680407529513,
44913806125087115,
40938222851498269,
43279140430325887,
48238000815784735,
44986168014913564,
36063982842298377,
40451875314270376,
45284711438268929,
36159675632765075,
45828883916005658,
47046325074753685,
36682559925151787,
45845563401553921,
47006326254035496,
36753857120684245,
36048169733622336,
48733019103569962,
46391249192865838,
36033266076232234,
45793106844936745,
52373771373658363,
36064592690399726,
49366821103116360,
37227153305602114,
47199887732947189,
45161272886923337,
45692243792625771,
40449205035166325,
43000414754195869,
49490094570570689,
37473461242145123,
37367936129708279,
45563762304891400,
47063807592311398,
45655624954444313,
46958227271770737,
45793106842790512,
57618288361058555,
46748599711087033,
40867733831440941,
38498533758249087,
41046908424974615,
38353387968317570,
45864112261743145,
38709674385003123,
36667553309420081,
42790940021168415,
42805587830322106,
39414237663840822,
42749090995767675,
46641653932095674,
51722609277260364,
45389646306646322,
37318482228979953,
42386020041371650,
40374815323988726,
45163608662075398,
47011597603831915,
47063807592310997,
45655624954444313,
46958227271770737,
47115492924025385,
45832881063206057,
38265367408720267,
40938222851498261,
38318231454448014,
45758410955700505,
43791753464572312,
50088495784630487,
47164987190380696,
48647326650978340,
41872643566147871,
42733079349298053,
41542840023248905,
49839610424121899,
45885404332544384,
40397124115091867,
44705311626160619,
42082032112652705,
45692295344816235,
46958228689459829,
47008788689484313,
46905443503634645,
47114032629297709,
39814910327004329,
43810704642724467,
49947610668968321,
43156082616662414,
50018057737180101,
38247792405690508,
50053277341770003,
44250275050260500,
36173564637888855,
46746914817847563,
40989854791897645,
38707611697236100,
36667553309420081,
45993715244800287,
42733079349297529,
39308606617415689,
45795151956251519,
36667169127699010,
45689401262557903,
38199396664424745,
52885482514424597,
47240037029523688,
49278686264840268,
42597203714742624,
40304334893890296,
36136489427904598,
42080544104659583,
43722492270871720,
36189428826085725,
40658490242371584,
47289189108040538,
45669315420798984,
47028614630287987,
45838770864613921,
57021687833616838,
47254117605022132,
48273191155540145,
47129512002297879,
39814910327003819,
43772667858702963,
36155680407529513,
44913806125087115,
40938222851498269,
43279140430325887,
36063984734749471,
36173942197238224,
51265094038137178,
38531406926729490,
40989857389062425,
38654817938262148,
36790640671244847,
36046708425177421,
46325286366767745,
40449203129829959,
42227716179081738,
40269126925253363,
36136455030413386,
46413177856436866,
49241113169580032,
42538517151596636,
37367876029517897,
37352969797259845,
41946265849133122,
47358182318348359,
36033833157681395,
37425031038523946,
37316076325470964,
37914116904724482,
46870250533220352,
45688739431928352,
58815293372310133,
45533914119506467,
44020436686672159,
42978357075761707,
40902924628652823,
43032884245223828,
50053275186088047,
47148598028487286,
39054688122040495,
40972272702699545,
40989854791932428,
38355750776887747,
39814907524590121,
38709674385003123,
36667553309420081,
41083915805133242,
51882210085679651,
36190400268720320,
48856321910763902,
36118570677471291,
45795143374178510,
40276779056285832,
45724645764184652,
40136007170435195,
45090991903900232,
38056615510526128,
46269446172189459,
40083196219000942,
46463054754138692,
43000380360894869,
37388903955006401,
47360237703244418,
49276332617511155,
42644070293033060,
37914118572740681,
47028614621896704,
45838770864613921,
43439884552167878,
43709240571292201,
37984951782365363,
38498533758265849,
46357475842875671,
43208771686148223,
39148095062393629,
47293766197141508,
40973466216220680,
47380507805667335,
43263397726427384,
44705311626160619,
43382417008572833,
46342560730593774,
58217295621742592,
44670092886648915,
43368975178883485,
44722927559666023,
45669315420113544,
47028614630287987,
45539703701858849,
39781295342022943,
45639424277697056,
40449205035166318,
38811320061155882,
57021688067713879,
43797492806289876,
48647328098392279,
42979249934305722,
41046908424975127,
43141117849250197,
52938290592244507,
38247792406321392,
50053277341770003,
36329358847470076,
45126202083558062,
36154356689555732,
45828883916005658,
41891814563739797,
45654188248778791,
37967178265012556,
42733079349297937,
40078281203896704,
51704976141314628,
36983509370714433,
49910089255076047,
36652754332450821,
46304638164636367,
38056667137517858,
52850263098409747,
40273514172649873,
37388902538164812,
47360237703244418,
49311542759403763,
42538517197733982,
37915681953419337,
39181548537491456,
47430055957807750,
39054688113299465,
43688837541904411,
36083995960203271,
45651723235381248,
47099000545944177,
45479703092619809,
49947610409133327,
43283625560037780,
40902924628652831,
44915248150575502,
57618288361058589,
47062406647953849,
40973500585102042,
38353387969585717,
45864111254569513,
41869739191011480,
42052654592149541,
38758550029205852,
49929057680245083,
46835054997295616,
47464656512707105,
39781295358804075,
42890642942294414,
39814908468785940,
38351319611107902,
45705558195663401,
46198895449024799,
36767677586971346,
36734265019762991,
45042785060923601,
45832981280982218,
37916749815925190,
45533853976324635,
40902924628652319,
46076385500035470,
49824352669014295,
36154356550654604,
40921865465137806,
37896036315824640,
40973138762357011,
49949251065903111,
45567664021570048,
37950975722672742,
40235778173368860,
43859331728759745,
42755757930231936,
40871081048807529,
45161546787629573,
47571300461578690,
45042794057851466,
37916749815924736,
45832921139079707,
52936941117723078,
38372398450206954,
43931967524469021,
40220479491807731,
37858410604118469,
41944754658595199,
52339811800846407,
46359010296512852,
46272468285016721,
45792460294951160,
49313907118620923,
37332689259837804,
40356527353278707,
37581350706878537,
48116856498160137,
36329350308927758,
47604490538365103,
39798234424627239,
48680087940464640,
36633125942896954,
39705908384733391,
49945170851174405,
45604239904343242,
47028614600921706,
43243425571772964,
49982857037001500,
43793712976275849,
45740809169780951,
38214944449190413,
45811283148425767,
36046726973452436,
48803467305254948,
36998179922035015,
47639683626291409,
49898246185771293,
36118287997887250,
37352975228782592,
38584689632356856,
46286048975936078,
39829339026297393,
47660401973793699,
36028840715450649,
45639441461756447,
49912410979209838,
38408166431037829,
48081645651350025,
36316174368479502,
39107576348061869,
45762077831507972,
39781292766048813,
41783237383991615,
39670880775275224,
39113124724774958,
43402044983294159,
47006326110300744,
42753567630592213,
39201867637465347,
45707080204217210,
57001621285290189,
44264939807834120,
47727670914361689,
37278203169374383,
56998728183912695,
43753598965776768,
48097183577001163,
36121191442184855,
42665117359431890,
42171744706615770,
45723854068272029,
39693693872754868,
43402044983300135,
56998726472974918,
43700822407643520,
39814910326978739,
36311749481560729,
49258750145987244,
41188024253208919,
42662557412565881,
36118536209037489,
42735501711429842,
39127152386693129,
45827646258757637,
37916746988980678,
45604239904565787,
47028614600921706,
45533982855764516,
40449208562534687,
47131005840153130,
42068287006026411,
46095935131527819,
49932238368652015,
47060946355009664,
46343453210952410,
36082477174751472,
49912410954016878,
43248415409752466,
40867613601755932,
47659665710426231,
44002387815315737,
45952879664007730,
46479872243263733,
38672633349433483,
43387152072221264,
36064611212439558,
52427939522482246,
47679618291941586,
45882340677509157,
47745519346342223,
42665100036882640,
39639920876968408,
45124613206371228,
36335226847590659,
39054688825704623,
38902198927282184,
45179063790732124,
42069428373258313,
45688646221388699,
41577973304875222,
42733010646567807,
37387212581822473,
36039328300110615,
45511907147469344,
40938117641855085,
36082477156575351,
40977880432547950,
36154306718132750,
56998726472286877,
45511907146203520,
46905443503634541,
45796362441421346,
39181548679706875,
47026913018206839,
45055756702341463,
47769238552228493,
52813729213622348,
42949297805584608,
52850251618326639,
40118449378029959,
46375075037268550,
42491616175819098,
40304334893890295,
37367916307916886,
48116855784753669,
36311775306934528,
40410199047020717,
45760894596022784,
37916744841485549,
44688054720614944,
43263396284422559,
44722927560362477,
45709816949119052,
40134253502919047,
36064035745759816,
43439883347313024,
45604239906925097,
57618181481620074,
43699024496511408,
42068287006025907,
40469357848255095,
40938119751821825,
44651101290859160,
43333782208469403,
44722927560362477,
49877189383221324,
47659665711475081,
40867611450306841,
49897212087937143,
46905440921343145,
45582292604902026,
41082395584170600,
45759434305600025,
40377976571712749,
36082477156575351,
49930046089734254,
38282959535004307,
44002387815315735,
45952879664007730,
43387150062874869,
40415034442498054,
45810054205618761,
43263399841319333,
37386962231683563,
37386420754600690,
37369403361530350,
46835054997295111,
47464656511871600,
46905446351554667,
45617184982497820,
47063807592311405,
41046472209435171,
43368660610161166,
42944888862974624,
40938048880496751,
36154392571333066,
37858412444506394,
47873355727892871,
39814908385343737,
37970673596262974,
52815032606063138,
37213746767208678,
46343353155128047,
36072228735039824,
46481831612928072,
40431594318758264,
50088488183765960,
38654852332054935,
45815490052516399,
43126437545824400,
47905603838516165,
57596877558857973,
39781295342022656,
45476722774338075,
41082395571586319,
45833015649262122,
47063807592311238,
44061074882851101,
40867665099948449,
38142241147156873,
41046909138129175,
36086298557599751,
46304639142606952,
43793516287478433,
49824355241291991,
42766923306438766,
48876481153545146,
47329526402218052,
52989743428436558,
42738250590339074,
45828884080083538,
43267484381233402,
45899322403633951,
47164987190376597,
36152596172456612,
45516261790057674,
58815291191480429,
45794927851033120,
44020434392404219,
47011692115372581,
57002421612243157,
38111446660090312,
40906729282357523,
44915266664577144,
45705557088155933,
40136007164837891,
49474373573478984,
42755173479004601,
36682175504151312,
44038224797880703,
36753859281131767,
37191942907865763,
37280731633996527,
42543009874722818,
52989747190551118,
38709639987657115,
36717755059438129,
41482735474608704,
39741144280740562,
36152596915103749,
45516261790057674,
58815291191480429,
45619005990588960,
40449205035166317,
44061074881927722,
40867665099948449,
38142241147156873,
41046909138129175,
36086298557599751,
46304639142606952,
40083196213709473,
40309488880597572,
39747534877442724,
46357475842872222,
36134978694122115,
49241113147478260,
37369394779992400,
45820886686630304,
43298529108656549,
40291938650094053,
45563766997268556,
37916744841484902,
45533888346880537,
46958227120806175,
44061074882703917,
40344708334299553,
42944888862974624,
40938048880496751,
36154392571333066,
37858412444506394,
47873355727892871,
46234244611832057,
36139094614981063,
46343344682705136,
37371645322463626,
46905440921341959,
45564683704560155,
58217295760157286,
43682044517886508,
37984908820677800,
40083196213411843,
43263997596549700,
37209555096902309,
37280730179375855,
39512668340285450,
57596880095978393,
37916749815924736,
45583821617457691,
46975829436072552,
43683556350636589,
43368656646585512,
38111446659811786,
37984906684645651,
36083955380316665,
52850252364920936,
38200901099188615,
46304637565223462,
47993625246851313,
49313924298494028,
37332689259837807,
48026720468644083,
37387211146924277,
44020434079208215,
45511907147475489,
40938117641855085,
42346842307405904,
37879365014880842,
45161575291777027,
40906274703941913,
45036658710894599,
45585256207615178,
37950975722672744,
37407447460655757,
46358505049477876,
42839398128937192,
48061878510065769,
36030637585553451,
41506195915582064,
48084410326686419,
39037062444221303,
42732907550564729,
41013278403197102,
47463723091671586,
46835055453067371,
36088317137353363,
52834027677937768,
45827649788969037,
37916746988980678,
40008506077833755,
43859245829392833,
48100928843723405,
52919359665109275,
45283231783930250,
36787686267273501,
57601215479398647,
46958227972253696,
45089711395658378,
49245446044268960,
48122824599150933,
49932234979166754,
42365868768907919,
45741723557004021,
41500870475528274,
37963964432517843,
40397580077004844,
57601218872240370,
44020434971361280,
45511907146717739,
40274383390969965,
46128560495702669,
49245442353775309,
39977642460586325,
43964824715463101,
48116741981055658,
36717366331636258,
47624472869556225,
37858412452911215,
38428139223866028,
57596843202411186,
46905443503634432,
45533965671696931,
57019985852451103,
40450305288411572,
40938119751821825,
42949288045242805,
50035702314611477,
38001572194081427,
40954670403008787,
38601740719763585,
51195610040646156,
38916896918798614,
48185067734118745,
36039328293171277,
45599884790946442,
36157793972087402,
47131005842442672,
37987458876955307,
42909483466440707,
46304636140096446,
37969883196526666,
47463720096938060,
46958226525182059,
47816455035433517,
49245446212440313,
40978156874782960,
36084566193658653,
45213131487840256,
40838835077144722,
42134680770229086,
36172481551845540,
42786327502703286,
45639407092367368,
47063810385693294,
45586664903641635,
40449204334682728,
43753598965930538,
36069745267920075,
47131005842442672,
49932235373533867,
48203254086744749,
40867613555566702,
42944923263621779,
42172224911948565,
48227021256970646,
40308535552129305,
36136457035287090,
43386679193485558,
43105864232632470,
49841972659378969,
38232888945289327,
48647325937945161,
44234169517164984,
39054689572522159,
42508691594266717,
37295453796608071,
42211567073744995,
52269352162651037,
39572833816088948,
45794300831099427,
39921447045507274,
36787745092383278,
41781751097408146,
48803468035097304,
39339384365283386,
42713905901975935,
45165113573281797,
43751766726803704,
57019985852452043,
47834693282490805,
51125154684088322,
47800950869821460,
42045394814087173,
36100670952401535,
36028867349562040,
45639407095020057,
47028614621897326,
45583821618500128,
37352970849966696,
48019617406691952,
57019985831458823,
40450305288411572,
51638953460394497,
42873105185663667,
41013047590093587,
38129046265575552,
50000481716381973,
36154359001178522,
49982856151410972,
37988274384562315,
40343729776880197,
44897331317283379,
39814907638872517,
44930797191719486,
45165112612368802,
36064592758548561,
52304588040738888,
42317137395386733,
45723854760725406,
39727872810768598,
36787745092383272,
41377130818386578,
39741147153271506,
36190417406650550,
39652831171363194,
36100688409098770,
42066904010305708,
42790183678695953,
45604239904342024,
47063807575530090,
45768402119752220,
36157797214043373,
43699010131020208,
48049681800734899,
38287385620908283,
37389334710937879,
42949288044753588,
50035702314611477,
38124629860604563,
41025039165139221,
45900146613823992,
57615365706838434,
46905443503634432,
44070893618686497,
41047390895892899,
44123618294448579,
49912410954017051,
38124629861642638,
48325796364026133,
43965340501148875,
41011338797796520,
45900429083421133,
40871536320958749,
36154341308541498,
57620413659826876,
48325735967222200,
36032107089087691,
36157982901689019,
48419550887532544,
47008170886824653,
36028868696600789,
57022342387993278,
48470183434909696,
43709240887476403,
39183871406070468,
48484066887346807,
48521430988884651,
44020434077274222,
45511907148855833,
46870249161678957,
48436633410949664,
41046908710819848,
46076317053524537,
40954669677156631,
43054849756533122,
45107406556072728,
40626242764947590,
39072385542423215,
36100686274197521,
39183871406097095,
36540473770600475,
36033326900846769,
41060233905554119,
46835054995362505,
45621849275712031,
36175593050548845,
45768402119752220,
45042087591238893,
48519895680318152,
49877192213792878,
43318749760629129,
40867611433526046,
36154339450464375,
40273343299961116,
38722508383820339,
37387916087097938,
36136491101786673,
49487715842011382,
36064592866199890,
46958226067126986,
43032912419248827,
36029693372439318,
47464656511662794,
36035534530812011,
42754288581296843,
37864526172771021,
49862424430588446,
46870248394479616,
48607214051948930,
48698497860434024,
45599842579251988,
36037029201195626,
42912652623823563,
37864526172439250,
52958692191203874,
46975827280549888,
48624804518338960,
48784077978225424,
45835842450620996,
36033507348656582,
38054323767775950,
52853103041589975,
45710753789784621,
40995921413439488,
48712765607954555,
48873096191503294,
48578831925117482,
36033850966819098,
40272416024171219,
45640349711936220,
40397956785269440,
46958226067258135,
48384673559155412,
39817140887802241,
48572346566527676,
37864528793377050,
48818387950645805,
46238495095052870,
45779887667534379,
36791138849658955,
40890193292636161,
42662523753267722,
36190400184834220,
45812830767016318,
40294397020524688,
46357475842871887,
47309830365736977,
40309231157778509,
37350324121873026,
37280826123285235,
40415556364552562,
45710758105925632,
47871922298569433,
40415556356172511,
48823370222027481,
48982152130726470,
36033291887215492,
48343648148654782,
39781293668821033,
39427345316825279,
51793020814641533,
45001172683143491,
48994281969416399,
36175590411565612,
48556858835192542,
39817143567913487,
48343648148302448,
45758413092087849,
46166381285451800,
42768274497667281,
36839841484667410,
36787926943777491,
36791600394877250,
45710752816916686,
41361061664176829,
39705910549557969,
42755360070998072,
48450712639635631,
36756089757689001,
48383204764576448,
39674934529034625,
41095673021553378,
42697714580151158,
36721248864823469,
48574167640965295,
45710752850774298,
36329713958300272,
42755362218584750,
38357763291338931,
48697759574366761,
39113794890666562,
36685997946585088,
49034201600707260,
42662695614681470,
45001172683143908,
36029169499836623,
48348089136788184,
36685998026301481,
41361061664176829,
48785865821217489,
36927793971755590,
36029126552856787,
48906632326896358,
36036410821576741,
48418389135274727,
36032038549652173,
42702644340044520,
49171641180569600,
39079859007259005,
42737836583809772,
48381753153018602,
36030286219200897,
48804008579580609,
39781293668821540,
45616867948337700,
37864527355071085,
48787034068978211,
40415557409921604,
45775532596540119,
48255583937134667,
39129524068161794,
48662515806499705,
36663911160836425,
48735323664197843,
41437906308853765,
46463053742584360,
42964895676280964,
46357475141911489,
47360237704718739,
40344399817183475,
37794484146647046,
37316256714109690,
49205345105965058,
39183872140191917,
49222939443689476,
36034727227990192,
45148017703355118,
36175593302620160,
49258123111141643,
49313233979706034,
49192204924617596,
36036488181694846,
39304228116646642,
51727512372331253,
48772052177466087,
36703686165504000,
49933145080943322,
40995920423659520,
49363674910408836,
36030595507260116,
52941433549005558,
46958229381953536,
39729711861154507,
39712101712248832,
36118607725767280,
52941433339009788,
48807296394736173,
49504893447690240,
48788177397219569,
49527527367440964,
48788177397219571,
49545128143419972,
49106030751121964,
36035620653109286,
38564497162593024,
50003598399908610,
43119344348269091,
53011870802672387,
40345515045302829,
37389711426721792,
40363117499261653,
40310287736774656,
45794602246441726,
36035294255919355,
37475809019540229,
40363114806885127,
37319692755421938,
46361976109543424,
49662741502773603,
49718621195655927,
37319692688836608,
36064645898983978]

def c_P : List Nat := c_P_0

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 11 c_P (by decide +kernel)

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 3 (fun x : Fin 3 → Bool => (23 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t →
    5 ≤ t :=
  size_of_unsat2 3 4 fn rows (by decide) unsat

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def target (x : Fin 5 → Bool) : Bool := (8355839 : ℕ).testBit (tableIndex x)

def wirePermutation : Fin 5 → Fin 5 := ![3, 4, 0, 1, 2]

def rotated (x : Fin 5 → Bool) : Bool := target (x ∘ wirePermutation)

def afterOne (x : Fin 4 → Bool) : Bool := rotated (Fin.snoc x true)

def afterTwo (x : Fin 3 → Bool) : Bool := afterOne (Fin.snoc x true)

lemma restriction_eq : afterTwo = fn := by
  funext x
  exact (show ∀ y : Fin 3 → Bool, afterTwo y = fn y from by decide +kernel) x

lemma rotate_depends : ∃ x : Fin 5 → Bool,
    rotated (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ rotated x := by
  decide +kernel

lemma afterOne_varies : ∃ x y : Fin 4 → Bool, afterOne x ≠ afterOne y := by
  decide +kernel

lemma afterOne_depends : ∃ x : Fin 4 → Bool,
    afterOne (Function.update x (Fin.last 3) (!x (Fin.last 3))) ≠ afterOne x := by
  decide +kernel

lemma afterTwo_varies : ∃ x y : Fin 3 → Bool, afterTwo x ≠ afterTwo y := by
  decide +kernel

def witness : Circuit :=
  ⟨[⟨.and, [3, 4]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.not, [10]⟩], 11⟩

lemma upperBound : HasCircuitSize 5 target 7 := by
  refine ⟨witness, ?_, by decide +kernel, by decide +kernel⟩
  simp [FanInTwo, witness]

lemma lowerBound (t : ℕ) (h : HasCircuitSize 5 target t) : 7 ≤ t := by
  by_contra hsize
  obtain ⟨C, hlegal, hC, heval⟩ := h
  have fit : HasCircuitSize 5 target 6 := ⟨C, hlegal, by omega, heval⟩
  have hrot : HasCircuitSize 5 rotated 6 := Restriction.relabel_size wirePermutation target 6 fit
  have hfirst : HasCircuitSize 4 afterOne 5 :=
    Restriction.gate_elim 4 rotated true 5 rotate_depends afterOne_varies hrot
  have hsecond : HasCircuitSize 3 afterTwo 4 :=
    Restriction.gate_elim 3 afterOne true 4 afterOne_depends afterTwo_varies hfirst
  rw [restriction_eq] at hsecond
  have impossible : 5 ≤ 4 := lower 4 hsecond
  omega

end PEqualNP.Outside.V_meta_70589__k7

theorem PEqualNP.Outside.V_meta_70589__k7 : (PEqualNP.MetaComplexity.HasCircuitSize 5 (fun x : Fin 5 → Bool => (8355839 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 (fun x : Fin 5 → Bool => (8355839 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_70589__k7.upperBound, PEqualNP.Outside.V_meta_70589__k7.lowerBound⟩
