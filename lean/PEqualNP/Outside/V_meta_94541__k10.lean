import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Tauto

-- Pairs-BFS lower-bound engine (backward runs over row pairs, hashed state tables): adapted from sonuishaq67
-- (open-goat/pequalnp-proofs PR 78944), Apache License 2.0.
namespace PEqualNP.Outside.V_meta_94541__k10
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0x1113151711131557) 64) 0x1113155711131557
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool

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

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

def gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union {n : ℕ} (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom {n : ℕ} (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree {n : ℕ} (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom {n : ℕ} (x y : Fin n → Bool) (gs : List Gate) :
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

theorem agree_inputs {n : ℕ} (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

def Cnt {n : ℕ} (t : ℕ) (L : List (Finset (Fin n))) : Prop :=
  ∀ W : Finset ℕ, (W.biUnion fun j => L.getD j ∅).card ≤ t + W.card

theorem cnt_inputs {n : ℕ} : Cnt 0 (inputSupps n) := by
  intro W
  refine le_trans Finset.card_biUnion_le ?_
  rw [zero_add, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro j _
  by_cases hjn : j < n
  · simp [inputSupps, hjn]
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem cnt_step {n : ℕ} (t : ℕ) (L : List (Finset (Fin n))) (g : Gate) (hg : g.inputs.length ≤ 2)
    (h : Cnt t L) : Cnt (t + 1) (L ++ [gateSupp L g]) := by
  intro W
  by_cases hW : L.length ∈ W
  · have hsub : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        ⊆ ((W.erase L.length ∪ g.inputs.toFinset).biUnion fun j => L.getD j ∅) := by
      intro i hi
      rw [Finset.mem_biUnion] at hi ⊢
      obtain ⟨j, hjW, hij⟩ := hi
      by_cases hjl : j = L.length
      · subst hjl
        rw [getD_snoc_eq] at hij
        obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g i).1 hij
        exact ⟨a, Finset.mem_union_right _ (List.mem_toFinset.2 ha), hia⟩
      · rw [getD_snoc_ne _ _ _ _ hjl] at hij
        exact ⟨j, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hjl, hjW⟩), hij⟩
    have hc1 : (W.erase L.length ∪ g.inputs.toFinset).card ≤ (W.card - 1) + 2 := by
      refine le_trans (Finset.card_union_le _ _) ?_
      rw [Finset.card_erase_of_mem hW]
      exact Nat.add_le_add_left (le_trans (List.toFinset_card_le _) hg) _
    have hWpos : 1 ≤ W.card := Finset.card_pos.2 ⟨_, hW⟩
    have := h (W.erase L.length ∪ g.inputs.toFinset)
    have := Finset.card_le_card hsub
    omega
  · have heq : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        = (W.biUnion fun j => L.getD j ∅) := by
      apply Finset.biUnion_congr rfl
      intro j hj
      exact getD_snoc_ne _ _ _ _ (fun e => hW (e ▸ hj))
    rw [heq]
    have := h W
    omega

theorem cnt_suppsFrom {n : ℕ} (gs : List Gate) : ∀ (t : ℕ) (L : List (Finset (Fin n))),
    (∀ g ∈ gs, Ok g) → Cnt t L → Cnt (t + gs.length) (suppsFrom gs L) := by
  induction gs with
  | nil => intro t L _ h; exact h
  | cons g gs ih =>
    intro t L hok h
    have := ih (t + 1) (L ++ [gateSupp L g]) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
      (cnt_step t L g (hok g List.mem_cons_self).2 h)
    rw [List.length_cons, show t + (gs.length + 1) = t + 1 + gs.length by omega]
    exact this

theorem dep_lower_set (n : ℕ) (f : (Fin n → Bool) → Bool) (T : Finset (Fin n))
    (hdep : ∀ i ∈ T, ∃ x : Fin n → Bool, f (Function.update x i (!x i)) ≠ f x)
    (s : ℕ) (h : HasCircuitSize n f s) : T.card ≤ s + 1 := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set S := (suppsFrom C.gates (inputSupps n)).getD C.output ∅ with hS
  have hall : T ⊆ S := by
    intro i hiT
    by_contra hi
    obtain ⟨x, hx⟩ := hdep i hiT
    apply hx
    have hag := (agree_wiresFrom (Function.update x i (!x i)) x C.gates _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ i := fun e => hi (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hev, ← hev]
    exact hag
  have hc := cnt_suppsFrom C.gates 0 (inputSupps n) ok cnt_inputs {C.output}
  simp only [Finset.singleton_biUnion, Finset.card_singleton, zero_add] at hc
  rw [← hS] at hc
  have := Finset.card_le_card hall
  omega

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

def statVal (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def statValid (m : ℕ) : Stat → Prop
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

def CleanG (m : ℕ) (g : Gate) : Prop :=
  (g.op = GateOp.not ∧ ∃ j, j < m ∧ g.inputs = [j]) ∨
  ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ j k, j < m ∧ k < m ∧ g.inputs = [j, k])

theorem cleanG_lt {m : ℕ} {g : Gate} (h : CleanG m g) : ∀ a ∈ g.inputs, a < m := by
  rcases h with ⟨_, j, hj, hin⟩ | ⟨_, j, k, hj, hk, hin⟩
  · intro a ha; simp [hin] at ha; omega
  · intro a ha; simp [hin] at ha; rcases ha with rfl | rfl <;> omega

def CleanL (n : ℕ) (gs : List Gate) : Prop :=
  ∀ p g, gs[p]? = some g → CleanG (n + p) g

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

theorem simplify_clean (op : GateOp) (m : ℕ) (ins : List Stat)
    (hv : ∀ s ∈ ins, statValid m s) :
    ∀ g ∈ (simplify op m ins).1, CleanG m g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg
    subst hg
    exact Or.inr ⟨Or.inl rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg
    subst hg
    exact Or.inr ⟨Or.inr rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;> simp [simpNot] at hg
    subst hg
    exact Or.inl ⟨rfl, _, hv (Sum.inr _) (by simp), rfl⟩
  · simp at hg
  · simp at hg

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Sum.inl c ∈ ins) :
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
    (hv : ∀ s ∈ ins, statValid w.length s) :
    statValid (w.length + (simplify op w.length ins).1.toList.length) (simplify op w.length ins).2 ∧
    statVal (wiresFrom (simplify op w.length ins).1.toList w) (simplify op w.length ins).2
      = op.eval (ins.map (statVal w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, statValid, statVal, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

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

theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    rw [elim_cons, ih (elimStep n acc g) (by simp [elimStep]; omega)]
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
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
      omega
    rw [elim_cons, List.length_cons]; omega

theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Sum.inl false) = Sum.inl c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    rw [elim_cons, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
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
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
        omega
      omega

theorem statValid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, statValid m s → statValid m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem statVal_append (w t : List Bool) : ∀ s : Stat, statValid w.length s →
    statVal (w ++ t) s = statVal w s
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    statVal (wiresFrom acc.2 y) (acc.1.getD i (Sum.inl false)) = w.getD i false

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
    have hvals : ins.map (statVal w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, _⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show statValid (n + (acc.2 ++ r.1.toList).length) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) ∧
      statVal (wiresFrom (acc.2 ++ r.1.toList) y) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨statValid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, statVal_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

theorem elim_clean (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, Ok g) → (∀ i, statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false))) →
    CleanL n acc.2 → CleanL n (elim n gs acc).2 := by
  induction gs with
  | nil => intro acc _ _ hc; exact hc
  | cons g gs ih =>
    intro acc hok hv hc
    have hstep := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    apply hstep
    · intro i
      set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
      have hgok := hok g List.mem_cons_self
      have hs := simplify_sound g.op hgok.1 (List.replicate (n + acc.2.length) false) ins
        (by simpa [hins] using hgok.2)
        (by
          intro s hs
          obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
          simpa using hv a)
      simp only [List.length_replicate] at hs
      show statValid (n + (acc.2 ++ _).length) ((acc.1 ++ [_]).getD i (Sum.inl false))
      rw [List.length_append, ← Nat.add_assoc]
      by_cases hil : i = acc.1.length
      · subst hil; rw [getD_snoc_eq]; exact hs.1
      · rw [getD_snoc_ne _ _ _ _ hil]; exact statValid_mono (by omega) _ (hv i)
    · intro p g' hp
      simp only [elimStep] at hp
      by_cases hlt : p < acc.2.length
      · rw [List.getElem?_append_left hlt] at hp
        exact hc p g' hp
      · rw [List.getElem?_append_right (by omega)] at hp
        set r := simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false)) with hr
        cases ho : r.1 with
        | none => simp [ho] at hp
        | some g0 =>
          rw [ho] at hp
          have hp0 : p - acc.2.length = 0 := by
            have := (List.getElem?_eq_some_iff.1 hp).1
            simp at this; omega
          have hpeq : p = acc.2.length := by omega
          rw [hp0] at hp
          simp at hp
          subst hp
          rw [hpeq]
          exact simplify_clean g.op (n + acc.2.length) _ (by
            intro s hs
            obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
            exact hv a) g0 (by rw [← hr, ho]; rfl)

def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Sum.inr (i : ℕ)) ++ [Sum.inl b]

theorem initStats_last (n : ℕ) (b : Bool) :
    (initStats n b).getD n (Sum.inl false) = Sum.inl b :=
  getD_snoc_len _ _ _ _ (by simp)

theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => (Sum.inr (i : ℕ) : Stat))).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStats]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStats]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, statValid, statVal, wiresFrom]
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

def val (gs : List Gate) (n : ℕ) (a : ℕ) : BFn n :=
  fun x => (wiresFrom gs (List.ofFn x)).getD a false

theorem val_input (gs : List Gate) (n : ℕ) (i : Fin n) : val gs n i = fun x => x i := by
  funext x
  unfold val
  rw [getD_wiresFrom _ _ _ (by simp)]
  simp

theorem split_at {α : Type} (gs : List α) (p : ℕ) (g : α) (hp : gs[p]? = some g) :
    ∃ pre post, gs = pre ++ g :: post ∧ pre.length = p := by
  have hlt : p < gs.length := (List.getElem?_eq_some_iff.1 hp).1
  have hget : gs[p] = g := (List.getElem?_eq_some_iff.1 hp).2
  refine ⟨gs.take p, gs.drop (p + 1), ?_, by simp; omega⟩
  have h1 : gs = gs.take p ++ gs.drop p := (List.take_append_drop p gs).symm
  have h2 : gs.drop p = gs[p] :: gs.drop (p + 1) := List.drop_eq_getElem_cons hlt
  exact h1.trans (by rw [h2, hget])

theorem val_gate (n : ℕ) (gs : List Gate) (p : ℕ) (g : Gate) (hp : gs[p]? = some g)
    (hlt : ∀ a ∈ g.inputs, a < n + p) (x : Fin n → Bool) :
    val gs n (n + p) x = g.op.eval (g.inputs.map fun a => val gs n a x) := by
  obtain ⟨pre, post, rfl, hlen⟩ := split_at gs p g hp
  unfold val
  have h1 : wiresFrom (pre ++ g :: post) (List.ofFn x) = wiresFrom post
      (wiresFrom pre (List.ofFn x) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn x)).getD i false)]) := by
    rw [wiresFrom_append]; rfl
  have hl : (wiresFrom pre (List.ofFn x)).length = n + p := by
    rw [length_wiresFrom]; simp [hlen]
  rw [h1, getD_wiresFrom _ _ _ (by simp [hl]), getD_snoc_len _ _ _ _ hl]
  congr 1
  apply List.map_congr_left
  intro a ha
  have hal := hlt a ha
  have e1 := getD_wiresFrom post (wiresFrom pre (List.ofFn x) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn x)).getD i false)]) a
        (by simp [hl]; omega)
  rw [e1, List.getD_append _ _ _ _ (by omega)]

def initId (n : ℕ) : List Stat := List.ofFn fun i : Fin n => Sum.inr (i : ℕ)

theorem inv_initId (n : ℕ) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y) (initId n, []) := by
  refine ⟨by simp [initId], ?_⟩
  intro i
  by_cases hlt : i < n
  · simp [initId, hlt, statValid, statVal, wiresFrom]
  · rw [List.getD_eq_default _ _ (by simp [initId]; omega),
        List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨trivial, rfl⟩

theorem exists_clean (n : ℕ) (f : BFn n) (s : ℕ)
    (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (h : HasCircuitSize n f s) :
    ∃ gs o, CleanL n gs ∧ gs.length ≤ s ∧ o < n + gs.length ∧ ∀ x, val gs n o x = f x := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set acc := elim n C.gates (initId n, []) with hacc
  have hinv : ∀ y : Fin n → Bool, Inv n (List.ofFn y) (wiresFrom C.gates (List.ofFn y)) acc :=
    fun y => inv_elim n _ (by simp) C.gates _ _ ok (inv_initId n y)
  have hcl : CleanL n acc.2 := by
    apply elim_clean n C.gates (initId n, []) ok
    · intro i
      by_cases hlt : i < n
      · simp [initId, hlt, statValid]
      · rw [List.getD_eq_default _ _ (by simp [initId]; omega)]; trivial
    · intro p g hp; simp at hp
  have hlen : acc.2.length ≤ s := by
    have := elim_len n C.gates (initId n, [])
    rw [← hacc] at this
    simp only [List.length_nil, zero_add] at this
    omega
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    have e1 := ((hinv y).2 C.output).2
    have e2 := ((hinv y').2 C.output).2
    rw [hst] at e1 e2
    have h1 : (wiresFrom C.gates (List.ofFn y)).getD C.output false = f y := hev y
    have h2 : (wiresFrom C.gates (List.ofFn y')).getD C.output false = f y' := hev y'
    rw [← h1, ← h2, ← e1, ← e2]; rfl
  | inr j =>
    have hj : j < n + acc.2.length := by
      obtain ⟨y, _, _⟩ := hnc
      have := ((hinv y).2 C.output).1
      rw [hst] at this
      exact this
    refine ⟨acc.2, j, hcl, hlen, hj, ?_⟩
    intro x
    have e1 := ((hinv x).2 C.output).2
    rw [hst] at e1
    exact e1.trans (hev x)

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def Run {α : Type} (inv : α → α) (meet join : α → α → α) (y : α) (t : ℕ) (ws : List α) : Prop :=
  ∀ P : ℕ → List α → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (neg save : Bool), P s ((if neg then inv a else a) :: kept save a r) →
      P (s+1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      P s ((if c then meet a b else join a b) :: kept ka a (kept kb b r)) →
      P (s+1) (a :: b :: r)) → P t ws

theorem Run.done {α inv meet join y} : @Run α inv meet join y 0 [y] := fun _ d _ _ _ => d

theorem Run.perm {α inv meet join y s xs zs} (p : List.Perm xs zs)
    (h : @Run α inv meet join y s xs) : Run inv meet join y s zs :=
  fun P d q u b => q p (h P d q u b)

theorem Run.one {α inv meet join y s a r} (neg save : Bool)
    (h : @Run α inv meet join y s ((if neg then inv a else a) :: kept save a r)) :
    Run inv meet join y (s+1) (a :: r) := fun P d q u b => u neg save (h P d q u b)

theorem Run.two {α inv meet join y s a b r} (c ka kb : Bool)
    (h : @Run α inv meet join y s ((if c then meet a b else join a b) :: kept ka a (kept kb b r))) :
    Run inv meet join y (s+1) (a :: b :: r) := fun P d q u v => v c ka kb (h P d q u v)

theorem Run.fold {α inv meet join y} {P : ∀ t ws, @Run α inv meet join y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : Run inv meet join y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (neg save : Bool)
      (h : Run inv meet join y s ((if neg then inv a else a) :: kept save a r)),
      P _ _ h → P _ _ (Run.one neg save h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h : Run inv meet join y s ((if c then meet a b else join a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h))
    {t ws} (h : Run inv meet join y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : Run inv meet join y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun n k ⟨h', ih⟩ => ⟨Run.one n k h', one n k h' ih⟩)
    (fun c a b ⟨h', ih⟩ => ⟨Run.two c a b h', two c a b h' ih⟩)
  exact hex.elim fun _ hp => hp

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem Run.map {α β : Type} (e : α → β) {inv : α → α} {meet join : α → α → α}
    {inv' : β → β} {meet' join' : β → β → β}
    (hi : ∀ a, e (inv a) = inv' (e a)) (hm : ∀ a b, e (meet a b) = meet' (e a) (e b))
    (hj : ∀ a b, e (join a b) = join' (e a) (e b))
    {y : α} {s : ℕ} {ws : List α} (h : Run inv meet join y s ws) :
    Run inv' meet' join' (e y) s (ws.map e) := by
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map e) ih
  | @one s a rest neg save _ ih =>
    have e1 : ((if neg then inv a else a) :: kept save a rest).map e
        = (if neg then inv' (e a) else e a) :: kept save (e a) (rest.map e) := by
      cases neg <;> simp [kept_map, hi]
    rw [e1] at ih
    exact Run.one neg save ih
  | @two s a b rest conj ka kb _ ih =>
    have e1 : ((if conj then meet a b else join a b) :: kept ka a (kept kb b rest)).map e
        = (if conj then meet' (e a) (e b) else join' (e a) (e b))
            :: kept ka (e a) (kept kb (e b) (rest.map e)) := by
      cases conj <;> simp [kept_map, hm, hj]
    rw [e1] at ih
    exact Run.two conj ka kb ih

def Reach (n : ℕ) (gs : List Gate) (o a : ℕ) : Prop :=
  ∀ P : ℕ → Prop, P o →
    (∀ q g, gs[q]? = some g → P (n + q) → ∀ u ∈ g.inputs, P u) → P a

theorem reach_self (n : ℕ) (gs : List Gate) (o : ℕ) : Reach n gs o o :=
  fun _ ho _ => ho

theorem reach_step {n : ℕ} {gs : List Gate} {o q u : ℕ} {g : Gate}
    (hq : gs[q]? = some g) (hr : Reach n gs o (n + q)) (hu : u ∈ g.inputs) :
    Reach n gs o u :=
  fun P ho hs => hs q g hq (hr P ho hs) u hu

theorem reach_cases {n : ℕ} {gs : List Gate} {o a : ℕ} (h : Reach n gs o a) :
    a = o ∨ ∃ q g, gs[q]? = some g ∧ a ∈ g.inputs ∧ Reach n gs o (n + q) := by
  apply h (fun x => x = o ∨ ∃ q g, gs[q]? = some g ∧ x ∈ g.inputs ∧ Reach n gs o (n + q))
  · exact Or.inl rfl
  · intro q g hq hP u hu
    refine Or.inr ⟨q, g, hq, hu, ?_⟩
    rcases hP with rfl | ⟨q', g', hq', hin', hr'⟩
    · exact reach_self n gs (n + q)
    · exact reach_step hq' hr' hin'

def Live (n : ℕ) (gs : List Gate) (o p a : ℕ) : Prop :=
  a = o ∨ ∃ q, p ≤ q ∧ ∃ g, gs[q]? = some g ∧ a ∈ g.inputs ∧ Reach n gs o (n + q)

open Classical in
noncomputable def liveList (gs : List Gate) (n o p : ℕ) : List ℕ :=
  (List.range (n + p)).filter (fun a => decide (Live n gs o p a))

theorem mem_liveList (gs : List Gate) (n o p a : ℕ) :
    a ∈ liveList gs n o p ↔ a < n + p ∧ Live n gs o p a := by
  simp [liveList]

theorem nodup_liveList (gs : List Gate) (n o p : ℕ) : (liveList gs n o p).Nodup :=
  List.Nodup.filter _ List.nodup_range

abbrev invF {n : ℕ} : BFn n → BFn n := fun a x => !a x
abbrev meetF {n : ℕ} : BFn n → BFn n → BFn n := fun a b x => a x && b x
abbrev joinF {n : ℕ} : BFn n → BFn n → BFn n := fun a b x => a x || b x

theorem live_succ_reach (n : ℕ) (gs : List Gate) (o : ℕ) (hcl : CleanL n gs)
    (p : ℕ) (g : Gate) (hg : gs[p]? = some g) (hr : Reach n gs o (n + p)) (a : ℕ) :
    a ∈ liveList gs n o (p + 1) ↔
      a = n + p ∨ (a ∈ liveList gs n o p ∧ (a ∈ g.inputs → Live n gs o (p + 1) a)) := by
  rw [mem_liveList, mem_liveList]
  constructor
  · rintro ⟨hlt, hl⟩
    by_cases ha : a = n + p
    · exact Or.inl ha
    · refine Or.inr ⟨⟨by omega, ?_⟩, fun _ => hl⟩
      rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
      · exact Or.inl h
      · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩
  · rintro (rfl | ⟨⟨hlt, hl⟩, himp⟩)
    · refine ⟨by omega, ?_⟩
      rcases reach_cases hr with h | ⟨q, g', hg', hin, hrq⟩
      · exact Or.inl h
      · refine Or.inr ⟨q, ?_, g', hg', hin, hrq⟩
        have := cleanG_lt (hcl q g' hg') _ hin
        omega
    · refine ⟨by omega, ?_⟩
      rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
      · exact Or.inl h
      · by_cases hqp : q = p
        · subst hqp
          rw [hg] at hg'
          cases hg'
          exact himp hin
        · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩

theorem live_succ_dead (n : ℕ) (gs : List Gate) (o : ℕ)
    (p : ℕ) (hnr : ¬ Reach n gs o (n + p)) (a : ℕ) :
    a ∈ liveList gs n o (p + 1) ↔ a ∈ liveList gs n o p := by
  rw [mem_liveList, mem_liveList]
  constructor
  · rintro ⟨hlt, hl⟩
    have hne : a ≠ n + p := by
      rintro rfl
      rcases hl with rfl | ⟨q, _, g', hg', hin, hrq⟩
      · exact hnr (reach_self n gs _)
      · exact hnr (reach_step hg' hrq hin)
    refine ⟨by omega, ?_⟩
    rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
    · exact Or.inl h
    · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩
  · rintro ⟨hlt, hl⟩
    refine ⟨by omega, ?_⟩
    rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
    · exact Or.inl h
    · by_cases hqp : q = p
      · subst hqp; exact absurd hrq hnr
      · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩

open Classical in
theorem run_live (n : ℕ) (gs : List Gate) (o : ℕ) (hcl : CleanL n gs) (ho : o < n + gs.length) :
    ∀ d p, p + d = gs.length →
      ∃ d', d' ≤ d ∧
        Run (invF (n := n)) meetF joinF (val gs n o) d' ((liveList gs n o p).map (val gs n)) := by
  intro d
  induction d with
  | zero =>
    intro p hp
    have hperm : [o].Perm (liveList gs n o p) := by
      refine (List.perm_ext_iff_of_nodup (List.nodup_singleton o) (nodup_liveList _ _ _ _)).2 ?_
      intro a
      rw [mem_liveList, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨by omega, Or.inl rfl⟩
      · rintro ⟨_, h | ⟨q, hq, g', hg', _, _⟩⟩
        · exact h
        · have := (List.getElem?_eq_some_iff.1 hg').1; omega
    exact ⟨0, le_rfl, Run.perm (hperm.map (val gs n)) Run.done⟩
  | succ d ih =>
    intro p hp
    have hplt : p < gs.length := by omega
    obtain ⟨g, hg⟩ : ∃ g, gs[p]? = some g := ⟨gs[p], List.getElem?_eq_getElem hplt⟩
    obtain ⟨d', hd', IH⟩ := ih (p + 1) (by omega)
    by_cases hr : Reach n gs o (n + p)
    · have hstep := live_succ_reach n gs o hcl p g hg hr
      have hin : ∀ a ∈ g.inputs, a ∈ liveList gs n o p := fun a ha =>
        (mem_liveList _ _ _ _ _).2 ⟨cleanG_lt (hcl p g hg) a ha, Or.inr ⟨p, le_rfl, g, hg, ha, hr⟩⟩
      have hnew : ∀ a ∈ liveList gs n o p, a ≠ n + p := fun a ha =>
        Nat.ne_of_lt ((mem_liveList _ _ _ _ _).1 ha).1
      have hvg := val_gate n gs p g hg (cleanG_lt (hcl p g hg))
      have hnd0 := nodup_liveList gs n o p
      have single : ∀ (j : ℕ) (neg : Bool), (∀ a, a ∈ g.inputs ↔ a = j) →
          val gs n (n + p) = (if neg then invF (val gs n j) else val gs n j) →
          Run (invF (n := n)) meetF joinF (val gs n o) (d' + 1)
            ((liveList gs n o p).map (val gs n)) := by
        intro j neg hmem hval
        have hj := hin j ((hmem j).2 rfl)
        have hp1 : (liveList gs n o p).Perm (j :: (liveList gs n o p).erase j) :=
          List.perm_cons_erase hj
        have hnr : ((liveList gs n o p).erase j).Nodup := hnd0.erase j
        have hp2 : (liveList gs n o (p + 1)).Perm
            ((n + p) :: kept (decide (Live n gs o (p + 1) j)) j ((liveList gs n o p).erase j)) := by
          refine (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) ?_).2 ?_
          · refine List.nodup_cons.2 ⟨?_, nodup_kept _ _ _ hnr (by simp [hnd0.mem_erase_iff])⟩
            rw [mem_kept]
            rintro (⟨_, h⟩ | h)
            · exact hnew j hj h.symm
            · exact hnew _ (List.mem_of_mem_erase h) rfl
          · intro a
            rw [hstep a, List.mem_cons, mem_kept, hnd0.mem_erase_iff, hmem a]
            simp only [decide_eq_true_eq]
            constructor
            · rintro (h | ⟨h1, h2⟩)
              · exact Or.inl h
              · by_cases haj : a = j
                · exact Or.inr (Or.inl ⟨haj ▸ h2 haj, haj⟩)
                · exact Or.inr (Or.inr ⟨haj, h1⟩)
            · rintro (h | ⟨h1, rfl⟩ | ⟨h1, h2⟩)
              · exact Or.inl h
              · exact Or.inr ⟨hj, fun _ => h1⟩
              · exact Or.inr ⟨h2, fun h => absurd h h1⟩
        have IH' := Run.perm (hp2.map (val gs n)) IH
        rw [List.map_cons, kept_map, hval] at IH'
        exact Run.perm (hp1.map (val gs n)).symm (Run.one neg _ IH')
      refine ⟨d' + 1, by omega, ?_⟩
      rcases hcl p g hg with ⟨hop, j, hj, hinp⟩ | ⟨hop, j, k, hj, hk, hinp⟩
      · apply single j true
        · intro a; simp [hinp]
        · funext x; rw [hvg x, hop, hinp]; simp [GateOp.eval]
      · by_cases hjk : j = k
        · subst hjk
          apply single j false
          · intro a; simp [hinp]
          · funext x; rw [hvg x, hinp]; rcases hop with hop | hop <;> rw [hop] <;> simp [GateOp.eval]
        · have hjm := hin j (by simp [hinp])
          have hkm := hin k (by simp [hinp])
          have hke : k ∈ (liveList gs n o p).erase j :=
            (hnd0.mem_erase_iff).2 ⟨fun e => hjk e.symm, hkm⟩
          have hnr : ((liveList gs n o p).erase j).Nodup := hnd0.erase j
          have hnr2 : (((liveList gs n o p).erase j).erase k).Nodup := hnr.erase k
          have hp1 : (liveList gs n o p).Perm
              (j :: k :: ((liveList gs n o p).erase j).erase k) :=
            (List.perm_cons_erase hjm).trans ((List.perm_cons_erase hke).cons j)
          have hmr : ∀ a, a ∈ ((liveList gs n o p).erase j).erase k ↔
              a ≠ k ∧ a ≠ j ∧ a ∈ liveList gs n o p := by
            intro a; rw [hnr.mem_erase_iff, hnd0.mem_erase_iff]
          have hp2 : (liveList gs n o (p + 1)).Perm
              ((n + p) :: kept (decide (Live n gs o (p + 1) j)) j
                (kept (decide (Live n gs o (p + 1) k)) k
                  (((liveList gs n o p).erase j).erase k))) := by
            refine (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) ?_).2 ?_
            · refine List.nodup_cons.2 ⟨?_, nodup_kept _ _ _ (nodup_kept _ _ _ hnr2 ?_) ?_⟩
              · rw [mem_kept, mem_kept]
                rintro (⟨_, h⟩ | ⟨_, h⟩ | h)
                · exact hnew j hjm h.symm
                · exact hnew k hkm h.symm
                · exact hnew _ ((hmr _).1 h).2.2 rfl
              · rw [hmr]; simp
              · rw [mem_kept, hmr]
                rintro (⟨_, h⟩ | h)
                · exact hjk h
                · exact h.2.1 rfl
            · intro a
              rw [hstep a, List.mem_cons, mem_kept, mem_kept, hmr a]
              simp only [decide_eq_true_eq, hinp, List.mem_cons, List.not_mem_nil, or_false]
              constructor
              · rintro (h | ⟨h1, h2⟩)
                · exact Or.inl h
                · by_cases haj : a = j
                  · exact Or.inr (Or.inl ⟨haj ▸ h2 (Or.inl haj), haj⟩)
                  · by_cases hak : a = k
                    · exact Or.inr (Or.inr (Or.inl ⟨hak ▸ h2 (Or.inr hak), hak⟩))
                    · exact Or.inr (Or.inr (Or.inr ⟨hak, haj, h1⟩))
              · rintro (h | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, h2, h3⟩)
                · exact Or.inl h
                · exact Or.inr ⟨hjm, fun _ => h1⟩
                · exact Or.inr ⟨hkm, fun _ => h1⟩
                · exact Or.inr ⟨h3, fun h => by rcases h with h | h <;> contradiction⟩
          have IH' := Run.perm (hp2.map (val gs n)) IH
          have hval : val gs n (n + p) = (if decide (g.op = GateOp.and)
              then meetF (val gs n j) (val gs n k) else joinF (val gs n j) (val gs n k)) := by
            funext x; rw [hvg x, hinp]
            rcases hop with hop | hop <;> rw [hop] <;> simp [GateOp.eval]
          rw [List.map_cons, kept_map, kept_map, hval] at IH'
          exact Run.perm (hp1.map (val gs n)).symm (Run.two _ _ _ IH')
    · have hp : (liveList gs n o (p + 1)).Perm (liveList gs n o p) :=
        (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) (nodup_liveList _ _ _ _)).2
          (live_succ_dead n gs o p hr)
      exact ⟨d', by omega, Run.perm (hp.map (val gs n)) IH⟩

theorem exists_run {n : ℕ} (f : BFn n) (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (s : ℕ)
    (h : HasCircuitSize n f s) :
    ∃ s', s' ≤ s ∧ ∃ ws : List (BFn n),
      ws.Sublist (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)) ∧
      Run (invF (n := n)) meetF joinF f s' ws := by
  obtain ⟨gs, o, hcl, hlen, ho, hev⟩ := exists_clean n f s hnc h
  obtain ⟨d', hd', hrun⟩ := run_live n gs o hcl ho gs.length 0 (by omega)
  refine ⟨d', by omega, (liveList gs n o 0).map (val gs n), ?_, ?_⟩
  · have e : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i))
        = (List.range n).map (val gs n) := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
        exact (val_input gs n ⟨i, by simpa using h1⟩).symm
    rw [e]
    exact (List.filter_sublist).map _
  · have hf : val gs n o = f := funext hev
    rw [← hf]
    exact hrun

theorem run_len {α inv meet join y s xs} (h : @Run α inv meet join y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one neg save h ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb h ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

abbrev NatRun (m : Nat) := Run (· ^^^ m) (· &&& ·) (· ||| ·)

theorem run_bits {m y s xs} (h : NatRun m y s xs) (i j : Nat)
    (hm : m.testBit i = m.testBit j)
    (hw : ∀ w ∈ xs, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one neg save h ih =>
    apply ih
    have ha := hw _ List.mem_cons_self
    intro w hmem
    cases neg <;> cases save <;> simp only [Bool.false_eq_true, ite_false, ite_true,
      kept, List.mem_cons] at hmem <;>
      first | (rcases hmem with rfl | hr; exact ha; exact hw _ (by simp [hr]))
            | (rcases hmem with rfl | hr; simp [ha, hm]; exact hw _ (by simp [hr]))
  | two conj ka kb h ih =>
    apply ih
    have ha := hw _ List.mem_cons_self
    have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hmem
    cases conj <;> cases ka <;> cases kb <;> simp only [Bool.false_eq_true,
      ite_false, ite_true, kept, List.mem_cons] at hmem <;>
      rcases hmem with rfl | hr <;> first | simp [ha, hb] | exact hw _ (by simp only [List.mem_cons]; tauto)

def diff (k w : Nat) : Nat := w ^^^ (w >>> k)

def cov (k : Nat) : List Nat → Nat
  | [] => 0
  | a :: t => diff k a ||| cov k t

theorem cov_bit (k i : Nat) (ws : List Nat) : (cov k ws).testBit i = true ↔
    ∃ a ∈ ws, a.testBit i ≠ a.testBit (k+i) := by
  induction ws with
  | nil => simp [cov]
  | cons a t ih =>
    simp only [cov, Nat.testBit_or, Bool.or_eq_true, ih, diff, Nat.testBit_xor,
      Nat.testBit_shiftRight, List.mem_cons]
    cases hx : a.testBit i <;> cases hy : a.testBit (k+i) <;> simp_all

def lo (k : Nat) := 2^k - 1
def mask (k : Nat) := lo (k+k)
def goal (k : Nat) := lo k <<< k

theorem required {k s ws} (h : NatRun (mask k) (goal k) s ws) :
    (cov k ws &&& lo k) = lo k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < k
  · have hm : (mask k).testBit i = (mask k).testBit (k+i) := by
      simp [mask, lo, Nat.testBit_two_pow_sub_one, show i < k+k by omega, show k+i < k+k by omega]
    have hy : (goal k).testBit i ≠ (goal k).testBit (k+i) := by
      simp [goal, lo, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, hi, show ¬ k ≤ i by omega]
    have hc : (cov k ws).testBit i = true := by
      apply (cov_bit k i ws).2
      by_contra! hh
      exact hy (run_bits h i (k+i) hm hh)
    simp [hc]
  · simp [lo, Nat.testBit_two_pow_sub_one, hi]

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

def tagU (ws : List Nat) (a : Nat) (neg ka : Bool) :=
  4 * ws.idxOf a + 2 * neg.toNat + ka.toNat

def tagB (ws : List Nat) (a b : Nat) (conj ka kb : Bool) :=
  let j := ws.idxOf b
  48 + 8 * (j*(j+1)/2 + ws.idxOf a) + 4 * conj.toNat + 2 * ka.toNat + kb.toNat

def next (m : Nat) (slack : Nat) (ws : List Nat) (f : Nat → List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 && ([false,true].any fun neg =>
      let w := if neg then a ^^^ m else a
      f (tagU ws a neg false) (w :: ra) || (slack ≥ 2 && f (tagU ws a neg true) (w :: a :: ra)))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false,true].any fun conj =>
          let w := if conj then a &&& b else a ||| b
          f (tagB ws a b conj false false) (w :: r) || (slack ≥ 1 && (f (tagB ws a b conj true false) (w :: a :: r) || f (tagB ws a b conj false true) (w :: b :: r))) ||
            (slack ≥ 2 && f (tagB ws a b conj true true) (w :: a :: b :: r)))

theorem next_one {k a rest} {neg save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s ((if neg then a ^^^ mask k else a) :: kept save a rest))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) :
    next (mask k) (s+2-ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h
  have hl := p.length_eq
  simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s+2-ws.length := by cases save <;> simp [kept] at hh <;> omega
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  apply List.any_eq_true.2 ⟨neg, by cases neg <;> simp, ?_⟩
  have ht (t : Nat) := hf t _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true =>
    simp [kept] at ht hh
    have hsl2 : 2 ≤ s+2-ws.length := by omega
    simp [ht, hsl2]

theorem next_two_sorted {k a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) :
    next (mask k) (s+2-ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h
  have hl := p.length_eq
  simp only [List.length_cons] at hl hh
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right
  apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  have ht (t : Nat) := hf t _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true, Bool.true_and] <;>
    first | (simp [show 2 ≤ s+2-ws.length by omega]) | (simp [show 1 ≤ s+2-ws.length by omega])

theorem next_two {k a b rest} {conj ka kb : Bool} {s ws}
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) :
    next (mask k) (s+2-ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact next_two_sorted hab p h f hf
  · apply next_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p) _ f hf
    have he : (if conj then a &&& b else a ||| b) = (if conj then b &&& a else b ||| a) := by
      cases conj <;> simp [Nat.and_comm, Nat.or_comm]
    rw [he] at h
    apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]
    exact List.Perm.swap _ _ _

theorem zero_done {α inv meet join y t ws} (h : @Run α inv meet join y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

theorem next_complete {k t ws} (h : NatRun (mask k) (goal k) t ws) :
    ∀ s, t = s+1 → ∀ zs, ws.Perm zs → ∀ f : Nat → List Nat → Bool,
      (∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) →
      next (mask k) (s+2-zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one neg save h ih => intro s he zs p f hf; cases he; exact next_one p h f hf
  | two conj ka kb h ih => intro s he zs p f hf; cases he; exact next_two p h f hf

def pt (n : ℕ) (v : ℕ) : Fin n → Bool := fun i => v.testBit i

def encL {n : ℕ} (a : BFn n) : List ℕ → ℕ
  | [] => 0
  | v :: t => Nat.bit (a (pt n v)) (encL a t)

theorem encL_testBit {n : ℕ} (a : BFn n) : ∀ (l : List ℕ) (j : ℕ),
    (encL a l).testBit j = (l.map fun v => a (pt n v)).getD j false
  | [], j => by simp [encL]
  | v :: t, 0 => by simp [encL, Nat.testBit_bit_zero]
  | v :: t, j + 1 => by simp [encL, Nat.testBit_bit_succ, encL_testBit a t j]

theorem encL_inv {n : ℕ} (a : BFn n) (l : List ℕ) :
    encL (invF a) l = encL a l ^^^ (2 ^ l.length - 1) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
    simp [h]

theorem encL_and {n : ℕ} (a b : BFn n) (l : List ℕ) :
    encL (meetF a b) l = encL a l &&& encL b l := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, encL_testBit, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    rfl

theorem encL_or {n : ℕ} (a b : BFn n) (l : List ℕ) :
    encL (joinF a b) l = encL a l ||| encL b l := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, encL_testBit, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    rfl

theorem bits_le {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s+1) (i j : Nat)
    (hw : ∀ a ∈ ws, a.testBit i ≤ a.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih =>
    exact ih (hp.length_eq.trans hl) (fun a ha => hw a (hp.mem_iff.1 ha))
  | one neg save h ih =>
    have hh := run_len h
    cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self
    have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro a had
    simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at had
    rcases had with rfl | ht
    · cases conj <;> simp only [ite_true, Bool.false_eq_true, ite_false, Nat.testBit_or, Nat.testBit_and] <;>
        first | exact Bool.or_le_or ha hb | exact Bool.and_le_and ha hb | grind
    · exact hw _ (by simp [ht])

def diffUp (k w : Nat) : Nat := (w >>> k) &&& (w ^^^ lo k)

def covUp (k : Nat) : List Nat → Nat
  | [] => 0
  | a :: t => diffUp k a ||| covUp k t

theorem covUp_bit (k i : Nat) (hi : i < k) (ws : List Nat) : (covUp k ws).testBit i = true ↔
    ∃ a ∈ ws, a.testBit i = false ∧ a.testBit (k+i) = true := by
  induction ws with
  | nil => simp [covUp]
  | cons a t ih => simp [covUp, diffUp, lo, hi, ih, and_comm]

theorem required_up {k s ws} (h : NatRun (mask k) (goal k) s ws) (hl : ws.length = s+1) :
    (covUp k ws &&& lo k) = lo k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < k
  · have hy : ¬ (goal k).testBit (k+i) ≤ (goal k).testBit i := by
      simp [goal, lo, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, hi, show ¬ k ≤ i by omega]
    have hc : (covUp k ws).testBit i = true := by
      apply (covUp_bit k i hi ws).2
      by_contra! hh
      apply hy
      apply bits_le h hl
      intro a ha
      specialize hh a ha
      cases hx : a.testBit i <;> cases hy : a.testBit (k+i) <;> simp_all
    simp [hc]
  · simp [lo, Nat.testBit_two_pow_sub_one, hi]

def covers (k s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s+1 then covUp k ws &&& lo k == lo k else cov k ws &&& lo k == lo k

theorem covers_ok {k s ws} (h : NatRun (mask k) (goal k) s ws) : covers k s ws = true := by
  by_cases he : ws.length = s+1
  · simp [covers, he, required_up h he]
  · simp [covers, he, required h]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat+c.toNat
  let y := (!e).toNat+(!f).toNat
  if a then (if d then y else max x (max y (x+y-1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s+1)
    (v : Nat → Nat) (hand : ∀ a b, v (a &&& b) ≤ v a + v b)
    (hor : ∀ a b, v (a ||| b) ≤ v a + v b) :
    v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih =>
    rw [← (p.map v).sum_eq]
    exact ih (p.length_eq.trans hl)
  | one neg save h ih =>
    have hh := run_len h
    cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | (grw [← Nat.add_assoc, ← hand]; exact ih')
            | (grw [← Nat.add_assoc, ← hor]; exact ih')

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s+1)
    (a b c d e f : Nat) : eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, Nat.testBit_and] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, Nat.testBit_or] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def scoreCheck (k s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  if code = 0 then false else
    let a := code &&& 1023
    let b := (code >>> 10) &&& 1023
    let c := (code >>> 20) &&& 1023
    let d := (code >>> 30) &&& 1023
    let e := (code >>> 40) &&& 1023
    let f := (code >>> 50) &&& 1023
    ws.length == s+1 && (ws.map (eval6 a b c d e f)).sum < eval6 a b c d e f (goal k)

theorem scoreCheck_no {k s ws} (h : NatRun (mask k) (goal k) s ws) (code : Nat) :
    scoreCheck k s ws code = false := by
  unfold scoreCheck
  split
  · rfl
  · dsimp only
    by_cases hl : ws.length = s+1
    · simp [hl, Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _)]
    · simp [hl]

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n+1, i => f i && span f n (i+1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o+n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h
    intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem span_join {f a o b} (ha : span f a o = true) (hb : span f b (o+a) = true) :
    span f (a+b) o = true := by
  induction a generalizing o with
  | zero => simpa using hb
  | succ a ih =>
    simp only [span, Bool.and_eq_true] at ha
    rw [Nat.succ_add, span, Bool.and_eq_true]
    exact ⟨ha.1, ih ha.2 (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hb)⟩

theorem extend_run {α inv meet join y s t a r} (h : @Run α inv meet join y s (a::r))
    (hle : s ≤ t) : Run inv meet join y t (a::r) := by
  induction t, hle using Nat.le_induction with
  | base => exact h
  | succ t hle ih => exact Run.one false false ih

def fld (T w i : Nat) : Nat := (T >>> (w * i)) &&& (2 ^ w - 1)

def bsr (T w h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if fld T w ((lo + hi) / 2) ≤ h then bsr T w h f ((lo + hi) / 2) hi
       else bsr T w h f lo ((lo + hi) / 2))
    else lo

def hw (w : Nat) : Nat := (w % 11400714819323198549 + 317) ^ 3 % 11400714819323198549 + 1

def hz : List Nat → Nat
  | [] => 0
  | w :: t => hw w + hz t

def hk (zs : List Nat) : Nat := hz zs % 4294967291

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def scr (k s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck k s zs)

theorem scr_no {k s : Nat} (pool : List Nat) {zs : List Nat}
    (h : NatRun (mask k) (goal k) s zs) : scr k s pool zs = false := by
  unfold scr
  rw [Bool.and_eq_false_iff]
  right
  rw [List.any_eq_false]
  intro x _
  rw [scoreCheck_no h x]
  simp

def bar (k : Nat) (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (ori : List Nat → List Nat) (pool : List Nat) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [goal k])
  | s + 1, i =>
    let ws := S (s + 1) i
    !(next (mask k) (s + 2 - ws.length) ws fun _ zs =>
        covers k s zs && !(scr k s pool zs) && !(found S N idx s (ori zs)))

theorem bar_sound {k S N idx ori pool} {s i : Nat} (hb : bar k S N idx ori pool s i = true)
    (hr : ∀ {u ys}, NatRun (mask k) (goal k) u ys → NatRun (mask k) (goal k) u (ori ys))
    (h : NatRun (mask k) (goal k) s (S s i)) :
    ∃ q < s, ∃ j < N q, NatRun (mask k) (goal k) q (S q j) := by
  cases s with
  | zero => simp [bar, zero_done h rfl] at hb
  | succ s =>
    by_contra! hn
    let F (_ : Nat) (zs : List Nat) :=
      covers k s zs && !(scr k s pool zs) && !(found S N idx s (ori zs))
    have hF (tag : Nat) (zs) (hz : NatRun (mask k) (goal k) s zs) : F tag zs = true := by
      simp only [F, covers_ok hz, scr_no pool hz, Bool.not_false, Bool.true_and, found]
      simp only [Bool.not_eq_true', Bool.and_eq_false_imp, decide_eq_true_eq]
      intro hj
      by_contra! hp
      have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
      exact hn s (by omega) _ hj (Run.perm p (hr hz))
    have hN := next_complete h s rfl _ (List.Perm.refl _) F hF
    change !(next _ _ _ F) = true at hb
    rw [hN] at hb
    contradiction

theorem bar_all {k S N idx ori pool} {cap : Nat}
    (hr : ∀ {u ys}, NatRun (mask k) (goal k) u ys → NatRun (mask k) (goal k) u (ori ys))
    (hc : ∀ s ≤ cap, ∀ i < N s, bar k S N idx ori pool s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ NatRun (mask k) (goal k) s (S s i) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    obtain ⟨q, hq, j, hj, h⟩ := bar_sound (hc s hs i hi) hr hh
    exact ih q hq (by omega) j hj h

def mv (m c : Nat) (ws : List Nat) : List Nat :=
  let a := ws.getD (c % 16) 0
  let b := ws.getD (c / 16 % 16) 0
  let op := c / 256 % 4
  let r := if op < 2 then ws.erase a else (ws.erase a).erase b
  (if op = 0 then a else if op = 1 then a ^^^ m else if op = 2 then a &&& b else a ||| b) ::
    kept (decide (c / 1024 % 2 = 1)) a (kept (decide (2 ≤ op ∧ c / 2048 % 2 = 1)) b r)

-- 29 Nov (koolkao): parent/move and hash tables split into blocks of 64 entries (PT s b, HT s b) with a block index
-- HB s (first hash of each block), so each lookup shifts a ~2 kbit number instead of a whole level's table.
def StGen (k : Nat) (xs : List Nat) (PT : Nat → Nat → Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => xs
  | d + 1, s, j =>
    let e := fld (PT s (j / 64)) 28 (j % 64)
    mv (mask k) (e % 4096) (StGen k xs PT d (s + 1) (e / 4096))

def Sgen (k cap : Nat) (xs : List Nat) (PT : Nat → Nat → Nat) (s j : Nat) : List Nat :=
  StGen k xs PT (cap - s) s j

def idxGen (NB HB : Nat → Nat) (HT : Nat → Nat → Nat) (s : Nat) (zs : List Nat) : Nat :=
  let h := hk zs
  let b := bsr (HB s) 32 h 16 0 (NB s)
  b * 64 + bsr (HT s b) 32 h 8 0 64

theorem prove_base (n k cap : ℕ) (f : BFn n) (rows xs pool : List ℕ)
    (NN NB HB : ℕ → ℕ) (HT PT : ℕ → ℕ → ℕ)
    (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y')
    (hlen : rows.length = k + k)
    (hxs : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)).map (fun a => encL a rows) = xs)
    (hgoal : encL f rows = goal k)
    (hprop : ∀ zs ∈ xs.sublists, zs ≠ xs → (cov k zs &&& lo k) ≠ lo k)
    (hNcap : 0 < NN cap)
    (hchk : ∀ s ≤ cap, ∀ i < NN s,
      bar k (Sgen k cap xs PT) NN (idxGen NB HB HT) id pool s i = true) :
    ∀ s : ℕ, HasCircuitSize n f s → cap + 1 ≤ s := by
  intro s h
  by_contra hlt
  obtain ⟨s', hs', ws, hsub, hrun⟩ := exists_run f hnc s h
  have hmask : mask k = 2 ^ rows.length - 1 := by rw [hlen]; rfl
  have hr : NatRun (mask k) (encL f rows) s' (ws.map fun a => encL a rows) :=
    Run.map (fun a : BFn n => encL a rows)
      (fun a => by rw [hmask]; exact encL_inv a rows)
      (fun a b => encL_and a b rows) (fun a b => encL_or a b rows) hrun
  rw [hgoal] at hr
  have hsub' : (ws.map fun a => encL a rows).Sublist xs := by
    rw [← hxs]; exact hsub.map _
  by_cases he : (ws.map fun a => encL a rows) = xs
  · rw [he] at hr
    cases hxs_nil : xs with
    | nil =>
      rw [hxs_nil] at hr
      have hc := required hr
      have hne : cov k [] = 0 := rfl
      rw [hne] at hc
      have hlo : lo k ≠ 0 := by
        cases k with
        | zero =>
          simp [goal, lo] at hgoal
          obtain ⟨y, y', hne'⟩ := hnc
          have h0 : rows.length = 0 := hlen
          have hnil : rows = [] := List.eq_nil_of_length_eq_zero h0
          rw [hnil] at hxs
          have hxs0 : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)).map (fun _ => 0) = [] := by
            simpa [encL, hxs_nil] using hxs
          have hn0 : n = 0 := by simpa using congrArg List.length hxs0
          subst hn0
          exact absurd (Subsingleton.elim y y') (fun e => hne' (e ▸ rfl))
        | succ k' =>
          simp only [lo]
          have : 1 ≤ 2 ^ k' := Nat.one_le_two_pow
          rw [pow_succ]; omega
      simp at hc
      exact hlo hc.symm
    | cons a r =>
      rw [hxs_nil] at hr
      have hcap : NatRun (mask k) (goal k) cap (a :: r) := extend_run hr (by omega)
      rw [← hxs_nil] at hcap
      have hS0 : Sgen k cap xs PT cap 0 = xs := by simp [Sgen, StGen]
      rw [← hS0] at hcap
      exact bar_all (fun h => h) hchk cap le_rfl 0 hNcap hcap
  · exact hprop _ (List.mem_sublists.2 hsub') he (required hr)

def fw (c : List Nat) : Nat := List.foldl (fun a x => Nat.lor (Nat.shiftLeft a 64) x) 0 c
def fT : BFn 7 := fun x => (bigNat_0 : ℕ).testBit (tableIndex x)
set_option maxRecDepth 1000000 in
def rowsT : List ℕ := [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 52, 56, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 84, 88, 92, 96, 97, 98, 100, 104, 106, 108, 112, 113, 116, 120, 124]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0x40840420210, 0x1081080840420210, 0x2101080840420420, 0x2101080840840420, 0x2101081080840420, 0x2102101080840420, 0x4202101080840840, 0x4202101081080840, 0x4202102101080840, 0x4204202101080840, 0x8404202101081080, 0x8404202102101080, 0x8404204202101080, 0x8408404202101081, 0x808404202102101, 0x808404204202101, 0x808408404202101, 0x810808404202102, 0x1010808404204202, 0x1010808408404202, 0x1010810808404202, 0x1021010808404204, 0x2021010808408404, 0x2021010810808404, 0x2021021010808404, 0x2042021010808408, 0x4042021010810808, 0x4042021021010808, 0x4042042021010808, 0x4084042021010810, 0x8084042021021010, 0x8084042042021010, 0x8084084042021010, 0x8108084042021021, 0x108084042042021, 0x108084084042021, 0x108108084042021, 0x210108084042042, 0x210108084084042, 0x210108108084042, 0x210210108084042, 0x420210108084084, 0x420210108108084, 0x420210210108084, 0x420420210108084, 0x840420210108108, 0x840420210210108, 0x840420420210108, 0x840840420210108, 0x1080840420210210, 0x1080840420420210, 0x1080840840420210, 0x1081080840420210, 0x2101080840420420, 0x2101080840840420, 0x2101081080840420, 0x2102101080840420, 0x4202101080840840, 0x4202101081080840, 0x4202102101080840, 0x4204202101080840, 0x84042021017fffff, 0xfffffff000000000, 0x1ffffffffffff, 0xfffffffffffff800, 0xffffff, 0xffffffffffffffff, 0xfffc000000000000, 0x7fffffffffffffff, 0xfffffffffe000000, 0x3fffffffff, 0xfff8000000000000, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfff0000000000001, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffff0000000000, 0x1fffffffffffff, 0xffffffffffff8000, 0xfffffff, 0xffffffffffffffff, 0xffc0000000000007, 0xffffffffffffffff, 0xffffffffe0000000, 0x3ffffffffff, 0xff8000000000000f, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffff80000000, 0xfffffffffff, 0xffffffffffffffc0, 0x7ffff, 0xffffffffffffffff, 0xffffe00000000000, 0x3ffffffffffffff, 0xfffffffffff00000, 0x1ffffffff, 0xffffc00000000000, 0x7ffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffc00000, 0x7ffffffff, 0xffffffffffffffff, 0xe0000000000003ff, 0xffffffffffffffff, 0xfffffff000000000, 0x1ffffffffffff, 0xfffffffffffff800, 0xffffff, 0xffffffe000000000, 0x3ffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff], fw [0x900a805402, 0xa01201500a805402, 0x402a01500a804805, 0x402a01500900a805, 0x402a01201500a805, 0x402402a01500a804, 0x805402a01500900a, 0x805402a01201500a, 0x805402402a01500a, 0x804805402a015009, 0xa805402a012015, 0xa805402402a015, 0xa804805402a015, 0x900a805402a012, 0x1500a805402402a, 0x1500a804805402a, 0x1500900a805402a, 0x1201500a8054024, 0x2a01500a8048054, 0x2a01500900a8054, 0x2a01201500a8054, 0x2402a01500a8048, 0x5402a01500900a8, 0x5402a01201500a8, 0x5402402a01500a8, 0x4805402a0150090, 0xa805402a0120150, 0xa805402402a0150, 0xa804805402a0150, 0x900a805402a0120, 0x1500a805402402a0, 0x1500a804805402a0, 0x1500900a805402a0, 0x1201500a80540240, 0x2a01500a80480540, 0x2a01500900a80540, 0x2a01201500a80540, 0x2402a01500a80480, 0x5402a01500900a80, 0x5402a01201500a80, 0x5402402a01500a80, 0x4805402a01500900, 0xa805402a01201500, 0xa805402402a01500, 0xa804805402a01500, 0x900a805402a01201, 0x500a805402402a01, 0x500a804805402a01, 0x500900a805402a01, 0x201500a805402402, 0xa01500a804805402, 0xa01500900a805402, 0xa01201500a805402, 0x402a01500a804805, 0x402a01500900a805, 0x402a01201500a805, 0x402402a01500a804, 0x805402a01500900a, 0x805402a01201500a, 0x805402402a01500a, 0x804805402a015009, 0xa805402a7fffff, 0xffffffffffffffff, 0xfffe000000000000, 0x3fffffffffffffff, 0xffffffffff000000, 0x1fffffffff, 0xffffffffffffffff, 0x8000000000000fff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0x1fff, 0xfffffffffc000000, 0x7fffffffff, 0xfffffffffffffffe, 0x3fff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffe0000000000003, 0xffffffffffffffff, 0xfffffffff0000000, 0x1ffffffffff, 0xfffffffffffffff8, 0xffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffffff0, 0x1ffff, 0xffffffffc0000000, 0x7ffffffffff, 0xff0000000000001f, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffff00000000000, 0x1ffffffffffffff, 0xfffffffffff80000, 0xffffffff, 0xffffffffffffffff, 0xfc0000000000007f, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xf8000000000000ff, 0xffffffffffe00000, 0x3ffffffff, 0xffff800000000000, 0xfffffffffffffff, 0xffffffffffffffff, 0xfffffff800000000, 0xffffffffffff, 0xfffffffffffffc00, 0x7fffff, 0xffffffffffffffff, 0xfffe000000000000, 0x3fffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffc000000000000, 0x7ffffffffffff000, 0x1ffffff, 0xffffffc000000000, 0x7ffffffffffff], fw [0x2922931498a4, 0xc5245262931498a4, 0x8a4c526293149149, 0x8a4c526292293149, 0x8a4c524526293149, 0x8a48a4c526293149, 0x1498a4c526292293, 0x1498a4c524526293, 0x1498a48a4c526293, 0x1491498a4c526292, 0x2931498a4c524526, 0x2931498a48a4c526, 0x2931491498a4c526, 0x2922931498a4c524, 0x5262931498a48a4c, 0x5262931491498a4c, 0x5262922931498a4c, 0x5245262931498a48, 0xa4c5262931491498, 0xa4c5262922931498, 0xa4c5245262931498, 0xa48a4c5262931491, 0x498a4c5262922931, 0x498a4c5245262931, 0x498a48a4c5262931, 0x491498a4c5262922, 0x931498a4c5245262, 0x931498a48a4c5262, 0x931491498a4c5262, 0x922931498a4c5245, 0x262931498a48a4c5, 0x262931491498a4c5, 0x262922931498a4c5, 0x245262931498a48a, 0x4c5262931491498a, 0x4c5262922931498a, 0x4c5245262931498a, 0x48a4c52629314914, 0x98a4c52629229314, 0x98a4c52452629314, 0x98a48a4c52629314, 0x91498a4c52629229, 0x31498a4c52452629, 0x31498a48a4c52629, 0x31491498a4c52629, 0x22931498a4c52452, 0x62931498a48a4c52, 0x62931491498a4c52, 0x62922931498a4c52, 0x45262931498a48a4, 0xc5262931491498a4, 0xc5262922931498a4, 0xc5245262931498a4, 0x8a4c526293149149, 0x8a4c526292293149, 0x8a4c524526293149, 0x8a48a4c526293149, 0x1498a4c526292293, 0x1498a4c524526293, 0x1498a48a4c526293, 0x1491498a4c526292, 0x2931498a4c7fffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xc000000000000000, 0x0, 0x1fffffffff, 0xffffffffffffffff, 0xfffffffffffff000, 0x0, 0x3fffffffff, 0xffffffffffffffff, 0xffffffffffffe000, 0x0, 0x7fffffffff, 0xffffffffffffffff, 0xffffffffffffc000, 0x7ffffff, 0xffffffffffffffff, 0xfffffffffffffffc, 0x0, 0x0, 0x1ffffffffff, 0xffffffffffffffff, 0xffffffffffff0000, 0x0, 0x3ffffffffff, 0xffffffffffffffff, 0xfffffffffffe0000, 0x0, 0x7ffffffffff, 0xffffffffffffffe0, 0x3ffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfe00000000000000, 0x0, 0xffffffff, 0xffffffffffffffff, 0xffffffffffffff80, 0x0, 0x1ffffffff, 0xffffffffffffffff, 0xffffffffffffff00, 0x0, 0x3ffffffff, 0xffffffffffffffff, 0xf0000000000001ff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffff000000000000, 0x0, 0x7fffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xc000000000000000, 0xffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0x8000000000000000, 0x1ffffff, 0xffffffffffffffff, 0xfff8000000000000], fw [0x31c31c18e0c7, 0x63863831c18e0c7, 0xc7063831c18e18e, 0xc7063831c31c18e, 0xc7063863831c18e, 0xc70c7063831c18e, 0x18e0c7063831c31c, 0x18e0c7063863831c, 0x18e0c70c7063831c, 0x18e18e0c7063831c, 0x31c18e0c70638638, 0x31c18e0c70c70638, 0x31c18e18e0c70638, 0x31c31c18e0c70638, 0x63831c18e0c70c70, 0x63831c18e18e0c70, 0x63831c31c18e0c70, 0x63863831c18e0c70, 0xc7063831c18e18e0, 0xc7063831c31c18e0, 0xc7063863831c18e0, 0xc70c7063831c18e1, 0x8e0c7063831c31c1, 0x8e0c7063863831c1, 0x8e0c70c7063831c1, 0x8e18e0c7063831c3, 0x1c18e0c706386383, 0x1c18e0c70c706383, 0x1c18e18e0c706383, 0x1c31c18e0c706386, 0x3831c18e0c70c706, 0x3831c18e18e0c706, 0x3831c31c18e0c706, 0x3863831c18e0c70c, 0x7063831c18e18e0c, 0x7063831c31c18e0c, 0x7063863831c18e0c, 0x70c7063831c18e18, 0xe0c7063831c31c18, 0xe0c7063863831c18, 0xe0c70c7063831c18, 0xe18e0c7063831c31, 0xc18e0c7063863831, 0xc18e0c70c7063831, 0xc18e18e0c7063831, 0xc31c18e0c7063863, 0x831c18e0c70c7063, 0x831c18e18e0c7063, 0x831c31c18e0c7063, 0x863831c18e0c70c7, 0x63831c18e18e0c7, 0x63831c31c18e0c7, 0x63863831c18e0c7, 0xc7063831c18e18e, 0xc7063831c31c18e, 0xc7063863831c18e, 0xc70c7063831c18e, 0x18e0c7063831c31c, 0x18e0c7063863831c, 0x18e0c70c7063831c, 0x18e18e0c7063831c, 0x31c18e0c707fffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffe000000000, 0x0, 0x0, 0x0, 0x3fffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffff8000000000, 0x0, 0x0, 0x7ffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffe0000000000, 0x0, 0x0, 0x0, 0x3ffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffff80000000000, 0x0, 0x3ffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffff00000000, 0x0, 0x0, 0x0, 0x1ffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffc00000000, 0x0, 0x1ff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff800000, 0x0, 0x0, 0x0, 0xffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffe000000, 0x0, 0x0], fw [0x3e03e01f00f8, 0x7c07c03e01f00f8, 0xf807c03e01f01f0, 0xf807c03e03e01f0, 0xf807c07c03e01f0, 0xf80f807c03e01f0, 0x1f00f807c03e03e0, 0x1f00f807c07c03e0, 0x1f00f80f807c03e0, 0x1f01f00f807c03e0, 0x3e01f00f807c07c0, 0x3e01f00f80f807c0, 0x3e01f01f00f807c0, 0x3e03e01f00f807c0, 0x7c03e01f00f80f80, 0x7c03e01f01f00f80, 0x7c03e03e01f00f80, 0x7c07c03e01f00f80, 0xf807c03e01f01f00, 0xf807c03e03e01f00, 0xf807c07c03e01f00, 0xf80f807c03e01f01, 0xf00f807c03e03e01, 0xf00f807c07c03e01, 0xf00f80f807c03e01, 0xf01f00f807c03e03, 0xe01f00f807c07c03, 0xe01f00f80f807c03, 0xe01f01f00f807c03, 0xe03e01f00f807c07, 0xc03e01f00f80f807, 0xc03e01f01f00f807, 0xc03e03e01f00f807, 0xc07c03e01f00f80f, 0x807c03e01f01f00f, 0x807c03e03e01f00f, 0x807c07c03e01f00f, 0x80f807c03e01f01f, 0xf807c03e03e01f, 0xf807c07c03e01f, 0xf80f807c03e01f, 0x1f00f807c03e03e, 0x1f00f807c07c03e, 0x1f00f80f807c03e, 0x1f01f00f807c03e, 0x3e01f00f807c07c, 0x3e01f00f80f807c, 0x3e01f01f00f807c, 0x3e03e01f00f807c, 0x7c03e01f00f80f8, 0x7c03e01f01f00f8, 0x7c03e03e01f00f8, 0x7c07c03e01f00f8, 0xf807c03e01f01f0, 0xf807c03e03e01f0, 0xf807c07c03e01f0, 0xf80f807c03e01f0, 0x1f00f807c03e03e0, 0x1f00f807c07c03e0, 0x1f00f80f807c03e0, 0x1f01f00f807c03e0, 0x3e01f00f807fffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffc000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x7ffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffc0000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x3ffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffe00000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1ff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0], fw [0x3ffc001fff00, 0x7ff8003ffe000ff, 0xf0007ffc001ffe00, 0xfff8003ffc001ff, 0xf0007ff8003ffe00, 0xfff0007ffc001ff, 0xe000fff8003ffc00, 0x1fff0007ff8003ff, 0xe000fff0007ffc00, 0x1ffe000fff8003ff, 0xc001fff0007ff800, 0x3ffe000fff0007ff, 0xc001ffe000fff800, 0x3ffc001fff0007ff, 0x8003ffe000fff000, 0x7ffc001ffe000fff, 0x8003ffc001fff000, 0x7ff8003ffe000fff, 0x7ffc001ffe000, 0xfff8003ffc001fff, 0x7ff8003ffe000, 0xfff0007ffc001ffe, 0xfff8003ffc001, 0xfff0007ff8003ffe, 0xfff0007ffc001, 0xffe000fff8003ffc, 0x1fff0007ff8003, 0xffe000fff0007ffc, 0x1ffe000fff8003, 0xffc001fff0007ff8, 0x3ffe000fff0007, 0xffc001ffe000fff8, 0x3ffc001fff0007, 0xff8003ffe000fff0, 0x7ffc001ffe000f, 0xff8003ffc001fff0, 0x7ff8003ffe000f, 0xff0007ffc001ffe0, 0xfff8003ffc001f, 0xff0007ff8003ffe0, 0xfff0007ffc001f, 0xfe000fff8003ffc0, 0x1fff0007ff8003f, 0xfe000fff0007ffc0, 0x1ffe000fff8003f, 0xfc001fff0007ff80, 0x3ffe000fff0007f, 0xfc001ffe000fff80, 0x3ffc001fff0007f, 0xf8003ffe000fff00, 0x7ffc001ffe000ff, 0xf8003ffc001fff00, 0x7ff8003ffe000ff, 0xf0007ffc001ffe00, 0xfff8003ffc001ff, 0xf0007ff8003ffe00, 0xfff0007ffc001ff, 0xe000fff8003ffc00, 0x1fff0007ff8003ff, 0xe000fff0007ffc00, 0x1ffe000fff8003ff, 0xc001fff0007fffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffff8000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x3ffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffffe00, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0], fw [0x3fffffe00000, 0x7fffffc000000ff, 0xffff8000001fffff, 0xf0000003fffffe00, 0x7fffffc00000, 0xffffff8000001ff, 0xffff0000003fffff, 0xe0000007fffffc00, 0xffffff800000, 0x1ffffff0000003ff, 0xfffe0000007fffff, 0xc000000ffffff800, 0x1ffffff000000, 0x3fffffe0000007ff, 0xfffc000000ffffff, 0x8000001ffffff000, 0x3fffffe000000, 0x7fffffc000000fff, 0xfff8000001ffffff, 0x3fffffe000, 0x7fffffc000000, 0xffffff8000001fff, 0xfff0000003fffffe, 0x7fffffc000, 0xffffff8000001, 0xffffff0000003fff, 0xffe0000007fffffc, 0xffffff8000, 0x1ffffff0000003, 0xfffffe0000007fff, 0xffc000000ffffff8, 0x1ffffff0000, 0x3fffffe0000007, 0xfffffc000000ffff, 0xff8000001ffffff0, 0x3fffffe0000, 0x7fffffc000000f, 0xfffff8000001ffff, 0xff0000003fffffe0, 0x7fffffc0000, 0xffffff8000001f, 0xfffff0000003ffff, 0xfe0000007fffffc0, 0xffffff80000, 0x1ffffff0000003f, 0xffffe0000007ffff, 0xfc000000ffffff80, 0x1ffffff00000, 0x3fffffe0000007f, 0xffffc000000fffff, 0xf8000001ffffff00, 0x3fffffe00000, 0x7fffffc000000ff, 0xffff8000001fffff, 0xf0000003fffffe00, 0x7fffffc00000, 0xffffff8000001ff, 0xffff0000003fffff, 0xe0000007fffffc00, 0xffffff800000, 0x1ffffff0000003ff, 0xfffe0000007fffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffc0000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]]
def NN : ℕ → ℕ
  | 4 => 4
  | 5 => 86
  | 6 => 363
  | 7 => 457
  | 8 => 79
  | 9 => 1
  | _ => 0
def HTl4 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xe40fc6cbe27cec09, 0x4829b5e907b35fba]]
def HTl5 : List ℕ := [fw [0xc4ef92dbc39596d9, 0xbfa3c7e4bc411582, 0xbaff982ab8944497, 0xb6c7e642b5977125, 0xb219cd0db0de261e, 0xafa77d72ab9f8b62, 0xab4fb18ba63a7020, 0x9dd509ce9d26a212, 0x9b3bbcf399f98dff, 0x97ef832593bd21b8, 0x918aa9738dddd689, 0x8db9f9978c036dc0, 0x8ac7ede7895c51b6, 0x88ad734e88642366, 0x8710f1c885317506, 0x83f55923833c8392, 0x832d8dd880fd239f, 0x7f2070af7d5b7041, 0x795792c972b831f6, 0x7119f42a64f82d88, 0x649c5d44609791a7, 0x5e3e68695ce159a3, 0x5ac566c44525e41b, 0x44325318430aa9ad, 0x3d219eef387c8e91, 0x30a39dfb2fa141c1, 0x2adbdd0b26d72c5f, 0x1dc8123a18480b1a, 0x15ed940512ee7dac, 0x10e2eeff0ccc592a, 0xc9b01860ad3dd9c, 0x7c7672c07462361], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfed56590fe7ffb24, 0xfdc053ddfac4ed40, 0xf95ecfe5f73a3923, 0xf4859f40f1b76298, 0xef961d53ef2aeb8d, 0xe8e659bcddbf1b2d, 0xdd707249dce7e1b5, 0xdaeaa234d5773dd1, 0xd4b345e6cc79c3ef, 0xcb3e4416c95b2b2e, 0xc7eed114c733288f]]
def HTl6 : List ℕ := [fw [0x2e53ca8c2c0128fe, 0x2befa0d92bbdb55e, 0x2b8c51172aa357c1, 0x2a82358529c6cbae, 0x298cc7c0285d9494, 0x27e103c1264c8b9d, 0x24992ac7245783ee, 0x23b52b86239be776, 0x232d3bf422afb406, 0x224f0e2b222c198e, 0x21c45e6b21bc45a1, 0x212e72ca20df3d52, 0x2088e90d1ddc19ac, 0x1b7dd470191c574d, 0x18b91dc318afb634, 0x180199ea17b6b37f, 0x175b826d172b5129, 0x16a79de816509624, 0x15ed940515790fa7, 0x153d827d1494ada9, 0x131c35c9120a07a2, 0x11cbd3fc10d99fc5, 0x10ce87c90f92bf09, 0xf73826a0e02f419, 0xdac5fc10cfd8159, 0xc70dfe80c300262, 0xc2013130bc20180, 0xb9ecc280ae57d0b, 0x6aa16de061fe07a, 0x5d81ffb04e76c46, 0x318e9ac01ab7e4c, 0xb47630006ffe73], fw [0x5a2fbdce5a190c94, 0x5a136529591f5c2d, 0x57202fd25671516a, 0x55ce80395496a37b, 0x5459694354374a6b, 0x53fa3bdf53cd243e, 0x5336516f52fbe5d0, 0x52bfe58f5278b86f, 0x5071115f501c0927, 0x4dd6f44f4c70d6f4, 0x4c475c754bff113e, 0x4b7073da4b1f4e5d, 0x4a6daf62493fa0e6, 0x48fcfc53485d65bd, 0x480f1d7f4804210d, 0x47e5a4e447a21056, 0x4791c353476bf797, 0x46aa250b44eee4d0, 0x43b754cc438e1eaf, 0x429103df41a482c9, 0x4138495b4114631d, 0x40a942f0407c1012, 0x40344ee2402aaec7, 0x3d9109df3bf860cb, 0x39a30caa374a677f, 0x3670df87358b3fc7, 0x3539d15434408268, 0x332e6188321ebd1b, 0x320a0e9431a7f2e4, 0x30d68d582ff9e8c4, 0x2f343bb92e5cbd9a, 0x2e5b6fc32e5509a6], fw [0x8584288084c627f5, 0x836e6a8682c1a828, 0x818d4816809314c6, 0x7fddab297f8bed89, 0x7f15cebb7f14fb4b, 0x7f0ff39e7dd97b72, 0x7daeddf07d8957e1, 0x7c735e177963697e, 0x7914c92c78ce38f8, 0x76ac442775de3be9, 0x75c471157560aef2, 0x7531856f7474250c, 0x73fe4e3c73422e30, 0x71fc991671f4bb6d, 0x7192a4d170d3dd8e, 0x7024ff266f8992dd, 0x6d6cd3046d5df7b5, 0x6d3667c76c2e10bf, 0x6bfae7ee6b5a1224, 0x6b3579186b158879, 0x684341706829f1cf, 0x678cedcb67644304, 0x67038fbd66cb2c4d, 0x6611dd3064d2fc19, 0x6296c6cb6249ba88, 0x6137efc06030dc26, 0x5ffc6fe75fc4de7e, 0x5fad08905f8d9f65, 0x5e33c1a95d81fb11, 0x5d1a27de5cf2161d, 0x5cd344095bd1f5f5, 0x5b7dd7b35a720447], fw [0xaa690df3a9a49c11, 0xa96cabcea78293f3, 0xa64e17f0a64bae82, 0xa5dce2aba59f3988, 0xa4eed0d2a3ceac17, 0xa3b91f5ba2109bbc, 0xa0a5ae009f96a6f1, 0x9f7104369f3b5ad5, 0x9ec225ce9e8196ef, 0x9d7915249c981920, 0x9ba870379b702e5d, 0x9b5c99479b2da687, 0x9b0306c79a4d367b, 0x997958bf993f9b45, 0x98cf722a97353d88, 0x96e68df296515dd2, 0x961cb0b794fd4c48, 0x94ef304194ada09a, 0x9433e8ce93a8e261, 0x937022c1935dfcda, 0x932db81492e79fc9, 0x92b370f79254cc76, 0x915974f590eb0f8c, 0x9033a5f98faf8fb3, 0x8fa9f8308ed21242, 0x8db9f9978cc92935, 0x8bb81e638ad9feb1, 0x89ddcac089a81ef3, 0x8987cfe889735282, 0x8966e4eb896089d7, 0x88f330a788cce476, 0x8866872a864e40d6], fw [0xdc280c6cdbbf7a58, 0xdb0b1b3cdb04455b, 0xdae3b3d8da5edf9d, 0xda07e6cfd9aa4959, 0xd8797267d6bf9072, 0xd6618d34d62cfb28, 0xd58b4543d5773dd1, 0xd4dbaa0bd3a40e43, 0xd26d280fd08d0f17, 0xd06d774bd05de594, 0xcf7738ffcc43d940, 0xcb50c677cb0d636c, 0xc9e92dcbc9c433a9, 0xc9c1ce5dc8dcdd59, 0xc888cb5cc82e7f8d, 0xc75ab7b3c722ae01, 0xc712ccc4c6bb1132, 0xc60efd0dc5ca3900, 0xc45f6d8dc293d49e, 0xc1b43de2c171acf5, 0xc0362d1cbd8259d3, 0xbc4f22a0bbbf0875, 0xbb62fff5bab5354f, 0xba6f10f7b96021ce, 0xb6aa37d8b4a1d2a1, 0xb489588ab3e11a91, 0xb3a998b1b2d941b9, 0xb24c8ff7b22668d4, 0xb19db18fafa77d72, 0xaf39d227adfd0653, 0xace8962bac671eb3, 0xab0d22b1aaabbfd1], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffbf96ed, 0xff40eeeaff39a0ac, 0xfefb0c3cfec4b67b, 0xfb0b4131fa7fae5d, 0xfa7e3bfff797e615, 0xf7083ffcf5ccc023, 0xf5958c33f567b671, 0xf4128d59f3b89cd1, 0xf2fc9435f2bbc7a4, 0xf22d2023f1488528, 0xf0a71a79ee692294, 0xeddfd11cedca961c, 0xecbfeba6ec85d51a, 0xec529920eb868950, 0xeae1c879ea4ac0e0, 0xe742010fe6bb70fa, 0xe60be931e6065ed6, 0xe56db891e4e79fad, 0xe3ac1fd4e2bd1b1d, 0xe23c7918e1e15915, 0xe0d65bbde0cc00a1, 0xe0875d13dc6e58c0]]
def HTl7 : List ℕ := [fw [0x2820cec828092d66, 0x27a23a9f274c41b6, 0x26cdad8d26372985, 0x2613ed1a2554b7bb, 0x23925e552387f819, 0x225a819721b8501f, 0x1fda8ebb1eee8877, 0x1da8ee271d9b1109, 0x1cc89cc61afc1ec6, 0x1af857381ac993a5, 0x1a38c36e1a094de3, 0x193451f617ae0ae5, 0x1787886516a0b3a5, 0x16728b0c16426aba, 0x15b081f21585c284, 0x1565ee721555a16f, 0x1533f11f14d6aa15, 0x14cb89951427cbad, 0x132da561120a07a2, 0x117b32e81159c6c9, 0x10eed4d410ce87c9, 0xfd5206c0f588f99, 0xf2a0cbc0f00935a, 0xe969b8d0e840287, 0xe6d210c0e3a4b67, 0xdee8ce30d5ebecf, 0xd036c260b13734e, 0xae57d0b0a3ee63c, 0xa0f792b09609ac3, 0x8d5c8a0075d37ad, 0x5e58d9604df3377, 0x2f8251500d9c85e], fw [0x4833bcaf47052b3d, 0x45a2ba50454f5ace, 0x44f986e944d2c9fb, 0x44b1c86d445a8c37, 0x4448be4e43cf434c, 0x43a21a0543216d97, 0x42e41e9241e990d9, 0x40ddb10540ae23c9, 0x408dadb0407c1012, 0x4010a39c3ed65a81, 0x3e7247143df5b641, 0x3dab85b23d460c11, 0x3cec834f3c717eff, 0x3c0e89de3c0e2f53, 0x3b904d403b82774c, 0x3b39a2413aa86c83, 0x3a35ee6939b099f6, 0x3987831a391865e5, 0x374580f536146e00, 0x35d57baa349852a9, 0x3410190933e177e1, 0x33c9d75633067310, 0x32e7ffb232acc6bb, 0x311675af30a88554, 0x304e66a22f3ec235, 0x2f2a13ae2eb91bfe, 0x2e5b6fc32dfc304e, 0x2d7d9c252d517d81, 0x2d19edde2cf1724b, 0x2be68f172b74dbf3, 0x2b73cfa62b45d92d, 0x296bcc6b28ddba78], fw [0x6e1c70956be332b9, 0x6b5ae1546aab55fb, 0x6a566ce169a1e850, 0x6999813169419872, 0x692b6079691aed08, 0x6894295b68623a14, 0x66d7082665a68301, 0x65a2fc596309db68, 0x61cfc4646185265a, 0x612aa44a6121daf6, 0x60ffc5e860584ace, 0x601154855f45539e, 0x5e57f4da5db6c2d6, 0x5d9e1e325d9b092a, 0x5d55c7c15d1c7501, 0x5c8ff9275c136854, 0x5b7dd7b359f34923, 0x59cc074c5991a7b3, 0x589ddccd57ce4c09, 0x5792096157202fd2, 0x56bdf5705671516a, 0x563f614753b72d7d, 0x5252f5f9524028b8, 0x51ed6484514dd2d5, 0x50d142025069eb3a, 0x503f61654f0fef38, 0x4ec5980e4e6b0275, 0x4d9116794c8c25b7, 0x4c26182e4b4bbbb7, 0x4b1f4e5d4ab72930, 0x4a2fd7d14967618f, 0x491f165848b9fd23], fw [0x8d4e28f68bf2ee69, 0x8b30ab338ad9feb1, 0x8a00e4cc88d8237d, 0x88c9080e88a2858d, 0x887ddda6875d78d6, 0x86808ef186723952, 0x863f459f862b52a7, 0x8619077384d92844, 0x8434fb618390fcf5, 0x813f2c3180f55bbe, 0x80b0ea387ebebe7a, 0x7ead4d307dea3611, 0x7d86e1bc7cfdb043, 0x7cabf2a37c91b058, 0x7c7f659f7c2ff8b8, 0x7b7814b57b6f9b9e, 0x7b06eee07af30acb, 0x7ad588b27a73c14b, 0x7a129e827a11f75a, 0x7a00fba078b7abd4, 0x78327fb9782cec0f, 0x777dea0d76adee80, 0x75a251e575989333, 0x7531856f74dba783, 0x746e7fd07460b21b, 0x745d135a73d5cf19, 0x7396ad9172fb06e8, 0x72e4762f72c04673, 0x72518a8971942a26, 0x718869b5717cfd77, 0x71769eac70cdb805, 0x6ea5ca306e8437c0], fw [0xb63b5701b4395a27, 0xb3ca3cf2b29fa66f, 0xb29f308ab1f63ab6, 0xb0fc2fa4b094021b, 0xb04fc314b04ad837, 0xaee38da2ad09ce01, 0xacb81fb3acada29a, 0xac3111c7ac1140c7, 0xab9d13e2ab7222c1, 0xaaf591eeaaabbfd1, 0xa972af5aa92e2647, 0xa8e08743a7ebf57c, 0xa7cbc4eba7a8aa85, 0xa6c4a12ba6b075a3, 0xa580c030a4a2990d, 0xa3ceac17a3c26374, 0xa20ed5eca0eeb131, 0xa0be0a19a04cd189, 0xa031062b9ff2d285, 0x9ed04a509ece7a2a, 0x9e827ae49dd18589, 0x9bb620339b6d2644, 0x9a627fe998fb328a, 0x98e07d48981559e0, 0x97a88b9a96c956bb, 0x965fa05f95ef7744, 0x95624e8e9406930c, 0x93bb49fa933cb5d1, 0x92d0022392b370f7, 0x91e099cb915974f5, 0x8e03380d8dc691f9, 0x8d897cd58d63b375], fw [0xd2d3cb5ad2ab4a5d, 0xd1fbaf25d002a03f, 0xcfc081e0cf8d2d29, 0xcf7943e9cf039630, 0xce850207cda89774, 0xcd7deaaecd1818e1, 0xcd04cd06cca95d9c, 0xcb931acbcaf61d35, 0xcad5135fcaa5ee4f, 0xca58828cc8f042f3, 0xc8c96f0bc89bf749, 0xc888cb5cc84cde38, 0xc844a0c2c82d6886, 0xc790616dc75ad42d, 0xc722ae01c70932e5, 0xc62bd9f3c6136641, 0xc54e84a7c5472570, 0xc4f950f6c47abccd, 0xc407c1edc3bdd11d, 0xc17f72a7c13096d7, 0xc119ccaac0aae595, 0xc08d64cbc07dc073, 0xc053a040c002bbb8, 0xbf0c6344bea50cda, 0xbdd4c65fbc4e3b1b, 0xbbd5665dbaa25eed, 0xba007f45b9e4b3e7, 0xb9cdd1dbb928be49, 0xb8e2ede4b8ca564a, 0xb7d53a69b762a171, 0xb6fefbfdb6b88125, 0xb6b7e7d4b6aa37d8], fw [0xf9715e3ff938274f, 0xf8f2ca16f845ff04, 0xf79fb377f70e2246, 0xf6cb2665f63a5ab0, 0xf62172abf5a4e1d8, 0xf5027df2f36b5966, 0xf1792bb0f15fc58d, 0xf01c994fef5d6e0e, 0xeeb64cadedc71f93, 0xedafe4b2ecf1825c, 0xec11ea01eb8927ae, 0xe912d4e9e6e685dd, 0xe67003e4e60be931, 0xe5f93565e511cfd3, 0xe46132fde428d379, 0xe424da2ae3ddad6b, 0xe320c1bbe2f0f6bb, 0xe2a22d92e28dbdab, 0xe1d20917e14ab917, 0xe125afe3e1151d67, 0xe0cc00a1e0a91f10, 0xe096893ede54e3ee, 0xddec05bbdced4cab, 0xdc6402c5dc08971e, 0xdb41f57eda5edf9d, 0xda3de448da1e8e3f, 0xd9c3a743d8edcae0, 0xd8e6b181d8e30e66, 0xd8c7e5b0d8c01100, 0xd882059dd83c4f68, 0xd7ab31a8d720bdfb, 0xd5117795d3594c34], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff9c7961, 0xfe328a50fe0e97b1, 0xfd7b14fdfc60f404, 0xfc59a5c6fc1b1156, 0xfa6c5930fa2e49ef]]
def HTl8 : List ℕ := [fw [0xcc239b4aca381dfb, 0xca24d220c8b31fe5, 0xc816224fc2672a8a, 0xbf0c6344bd22c0d2, 0xb704b901b482a68b, 0xb3d7eceeb3ca3cf2, 0xb35b5c1baf163fd0, 0xac0392bca9d824cd, 0xa7cbc4eba64e2b61, 0xa0eeb1319d510b45, 0x9af18aa394c890b4, 0x85c28aa783390c8d, 0x8155007b80b1020f, 0x7e5f314b782cec0f, 0x72518a8971fbac9d, 0x717cfd776dedbd1f, 0x6ba43cda6121daf6, 0x5eefc97e5b7dd7b3, 0x589ddccd50d73297, 0x4f72fb134f602dd2, 0x4d5f667f4b8b078f, 0x43a21a0531b857c3, 0x2d517d812b45d92d, 0x2b1c35682894e10d, 0x268bd185246c46d0, 0x23925e55225a8197, 0x1ed85539193451f6, 0x18185c5216545710, 0x14a78d7f13626fd4, 0x12a5c79e1275a689, 0xf2a0cbc0e6d210c, 0xdee8ce30b8d2626], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffff6916359, 0xf6582c69f62172ab, 0xf5a4e1d8f15fc58d, 0xee9930cae148d893, 0xe144df44e040c6d5, 0xe010fbd5de352281, 0xddec05bbd75de962, 0xd5e7eacacc994903]]
def NB : ℕ → ℕ
  | 4 => 1
  | 5 => 2
  | 6 => 6
  | 7 => 8
  | 8 => 2
  | _ => 0
def HB : ℕ → ℕ
  | 4 => 0x7b35fba
  | 5 => 0xc733288f07462361
  | 6 => fw [0xdc6e58c0aaabbfd1, 0x864e40d65a720447, 0x2e5509a6006ffe73]
  | 7 => fw [0xfa2e49efd3594c34, 0xb6aa37d88d63b375, 0x6e8437c048b9fd23, 0x28ddba7800d9c85e]
  | 8 => 0xcc9949030b8d2626
  | _ => 0
def HT (s b : ℕ) : ℕ :=
  match s with
  | 4 => HTl4.getD b 0
  | 5 => HTl5.getD b 0
  | 6 => HTl6.getD b 0
  | 7 => HTl7.getD b 0
  | 8 => HTl8.getD b 0
  | _ => 0
def PTl4 : List ℕ := [fw [0x2e341002a3, 0x3000153300009342]]
def PTl5 : List ℕ := [fw [0x13c312013833101, 0x3210000513500137, 0x30400be350000233, 0x15a340005f3420, 0x593400001301006, 0x2500024340005f3, 0x2010610000ce351, 0x1b10400da32100, 0xe733100f03400059, 0x3500106603003f33, 0xb335000b13400, 0xcd1000086251002, 0x635200ea35000e13, 0x300463400084204, 0x15c35000cd70100, 0x2435000ac2500056, 0x3500036215001b10, 0x300b135000703500, 0xad340001b641001, 0xf350006c350002a3, 0x4000b93130052254, 0x3521500e535000, 0x2d340001b10200f0, 0x3500115341001135, 0x42312001b0000, 0xde2500010254009, 0x7350002e331002d3, 0x50000425400b3320], fw [0x1c350001, 0x833100f335000143, 0x420011342009c350, 0x1b100012b34000, 0x6e205013210200cd, 0x10300da350001130, 0x200cd10400283400, 0x33010159304000, 0x2350000034001061, 0x2002a350002a330]]
def PTl6 : List ℕ := [fw [0x1a613011a26000, 0x30350001a1020086, 0x2060146351001610, 0x2009610000c82160, 0x6b331006a342006, 0x72600009102013b2, 0x60140714005e342, 0x6036000be22600, 0x8826000d720600eb, 0x31200592200163b5, 0x1a660200312260, 0x2e2650038260009, 0xa220002f2060098b, 0x1000782610041302, 0x56260019226000, 0x93302006f2600085, 0x34001b8220001733, 0x9d206004b1000, 0x132650028330012, 0x1725000d26500cf2, 0x60005e26000fc100, 0x1a100009671200, 0x1610000f1230007f, 0x2060096103005f26, 0x9000010f3300, 0x303600001265002, 0xe3310182260001a6, 0x301852600025261], fw [0x1520600f626000, 0x910100952650061, 0x301001c21000be33, 0xbc33000392600, 0x163b400023202010, 0x6100000965301067, 0x5010410001a3260, 0x8926500fc75001, 0x6910500d42600082, 0x226008126500ae34, 0x522000f13320, 0xd22600060350009, 0x6702004b10200cd2, 0x6000ee3320079351, 0x79265007320600, 0x167050085b200079, 0x361002d360017c26, 0x16820201407120, 0x96040097340006, 0xe00000b326000953, 0x210017220005c265, 0x15b330008b36000, 0x7126000ea216012c, 0x7120032260002724, 0x10027251004d2650, 0x1066020063260004, 0x7265008d20101217, 0x2300002100148206], fw [0x2e341009660400, 0x5a26001c826000e9, 0x26500a1202002035, 0x100e526500f62040, 0x1a705001a101001, 0x6704001a604004b1, 0x100166030021260, 0x85740009670500, 0x4b65300fc64100c9, 0x2650033206003f22, 0x1002726100203010, 0x1333300106704014, 0x626000c320600981, 0x1007b261018e100, 0x15233000f036000, 0x1a10400032600016, 0x1030197712011633, 0x1a70101046030, 0x1132060063361016, 0x31000147260010b2, 0x6000091040085102, 0xda360016960300, 0x1a10500097020016, 0x104018e704012921, 0x600d334001353200, 0xcb331008b35000e, 0xd3300016b150085b, 0x5000022010099265], fw [0xfc743012526500, 0x6e70201222650098, 0x1040085103000970, 0x50096105011f2650, 0x2023100fc10401a, 0x52600111260006e1, 0x9865201a6603, 0x9661300a020201, 0x34260001a702006e, 0x10400c2230001670, 0x20098a2001333320, 0x85104001b26000d, 0x1650010c26500ec2, 0x60010a2650009100, 0x1610500fc74001, 0x443300085b40004b, 0x6030169604008565, 0x100fc65100f03500, 0xc0330008e210005, 0x12060002302018c2, 0x600091050188206, 0x6e105016375000, 0xfc254004b70200fa, 0x265004332000b526, 0x136260004b1040, 0x1503500045206001, 0xa7230098b50006b2, 0x600da35000bd360], fw [0x18350009610100, 0x27201000426000b7, 0x206002d32000fc10, 0x3002030300cc2600, 0x169100010470501a, 0x1330002036101633, 0x4000c22500005350, 0x121b3000df20600, 0x8510500d110300b8, 0x2600019206013436, 0x1008a20601622650, 0xf226001a610001c, 0x6350000970101217, 0x4000167520030210, 0x1697140098b4001, 0x3260006e10100d1, 0x104004b70500a626, 0x975200091030, 0xd16520121720005, 0xd260016971301443, 0x4000522600140710, 0x9f103016374000, 0xee33001a9350004b, 0x10501a4206009810, 0x3011926000961040, 0x1633500079331000, 0x9603001670101061, 0x100d1715009f104], fw [0x14a321002034, 0x1010f36001211040, 0x54204006c26000d, 0x11050098a3001713, 0x20006e712006e103, 0xab206016d31200, 0x6821601046040121, 0x105001122000d161, 0x431200223160, 0x197b20002b260008, 0x5100005026001041, 0x400223010091260, 0x54206006e70501, 0x637020074220009c, 0x30200fc102014436, 0x4b75200492600, 0x18e70500d1714000, 0xe260000a260009f1, 0x501041050098105]]
def PTl7 : List ℕ := [fw [0x2102000310500, 0x110100021010001, 0x105000ca60003036, 0x15b50000d0000, 0x4a100000c000000, 0xa6130031370000f2, 0x600018206004a660, 0x2b370002d74000, 0x261200072700034, 0x7510027270000820, 0x7000366200072760, 0x21b40001e101000, 0x6276002476500052, 0x7600043600004276, 0x24761000a10000, 0x4b6040012a600012, 0x6030003265000437, 0x1e66000246640, 0x12650023764002, 0x3763000300000217, 0x65000d6620021764, 0x270002f75100, 0x1000000c6620021, 0xb100023662004b20, 0x6002166300021000, 0x44270000a603002, 0xd752004c604001cf, 0x5002f1030024660], fw [0x2a370001310200, 0x22270002f7640012, 0x102000f371002d72, 0x3910500027060, 0xc7600006260000, 0xd7640030370000c7, 0x6400192600009360, 0x2f663004c20600, 0xd602003e2600004, 0x372002d764003910, 0xd10100412600, 0xd106001cf04000, 0xc1010013b5000151, 0xc106001ce03, 0x31360002d66300, 0x4366000341040007, 0x260002f660001366, 0x300142210021a600, 0x4c6030012663000, 0xd704000a10200383, 0x600038370003c360, 0x7230000724000, 0x4360200037540024, 0x2600002715000175, 0x30013000002f1040, 0x93700047370000, 0xa714000360200120, 0xf2760003101], fw [0x2f650000d65200, 0x1ce01000c6520003, 0x103001d370000210, 0x4003b26000037600, 0x11020047360000, 0xa1050003750000d1, 0x4ba06000da06, 0xa615000a66300, 0x162700006270001c, 0xf020018207001726, 0x1360300031040, 0x2d7500010207000, 0x2105001510200011, 0x300397650039764, 0x22100001b0400, 0x2d760001cf010000, 0x3100039663002b34, 0x1c10000026630, 0x12260002d101001, 0xa2760019276000a7, 0x13001f3600034764, 0x347630039a6000, 0x17276000a7060013, 0x6600002713003634, 0x3127100156610, 0x53700015260001, 0xce040021a2000293, 0x60002b3500049370], fw [0xd606001565100, 0x21101002d320000d, 0x7610030350000c76, 0x1000a61200131010, 0x247020003712001, 0x2104000a705001eb, 0x50001cf53000a604, 0x2714001cf5100, 0x1cf41001eb40001e, 0x764000d103002d10, 0xe370000c1030, 0x43400037250001, 0xce05001310400031, 0x27050019371, 0x34760004376400, 0x1e10200121050045, 0x3700002604001e10, 0x60012100001f3700, 0x113020021a30004, 0x3663001365300037, 0x51001c1010002712, 0x4ab40000a10400, 0x175100372700004, 0x3620040370002b33, 0xd104001b1000, 0x7250000c104001, 0xb105002e370001cf, 0x31000ca30001ce42], fw [0xa715001927000, 0x1b1020013105000d, 0x705000a614004d37, 0x12101001e1040, 0x12702001c503001, 0x5b40001ce4100263, 0x7200037640039660, 0x1cf03000176400, 0x1763001c104001e, 0x651001cf54000d10, 0x50003663001b1030, 0xc1050030330000, 0x16620020260003c3, 0x5001c652000a702, 0x47350000422000, 0xcb400037260001c, 0x401001eb20002a36, 0x15103000a1060, 0x1ce12004ca06004, 0xc100000176000027, 0x2004a7020048207, 0x1ce43002176000, 0x23640003b2500034, 0x7500030340000210, 0x6000110400151040, 0x392600023753001, 0xc705000536000396, 0x300236600013100], fw [0x3b270000435000, 0x20240000d6030003, 0xa65002db20000261, 0x600026100001a650, 0x3e2700023102001, 0xcf42001c40500211, 0x3001c502001cf32, 0x13765001c50000, 0x1376400151050012, 0x7610033207001c70, 0x40012765001ea300, 0x16206001e762000, 0xf3610013260003e2, 0x5000436500013661, 0x2d730001ce3200, 0x276200017410012, 0x6640001665002310, 0x30021b50000cb100, 0x21104004b603002, 0x46530020270001ce, 0x51001b750001ce02, 0x4b606001e10300, 0x4b10000236410023, 0x650001c501002165, 0x20036370002b3600, 0x15b200036330001, 0xce31002826000293, 0x70000a716001c103], fw [0x2613000a61600, 0x15101000d6630023, 0x104000c663002110, 0x5000d765001b7640, 0x1b763000c765004, 0xc6060002615001a2, 0x70002d1040024100, 0x1e100000530500, 0x1260400172700024, 0xa600043b10001566, 0xf270001e1050, 0x1c7010001750003, 0xc3700013702000a7, 0x12001ce530003653, 0x2614000a10100, 0x165200363500012, 0x7120011270001576, 0x50002716001c1050, 0x157640001754000, 0xca20001b10400363, 0x6000156630012660, 0x28270000d20600, 0x1c4040003761000c, 0xb500039602000310, 0x60001761001cf430, 0x37361004ab50002, 0x460300011060013b, 0x4000412700024104], fw [0x1270500352070, 0x26030024105000, 0x4330002a350002d1, 0x300246040003652]]
def PTl8 : List ℕ := [fw [0xe650000f3100, 0x40400005010000, 0xf210000e21000075, 0xe4000005000, 0xe200000f64000, 0x1020000f630000e, 0x6200005020000e30, 0x1030000f4300, 0x64100004000000, 0xe010000e320000e6, 0xf420000f520, 0xf400000f30000, 0x75300001000000f, 0x5000001050000f20, 0xe31000066100, 0xe6300002650000, 0x402000050, 0x40000f610000f410, 0xf510000651000, 0xf65000065200007, 0x540000f530000f62, 0x503000050500, 0x76000001060000, 0xe610000a650000e5, 0x4060000f010, 0x4010000e43000, 0xe41000074000006, 0x6500001010000405], fw [0xe5100, 0xe6400007640000, 0x76300006620000e5, 0x30000f600000e420, 0xe520000506000, 0xf54000010400004, 0x30000f320000e54]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 4 => PTl4.getD b 0
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | 7 => PTl7.getD b 0
  | 8 => PTl8.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 3927 (Sgen 3927 9 xsT PT) NN (idxGen NB HB HT) id poolT s
theorem z_0 : span (Z 0) 0 0 = true := rfl
theorem z_1 : span (Z 1) 0 0 = true := rfl
theorem z_2 : span (Z 2) 0 0 = true := rfl
theorem z_3 : span (Z 3) 0 0 = true := rfl
set_option maxRecDepth 1000000 in
theorem h_4_0_4 : span (Z 4) 4 0 = true := by decide +kernel
theorem z_4 : span (Z 4) 4 0 = true := h_4_0_4
set_option maxRecDepth 1000000 in
theorem h_5_0_12 : span (Z 5) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_12_12 : span (Z 5) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_24_12 : span (Z 5) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_36_12 : span (Z 5) 12 36 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_48_12 : span (Z 5) 12 48 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_60_12 : span (Z 5) 12 60 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_72_12 : span (Z 5) 12 72 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_84_2 : span (Z 5) 2 84 = true := by decide +kernel
theorem j_5_0_24 : span (Z 5) 24 0 = true := @span_join (Z 5) 12 0 12 h_5_0_12 h_5_12_12
theorem j_5_24_24 : span (Z 5) 24 24 = true := @span_join (Z 5) 12 24 12 h_5_24_12 h_5_36_12
theorem j_5_48_24 : span (Z 5) 24 48 = true := @span_join (Z 5) 12 48 12 h_5_48_12 h_5_60_12
theorem j_5_72_14 : span (Z 5) 14 72 = true := @span_join (Z 5) 12 72 2 h_5_72_12 h_5_84_2
theorem j_5_0_48 : span (Z 5) 48 0 = true := @span_join (Z 5) 24 0 24 j_5_0_24 j_5_24_24
theorem j_5_48_38 : span (Z 5) 38 48 = true := @span_join (Z 5) 24 48 14 j_5_48_24 j_5_72_14
theorem j_5_0_86 : span (Z 5) 86 0 = true := @span_join (Z 5) 48 0 38 j_5_0_48 j_5_48_38
theorem z_5 : span (Z 5) 86 0 = true := j_5_0_86
set_option maxRecDepth 1000000 in
theorem h_6_0_12 : span (Z 6) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_12_12 : span (Z 6) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_24_12 : span (Z 6) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_36_12 : span (Z 6) 12 36 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_48_12 : span (Z 6) 12 48 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_60_12 : span (Z 6) 12 60 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_72_12 : span (Z 6) 12 72 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_84_12 : span (Z 6) 12 84 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_96_12 : span (Z 6) 12 96 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_108_12 : span (Z 6) 12 108 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_120_12 : span (Z 6) 12 120 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_132_12 : span (Z 6) 12 132 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_144_12 : span (Z 6) 12 144 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_156_12 : span (Z 6) 12 156 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_168_12 : span (Z 6) 12 168 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_180_12 : span (Z 6) 12 180 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_192_12 : span (Z 6) 12 192 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_204_12 : span (Z 6) 12 204 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_216_12 : span (Z 6) 12 216 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_228_12 : span (Z 6) 12 228 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_240_12 : span (Z 6) 12 240 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_252_12 : span (Z 6) 12 252 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_264_12 : span (Z 6) 12 264 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_276_12 : span (Z 6) 12 276 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_288_12 : span (Z 6) 12 288 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_300_12 : span (Z 6) 12 300 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_312_12 : span (Z 6) 12 312 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_324_12 : span (Z 6) 12 324 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_336_12 : span (Z 6) 12 336 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_348_12 : span (Z 6) 12 348 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_360_3 : span (Z 6) 3 360 = true := by decide +kernel
theorem j_6_0_24 : span (Z 6) 24 0 = true := @span_join (Z 6) 12 0 12 h_6_0_12 h_6_12_12
theorem j_6_24_24 : span (Z 6) 24 24 = true := @span_join (Z 6) 12 24 12 h_6_24_12 h_6_36_12
theorem j_6_48_24 : span (Z 6) 24 48 = true := @span_join (Z 6) 12 48 12 h_6_48_12 h_6_60_12
theorem j_6_72_24 : span (Z 6) 24 72 = true := @span_join (Z 6) 12 72 12 h_6_72_12 h_6_84_12
theorem j_6_96_24 : span (Z 6) 24 96 = true := @span_join (Z 6) 12 96 12 h_6_96_12 h_6_108_12
theorem j_6_120_24 : span (Z 6) 24 120 = true := @span_join (Z 6) 12 120 12 h_6_120_12 h_6_132_12
theorem j_6_144_24 : span (Z 6) 24 144 = true := @span_join (Z 6) 12 144 12 h_6_144_12 h_6_156_12
theorem j_6_168_24 : span (Z 6) 24 168 = true := @span_join (Z 6) 12 168 12 h_6_168_12 h_6_180_12
theorem j_6_192_24 : span (Z 6) 24 192 = true := @span_join (Z 6) 12 192 12 h_6_192_12 h_6_204_12
theorem j_6_216_24 : span (Z 6) 24 216 = true := @span_join (Z 6) 12 216 12 h_6_216_12 h_6_228_12
theorem j_6_240_24 : span (Z 6) 24 240 = true := @span_join (Z 6) 12 240 12 h_6_240_12 h_6_252_12
theorem j_6_264_24 : span (Z 6) 24 264 = true := @span_join (Z 6) 12 264 12 h_6_264_12 h_6_276_12
theorem j_6_288_24 : span (Z 6) 24 288 = true := @span_join (Z 6) 12 288 12 h_6_288_12 h_6_300_12
theorem j_6_312_24 : span (Z 6) 24 312 = true := @span_join (Z 6) 12 312 12 h_6_312_12 h_6_324_12
theorem j_6_336_24 : span (Z 6) 24 336 = true := @span_join (Z 6) 12 336 12 h_6_336_12 h_6_348_12
theorem j_6_0_48 : span (Z 6) 48 0 = true := @span_join (Z 6) 24 0 24 j_6_0_24 j_6_24_24
theorem j_6_48_48 : span (Z 6) 48 48 = true := @span_join (Z 6) 24 48 24 j_6_48_24 j_6_72_24
theorem j_6_96_48 : span (Z 6) 48 96 = true := @span_join (Z 6) 24 96 24 j_6_96_24 j_6_120_24
theorem j_6_144_48 : span (Z 6) 48 144 = true := @span_join (Z 6) 24 144 24 j_6_144_24 j_6_168_24
theorem j_6_192_48 : span (Z 6) 48 192 = true := @span_join (Z 6) 24 192 24 j_6_192_24 j_6_216_24
theorem j_6_240_48 : span (Z 6) 48 240 = true := @span_join (Z 6) 24 240 24 j_6_240_24 j_6_264_24
theorem j_6_288_48 : span (Z 6) 48 288 = true := @span_join (Z 6) 24 288 24 j_6_288_24 j_6_312_24
theorem j_6_336_27 : span (Z 6) 27 336 = true := @span_join (Z 6) 24 336 3 j_6_336_24 h_6_360_3
theorem j_6_0_96 : span (Z 6) 96 0 = true := @span_join (Z 6) 48 0 48 j_6_0_48 j_6_48_48
theorem j_6_96_96 : span (Z 6) 96 96 = true := @span_join (Z 6) 48 96 48 j_6_96_48 j_6_144_48
theorem j_6_192_96 : span (Z 6) 96 192 = true := @span_join (Z 6) 48 192 48 j_6_192_48 j_6_240_48
theorem j_6_288_75 : span (Z 6) 75 288 = true := @span_join (Z 6) 48 288 27 j_6_288_48 j_6_336_27
theorem j_6_0_192 : span (Z 6) 192 0 = true := @span_join (Z 6) 96 0 96 j_6_0_96 j_6_96_96
theorem j_6_192_171 : span (Z 6) 171 192 = true := @span_join (Z 6) 96 192 75 j_6_192_96 j_6_288_75
theorem j_6_0_363 : span (Z 6) 363 0 = true := @span_join (Z 6) 192 0 171 j_6_0_192 j_6_192_171
theorem z_6 : span (Z 6) 363 0 = true := j_6_0_363
set_option maxRecDepth 1000000 in
theorem h_7_0_12 : span (Z 7) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_12_12 : span (Z 7) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_24_12 : span (Z 7) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_36_12 : span (Z 7) 12 36 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_48_12 : span (Z 7) 12 48 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_60_12 : span (Z 7) 12 60 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_72_12 : span (Z 7) 12 72 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_84_12 : span (Z 7) 12 84 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_96_12 : span (Z 7) 12 96 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_108_12 : span (Z 7) 12 108 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_120_12 : span (Z 7) 12 120 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_132_12 : span (Z 7) 12 132 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_144_12 : span (Z 7) 12 144 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_156_12 : span (Z 7) 12 156 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_168_12 : span (Z 7) 12 168 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_180_12 : span (Z 7) 12 180 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_192_12 : span (Z 7) 12 192 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_204_12 : span (Z 7) 12 204 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_216_12 : span (Z 7) 12 216 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_228_12 : span (Z 7) 12 228 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_240_12 : span (Z 7) 12 240 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_252_12 : span (Z 7) 12 252 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_264_12 : span (Z 7) 12 264 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_276_12 : span (Z 7) 12 276 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_288_12 : span (Z 7) 12 288 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_300_12 : span (Z 7) 12 300 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_312_12 : span (Z 7) 12 312 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_324_12 : span (Z 7) 12 324 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_336_12 : span (Z 7) 12 336 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_348_12 : span (Z 7) 12 348 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_360_12 : span (Z 7) 12 360 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_372_12 : span (Z 7) 12 372 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_384_12 : span (Z 7) 12 384 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_396_12 : span (Z 7) 12 396 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_408_12 : span (Z 7) 12 408 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_420_12 : span (Z 7) 12 420 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_432_12 : span (Z 7) 12 432 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_444_12 : span (Z 7) 12 444 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_456_1 : span (Z 7) 1 456 = true := by decide +kernel
theorem j_7_0_24 : span (Z 7) 24 0 = true := @span_join (Z 7) 12 0 12 h_7_0_12 h_7_12_12
theorem j_7_24_24 : span (Z 7) 24 24 = true := @span_join (Z 7) 12 24 12 h_7_24_12 h_7_36_12
theorem j_7_48_24 : span (Z 7) 24 48 = true := @span_join (Z 7) 12 48 12 h_7_48_12 h_7_60_12
theorem j_7_72_24 : span (Z 7) 24 72 = true := @span_join (Z 7) 12 72 12 h_7_72_12 h_7_84_12
theorem j_7_96_24 : span (Z 7) 24 96 = true := @span_join (Z 7) 12 96 12 h_7_96_12 h_7_108_12
theorem j_7_120_24 : span (Z 7) 24 120 = true := @span_join (Z 7) 12 120 12 h_7_120_12 h_7_132_12
theorem j_7_144_24 : span (Z 7) 24 144 = true := @span_join (Z 7) 12 144 12 h_7_144_12 h_7_156_12
theorem j_7_168_24 : span (Z 7) 24 168 = true := @span_join (Z 7) 12 168 12 h_7_168_12 h_7_180_12
theorem j_7_192_24 : span (Z 7) 24 192 = true := @span_join (Z 7) 12 192 12 h_7_192_12 h_7_204_12
theorem j_7_216_24 : span (Z 7) 24 216 = true := @span_join (Z 7) 12 216 12 h_7_216_12 h_7_228_12
theorem j_7_240_24 : span (Z 7) 24 240 = true := @span_join (Z 7) 12 240 12 h_7_240_12 h_7_252_12
theorem j_7_264_24 : span (Z 7) 24 264 = true := @span_join (Z 7) 12 264 12 h_7_264_12 h_7_276_12
theorem j_7_288_24 : span (Z 7) 24 288 = true := @span_join (Z 7) 12 288 12 h_7_288_12 h_7_300_12
theorem j_7_312_24 : span (Z 7) 24 312 = true := @span_join (Z 7) 12 312 12 h_7_312_12 h_7_324_12
theorem j_7_336_24 : span (Z 7) 24 336 = true := @span_join (Z 7) 12 336 12 h_7_336_12 h_7_348_12
theorem j_7_360_24 : span (Z 7) 24 360 = true := @span_join (Z 7) 12 360 12 h_7_360_12 h_7_372_12
theorem j_7_384_24 : span (Z 7) 24 384 = true := @span_join (Z 7) 12 384 12 h_7_384_12 h_7_396_12
theorem j_7_408_24 : span (Z 7) 24 408 = true := @span_join (Z 7) 12 408 12 h_7_408_12 h_7_420_12
theorem j_7_432_24 : span (Z 7) 24 432 = true := @span_join (Z 7) 12 432 12 h_7_432_12 h_7_444_12
theorem j_7_0_48 : span (Z 7) 48 0 = true := @span_join (Z 7) 24 0 24 j_7_0_24 j_7_24_24
theorem j_7_48_48 : span (Z 7) 48 48 = true := @span_join (Z 7) 24 48 24 j_7_48_24 j_7_72_24
theorem j_7_96_48 : span (Z 7) 48 96 = true := @span_join (Z 7) 24 96 24 j_7_96_24 j_7_120_24
theorem j_7_144_48 : span (Z 7) 48 144 = true := @span_join (Z 7) 24 144 24 j_7_144_24 j_7_168_24
theorem j_7_192_48 : span (Z 7) 48 192 = true := @span_join (Z 7) 24 192 24 j_7_192_24 j_7_216_24
theorem j_7_240_48 : span (Z 7) 48 240 = true := @span_join (Z 7) 24 240 24 j_7_240_24 j_7_264_24
theorem j_7_288_48 : span (Z 7) 48 288 = true := @span_join (Z 7) 24 288 24 j_7_288_24 j_7_312_24
theorem j_7_336_48 : span (Z 7) 48 336 = true := @span_join (Z 7) 24 336 24 j_7_336_24 j_7_360_24
theorem j_7_384_48 : span (Z 7) 48 384 = true := @span_join (Z 7) 24 384 24 j_7_384_24 j_7_408_24
theorem j_7_432_25 : span (Z 7) 25 432 = true := @span_join (Z 7) 24 432 1 j_7_432_24 h_7_456_1
theorem j_7_0_96 : span (Z 7) 96 0 = true := @span_join (Z 7) 48 0 48 j_7_0_48 j_7_48_48
theorem j_7_96_96 : span (Z 7) 96 96 = true := @span_join (Z 7) 48 96 48 j_7_96_48 j_7_144_48
theorem j_7_192_96 : span (Z 7) 96 192 = true := @span_join (Z 7) 48 192 48 j_7_192_48 j_7_240_48
theorem j_7_288_96 : span (Z 7) 96 288 = true := @span_join (Z 7) 48 288 48 j_7_288_48 j_7_336_48
theorem j_7_384_73 : span (Z 7) 73 384 = true := @span_join (Z 7) 48 384 25 j_7_384_48 j_7_432_25
theorem j_7_0_192 : span (Z 7) 192 0 = true := @span_join (Z 7) 96 0 96 j_7_0_96 j_7_96_96
theorem j_7_192_192 : span (Z 7) 192 192 = true := @span_join (Z 7) 96 192 96 j_7_192_96 j_7_288_96
theorem j_7_0_384 : span (Z 7) 384 0 = true := @span_join (Z 7) 192 0 192 j_7_0_192 j_7_192_192
theorem j_7_0_457 : span (Z 7) 457 0 = true := @span_join (Z 7) 384 0 73 j_7_0_384 j_7_384_73
theorem z_7 : span (Z 7) 457 0 = true := j_7_0_457
set_option maxRecDepth 1000000 in
theorem h_8_0_12 : span (Z 8) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_8_12_12 : span (Z 8) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_8_24_12 : span (Z 8) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_8_36_12 : span (Z 8) 12 36 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_8_48_12 : span (Z 8) 12 48 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_8_60_12 : span (Z 8) 12 60 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_8_72_7 : span (Z 8) 7 72 = true := by decide +kernel
theorem j_8_0_24 : span (Z 8) 24 0 = true := @span_join (Z 8) 12 0 12 h_8_0_12 h_8_12_12
theorem j_8_24_24 : span (Z 8) 24 24 = true := @span_join (Z 8) 12 24 12 h_8_24_12 h_8_36_12
theorem j_8_48_24 : span (Z 8) 24 48 = true := @span_join (Z 8) 12 48 12 h_8_48_12 h_8_60_12
theorem j_8_0_48 : span (Z 8) 48 0 = true := @span_join (Z 8) 24 0 24 j_8_0_24 j_8_24_24
theorem j_8_48_31 : span (Z 8) 31 48 = true := @span_join (Z 8) 24 48 7 j_8_48_24 h_8_72_7
theorem j_8_0_79 : span (Z 8) 79 0 = true := @span_join (Z 8) 48 0 31 j_8_0_48 j_8_48_31
theorem z_8 : span (Z 8) 79 0 = true := j_8_0_79
set_option maxRecDepth 1000000 in
theorem h_9_0_1 : span (Z 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z 9) 1 0 = true := h_9_0_1

set_option maxRecDepth 1000000 in
theorem lower : ∀ t : ℕ, HasCircuitSize 7 fT t → 10 ≤ t := by
  refine prove_base 7 3927 9 fT rowsT xsT poolT NN NB HB HT PT
    ⟨fun i => (3 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    (fun s hs => by
      interval_cases s
      · exact fun i hi => span_ok z_0 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_1 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_2 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_3 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_4 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_5 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_6 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_7 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_8 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_9 i (Nat.zero_le i) hi
    )

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [15]⟩], 16⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_94541__k10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_94541__k10 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22695957326789461610794236383625155927 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22695957326789461610794236383625155927 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_94541__k10.upper, PEqualNP.Outside.V_meta_94541__k10.lower⟩
