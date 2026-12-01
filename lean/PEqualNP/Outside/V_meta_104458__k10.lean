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
namespace PEqualNP.Outside.V_meta_104458__k10
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0xffffffffffffc0c0) 64) 0xfa00ea00f0000000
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
def rowsT : List ℕ := [6, 7, 9, 11, 12, 13, 13, 14, 14, 14, 15, 15, 15, 16, 17, 18, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 25, 26, 26, 27, 27, 27, 32, 33, 33, 34, 35, 35, 36, 37, 37, 38, 38, 39, 39, 40, 40, 42, 42, 42, 44, 44, 44, 44, 48, 49, 49, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 56, 58, 58, 58, 64, 64, 65, 65, 66, 66, 66, 67, 67, 67, 68, 68, 68, 69, 69, 69, 72, 72, 73, 73, 74, 74, 74, 75, 75, 75, 76, 76, 76, 77, 77, 77, 70, 71, 41, 43, 28, 29, 45, 30, 46, 78, 31, 47, 79, 80, 81, 82, 83, 28, 84, 29, 85, 30, 86, 31, 87, 28, 88, 29, 57, 89, 30, 90, 31, 59, 91, 96, 41, 97, 98, 43, 99, 100, 45, 101, 46, 102, 47, 103, 41, 104, 43, 46, 106, 45, 46, 60, 108, 112, 57, 113, 114, 59, 115, 60, 116, 61, 117, 62, 118, 63, 119, 57, 60, 120, 59, 62, 122, 80, 96, 81, 97, 70, 82, 98, 71, 83, 99, 70, 84, 100, 71, 85, 101, 88, 104, 89, 105, 78, 90, 106, 79, 91, 107, 78, 92, 108, 79, 93, 109]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0x38e338e, 0x309ccd84b9b6e733, 0x2b8ddc719c718066, 0x6c00cdb739995c6e], fw [0x9fc09f, 0xc38f0e0b9e38f83c, 0x33f1607e007e1c78, 0x701cf1c7c1e19f8b], fw [0x3f243f2, 0x412ff03d1fc0297f, 0xc3fe7f801f80007f, 0x81e0fe0001fe1ff3], fw [0x3fffc00, 0x3f554bfea92ffd5, 0x43ff9fffe0001f80, 0x1ff0007fe001ffc], fw [0x1249524, 0x97ffffd00000ffff, 0xfc96000000001fff, 0xfe000007ffffe000], fw [0x2492a49, 0x2bffffffffff4200, 0x129800000001fff, 0xfffffff800000000], fw [0x3ffffff, 0xfe4aab62556d94aa, 0xbe407fffffffe000, 0x0]]
def NN : ℕ → ℕ
  | 2 => 3
  | 3 => 14
  | 4 => 83
  | 5 => 429
  | 6 => 1656
  | 7 => 1186
  | 8 => 70
  | 9 => 1
  | _ => 0
def HTl2 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffff650211b3, 0x600a8cb211dae0da]]
def HTl3 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfe708896fce24e44, 0xf48d2f6dde751d69, 0xc48d40d6bff62265, 0xbf88c07c45b3279f, 0x336d5f282904725e, 0x1fe248b10e28a044, 0xe25ce42074a72de]]
def HTl4 : List ℕ := [fw [0xbceafd73bc6fae7e, 0xbaf3376bb6a1eb02, 0xb4e9106aaf6fb1a3, 0xac8bca26ab9ece41, 0xaafd8fd4a7c27e1a, 0xa59b4a06a039d668, 0x9d4e48459d252d2a, 0x9c7fda7291e66b9f, 0x90ebf7129016c52a, 0x86bbb9c186bb13c8, 0x838b21277cead4b5, 0x7b4cdf007a68f77a, 0x7642dbce75213e73, 0x73ffc827734b00ac, 0x722ab553714e5412, 0x6e5955d76a3d9106, 0x68af4f0d68ac7d0b, 0x66659a1466197771, 0x63800a1661d121a7, 0x5d9328a45c8745c2, 0x589ba74b54177e40, 0x4f13de3b494dc7f5, 0x452ec31044472e8b, 0x41e297a03d2ba723, 0x3b212af438fbcc37, 0x384f7c6c3374afcb, 0x281727d724569fac, 0x1f13efa41a7cd133, 0x196d57d3188a3ace, 0x17ad174a06dbedf1, 0x5baf12205937b60, 0xb57883000a13fd], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffa537f5a, 0xf67107a7f3e01a9a, 0xeae0003ee977f605, 0xe8c57e15e6eb0701, 0xe50c0e86e3a87e3b, 0xe2bc9e48df1d62e8, 0xde751d69d38c470a, 0xd141a6a7d04520ba, 0xcbb66a4ec8c450ca, 0xc47bddc2c055ccd6]]
def HTl5 : List ℕ := [fw [0x2851489e284c3da0, 0x284850d02659aed2, 0x26314569261efbe3, 0x24d2550c248f926a, 0x2405dac2234aff98, 0x2234cedb2189e648, 0x211f2b4a1fa73a86, 0x1f90b7ef1f52dc9d, 0x1da70d571d68caad, 0x1cafd8791cafc98a, 0x1c6eb66f1b90667e, 0x1b3bb1c11a2457a3, 0x1a1d8e6e19972d39, 0x1948f3d418ee9b9b, 0x1771ac4115b94972, 0x15a67769153416b2, 0x14ed1e4614a8dc07, 0x13a85c121393d8cd, 0x12f293a912e3029b, 0x12c8cd10112899d0, 0x10e39e0e10bda3de, 0xde574280d03d498, 0xba184e00ad60c86, 0xace1cb609f7d744, 0x9f6607109b9eb7f, 0x9b75a7208cf61de, 0x71278f4064e14aa, 0x64572f006374f19, 0x5c935af05843ea2, 0x4cb9a4d0442bf0b, 0x418409c03a22cd7, 0x2492ce8010e7046], fw [0x50da63ed4fa452f3, 0x4f7ca1534ef31fac, 0x4e66c9684dbe5f67, 0x4c9b189e4c29d824, 0x4bfcee844bc07c47, 0x4b317e274b0269dc, 0x4b0073154899657e, 0x4880c97f47f26dbc, 0x478eb33145289c33, 0x44dceec143f150eb, 0x43c2984043054de3, 0x42c4046241e6d4bc, 0x40a33278406e54b2, 0x3fc175ff3f92bd54, 0x3f134ce53e9e9073, 0x3e4932a13d9452e6, 0x3d6d81b83d434d16, 0x3c76a3963a7ecd8a, 0x39fceec138fbcc37, 0x38dfed2f38c478d0, 0x36e177803690696d, 0x350e3a3334d6fb51, 0x3496a941340429ee, 0x33e4a4d533280c29, 0x330fb2df32b19c94, 0x31c46ad12e8d605f, 0x2cfb6cba2cc065b0, 0x2ca149b72c6c6a65, 0x2c40f4b52ab5e981, 0x2a563ed92a39bb7d, 0x2976fb0e29194554, 0x28fd5c1b28908ac4], fw [0x72b5feb772400f2f, 0x7233c61371c32730, 0x70e6a6f5708951b7, 0x6f7226d36ef94c83, 0x6eaa0b896ea31fe6, 0x6e19683e6d7b7c8a, 0x6bd0ef196a12edb2, 0x6a03df0369a2543b, 0x697634386943be39, 0x6871b5a367e286c1, 0x66b393ee66a72d11, 0x661f966865fad1a3, 0x65ef51f565e549a1, 0x659c12616586b64f, 0x655f38d362d8bcfd, 0x6297cf1d60956fe8, 0x607e002c601a2a29, 0x5fcac9dc5e6a7127, 0x5e6564f25e44e805, 0x5dfab2a25dab1a55, 0x5d638e715c41a02e, 0x5bda482d5bcb661b, 0x5b3c274c5afa31e3, 0x5addb4cf5a90c2c6, 0x59ea6c5158b39bc2, 0x58ae0cef58936317, 0x5845671a58413b98, 0x57b2716356d8e94d, 0x54e1aa32542d1b32, 0x53b68b96533041f5, 0x52d7bd6f5245f73b, 0x517d154050f7b675], fw [0x9685d4d99657dde5, 0x95b7660f9568155d, 0x94db13fc94a9b61b, 0x9460b5b8945825db, 0x938337c6928fc83d, 0x9230f1c79109e43f, 0x9089df429039a742, 0x9017b61e8fefdb39, 0x8f7c8ccd8e76d12c, 0x8daee7b18d68b7c5, 0x8d2b2ad08ca2cde3, 0x8bdbd4438bc0004d, 0x8b9324248ae8cd68, 0x89b95e0889a8d80f, 0x8763124285c43ffe, 0x859ccf2b84bc31f5, 0x8497675c8429968b, 0x829dd6a081a57d9e, 0x80a7f6868081c869, 0x8038e0bb7f2d5227, 0x7f05dc977edd4e75, 0x7e7c13607e35c7f4, 0x7dbc18b27d023686, 0x7cac6ceb7c2b4bc5, 0x7bfe92897b4cdf00, 0x7aacb9347a05ed08, 0x797f95f57918f8c0, 0x790f166978fe1c7c, 0x786449a178614056, 0x78317a5377fb66cd, 0x76dcbe13740a2cb9, 0x73f4069c7310e997], fw [0xbb70b121bae593ae, 0xbaca5229ba3beee2, 0xb88611a5b841f183, 0xb817d2bbb7ec4c96, 0xb7a3d0f3b744eb22, 0xb6ad26cab689648e, 0xb61ae8abb604d735, 0xb5ecac84b5e93c70, 0xb4c07346b4711430, 0xb4676ff0b3cb8554, 0xb3023abab236288d, 0xb13f3de8b11aaa04, 0xaf37a56faedb8868, 0xad399a15ad0fd6e7, 0xaceb7497ac030c08, 0xabcfdc92aaead298, 0xaaa50037aa5d6a08, 0xa9b69ddca811f12a, 0xa7fbc750a7771bed, 0xa66155e2a5c438a3, 0xa4e3318ca48b2d53, 0xa3d476bea39c41f1, 0xa160e4b3a1042bb6, 0xa0dfcb439e621f13, 0x9e02c01c9cbfeed2, 0x9c800f9d9c055964, 0x9af58c819acb8a9b, 0x9a8d55279a65eb99, 0x99d5356d99544ab6, 0x9916bfd398f78368, 0x97fbef9597933795, 0x9770e19f975051ce], fw [0xe1a7ef4ee10c685c, 0xe0c6a3efe0b84207, 0xe0abb725df0a33b0, 0xde34c34fdba15e6a, 0xdb87ab96dacb926c, 0xda0368b5d9705155, 0xd94c9aaed8ef0aae, 0xd88a9837d85de728, 0xd7f8ec86d771837e, 0xd71d7e46d6e04c75, 0xd6959698d5d38dc9, 0xd3cceb84d2f4a2f2, 0xd1f3aa88d1dc0210, 0xd06567f2d00a00ed, 0xcffe08b0cf524609, 0xcf08f516ce8676f0, 0xce4383e8ccb1641c, 0xcc289dc9cbaa69dc, 0xcb6de699c9abaf04, 0xc969bdbac844e035, 0xc81f333dc7f3161e, 0xc7f26b66c78ee5e3, 0xc78d312fc7030abb, 0xc66e164bc5a0d384, 0xc4eee969c4c43fcf, 0xc3fff371c3bcacb7, 0xc31d8963c143368b, 0xc137c6b6c133990b, 0xc12e613ec0bd56d4, 0xc055ccd6bfc30962, 0xbf507f1cbea4866c, 0xbd1c7709bcdac87b], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffeef1b93, 0xfddf12d0fd7b25b0, 0xfc303733fb9ddab3, 0xfb3abebef9da18b3, 0xf9af0abff9a58306, 0xf98a502ff8e49026, 0xf89b8cc7f838fba5, 0xf82b1282f7abdbf3, 0xf66e3d95f625426b, 0xf57f2fd3f4938304, 0xf3fd6974f2ef54ae, 0xf2adbd71efa22bc4, 0xef787fbbeebaa74f, 0xee4db0baedf65c7e, 0xec6d1a68ebc416af, 0xeaf38f67e9589267, 0xe9267bbce7c98931, 0xe799b531e7900a14, 0xe6c581a9e5c5ec0e, 0xe5be2548e59d5d58, 0xe565dc26e52e4a93, 0xe51e8039e4eca43c, 0xe428a622e28c7920]]
def HTl6 : List ℕ := [fw [0xaa09cd60a5a4a0c, 0xa473ce00a43b5a4, 0xa375acb0a06ffad, 0xa00dcf209ffb15a, 0x9fe726e09818d58, 0x97d709c094a8346, 0x93ddc2509191545, 0x9045e3008b22883, 0x89ef198088ff9f2, 0x83667f10830826e, 0x826486507d15982, 0x7c903f807a8859c, 0x7649f5a074bb504, 0x730d940071cf440, 0x6d9299406c8313f, 0x6c7448b06c03b43, 0x65318c6062a382b, 0x61b235205ed3cc8, 0x5de9b95056120ca, 0x530aef505141df2, 0x50c1e4504f79e16, 0x4d32dd604a1e5ce, 0x41221fe03671d4b, 0x3285acd031fac3a, 0x317523802fb011e, 0x2a6beba02979ab4, 0x23d3dc50201543b, 0x1ef6fbf01e3fbf1, 0x18defce018d5dcd, 0x15c833301523364, 0x1507b8c01322c52, 0x4964b400120e3f], fw [0x139ed9fe138796ca, 0x134c8f7c1343bf2c, 0x133c4939131a1f19, 0x12f09c8d12dfbe25, 0x12bc484d12b2d2d3, 0x12b2a65b12ad4685, 0x1299adb21259c061, 0x12585162123bca47, 0x11f1177f11c13dab, 0x11beb687118bec1f, 0x116c38291142fca9, 0x112ab16510e5a12c, 0x10ccce2b10bfa4ef, 0x10bda3de109b8283, 0x10826662107db0be, 0x103a0b7010157d81, 0xfd7e7a00fa70619, 0xf8ddbe50f77c2f0, 0xf30b3600f197890, 0xe550e230e539285, 0xe2b98e10e0fabcc, 0xe00b5800de8888c, 0xdce00b70dc64b6d, 0xdbb84f20db7d6dd, 0xd46f6a60caa3edd, 0xc50484e0c4cdb79, 0xc0584e40bf0bc8d, 0xbee16e40bda912c, 0xbb41e4d0b97920c, 0xb8048300b5b2527, 0xb4591d20ae28f0f, 0xace1cb60ac662f0], fw [0x1ca118a01bb5100c, 0x1b33865d1b317c51, 0x1ab9de201a7df849, 0x1a7c22f21a631441, 0x1a3a4d841a2beb2c, 0x19eeef6319acfb93, 0x19905c11198ea24b, 0x1962269919433ba7, 0x1932c179191fe358, 0x191823ce1881b94e, 0x187c61a718680ffd, 0x18303a541829c678, 0x1786881f175447dc, 0x174f48a0174715d3, 0x1737725a16fb4d75, 0x16d1893616b09d64, 0x16a7962f16a78eb9, 0x16998e5d168a1d30, 0x166bf32a16631083, 0x1647109f16290022, 0x16232c1e161a1d28, 0x160b3adc15ff0b8c, 0x15ea41fb15e444f7, 0x15d63fdf15a7ca32, 0x154c744a1542eed6, 0x153da3b71527e5f9, 0x1512aaa014f6dd4b, 0x14e6f05f14ac015d, 0x148e7da6148237fa, 0x147b249814650299, 0x13e16bf913d2a619, 0x13c2dc8d13a03838], fw [0x25bc6da525bb3248, 0x257f18ef2577a283, 0x256be128251d767e, 0x250a42d224c6a87c, 0x247235e6246095f9, 0x24508a8f241af4d5, 0x24192ac824164592, 0x240fba2c2405dac2, 0x23f23a7623d2d4d7, 0x237bf1ed237b3d00, 0x236164f92326112e, 0x2305afb62300ec98, 0x2247f11f222b2bd2, 0x21e8e4ef21d3de6d, 0x21d1392521a598cf, 0x21688b6221467327, 0x213c063c21303a82, 0x212cc0ae210269c4, 0x20dc128a20d486e8, 0x20241bfb2011cd78, 0x200e102e1fde68c0, 0x1fbdb3ea1f972e19, 0x1f7598371f3c5792, 0x1f2e05d61ef6ba4a, 0x1eadd3351e8b8380, 0x1e7273521e44a138, 0x1e1eff3e1e03b36f, 0x1dfd597f1df25b9b, 0x1ddb42821db90a03, 0x1d773f8a1d731693, 0x1d47f1921d04fe68, 0x1cabd1271ca35706], fw [0x2f0d91842ec7838f, 0x2eb039b32ea646e9, 0x2e8f8bdd2e46e2c6, 0x2e3f3b432e15f074, 0x2dc582902db6ac71, 0x2dae7af32da85f28, 0x2d88f7aa2d68784a, 0x2d4841932d13fac3, 0x2d11bedd2d01f84f, 0x2cc122d62ca805f6, 0x2c7899ac2c5f935d, 0x2c4437ea2c3ee2ec, 0x2c32d6ea2c2a25d8, 0x2c18f21d2c17ed6a, 0x2b7866e42b69f0f6, 0x2ac0c06a2a92ec73, 0x2a90afbb2a5a7443, 0x2a41fdf62a29e749, 0x2a10a96029eba897, 0x29e69ae229d8f4d7, 0x29bc02fe29a6e31a, 0x29a0bae02987fc84, 0x296f4699291ebf65, 0x290c4b5728fd5c1b, 0x28f878cc28f00300, 0x28aab6f628908ac4, 0x287500fb28667773, 0x282ed9e327e350e6, 0x27d770452776145b, 0x26efa898267ce035, 0x26796661266d4cf5, 0x261ca90d25f0f33c], fw [0x3945abfd39415d47, 0x393d8e093930c05f, 0x38acbbe938730eda, 0x3837f97837fe1793, 0x37a4a8843779b4cc, 0x373b0e403738b9ec, 0x36f834f436977303, 0x36921d30363d7295, 0x360001fb35cbd426, 0x359d960e357cd951, 0x354cfe833540c8c9, 0x353fbb3c3535b4a7, 0x35167140345296a2, 0x3442867d3435fc2a, 0x34310606340b5b80, 0x33ff937533f70023, 0x33cb30a833c50341, 0x33be0c3333866dd0, 0x3376a36833707d22, 0x33280c2932e495f6, 0x32d90ba132d05d0e, 0x32cffce032b19c94, 0x32a0aee83291d7d8, 0x3254f42a31f0e4bc, 0x31edee9931cbfe5a, 0x317dbf3531602d5a, 0x315f71bf313e0ea1, 0x311ee330310ac728, 0x3108f8ea30c85fc7, 0x30808145302628f4, 0x2ff97b492fb5c7f4, 0x2f9af5a42f2bc5c1], fw [0x4415b36d440a2c27, 0x43fd6229439fa01c, 0x438356ed43738d61, 0x435ca7f3432ae2f3, 0x431175fe430f16a1, 0x43009ae942c26658, 0x428b0a3a4246b259, 0x4234736442090236, 0x41aed261417baa84, 0x414caf0041374183, 0x40f3a39540925bf4, 0x406f80e7404c3357, 0x40227c643ffb98ac, 0x3ff1d0283fc175ff, 0x3fbf78423f8fbe33, 0x3f8053263f6b8fd2, 0x3f5354253f4c799a, 0x3ed495b93eca2964, 0x3eab1a3b3e51f673, 0x3db4fc133d4ca44b, 0x3d4728393d3a53d6, 0x3cf65a253cdf8bb2, 0x3ca399213c89f4ee, 0x3c67ebbd3c651c54, 0x3c2e9e1c3c124914, 0x3b9c69dd3b93172a, 0x3b8f9d563b85abfb, 0x3b4842e03b30f904, 0x3b152afb3ae0d0da, 0x3a3f8fca3a31240c, 0x39a774423990e27e, 0x395cc8f5394af7cc], fw [0x4d3be8494d1cec7f, 0x4d0bce7b4ce6db66, 0x4ca98a6d4ca4d605, 0x4c9538824c7f1bd4, 0x4c7b1c084c52f330, 0x4c2b54cb4c22df6e, 0x4bf15f514bce72b1, 0x4ba0eb494b9a7408, 0x4b8cb6bb4b78f520, 0x4b6b43d64b5cd78a, 0x4b5895634b0018e8, 0x4ae22d254a74cd80, 0x4a70100e4a6240e3, 0x4a40c2164a2ea91d, 0x4a0d0a7e498111a6, 0x49612b284941561d, 0x48f3ec7b48e504df, 0x48d747ef48c262e9, 0x4880c97f48610ddc, 0x4823a67c48208c11, 0x47db594d47cbd266, 0x47cab86e47720994, 0x4731783246c1ea9e, 0x469ea830467aca12, 0x46745194464a3f31, 0x463ace0446190a0a, 0x45b1797e45a6f9b0, 0x457f58de457ee64a, 0x4561173b4557a0ca, 0x45290ad84525f9a6, 0x44ae8135445cb231, 0x44481924443f2e7a], fw [0x557818775563d4e4, 0x5550481f54f689d6, 0x54eac8fa54e91f71, 0x54e2eef454bbc3e5, 0x54ab6ef754a4f518, 0x5452acbd5441e4ca, 0x5422e6ba54193d7c, 0x53b4fd3a5390fe18, 0x538385ab532a2ac1, 0x5324660452d14800, 0x52cd12b352b53e29, 0x52b19d6c5284f9b6, 0x525ebf045231ba22, 0x522929f5521bd073, 0x51e4a1cf51dc9174, 0x51c8d3ec51bdd9aa, 0x5130d8eb51140733, 0x50ecb71050e87665, 0x50af9ef450abf139, 0x509fa531506ef918, 0x5066a642505f0a39, 0x503ffe05503017af, 0x4fed14664fe7bcdd, 0x4fd804a34f8d7c7a, 0x4f8cb2764f6e64be, 0x4f14a1f44efcb7d4, 0x4edd19904ed92e34, 0x4ed6180a4ec534ce, 0x4ea76b1e4e841842, 0x4e4987f84de0f424, 0x4db464434db1a556, 0x4d82ec724d56d4e9], fw [0x5ebdd2f75ea4f9e7, 0x5e92acd55e8eb214, 0x5e6dc5f55e60cb18, 0x5e0de3255e05b922, 0x5df914ee5de63395, 0x5de0f4665dc0439e, 0x5d94824a5d81db9d, 0x5d7633645d6b21fa, 0x5d638e715d1ef978, 0x5d142e735cfbc04e, 0x5cdd405d5cc544bc, 0x5cc451225c85ac8f, 0x5c6bdede5c45ea3e, 0x5c2ad6db5bf7b353, 0x5ba61b5b5b3fb34a, 0x5b3a19445aff892a, 0x5ab9d4915aaf0fff, 0x5a66373e5a5fae47, 0x59d860225975b551, 0x595fa8015940fdef, 0x58fdc73858eb20d6, 0x58dffc6258ccd5f9, 0x58c3f4d758553218, 0x5849fa3e5829082f, 0x579d77345798c6d2, 0x56ed290b56e3c408, 0x56de10cc56cfebf4, 0x569f261c569986c4, 0x566147b156321013, 0x562fd35b562a3a5b, 0x562489815601181c, 0x55b6af2c55ab1f88], fw [0x69dd30e16997de47, 0x6924b7ad6910e1ff, 0x68cae7d368053c70, 0x67e286c167b16cb4, 0x67aec8676789db99, 0x678724c8677a2a3c, 0x67555958674260f5, 0x6719058e670de28c, 0x66ec82cd66ca7fce, 0x66a007e76642ce04, 0x6634a16b65dc54e8, 0x65aea08165a3b3a7, 0x6593c43d654509cd, 0x653b51f365205afa, 0x65132a5c64fbec95, 0x64f6e81764f06c10, 0x64e56fcc64e4cf9d, 0x64cfe3ff64c72214, 0x64910e8e642b2d30, 0x63744f0b63270d67, 0x62ffa2b56281532b, 0x627e217262401ceb, 0x61ec46c0619dfc50, 0x619a678d618a26e7, 0x6159ea40613159d2, 0x6129d4806108ce85, 0x60e606dd60d74d77, 0x60b594e06067024c, 0x6036b99a5fe57d3e, 0x5f4ba6785f426050, 0x5eed20ef5ed9cefc, 0x5ec96dd45ebf8ed9], fw [0x74f7dfda74c54de0, 0x74a43d3774766b8f, 0x7473c94a741ffe08, 0x73fdb73d73ed5bfc, 0x73df9077739f970d, 0x739ee593735a24de, 0x733ec056732b5a39, 0x7308612b72af4d63, 0x7259e7bf72532470, 0x7232952d7209e09e, 0x719239d3718bfc9d, 0x71829dbc717842a1, 0x7152327671462859, 0x711dd12d71028127, 0x70dc152570c82e78, 0x701e2dc36fe73cc4, 0x6fb26ff96f8e9ce8, 0x6f8a078d6f7a56e3, 0x6f4b43766f416376, 0x6f3103fa6edede59, 0x6ed8863f6ea6b96e, 0x6e8ac8926e85c9b9, 0x6e3b7d616dcacab6, 0x6da2b7946d7c2b0b, 0x6d69b1646cf18428, 0x6c903c866c571511, 0x6c45e6616c3eb94e, 0x6bc2f9e86b404e2a, 0x6b10034d6b0f71df, 0x6ace92556a18a81f, 0x6a1057516a03b1b2, 0x69f9fd2c69e75d00], fw [0x7d0785bd7cca1692, 0x7cbd2b1f7cadb014, 0x7cad5ddf7c8a2e9a, 0x7c8582fa7c827f2a, 0x7c8094157c7685ec, 0x7c657e277c53a6fd, 0x7c3597c97c232c0c, 0x7c1af8ed7c12348e, 0x7bf0994b7bc61e59, 0x7ba210257b914cb1, 0x7b8bb7c07b621d47, 0x7b1e54a47b0d885e, 0x7b0c78ed7abfa5de, 0x7aacb9347a98b16c, 0x7a4988bc7a448f72, 0x7a20c0e27a1489c5, 0x7a05ed0879b7de76, 0x799ccb05799191c9, 0x795eb76279509162, 0x793cbddd7911dbfc, 0x79098e6778f8c29c, 0x78bc101f78b0c860, 0x7855a80e781895c0, 0x780f6c9577fef691, 0x77d4575077c33ed7, 0x77b7d763778c0a21, 0x770a677676f56538, 0x76c03d70769f3c88, 0x76652afa763e7fd0, 0x7631fb1d760f33ae, 0x75edbb9a75dfe5b6, 0x75d0e002755e5340], fw [0x8722fce8871ff4d9, 0x86f3192e86ded6ea, 0x86ce7211868ec1a0, 0x8634d27b860a3ab5, 0x85e9f27785e0842f, 0x85c7feb285b34ee2, 0x85a2f83d854d0ac6, 0x852becab8528c94b, 0x8500f8f384f7ff67, 0x84b9caa184b2f036, 0x84919756848a4476, 0x846a34da844a829d, 0x84035d9183e5f98f, 0x83b90f9b839ff41d, 0x839afd28837cca08, 0x8324da3582dfb135, 0x82da7c1982af1e99, 0x82868f4e827dc387, 0x825a5b808238aa64, 0x8210ee4981fdb9d9, 0x81b83600818d4248, 0x8116e2ea80d07048, 0x80b1e84880a5aaac, 0x805a2e117fd5d9a1, 0x7fb1238a7fa7758c, 0x7f5348b87f05035c, 0x7ea9f1707e908497, 0x7e903d117e8c898b, 0x7e8bce107e5461c9, 0x7e241d567d9e99f5, 0x7d4c266c7d339d46, 0x7d1fff2f7d16700c], fw [0x92316fbb9222d3e8, 0x92070f729120d514, 0x9119819c90ddda10, 0x90b3368290b235ac, 0x90960bb7906645b4, 0x9064718390391451, 0x9031e9b29030322e, 0x90124e618fdbfb32, 0x8fd46f508fcdf680, 0x8f62b2338f16514f, 0x8ef7e8f48e73618b, 0x8e63b5d68e624bbd, 0x8e42cb0d8df68c74, 0x8dd045118da9c5c2, 0x8d9f445c8d99d377, 0x8d2a13128d1bd2ce, 0x8d098b438c8f7675, 0x8c8df0318c5c4440, 0x8c5a3fd58c337aa9, 0x8c109a288bc0004d, 0x8b8785938b431d3e, 0x8b409f258b299d58, 0x8aeaca188a69cc41, 0x8a6891748a48d2cd, 0x89cfd2ef89cdf22b, 0x89c5641e89638068, 0x89600716893dc6ba, 0x8921160d88f1aec3, 0x88be1d1888977dac, 0x88730129884dadab, 0x87f10fc287c32f72, 0x876a23c4874026f2], fw [0x9a35b6d89a00a1e2, 0x99fb4a5999f5d84c, 0x99c958f399b116d6, 0x99a952fc99a59fd2, 0x9968faac9966dcd3, 0x992069b29916a666, 0x98f649fe98e79585, 0x98e41bb198e0d837, 0x98afbbc398711d23, 0x9865845398391be2, 0x98324be4982077ee, 0x979679ee97790913, 0x97621d88975dadb8, 0x974a5630972a0a66, 0x96e560d996cfcc1f, 0x96cdffb2969d33a1, 0x9692dff0965da1da, 0x96292d9e9604eccd, 0x95e2002d95df1c5d, 0x95b2eb6795a3e82f, 0x953701e795368969, 0x94fd107894a798eb, 0x9495807194916f11, 0x94839d8a948094d3, 0x94504ec19447c01f, 0x943d6a4793e941ed, 0x93870d1d9357bf25, 0x93537ffd9325c8b2, 0x931ac63292e18495, 0x92c9918a92aef24c, 0x928f9953927742fd, 0x9259e0649240c74e], fw [0xa6840892a67e1bde, 0xa6723ef2a66ff796, 0xa66f9f58a65c0719, 0xa64fed5ca62368ee, 0xa5e3b312a5bfe482, 0xa591d1a7a590968a, 0xa4b4ecd0a4939592, 0xa4733bc3a457301b, 0xa44fec00a4271c63, 0xa406e789a3f4cbae, 0xa3cf486da3bbea8b, 0xa3b71782a388be9c, 0xa31c02d4a2ff5c9e, 0xa2720d21a268bf94, 0xa232b31ea22bc9c9, 0xa21905caa1dda370, 0xa1a50600a0f66a03, 0xa0f19e48a0551944, 0xa04360d79fd0bfa0, 0x9f97ed989f28f23f, 0x9f2267d19ede2bc5, 0x9ed931b59ebefc73, 0x9e8fa9c69e024881, 0x9df90b5f9dec11b0, 0x9ddf46dc9dd4e5a9, 0x9d5b38c39d4571d7, 0x9ce0a02f9cd4d181, 0x9cb396279c747e03, 0x9c1f33309ba1c676, 0x9b293b289a94d5c7, 0x9a8785859a6867c0, 0x9a615d5a9a3e3286], fw [0xb1faf765b1c4fa30, 0xb18950d8b184912a, 0xb1585c72b0e1ee62, 0xb0a26573b0a005e4, 0xb092d4d1b068a22d, 0xb0348960b030baf6, 0xaf851d2faf310fcf, 0xaf2db439aef85d19, 0xaeb10879aeab1a14, 0xae4052dbae3cd907, 0xadcc3591adc940cc, 0xad5500afad52fe95, 0xad4d1b77ad02dfb5, 0xacb9ed9cacb2133b, 0xac7e0034ac58b123, 0xac53aa67ac3e1e2f, 0xac374364ac25c36b, 0xab6fdf3bab3a2e2d, 0xab2d38d6aaf26621, 0xaad1ebfeaaa7b6e2, 0xaa9066a4aa45a97a, 0xa9d2e995a9815552, 0xa8f569a4a8e2ea75, 0xa8c86a41a8c15d6b, 0xa89c970ea88c986c, 0xa885a4fca8745894, 0xa86cc0f3a84c817f, 0xa824a69aa80ca26a, 0xa80658e2a7eb4136, 0xa7b1582ea77eaf76, 0xa6eb21dca6d6f145, 0xa6bb184aa6ab9c8d], fw [0xbcbff8b4bc61792f, 0xbc4622a9bc195129, 0xbc16eacebc140d34, 0xbbf87722bbe6a43d, 0xbbd10d52bb77c77a, 0xbb70b121bb3f93ba, 0xbb3ab1f0bb1c1eb1, 0xbb03b414baeb7075, 0xbadbbbf4bad92ba9, 0xba5ec92dba194248, 0xba1379e4ba0f9bf7, 0xb9faca40b9c05d39, 0xb995b014b938f717, 0xb92966abb92805c3, 0xb8fd46a8b8ec13bb, 0xb8db0510b8cad0a9, 0xb87fa73cb86ecdec, 0xb841f183b8038e5a, 0xb7bd6d9bb784da19, 0xb73cee0bb6f7d460, 0xb6de56a8b68f87be, 0xb5f99d3db5baeb89, 0xb5add69ab5929112, 0xb580e0acb538b0db, 0xb4cb336bb4a6a618, 0xb4881327b399efc5, 0xb303be0cb3010b95, 0xb2ff9de3b2c22088, 0xb26c13c4b26ac05f, 0xb25fcf6db259c7e8, 0xb2572826b22e7cdc, 0xb22d8ed7b204c689], fw [0xc60e52aec605f916, 0xc59cf750c584b26f, 0xc53cf0a7c4e7b2bb, 0xc4c19226c4adc14c, 0xc4968f73c491ab9d, 0xc48e9447c489cd25, 0xc44ec39dc42680af, 0xc404a7f3c3a7f771, 0xc39677d5c3688cbd, 0xc36729ddc2f66c92, 0xc2cf9d9bc2cd3f8c, 0xc2998828c269358a, 0xc25450e5c235cc10, 0xc227f3d1c212840d, 0xc1fdafb6c1d5bd79, 0xc197bcfdc181a2d2, 0xc158ad4bc11df4f2, 0xc08e3b72c0721ecc, 0xc068ed60c046bc8b, 0xc0395872c03092b1, 0xc022c12abff37332, 0xbfe923fabf0e5189, 0xbf09e1e3bf055527, 0xbefe9421beb515e9, 0xbea62f09bea039bf, 0xbe99cfebbe4f729f, 0xbe4e26fabe2091cd, 0xbe20787fbe125220, 0xbdf90404bda04663, 0xbd6e80ebbd27d4c6, 0xbd1e7de6bd1beea7, 0xbd01f87fbcdac3e6], fw [0xcfb84323cf9fa794, 0xcf7cd859cf48e3e4, 0xcf191a8fcf0d97d5, 0xced9a313ced7f7a0, 0xce68d426ce3d970f, 0xce05bdbbcdf99115, 0xcdddb08bcdcc3da8, 0xcdbd921acda69cf0, 0xcd9580e3cd87c0fc, 0xcd5c4bb0cd586a7e, 0xcd4de9c8ccf33eb1, 0xccb8fff1cc8795f6, 0xcc858255cbdba5f0, 0xcbd6b47acbcfe404, 0xcbaa69dccb85a4f9, 0xcb051f20cb005267, 0xcac75021ca383659, 0xca34f43bc9d6f2a8, 0xc99337a9c9740949, 0xc9625a85c919ab80, 0xc8d08565c89a2927, 0xc894cc85c883f6b0, 0xc86aaef4c867ef45, 0xc8585b39c85846c7, 0xc82ae2f3c81f333d, 0xc782793dc76b893e, 0xc729b9e7c7026971, 0xc6f47691c6e98917, 0xc6c40204c69dbc16, 0xc6991076c69762a1, 0xc6673479c66306cf, 0xc65a27cdc6435446], fw [0xd8e5cb0cd8c00277, 0xd8774352d8720e3f, 0xd859be70d84b7b85, 0xd80fbe56d7fd3253, 0xd7f7d4c3d7f2457e, 0xd7efd59bd7ef9f39, 0xd7d5576ed79b042b, 0xd7893728d778ec3b, 0xd7620902d72878bb, 0xd6d951cdd69d2736, 0xd645613fd6335a85, 0xd61d8102d60cb7ed, 0xd5ee3a28d5d38dc9, 0xd5ca95a3d5abcc68, 0xd59463e6d57ffe1c, 0xd5620ab6d5256622, 0xd4661b11d4434465, 0xd3e1e9add3a57c82, 0xd3770de4d3685f5c, 0xd35b296ad34ae65d, 0xd3296bc5d2e99913, 0xd2d1aa94d25d346c, 0xd250a362d22560a6, 0xd1e5fb87d1dc7a9d, 0xd1c9b69ed1a1828b, 0xd18e5444d185326f, 0xd18309bcd16cca8a, 0xd1412661d1353dab, 0xd126ce28d111e0df, 0xd10db4cad0f26466, 0xd0936f46d0580ed7, 0xcff411abcfcc5bc0], fw [0xe2baea2ce2b5ea7e, 0xe2a7469ae272d15c, 0xe217ad08e20e05ae, 0xe1de3fabe1bf1228, 0xe1b5775de1a48195, 0xe175ab04e1453054, 0xe138655ee11adfe3, 0xe1045cbee10370b4, 0xe0929f36e06a8b0d, 0xe02736c7dfd81b16, 0xdfc1b5c5df738e82, 0xdf109df4df0cb45b, 0xdeebf4ffdee1c0a3, 0xdea2e1acde61737a, 0xde55b1aade34c34f, 0xde1d4fdeddfa2907, 0xdded89dbddc01a3d, 0xdd74eda6dd60f825, 0xdd52a155dd4c3fde, 0xdd1f3030dd05a1e5, 0xdca7c713dc6ee3e2, 0xdc62c40fdc40441e, 0xdc34bed2dc2a80e8, 0xdc29e053dc0d0366, 0xdbd54316db70dd73, 0xdb5853a7db443d8b, 0xdafdb0e5dac88aea, 0xdac5fdbfdaa99933, 0xdaa605f5da502c19, 0xd9ebe35cd96e08ad, 0xd968646cd905f53c, 0xd902c229d8f22235], fw [0xedcaa4feedbdb3f3, 0xeda9b4d8eda41802, 0xed984e76ed28be46, 0xece2e39fec769121, 0xec70a988ec2c9346, 0xeb8b21aaeb804f86, 0xeb57b719eb1c0ef8, 0xeb1b61bdeaf4157c, 0xeaeb1d3deaa39c3a, 0xea7df275ea08a68d, 0xe9b175c0e9aebe30, 0xe96b3733e94660e8, 0xe8e9a7ebe8e0a10e, 0xe8da177fe8d81665, 0xe8d3348ae8d10875, 0xe8c5def4e86c0dd3, 0xe8637150e84166a9, 0xe8338274e81d78cc, 0xe80c98dbe70b55af, 0xe6ed9edfe6ddeba7, 0xe6bb4251e6b69387, 0xe6b25faae6784f49, 0xe656af32e63e9b78, 0xe6010fe0e5ff906d, 0xe5e07d9ae5afd04c, 0xe58cf2dee552fa9e, 0xe5246e4de502c237, 0xe4e961afe462b248, 0xe4479789e4436b65, 0xe3d2d41ae3cbf960, 0xe36b4b2be31b2fbc, 0xe2ff6248e2be460e], fw [0xf68c082df63950e7, 0xf5d3c5a6f5aff9b5, 0xf5abeac1f56cc5a5, 0xf5389c55f51d5012, 0xf4ef4348f4eaf849, 0xf4e95e52f4d1740e, 0xf46a43fcf46571b1, 0xf45d92d3f43a7df9, 0xf3d97efef398e62e, 0xf39360a2f36af739, 0xf3596b28f352e65d, 0xf32975c0f2b43e91, 0xf25e5f3bf2383416, 0xf2322506f219e65e, 0xf20b57cdf2008469, 0xf1f79068f1d81be5, 0xf1866e4df17f89a9, 0xf17c0fd5f17b9fad, 0xf1510fdcf123d60f, 0xf11ef959f118bf08, 0xf0a5b0eef0804953, 0xf047aeeef02db7e7, 0xefe14385ef8cf75d, 0xef877c0fef7d54fd, 0xef75bf5eef64e797, 0xef46cd2eef37f4b0, 0xeef22066eeded4a4, 0xeecb5b7feebf025d, 0xeeb1ade9ee926db8, 0xee4cd15cee41aac2, 0xee3e8862ee08592a, 0xee06b407ededccda], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffacffedff82d04e, 0xff077b86ff05de0f, 0xfefa4d0afe9330d6, 0xfe461ca3fe333b37, 0xfe2373c1fe1984fa, 0xfdb7ff1dfd9c49d6, 0xfd99ac30fd97df32, 0xfd927a8cfd8f6dc4, 0xfd7b25b0fd78c40b, 0xfd5ce3dffd0c6156, 0xfcddfe10fcad887a, 0xfca6c12ffc673c91, 0xfc137acefc0f4a92, 0xfbda770dfbd731f7, 0xfb94251afb87654e, 0xfb667a0cfb56ef02, 0xfb3655cdfaf57bde, 0xfa709356fa444872, 0xfa351e8af9f63975, 0xf9de734bf9dcbaaf, 0xf9bb7670f9b4c762, 0xf9a054dff9997c54, 0xf998aaabf93d1572, 0xf8f80b59f8ed0d68, 0xf8bea790f81e59b6, 0xf78e5497f767d1d2, 0xf74f0d9af74b98c8, 0xf6a11c23f69e9874]]
def HTl7 : List ℕ := [fw [0xd2758d80d063f74, 0xc3cbff60c0b3ff8, 0xbefca6d0b9dfd43, 0xb97920c0b8b399d, 0xb880e8e0b804830, 0xb7bf40f0ab3fe78, 0xab3da9e0a0ce74b, 0x9d29d1f099d3ac0, 0x99aa6290995aa84, 0x985db4208ec94b6, 0x8c5e77b08b514b9, 0x88449940872c9b7, 0x8579b0607d20107, 0x7c903f8079b0e72, 0x768a9a3070299f3, 0x6e4105b06ce4f6f, 0x69f2f5706620322, 0x63014c4061ec7da, 0x5b35d34059158af, 0x580afb2057d4ce4, 0x524daa004d0b425, 0x4a1e5ce04954142, 0x47451d1039a3966, 0x337ba8203285acd, 0x2db0185029df3bb, 0x256a2c7018d5dcd, 0x17cf09901218a97, 0x107deb001005da8, 0xf6a66400ddf5f6, 0xa3284700a0d939, 0x90a608007dbe14, 0x6dd11a0054444b], fw [0x1ca58a8b1c46ed5f, 0x1c270cc51c0c94ca, 0x1ba8ff731b317c51, 0x1aa22f361a7df849, 0x1a3e06e91a2e1c84, 0x19f3622819a02b09, 0x1986fec519433ba7, 0x19262eab191a4a1e, 0x18f2f6bc18ae99de, 0x181bdefa16bda261, 0x165e750015f098ed, 0x15c4392a15c160be, 0x1555d51c151a86b5, 0x1500ac2114ac015d, 0x14a8284f14a68f35, 0x14931b1214650299, 0x146124651448e8b8, 0x13ef230013d2a619, 0x13b3875c138bba68, 0x138238ec1348e79f, 0x12eabe55127ce242, 0x125851621250da09, 0x11ea9a2811b8a7b0, 0x1188ba57115b7ded, 0x1122d92310cdb028, 0x10bcb09a109b8283, 0x1048c876103c40ed, 0xf9c9d380f80642e, 0xf6ca9df0f2d2afd, 0xed9f2cb0eae746f, 0xe3523a20dacc0ad, 0xda6b2610d816dbb], fw [0x2a25e2e029de6fe8, 0x29c9413529528762, 0x293ccf7328dabf5c, 0x28c445dd28adb93c, 0x286cdd812844ec1a, 0x27dbd17a2753cc8a, 0x272ebf1327116506, 0x26606442262e2e59, 0x26266d7e25ded0b7, 0x25a185cc259bdf95, 0x251d767e24baa3ae, 0x2454ef6623f27fa0, 0x23f2368723d2a4fb, 0x2329b9c522ba77ae, 0x2282574d222b2bd2, 0x21d15f9621a59258, 0x2199df31217f4ea7, 0x2179108a214887c3, 0x2146ed03213c063c, 0x212cc0ae2103a8a9, 0x20e1509120aa2482, 0x208ca7e4207b5c3b, 0x2031ae5c2012dce5, 0x1fe9834d1fbdb3ea, 0x1f8eee9d1f8444e3, 0x1f65a4a11f629ea3, 0x1f549f651ec2a69c, 0x1e89f82c1e4db908, 0x1df14f361ddb4fba, 0x1db90a031d598ca6, 0x1d4786f01d0d45db, 0x1ce7d8b01cc166f9], fw [0x39cfc25539bec6ce, 0x39917f9a395bab6f, 0x3935d0a538fb8e9f, 0x38e89af13865c58d, 0x37d21fd337aa6398, 0x37a4a8843779b4cc, 0x375d9218370cfaed, 0x3705b7cf36cdd1d0, 0x36c5526736af8b11, 0x36923c7536921d30, 0x364092b2361aafc1, 0x35ac0aeb359e2fc0, 0x359d960e35984ca2, 0x353fbb3c353a572c, 0x3539c9c935167140, 0x34bf436f34911dff, 0x34617a2733e9db6d, 0x33e2b58233c71ff3, 0x330978e33272d9dd, 0x317dbf35309309ea, 0x305d4cbf30518a0d, 0x301a59b7300fd229, 0x2fbb05002f92f803, 0x2f172e202e8e4f5d, 0x2e68d3182ddc0998, 0x2d7f8aac2d1476a7, 0x2cb0861e2c8cb45a, 0x2c0137932be8fbe6, 0x2ba064be2b6b2fce, 0x2b1a1e142b135742, 0x2b063c3c2a8cc2d4, 0x2a5969772a40bc9d], fw [0x47a3966d4756f5eb, 0x474f01354748a588, 0x470b5adc45dd2a89, 0x458775854574e9fe, 0x4547e3f54513c256, 0x44ef9f7c44e77fd2, 0x4496f09d446feb76, 0x444dbd7e43e759da, 0x4350f5874346f1dd, 0x433c6b3c42ba3142, 0x424bf5d64246b259, 0x41f97ca541c912f3, 0x4168b785412d442d, 0x411f6df641004d18, 0x40ec75ea407e4874, 0x404ebf853fa7f2e9, 0x3f4d4e0c3f311502, 0x3eb3aed63eb17834, 0x3e5e85db3e555c48, 0x3e2960c83e067692, 0x3deffda93dc680ac, 0x3d8c966d3d5d7181, 0x3d4790323d4198fa, 0x3d1c46143d094a83, 0x3cdf8bb23cb6f048, 0x3c789f8a3c66edcf, 0x3c343c3e3c135d29, 0x3c0c7bbf3c0485f5, 0x3bda3e843b8f9d56, 0x3b44597d3b1e1a43, 0x3ac5e07d3aa6cd75, 0x3a3588a939f7f98f], fw [0x55781877554f08f1, 0x5522529954eb7725, 0x54e451f354ab6ef7, 0x54682ac75463697d, 0x54359b9253b74331, 0x53a1935a53821e1e, 0x5323e45a52cd12b3, 0x52c8a2355298e211, 0x51bfab2551b602bb, 0x51a3e6af516c1a7f, 0x512fff7b5115023e, 0x5095d087500f5886, 0x500148c04f8e45ff, 0x4f5482604f1ddc75, 0x4efed7c14ee441a1, 0x4e544bf54e512a41, 0x4e4dd21b4e43f037, 0x4e281d604e105496, 0x4dcfe39a4daa8636, 0x4d82ec724d20bea5, 0x4c35114a4c2bcb84, 0x4bf79e334bf15f51, 0x4beaf9cb4bb20085, 0x4b9a8d434b82c8b0, 0x4b7ea41b4b5cd78a, 0x4b04c8414adff47b, 0x4ab466b54a70100e, 0x4a604f3e49d63aa1, 0x49cc5d2a491e29f7, 0x48d08f7d48ae8f55, 0x4890645048635627, 0x4848484f4823a67c], fw [0x638b0cf96369aff6, 0x634b7d51633b26b2, 0x6310dab862e54610, 0x62a4db6f62795155, 0x61ab092f613e87ea, 0x6114cb796112fe8f, 0x60d752ee60b594e0, 0x60a4ef9b609a4e96, 0x60596f1a6038b1d1, 0x60088f0a60009dc7, 0x5fd468535f664393, 0x5e8031dc5e7608f2, 0x5e396b535e0be0af, 0x5e070d025df914ee, 0x5d9f47e45d6b21fa, 0x5d3e23ac5d23e15f, 0x5d0d1e0a5d07a855, 0x5cb3d5845ca7040c, 0x5c67529d5c322d8a, 0x5c2d64a55c0ffea4, 0x5bdaec125b3a1944, 0x5b09dddc5a95eb49, 0x5a8d839b5a7ffb34, 0x59b02ab45993f1aa, 0x59401730590f470d, 0x58cbadd957b158db, 0x57a4b32c57a05b33, 0x57881f865719ccf0, 0x56de10cc56d6f65a, 0x566ad6ef563c58e0, 0x562fd35b56111516, 0x55a77cdb55a689c0], fw [0x71fca6aa715eb27f, 0x715324e970e02a5e, 0x70c875dd70c82e78, 0x70845362707eb39f, 0x7073f1be703f3cb0, 0x6fe73cc46fd1609d, 0x6fbc39a56f995969, 0x6f44c65a6f2d587d, 0x6f0692ce6e5954e2, 0x6da0ae7d6d98a045, 0x6d4790096cab7f77, 0x6c7873ae6c39ce8e, 0x6bc394456b92dc23, 0x6b22314c6b061b57, 0x6ade10a56aad6287, 0x6a509bd469ce3186, 0x69b584f56965a44c, 0x695fbe53690c2dad, 0x68e0bc9a687ca1b0, 0x682e974e67b74cc4, 0x67b16cb467a5818d, 0x675b146c672e592d, 0x6718687b66fca405, 0x66d961fb665b0623, 0x665a7adb65f45f23, 0x655a061665487668, 0x652f0524652b25b2, 0x6527780264ea7a9d, 0x64e4cf9d64cfe3ff, 0x64b847586487be91, 0x64879ac1642002b2, 0x63e93fd763c32764], fw [0x81e4ad7f81d9e864, 0x81c9e51681bdf114, 0x815dac4e8145ad60, 0x801cb4de800ef609, 0x7f4d57457f4c43d9, 0x7eb87ba97e9cb733, 0x7e9bcba87e9b6b5e, 0x7e996dd47e83904b, 0x7e5461c97d893e8e, 0x7d862ac27d5b370a, 0x7d55265b7d52eb97, 0x7d5128657d23c7bf, 0x7cfa19447c8a2e9a, 0x7c0c4fe77c001358, 0x7bdc7c587b8aa656, 0x7b62b1597b345e04, 0x7b0d885e7a70da3b, 0x7a16069079ab6028, 0x79688f7478bc101f, 0x7855a80e78363c41, 0x77d8c4ff7721ec50, 0x77219515770a6776, 0x76ff7402769f3c88, 0x767cbdf8760f33ae, 0x75ed28b475dfe5b6, 0x7595f8a2758ddb5d, 0x75438015751834a2, 0x74f894c974ecdfb8, 0x749ef95074915542, 0x74766b8f74196194, 0x73e7a86973cec648, 0x73794ce6736bbae6], fw [0x8ff0b8058fb7bcdf, 0x8fb14e9b8fa8328e, 0x8f9b03018f2a3099, 0x8f16f4678e88d486, 0x8e513bd48e44bafc, 0x8e43ff0f8e3b9cce, 0x8deeac278d2ce1c8, 0x8d1bae0a8c68392b, 0x8c383b748c10ae1d, 0x8be2de5e8bc0004d, 0x8b7741d08b6ed976, 0x8b18fb928b0cbe6b, 0x8b0930638aeaca18, 0x8a802a128a77952b, 0x8a68917489562827, 0x88be1d188852f924, 0x8835d1cc88283497, 0x88038b2587af2244, 0x8755640087510c07, 0x8738d05a86ded6ea, 0x86914dce8663cd4b, 0x8638329c861b6e99, 0x85d08b938597fa06, 0x858cbe558531a7bf, 0x852a1df384ca0088, 0x847d10e384567d50, 0x83d59ed983accd39, 0x839add3c8363a773, 0x836294f583334f12, 0x83324ba88324643f, 0x82fdb5d882c10df0, 0x82a3f65682488928], fw [0x9f1a22e09ef5772e, 0x9e0a05b69df90b5f, 0x9d9653129d91c0ac, 0x9d380d349d322185, 0x9cf7a8c29cca3121, 0x9c7f4dfe9c115599, 0x9bea0b249ba9daa3, 0x9b3d9d989b363dc3, 0x9b3121c39afdd781, 0x9ae3e9fa9ae114c8, 0x9a014ca899cbbc33, 0x99b30fab9988ba99, 0x993944ac9930d252, 0x9916552098e6b3a9, 0x98e41bb198a11efb, 0x98916d6e988c0c68, 0x97621d8896f679ff, 0x96c154ec9689005b, 0x963f590095c58e01, 0x9567b35f953701e7, 0x952e1c5794fee1f3, 0x94fd107894e829ab, 0x94ab514d94386f65, 0x93f428b49393d9a2, 0x93646eb09305f2fa, 0x92cd7ccd92962911, 0x92558c4391ed4b85, 0x91c5b0e5919382c3, 0x91898570914f8f56, 0x913e59c890c5949d, 0x90960bb7907ab605, 0x906645b49051924c], fw [0xab82eaa7ab68ba69, 0xab59a68cab51fcdf, 0xaaf1eda6aac651db, 0xaa6a7eafaa579f49, 0xaa3bdad3aa142b43, 0xa9d4097da9b971b1, 0xa9b74e58a9b29a89, 0xa979d10fa9031d82, 0xa8993ce4a84c817f, 0xa8371e58a824a69a, 0xa808e510a80658e2, 0xa7b5d099a7b1582e, 0xa71fd942a7025e32, 0xa6d29d24a6b04362, 0xa697171ea6743b7b, 0xa661b67ea645bb06, 0xa62673a8a5e3b312, 0xa5ddbbd8a5dadd54, 0xa5855b74a5279f5a, 0xa521a2bda50f63ad, 0xa4dc23ada4b29e10, 0xa406c24ca3f4cbae, 0xa3ed15c1a377e89f, 0xa34ca438a34911b2, 0xa301f4f9a2d50141, 0xa2a3c0a6a29e97a2, 0xa29946d2a2441dd7, 0xa21905caa1dda370, 0xa1b3e8afa1aaa0cc, 0xa19bad02a18c216c, 0xa09fb8d3a04360d7, 0xa00dad769f34db4c], fw [0xb6c00afcb6ba5bf2, 0xb669362eb66800c1, 0xb625e7dbb5c81718, 0xb5ba03c2b4a8acb8, 0xb49f7d9cb4738f40, 0xb46e4b4bb4642950, 0xb423ea1cb41820fe, 0xb415083fb3ffb47d, 0xb38a1e52b37931c8, 0xb314f1c7b31345c9, 0xb2f44a16b2c22088, 0xb26db7fbb2232abc, 0xb2203264b20f02b8, 0xb208659bb1902b5f, 0xb12c3734b1250ec0, 0xb10297f9b0f65e34, 0xb0f4dc38b0e1ee62, 0xb039d21eb030baf6, 0xb02c1f96b01d2090, 0xaf851d2faf794420, 0xaf7864feaf76d8c3, 0xaf68150faf083a20, 0xaf02cb13aee39c6e, 0xaee19ef1aee177ef, 0xae9b4c0dae8266d9, 0xae79d280ae71ee68, 0xae3cd907ae33902e, 0xae194a23ad87e1ee, 0xad07c68daced87ba, 0xacd8e59facb868eb, 0xac4686adac1e5d0e, 0xabbbd87eab943be2], fw [0xc177ac1cc16974f9, 0xc1443397c13579cc, 0xc1352291c0632795, 0xc04cea99c04c6bb6, 0xc046bc8bc04146f1, 0xc03092b1bedae16d, 0xbed2ae00be9d925d, 0xbe58ab2ebe372a4c, 0xbe20e4f4be1875f8, 0xbdf90404bdf4afe3, 0xbdc6f948bd816dfc, 0xbd6fb3ccbd61a266, 0xbd437dccbd2c9672, 0xbd1cdd83bd1974fa, 0xbcebe9b4bcbff8b4, 0xbbf0b5ecbbe09909, 0xbbd31ad6bb49bfe5, 0xbb1fe46cbb1b9333, 0xbaf3c63fbad91e74, 0xbad1d6fcbac9041c, 0xb995b014b9810f9c, 0xb938f717b9184df9, 0xb8e9e18ab8e50bcc, 0xb8c8dd3fb8b80787, 0xb8ae6322b86ce25e, 0xb8431546b803a9f8, 0xb7d7dffbb7b4bcbd, 0xb7ac2dc1b79cdb2d, 0xb75fd318b73cee0b, 0xb735dad7b70dfd16, 0xb704a90fb6ece873, 0xb6e87005b6dae536], fw [0xceccf187ce96e020, 0xce68d426cdc87019, 0xcd7fa439cd7bb559, 0xcd77a942cd6bcc56, 0xccc77039ccb155b8, 0xcca22f28cc9d827c, 0xcc934a4acc5d6665, 0xcc52287fcc412d5b, 0xcc34edaacc2ffed2, 0xcbd6b47acb593adc, 0xca949aceca57895d, 0xc9c708a1c9740949, 0xc913e19cc9091338, 0xc901eb08c8e75a7e, 0xc8d730d4c8a2ab27, 0xc897647dc86954c1, 0xc81e849ac7d9e54c, 0xc6a72ad3c6818b1d, 0xc677a1d6c67205c0, 0xc62ab273c5faf4c0, 0xc5c9459ac5c54d75, 0xc5bd8068c575dde6, 0xc555aa38c507aa14, 0xc4af92c7c4a93077, 0xc47fe692c45d7a3a, 0xc45c0221c404a7f3, 0xc3e2b8b0c3aef936, 0xc35c5101c35397a5, 0xc2c48a7cc2ac54e6, 0xc2a24e9ec27e2da1, 0xc269358ac1f7b277, 0xc1ddc961c1cb2247], fw [0xdcb174c0dca1d5a0, 0xdc450e10dc00d901, 0xdbd6758fdbcebd0a, 0xdbcb4336dbb60fa8, 0xdba7103fdb6c8952, 0xdb3511c3db0db162, 0xdac4b292da502c19, 0xda08501dd9fa98f9, 0xd9ec8ba7d9cc885e, 0xd968646cd93dbe15, 0xd907b68cd8f22235, 0xd8a89066d8a6ea2d, 0xd8578c8bd849edb8, 0xd832495ed7f7d4c3, 0xd7335f82d72bda03, 0xd72878bbd6d951cd, 0xd6ceec31d5da3d4b, 0xd54f1122d536666b, 0xd501b594d48cd481, 0xd47e7d98d40a9bdd, 0xd3f1474ad3b674fc, 0xd3a57c82d3990188, 0xd3289973d3203bd6, 0xd2fa04f2d2dd6311, 0xd28bf33cd267bea9, 0xd26686a0d2108a8d, 0xd1c2afc0d1a1828b, 0xd113055ed0ba43bd, 0xd0ac3f02d08382f3, 0xd04c8395d02b3a7d, 0xcfe14081cfbb186e, 0xcf966b2ccf3cee5b], fw [0xea251585ea069225, 0xe9ef7a30e9e56b40, 0xe9d64dece9b175c0, 0xe972fd1fe8d10875, 0xe86b2e21e825f325, 0xe7ec96c3e78e5319, 0xe78d9176e7171cb9, 0xe6beadeae6bb4251, 0xe6b66ff2e692db7a, 0xe67ab73de6784f49, 0xe66df7d0e624e315, 0xe5580980e51dcc99, 0xe4f77776e4489913, 0xe3fd7993e3e14089, 0xe3212d6fe2fa4125, 0xe286261ae2329574, 0xe17094dde1671bcf, 0xe11b1dc9e1149fd9, 0xe10a077be0d4e268, 0xe0c56a07e054c0f4, 0xe036df90e02736c7, 0xdfbbf906dfb7449e, 0xdf680dbcdf2941f2, 0xdf1ac6eadf18c5e3, 0xdf126f6fdeefe5e2, 0xded90c50ded026c0, 0xdebedec9deb37be7, 0xdea2e1acde4017d4, 0xdde6b79dddd9b792, 0xddd98b44dd15f114, 0xdd0af301dce10a49, 0xdcdf277adccb5ad4], fw [0xf81a0595f7dee370, 0xf7c31efaf6d8e869, 0xf629b4d0f620810b, 0xf5e6c568f5e02b02, 0xf5cf7b8cf5cf65fa, 0xf5afe9f1f58939eb, 0xf56cc5a5f557fcdf, 0xf507c691f4cc48d6, 0xf46b2cc5f44f684f, 0xf441cec7f42ed530, 0xf40e2b0ef3d2ec8b, 0xf393d75bf38a885e, 0xf37908ecf31a0c5c, 0xf2acca60f2383416, 0xf220aebdf1fa92f6, 0xf1ee8be8f17f89a9, 0xf17c0fd5f17459e8, 0xf1536297f13da65c, 0xf13822daf123d60f, 0xf0ff2cc6f0f4cdd8, 0xf0a7c9baf02db7e7, 0xefdc2bb4ef85bd7b, 0xef7d54fdef2926ae, 0xeefdcb40eeb70d0c, 0xee7d41c9ee320762, 0xee08592aedf9d1a7, 0xeddef563edddc04c, 0xed96d617ed8b761b, 0xed7eae2bed453660, 0xebe456c5eb7fadd9, 0xeafa70b9eae72fc4, 0xeab1f4e4ea91d1c2], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffa419c5ff2e850f, 0xff176f86ff08670a, 0xfefb34b9fef02b5d, 0xfe8e6303fe86bf3b, 0xfcd23939fca784be, 0xfc8d890efc8a0f3a, 0xfc673c91fc642af1, 0xfc5784c7fc52dffc, 0xfc3cadd5fbe3267e, 0xfbae7ec5fb768b5f, 0xfaf1d8c6faeab5df, 0xfadc11fbfac1409d, 0xfab0c6d6fa454ba2, 0xf9431ca5f916588f, 0xf8ed0d68f887e1a8, 0xf87a8a74f8467837, 0xf833e11cf832cdab]]
def HTl8 : List ℕ := [fw [0xed96d617e9d64dec, 0xdf2941f2dbcb4336, 0xd8a6ea2dd7335f82, 0xd3a57c82ca949ace, 0xc8d730d4c86954c1, 0xb70dfd16af02cb13, 0xabbbd87eaa579f49, 0xaa3bdad3a8993ce4, 0xa3f4cbaea377e89f, 0x9c7f4dfe9ae3e9fa, 0x98e6b3a996f679ff, 0x96c154ec94fee1f3, 0x94ab514d92cd7ccd, 0x919382c38f2a3099, 0x8e43ff0f8852f924, 0x87af22448145ad60, 0x7855a80e7721ec50, 0x6e5954e26d98a045, 0x6a509bd46965a44c, 0x68e0bc9a6487be91, 0x62a4db6f60b594e0, 0x60009dc75f664393, 0x5c322d8a57a05b33, 0x57881f864c2bcb84, 0x4bb200854b5cd78a, 0x45dd2a893deffda9, 0x37aa63983539c9c9, 0x26606442217f4ea7, 0x1c46ed5f15c4392a, 0x138bba680f9c9d38, 0xf80642e0d063f74, 0x8b514b900a0d939], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfadc11fbf441cec7, 0xf37908ecf220aebd, 0xf17c0fd5ee08592a]]
def NB : ℕ → ℕ
  | 2 => 1
  | 3 => 1
  | 4 => 2
  | 5 => 7
  | 6 => 26
  | 7 => 19
  | 8 => 2
  | _ => 0
def HB : ℕ → ℕ
  | 2 => 0x11dae0da
  | 3 => 0x74a72de
  | 4 => 0xc055ccd6000a13fd
  | 5 => fw [0xe28c7920, 0xbcdac87b975051ce, 0x7310e99750f7b675, 0x28908ac4010e7046]
  | 6 => fw [0xf69e9874ededccda, 0xe2be460ed8f22235, 0xcfcc5bc0c6435446, 0xbcdac3e6b204c689, 0xa6ab9c8d9a3e3286, 0x9240c74e874026f2, 0x7d16700c755e5340, 0x69e75d005ebf8ed9, 0x55ab1f884d56d4e9, 0x443f2e7a394af7cc, 0x2f2bc5c125f0f33c, 0x1ca3570613a03838, 0xac662f000120e3f]
  | 7 => fw [0xf832cdab, 0xea91d1c2dccb5ad4, 0xcf3cee5bc1cb2247, 0xb6dae536ab943be2, 0x9f34db4c9051924c, 0x82488928736bbae6, 0x63c3276455a689c0, 0x4823a67c39f7f98f, 0x2a40bc9d1cc166f9, 0xd816dbb0054444b]
  | 8 => 0xee08592a00a0d939
  | _ => 0
def HT (s b : ℕ) : ℕ :=
  match s with
  | 2 => HTl2.getD b 0
  | 3 => HTl3.getD b 0
  | 4 => HTl4.getD b 0
  | 5 => HTl5.getD b 0
  | 6 => HTl6.getD b 0
  | 7 => HTl7.getD b 0
  | 8 => HTl8.getD b 0
  | _ => 0
def PTl2 : List ℕ := [fw [0x12, 0x2100012200008220]]
def PTl3 : List ℕ := [fw [0x2d32300352430006, 0x3120000201000931, 0x20008314001e2200, 0x2310044303002, 0xb3230028323001f3, 0x12001e314001a313]]
def PTl4 : List ℕ := [fw [0x23323003022500, 0x32050018321001c, 0x320000f332000b33, 0x100f225000063150, 0x13130085203009, 0x24200b3312005b3, 0x20011e20200d5240, 0x90221006022000, 0x54231001d3320080, 0x240001a313003723, 0x2005a63000912400, 0xb334100a024300b, 0x920200ceb010145b, 0x40009a2400048323, 0x1302000630400, 0x73240003d3200087, 0x3030001350018423, 0x30224001b2400, 0x7a33100c0302001, 0xb203004d25300662, 0x30076205006b302, 0x5a712002330100, 0x3204008333000dd, 0x32100d6323005e31, 0x633000462310, 0xc03130004232001, 0x5330010a30100422, 0x400027203001b331], fw [0x10a3, 0x500080323007b331, 0x7021200bc33401, 0x69331000a3300064, 0x331002f225005e32, 0x30024214005a3120, 0xfe224005ab1200c, 0x8243009332100363, 0x1300fd2120008221]]
def PTl5 : List ℕ := [fw [0x89253009a25001, 0x82221054221300ce, 0x2140276332004173, 0x8524100642420, 0x4d730202e6250055, 0x8221011732103352, 0x23032a352003e332, 0x3fb250003725000, 0x4222301843140031, 0x253036c250002a25, 0x1023321602b97300, 0x388214001b260006, 0x5641036420400d42, 0x2100552240073221, 0x3302020721602, 0xee332004922500f0, 0x7300065b0204f420, 0x3011f20100332350, 0x6500000d122103b, 0xd31304a124003693, 0x13001121404f3240, 0x21a252025822403, 0x1822400742210154, 0xb53035621202ae32, 0x4dd240023d2240, 0x4b5645019c216028, 0x133201db72003492, 0x601596240353241], fw [0xdb315014935101, 0x8e253006d215031f, 0xb530159630017c24, 0x104f9360020b2210, 0x10cb510293302005, 0x3213020e20201ab2, 0x24002521001a4630, 0x3e215013c20500, 0x2822400fb34104c2, 0x2400141250041634, 0xeb343040c3400, 0x65b5400df33104a, 0x2240031822602d62, 0x400292223029a315, 0x1f7340011825201, 0x112500041b2402b9, 0x6320566302024731, 0x4014531000e53410, 0xea241013222500d, 0x6342015320403822, 0x12010723100d5240, 0x1232009b30102, 0xc9216026b3210338, 0x22301a3312042632, 0xf823400513510, 0x10c7240416303043, 0xa25000b322300f07, 0x20004b220010c000], fw [0x28525003b134102, 0x1a22400b924303fc, 0x321016024301a4b5, 0x3033321602622500, 0x27c24100f0632029, 0xa341004175102782, 0x500248251019c214, 0xef213029223400, 0x6924100642310249, 0x2510378330022a25, 0x520340005e2400, 0xb5315005924100b, 0x332502173210159b, 0x5300f831202b9b50, 0xad212036425002, 0x6fb1401ea24200eb, 0x32101a3331010424, 0x1333002142100, 0x1dd24001ff30201b, 0xd22102fd220028f3, 0x302852300325b41, 0x56825001f922100, 0xde25001c525000fd, 0x243010cb5301c124, 0x1004231500416350, 0x25023200f0b5402e, 0x4341026f630010ca, 0x3101597200566702], fw [0x154a24049433003, 0x7324000b923204e7, 0x2050108351021e22, 0x3003124000732040, 0x2b23200b932501f, 0x8212009635203d42, 0x1300c233200d3321, 0x330242006f20401, 0xdb624041635004e7, 0x206020e205020721, 0x5001331001682120, 0x1092030376202030, 0x624201e422502ef2, 0x5203e32210340232, 0x783320154a2300, 0xd3320017e2210109, 0x20602043310154a4, 0x302c925301812400, 0xbe3200021314005, 0x1316019621300d33, 0x43001631500c0362, 0x19c21500f023201, 0x8122100513310207, 0x21402a9223041636, 0xf064102cb2130, 0x2a126001dbb34029, 0xb241014e22000863, 0x61010c6140110634], fw [0x421000b333002, 0x8e352033f21500db, 0x3130008210036422, 0x101d4315024f2600, 0x325a30026d362019, 0xd332014720602673, 0x5204032500184351, 0xf4214005132103, 0x7321204292400415, 0x3100041a4303bd35, 0x1009222103b83410, 0x6d2160051314032, 0x323202b224003192, 0x3203172410053216, 0x2a22400325b5301, 0x54a2003d426303bd, 0x314003e216001732, 0x1003623002b72150, 0x1f6342032560403b, 0x3241036821503a22, 0x5302523320039210, 0xaf221065631000, 0x4823500f53150460, 0x221005c241037f23, 0xcf35104253120, 0xf0631039f240007, 0x4220036b25000d63, 0x1501aa2210366223], fw [0x18f323018c31300, 0xf0b5303532510072, 0x2150182341009531, 0x20065b0301e92240, 0x10c710050524000f, 0xb52024731503242, 0x3203c624000f8324, 0x35324301a471400, 0x8320301cd2210101, 0x23400be210054123, 0x2ba320025d3410, 0x482360110a23011, 0xf332004173101183, 0x130065a1304b2253, 0x4ae2430566b0201, 0x29214006c22100f0, 0xa4300af234011a31, 0x400f235200552210, 0x10b321048d251004, 0x1b2302ba362009c2, 0x320034204008c214, 0xd3331037d33005, 0x20330007c2320145, 0x3610110b4100f421, 0x600c235200be3340, 0x342210325230015, 0x9b52011520300572, 0x21018431601c4334], fw [0x4c333205ff, 0x24000f421004d124, 0x24333104163210, 0x1e122402f124004e, 0xa232050723203256, 0x3005d52500036231, 0x41b1003d130201, 0x54a25021a33102d7, 0x2400260360020632, 0x10494225031f6240, 0x11522100b221201e, 0x321030935102c42, 0x5001602250336213, 0x3ee220041531400, 0x3221001cf3310218, 0x2300545205006f20, 0x5016b2140110b530, 0x4822001ac352011, 0x73002cf32403f33, 0x2503eb33201ac330]]
def PTl6 : List ℕ := [fw [0x2763050085a2103, 0x26342000e2430309, 0x203025135102ab34, 0x3031eb5000e7b530, 0x36b410139350026, 0xcf31012d20701c83, 0x72004ca510154b62, 0x165251023323000, 0x3214049b2060253, 0x214049a207002500, 0x21fb12030d3600, 0x20920500e2640035, 0x7a4301d532501143, 0x2000157160014352, 0x139360031e73001, 0x37207039b33200d9, 0xb6401a4a53007420, 0x40087240045e3600, 0x1ab37001a2a53001, 0x50000210a51015f2, 0x3000100000042340, 0x11330403c730404, 0x7136003263120137, 0x204049220400a2a0, 0x3002561300413210, 0xc00001f033002e, 0xaa52034661501f5b, 0x3019e22402d6205], fw [0x8d22103a863603, 0xfa250003a2140475, 0x304035f2210183b6, 0x200ae30202172030, 0x49a2050150203006, 0x4b50026cf3000342, 0x2100173010387350, 0x14ab5100f461300, 0xaba1601b423400f8, 0x3130030214000b30, 0x7016e302017c2060, 0x35c22102c2315004, 0xc000012e240049f3, 0x400226a030075216, 0xf8323014ab3101, 0x72b63002623503c2, 0x33201d7a130210b5, 0x2016b224026cf320, 0x1cb321022c224027, 0x33300099a2604703, 0x40030a3700375a13, 0x1e6220023d23001, 0xb203004b22100f5, 0xb41017aa02047137, 0xf4b5401be2040, 0x390000036000020, 0x8260036da30002c2, 0x3001021401bb350], fw [0x30f3020383a4200, 0xad2300019210002c, 0x224001b21003a120, 0x2024d36002ff2300, 0x1a2b23009ab61001, 0x2320005323500402, 0x40010e2130016230, 0x7ab40009f21203, 0xa8a0301c832603bd, 0x626017aa0501d821, 0x30251371021c2400, 0xe4370002322101e, 0x4230044130403a8a, 0x1400623410441360, 0x2bf350012ab4303, 0xb5205043d2050085, 0xb3000abb50013333, 0x200a834002152060, 0xa33000b4232019, 0xc205000a32400dd2, 0x300015a5000b5240, 0x41234039720600, 0x99a20020b205005c, 0xa5101f334001bf30, 0x4003e21403152040, 0x1b3320183a03006, 0x7a720001f3, 0x1035e2070199232], fw [0x173340005425002, 0xa3b620369250009a, 0xb15004721000d324, 0x23731301d7b230, 0x20324300a271500f, 0x4a16007124002423, 0x3003d9340004c242, 0x201213013720602, 0x373120324370009a, 0x725040734001e624, 0x3043d20600792140, 0x263200085b06007, 0x6215005321200ad2, 0x21017b3600040203, 0x38301040a32500, 0x352100369230000d, 0x3210384243021aa5, 0x3013b31200583500, 0x85716003230102f, 0xf205003c25003b72, 0x40099b50023e216, 0x30a31602de61400, 0xd322101e231500d9, 0xa01035e20401a033, 0x44320600772210, 0x633230032250007, 0x2b01020ea53002f2, 0x3004343600078715], fw [0xa02400039b6200, 0x36b62000cb0400a3, 0x2500258a6301b620, 0x402f122000423500, 0x3692070184325007, 0x723001fab1203222, 0x6002571001b8330, 0x330370005233003, 0x23321008021301b6, 0x2070352204022fa0, 0x30093240002d3120, 0x1ef225006e251034, 0xc2260019321025e2, 0x23037a205006e205, 0x3c352047a32000, 0xc326003393400038, 0x342030a35000b721, 0x200e262603673600, 0xe0304006334002f, 0x5360006231501fb2, 0x4017ab530460240, 0xe1232004133003, 0x6623001063200123, 0x3400398240022c32, 0x1005731200932130, 0x21b340024236203e, 0xab0301ef24302cf3, 0x403252050182212], fw [0x112243009d20701, 0xab30500d834203e9, 0x204026c100017c23, 0x1ff20700193200, 0x25b2101b620500d, 0x2214033035004682, 0x5000730101df206, 0x14320020920700, 0xca301021ab230039, 0xa420258a61002d30, 0x20036a32008d3010, 0x15b250106b6201a, 0x2a04033120604972, 0x5001283500095260, 0x136221018824301, 0xe422101923320020, 0x21200bf207009024, 0x2373250010b250, 0x114340008d250008, 0x5330020eb6303fe3, 0x2000d306008e207, 0x20920401a2b6400, 0x5d30304232030339, 0x312000cb26030a30, 0x6021520302413040, 0x3be36000ba23501a, 0x8321016022102e63, 0x40196b53045e340], fw [0x2123000a322100, 0xd82500258b23005c, 0xb650443207022c22, 0x7004637001fb2030, 0x4b2420422262001, 0xd232032436000482, 0x2101f93320055b64, 0x3a7350000231501, 0x7aa0600fd2340282, 0x21402eeb5102fd35, 0x4cb6502443600, 0x12223001c9205009, 0xa3310106b2500373, 0x21006322500c9240, 0xc8240013930400, 0xbb312021fa050418, 0x24300bf205010673, 0x5040120404503040, 0x10522101c032100b, 0x32100183a0203803, 0x300319b600295a42, 0xb925102be20401, 0xce320046063500ae, 0x23200523120039b6, 0x40036b6301da3500, 0x10fb200310230007, 0x876000ee2050106b, 0x50014a7300226b62], fw [0x10636021ab1402, 0x26a02043324000a1, 0x221039c21203fd20, 0x5021aa0401622210, 0xf9250047b204041, 0x660600c922003e1a, 0x30000a32700a1230, 0x1c3203033232100, 0x2f33100232010165, 0x2320150240006d23, 0x1015021200e13120, 0x3af240004c602006, 0x3230012830300fa3, 0x400025a040095220, 0x72b6501e823202, 0x5b41013c21300e2, 0x24000d822100da21, 0x1203023e2170, 0xdf25003d6204029, 0x873100dc24001333, 0x4101c230403cd225, 0x42b262049220500, 0x74205005cb610474, 0x30400e5a4003be34, 0x2c21300ed3210, 0x2c633001fab53044, 0xb24301f57400064b, 0x2400df2310410204], fw [0xa320012924000, 0x6d2210387340036d, 0x605008c221002c31, 0x60144250002a3210, 0x2b82310277217002, 0x92030281a0500573, 0x301f0350027b350, 0x209206048631201, 0x4f21501f57600048, 0x204022fb51007420, 0x604912500263b600, 0x3043140015a43011, 0xc240020b20400256, 0x3600a2b60005e224, 0x116240008823200, 0x85b0401a53300010, 0xa140112240038cb6, 0x26c500027b3600, 0x46820403a8a04029, 0xf616034d304047c3, 0x6000b720402f6313, 0x2eca520090b6300, 0xca54013e2120308, 0x33000e43500060a6, 0x2d3400266a150, 0x112220014f205015, 0x32310443204009aa, 0x4100f7210025b207], fw [0x17362014c20402, 0xcd33002c2a0300c3, 0x2070183640004634, 0x2ecb42001d2100, 0x1f2310053316007, 0x8b600078b05015f2, 0x5001143500113303, 0x29f216009524300, 0xfe33002fb20403e4, 0x606005f203001823, 0x100c923000172310, 0x6f302024431301d, 0x761603a63710258b, 0x14009f202033e205, 0x153321004c63101, 0x7fb03010735103f3, 0x304011a330013331, 0x5007c215031a3300, 0x39320502e4207003, 0x6a30000b24100ff3, 0x52031ea4302a1202, 0x17f71602b234001, 0x4c23000366240126, 0x2100290204042a31, 0x6040736000787400, 0x13120500a3202005, 0xf212012c25004723, 0x3001ba3040039631], fw [0x9d221003c34301, 0xab3400180241005c, 0x6500078a43004c23, 0x101d7000021fa060, 0x3d32020159720006, 0x461500a120502803, 0x40020d304024d340, 0x3152050072a4303, 0x3120300ecb65034a, 0x23001fb206030730, 0x40197304004c6500, 0x7a635001b370014, 0xa101005834002107, 0x300283b6400a8305, 0x2ecb62018c21000, 0x532000e2b350090, 0x6300010760009f33, 0x2001623101b62060, 0xd3242036734002b, 0x42040060a3203222, 0x34008821403ada40, 0x5ca4301e033002, 0x7336002082300397, 0x2050460640000e22, 0x30106720037b2060, 0x5d3130266b53018, 0x7b50015025201613, 0x4001122250064636], fw [0x3be30502e860602, 0xc2b5301f43200102, 0x204004630501ae22, 0x401d77100064a150, 0x663040424220043, 0x60501a830500c92, 0x2102ecb0301f9341, 0x1bf321010f75102, 0x50320005b22100ac, 0x31303fd206044f34, 0x33936001c32500, 0x2fc3050231330049, 0xf370016d34000212, 0x20019d2230175210, 0xa2a24049632004, 0x70330019825200cb, 0x33003aa3060085a2, 0x40460a4000163040, 0x23b340017c204038, 0x7330004326101683, 0x30031eb230397203, 0x162352031cb2300, 0x9961501ae20301ae, 0x25200a263102eaa0, 0x30085a5400373700, 0x1be21400ac30401d, 0x7b0403a734004413, 0x7001f4330004ca42], fw [0x281a0601dd25301, 0x133130324350002f, 0x3420049321001631, 0x400fb22401c52070, 0x1dc252011e20300d, 0x7316041022100023, 0x3200032040239340, 0x4a1304010520401, 0x54b64000a36200c3, 0x25000fd332037b20, 0x300d1303049a2040, 0x2d1205026c72001d, 0x424303b020200e26, 0x25014ab640205b60, 0x78360005833000, 0x3031301df20401ce, 0x21202e8a40024633, 0xf4a040090a400, 0x47630201ab320016, 0xe34000043030072b, 0x6002dd3600139307, 0x140b6300ef31403, 0x722050266a1600e3, 0x31201bf263017fb0, 0x6005632004422060, 0x235221003323000b, 0x33200059240007e3, 0x60010a22103af260], fw [0x32ab4300c320401, 0x661501602200158, 0x203004532101d235, 0x28363000433240, 0x183b6403dd213008, 0x6340009ab3101f93, 0x15007a710017fb25, 0x99a21000236101, 0xbb36001a4b60031c, 0xb140458205016d24, 0x101fc263029fa160, 0x217250004b203026, 0xcf40011026001c6a, 0x40006b352028a350, 0x16621201f125203, 0x75606011e22500c4, 0x231002d360025434, 0x1019730700f56350, 0x85a2503bb32503e, 0xda5301eb25300ec6, 0x32018532103ed630, 0x57360007b20500, 0xe56360014362041e, 0x22003e1a420036b6, 0x1e525201533400, 0xa122000b5250042, 0xc6060212b6000353, 0x21024530403b4214], fw [0x247321023525302, 0x3421300f9342016d, 0x321013433201fe33, 0x30a30400b72020, 0x132305022724303f, 0xe325039320400322, 0x40049f3600405330, 0x8e205019e23102, 0x432100623710386, 0x3400037306021524, 0xe2a40017b3050, 0x1fc205032221201a, 0x4b250436312026a3, 0x50004237001a2b25, 0x3e1b32010026001, 0xe42240337350012a, 0x6250441350033930, 0x5010f31004713050, 0x21722301a0312016, 0xc2210196b2102132, 0x2101652100229340, 0x409b6003c625101, 0x3c30501e3341027b, 0x3040381240004323, 0x200aba1401562210, 0x202304008136000e, 0x4340004a312042b3, 0x3001602300037350], fw [0x3fd204000d30401, 0x23360026ce20029f, 0xb04017b340032220, 0x501bb37000632200, 0x1073320169332033, 0x360021e35101853, 0x4014ea3201c9204, 0x1272410010b0400, 0x9063401f43210171, 0x320006461400ae34, 0x303b520701d7b210, 0x17fa410369204017, 0x925002a3b4002d62, 0x402482530410205, 0x72a50004233003, 0xedb630154625009a, 0xa30013d30401e732, 0x101fa62000f63210, 0x2b2330001320102e, 0xaa06002732102343, 0x5014a63501c6b64, 0xff33003c733000, 0xc323003e1b620210, 0xa6100fe372005633, 0x2624000023710, 0x36134000b4221026, 0x721503b7205035e2, 0x5031b34002e4204], fw [0x46c305001a32001, 0xd23210007332029c, 0x212038e3050212b6, 0x4007c232018b2200, 0x210b640438b63015, 0x53720283616021e2, 0x2102c2b15041d204, 0x22b34000a120403, 0x80360000031000d3, 0x205014a610025031, 0x2021134004363050, 0x17fa43003660502c, 0x2725006d24303152, 0x701481010252210, 0x1ab3210355a5000, 0xbb34301212400183, 0x621004732100a832, 0x103b520602db2040, 0x26ce50026a263006, 0x3243013c24302617, 0x20027a3210408202, 0x453a41023436001, 0x5f240026ce300172, 0x63501ff204015c20, 0x403e4716043d2070, 0x33937000c422100f, 0xe31202be203016f3, 0x304422040081340], fw [0x56321006322702, 0xf3204003c331006a, 0x312003e204026ce5, 0x20261b0300a32030, 0x37e3300210a31000, 0x230100413200025a, 0x13026220400a4331, 0x11c343028a34001, 0xe730501b2a320159, 0x614002f36200ba33, 0xe831400e63210, 0x39b5003ce340007, 0xc21401e23320090b, 0x62042a204030bb50, 0x36926002b425000, 0xc423001dd3210177, 0x250001431203ed65, 0x2cf2150010a530, 0x742210212b01009, 0x1204000ca6302bf3, 0x40254332006d225, 0x11336001d020502, 0xb824002c264000a8, 0x3600030303001630, 0x101a463100d63250, 0x17d221005f202000, 0xa3520375a40036db, 0x5101c834300bf204], fw [0x1e301024121201, 0x6b2001e0312003a, 0x2320064a43033e20, 0x40214b1304582040, 0xba370026cb5300e, 0xf351005ca520383b, 0x6000623610210b01, 0x9b26203a234000, 0x263210263b640033, 0x2200377616011a32, 0x10055a4200112100, 0xf301007c216013, 0x620500f5a21009a7, 0x50373304007ab61, 0xcf23201e931600, 0x25213004ca530442, 0x20702d3360002420, 0x2000cb2100eca400, 0xa83700019234037, 0x7630018127004283, 0x500360302006d226, 0x8e206005922104, 0x432502bca020409, 0xb1303f03120039a4, 0x3004820300b03130, 0xef332026cf53017, 0x20401c6a3200533, 0x4025b2040042360], fw [0x114330004cb6101, 0x9c204015b31302bf, 0x30701d5343002220, 0x50259225014aa310, 0x24231301eb242002, 0x5b23026cf200212a, 0x31004121001c2370, 0xb423002dd33001, 0xe03620324340011a, 0x3600314214007aa2, 0x3003c242032c3210, 0x3c42210443205027, 0xb307012020403152, 0x6026cf0102e7204, 0x60720021462503, 0xca73003072230122, 0x2210283b21018372, 0x3003130102106350, 0x1cf3620010b2300c, 0xf214010834002302, 0x4026c5050471340, 0x1d21400e036001, 0xbb34000aa252000c, 0xb230144203022436, 0x23432100243010, 0x3f2130128321007, 0x8b0302373020464b, 0x3048d2040114370], fw [0x357b60049024002, 0x14a0301fb2050055, 0xb620264204049220, 0x6001f34202932210, 0x4c61200cb312018, 0x123001f034000083, 0x40031ca030127321, 0x2eea40028736000, 0x4cb63027334001eb, 0x26003fc35002c2a4, 0x101c7a13007c2240, 0x22fa41000b302007, 0x4207007a22300cf2, 0x160072b03026ce40, 0x42ca5002eaa0204, 0x9f350021b350004b, 0x240011e20200ef37, 0x10085a200060a400, 0x1fd221006d23500b, 0x333001e3332022f6, 0x360039b630010730, 0x17f74000f421301, 0x4aa410154a300492, 0x207013b3500210a2, 0x1009c32002a37200, 0x10b221016231401b, 0x7230008573000892, 0x3000193300128340], fw [0xb7214014ab4103, 0x7b2400099a2401b1, 0x3120397204016d30, 0x301c835200d13020, 0x7ab630263a23001, 0x71001d532701372, 0x501ab3150026330, 0x2e8b2400f630300, 0x9421003f43300014, 0x3430153230010023, 0x46b30501a73150, 0x26c624021b33002e, 0x1230025b231043d2, 0x4026c402010fb52, 0x1283700159a3101, 0x2d2040027310009a, 0x7310197350049a20, 0x602e420502293300, 0x2b4213000a331033, 0x34003b520403173, 0x3202733500410207, 0x2c9b630219a3002, 0x52315034a2500186, 0x3300064b23034671, 0x2e1204022e2120, 0x36f20401a7305011, 0xa340005cb6202ba2, 0x320085750022fa01], fw [0x4cb41004c64202, 0x6c101011e22402db, 0x212007c21700abb2, 0x30172b4001143600, 0x2d33400085a26003, 0x6a61013f25103b13, 0x1401f23500485b60, 0x10e225003822100, 0x2a30301c235002e4, 0x2060096204029562, 0x500f5a2300a2b630, 0xcf224003f203047, 0xc3400265305010f3, 0x20006d2270068350, 0x99b3400fd36100, 0x8e20400d9a0300c7, 0x2050211330022433, 0xca21200e5a530, 0x346b4000aba13015, 0xc25001f336000063, 0x500025b54026ce51, 0x6e221036da6101, 0x7314026c105017f, 0x613036260500b332, 0x1006322104682060, 0x933010210b41022, 0x835000e336000342, 0x60015b63009e212], fw [0x10671200ea20400, 0x353500072b13033f, 0x23200fd31400e7a0, 0x101c030402923320, 0x2c9625048563002b, 0xca43024e33000583, 0x6004472300133361, 0x21e31702bb25002, 0xfd3040491240003e, 0x22100fb2130261a1, 0x20357b620355b250, 0x43072600aba1503e, 0x530503ce33000772, 0x200060b52014a612, 0x354321034d30601, 0x2c33102ce3040284, 0x23101c23060346b6, 0x301733300015b200, 0x1822030473b5000d, 0x5301006233201753, 0x70030d34000e4360, 0x314232039b35100, 0x6d22002d92040233, 0x25000556200099a2, 0x50271231010fa430, 0x55751026cf50008, 0xb230004021201c76, 0x4102873300250343], fw [0xa2b54042a25002, 0x423420036b510250, 0x326007c21002e8a3, 0x1001061402e42210, 0x159a3202db20503c, 0xab6100cf21700f5b, 0x63016233100f4b23, 0x2d9250037a20402, 0xba20402dea430154, 0xa4200c5350037a21, 0x2000234100e7b210, 0x10723103b9203008, 0x5b64016521400e5b, 0x2302ee6050090640, 0x410206004a30200, 0x14332046e320014a, 0xa610103210012aa1, 0x3043921503f33600, 0x26ce5300f4616004, 0x32030375b2401662, 0x3022fa0400b4301, 0x3be370006b34303, 0x64204005d3040468, 0x2070078b53011e21, 0x200f4a1303fd2070, 0x164221016b203035, 0xe20600d9b23000a3, 0x120037304001c204], fw [0xcc3300, 0xcc312012ab62046, 0xc34000bf20601a83, 0x300032221032d204, 0x15a224032831501, 0x28360034f20300fa, 0x3300183a42017b30, 0x7026c10200f42160, 0xb932102d0330031, 0x9a230108321007a6, 0x1402bf32100cb320, 0x151213002561604, 0x42205018f2300046, 0x36003adb25018372, 0x503caa4100f4a150, 0x1882250258630011, 0xa3700172a23000ca, 0x6104802040178313, 0x32ab60046c36001, 0xfb6302343040319, 0x61502af34001c320, 0x402a426003fc3400, 0x24212000b312021, 0xa4102bb20403cab, 0x41046c3070075232]]
def PTl7 : List ℕ := [fw [0x30b50000200000, 0x18b50000bb63000e, 0x5010009604001920, 0x40040f02000ee050, 0x417200039e43000, 0x27040041500000ef, 0x4200317030026a40, 0xab14001560400, 0x17a700010b230006, 0x1010001000003010, 0xfb610039e460, 0x56260038205003, 0xcb30000ef6400106, 0x500395010014a41, 0x1db210018b2000, 0x10a0400037040024, 0x6300016500000561, 0x40030b600007b210, 0xb7060010203003, 0x5a54003d100000e5, 0x5002d6030002206, 0x35b30000db7300, 0x40e3000353070027, 0x60700356310011a5, 0x25a50001d7400, 0x1ba70000c100000, 0x37b4000447, 0x60003ab500008604], fw [0x27100000700000, 0x14b710038a040034, 0xb500005214003aa4, 0xe605000db510, 0x86050002a04003, 0x9f020039404002b2, 0x300004b600019a50, 0x13b72001ff6000, 0x38a5400391000037, 0xa430036a31000600, 0xee54000f1030, 0x27604000e101000, 0x221400386370035b, 0x70020a20003a220, 0x12b720011b7200, 0x2da70001d3210028, 0x70500050000041f5, 0x18a60000ba720, 0xb6230007321000, 0xcb63000ab70001ba, 0x410004a50003aa30, 0xf105000e10500, 0x37703001fb51000e, 0xf350042605000400, 0x30000039e030, 0xaa700039e53003, 0x7706002b63000381, 0x56230012b32], fw [0x17b60001b70300, 0x1703003c610003d, 0x636000aa71001fe5, 0xe5020035b600, 0x86030012705004, 0x1f40000a624001bb, 0x710009000003ba24, 0x16106003c63600, 0x16f360008a700039, 0xa03003aa43002e60, 0x60039e15001b7210, 0x57040039101003, 0xb631001972300192, 0x500038714000d703, 0x28b700000b5000, 0x16f020016504003a, 0x6270040b020039a4, 0x30034b30001db400, 0x341000010b74000, 0x9621001bb21000fb, 0x42003bb50000eb42, 0x44704000270300, 0x16f520040f400020, 0x7060004a30000ef5, 0x20003a0300247040, 0x16040039626001, 0x1703003940200137, 0x200025a600015b23], fw [0xb7160007a7100, 0xa7300006a300003, 0xa21000e5030018b5, 0x30001b21000d6210, 0xb0000042204003, 0x9a04003ea030025a, 0x300017b01003db70, 0x44730000270600, 0xee15001d3400030, 0x703000ab50000e40, 0x2000862100373500, 0x2b6040044304003, 0x3a600000a400016b, 0x520017640000aa30, 0x15b14003e62600, 0x16f620014b52001a, 0x1040012621003536, 0x13b63000bb700, 0xb750044b30001, 0x3a20000ef3400026, 0x21000e4060025b70, 0x38a050024b3000, 0x401000004a71003c, 0xa510037b500012b5, 0x10011b13001db500, 0x36b700016e65002, 0x6b61004410000391, 0x50016104001a710], fw [0x3a6200033b4000, 0x28605002ba61002e, 0xa70000d000000ba7, 0x6b6300277050, 0x16f350040105000, 0x1b03003576000164, 0x10015704000ef15, 0x9100000360600, 0x5b72001db14000e, 0xf100003221001cb4, 0x20041e6400026070, 0x176210011701004, 0x11060040e020012b, 0x61000ef54003cb41, 0x4b720003b7200, 0xf102001bb53000e, 0x1020040e65000e40, 0x50016502000c0000, 0x1ab520040106003, 0x95000019a700019b, 0x640003604000c706, 0xa2240002b2500, 0x20606000e4000040, 0xf42000ef620036b6, 0x41e30000bb060, 0x40a320016f06003, 0xfa320026a210007b, 0x500026a52003ab70], fw [0x16606000510000, 0x41f20000a1000031, 0x6070001321003ab2, 0x17a6000371000, 0x161020015a21001, 0x6406000ee6200032, 0x40001637003db50, 0x28b71001f50000, 0xee630016f120008, 0xb7200057030030b0, 0x30025a2000286150, 0x26b720019a03000, 0xef02001b7050040f, 0x500165030010717, 0x3ab30001060300, 0xa4300227030026, 0x6210038605000d22, 0x10025b4000151000, 0x100000007b75003, 0x3030016e46000f0, 0x17210017b61, 0x1705000e00000, 0x164020028b410000, 0x626001f630004310, 0x5000f720001e6300, 0x156060032100002, 0x6b420011a0300411, 0x400106040012221], fw [0x1fe450011b4000, 0x6a21000ef050007, 0xa70002ba30000070, 0x300241000025b600, 0x10707000d603000, 0x5a140007b7000160, 0x27606001c102, 0x26603002eb7100, 0x2d6040000b700002, 0x6060006500003060, 0x3000ee6500357070, 0x1bb70003aa20001, 0x204000563600353, 0x500014b500004a41, 0x33b600003a1400, 0x1ff310003705001a, 0x10200130000008a0, 0x3001f4060016e060, 0x382030020b20002, 0x5b200002a1400377, 0x5000046360003636, 0x16f46002760300, 0x570500196210016, 0x4040012000000010, 0x263700172210, 0x18a40000ee14000, 0x1a54000b3400009b, 0x720016f650017101], fw [0xef61001360300, 0x1b706001ff450011, 0xb50003a250003575, 0x1d72100096160, 0x28a710015221002, 0x86130007a40001da, 0x60001f4040019100, 0x8a540000a6000, 0xcb75001c000001f, 0xf5100061040010a2, 0x10002a060016e450, 0x8636001f405001, 0x9716000bb03000a7, 0x60001b0000007a41, 0x13b40001a00000, 0x1fe420017b710019, 0x16e120020a4, 0x3aa5000382060, 0x3db40000bb75001, 0xff2100164000016e, 0x130004721003bb70, 0x7632001f50300, 0x30b720006106000e, 0xe600026a50001eb5, 0xab7500192210, 0x133200012b70001, 0x8000003ab40000ba, 0x5000436100016e05], fw [0x317060038a0300, 0x1100000b620003a, 0xa6000200000017a7, 0x1000ee35000a6360, 0x11603001ff62001, 0xfe630033100000e5, 0x6002d100000cb70, 0x33350001eb7100, 0x426040039e040017, 0x1000018720001010, 0x12a70001fe210, 0x43210022606002, 0xb1000010b2600106, 0x21000fb630031704, 0xeb610040f6000, 0xab040044b700020, 0xa700044350000030, 0x3001b603001ff320, 0x1e000000b100000, 0xa321001ff30001e2, 0x3000031000017240, 0x12a40000736000, 0x2e605000db740033, 0xb500012a710039f0, 0x3003ab600007a600, 0x22a500042203000, 0xee300009a430016e, 0x160004b210012a30], fw [0xd636002573000, 0x15b2600096030040, 0xe6000240000014b7, 0x400026030038a060, 0x196060004b10001, 0x8a200018a500006a, 0x5000116060025b30, 0xca50000271700, 0x13b75001f230000c, 0xa43001fe65000560, 0x6001bb40002ba500, 0x39a020010607001, 0x1a40001920300087, 0x600102210000b40, 0x1db30000362100, 0xb7210001b200016, 0xf140012b740011b7, 0x50044370000ee420, 0x1c710000e500003, 0x37500042a040032a, 0x210044b04000ba43, 0x326130018a3000, 0x21000014b200006, 0xb6000096060004b4, 0x1fe4100386070, 0xee320001605000, 0xca700014a40000aa, 0x24003cb70003aa70], fw [0x32607001ff6400, 0x1db760024321000c, 0xb40000ef30001fe6, 0x200247060016f050, 0x17a310029b50000, 0xbb400016e52000ee, 0x640018b30000f106, 0x2604001e60600, 0x1b10000e106001b, 0xb740016e020010a5, 0x4000ef1200252130, 0x20705001ab64000, 0xb60000ea320004b, 0x500019b750016e32, 0x39a05002a00000, 0x7b200034b700010, 0x631000f6150016e3, 0x6000b321000e1000, 0x280000011203002, 0x4b2100217030018b, 0x710016501003cb40, 0xda21001f10000, 0xb2000057160017, 0xb75000b6060012a2, 0x1000f5000013a700, 0x24716000e403002, 0x4721003820700026, 0x50016b14001fe30], fw [0x2716003bb3000, 0xda70002d6060010, 0x7040019a21000ca4, 0x2170200216040, 0x156370026a70001, 0x3a430030b400036b, 0x30000b1020008606, 0xa20000a33000, 0x13b70000b3060000, 0xa52001fb64002870, 0x300333300044b600, 0x32606001eb75001, 0x6f040016403002ea, 0x4000117060013621, 0xd605001660400, 0x11a7000116010024, 0xb700012a31000d70, 0x60011a4300386030, 0x24b50003a650000, 0x310000a604002e0, 0x35b500024626, 0x156050003a7000, 0x34a71000d705000f, 0x104000e104002533, 0x32221000b7230, 0x13a500011626002, 0xe603001db7000407, 0x3000261000030b70], fw [0x2ea03003170700, 0xd1000019a240035, 0x704003b704002ba7, 0x36b500033a300, 0x7b400002a53000, 0xba42001ea40001fe, 0x400011b20001da70, 0x17a21001322100, 0x11b700039e060019, 0x63100032030020a3, 0x27a21002da030, 0x18a430005715003, 0x1604001fe200005b, 0x700016e150020b74, 0x9706000220400, 0x1610100443600017, 0xa410001a13002e24, 0x20b7000337300, 0x24a710008b70002, 0xe6400000a500014a, 0x20002a7040016f42, 0x18626002760500, 0x1ea700013b200016, 0xa320040e400014b3, 0x15a54001fe350, 0x14a320010a03001, 0x76360016e040014a, 0x300021603001f506], fw [0xb703001e10000, 0x25b74001e6320040, 0x5000031b50001a10, 0x500436400039a060, 0x1ea300031303002, 0x4b7200096050044b, 0x500003a04001f403, 0x1db60004260300, 0x3c3300023b740001, 0x6030006102003510, 0xb720041e500, 0x3c100001c106000, 0x1707000ab2100183, 0x200017a40001da54, 0x28706000270500, 0x1ca32000ef040005, 0xa2300137030018b7, 0x15603002d2030, 0x36b400035330001, 0x6e03001a10600057, 0x6001ea500027621, 0x20b40001d63200, 0xba400022b75001b, 0xa230031100001c61, 0x500161050021b050, 0x2e2030038a07002, 0x16070004a23001aa, 0x320003a230022603], fw [0x20a31000160600, 0x272210009a21000a, 0xb610014b600014b7, 0x2a2100037060, 0x56030010706000, 0xda4000156210004b, 0x7300357300003b73, 0xab60002db7200, 0x3530400206260021, 0x70500126060002b2, 0x30031350000aa600, 0x44750000ef60000, 0x8a230021602001fe, 0x61002bb760023a20, 0x2aa20001f10600, 0x2ab630017b510031, 0xb030029b75000ee0, 0x2003cb600013b500, 0x4b700041e20000, 0x1b23001ff400014b, 0x400028b72001ea41, 0x1c104003860600, 0x27b250005223001c, 0xb600007a53003610, 0xd6060025a700, 0x221000042a03002, 0x6b75001f625001f4, 0x20033b700014a50], fw [0x24a54000aa5300, 0x16f030040e050004, 0xb3000347040023a3, 0x3db3000256260, 0x33b250006105000, 0x81000022a70001b3, 0x210032b250009a70, 0x31b25003cb5000, 0xa36000246310007, 0xb730008221000970, 0x30029a4000236260, 0x30b750003605000, 0xeb60002110000447, 0x70000b3030009221, 0x14a600022a2400, 0xbb500021a430000, 0xb030039e020025a4, 0x196030005a710, 0xa7210021305001, 0xb100002eb74000a7, 0x400206050041100, 0x7b60002e10000, 0x22636000c7030021, 0x627001fa300011a2, 0xc60300136060, 0x19a040005b73004, 0x1f600008a2100317, 0x500025b500011313], fw [0x6b41002da5400, 0x9b70000b7400002, 0x6010002221002d60, 0x5000a304002ca430, 0x156070005b54000, 0x4a60003db6000196, 0x500035b260040b60, 0x22604002d63100, 0x2a1060044330002b, 0xa540040f30000ca5, 0x20014a70002c6260, 0x29a430004b51000, 0x3b540009b71002b6, 0x320028a430027a41, 0x41000002b6400, 0x41f300042606002a, 0x61500296200022a0, 0x40026a4300157030, 0x13030038604001, 0x7a50000610300006, 0x30025a130039f05, 0xba520035b0400, 0xbb2100281000027, 0x6370034b72000820, 0x30008b73001fe600, 0x106060013a40000, 0x1b640032603000b7, 0x2600037030017a30], fw [0x36b740032a4300, 0x31a140007a300028, 0xb400030a43001960, 0x40008b14003c7300, 0x336370026606000, 0xc60600382040018a, 0x7000056050042100, 0xbb72003163700, 0xa7000016070039, 0xe050007b30000ef6, 0x50002707002f1060, 0xe103000b626004, 0xb050023b40000ab, 0x73000ab300034304, 0x2fa210041e4000, 0x33b3000137060001, 0x7060026221002ea2, 0x300087040007b610, 0x2b232002ba60003, 0x26050041b4000087, 0x3003b100000ee04, 0x4a40000776000, 0xb220003b706002b, 0x660002a104000960, 0x1000bb420018b600, 0xda430045a02003, 0x26210039f0400197, 0x60030a700001704], fw [0x42a700016100, 0x41e600012a4200, 0x2614000e5040007, 0x100001ff50003770, 0x700077210034b040, 0x34a540022204000, 0x360300326040039f, 0x6001ff200034b60, 0x12100001260500, 0x18b400017b62002f, 0x1040009b53000cb7, 0x20038b010033a410, 0x34636002b260003, 0x7b250004b610015b, 0x710020b30001d100]]
def PTl8 : List ℕ := [fw [0x400000040200, 0xe410000e210000, 0xe2500005060000b6, 0x30000f630000e600, 0xe010000e65000, 0xe340000e610000f, 0x600000e620000e04, 0xf2000, 0xf3500004030000, 0xf540000101000040, 0x50000e300000f610, 0xf040000502000, 0xe3500004010000f, 0x2400004060000501, 0xb410000f5100, 0xe5400001030000, 0xe2000001050000f2, 0x500005030000f410, 0xb600000f64000, 0x50000005050000f, 0x100005040000f65, 0x1020000a3000, 0xf210000f050000, 0xe050000e240000f3, 0xf340000e510, 0x1000000e32000, 0xe310000f320000f, 0x620000e630000404], fw [0x104000, 0xe6400001060000f, 0x310000a210000605]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 2 => PTl2.getD b 0
  | 3 => PTl3.getD b 0
  | 4 => PTl4.getD b 0
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | 7 => PTl7.getD b 0
  | 8 => PTl8.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 109 (Sgen 109 9 xsT PT) NN (idxGen NB HB HT) id poolT s
theorem z_0 : span (Z 0) 0 0 = true := rfl
theorem z_1 : span (Z 1) 0 0 = true := rfl
set_option maxRecDepth 1000000 in
theorem h_2_0_3 : span (Z 2) 3 0 = true := by decide +kernel
theorem z_2 : span (Z 2) 3 0 = true := h_2_0_3
set_option maxRecDepth 1000000 in
theorem h_3_0_12 : span (Z 3) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_12_2 : span (Z 3) 2 12 = true := by decide +kernel
theorem j_3_0_14 : span (Z 3) 14 0 = true := @span_join (Z 3) 12 0 2 h_3_0_12 h_3_12_2
theorem z_3 : span (Z 3) 14 0 = true := j_3_0_14
set_option maxRecDepth 1000000 in
theorem h_4_0_12 : span (Z 4) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_12_12 : span (Z 4) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_24_12 : span (Z 4) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_36_12 : span (Z 4) 12 36 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_48_12 : span (Z 4) 12 48 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_60_12 : span (Z 4) 12 60 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_72_11 : span (Z 4) 11 72 = true := by decide +kernel
theorem j_4_0_24 : span (Z 4) 24 0 = true := @span_join (Z 4) 12 0 12 h_4_0_12 h_4_12_12
theorem j_4_24_24 : span (Z 4) 24 24 = true := @span_join (Z 4) 12 24 12 h_4_24_12 h_4_36_12
theorem j_4_48_24 : span (Z 4) 24 48 = true := @span_join (Z 4) 12 48 12 h_4_48_12 h_4_60_12
theorem j_4_0_48 : span (Z 4) 48 0 = true := @span_join (Z 4) 24 0 24 j_4_0_24 j_4_24_24
theorem j_4_48_35 : span (Z 4) 35 48 = true := @span_join (Z 4) 24 48 11 j_4_48_24 h_4_72_11
theorem j_4_0_83 : span (Z 4) 83 0 = true := @span_join (Z 4) 48 0 35 j_4_0_48 j_4_48_35
theorem z_4 : span (Z 4) 83 0 = true := j_4_0_83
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
theorem h_5_84_12 : span (Z 5) 12 84 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_96_12 : span (Z 5) 12 96 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_108_12 : span (Z 5) 12 108 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_120_12 : span (Z 5) 12 120 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_132_12 : span (Z 5) 12 132 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_144_12 : span (Z 5) 12 144 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_156_12 : span (Z 5) 12 156 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_168_12 : span (Z 5) 12 168 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_180_12 : span (Z 5) 12 180 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_192_12 : span (Z 5) 12 192 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_204_12 : span (Z 5) 12 204 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_216_12 : span (Z 5) 12 216 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_228_12 : span (Z 5) 12 228 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_240_12 : span (Z 5) 12 240 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_252_12 : span (Z 5) 12 252 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_264_12 : span (Z 5) 12 264 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_276_12 : span (Z 5) 12 276 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_288_12 : span (Z 5) 12 288 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_300_12 : span (Z 5) 12 300 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_312_12 : span (Z 5) 12 312 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_324_12 : span (Z 5) 12 324 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_336_12 : span (Z 5) 12 336 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_348_12 : span (Z 5) 12 348 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_360_12 : span (Z 5) 12 360 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_372_12 : span (Z 5) 12 372 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_384_12 : span (Z 5) 12 384 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_396_12 : span (Z 5) 12 396 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_408_12 : span (Z 5) 12 408 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_420_9 : span (Z 5) 9 420 = true := by decide +kernel
theorem j_5_0_24 : span (Z 5) 24 0 = true := @span_join (Z 5) 12 0 12 h_5_0_12 h_5_12_12
theorem j_5_24_24 : span (Z 5) 24 24 = true := @span_join (Z 5) 12 24 12 h_5_24_12 h_5_36_12
theorem j_5_48_24 : span (Z 5) 24 48 = true := @span_join (Z 5) 12 48 12 h_5_48_12 h_5_60_12
theorem j_5_72_24 : span (Z 5) 24 72 = true := @span_join (Z 5) 12 72 12 h_5_72_12 h_5_84_12
theorem j_5_96_24 : span (Z 5) 24 96 = true := @span_join (Z 5) 12 96 12 h_5_96_12 h_5_108_12
theorem j_5_120_24 : span (Z 5) 24 120 = true := @span_join (Z 5) 12 120 12 h_5_120_12 h_5_132_12
theorem j_5_144_24 : span (Z 5) 24 144 = true := @span_join (Z 5) 12 144 12 h_5_144_12 h_5_156_12
theorem j_5_168_24 : span (Z 5) 24 168 = true := @span_join (Z 5) 12 168 12 h_5_168_12 h_5_180_12
theorem j_5_192_24 : span (Z 5) 24 192 = true := @span_join (Z 5) 12 192 12 h_5_192_12 h_5_204_12
theorem j_5_216_24 : span (Z 5) 24 216 = true := @span_join (Z 5) 12 216 12 h_5_216_12 h_5_228_12
theorem j_5_240_24 : span (Z 5) 24 240 = true := @span_join (Z 5) 12 240 12 h_5_240_12 h_5_252_12
theorem j_5_264_24 : span (Z 5) 24 264 = true := @span_join (Z 5) 12 264 12 h_5_264_12 h_5_276_12
theorem j_5_288_24 : span (Z 5) 24 288 = true := @span_join (Z 5) 12 288 12 h_5_288_12 h_5_300_12
theorem j_5_312_24 : span (Z 5) 24 312 = true := @span_join (Z 5) 12 312 12 h_5_312_12 h_5_324_12
theorem j_5_336_24 : span (Z 5) 24 336 = true := @span_join (Z 5) 12 336 12 h_5_336_12 h_5_348_12
theorem j_5_360_24 : span (Z 5) 24 360 = true := @span_join (Z 5) 12 360 12 h_5_360_12 h_5_372_12
theorem j_5_384_24 : span (Z 5) 24 384 = true := @span_join (Z 5) 12 384 12 h_5_384_12 h_5_396_12
theorem j_5_408_21 : span (Z 5) 21 408 = true := @span_join (Z 5) 12 408 9 h_5_408_12 h_5_420_9
theorem j_5_0_48 : span (Z 5) 48 0 = true := @span_join (Z 5) 24 0 24 j_5_0_24 j_5_24_24
theorem j_5_48_48 : span (Z 5) 48 48 = true := @span_join (Z 5) 24 48 24 j_5_48_24 j_5_72_24
theorem j_5_96_48 : span (Z 5) 48 96 = true := @span_join (Z 5) 24 96 24 j_5_96_24 j_5_120_24
theorem j_5_144_48 : span (Z 5) 48 144 = true := @span_join (Z 5) 24 144 24 j_5_144_24 j_5_168_24
theorem j_5_192_48 : span (Z 5) 48 192 = true := @span_join (Z 5) 24 192 24 j_5_192_24 j_5_216_24
theorem j_5_240_48 : span (Z 5) 48 240 = true := @span_join (Z 5) 24 240 24 j_5_240_24 j_5_264_24
theorem j_5_288_48 : span (Z 5) 48 288 = true := @span_join (Z 5) 24 288 24 j_5_288_24 j_5_312_24
theorem j_5_336_48 : span (Z 5) 48 336 = true := @span_join (Z 5) 24 336 24 j_5_336_24 j_5_360_24
theorem j_5_384_45 : span (Z 5) 45 384 = true := @span_join (Z 5) 24 384 21 j_5_384_24 j_5_408_21
theorem j_5_0_96 : span (Z 5) 96 0 = true := @span_join (Z 5) 48 0 48 j_5_0_48 j_5_48_48
theorem j_5_96_96 : span (Z 5) 96 96 = true := @span_join (Z 5) 48 96 48 j_5_96_48 j_5_144_48
theorem j_5_192_96 : span (Z 5) 96 192 = true := @span_join (Z 5) 48 192 48 j_5_192_48 j_5_240_48
theorem j_5_288_96 : span (Z 5) 96 288 = true := @span_join (Z 5) 48 288 48 j_5_288_48 j_5_336_48
theorem j_5_0_192 : span (Z 5) 192 0 = true := @span_join (Z 5) 96 0 96 j_5_0_96 j_5_96_96
theorem j_5_192_192 : span (Z 5) 192 192 = true := @span_join (Z 5) 96 192 96 j_5_192_96 j_5_288_96
theorem j_5_0_384 : span (Z 5) 384 0 = true := @span_join (Z 5) 192 0 192 j_5_0_192 j_5_192_192
theorem j_5_0_429 : span (Z 5) 429 0 = true := @span_join (Z 5) 384 0 45 j_5_0_384 j_5_384_45
theorem z_5 : span (Z 5) 429 0 = true := j_5_0_429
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
theorem h_6_360_12 : span (Z 6) 12 360 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_372_12 : span (Z 6) 12 372 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_384_12 : span (Z 6) 12 384 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_396_12 : span (Z 6) 12 396 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_408_12 : span (Z 6) 12 408 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_420_12 : span (Z 6) 12 420 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_432_12 : span (Z 6) 12 432 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_444_12 : span (Z 6) 12 444 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_456_12 : span (Z 6) 12 456 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_468_12 : span (Z 6) 12 468 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_480_12 : span (Z 6) 12 480 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_492_12 : span (Z 6) 12 492 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_504_12 : span (Z 6) 12 504 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_516_12 : span (Z 6) 12 516 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_528_12 : span (Z 6) 12 528 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_540_12 : span (Z 6) 12 540 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_552_12 : span (Z 6) 12 552 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_564_12 : span (Z 6) 12 564 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_576_12 : span (Z 6) 12 576 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_588_12 : span (Z 6) 12 588 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_600_12 : span (Z 6) 12 600 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_612_12 : span (Z 6) 12 612 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_624_12 : span (Z 6) 12 624 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_636_12 : span (Z 6) 12 636 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_648_12 : span (Z 6) 12 648 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_660_12 : span (Z 6) 12 660 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_672_12 : span (Z 6) 12 672 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_684_12 : span (Z 6) 12 684 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_696_12 : span (Z 6) 12 696 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_708_12 : span (Z 6) 12 708 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_720_12 : span (Z 6) 12 720 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_732_12 : span (Z 6) 12 732 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_744_12 : span (Z 6) 12 744 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_756_12 : span (Z 6) 12 756 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_768_12 : span (Z 6) 12 768 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_780_12 : span (Z 6) 12 780 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_792_12 : span (Z 6) 12 792 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_804_12 : span (Z 6) 12 804 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_816_12 : span (Z 6) 12 816 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_828_12 : span (Z 6) 12 828 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_840_12 : span (Z 6) 12 840 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_852_12 : span (Z 6) 12 852 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_864_12 : span (Z 6) 12 864 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_876_12 : span (Z 6) 12 876 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_888_12 : span (Z 6) 12 888 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_900_12 : span (Z 6) 12 900 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_912_12 : span (Z 6) 12 912 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_924_12 : span (Z 6) 12 924 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_936_12 : span (Z 6) 12 936 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_948_12 : span (Z 6) 12 948 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_960_12 : span (Z 6) 12 960 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_972_12 : span (Z 6) 12 972 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_984_12 : span (Z 6) 12 984 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_996_12 : span (Z 6) 12 996 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1008_12 : span (Z 6) 12 1008 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1020_12 : span (Z 6) 12 1020 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1032_12 : span (Z 6) 12 1032 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1044_12 : span (Z 6) 12 1044 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1056_12 : span (Z 6) 12 1056 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1068_12 : span (Z 6) 12 1068 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1080_12 : span (Z 6) 12 1080 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1092_12 : span (Z 6) 12 1092 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1104_12 : span (Z 6) 12 1104 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1116_12 : span (Z 6) 12 1116 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1128_12 : span (Z 6) 12 1128 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1140_12 : span (Z 6) 12 1140 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1152_12 : span (Z 6) 12 1152 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1164_12 : span (Z 6) 12 1164 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1176_12 : span (Z 6) 12 1176 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1188_12 : span (Z 6) 12 1188 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1200_12 : span (Z 6) 12 1200 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1212_12 : span (Z 6) 12 1212 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1224_12 : span (Z 6) 12 1224 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1236_12 : span (Z 6) 12 1236 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1248_12 : span (Z 6) 12 1248 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1260_12 : span (Z 6) 12 1260 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1272_12 : span (Z 6) 12 1272 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1284_12 : span (Z 6) 12 1284 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1296_12 : span (Z 6) 12 1296 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1308_12 : span (Z 6) 12 1308 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1320_12 : span (Z 6) 12 1320 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1332_12 : span (Z 6) 12 1332 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1344_12 : span (Z 6) 12 1344 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1356_12 : span (Z 6) 12 1356 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1368_12 : span (Z 6) 12 1368 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1380_12 : span (Z 6) 12 1380 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1392_12 : span (Z 6) 12 1392 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1404_12 : span (Z 6) 12 1404 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1416_12 : span (Z 6) 12 1416 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1428_12 : span (Z 6) 12 1428 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1440_12 : span (Z 6) 12 1440 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1452_12 : span (Z 6) 12 1452 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1464_12 : span (Z 6) 12 1464 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1476_12 : span (Z 6) 12 1476 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1488_12 : span (Z 6) 12 1488 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1500_12 : span (Z 6) 12 1500 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1512_12 : span (Z 6) 12 1512 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1524_12 : span (Z 6) 12 1524 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1536_12 : span (Z 6) 12 1536 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1548_12 : span (Z 6) 12 1548 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1560_12 : span (Z 6) 12 1560 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1572_12 : span (Z 6) 12 1572 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1584_12 : span (Z 6) 12 1584 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1596_12 : span (Z 6) 12 1596 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1608_12 : span (Z 6) 12 1608 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1620_12 : span (Z 6) 12 1620 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1632_12 : span (Z 6) 12 1632 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1644_12 : span (Z 6) 12 1644 = true := by decide +kernel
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
theorem j_6_360_24 : span (Z 6) 24 360 = true := @span_join (Z 6) 12 360 12 h_6_360_12 h_6_372_12
theorem j_6_384_24 : span (Z 6) 24 384 = true := @span_join (Z 6) 12 384 12 h_6_384_12 h_6_396_12
theorem j_6_408_24 : span (Z 6) 24 408 = true := @span_join (Z 6) 12 408 12 h_6_408_12 h_6_420_12
theorem j_6_432_24 : span (Z 6) 24 432 = true := @span_join (Z 6) 12 432 12 h_6_432_12 h_6_444_12
theorem j_6_456_24 : span (Z 6) 24 456 = true := @span_join (Z 6) 12 456 12 h_6_456_12 h_6_468_12
theorem j_6_480_24 : span (Z 6) 24 480 = true := @span_join (Z 6) 12 480 12 h_6_480_12 h_6_492_12
theorem j_6_504_24 : span (Z 6) 24 504 = true := @span_join (Z 6) 12 504 12 h_6_504_12 h_6_516_12
theorem j_6_528_24 : span (Z 6) 24 528 = true := @span_join (Z 6) 12 528 12 h_6_528_12 h_6_540_12
theorem j_6_552_24 : span (Z 6) 24 552 = true := @span_join (Z 6) 12 552 12 h_6_552_12 h_6_564_12
theorem j_6_576_24 : span (Z 6) 24 576 = true := @span_join (Z 6) 12 576 12 h_6_576_12 h_6_588_12
theorem j_6_600_24 : span (Z 6) 24 600 = true := @span_join (Z 6) 12 600 12 h_6_600_12 h_6_612_12
theorem j_6_624_24 : span (Z 6) 24 624 = true := @span_join (Z 6) 12 624 12 h_6_624_12 h_6_636_12
theorem j_6_648_24 : span (Z 6) 24 648 = true := @span_join (Z 6) 12 648 12 h_6_648_12 h_6_660_12
theorem j_6_672_24 : span (Z 6) 24 672 = true := @span_join (Z 6) 12 672 12 h_6_672_12 h_6_684_12
theorem j_6_696_24 : span (Z 6) 24 696 = true := @span_join (Z 6) 12 696 12 h_6_696_12 h_6_708_12
theorem j_6_720_24 : span (Z 6) 24 720 = true := @span_join (Z 6) 12 720 12 h_6_720_12 h_6_732_12
theorem j_6_744_24 : span (Z 6) 24 744 = true := @span_join (Z 6) 12 744 12 h_6_744_12 h_6_756_12
theorem j_6_768_24 : span (Z 6) 24 768 = true := @span_join (Z 6) 12 768 12 h_6_768_12 h_6_780_12
theorem j_6_792_24 : span (Z 6) 24 792 = true := @span_join (Z 6) 12 792 12 h_6_792_12 h_6_804_12
theorem j_6_816_24 : span (Z 6) 24 816 = true := @span_join (Z 6) 12 816 12 h_6_816_12 h_6_828_12
theorem j_6_840_24 : span (Z 6) 24 840 = true := @span_join (Z 6) 12 840 12 h_6_840_12 h_6_852_12
theorem j_6_864_24 : span (Z 6) 24 864 = true := @span_join (Z 6) 12 864 12 h_6_864_12 h_6_876_12
theorem j_6_888_24 : span (Z 6) 24 888 = true := @span_join (Z 6) 12 888 12 h_6_888_12 h_6_900_12
theorem j_6_912_24 : span (Z 6) 24 912 = true := @span_join (Z 6) 12 912 12 h_6_912_12 h_6_924_12
theorem j_6_936_24 : span (Z 6) 24 936 = true := @span_join (Z 6) 12 936 12 h_6_936_12 h_6_948_12
theorem j_6_960_24 : span (Z 6) 24 960 = true := @span_join (Z 6) 12 960 12 h_6_960_12 h_6_972_12
theorem j_6_984_24 : span (Z 6) 24 984 = true := @span_join (Z 6) 12 984 12 h_6_984_12 h_6_996_12
theorem j_6_1008_24 : span (Z 6) 24 1008 = true := @span_join (Z 6) 12 1008 12 h_6_1008_12 h_6_1020_12
theorem j_6_1032_24 : span (Z 6) 24 1032 = true := @span_join (Z 6) 12 1032 12 h_6_1032_12 h_6_1044_12
theorem j_6_1056_24 : span (Z 6) 24 1056 = true := @span_join (Z 6) 12 1056 12 h_6_1056_12 h_6_1068_12
theorem j_6_1080_24 : span (Z 6) 24 1080 = true := @span_join (Z 6) 12 1080 12 h_6_1080_12 h_6_1092_12
theorem j_6_1104_24 : span (Z 6) 24 1104 = true := @span_join (Z 6) 12 1104 12 h_6_1104_12 h_6_1116_12
theorem j_6_1128_24 : span (Z 6) 24 1128 = true := @span_join (Z 6) 12 1128 12 h_6_1128_12 h_6_1140_12
theorem j_6_1152_24 : span (Z 6) 24 1152 = true := @span_join (Z 6) 12 1152 12 h_6_1152_12 h_6_1164_12
theorem j_6_1176_24 : span (Z 6) 24 1176 = true := @span_join (Z 6) 12 1176 12 h_6_1176_12 h_6_1188_12
theorem j_6_1200_24 : span (Z 6) 24 1200 = true := @span_join (Z 6) 12 1200 12 h_6_1200_12 h_6_1212_12
theorem j_6_1224_24 : span (Z 6) 24 1224 = true := @span_join (Z 6) 12 1224 12 h_6_1224_12 h_6_1236_12
theorem j_6_1248_24 : span (Z 6) 24 1248 = true := @span_join (Z 6) 12 1248 12 h_6_1248_12 h_6_1260_12
theorem j_6_1272_24 : span (Z 6) 24 1272 = true := @span_join (Z 6) 12 1272 12 h_6_1272_12 h_6_1284_12
theorem j_6_1296_24 : span (Z 6) 24 1296 = true := @span_join (Z 6) 12 1296 12 h_6_1296_12 h_6_1308_12
theorem j_6_1320_24 : span (Z 6) 24 1320 = true := @span_join (Z 6) 12 1320 12 h_6_1320_12 h_6_1332_12
theorem j_6_1344_24 : span (Z 6) 24 1344 = true := @span_join (Z 6) 12 1344 12 h_6_1344_12 h_6_1356_12
theorem j_6_1368_24 : span (Z 6) 24 1368 = true := @span_join (Z 6) 12 1368 12 h_6_1368_12 h_6_1380_12
theorem j_6_1392_24 : span (Z 6) 24 1392 = true := @span_join (Z 6) 12 1392 12 h_6_1392_12 h_6_1404_12
theorem j_6_1416_24 : span (Z 6) 24 1416 = true := @span_join (Z 6) 12 1416 12 h_6_1416_12 h_6_1428_12
theorem j_6_1440_24 : span (Z 6) 24 1440 = true := @span_join (Z 6) 12 1440 12 h_6_1440_12 h_6_1452_12
theorem j_6_1464_24 : span (Z 6) 24 1464 = true := @span_join (Z 6) 12 1464 12 h_6_1464_12 h_6_1476_12
theorem j_6_1488_24 : span (Z 6) 24 1488 = true := @span_join (Z 6) 12 1488 12 h_6_1488_12 h_6_1500_12
theorem j_6_1512_24 : span (Z 6) 24 1512 = true := @span_join (Z 6) 12 1512 12 h_6_1512_12 h_6_1524_12
theorem j_6_1536_24 : span (Z 6) 24 1536 = true := @span_join (Z 6) 12 1536 12 h_6_1536_12 h_6_1548_12
theorem j_6_1560_24 : span (Z 6) 24 1560 = true := @span_join (Z 6) 12 1560 12 h_6_1560_12 h_6_1572_12
theorem j_6_1584_24 : span (Z 6) 24 1584 = true := @span_join (Z 6) 12 1584 12 h_6_1584_12 h_6_1596_12
theorem j_6_1608_24 : span (Z 6) 24 1608 = true := @span_join (Z 6) 12 1608 12 h_6_1608_12 h_6_1620_12
theorem j_6_1632_24 : span (Z 6) 24 1632 = true := @span_join (Z 6) 12 1632 12 h_6_1632_12 h_6_1644_12
theorem j_6_0_48 : span (Z 6) 48 0 = true := @span_join (Z 6) 24 0 24 j_6_0_24 j_6_24_24
theorem j_6_48_48 : span (Z 6) 48 48 = true := @span_join (Z 6) 24 48 24 j_6_48_24 j_6_72_24
theorem j_6_96_48 : span (Z 6) 48 96 = true := @span_join (Z 6) 24 96 24 j_6_96_24 j_6_120_24
theorem j_6_144_48 : span (Z 6) 48 144 = true := @span_join (Z 6) 24 144 24 j_6_144_24 j_6_168_24
theorem j_6_192_48 : span (Z 6) 48 192 = true := @span_join (Z 6) 24 192 24 j_6_192_24 j_6_216_24
theorem j_6_240_48 : span (Z 6) 48 240 = true := @span_join (Z 6) 24 240 24 j_6_240_24 j_6_264_24
theorem j_6_288_48 : span (Z 6) 48 288 = true := @span_join (Z 6) 24 288 24 j_6_288_24 j_6_312_24
theorem j_6_336_48 : span (Z 6) 48 336 = true := @span_join (Z 6) 24 336 24 j_6_336_24 j_6_360_24
theorem j_6_384_48 : span (Z 6) 48 384 = true := @span_join (Z 6) 24 384 24 j_6_384_24 j_6_408_24
theorem j_6_432_48 : span (Z 6) 48 432 = true := @span_join (Z 6) 24 432 24 j_6_432_24 j_6_456_24
theorem j_6_480_48 : span (Z 6) 48 480 = true := @span_join (Z 6) 24 480 24 j_6_480_24 j_6_504_24
theorem j_6_528_48 : span (Z 6) 48 528 = true := @span_join (Z 6) 24 528 24 j_6_528_24 j_6_552_24
theorem j_6_576_48 : span (Z 6) 48 576 = true := @span_join (Z 6) 24 576 24 j_6_576_24 j_6_600_24
theorem j_6_624_48 : span (Z 6) 48 624 = true := @span_join (Z 6) 24 624 24 j_6_624_24 j_6_648_24
theorem j_6_672_48 : span (Z 6) 48 672 = true := @span_join (Z 6) 24 672 24 j_6_672_24 j_6_696_24
theorem j_6_720_48 : span (Z 6) 48 720 = true := @span_join (Z 6) 24 720 24 j_6_720_24 j_6_744_24
theorem j_6_768_48 : span (Z 6) 48 768 = true := @span_join (Z 6) 24 768 24 j_6_768_24 j_6_792_24
theorem j_6_816_48 : span (Z 6) 48 816 = true := @span_join (Z 6) 24 816 24 j_6_816_24 j_6_840_24
theorem j_6_864_48 : span (Z 6) 48 864 = true := @span_join (Z 6) 24 864 24 j_6_864_24 j_6_888_24
theorem j_6_912_48 : span (Z 6) 48 912 = true := @span_join (Z 6) 24 912 24 j_6_912_24 j_6_936_24
theorem j_6_960_48 : span (Z 6) 48 960 = true := @span_join (Z 6) 24 960 24 j_6_960_24 j_6_984_24
theorem j_6_1008_48 : span (Z 6) 48 1008 = true := @span_join (Z 6) 24 1008 24 j_6_1008_24 j_6_1032_24
theorem j_6_1056_48 : span (Z 6) 48 1056 = true := @span_join (Z 6) 24 1056 24 j_6_1056_24 j_6_1080_24
theorem j_6_1104_48 : span (Z 6) 48 1104 = true := @span_join (Z 6) 24 1104 24 j_6_1104_24 j_6_1128_24
theorem j_6_1152_48 : span (Z 6) 48 1152 = true := @span_join (Z 6) 24 1152 24 j_6_1152_24 j_6_1176_24
theorem j_6_1200_48 : span (Z 6) 48 1200 = true := @span_join (Z 6) 24 1200 24 j_6_1200_24 j_6_1224_24
theorem j_6_1248_48 : span (Z 6) 48 1248 = true := @span_join (Z 6) 24 1248 24 j_6_1248_24 j_6_1272_24
theorem j_6_1296_48 : span (Z 6) 48 1296 = true := @span_join (Z 6) 24 1296 24 j_6_1296_24 j_6_1320_24
theorem j_6_1344_48 : span (Z 6) 48 1344 = true := @span_join (Z 6) 24 1344 24 j_6_1344_24 j_6_1368_24
theorem j_6_1392_48 : span (Z 6) 48 1392 = true := @span_join (Z 6) 24 1392 24 j_6_1392_24 j_6_1416_24
theorem j_6_1440_48 : span (Z 6) 48 1440 = true := @span_join (Z 6) 24 1440 24 j_6_1440_24 j_6_1464_24
theorem j_6_1488_48 : span (Z 6) 48 1488 = true := @span_join (Z 6) 24 1488 24 j_6_1488_24 j_6_1512_24
theorem j_6_1536_48 : span (Z 6) 48 1536 = true := @span_join (Z 6) 24 1536 24 j_6_1536_24 j_6_1560_24
theorem j_6_1584_48 : span (Z 6) 48 1584 = true := @span_join (Z 6) 24 1584 24 j_6_1584_24 j_6_1608_24
theorem j_6_0_96 : span (Z 6) 96 0 = true := @span_join (Z 6) 48 0 48 j_6_0_48 j_6_48_48
theorem j_6_96_96 : span (Z 6) 96 96 = true := @span_join (Z 6) 48 96 48 j_6_96_48 j_6_144_48
theorem j_6_192_96 : span (Z 6) 96 192 = true := @span_join (Z 6) 48 192 48 j_6_192_48 j_6_240_48
theorem j_6_288_96 : span (Z 6) 96 288 = true := @span_join (Z 6) 48 288 48 j_6_288_48 j_6_336_48
theorem j_6_384_96 : span (Z 6) 96 384 = true := @span_join (Z 6) 48 384 48 j_6_384_48 j_6_432_48
theorem j_6_480_96 : span (Z 6) 96 480 = true := @span_join (Z 6) 48 480 48 j_6_480_48 j_6_528_48
theorem j_6_576_96 : span (Z 6) 96 576 = true := @span_join (Z 6) 48 576 48 j_6_576_48 j_6_624_48
theorem j_6_672_96 : span (Z 6) 96 672 = true := @span_join (Z 6) 48 672 48 j_6_672_48 j_6_720_48
theorem j_6_768_96 : span (Z 6) 96 768 = true := @span_join (Z 6) 48 768 48 j_6_768_48 j_6_816_48
theorem j_6_864_96 : span (Z 6) 96 864 = true := @span_join (Z 6) 48 864 48 j_6_864_48 j_6_912_48
theorem j_6_960_96 : span (Z 6) 96 960 = true := @span_join (Z 6) 48 960 48 j_6_960_48 j_6_1008_48
theorem j_6_1056_96 : span (Z 6) 96 1056 = true := @span_join (Z 6) 48 1056 48 j_6_1056_48 j_6_1104_48
theorem j_6_1152_96 : span (Z 6) 96 1152 = true := @span_join (Z 6) 48 1152 48 j_6_1152_48 j_6_1200_48
theorem j_6_1248_96 : span (Z 6) 96 1248 = true := @span_join (Z 6) 48 1248 48 j_6_1248_48 j_6_1296_48
theorem j_6_1344_96 : span (Z 6) 96 1344 = true := @span_join (Z 6) 48 1344 48 j_6_1344_48 j_6_1392_48
theorem j_6_1440_96 : span (Z 6) 96 1440 = true := @span_join (Z 6) 48 1440 48 j_6_1440_48 j_6_1488_48
theorem j_6_1536_96 : span (Z 6) 96 1536 = true := @span_join (Z 6) 48 1536 48 j_6_1536_48 j_6_1584_48
theorem j_6_0_192 : span (Z 6) 192 0 = true := @span_join (Z 6) 96 0 96 j_6_0_96 j_6_96_96
theorem j_6_192_192 : span (Z 6) 192 192 = true := @span_join (Z 6) 96 192 96 j_6_192_96 j_6_288_96
theorem j_6_384_192 : span (Z 6) 192 384 = true := @span_join (Z 6) 96 384 96 j_6_384_96 j_6_480_96
theorem j_6_576_192 : span (Z 6) 192 576 = true := @span_join (Z 6) 96 576 96 j_6_576_96 j_6_672_96
theorem j_6_768_192 : span (Z 6) 192 768 = true := @span_join (Z 6) 96 768 96 j_6_768_96 j_6_864_96
theorem j_6_960_192 : span (Z 6) 192 960 = true := @span_join (Z 6) 96 960 96 j_6_960_96 j_6_1056_96
theorem j_6_1152_192 : span (Z 6) 192 1152 = true := @span_join (Z 6) 96 1152 96 j_6_1152_96 j_6_1248_96
theorem j_6_1344_192 : span (Z 6) 192 1344 = true := @span_join (Z 6) 96 1344 96 j_6_1344_96 j_6_1440_96
theorem j_6_1536_120 : span (Z 6) 120 1536 = true := @span_join (Z 6) 96 1536 24 j_6_1536_96 j_6_1632_24
theorem j_6_0_384 : span (Z 6) 384 0 = true := @span_join (Z 6) 192 0 192 j_6_0_192 j_6_192_192
theorem j_6_384_384 : span (Z 6) 384 384 = true := @span_join (Z 6) 192 384 192 j_6_384_192 j_6_576_192
theorem j_6_768_384 : span (Z 6) 384 768 = true := @span_join (Z 6) 192 768 192 j_6_768_192 j_6_960_192
theorem j_6_1152_384 : span (Z 6) 384 1152 = true := @span_join (Z 6) 192 1152 192 j_6_1152_192 j_6_1344_192
theorem j_6_0_768 : span (Z 6) 768 0 = true := @span_join (Z 6) 384 0 384 j_6_0_384 j_6_384_384
theorem j_6_768_768 : span (Z 6) 768 768 = true := @span_join (Z 6) 384 768 384 j_6_768_384 j_6_1152_384
theorem j_6_0_1536 : span (Z 6) 1536 0 = true := @span_join (Z 6) 768 0 768 j_6_0_768 j_6_768_768
theorem j_6_0_1656 : span (Z 6) 1656 0 = true := @span_join (Z 6) 1536 0 120 j_6_0_1536 j_6_1536_120
theorem z_6 : span (Z 6) 1656 0 = true := j_6_0_1656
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
theorem h_7_456_12 : span (Z 7) 12 456 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_468_12 : span (Z 7) 12 468 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_480_12 : span (Z 7) 12 480 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_492_12 : span (Z 7) 12 492 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_504_12 : span (Z 7) 12 504 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_516_12 : span (Z 7) 12 516 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_528_12 : span (Z 7) 12 528 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_540_12 : span (Z 7) 12 540 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_552_12 : span (Z 7) 12 552 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_564_12 : span (Z 7) 12 564 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_576_12 : span (Z 7) 12 576 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_588_12 : span (Z 7) 12 588 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_600_12 : span (Z 7) 12 600 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_612_12 : span (Z 7) 12 612 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_624_12 : span (Z 7) 12 624 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_636_12 : span (Z 7) 12 636 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_648_12 : span (Z 7) 12 648 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_660_12 : span (Z 7) 12 660 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_672_12 : span (Z 7) 12 672 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_684_12 : span (Z 7) 12 684 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_696_12 : span (Z 7) 12 696 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_708_12 : span (Z 7) 12 708 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_720_12 : span (Z 7) 12 720 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_732_12 : span (Z 7) 12 732 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_744_12 : span (Z 7) 12 744 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_756_12 : span (Z 7) 12 756 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_768_12 : span (Z 7) 12 768 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_780_12 : span (Z 7) 12 780 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_792_12 : span (Z 7) 12 792 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_804_12 : span (Z 7) 12 804 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_816_12 : span (Z 7) 12 816 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_828_12 : span (Z 7) 12 828 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_840_12 : span (Z 7) 12 840 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_852_12 : span (Z 7) 12 852 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_864_12 : span (Z 7) 12 864 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_876_12 : span (Z 7) 12 876 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_888_12 : span (Z 7) 12 888 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_900_12 : span (Z 7) 12 900 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_912_12 : span (Z 7) 12 912 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_924_12 : span (Z 7) 12 924 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_936_12 : span (Z 7) 12 936 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_948_12 : span (Z 7) 12 948 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_960_12 : span (Z 7) 12 960 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_972_12 : span (Z 7) 12 972 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_984_12 : span (Z 7) 12 984 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_996_12 : span (Z 7) 12 996 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1008_12 : span (Z 7) 12 1008 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1020_12 : span (Z 7) 12 1020 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1032_12 : span (Z 7) 12 1032 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1044_12 : span (Z 7) 12 1044 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1056_12 : span (Z 7) 12 1056 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1068_12 : span (Z 7) 12 1068 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1080_12 : span (Z 7) 12 1080 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1092_12 : span (Z 7) 12 1092 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1104_12 : span (Z 7) 12 1104 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1116_12 : span (Z 7) 12 1116 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1128_12 : span (Z 7) 12 1128 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1140_12 : span (Z 7) 12 1140 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1152_12 : span (Z 7) 12 1152 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1164_12 : span (Z 7) 12 1164 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1176_10 : span (Z 7) 10 1176 = true := by decide +kernel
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
theorem j_7_456_24 : span (Z 7) 24 456 = true := @span_join (Z 7) 12 456 12 h_7_456_12 h_7_468_12
theorem j_7_480_24 : span (Z 7) 24 480 = true := @span_join (Z 7) 12 480 12 h_7_480_12 h_7_492_12
theorem j_7_504_24 : span (Z 7) 24 504 = true := @span_join (Z 7) 12 504 12 h_7_504_12 h_7_516_12
theorem j_7_528_24 : span (Z 7) 24 528 = true := @span_join (Z 7) 12 528 12 h_7_528_12 h_7_540_12
theorem j_7_552_24 : span (Z 7) 24 552 = true := @span_join (Z 7) 12 552 12 h_7_552_12 h_7_564_12
theorem j_7_576_24 : span (Z 7) 24 576 = true := @span_join (Z 7) 12 576 12 h_7_576_12 h_7_588_12
theorem j_7_600_24 : span (Z 7) 24 600 = true := @span_join (Z 7) 12 600 12 h_7_600_12 h_7_612_12
theorem j_7_624_24 : span (Z 7) 24 624 = true := @span_join (Z 7) 12 624 12 h_7_624_12 h_7_636_12
theorem j_7_648_24 : span (Z 7) 24 648 = true := @span_join (Z 7) 12 648 12 h_7_648_12 h_7_660_12
theorem j_7_672_24 : span (Z 7) 24 672 = true := @span_join (Z 7) 12 672 12 h_7_672_12 h_7_684_12
theorem j_7_696_24 : span (Z 7) 24 696 = true := @span_join (Z 7) 12 696 12 h_7_696_12 h_7_708_12
theorem j_7_720_24 : span (Z 7) 24 720 = true := @span_join (Z 7) 12 720 12 h_7_720_12 h_7_732_12
theorem j_7_744_24 : span (Z 7) 24 744 = true := @span_join (Z 7) 12 744 12 h_7_744_12 h_7_756_12
theorem j_7_768_24 : span (Z 7) 24 768 = true := @span_join (Z 7) 12 768 12 h_7_768_12 h_7_780_12
theorem j_7_792_24 : span (Z 7) 24 792 = true := @span_join (Z 7) 12 792 12 h_7_792_12 h_7_804_12
theorem j_7_816_24 : span (Z 7) 24 816 = true := @span_join (Z 7) 12 816 12 h_7_816_12 h_7_828_12
theorem j_7_840_24 : span (Z 7) 24 840 = true := @span_join (Z 7) 12 840 12 h_7_840_12 h_7_852_12
theorem j_7_864_24 : span (Z 7) 24 864 = true := @span_join (Z 7) 12 864 12 h_7_864_12 h_7_876_12
theorem j_7_888_24 : span (Z 7) 24 888 = true := @span_join (Z 7) 12 888 12 h_7_888_12 h_7_900_12
theorem j_7_912_24 : span (Z 7) 24 912 = true := @span_join (Z 7) 12 912 12 h_7_912_12 h_7_924_12
theorem j_7_936_24 : span (Z 7) 24 936 = true := @span_join (Z 7) 12 936 12 h_7_936_12 h_7_948_12
theorem j_7_960_24 : span (Z 7) 24 960 = true := @span_join (Z 7) 12 960 12 h_7_960_12 h_7_972_12
theorem j_7_984_24 : span (Z 7) 24 984 = true := @span_join (Z 7) 12 984 12 h_7_984_12 h_7_996_12
theorem j_7_1008_24 : span (Z 7) 24 1008 = true := @span_join (Z 7) 12 1008 12 h_7_1008_12 h_7_1020_12
theorem j_7_1032_24 : span (Z 7) 24 1032 = true := @span_join (Z 7) 12 1032 12 h_7_1032_12 h_7_1044_12
theorem j_7_1056_24 : span (Z 7) 24 1056 = true := @span_join (Z 7) 12 1056 12 h_7_1056_12 h_7_1068_12
theorem j_7_1080_24 : span (Z 7) 24 1080 = true := @span_join (Z 7) 12 1080 12 h_7_1080_12 h_7_1092_12
theorem j_7_1104_24 : span (Z 7) 24 1104 = true := @span_join (Z 7) 12 1104 12 h_7_1104_12 h_7_1116_12
theorem j_7_1128_24 : span (Z 7) 24 1128 = true := @span_join (Z 7) 12 1128 12 h_7_1128_12 h_7_1140_12
theorem j_7_1152_24 : span (Z 7) 24 1152 = true := @span_join (Z 7) 12 1152 12 h_7_1152_12 h_7_1164_12
theorem j_7_0_48 : span (Z 7) 48 0 = true := @span_join (Z 7) 24 0 24 j_7_0_24 j_7_24_24
theorem j_7_48_48 : span (Z 7) 48 48 = true := @span_join (Z 7) 24 48 24 j_7_48_24 j_7_72_24
theorem j_7_96_48 : span (Z 7) 48 96 = true := @span_join (Z 7) 24 96 24 j_7_96_24 j_7_120_24
theorem j_7_144_48 : span (Z 7) 48 144 = true := @span_join (Z 7) 24 144 24 j_7_144_24 j_7_168_24
theorem j_7_192_48 : span (Z 7) 48 192 = true := @span_join (Z 7) 24 192 24 j_7_192_24 j_7_216_24
theorem j_7_240_48 : span (Z 7) 48 240 = true := @span_join (Z 7) 24 240 24 j_7_240_24 j_7_264_24
theorem j_7_288_48 : span (Z 7) 48 288 = true := @span_join (Z 7) 24 288 24 j_7_288_24 j_7_312_24
theorem j_7_336_48 : span (Z 7) 48 336 = true := @span_join (Z 7) 24 336 24 j_7_336_24 j_7_360_24
theorem j_7_384_48 : span (Z 7) 48 384 = true := @span_join (Z 7) 24 384 24 j_7_384_24 j_7_408_24
theorem j_7_432_48 : span (Z 7) 48 432 = true := @span_join (Z 7) 24 432 24 j_7_432_24 j_7_456_24
theorem j_7_480_48 : span (Z 7) 48 480 = true := @span_join (Z 7) 24 480 24 j_7_480_24 j_7_504_24
theorem j_7_528_48 : span (Z 7) 48 528 = true := @span_join (Z 7) 24 528 24 j_7_528_24 j_7_552_24
theorem j_7_576_48 : span (Z 7) 48 576 = true := @span_join (Z 7) 24 576 24 j_7_576_24 j_7_600_24
theorem j_7_624_48 : span (Z 7) 48 624 = true := @span_join (Z 7) 24 624 24 j_7_624_24 j_7_648_24
theorem j_7_672_48 : span (Z 7) 48 672 = true := @span_join (Z 7) 24 672 24 j_7_672_24 j_7_696_24
theorem j_7_720_48 : span (Z 7) 48 720 = true := @span_join (Z 7) 24 720 24 j_7_720_24 j_7_744_24
theorem j_7_768_48 : span (Z 7) 48 768 = true := @span_join (Z 7) 24 768 24 j_7_768_24 j_7_792_24
theorem j_7_816_48 : span (Z 7) 48 816 = true := @span_join (Z 7) 24 816 24 j_7_816_24 j_7_840_24
theorem j_7_864_48 : span (Z 7) 48 864 = true := @span_join (Z 7) 24 864 24 j_7_864_24 j_7_888_24
theorem j_7_912_48 : span (Z 7) 48 912 = true := @span_join (Z 7) 24 912 24 j_7_912_24 j_7_936_24
theorem j_7_960_48 : span (Z 7) 48 960 = true := @span_join (Z 7) 24 960 24 j_7_960_24 j_7_984_24
theorem j_7_1008_48 : span (Z 7) 48 1008 = true := @span_join (Z 7) 24 1008 24 j_7_1008_24 j_7_1032_24
theorem j_7_1056_48 : span (Z 7) 48 1056 = true := @span_join (Z 7) 24 1056 24 j_7_1056_24 j_7_1080_24
theorem j_7_1104_48 : span (Z 7) 48 1104 = true := @span_join (Z 7) 24 1104 24 j_7_1104_24 j_7_1128_24
theorem j_7_1152_34 : span (Z 7) 34 1152 = true := @span_join (Z 7) 24 1152 10 j_7_1152_24 h_7_1176_10
theorem j_7_0_96 : span (Z 7) 96 0 = true := @span_join (Z 7) 48 0 48 j_7_0_48 j_7_48_48
theorem j_7_96_96 : span (Z 7) 96 96 = true := @span_join (Z 7) 48 96 48 j_7_96_48 j_7_144_48
theorem j_7_192_96 : span (Z 7) 96 192 = true := @span_join (Z 7) 48 192 48 j_7_192_48 j_7_240_48
theorem j_7_288_96 : span (Z 7) 96 288 = true := @span_join (Z 7) 48 288 48 j_7_288_48 j_7_336_48
theorem j_7_384_96 : span (Z 7) 96 384 = true := @span_join (Z 7) 48 384 48 j_7_384_48 j_7_432_48
theorem j_7_480_96 : span (Z 7) 96 480 = true := @span_join (Z 7) 48 480 48 j_7_480_48 j_7_528_48
theorem j_7_576_96 : span (Z 7) 96 576 = true := @span_join (Z 7) 48 576 48 j_7_576_48 j_7_624_48
theorem j_7_672_96 : span (Z 7) 96 672 = true := @span_join (Z 7) 48 672 48 j_7_672_48 j_7_720_48
theorem j_7_768_96 : span (Z 7) 96 768 = true := @span_join (Z 7) 48 768 48 j_7_768_48 j_7_816_48
theorem j_7_864_96 : span (Z 7) 96 864 = true := @span_join (Z 7) 48 864 48 j_7_864_48 j_7_912_48
theorem j_7_960_96 : span (Z 7) 96 960 = true := @span_join (Z 7) 48 960 48 j_7_960_48 j_7_1008_48
theorem j_7_1056_96 : span (Z 7) 96 1056 = true := @span_join (Z 7) 48 1056 48 j_7_1056_48 j_7_1104_48
theorem j_7_0_192 : span (Z 7) 192 0 = true := @span_join (Z 7) 96 0 96 j_7_0_96 j_7_96_96
theorem j_7_192_192 : span (Z 7) 192 192 = true := @span_join (Z 7) 96 192 96 j_7_192_96 j_7_288_96
theorem j_7_384_192 : span (Z 7) 192 384 = true := @span_join (Z 7) 96 384 96 j_7_384_96 j_7_480_96
theorem j_7_576_192 : span (Z 7) 192 576 = true := @span_join (Z 7) 96 576 96 j_7_576_96 j_7_672_96
theorem j_7_768_192 : span (Z 7) 192 768 = true := @span_join (Z 7) 96 768 96 j_7_768_96 j_7_864_96
theorem j_7_960_192 : span (Z 7) 192 960 = true := @span_join (Z 7) 96 960 96 j_7_960_96 j_7_1056_96
theorem j_7_0_384 : span (Z 7) 384 0 = true := @span_join (Z 7) 192 0 192 j_7_0_192 j_7_192_192
theorem j_7_384_384 : span (Z 7) 384 384 = true := @span_join (Z 7) 192 384 192 j_7_384_192 j_7_576_192
theorem j_7_768_384 : span (Z 7) 384 768 = true := @span_join (Z 7) 192 768 192 j_7_768_192 j_7_960_192
theorem j_7_0_768 : span (Z 7) 768 0 = true := @span_join (Z 7) 384 0 384 j_7_0_384 j_7_384_384
theorem j_7_768_418 : span (Z 7) 418 768 = true := @span_join (Z 7) 384 768 34 j_7_768_384 j_7_1152_34
theorem j_7_0_1186 : span (Z 7) 1186 0 = true := @span_join (Z 7) 768 0 418 j_7_0_768 j_7_768_418
theorem z_7 : span (Z 7) 1186 0 = true := j_7_0_1186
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
theorem h_8_60_10 : span (Z 8) 10 60 = true := by decide +kernel
theorem j_8_0_24 : span (Z 8) 24 0 = true := @span_join (Z 8) 12 0 12 h_8_0_12 h_8_12_12
theorem j_8_24_24 : span (Z 8) 24 24 = true := @span_join (Z 8) 12 24 12 h_8_24_12 h_8_36_12
theorem j_8_48_22 : span (Z 8) 22 48 = true := @span_join (Z 8) 12 48 10 h_8_48_12 h_8_60_10
theorem j_8_0_48 : span (Z 8) 48 0 = true := @span_join (Z 8) 24 0 24 j_8_0_24 j_8_24_24
theorem j_8_0_70 : span (Z 8) 70 0 = true := @span_join (Z 8) 48 0 22 j_8_0_48 j_8_48_22
theorem z_8 : span (Z 8) 70 0 = true := j_8_0_70
set_option maxRecDepth 1000000 in
theorem h_9_0_1 : span (Z 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z 9) 1 0 = true := h_9_0_1

set_option maxRecDepth 1000000 in
theorem lower : ∀ t : ℕ, HasCircuitSize 7 fT t → 10 ≤ t := by
  refine prove_base 7 109 9 fT rowsT xsT poolT NN NB HB HT PT
    ⟨fun i => (6 : ℕ).testBit i.val, fun i => (70 : ℕ).testBit i.val, by decide +kernel⟩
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

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [15, 13]⟩], 16⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_104458__k10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_104458__k10 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938164791709221725937860608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938164791709221725937860608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_104458__k10.upper, PEqualNP.Outside.V_meta_104458__k10.lower⟩
