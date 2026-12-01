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
namespace PEqualNP.Outside.V_meta_98440__k10
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0xfffffef0fef0fef0) 64) 0xffffaa00cc000000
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
def rowsT : List ℕ := [4, 5, 6, 7, 9, 9, 10, 10, 11, 11, 11, 12, 13, 13, 14, 14, 15, 15, 15, 16, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 22, 23, 23, 23, 24, 24, 25, 25, 25, 28, 28, 28, 29, 29, 29, 32, 33, 33, 34, 35, 35, 36, 36, 37, 37, 37, 38, 38, 39, 39, 39, 40, 40, 42, 42, 42, 44, 44, 44, 46, 46, 46, 64, 65, 65, 66, 66, 67, 67, 72, 72, 72, 80, 80, 81, 81, 81, 82, 82, 82, 83, 83, 83, 88, 88, 88, 88, 96, 96, 97, 97, 97, 98, 98, 98, 99, 99, 99, 104, 104, 104, 104, 68, 69, 70, 71, 41, 73, 26, 74, 27, 43, 75, 76, 45, 77, 30, 78, 31, 47, 79, 48, 49, 26, 50, 27, 51, 52, 84, 53, 85, 30, 54, 86, 31, 55, 87, 26, 56, 27, 57, 89, 30, 60, 92, 31, 61, 93, 48, 41, 49, 50, 43, 51, 52, 100, 45, 53, 101, 54, 102, 47, 55, 103, 41, 56, 43, 58, 106, 45, 60, 108, 47, 62, 110, 68, 69, 73, 70, 74, 71, 75, 73, 74, 76, 84, 112, 85, 89, 113, 86, 90, 114, 87, 91, 115, 89, 90, 92, 120, 100, 112, 101, 105, 113, 102, 106, 114, 103, 107, 115, 105, 106, 108, 120]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0x78e0f1c3, 0x9892f39b71ce332e, 0x6e741c7038e0cc00, 0x39cdb8e71997373a], fw [0xbf017e05, 0xe38e7c1c125fc3cf, 0x8f981f803f00f1c7, 0x3e0e0007e1e7c7cc], fw [0x1092a1258, 0xaff07fe07e0ffc0f, 0xf01e0000000001f8, 0x3ff03f07fe07f80f], fw [0x3d247a48f, 0x53ff90897ff2414f, 0xffe1e003c00701ff, 0xc0003ff80007fff0], fw [0x22497fff0, 0x1252536fffffff2, 0x82800003fff80000, 0x3ffffff80000], fw [0x3fffc4920, 0x3ffffffa4a496b4, 0x2421fffc000001ff, 0xffffc00000000000], fw [0x3ffffffff, 0xfe484a4049092809, 0x595ffffffffffe00, 0x0]]
def NN : ℕ → ℕ
  | 4 => 31
  | 5 => 214
  | 6 => 988
  | 7 => 917
  | 8 => 67
  | 9 => 1
  | _ => 0
def HTl4 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffcd108c0, 0xfa4c111ee672b6ec, 0xdc2f6c68bef0d916, 0xbeacdeb3b9eb0959, 0xb39884ceae707278, 0xac4e118da8b52cc3, 0xa70596339956b3d1, 0x9834c625724a31ee, 0x71360fbb6de440fb, 0x6dc7446967acadcd, 0x641158545da4c6de, 0x58db426c57f1e104, 0x54511fc74f30d910, 0x3a6a015631ba8a2a, 0x283634cb1d17f7e6, 0x1cbb9dea135985e4]]
def HTl5 : List ℕ := [fw [0x53b77c4852b4627c, 0x50d873414f9afee1, 0x4bec89e246939ab3, 0x4616a98245599a94, 0x4440de204251bedb, 0x421b68404154af96, 0x40df38d7400a8425, 0x3d2537193bb70adf, 0x3af86c9d3ada35e2, 0x3a9c12a139aa6df3, 0x3904297038dd4a23, 0x385ab48a3851b931, 0x361cf7ff35b49bd0, 0x343621fa3331727a, 0x331475e8325ddba9, 0x30249146300385df, 0x2fb1d8af2c0872c8, 0x28e20c5428de185b, 0x28616f6b2668d6e5, 0x2424059a23865a02, 0x22eaa67721379c8e, 0x20f32a651db28679, 0x1cc5be6319689532, 0x187bbbeb1573bb6f, 0x14e0a7d113c9afe0, 0xe3b35b50d7e3209, 0xc36ce350aee0475, 0x9179b6006639d90, 0x589e9cb048d3104, 0x4870a7203cb873a, 0x2aff455025f6028, 0x14c053d00bc3754], fw [0x8a7144648a3dd740, 0x898acac18977ee39, 0x8906616187bdd33d, 0x86e5ba90850af1ce, 0x83bee6dc839738d4, 0x8336f0bd827117e8, 0x81cafd35811cee95, 0x80865a077f52c1b1, 0x7f3a8bc17f21ba89, 0x7e2872a47e176e0f, 0x7cb251567c355f8f, 0x79905aed79714902, 0x789f196c7759950e, 0x76f30f5476dbdeb7, 0x763f95ad75854267, 0x752ae7f37459787c, 0x738df28572ba38c2, 0x72a29e0f71dc9c61, 0x706571836e92ea0e, 0x6de440fb6d996344, 0x6d7fc0326d69c331, 0x6a868fd56a3700b1, 0x69af52326962647b, 0x65a54abb6491d032, 0x6484eadc637dd8b5, 0x6270c2f5624aba63, 0x623cb09861deeec3, 0x5ec883b15e671885, 0x5e38df365c4e5fad, 0x57d53fa4578e0a43, 0x57140151565f7fcd, 0x5642833b549156a5], fw [0xdcd14dcddc8d536a, 0xdc2f6c68d37b6ba7, 0xd2b0ba02d21ed6fc, 0xd06626d8cb1a7273, 0xcaefab65c97384b8, 0xc7aac565c7641e5a, 0xc695a17ac5661097, 0xc5307a7fc2d4c398, 0xc2b32f28c23d5b97, 0xc06040dac03005d2, 0xc0130940be7cd780, 0xba0dbc4fba00f0c6, 0xb7372888b71b494c, 0xb6c2037fb6281ee3, 0xb5453cdab4e5a9f9, 0xb4dec620b430089a, 0xad7acdb4abe2092d, 0xab270743aa3734d8, 0xa9249506a904b30c, 0xa8aae5aca7d4a50c, 0xa73e047ba72d5075, 0xa68bd71aa492c82d, 0xa2a27aa7a1c15837, 0x9f3306979d51c68e, 0x9b1e8d2b997c695f, 0x99273455989f9462, 0x9833a9cc97499b13, 0x9205501490dec638, 0x90adbc3f908596c8, 0x902aa6a58e9ffa21, 0x8cb5c62d8bcf5d6b, 0x8aa9d2fe8a8e40f6], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff5cd2cbfd8fad99, 0xfd72b107fd4de380, 0xfa0fe11ff6c530f5, 0xf5d16e57f5480fd2, 0xf27a145cf09988a3, 0xf012ea71ed85b72e, 0xece7ee6debe85f9b, 0xea808afcea29abe8, 0xe850bcc3e472df91, 0xe46d5fa9e2a1782f, 0xdf226c41de4caa88]]
def HTl6 : List ℕ := [fw [0x11615b1b10d6ac94, 0xff64bd10f6efa74, 0xf0f226c0f0a3811, 0xef1b0a30eaa4932, 0xda4f8010c38de69, 0xc22722f0c0a19bb, 0xbbb75f30b662bea, 0xb2eca6e0b026885, 0xafc41f30af6615a, 0xaba0e110a9b8b25, 0xa18bd6609eb886e, 0x9c8d457097cabd7, 0x97bf7f6093a25e2, 0x9252bd608d497a9, 0x8caec0b087a10ce, 0x860ffb8080a20a4, 0x7c3e4ea0758d439, 0x75472bf07316ed5, 0x7220d0106eb3fe1, 0x69e5a9d06940311, 0x6341432061717a0, 0x606bcad05f4bf60, 0x5de76f905d20a51, 0x5cc932a051c5921, 0x50fc1d30408179a, 0x404e51f03efe834, 0x3e28eb303c31b06, 0x3abec5902aff455, 0x25f602801b0efb2, 0x19c8a0501175fa9, 0xa1120a00869118, 0x81eceb0024a3f6], fw [0x24441247242a2a96, 0x240436442402d5a2, 0x23451ab3232e7b1d, 0x232a990222eb2050, 0x227f2134226da5bb, 0x226977f222677f29, 0x21da334421be3759, 0x212071c8210fe124, 0x203fd4df2016dfef, 0x1fc141121f68ac70, 0x1f2234081ecd6b4b, 0x1e9ea7611e9cac0b, 0x1d93fe571d82e918, 0x1d3af1571d122d79, 0x1c9406701bfdf5b2, 0x1bfaa6e11bca5b20, 0x1bb71c971b63c75e, 0x1ae063b319d99b26, 0x19c6170d19729162, 0x196c458618820adc, 0x17e4bef41794ec40, 0x1770fda3171d411f, 0x170269ca16d0e26a, 0x1673094815e60b99, 0x15d81a1b158a25bc, 0x14fdab1514d03130, 0x147ec64314666497, 0x143b9d891422f08d, 0x14063f1b13b5aaee, 0x13908c011328848e, 0x12ac05b6126aaed7, 0x1224e21511b38328], fw [0x340d87f333feb9f1, 0x33c0b4f433b0df0e, 0x33ae25c433931361, 0x333aff98327daa49, 0x3271fc743256bd49, 0x321dbb6a32105962, 0x31aa249731a09796, 0x319f919a316b6516, 0x311b26f4310a8205, 0x30f63a63304f0137, 0x30373bad302f3812, 0x300385df2f5743d5, 0x2ed6a6ec2dfbeb7b, 0x2ded14b12deca8d0, 0x2d94e10b2d3e116a, 0x2c89c4282c1baa6c, 0x2b62fa592b534243, 0x2ae52d432adc8cd3, 0x2a9eb7e42a1c1b01, 0x2a1742ec29b54e70, 0x293801ea29210099, 0x28f5b95628ce792c, 0x28a83af62815d47b, 0x27c8181c27acd40f, 0x2761e1752737b56d, 0x26fd66a126f81017, 0x26b3ad262696d573, 0x262f6a4725eac6cf, 0x25d3415525ccd6e0, 0x25cae4d525c76761, 0x25741665254bca4f, 0x246a9bd824577cca], fw [0x4470f72e4395546d, 0x42fd299a42b4fcc1, 0x427fc45b4159d0a5, 0x40c3705a40bfd202, 0x407a8fac4034fe4c, 0x3fff6a953f7a5cf0, 0x3f7368f83f59389f, 0x3f4590313f1e70b3, 0x3ecfec0b3ecdfa21, 0x3ec6f0b23e987bc9, 0x3e6cb0e73e653117, 0x3e3146ed3e1504ff, 0x3d9d2a603d6a08ea, 0x3d162fae3cfeceaf, 0x3cf6379b3c3810a0, 0x3bfe18913bd5d90e, 0x3bb8dc7c3bb70adf, 0x3b92fb303b803bd5, 0x3b73930e3b6e12d8, 0x3b6c1a1e3b430949, 0x3b3962cb3a4fb773, 0x39a6a9fb3983737e, 0x3966fac53932266e, 0x3911ac5539042970, 0x38f2d9ae37e6db9c, 0x376652f53733c564, 0x3725e93e3709ea4e, 0x3708d9eb36e56079, 0x36c7228f36b92485, 0x36b48eda35a1ef08, 0x3596b1e23586a9b4, 0x357e27123445729a], fw [0x54746b54542fd792, 0x53fd6cb653b87e05, 0x5375f9f7531c3875, 0x52e693d352bb3430, 0x52b218b55261c163, 0x5257e777517e9f9d, 0x5141adf650a41999, 0x50487ca950419d70, 0x5039c7ea5002183b, 0x4fe342d34fb883b7, 0x4ec58c224e0505fd, 0x4df331034de3fa96, 0x4d08d2344cbcbaaa, 0x4ca42ea64c1fc8d2, 0x4bd394ed4bd28dfb, 0x4bced2154af6bbe9, 0x4adb87104ada41dd, 0x4ac8272b4ab615a1, 0x4a5a74364a40d80f, 0x4a08297349e8e77f, 0x49d0c2664980e665, 0x4908c78e488f75c0, 0x482ebae447e0a43c, 0x47c9e71747b5dd2e, 0x47a6e78047554804, 0x472a870e46b60491, 0x46a9f43f466e85e5, 0x4661342b4639cb71, 0x45f1dc3b45c1a03f, 0x45bebf0c458c0c4f, 0x453c4c32451267bb, 0x4510bf50450387ef], fw [0x6657165266280681, 0x66157be165ef5d2c, 0x65d0fcee65c6874a, 0x654545ab6519d13f, 0x64ae16b7642f4f07, 0x6346f3e6633d9aae, 0x633a0f4b62e9859f, 0x62c3972e62795a1e, 0x624c7a93622152d7, 0x62211c266217a426, 0x61ca439f61a5402d, 0x617daae16170e774, 0x61524b7b6096c4d8, 0x6080a93d5ffbdcf7, 0x5fc530bf5f94b0e3, 0x5f7c1e9f5f67a9f8, 0x5f3d96375f35244d, 0x5ea8cc015e4f033c, 0x5deaf8dc5d8938d2, 0x5cfc3f295cd4b74e, 0x5c9f2b7d5c2b960f, 0x5b806eb85b272a15, 0x5b2632b75a6866d0, 0x5a2cb3c9596f24b8, 0x5949fc26592999fd, 0x588ce52c5882ac44, 0x57e9ad2b578ae2aa, 0x574daac257271b09, 0x56cc689856724b3b, 0x5670b6cc5582c054, 0x55048e4854ad97ce, 0x5494527a54816ce4], fw [0x76daa90476d092a0, 0x767dbfa576398fa1, 0x7614093776063070, 0x75e5edba75c2f2e8, 0x7594f65d7558c655, 0x7508218f74f47608, 0x7459787c74197d7b, 0x73b6c9db73a8af63, 0x738b62be736dc755, 0x733eef3c731ab749, 0x730bcdc67300c107, 0x7271cb5c72653e4f, 0x7264879c720e419b, 0x7130e6527125a094, 0x70e172d970bb698f, 0x7094d73370943ce4, 0x702489b36fd935a7, 0x6fd79bfc6f75b3ee, 0x6f239ca26f17b049, 0x6eeda48f6ec1de5e, 0x6dda89ee6d90063f, 0x6c6fcb7e6bdba94a, 0x6ba22d1c6b2fca55, 0x6b29f1f16b286e90, 0x6b2368b06b1e9b76, 0x6af2c4a16abc556d, 0x69a7572568fc913d, 0x68e5fa7668bff1e4, 0x68ae916468a90944, 0x680e0cdc67bf8046, 0x67a0957167415676, 0x670d29f266efddb1], fw [0x8708628486e28020, 0x85ddcd2485c7f932, 0x84b293ed84ad246e, 0x849daa2584949d85, 0x848d4f09848bedf7, 0x83a3b2128385bf72, 0x836d59318332e9d7, 0x8329cf54830d6a52, 0x82b5b02282aa9710, 0x82655f9382418fab, 0x822bd258821e70cb, 0x8213e6ae81dd780a, 0x815362c8814d3c36, 0x80e4a03280b1d8dc, 0x80865a07807d4bec, 0x8073e4fe80367dec, 0x801d254f7fec5e66, 0x7f4fa2fd7f2591ec, 0x7eeb03247ed25ba8, 0x7dcecc8f7d826918, 0x7d6846d57d3dcf49, 0x7ce052eb7ca8f868, 0x7c9182307c230ac2, 0x7c1953ed7ba01f74, 0x7b9e5e667ac65fc0, 0x7a3463117a12bc0a, 0x7a032a0679c2fca1, 0x7974898b79371949, 0x7906212978f0d659, 0x78e87ed678bac8cb, 0x7793abff778e97c4, 0x7745947c7725d8b8], fw [0x95f9ff1595a21619, 0x957d402395630519, 0x950f847995096ed4, 0x9501ba3794d3840b, 0x94bc536e9429a0e6, 0x94200a64939f68c0, 0x9365b71e932afdae, 0x932ab96793122723, 0x930100a992ec284f, 0x92d3a83e924ad0e8, 0x91dca4cd91cd5aeb, 0x91650c74915f8b44, 0x910378778ff98bb2, 0x8fed25ba8fcea42d, 0x8fc38ba58fbd3fc9, 0x8fbd11188f880b8a, 0x8f7b98e28f10e994, 0x8efb8e888ef05ace, 0x8eac636e8ea6f92f, 0x8e25f3408df49692, 0x8d5af2118d51582b, 0x8c127ba88b2f3c09, 0x8b2176748b016779, 0x8a8f3b808a8e40f6, 0x8a3617568a273686, 0x89e4be5f898c5807, 0x897faebe890c7c69, 0x88fcfff988f2ea13, 0x88ef2fd38896c57a, 0x888aab8b8815fe75, 0x87e26f5e875704e4, 0x8742d93287192af8], fw [0xa4320c5fa331cb1b, 0xa3239684a231a297, 0xa1fa7b61a1bf49d9, 0xa193c4aca1176574, 0xa0f82f47a0f3efdd, 0xa0c06052a052f301, 0xa0518c9fa01d844b, 0x9fe565e49f0e00cd, 0x9efd634c9ea8e14d, 0x9e7f36e89e5b5fa2, 0x9e4ace209e2b4d3e, 0x9e2138e89dbed294, 0x9db06ff19d958e2f, 0x9d699feb9d425a4d, 0x9d1ebabd9d1915a8, 0x9d022f409cd78a46, 0x9c91a28d9c401481, 0x9c2108be9c02547c, 0x9be48bbc9b630b2c, 0x9b35f6409b233a06, 0x9b14b0a69b060896, 0x9aefef9c9ad7bcce, 0x9abb961b9a53cfe5, 0x9a52816e9a1e2fff, 0x99efc83a997b9345, 0x98df5f8a989579c3, 0x984ca38a98224762, 0x980c87c297d896bb, 0x97d06eac97a6f896, 0x976c087b9753fdb9, 0x9751bdb997114f15, 0x96d2213b96a86682], fw [0xb471c1c8b3ee24a3, 0xb3abcfbab3a9aee0, 0xb385ac9ab36729f1, 0xb2e329c3b2dba2e9, 0xb25740aeb24c7b51, 0xb1d7c54cb1d51fa3, 0xb120999db101bfba, 0xb0ac6c59b068d05d, 0xb05e26c1b0276b03, 0xafd9f593af99cc87, 0xaf79ea8daf64c17d, 0xaf201d2daf164e67, 0xae7495e7adb33bfc, 0xad73bb79ad0933f8, 0xad010e9bace75958, 0xac806ed8ac78404b, 0xabc9644cab64b7c4, 0xab07ffaeab000fe2, 0xaafa8b31aa963ae4, 0xaa3f6ec4a9eeda97, 0xa9afd222a99902b5, 0xa94a743fa917b228, 0xa8cea48ca8bc7c25, 0xa88a47b5a86eb5ad, 0xa851b91ba81e4bf7, 0xa81171caa7fcc19e, 0xa78d64b7a70cd6a5, 0xa6e9ea56a6e6d618, 0xa69ffb7aa66b991c, 0xa66a3da2a65d2e6b, 0xa5c9f1aaa5c8ee8d, 0xa5a83e18a5a602bc], fw [0xc8397ec1c817a98f, 0xc7190ea2c70509bd, 0xc6e564ebc6e527c3, 0xc6a53d53c5c924a6, 0xc5c5c0abc5655081, 0xc55f04a5c50dc52c, 0xc4f20f01c4b53c31, 0xc3965b6ec2f31d07, 0xc21fcc58c1cf42ac, 0xc1aea6a5c137547c, 0xc1354072c12fad2c, 0xc1160cabc1070fe4, 0xc0b5a7acc09bd5a0, 0xc061a822c03f0173, 0xc03005d2bf48fa52, 0xbf0c43c4be9b3134, 0xbe359d69be2bde4b, 0xbe1ae15abdf65485, 0xbd4990bcbd3c020a, 0xbc88f297bc0fb94f, 0xbbdd0692bbc70101, 0xbbad2339bb323b45, 0xbb1a6acebabdab91, 0xbaa5401bba5458c9, 0xba4ee94aba4b7b3d, 0xb94e23ddb94576ee, 0xb8ed5841b857941a, 0xb8103053b707a90c, 0xb6ef0112b6dfc791, 0xb69a7d60b6709fb7, 0xb615a9dab5e6242c, 0xb5453cdab4c0a5ce], fw [0xd8a19d67d7e1657d, 0xd793004ed74a059a, 0xd734ad0ad6d1a380, 0xd61aa203d5610cf5, 0xd4f9c644d4afc5a9, 0xd4952092d440e369, 0xd3da3315d3cd121a, 0xd38de5fad34ac879, 0xd325b6f7d31345c9, 0xd2e596e3d2d84bed, 0xd2bf3ad7d2bc5ca6, 0xd29da9b1d238ab08, 0xd23853abd2107d51, 0xd1adba88d18fa9f4, 0xd1865098d164e2e6, 0xd1497b00d1226f9e, 0xd1146225d0b2f247, 0xd0a720abd07dae0c, 0xd0698043d01d8b9d, 0xcfd05ee5cf7a9440, 0xcf4671cecf1e7810, 0xcf1d5821cf10b718, 0xcedad6fbce934283, 0xce1ffce6cdf7698a, 0xcda79b6bcd70655c, 0xcd445a25cd1a3246, 0xccf10d74cc0f2ad1, 0xcba5b200cb942ecb, 0xcaff4d29caa74b6f, 0xc9893176c90fe895, 0xc9077bfac90312f8, 0xc8bc9862c8b2bba6], fw [0xe98fe97fe916afb0, 0xe908eecde8fae72a, 0xe8d0201ce88adf3e, 0xe7f23976e7bf7454, 0xe7706898e76a4172, 0xe6ff34eee6cb3885, 0xe6c25e79e6940276, 0xe628963fe604dc73, 0xe5f144f3e5da9bc7, 0xe5c92fdfe58b3a1c, 0xe53e9ed2e4c1e209, 0xe45741fae3be9794, 0xe2ffae25e2b62dec, 0xe1f3275fe1ef7914, 0xe1cf38c2e14baab0, 0xe1164cd7e0ddf32d, 0xe093a3dfe07cc1c4, 0xe03f2a87e01fbc84, 0xe01dd04edfa7426d, 0xdf2f47eddf24b55f, 0xdeb82196de844bd8, 0xde435832de30729c, 0xde107a89ddf37df7, 0xdd9e867add52538e, 0xdd22267bdcc8e9f6, 0xdc915370dc5d4c37, 0xdbdcbca7db9d11e0, 0xdb6055f3db47c798, 0xdb2ac752db1ce2a6, 0xdb0eb9dbdaff10fa, 0xda7ff2dada20d43f, 0xd925f183d8cabb93], fw [0xfa0fe11ff9ef3ad7, 0xf9b63b2af930a2b8, 0xf85cb11cf810b583, 0xf7fd33dff79c4c89, 0xf7710788f72db5d7, 0xf6a8d4c0f69be3d2, 0xf670cbe1f66fc8db, 0xf66aa84cf63e8477, 0xf6377ac6f58f058b, 0xf587c9f3f557a4b0, 0xf5480fd2f4d56cea, 0xf47a5620f4134a1d, 0xf3f0db61f3bca636, 0xf3b94118f381d674, 0xf373086af3136f58, 0xf27a1071f2580efc, 0xf226533bf2254f7a, 0xf1b17e2bf17ecb6e, 0xf168e03cf112ef9e, 0xf0ef2f17f09ee369, 0xf0700573f0664e7e, 0xef9f6ec7ef2af335, 0xeeefe8b9eee40f4d, 0xeecca3cfeec8d6f7, 0xeea2ce25ee5a6ef1, 0xee4c9a1eee469b8f, 0xee2a4b0ded8cb63c, 0xed4e4907ed43ef72, 0xec684cb1ebcf3e39, 0xeb591bd2eb2c0a8d, 0xeb2991e5ea8fc4fe, 0xea626aaae9ed8f9a], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffd2281ff8ebcf2, 0xff77227aff71f8a0, 0xff69462aff4c4223, 0xff3c50c7ff247764, 0xfefe912ffea4d7d4, 0xfe60ae06fe1ef013, 0xfdfd849cfdcd8151, 0xfdb9bdedfd3a6876, 0xfd34bc8afcc9bd01, 0xfcc09e0dfcb4f868, 0xfc7b2a9dfc766e52, 0xfc5454a2fbfed2b5, 0xfbe7ec4dfbbd4753, 0xfaeea468fa57010d]]
def HTl7 : List ℕ := [fw [0x13f2630113d780de, 0x13d0483b13970169, 0x1328848e12c030de, 0x122d276411fca788, 0x11e4154411dbc986, 0x11d5b64210b51f18, 0x10659a890ef3645a, 0xecfa3d30e705a4b, 0xe46c33a0e2b3e3d, 0xdce0bba0da03734, 0xd8617fd0d7fe383, 0xd592a290cc65a43, 0xcc484090ca94bb3, 0xc4e3d530c38729c, 0xbda66830bd47238, 0xbb1f2cb0b0b2bca, 0xa9e692a0a70856d, 0x9a5941b097bf7f6, 0x96e0a91093a8465, 0x9252bd6090c7f49, 0x8d497a9085614d3, 0x7ea016307ce0456, 0x772bcbd075472bf, 0x71cc55b06ed684f, 0x647e1bc06255113, 0x624d81305e73026, 0x5b91bdc058fd787, 0x55902e70502124a, 0x4dc303e0442b8d7, 0x427118e04035acb, 0x1df192001175fa9, 0x7c131300313517], fw [0x278518a52740156f, 0x273a4ebf2718a24b, 0x26fd66a126267bf6, 0x25eac6cf25cae4d5, 0x259c46e8253948f0, 0x24fb136d247ecf54, 0x243cabab23c35bcd, 0x23b01c1f22961c42, 0x22902373228f2056, 0x225e990d21e81ffd, 0x21e7c6dc21d05ceb, 0x20f74c5820f0139d, 0x206536e6204ed2a7, 0x203b4e8e201d23f1, 0x1ff424031ef7d460, 0x1edb7bdd1dee7609, 0x1de266761d526d5c, 0x1d21630c1ceacda1, 0x1c73d06f1c5b431a, 0x1c0f4dca1be0ab94, 0x1bd299e11badf60d, 0x1b79a1241b605b69, 0x1b194a181ae76ab1, 0x1ab052f51a806041, 0x1a56e30e1940ff17, 0x18bf2e3918aabd85, 0x17cedc6417c05c8a, 0x17b6216517697bdb, 0x17507b331718b337, 0x16e461c815a59153, 0x1584ba491566e824, 0x14d03130148eb73c], fw [0x3a7df51a3a73f172, 0x3a235d4539bf1d7b, 0x39b037193997914e, 0x39427f3e38ffabfe, 0x38b75f4138a3385b, 0x3892f2eb3869fe6b, 0x37f4f92f37bac4a2, 0x37ba0fdd37b607b0, 0x36c438b836ac732e, 0x3684bed4367c5f79, 0x36018aa535d2f9f3, 0x35b38a0a351dc5e3, 0x35081fd7347122fc, 0x34456eaf34109f73, 0x340a188c34029a03, 0x3357be483331362a, 0x332cb3c132bd582a, 0x326625453225344d, 0x321dbb6a31c879c4, 0x316b65163109b370, 0x30f63a63304f9b3e, 0x302f38123017f85c, 0x3015c5b72ffd3373, 0x2fad396b2f73a386, 0x2eea03102e847213, 0x2d8fcaca2d4d9856, 0x2d28e4a72d173ef1, 0x2cd2255a2be1975a, 0x2ab1db532a42f3ba, 0x29edc15a29cf65c1, 0x29388945290f3f25, 0x28cc57602897a944], fw [0x48f063234861f5ba, 0x485a6094482dff16, 0x48104eb047e0a43c, 0x47b5dd2e47a9969b, 0x4785f33847777b1e, 0x46efc72d46aa35cd, 0x46a121314674a216, 0x466dbffe4638a8cf, 0x46218d0745b5064b, 0x454331a2450db34a, 0x4470f72e44078b55, 0x43cd03194399bc8f, 0x4395546d43740630, 0x43548b1c430ec8f9, 0x42cb354b42c1afdc, 0x42831860426cb03a, 0x424b108f420a9f4d, 0x41f0022f41e34a59, 0x41ae9a4c411e95ba, 0x4104a25f40c9b1b9, 0x406ebec03f86e3d6, 0x3f07bb403ef055db, 0x3ea08c3b3e8056a6, 0x3e1504ff3ddc60bd, 0x3ddb8a763d7bd975, 0x3d73a42c3d6a08ea, 0x3d5a97fa3cf6379b, 0x3cdf95273c8f2d2b, 0x3bf35e933bcc3c67, 0x3bbdffe83b7aa545, 0x3b5ae0b83b430949, 0x3b153c983abc864e], fw [0x5c2b960f5c1bcc31, 0x5af6a4655adf4366, 0x5a691ccb5a188557, 0x5a02bc805a02125b, 0x598525ff5973fee7, 0x596ccdb05951e0fb, 0x5919d7825831e84f, 0x5830e532582ecb15, 0x582687bc581e276e, 0x57d4eba456f2210c, 0x5678d66e5670b6cc, 0x5631c2d05602ba06, 0x54eb9f3354c5d530, 0x5499993c5494527a, 0x5410376353a82bc2, 0x535e9bc953219b4d, 0x52e0d3cc52ab2c1f, 0x5247c57c519ea6ea, 0x51827070516bf36a, 0x511b744f51028969, 0x502bd7c74ffe3021, 0x4febe8c04f84de50, 0x4f36e29e4ef23ab1, 0x4e8e79444e4c8261, 0x4de3fa964dafc42d, 0x4d1f2bc04cba7813, 0x4c8626a44c0143d0, 0x4bdc60324bd6e8e1, 0x4ba865ba4b7555c2, 0x4b47562f4abd9b53, 0x49f1f48149a7096a, 0x4933b6fa48ff6df1], fw [0x68a89be268a393f0, 0x67f23c5667c70192, 0x67b735e46792cbcc, 0x66efddb166ecbc54, 0x66c2ad8766b3c163, 0x669cff2066976fee, 0x663a6840660bf935, 0x6609e86465fc346e, 0x65f1562065ea9d40, 0x65d0fcee65875c37, 0x6519d13f64a92b0b, 0x648a68f66485a61d, 0x647821956474ba69, 0x63c62856637ee0b2, 0x636c810662f4e73b, 0x61dc74eb61ac59b1, 0x61888bdf617dfdae, 0x614f4d0c6143bf56, 0x6110008b60dd9e51, 0x60d2c97e60d03024, 0x60367b2e5fbf33a7, 0x5faca7e25f759d6f, 0x5f712a9d5f67a9f8, 0x5f3a455c5f1595fd, 0x5ed105215ea70e27, 0x5e6bd6ae5e21b19c, 0x5e1573035de56150, 0x5ddfdf4c5ddc7ea0, 0x5db5d0be5db3f08c, 0x5da424f65cf03d3e, 0x5cdad5df5cba18ca, 0x5c82d6a15c78f080], fw [0x7c0a2dde7bffacc3, 0x7a93b31a7a5dff8a, 0x79ff540a79f182c7, 0x7960e36f793ca01b, 0x78f017dd78da75d0, 0x78a55c0377f6bdf4, 0x77f4b8e477a9648f, 0x77a5516f776aff2a, 0x772a70dd7720d9bf, 0x75c2f2e8755a327b, 0x7558c65574ce4aa1, 0x74c3c0517378514b, 0x736aefd3735b7c5e, 0x731d9e51731ab749, 0x7303299d72e502ff, 0x72104c49720e419b, 0x71f425567180b128, 0x71712134716c4b12, 0x711f9328710f0f76, 0x701c8ea67015ce93, 0x6f63ca9b6f4a4a36, 0x6f1271006ef555a0, 0x6e67bad26e44fd37, 0x6e0c47e86dfc14bd, 0x6dd921676d90063f, 0x6d81e0d56d5e2f67, 0x6d2c80476c65a090, 0x6c4534686baa4116, 0x6b7b66726b1e9b76, 0x6b045f606a5bd343, 0x69b302b269b2d22f, 0x68d730a068a90944], fw [0x8a3adb1d89b1fc3f, 0x899640c48982a1d3, 0x88fcfff988e8c2dc, 0x888298a88852af8b, 0x87c9e661879b3038, 0x8787cbdc872bf9f8, 0x87193dae85f9446c, 0x85f86b9e85f411b1, 0x8591ddc6858dad9c, 0x8589373e84b293ed, 0x84ad246e8471020f, 0x845184878426eabe, 0x841f05fd84087b38, 0x840508388302a5fe, 0x82cfaa6582977b21, 0x817dfe448178adbd, 0x815362c8814d3c36, 0x811e0f6580cb3e20, 0x80c733558026ea90, 0x7fdf8e897faad44b, 0x7f4361517f2b44a8, 0x7f2591ec7f0eac6c, 0x7eccea4a7e683a72, 0x7e0da5a87e08e380, 0x7dfc25707df13a5f, 0x7de9387d7db2138c, 0x7da5a5767d826918, 0x7d75259a7d5c9356, 0x7d45ca217cd53c3e, 0x7caa366d7c8940b8, 0x7c7b67f17c382a69, 0x7c2be78a7c1352d1], fw [0x9ffd981f9feefca1, 0x9fbdecc19f54970b, 0x9edecbdb9e81bf43, 0x9e2b4d3e9e0fc4da, 0x9df557949df1ece9, 0x9dd612e89d940132, 0x9d8686969c6f3696, 0x9c6d61129c55863f, 0x9be48bbc9b84bbfa, 0x9acf26109ac0c7a2, 0x9abb961b9a5d2685, 0x9a53cfe59a14a041, 0x99e446ad997b9345, 0x992a072a97da43f5, 0x977a4164971fc28a, 0x969fccea968432a6, 0x960e823995fd430b, 0x958da11094b10757, 0x945791ec937e437c, 0x934199b9930b5cf2, 0x92e9782092a3f111, 0x92249b7d91919a5e, 0x91037877909c6e07, 0x900ae1a78fe30f33, 0x8fc38ba58fbd3fc9, 0x8f7bd6d28f682194, 0x8f6182ee8e8b35f6, 0x8dd7369c8d3e7258, 0x8bce7fb98bbafea5, 0x8bb7e2678b6d12d4, 0x8b5fe3fb8b548090, 0x8a8e40f68a4adb53], fw [0xb1cbd30eb1714ec9, 0xb0e595a8b0d5630d, 0xb0537056b03577f6, 0xb0276b03b014b23b, 0xb001315caffb4fa8, 0xaf9780adaf45812b, 0xaf3ffffbaee3ed2e, 0xae7f39a4ad688041, 0xad5f21d7ad5bf7a7, 0xad1532fbac3f292b, 0xac3e260eab7253d3, 0xaad1de0baac21d3f, 0xaabf5fc1aa685707, 0xaa5b12cfaa408b9c, 0xa9d024bca8d31ef4, 0xa8cea48ca8a6da18, 0xa86eb5ada820b595, 0xa81d451ba8197407, 0xa807ab3da77c17a8, 0xa76d060ea6eceac1, 0xa6d35ecaa6a78bf1, 0xa656f523a5f6732c, 0xa58fb14ca51a4ca2, 0xa5075ba1a4967069, 0xa41dd69ba3b76cf5, 0xa37ae643a30092cc, 0xa2ce4523a259c33d, 0xa207656ca1fc0cd2, 0xa190f133a165271d, 0xa15a521ba119d66b, 0xa1138a8fa0c7b8ef, 0xa0ae0c31a0936780], fw [0xc05a53b5c012174e, 0xbf9fbe90bf628fc2, 0xbecccb9bbe84b0c1, 0xbe798c4abe4a0934, 0xbe1ae15abdfd65c9, 0xbd53f96cbd40c170, 0xbcfb3010bcfaee82, 0xbcc59c59bcad5c82, 0xbc492829bc0fb94f, 0xbc01ad9fbbdd0692, 0xbbdac6cdbb5ead8d, 0xbb5b77ffbb4a14a2, 0xbad4a2b8ba6111bb, 0xba570c36b9ddfe68, 0xb9ce12f5b9c50073, 0xb9c0cad9b94e23dd, 0xb94849bbb9252d67, 0xb918c267b869bcb9, 0xb8475a43b832f625, 0xb8167716b7ff948f, 0xb7fea4b6b7d7da5d, 0xb782f53cb75643d3, 0xb6bfd441b6015989, 0xb5fbea0ab5d7de19, 0xb59c7294b5781315, 0xb4cb4c04b42d7cfe, 0xb3ee24a3b3da73cc, 0xb3ae6ab2b3ab923d, 0xb38e59b4b37e6b79, 0xb36729f1b358178e, 0xb2eff930b24458d6, 0xb1dd4e66b1d9ef45], fw [0xd463e4e3d3da3315, 0xd377d7c4d345bf74, 0xd2d84bedd2c24c47, 0xd2840d94d209664c, 0xd0f60956d090c2fe, 0xcf7a9440cf7a12da, 0xcf6fa34ece0f276c, 0xcdca0629cda79b6b, 0xcd660415cd3c2fc3, 0xcd335158cc689ad0, 0xcc562267cc4191c6, 0xcc32866fcb631bb7, 0xcb504a88cae9a8af, 0xca6b1121c9a9d903, 0xc99f4cadc90312f8, 0xc89c24ddc898bfbf, 0xc840bcfdc7caf1bd, 0xc7bcedadc78e58ef, 0xc72adf2dc6d091ab, 0xc6a53d53c5ffa33d, 0xc5d750c8c5c0709f, 0xc59f2d38c5446f69, 0xc53fb780c51d9bae, 0xc4e99079c4ca5f0d, 0xc4b3d462c49c4b1a, 0xc3aa6661c3a96344, 0xc3702603c2c0a655, 0xc2b0fc5bc26d2ca8, 0xc2523e13c23f4337, 0xc21fcc58c1cf42ac, 0xc159a743c136c73b, 0xc1070fe4c0b2fc4f], fw [0xe7e61db2e7d8cd71, 0xe78b8458e7706898, 0xe71d54d3e66d88e9, 0xe632ef60e631dc59, 0xe628963fe5a2f638, 0xe53e9ed2e526e214, 0xe514c14ee4f98359, 0xe4dbed50e4a16d5a, 0xe485b20ae4706b77, 0xe44f9743e42e96b3, 0xe2fdbc83e22b51a9, 0xe1f3275fe1d58d74, 0xe183f15ce176309f, 0xe1405dbde101f0d1, 0xe0d7b36ae063e21b, 0xe003cc72dffcd7ab, 0xdf503557df16d4e8, 0xdef60b42de96e8db, 0xde961c63de2aec0c, 0xde107a89ddbf3d1b, 0xddbb38e3dd7d1dc2, 0xdd5b7d0cdd0aa881, 0xdca3638cdc8fd984, 0xdc8b6283dc5ae2a7, 0xdc425063dbd6c93c, 0xdb4121b9daff10fa, 0xda6ed523da595dbe, 0xd9d51fa3d9bd7b49, 0xd99aee78d846a07c, 0xd780f5c2d75b0b6e, 0xd6102dead585ee99, 0xd4f9c644d489d491], fw [0xfb32c845fae63445, 0xfadbced7fa7ba7b4, 0xfa76337bfa339cd7, 0xf9cad7a7f9a684af, 0xf96af66bf911eadf, 0xf7f402eff788271f, 0xf714dbcaf6db85ff, 0xf694e998f614a648, 0xf5e94a21f5584d8d, 0xf52a7a51f4f521e2, 0xf44b4b01f3fb16ba, 0xf3b94118f396c464, 0xf31e0848f2a0f0d0, 0xf2676135f21af955, 0xf206e323f1f1ac1b, 0xf1a1420ef13df316, 0xf12b3d30f11fb116, 0xf1062baef1007269, 0xf0b432e3f062c71b, 0xf04d2858ef66c54f, 0xeed45a38eea3d725, 0xee34abd5edde9435, 0xeda1596bed8cb63c, 0xed7f8ae3ecf12bcf, 0xecacd4c1ec746ae2, 0xec465b1cebd7de41, 0xebb0610ceb79a2f5, 0xeb6dd1e9eb4e4ebc, 0xe98fe97fe974a382, 0xe94d5719e8e7ab17, 0xe864b095e812ae43, 0xe80efe42e7f23976], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffc815f1, 0xff2b6431fef6c18e, 0xfef66107febe67e4, 0xfea3a9cefe9a2082, 0xfe7a3e88fe73e057, 0xfe3a849bfdf581ca, 0xfd916f85fd7bfc40, 0xfd71de2bfd5eb289, 0xfcb4ac2dfbfed2b5, 0xfbb36ba1fbadaa24, 0xfb835fb9fb3b9b1c]]
def HTl8 : List ℕ := [fw [0xe003cc72dc8b6283, 0xdc5ae2a7dc425063, 0xd6102deac898bfbf, 0xc7bcedadc3702603, 0xc2523e13bcc59c59, 0xbb5ead8db9c50073, 0xb7ff948fb5d7de19, 0xb3ab923db24458d6, 0xb001315caee3ed2e, 0xaac21d3faa5b12cf, 0xa86eb5ada8197407, 0x9dd612e8969fccea, 0x910378778bb7e267, 0x841f05fd7c382a69, 0x7a93b31a6dd92167, 0x6d2c80476c65a090, 0x67f23c5666b3c163, 0x5ddc7ea05c82d6a1, 0x5a691ccb54103763, 0x52e0d3cc4febe8c0, 0x4bd6e8e1485a6094, 0x3d7bd9753cf6379b, 0x38a3385b29cf65c1, 0x23b01c1f22902373, 0x228f20561ef7d460, 0x1be0ab941ae76ab1, 0x18aabd851718b337, 0x16e461c815a59153, 0x12c030de11d5b642, 0xe2b3e3d0c4e3d53, 0x75472bf06ed684f, 0x5b91bdc04dc303e], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffea3a9ce, 0xf396c464e66d88e9]]
def NB : ℕ → ℕ
  | 4 => 1
  | 5 => 4
  | 6 => 16
  | 7 => 15
  | 8 => 2
  | _ => 0
def HB : ℕ → ℕ
  | 4 => 0x135985e4
  | 5 => fw [0xde4caa888a8e40f6, 0x549156a500bc3754]
  | 6 => fw [0xfa57010de9ed8f9a, 0xd8cabb93c8b2bba6, 0xb4c0a5cea5a602bc, 0x96a8668287192af8, 0x7725d8b866efddb1, 0x54816ce4450387ef, 0x3445729a24577cca, 0x11b383280024a3f6]
  | 7 => fw [0xfb3b9b1c, 0xe7f23976d489d491, 0xc0b2fc4fb1d9ef45, 0xa09367808a4adb53, 0x7c1352d168a90944, 0x5c78f08048ff6df1, 0x3abc864e2897a944, 0x148eb73c00313517]
  | 8 => 0xe66d88e904dc303e
  | _ => 0
def HT (s b : ℕ) : ℕ :=
  match s with
  | 4 => HTl4.getD b 0
  | 5 => HTl5.getD b 0
  | 6 => HTl6.getD b 0
  | 7 => HTl7.getD b 0
  | 8 => HTl8.getD b 0
  | _ => 0
def PTl4 : List ℕ := [fw [0x1f23200, 0x1721200612130009, 0x3130000353000834, 0x2000b331008b3400, 0x3310009310008, 0x3330009f214009a3, 0x1006a3200085234, 0x6d302001023200, 0x2332000bc2500055, 0x2340086232001522, 0x1004823400283020, 0x233210033224003, 0xc234000b33000093, 0x2300003300051303]]
def PTl5 : List ℕ := [fw [0x151234012025100, 0xcf23002433510136, 0x2340127214009933, 0x12122500c82050, 0x91321000c21300d, 0x733201ee361015b2, 0x1200ca3310027361, 0x8c312006d23100, 0x21351011d35100d0, 0x214242005b20, 0x30008a52013d2230, 0xd0a13015822000d, 0x522400df21402e92, 0x30009e3010004212, 0x37d31000b821400, 0xa822400712510084, 0x240006e22100b730, 0x4028d250001a3300, 0x9022301ad312005, 0x92200170203006d2, 0x1003033120184304, 0x2c162000b323400, 0xa0234039c3040043, 0x2140094223008c23, 0x4007f234010e3610, 0x30213002f214007, 0x7232000800000070, 0x158232001c215], fw [0x28f21401d522101, 0xe3b50022522300f6, 0x33100de625021722, 0x300c333101843020, 0x10c214011d361019, 0x720300b635100b93, 0x20008e2210133212, 0x1b3613026123400, 0x7a51026c30400a2, 0x32101ee224009a35, 0x1024323401a32600, 0x50213012223200f, 0xd214023522300e72, 0x200007b5200a8301, 0x1cb21201ea25003, 0xb6250022123401bf, 0x21401b523401b321, 0x302aa32102a72050, 0x8720000a205017, 0x250019f212019d2, 0x2400a9a5200b6361, 0x17e204006030100, 0xee21300ab21401df, 0x2140042341011d33, 0x2026e36001772340, 0x1712340021321006, 0x1341015a225001a3, 0x1300df32401a9214], fw [0x68363007f35102, 0xe33020007710021a, 0x2400081320030d21, 0x2024d350023f2050, 0x1e37210283360003, 0x23210021361001c3, 0x6301b7213007b325, 0x81324035b21400, 0x4333001842320081, 0x21400f5341026e35, 0x33e23402fa3200, 0x15823101fd312002, 0x22430158312001c3, 0x30024d303009e332, 0x32232002b723401, 0xad23002b121402ac, 0x22400ec21502a921, 0x400a972100f72150, 0x2f42340262220029, 0xd223029423403662, 0x1502812240031213, 0x279234011936102, 0xc823400d06210007, 0xa320152214036924, 0x24423403672400, 0x3c526002f425102a, 0x1224023221502293, 0x2007e203001e332], fw [0x12223000, 0xd21400162140007b, 0x4200213010349350, 0x284351001923200, 0x4a33201b130203d9, 0x250003222401d021, 0x2002923400212240, 0x20214009a361013, 0x26000c630200012, 0x240185360001a212]]
def PTl6 : List ℕ := [fw [0x152b02011220603, 0x17312020d3400124, 0x721024e215004221, 0x3018ea13012f3500, 0x1693300021330017, 0xa23200e762003583, 0x30008221201dfa43, 0x1dea53014234001, 0x2e33002303210081, 0x231038034001b920, 0x5026e370001c0000, 0x2e92600019000001, 0x7000026e36000c32, 0x430319b200179a23, 0x125212002d21300, 0x31001caa540136, 0x252016da43007423, 0x4016ba0100262140, 0x16ba030225232017, 0xe34000fb37000f52, 0x2102b334002f5a64, 0x72231007326000, 0x26205006a21201b5, 0x3400017b51003320, 0x4001922100172230, 0xaa34002ba330000, 0x2000006c206019b2, 0x5002f26200dd370], fw [0x390360006631202, 0xb420600dc2140155, 0x33200a5305016f22, 0x1037b36002a72070, 0x1dfa41014f33201d, 0xea52001530401b13, 0x400181352007f234, 0x16334000af22101, 0xe032400a93700382, 0x306007bb0301a620, 0x601caa5300e93430, 0x1372600227350027, 0xa22100d233201893, 0x4001cc32100bf243, 0xba213009636003, 0x35a630066214002a, 0x312002d34300bb32, 0x402df370012f3700, 0x1a522100aa36001e, 0xd312034d25002802, 0x400018243005a212, 0x15d20601b034202, 0xdf3060041000036e, 0x204012937100f971, 0x6b26100196210, 0x1762301f2303003, 0xb00001fba14016db, 0x13012723101a7314], fw [0x22737000be23200, 0x6c270007633000bd, 0x234000120700bb21, 0x40261a1400df2210, 0x1cb14009b000007, 0xc360003bb6102493, 0x5001a73710099000, 0x15a21201b133000, 0x1d21000af23100ae, 0x2140015302000221, 0x202d972000ec2030, 0xa623401dfb0102f, 0x5b0300a3234032b3, 0x402d5350017f350, 0x75330009a24502, 0x5a205036e26002a7, 0x20501cab1301fba1, 0x300e020400912140, 0x7320400f1340002, 0x722100a8205013d2, 0x3202d235002bb221, 0x11304013a21200, 0x7b000003ba600032, 0x212003b62302df30, 0x5007900001e62050, 0x1262040078000014, 0x20500e521400ff3, 0x1200df22502e3205], fw [0x6f370006f30301, 0x5a2150177204028e, 0x340000261202a420, 0x3017437000f52340, 0xf423100f223401f, 0x1270005d20400153, 0x12002f224032b370, 0x6520400ed21200, 0x19a6300ec245032b, 0x360009821602b633, 0x66302023c3250, 0x6e32100af230009, 0xb6100012a64013a2, 0x31013725000df224, 0x22ba03001c36102, 0xea4001cc37000b7, 0x23200dc21300bc20, 0x3003f30100db2450, 0x24720500df20500a, 0xe204011320402f12, 0x700d6214022b313, 0x17f340002821300, 0xcf21400c42070054, 0x205022330600ad21, 0x2009bb5101882600, 0x2a63007bb41020, 0x20301fbb23020d3, 0x6000c72230129332], fw [0x8e20501a122301, 0xa120401ba33202e3, 0x204025d304000421, 0x401a620400cb2040, 0x246350009823201a, 0x73320279a5302633, 0x4000ba203013d340, 0xa1340010034000, 0xd20402a0a040079, 0xb01010130200eba0, 0x50062203023c3200, 0xf7205006c250002, 0xc2030159312011d2, 0x45026c326011a241, 0xfb360021720501, 0x7f23400cb206022b, 0x713025e204001c76, 0x10261a1300c42050, 0xd0312007d331038, 0x330024e23200443, 0x6000db321003a205, 0x2a12022bb1303, 0x5733002a0a03009b, 0x101012f340009821, 0x40053231003e2120, 0x1e132102aea23009, 0xb612000a37002942, 0x402d2340004a221], fw [0x78710009a34003, 0x8d304029e3400095, 0xa21017030401ed30, 0x4002630101f83210, 0x19f21200fc272018, 0x223402c5a5302c4a, 0x4101f83030285b41, 0x15d204012620602, 0xe836101dc232016b, 0xa0400ad21502ce36, 0x38352009d2230, 0x6730502bc304006, 0xa204017323401712, 0x41016f2410081230, 0x2b8350013332100, 0xcb221014534001a4, 0xa40023c37200dc27, 0x200df315007ba640, 0xed20201b9234004, 0xa2300021312015a2, 0x1402bc360020d370, 0x9b613011a26000, 0x9436000fc221020f, 0x650017f36002c4a4, 0x120501f12400, 0x2ce330003a203001, 0xc62501a221301d5a, 0x410071321013d212], fw [0x26c32001c723402, 0x8f20401d33400014, 0x331014020400e020, 0x5005e21001bf2120, 0x2321002bc350029, 0x337202d932003003, 0x1600d1a61034d204, 0x12f360038920502, 0xd9b24002e33000cc, 0xa6402a0a01012aa5, 0x1822100c42060, 0x3130302b6350030, 0x427002c4b5100d23, 0x610181260007c370, 0x26f30200b433202, 0xa243028e33001f2, 0x3120284312010d33, 0xb134301733300, 0x8220201a2212036, 0xb20501fc21400472, 0x5006420402d2360, 0x2d1340007d30102, 0xe8315025e2070199, 0x23400b033000ed20, 0x400ae20503062050, 0x1b3010068221009, 0xba630000350001c7, 0x510099a240026230], fw [0x23a20301db33101, 0xa0a600279a500098, 0x21000b72100017a6, 0x1b731201352160, 0x78b0300fb350010, 0xfa63031d23201042, 0x12014536001fc213, 0x18c21402d9b2001, 0xe62040354205015a, 0x2310291304007c35, 0x1f824500282030, 0x3a221027d206014, 0xf371028522101cc3, 0x6002c6371028f206, 0x2cd32000c920301, 0x663210091303027f, 0x23201b3203005a20, 0x40068302011d2210, 0x32e3120201f40017, 0xf321019330400a53, 0x30023d3210017b61, 0x1b1360029420502, 0x4230301122160370, 0x302037b370034d20, 0x300e7a6403892070, 0x25e2060002730020, 0xc20301ada1201bc3, 0x4000003700380350], fw [0x201f5402df30400, 0xcc65001432040201, 0x4050152a6501aba1, 0x50183221015a2040, 0x10e203030e321020, 0x1501028ba40001ca, 0x5402042620170312, 0xa721201e221400, 0xac270001b3320285, 0x621013fa61022421, 0x4004221200062200, 0x11312023322101d, 0x333000a0301007e3, 0x203903500201f32, 0xf434002d237002, 0xe8332014c203018c, 0x232023d305015b33, 0x200d235102282040, 0xfb34000fe22400a, 0x7203022734002dc3, 0x50029c203009b210, 0x134313020110301, 0xc4206014d212028f, 0x205012c22100ca61, 0x4020c2130285a420, 0x2363050056243020, 0x1f4302d5330005c2, 0x302542430264205], fw [0x2e5312018ea2400, 0xb7215016332100a8, 0x2120201100032837, 0x17f37000f9b040, 0x3153320186a6302c, 0x6332020620400243, 0x400132320026e305, 0x1193030017a4100, 0x41a32007ba610180, 0xa610004210020110, 0x2015a20501e22710, 0x9f313016f20400a, 0xa3500185212002a3, 0x42004f350003ba23, 0xdf230019b21500, 0x9f3030095b4100e6, 0x2200294260008630, 0x4002c20400b82040, 0x2022030201e41000, 0xa35000ca74000dc2, 0x1002422130201e54, 0xb2204009230102, 0x1e5201b22120172, 0x2030300332008931, 0x202dc34000f72040, 0x17a214022ba04032, 0x835003903700201f, 0x31012021401ac232], fw [0xc9204004430300, 0x9e204001e20501a6, 0x205000b24002f720, 0x4005d27002bb2050, 0xc3212016d624000, 0x5242002623100a22, 0x4007ba5102a4204, 0xa340006f30402, 0xc920300062250078, 0xa5400943700095a4, 0x6c20301d5b510, 0xf520601a0b61022, 0xfa310384a4000aa3, 0x700319720015c204, 0x2e421401ada6303, 0x2722101d92320039, 0x321001ca530019a2, 0x10017a2302743020, 0x2d1350006c20402b, 0xc370002132000e93, 0x5200de2040012a52, 0x26204022c22101, 0x7c340037b3040143, 0x205022a312022fa6, 0x1014b340026d2310, 0x1973210382305016, 0xd7510201e43009b6, 0x1403753300129361], fw [0x2a5340001822602, 0x6b3130056225013f, 0x7100078a5300caa4, 0x3002a35002942700, 0x20fa63020ea23002, 0x735100c2a43016b6, 0x20016d74101cc340, 0x11302007133001, 0x20232030cb030088, 0x34000ff305000635, 0x15a202009bb610, 0x2ce3400189350032, 0xa3320201a5202a72, 0x4020eb6100f8212, 0x21b330021821301, 0x5f3010201e20003d, 0x20501a6207028d26, 0x5a20201632200, 0x24127101b0312008, 0x22040099a1300fab, 0x610097a4301eca64, 0x1eba24014a20500, 0x6f36001cc3500201, 0xe510201f5100da21, 0x2003ba5100fe2130, 0x2a330024837002d, 0xc360001cb1300d17, 0x10016d341037b305], fw [0x201101002726001, 0xfa21022fb610152, 0xa2100a93040201f4, 0x200e931201763210, 0x32b3050294203000, 0x423200443700239a, 0x64000a3600232221, 0x201104003131301, 0x7a21500052100293, 0x320009f326008833, 0x1cab6100883700, 0x97a42020eb2100f, 0xaa54022fa6300f9a, 0x540095a430247206, 0x1e223201f034002, 0x5e20500a93600161, 0x2320328340007bb0, 0x1007223001797140, 0x25a2040037221009, 0xb71303892060124a, 0x300eba640201f20, 0xfd221016b71400, 0xe7a53014b3210389, 0x204000034001bf20, 0x402acb31034d2060, 0x17331201ca625014, 0xe3130347a40002a3, 0x2001953300049350], fw [0xcab020152a2400, 0xc325200faa5300f9, 0xa53028f207002e32, 0x10201e21004d2100, 0x11134000e1203015, 0xe22100df23202223, 0x5200072210382370, 0x251304013fa2301, 0x3232600eba630057, 0x100016da40008032, 0x100c4204007e3120, 0xa725200ce221005, 0x6221000036003823, 0x4009ba610201e40, 0xdf314007433200, 0xd203012aa530180, 0xa40022222100d1a2, 0x3001cb6100ad2050, 0x2f2130124a42020, 0x1f1000caa4200df2, 0x4009430402ac712, 0x6633000d231402, 0xb7a0400c2a420064, 0x33202ba3400201e3, 0x101ca751012a6160, 0x12060201f21011, 0xf22102f5a6102382, 0x40352a4002d0330], fw [0x319320022966101, 0x330021720402ee, 0x21602d8203007c34, 0x26e30401343420, 0x12a73002c1a65017, 0x2205006c22001f73, 0x3001553710004261, 0x145370014f36101, 0x9d31300f8252003b, 0x22301fc225012931, 0x4007b71300913130, 0x2e12150044321001, 0xe206000120402a72, 0x600a5312009a350, 0x20d350006b23202, 0x4b20502aca6301b2, 0x2030032213003121, 0x40179a2401e33600, 0x2f214002a214022, 0x9a12013237200272, 0x3400da2520026215, 0x145350003d20400, 0x9432100e7a50005c, 0x212006130100a220, 0x60155315014f3140, 0xac20400a9350001, 0x8213027e20501da3, 0x3100943050014214], fw [0x2dc, 0x370004720401ebb0, 0x3000c21303903400, 0x227360015531602e, 0x530402c5a6002e2a, 0x64014f315034d270, 0x177206000621401, 0x5332103283600150, 0x33201a4a41006732, 0x100d2371009f2050, 0x4f2340285730008, 0xc30101b835000e63, 0x4001d5a60022b620]]
def PTl7 : List ℕ := [fw [0x36b400037b5000, 0x40b700014100002b, 0x7300003f650014e6, 0x300087130014f620, 0x321000003406000, 0x10000371000022a, 0x41003da400022701, 0x21a230003e4100, 0x25a530041b400032, 0x6030020a510022a6, 0x12b70002bf400, 0x8b500003f42002, 0x3100001fa210026a, 0x700008a510020b40, 0x40b200001b6000, 0x46210014760002a, 0x7300022601002420, 0x3001fa5300277300, 0x11b400016a70001, 0xea13001c10600002, 0x100196060002000, 0x1a607001560700, 0x40b500024a230001, 0x10603001b10, 0x6004170300000000, 0x23a510001a21002, 0x1a040028b30000e2, 0x210017b600008a60], fw [0x27405001a60300, 0x387300005a60001f, 0x2060012721002320, 0x40035205001fa700, 0x25a510038a20003, 0x474000217030020b, 0x600003e600017a60, 0x3e540003e3400, 0x28a6000145000021, 0xa030005b50002810, 0x14f5000076050, 0x28a410020b50000, 0xab7000267020003f, 0x3100427040023606, 0x5b410024a2100, 0x177030004b72002c, 0x6030025b50001450, 0x60003103001ca300, 0x23a530002104002, 0x3706001d70500031, 0x2000e6050002103, 0x2be40000572100, 0x2362100016010007, 0x621001ab41001e60, 0x400356030001b700, 0x3e100003e65000, 0x3e6200197030026a, 0x4100123210032a70], fw [0xa75002460300, 0x37740002a100002f, 0xa510022b40000960, 0x6001db700035a040, 0x16020027f10002, 0xfb03003d10000421, 0x28a430040a40, 0x27f020042b5000, 0x20b70000e7040001, 0xb400014e50001d60, 0x40037b700001b620, 0x274040008a71001, 0x2b600027504001eb, 0x700016a500025b21, 0x10b710022b7000, 0xe621003c6040027, 0xa120027e43001520, 0x30031a0400042210, 0x1f1000008304001, 0x4e600020b410020b, 0x210016a40000c103, 0x5a300004b7000, 0xea600020b300022, 0xa40003e1000026a4, 0x20017100003bb500, 0x3da70000aa30000, 0x3e200008101002fb, 0x50001e7060023603], fw [0x4a600007a2500, 0x3f2100177130008, 0x6030008360000720, 0x50001b7200157030, 0x6a040027f50002, 0x7e02003eb4000275, 0x60009603000aa60, 0x24605003a60400, 0x12b400027f640010, 0x37000236070005a7, 0x4000910000103030, 0x27e120039a50000, 0x6050038b4000156, 0x30026b600000706, 0x14f400028b4000, 0x4a710017a210027, 0xe640001b71001e70, 0x4001a7040040b400, 0x32a510012a50002, 0x9a520042b600008b, 0x400172040001a50, 0x32a500003f6300, 0x1a30000f3210027, 0xf510003a620036b5, 0x2a6300271060, 0x6030000604000, 0x77060001a7300363, 0x40000ab500012a40], fw [0x17203000210100, 0x1a40002b4000003, 0x1010034b30001a60, 0x400021020001b500, 0x1a610021a70001, 0x1a24002be640010a, 0x75000fa75003a100, 0x5a50002c60200, 0x37b40002bf420016, 0x1000007203000876, 0x2670500107030, 0x2bf51000ea74001, 0x13210003f60002ca, 0x60002b1060007a05, 0x3f520040a2000, 0x27f63002ab40000d, 0xa630027f42002be6, 0x20042b70002c7020, 0x2bf100003105000, 0x210500417050010b, 0x70000f605000ba73, 0xe203002270500, 0x27501000aa730009, 0xa250027400002b40, 0x40003f3200047040, 0x2b5040008610003, 0x4b400022602001e1, 0x2aa530038a60], fw [0x2be600005a4000, 0x3f510007603002c, 0xa500015a03001727, 0x40a600024b600, 0x3e530041b70004, 0xa700037a61002cb, 0x700027f320039a60, 0x27f52001172100, 0x14b03000ea030008, 0x350000f100002b50, 0x10028a40000d1050, 0x316060016b70000, 0xc105002be12000e6, 0x40007a030008625, 0x33721000870400, 0xeb600026b700020, 0x7300010b60003960, 0x4000970300326040, 0x27e130010770000, 0xf703000861300212, 0x60000e6030011b21, 0x10b030019a7000, 0x2ab700020100002b, 0xe200007703002b50, 0x60003e63003b7040, 0x42703001e603004, 0x17020033b60001a1, 0x3100002bf64], fw [0x11b50001a60600, 0x3f610012a60002a, 0xb300005730002bf6, 0xf603003da500, 0x1f6050036a30001, 0x910000111000016b, 0x6100311000011a71, 0x2be13001960500, 0x242210031a03001f, 0x22100196040022a7, 0x26a6000087500, 0x157060014f14000, 0x53300017621000ab, 0x40002b5000034340, 0x21b620019a2100, 0x17a7000166030038, 0xb70000d101002750, 0x5000c10100176040, 0x22703000e100000, 0xd102002c6040013a, 0x730039a70000c102, 0x3500001520400, 0x176030031a060003, 0xf340003e50003510, 0x34b50001eb210, 0x38330002fb60000, 0x8b70002bf6300274, 0x30034b51002a330], fw [0x36b200014f1200, 0x62100156210014, 0x6140040a500008b7, 0x10027e5300241000, 0x1fa06002b505000, 0x1a7000246210005a, 0x620001b300011a60, 0x2cb60001410600, 0x5a7100312040035, 0x2040005b300028b6, 0x3b1000003e400, 0x2ab50001d704000, 0x70300391000017a, 0x400156050008b51, 0x1a204000722100, 0x2b40300006060007, 0x6070035607003a60, 0x5000d7200038b500, 0x4b610037340001, 0x2b500038a5000007, 0x500176050024a03, 0x8714001ba3000, 0x46030014e02002b, 0xe5200147500034b4, 0x10034b6100275030, 0x33b700000a21001, 0xe72100356060003f, 0x30003c1000040b60], fw [0x14f60002c70300, 0x2be530008a540015, 0x6040026b40002120, 0x4000770500121000, 0x1e6050000602001, 0x4f630027f400007a, 0x640038b300014e64, 0x276120006a5300, 0x10705002bf500014, 0x740000fa61001722, 0x1002750000106050, 0x203210023a04000, 0x5a5100076170014f, 0x30003e210041603, 0x36b300004a5400, 0x704002b5030038, 0xa300014e14000460, 0x40028b7000097060, 0x5b400014102002, 0xfb400003a310002a, 0x4200141030039660, 0x25321002f30300, 0x86040001a42003c, 0x6060000a640005b6, 0x3e7030007a210, 0x3eb500003501003, 0x9b410005b210039b, 0x6100272120016b71], fw [0x1640001d70600, 0x16b600004a50002f, 0xb700014f13001030, 0x400097050003e610, 0x36a40001b101000, 0x5a530026a4000034, 0x3003a6060004a53, 0x11a530008a5000, 0x377030010a64000f, 0xa240017670002072, 0x100006010012b300, 0x3a6030002500000, 0x5b7000011000040b, 0x300015205000ea21, 0x3a30001a70600, 0x3da600003e420002, 0xa41000eb70000ab3, 0xaa700001a410, 0x1f6210016a21000, 0xa63002710100181, 0x10009604000ca32, 0x3ca700015a0400, 0x1450200181020014, 0xf45000ba420014e6, 0x2002ca70000fb700, 0x27e500038720002, 0x5721002f703000aa, 0x420017a030009a64], fw [0x26703000ea2300, 0x2b1000027e600027, 0xf600038a700024a6, 0x36a5000333210, 0x36a60001d100003, 0x7b60000aa40002b1, 0x100035060026603, 0x7727002120300, 0xca31002b6120033, 0x7040003f64002660, 0x2003c6050000b700, 0x1f6040005a70002, 0xcb5000097040003e, 0x300014e520010360, 0x156060036a2000, 0xa1000041b60003e, 0xb60000aa410041a4, 0x3e640009a630, 0x25b40003a607001, 0x1000008a5300316, 0x400356040003f41, 0x77040038a4000, 0x1b510016b420008, 0x3030007a63001962, 0x10003f530022b600, 0x12a430001240003, 0x96030006a5200031, 0x600021060014f42], fw [0x4a21000837000, 0x144060041a600001, 0x2210011b61002ab6, 0x16a4100341000, 0x3d6030039260002, 0x1604001f603001aa, 0x40036b700016221, 0x216030031a7000, 0x3462300087210009, 0x7070008614000470, 0x30010b040041a700, 0x12a41001f606001, 0xa605001570500312, 0x30033b210003f62, 0xfa60000771500, 0x3f400011a500015, 0xa14000d1060014a4, 0x3002f100000c1060, 0xfb600007100000, 0x870300216600014e, 0x30036a700011a51, 0x3b703002110000, 0x10a63000fa230003, 0x5030031605000510, 0x1e7030003e310, 0x8b030010305001, 0x1330001450300337, 0x50031206000fa70], fw [0x14101000760400, 0x1da1400232210038, 0xb600003505003073, 0x1ca3100002210, 0x14e130038320001, 0xfb610022603000fb, 0x210042b04003c603, 0x144040032a6000, 0x11b6000016210014, 0xe400008770001522, 0x10027e400027f300, 0x10704000f705003, 0xbb70000f72100144, 0x500034020014505, 0x1fa71002710000, 0x15a0500337030015, 0xa1300117300014a4, 0x2001aa530008a610, 0x28b500010b05001, 0x9603000ea700019a, 0x540003e510003f20, 0x3f50002be3000, 0x1a5200192210015, 0x71500316030035a0, 0x50013a420018a420, 0x34b70000ab60003, 0x6b600003e320017a, 0x24001e3210010760], fw [0x2bf200014f0200, 0x1810600331000008, 0xa700001a60000d71, 0x34b60001e7050, 0x145040014e43002, 0x2a420025b300021a, 0x240038b200020a53, 0x21a60000e70500, 0x1aa510022702003e, 0xb700019a53000832, 0x100035020011b300, 0xca600014501000, 0xf7040000a700023a, 0x21001fa510004100, 0x7606001062300, 0x18a410014f150036, 0x740001ea14004160, 0x50014e420040a300, 0x25b600027e30002, 0x5b700014e1500423, 0x40012b210017a23, 0x1d7030015a2100, 0x8100002bf300024, 0xa700014f53001062, 0x60008b600014b020, 0x16a430014f64004, 0x16020023605003bb, 0x600004a700005321], fw [0x1, 0x6a600025100001da, 0x130016621002be50, 0x3e52002360400, 0x356050011b700008, 0xb2100266050004b5, 0x2260500216050, 0x14f52002c704002, 0x330002460400096, 0x7001ba310015100]]
def PTl8 : List ℕ := [fw [0x4020000e5100, 0xf200000f500000, 0xe320000f620000f4, 0x5030000e310, 0x5060000f64000, 0xe300000e640000f, 0x410000f530000106, 0xe61000040300, 0x40400005040000, 0xa300000e42000040, 0x50000e210000a310, 0x5010000e40000, 0xf300000f6100005, 0xf340000e50, 0xf510000e5300, 0xe6300001000000, 0x1010000f600000f5, 0x200001050000f320, 0xf210000f63000, 0xa6200004010000e, 0x200000e600000e54, 0xe340000f3100, 0x10300001020000, 0x4000000e100000e6, 0x50000e620000f650, 0x4060000e41000, 0xf42000000000001, 0x40000f100000f54], fw [0xe, 0x5200005020000505]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 4 => PTl4.getD b 0
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | 7 => PTl7.getD b 0
  | 8 => PTl8.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 113 (Sgen 113 9 xsT PT) NN (idxGen NB HB HT) id poolT s
theorem z_0 : span (Z 0) 0 0 = true := rfl
theorem z_1 : span (Z 1) 0 0 = true := rfl
theorem z_2 : span (Z 2) 0 0 = true := rfl
theorem z_3 : span (Z 3) 0 0 = true := rfl
set_option maxRecDepth 1000000 in
theorem h_4_0_12 : span (Z 4) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_12_12 : span (Z 4) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_24_7 : span (Z 4) 7 24 = true := by decide +kernel
theorem j_4_0_24 : span (Z 4) 24 0 = true := @span_join (Z 4) 12 0 12 h_4_0_12 h_4_12_12
theorem j_4_0_31 : span (Z 4) 31 0 = true := @span_join (Z 4) 24 0 7 j_4_0_24 h_4_24_7
theorem z_4 : span (Z 4) 31 0 = true := j_4_0_31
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
theorem h_5_204_10 : span (Z 5) 10 204 = true := by decide +kernel
theorem j_5_0_24 : span (Z 5) 24 0 = true := @span_join (Z 5) 12 0 12 h_5_0_12 h_5_12_12
theorem j_5_24_24 : span (Z 5) 24 24 = true := @span_join (Z 5) 12 24 12 h_5_24_12 h_5_36_12
theorem j_5_48_24 : span (Z 5) 24 48 = true := @span_join (Z 5) 12 48 12 h_5_48_12 h_5_60_12
theorem j_5_72_24 : span (Z 5) 24 72 = true := @span_join (Z 5) 12 72 12 h_5_72_12 h_5_84_12
theorem j_5_96_24 : span (Z 5) 24 96 = true := @span_join (Z 5) 12 96 12 h_5_96_12 h_5_108_12
theorem j_5_120_24 : span (Z 5) 24 120 = true := @span_join (Z 5) 12 120 12 h_5_120_12 h_5_132_12
theorem j_5_144_24 : span (Z 5) 24 144 = true := @span_join (Z 5) 12 144 12 h_5_144_12 h_5_156_12
theorem j_5_168_24 : span (Z 5) 24 168 = true := @span_join (Z 5) 12 168 12 h_5_168_12 h_5_180_12
theorem j_5_192_22 : span (Z 5) 22 192 = true := @span_join (Z 5) 12 192 10 h_5_192_12 h_5_204_10
theorem j_5_0_48 : span (Z 5) 48 0 = true := @span_join (Z 5) 24 0 24 j_5_0_24 j_5_24_24
theorem j_5_48_48 : span (Z 5) 48 48 = true := @span_join (Z 5) 24 48 24 j_5_48_24 j_5_72_24
theorem j_5_96_48 : span (Z 5) 48 96 = true := @span_join (Z 5) 24 96 24 j_5_96_24 j_5_120_24
theorem j_5_144_48 : span (Z 5) 48 144 = true := @span_join (Z 5) 24 144 24 j_5_144_24 j_5_168_24
theorem j_5_0_96 : span (Z 5) 96 0 = true := @span_join (Z 5) 48 0 48 j_5_0_48 j_5_48_48
theorem j_5_96_96 : span (Z 5) 96 96 = true := @span_join (Z 5) 48 96 48 j_5_96_48 j_5_144_48
theorem j_5_0_192 : span (Z 5) 192 0 = true := @span_join (Z 5) 96 0 96 j_5_0_96 j_5_96_96
theorem j_5_0_214 : span (Z 5) 214 0 = true := @span_join (Z 5) 192 0 22 j_5_0_192 j_5_192_22
theorem z_5 : span (Z 5) 214 0 = true := j_5_0_214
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
theorem h_6_984_4 : span (Z 6) 4 984 = true := by decide +kernel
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
theorem j_6_960_28 : span (Z 6) 28 960 = true := @span_join (Z 6) 24 960 4 j_6_960_24 h_6_984_4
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
theorem j_6_0_192 : span (Z 6) 192 0 = true := @span_join (Z 6) 96 0 96 j_6_0_96 j_6_96_96
theorem j_6_192_192 : span (Z 6) 192 192 = true := @span_join (Z 6) 96 192 96 j_6_192_96 j_6_288_96
theorem j_6_384_192 : span (Z 6) 192 384 = true := @span_join (Z 6) 96 384 96 j_6_384_96 j_6_480_96
theorem j_6_576_192 : span (Z 6) 192 576 = true := @span_join (Z 6) 96 576 96 j_6_576_96 j_6_672_96
theorem j_6_768_192 : span (Z 6) 192 768 = true := @span_join (Z 6) 96 768 96 j_6_768_96 j_6_864_96
theorem j_6_0_384 : span (Z 6) 384 0 = true := @span_join (Z 6) 192 0 192 j_6_0_192 j_6_192_192
theorem j_6_384_384 : span (Z 6) 384 384 = true := @span_join (Z 6) 192 384 192 j_6_384_192 j_6_576_192
theorem j_6_768_220 : span (Z 6) 220 768 = true := @span_join (Z 6) 192 768 28 j_6_768_192 j_6_960_28
theorem j_6_0_768 : span (Z 6) 768 0 = true := @span_join (Z 6) 384 0 384 j_6_0_384 j_6_384_384
theorem j_6_0_988 : span (Z 6) 988 0 = true := @span_join (Z 6) 768 0 220 j_6_0_768 j_6_768_220
theorem z_6 : span (Z 6) 988 0 = true := j_6_0_988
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
theorem h_7_912_5 : span (Z 7) 5 912 = true := by decide +kernel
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
theorem j_7_0_96 : span (Z 7) 96 0 = true := @span_join (Z 7) 48 0 48 j_7_0_48 j_7_48_48
theorem j_7_96_96 : span (Z 7) 96 96 = true := @span_join (Z 7) 48 96 48 j_7_96_48 j_7_144_48
theorem j_7_192_96 : span (Z 7) 96 192 = true := @span_join (Z 7) 48 192 48 j_7_192_48 j_7_240_48
theorem j_7_288_96 : span (Z 7) 96 288 = true := @span_join (Z 7) 48 288 48 j_7_288_48 j_7_336_48
theorem j_7_384_96 : span (Z 7) 96 384 = true := @span_join (Z 7) 48 384 48 j_7_384_48 j_7_432_48
theorem j_7_480_96 : span (Z 7) 96 480 = true := @span_join (Z 7) 48 480 48 j_7_480_48 j_7_528_48
theorem j_7_576_96 : span (Z 7) 96 576 = true := @span_join (Z 7) 48 576 48 j_7_576_48 j_7_624_48
theorem j_7_672_96 : span (Z 7) 96 672 = true := @span_join (Z 7) 48 672 48 j_7_672_48 j_7_720_48
theorem j_7_768_96 : span (Z 7) 96 768 = true := @span_join (Z 7) 48 768 48 j_7_768_48 j_7_816_48
theorem j_7_864_53 : span (Z 7) 53 864 = true := @span_join (Z 7) 48 864 5 j_7_864_48 h_7_912_5
theorem j_7_0_192 : span (Z 7) 192 0 = true := @span_join (Z 7) 96 0 96 j_7_0_96 j_7_96_96
theorem j_7_192_192 : span (Z 7) 192 192 = true := @span_join (Z 7) 96 192 96 j_7_192_96 j_7_288_96
theorem j_7_384_192 : span (Z 7) 192 384 = true := @span_join (Z 7) 96 384 96 j_7_384_96 j_7_480_96
theorem j_7_576_192 : span (Z 7) 192 576 = true := @span_join (Z 7) 96 576 96 j_7_576_96 j_7_672_96
theorem j_7_768_149 : span (Z 7) 149 768 = true := @span_join (Z 7) 96 768 53 j_7_768_96 j_7_864_53
theorem j_7_0_384 : span (Z 7) 384 0 = true := @span_join (Z 7) 192 0 192 j_7_0_192 j_7_192_192
theorem j_7_384_384 : span (Z 7) 384 384 = true := @span_join (Z 7) 192 384 192 j_7_384_192 j_7_576_192
theorem j_7_0_768 : span (Z 7) 768 0 = true := @span_join (Z 7) 384 0 384 j_7_0_384 j_7_384_384
theorem j_7_0_917 : span (Z 7) 917 0 = true := @span_join (Z 7) 768 0 149 j_7_0_768 j_7_768_149
theorem z_7 : span (Z 7) 917 0 = true := j_7_0_917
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
theorem h_8_60_7 : span (Z 8) 7 60 = true := by decide +kernel
theorem j_8_0_24 : span (Z 8) 24 0 = true := @span_join (Z 8) 12 0 12 h_8_0_12 h_8_12_12
theorem j_8_24_24 : span (Z 8) 24 24 = true := @span_join (Z 8) 12 24 12 h_8_24_12 h_8_36_12
theorem j_8_48_19 : span (Z 8) 19 48 = true := @span_join (Z 8) 12 48 7 h_8_48_12 h_8_60_7
theorem j_8_0_48 : span (Z 8) 48 0 = true := @span_join (Z 8) 24 0 24 j_8_0_24 j_8_24_24
theorem j_8_0_67 : span (Z 8) 67 0 = true := @span_join (Z 8) 48 0 19 j_8_0_48 j_8_48_19
theorem z_8 : span (Z 8) 67 0 = true := j_8_0_67
set_option maxRecDepth 1000000 in
theorem h_9_0_1 : span (Z 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z 9) 1 0 = true := h_9_0_1

set_option maxRecDepth 1000000 in
theorem lower : ∀ t : ℕ, HasCircuitSize 7 fT t → 10 ≤ t := by
  refine prove_base 7 113 9 fT rowsT xsT poolT NN NB HB HT PT
    ⟨fun i => (4 : ℕ).testBit i.val, fun i => (68 : ℕ).testBit i.val, by decide +kernel⟩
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

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 15]⟩], 16⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_98440__k10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_98440__k10 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282345449778798201555816545146372096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282345449778798201555816545146372096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_98440__k10.upper, PEqualNP.Outside.V_meta_98440__k10.lower⟩
