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
namespace PEqualNP.Outside.V_meta_98366__k10
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0xfffaeeaafcf0cc00) 64) 0xfff0000000000000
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
def rowsT : List ℕ := [10, 11, 14, 15, 20, 20, 21, 21, 22, 22, 23, 23, 24, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 33, 35, 36, 37, 37, 38, 39, 39, 40, 41, 41, 42, 42, 43, 43, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 49, 50, 50, 51, 51, 51, 65, 66, 67, 67, 68, 69, 69, 70, 70, 71, 71, 71, 72, 73, 73, 76, 76, 77, 77, 77, 80, 81, 81, 82, 82, 83, 83, 83, 88, 88, 88, 89, 89, 89, 96, 98, 98, 100, 100, 102, 102, 102, 104, 104, 104, 108, 108, 108, 112, 112, 112, 114, 114, 114, 74, 75, 78, 79, 52, 84, 53, 85, 54, 86, 55, 87, 56, 57, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 97, 99, 52, 53, 101, 54, 55, 103, 56, 57, 105, 58, 106, 59, 107, 60, 61, 109, 62, 110, 63, 111, 52, 56, 53, 57, 113, 54, 58, 55, 59, 115, 97, 74, 75, 99, 84, 85, 101, 78, 86, 79, 87, 103, 74, 75, 105, 78, 92, 79, 93, 109, 84, 85, 113, 86, 90, 87, 91, 115, 90, 92, 120, 91, 93, 121, 97, 99, 106, 101, 116, 103, 110, 118, 105, 106, 120, 109, 110, 124, 113, 116, 120, 115, 118, 122]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0x2492be39, 0xb9b9b79ccd9b6f33, 0x2cca00000e39b9b9, 0xb79ccd9b6f332cca], fw [0xe12e627e, 0xafe3be0f1e38bc3, 0xcf0fe00e603e003e, 0x3be0f1e38bc3cf0f], fw [0x4b8f848a, 0xfe3fc0a5fe03f3fc, 0xffc038f80003e3f, 0xc000fe03f3fc0ffc], fw [0x93f44fd4, 0x3fca194afffc03ff, 0xf00f03f00fc03fc0, 0xfffc03fff00f], fw [0xfe490fff, 0xd414c3ff56adb3ff, 0xfff0fc000fffc000, 0x3ff000003fffff0], fw [0xfffff921, 0x212127fffffffd55, 0x7550fffff0000000, 0x3fffffffc000000], fw [0xffffffff, 0xfffffe10a9524eaa, 0x8aafffffffffffff, 0xfc00000000000000]]
def NN : ℕ → ℕ
  | 3 => 6
  | 4 => 43
  | 5 => 201
  | 6 => 1187
  | 7 => 1069
  | 8 => 69
  | 9 => 1
  | _ => 0
def HTl3 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xf4d40a1ed3051909, 0xcb7a9f9ac6354423, 0x6ec7b0f03d47cdf7]]
def HTl4 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffda69cef, 0xf902f2aaef8ebee3, 0xec8af2fde890b9db, 0xdf5695bfda482cda, 0xc9bc5076c811a3af, 0xc30cbb2ec145d252, 0xb81f7606a78a8af0, 0xa765d3969ed7eb08, 0x9e8254d29b89e903, 0x88e49e2287c73c65, 0x871243b77a8e6eae, 0x73c881b36fdc014b, 0x6f739c935eb29e9f, 0x5c7a515d4b23ed93, 0x47a57af8461a320f, 0x3bf6cfbf335335c0, 0x30bbb25e2516ff64, 0x22b82728213b0ae6, 0x1f06cfa11dac6fb4, 0x14c24ec612b74984, 0x1150204b0e431e5e, 0x4c11d7c04a4dde4]]
def HTl5 : List ℕ := [fw [0x4dbd25a84d7022f2, 0x4b23ed934b14d905, 0x49c424d0489bf91e, 0x485da18d4646238c, 0x456e0773445be2eb, 0x43aa495542ed67e2, 0x42b609273fb26e11, 0x3faf266e3fa13da2, 0x3f522bc33cfbb510, 0x3b091a0f3587fd30, 0x3414b7d6334712c2, 0x3316d77132b1b4dc, 0x310f286e30f1d770, 0x2fd940e42ea2c84c, 0x2e07909a2daecdac, 0x2a8b5a8e296b46eb, 0x2956a26728b90023, 0x263443aa242f466c, 0x222a1d652083acd8, 0x204adafe200c33eb, 0x1ff28ba71eb6f057, 0x1dc2f0a51cc600f3, 0x1c8dc1501ba05634, 0x19ee5e941771f2e9, 0x1637c77215395400, 0x149ebcfd11ec0a7c, 0x119c38c30efa8e03, 0xbecce450bd4ffba, 0xbb476a609a10d43, 0x89460c105546f65, 0x283f1050253ccb8, 0x202065900d03c25], fw [0xa1d8df45a19b83e0, 0x9f1ca6849ccbaeaa, 0x9bbbd09e9b9ec211, 0x99c65b5499a3a26d, 0x96b7787692e8cadc, 0x92cec0ff92b40376, 0x8fb3552e8facff4a, 0x8ea8ba568d53c72d, 0x8d1e8e418c034dcd, 0x8a114d49896540b2, 0x87ec89c786857d30, 0x861514b4851c72c2, 0x851507a284ef56e7, 0x84b0784083335bfe, 0x7d023d637be58bde, 0x7a13777479de2a49, 0x797eac4a78462f64, 0x7536ae04750fe5c3, 0x74d7daf57436cfef, 0x7337ac0373230d9a, 0x723f1fba72208a42, 0x7154b7a070fef5b8, 0x6c3440f66c0fec3e, 0x677366d465a10c69, 0x65545077649a0a72, 0x63ec33ec63512c6a, 0x63304c506138b7a1, 0x60d2e27360262fb5, 0x5ed46e1f5d94a08c, 0x5918643b575f1264, 0x54e7bf4f5201a4b9, 0x517376b14e029922], fw [0xf362ea63f3034988, 0xf2fe3620ee0f7d50, 0xed2f47a6ea044af1, 0xe9aa9519e90a94cf, 0xe79f8fd7e743abf3, 0xe56879b1e4699bb9, 0xe18d4f92e04fb8b4, 0xe022d56fde5a0c79, 0xdce94346da29c569, 0xd81471b1d7074d94, 0xd7054a38d6895c1e, 0xd28ee347d26c2a60, 0xd23c6338d1da486e, 0xd1421642ce241497, 0xcc8326b7cbbe579f, 0xcb86c533cacbc617, 0xca36a24eca117cb9, 0xc9655cc8c89ade53, 0xc8942d00c89065f4, 0xc5f03db1c5c38003, 0xc4c372f1c47bedd7, 0xc21f1339c145d252, 0xc0a05e39bedfd379, 0xbd790033bca1af8d, 0xbb8f59f3b830f2b6, 0xb81d823bb7e27e7f, 0xb7582203b4b3c32d, 0xb2aa4b54ae0c3dd7, 0xadc9ad2aa7c9e68a, 0xa713bc2fa6873634, 0xa5d21673a4bcc5a0, 0xa4285df8a2b080ac], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffd95984e, 0xfbeaa8d7fbd5d9e9, 0xfa4eb0b0f91b4393, 0xf5473729f538b883, 0xf52e011ef3b190f7]]
def HTl6 : List ℕ := [fw [0xab6d7b30aadcf53, 0xa91ed8e09ba9b42, 0x9acb1480942a512, 0x914237608f02c19, 0x8ac6a9608ac4c61, 0x8a59e5208981477, 0x82679a60812aab0, 0x7ad2291076d5772, 0x7503bd706eb736b, 0x6db5ceb06d63b43, 0x6bde12406b5cc30, 0x6af759f06a3fd8b, 0x68ca9970620af15, 0x60a511505e96576, 0x5dcf67d057bc9c1, 0x574a550054225f6, 0x4e170be04c8eb79, 0x4a8d1c904906a35, 0x487780e046745b7, 0x465a0600448da9f, 0x3fd7bb403f5f53f, 0x3e73f5903e50485, 0x3a13d220376f6a4, 0x36bddfc036aa603, 0x348d4b60347ed1c, 0x307324002e71cec, 0x27d0d9a01eaf0f0, 0x1b5d2840129d3a7, 0x100bd2c00f26888, 0xf0412000df4874, 0xcf8dcb009fd5cb, 0x92d542007374e3], fw [0x179e4f7f177f4e62, 0x1776c83d17614a83, 0x173f2775170a3bf2, 0x168ff3621648652f, 0x1638fb8b15fa6e4e, 0x15e570df15de3b67, 0x15d628e215af9b74, 0x15a6fb94156a9a4d, 0x14de8a4e14bd4ddb, 0x149ffca11498324a, 0x13dc5c0a13acdbfa, 0x136fbf0d1361cfbc, 0x1323ec6913110b46, 0x12d3aa8112bc146a, 0x129218d512780ef8, 0x12595488123a9a95, 0x11c6c7e0117a50d8, 0x1165a9bf115dc92e, 0x111a2951110e87d0, 0x10cefac3107282ac, 0x10526f6810301b30, 0x10186cff0fa1bc75, 0xf13a6cb0ec28773, 0xebf13cc0e86ea00, 0xe6ba3dd0e3f9b0e, 0xdf5c6c90dd3f3ba, 0xdd3b2f20dbfcd76, 0xdb00edc0d6152d2, 0xd5d51860d43b870, 0xcba026f0c337b29, 0xc1dfbac0b76d854, 0xb55fef80b433a4c], fw [0x2883f30428449873, 0x282c399c27feb3b0, 0x27247c0426ec6a3f, 0x268727d42632fb2a, 0x2628435325d2b8dc, 0x25c4800725573c12, 0x2545fe442506f68a, 0x24dffdf824d4ec3e, 0x24cf673024c3f081, 0x243bacd724176456, 0x23b4562f239f02c3, 0x238e58ca22c09005, 0x22981f9722604db7, 0x224df482222a98dc, 0x2194150d217c9750, 0x2144d1d9211fb897, 0x20f2d1b920e8bdfb, 0x205d0f53200c33eb, 0x1ff66ab91fe28a55, 0x1f8d93791f1b7fb9, 0x1ed6219c1e77df21, 0x1e462c941e4167fc, 0x1e0b0a621cded3ea, 0x1c5e96161bec1e57, 0x1be71a001bc558b3, 0x1b8a7dc21b369229, 0x1b2d89fe1b1ea7ac, 0x1b13d9421aff488a, 0x1aee2ad51abaf46d, 0x19dacf9c183228d4, 0x181fb4b3181ee163, 0x180cf5ef17b4135a], fw [0x38a249da388473e8, 0x381892a837ae02ab, 0x37a8ac3637a5d7b9, 0x37868d6336aa6c51, 0x369fe0223699c2d4, 0x3665bd12365fc71b, 0x35bb28cb35b8dced, 0x359557843593210b, 0x3553e01235422a8b, 0x3441651934336c94, 0x33446d233314e394, 0x3300f64832aad657, 0x3274356c320fd323, 0x31ef2ab231c4f96e, 0x317675be31319515, 0x3127e86130abccd1, 0x30744f3a300ae166, 0x2fe35d502fcbf862, 0x2f7d69a62f29e859, 0x2f24b41f2f1d2758, 0x2e923a622e3caae9, 0x2e1c41542df0ede9, 0x2dc450c82d60a4f7, 0x2ca7c95e2c4758bc, 0x2bf3d2892b93ccef, 0x2b2e0e232b0bfd1e, 0x2ae0a2e22ac3735d, 0x2a8c7e1d29bb03a7, 0x29a77dcf29943e03, 0x298dcd4d2958909c, 0x294369ab28c564a7, 0x28b9002328ae9341], fw [0x46a8fdd046a13160, 0x4689c83a467afad4, 0x4664377f464ae7f2, 0x45e73c1045cf1a64, 0x458b61cc457ce7fb, 0x4555447b4554fb38, 0x450724d944573d18, 0x43e3192943be1d06, 0x43b25d1843b23488, 0x43abe7034394b22e, 0x431cf64742de0fe7, 0x42b60927424809d1, 0x423e135642255f21, 0x41fc99f041e66394, 0x41e2901341995c3f, 0x41564064411c874e, 0x410b535940f04635, 0x40eeb56f4021e032, 0x3fd956713f96eeaf, 0x3f1067693efa9743, 0x3edd8f873ec2a975, 0x3de506033dc6720d, 0x3db42b503d421cb0, 0x3c5bbc2b3c24838a, 0x3c05eab53b8fcad5, 0x3b0f67ea3ae1f0e1, 0x3ad4ef5e3a4a43b2, 0x3a3c96cf39c8508f, 0x3991b64c392d476a, 0x392a2d1639251c5d, 0x38fd9b5538f268de, 0x38d9739b38b07ef9], fw [0x5114150e50e7f6a2, 0x50b683ce50af52f4, 0x505903315041c071, 0x500f96a94fead272, 0x4fe32d404fd436b6, 0x4fc6d84e4f8dbe6a, 0x4f60ecaf4f53920b, 0x4f52fa494f4f75f1, 0x4ed030254ec670a1, 0x4ec483d04e9f69b4, 0x4e8e02e64e8376a4, 0x4e7eda054e525806, 0x4e137e694df0c582, 0x4da432184da1ab94, 0x4d708e444d2e75bc, 0x4d0bbcd54d04be4c, 0x4cf75f904cf6557f, 0x4c8e75774c836e6c, 0x4bdbb61b4bb5c336, 0x4b1102004ae5973e, 0x4abb7ee44a66f5ca, 0x4a5c3aa24a2d200d, 0x4a1ef45c4a10e934, 0x49ceca4d49c0214d, 0x49aa640749926cb1, 0x48e15d2b48e05611, 0x48dbcd6248ba7d2f, 0x485ad5e5481ff25b, 0x481e856847f60281, 0x478e4bba4783f705, 0x4760cace471ef3c6, 0x46fea72646e05aaa], fw [0x617e96ce60a13d08, 0x5ef4dbe55eb63e1c, 0x5e8aa6505e35e7ac, 0x5df497e35defd34b, 0x5dcbb8485d67cb1d, 0x5d2e02bf5ccce5f0, 0x5c9203905c47b736, 0x5c4701cd5c37cc10, 0x5c34d6da5c09e511, 0x5bdd0d605bd88e4f, 0x5bb4ee355b910615, 0x5b5fa38f5afd5b0c, 0x5af3fdd95aebdba1, 0x5aeb5f725ae4fd78, 0x5ac244915a79bad0, 0x5a32651e59de32e2, 0x59db19bf59cb2f93, 0x59893aeb5984a886, 0x58a16c47589835ca, 0x58342852581a9ea1, 0x579c933b575dece5, 0x573b33fe55fbe8c8, 0x55fbce2b55e325b6, 0x5585872f55445f7b, 0x5526f1b25507851c, 0x54fb9aa553ce9b72, 0x53cdabc953bba355, 0x53a6a91e539cff22, 0x5317617552c9175a, 0x52bf7695526a7fb9, 0x52022ad351b1d64c, 0x515bdc735147518e], fw [0x71a7e6a4711f76b4, 0x70f72c7f70c11401, 0x6f742fe06ef8b632, 0x6ef0fcd36edeac55, 0x6ecd790b6ec75d31, 0x6e421de06e074401, 0x6da6c15d6d04c3d3, 0x6ce8c1b86c6cb6e0, 0x6c3440f66c2fca47, 0x6c1c12526be28fdf, 0x6bd5d8c56b6be114, 0x6ad478336ab5cb63, 0x6a8f0e316a8b36d1, 0x6a03bc2a69ebab84, 0x69b4901369696ef6, 0x6942a952691880dc, 0x68bb538a68b3e2c8, 0x68aa0d5e687c9929, 0x67ceda1b67c6d2c2, 0x67acbe03674b37d2, 0x67050a9c67030e53, 0x66c001196676955f, 0x6621389f65d03e2d, 0x65cc946e651445e2, 0x64a3dd66649b9b86, 0x647c421d642aefd9, 0x64195c6b63eaadda, 0x63bd075a639100ae, 0x6370a9b6636dfd2d, 0x63692a716362c17e, 0x633acd33628fbb56, 0x6234c25f621d4d40], fw [0x7ea0e0037e91fdf1, 0x7e4cb9dd7ddf87b9, 0x7dab6f367d99d21f, 0x7d986b247d87eeb5, 0x7d815e887d2da556, 0x7d0a0c4d7cbfe223, 0x7ca7d9b17c8e6b5b, 0x7c669d6a7c1784f8, 0x7bfae8f57baf3336, 0x7b8c78737b6f7c8c, 0x7b2d79527b2135cb, 0x7ae277827a8d96bf, 0x7a0e9ab57a0d1551, 0x799cf04379922531, 0x79870be7796f6c4a, 0x794a4d1e794464f7, 0x78cd80db78cd5188, 0x78c191ae78ac06a4, 0x786f65c7783dfeab, 0x7831125078030d94, 0x77c69433772cb82a, 0x770371fe76d53b39, 0x76c1259d76b34627, 0x75e5a79b7549022d, 0x75399b7f7513b63a, 0x75024b617414f295, 0x73d05c1e73cdbc42, 0x7312d11072ec781e, 0x72c34ee372af6197, 0x7293b480728d17ce, 0x7266b6e9726588d0, 0x72512f0f72250785], fw [0x8d1fb1d08d1e8e41, 0x8c725b428c6977a7, 0x8c484b038c08be85, 0x8b75e1e78b639803, 0x8b5c2e3f8b5a92b5, 0x8b4b24d58b010a41, 0x8ac7242b8abf6d4f, 0x8a6e02668a4f7e93, 0x8a29994e89ff2465, 0x89c7a30c895b5dc3, 0x889b4942888ec160, 0x887b530e8846bd65, 0x8806267687c8a88c, 0x87523cad87007caa, 0x86aa9809869d0895, 0x8678939b860bb066, 0x85c8f21d859ed097, 0x854d0625852b534a, 0x8507043384f04c84, 0x848929108460df25, 0x842e3c608427acbb, 0x841ff25983b2cf1a, 0x83a641a883675b44, 0x8335ef7182b726aa, 0x8294bb9a821a813c, 0x81fea4cc81f67520, 0x81cc378e81c58ebd, 0x814c291c813f495e, 0x80cd245c80c7cd2d, 0x80bd8863802cf79f, 0x7fe6fef97facd121, 0x7fa64b307eb290c2], fw [0x99c395c19964342f, 0x993313d598dd6a68, 0x98a02fe09846a03a, 0x981e63e3978f3cb1, 0x9752914197475ecc, 0x971375f1970c5834, 0x96e99f4d96be1ddd, 0x96af557596a1158c, 0x96620c30962cdcd2, 0x95e3549895e30770, 0x95c98b2b955e1d90, 0x953e0a0a9530208a, 0x950ade5894aa05f4, 0x945fac42944b78bd, 0x9449adee9422dcb7, 0x93e7073d93d7bde2, 0x93d5fab393c819d1, 0x93b857b59362c091, 0x934c6e6f932837c3, 0x9307798693062b99, 0x923501a5920d82f0, 0x91e6143591cd0591, 0x91a44e6f915aebf5, 0x91390bc79132114e, 0x90d002c490435c66, 0x8ff506858fcd8a1c, 0x8f2945188f247dc9, 0x8f0a67f18ee8816f, 0x8ebba00e8e2700a2, 0x8dc1e9b88dbe67a6, 0x8db7e7238d9f30d1, 0x8d6d759b8d56a710], fw [0xa7feb9d6a7afaadb, 0xa7938ed5a754fed4, 0xa74ee145a727678a, 0xa7236604a6e2e8a5, 0xa6b2918da677a5fd, 0xa65cf861a6517a26, 0xa64e739da543a329, 0xa53fdb98a51a1721, 0xa4db3d84a4d28904, 0xa4d1681aa4cd2a43, 0xa4c9fdada42aad6c, 0xa3f634d7a3b1ecc0, 0xa35b16e4a34b9157, 0xa30c5aefa29a06cc, 0xa1da3937a1d26ca8, 0xa1bb9895a19c76a4, 0xa17d8814a162c187, 0xa10aa332a0e3c2ec, 0xa07839b69f7333bf, 0x9f2f26eb9ef3d61b, 0x9e7076dd9e3ed754, 0x9e1241b69d810b72, 0x9d6823119d35476b, 0x9cdabf629c64b714, 0x9c0745b09bf56d1c, 0x9b90cf089b86f99e, 0x9b4d57789b30783f, 0x9b218af89b05e726, 0x9adbeaa89ad88409, 0x9aabc65b9a34a990, 0x9a062f9899e87ebe, 0x99e376b199cfd8d1], fw [0xb5c502d3b5aad8eb, 0xb5a6c880b59ef51c, 0xb59412eab53948dd, 0xb5321d79b511bd6a, 0xb50b1bc7b4f76d7c, 0xb4f52d80b4f24b54, 0xb4b923afb4b1cdf5, 0xb4a693f7b4825b3b, 0xb45918aeb3f3aa2b, 0xb34e1489b342f52a, 0xb2fc95f5b27a050e, 0xb1c5bd1ab1c1f28f, 0xb127375db0f9ba59, 0xb0cb2beab04e2477, 0xb02c95f3affee51d, 0xafe4db40af709f8f, 0xaec8ea5fae3463ff, 0xad8366a4ad024754, 0xacb2dd49ac602fc5, 0xac5c79e0ac56ebd7, 0xac44b2ceac3f6a68, 0xac2f53bbabd87025, 0xab9169e0ab3eac33, 0xab1a4c63ab105663, 0xaae3c0c5aaccd268, 0xaa381889aa1dd373, 0xa9c4e228a9b22779, 0xa9b072c3a97c399f, 0xa9738e5da910a994, 0xa881e06ba8624e17, 0xa8609e6aa8401bfe, 0xa81c790ea8026b67], fw [0xc2fa471ac2cea246, 0xc2b04140c261083e, 0xc237ec65c230bcc9, 0xc206d66bc1c62b53, 0xc1965627c14536cf, 0xc0fb2512c0cb4956, 0xbfc95edbbfbac0ca, 0xbfac465ebf8cf1a4, 0xbf253743beec9149, 0xbede8166bed2b0c7, 0xbeb19e21be41dbf8, 0xbdd581c4bdc9db9b, 0xbdbcc071bd1f2dce, 0xbd149ceabcdc10a5, 0xbcbfb06ebc6e4d72, 0xbc66b765bc5b7e64, 0xbc3d4a9ebc1ab726, 0xbbf79693bb8d41c5, 0xbb72db75bb680049, 0xbb5d9e85bb23a9a5, 0xbafd2f85ba955a0c, 0xb9e58ac3b9a367c5, 0xb973a9a0b9409080, 0xb91dd799b90c2a6e, 0xb8e1a03bb8a5de5d, 0xb87bc2cbb87bbcd7, 0xb8102b42b7b40fda, 0xb726fc1ab6ef5282, 0xb6e84fbcb6c99f5d, 0xb678a49bb6363af4, 0xb631da60b60b758e, 0xb5f9a600b5cdeaab], fw [0xcf7bf56bcf560e79, 0xcf4486cbcf31c5b6, 0xce8d0f68ce683649, 0xce116222cdb2e77e, 0xcd5d3e0ecd1195d0, 0xccec2dc9cc850fd5, 0xcc1c2a9dcbedc132, 0xcbe3a501cb354ffc, 0xcae3823acab4d830, 0xca27b2eaca244b0c, 0xca241c2fca20fedb, 0xca0c2feec9fe45f4, 0xc9b93fc4c941c0c5, 0xc937eb5bc9272741, 0xc92229d7c909c912, 0xc899d74fc8802c21, 0xc877a643c86fa5bf, 0xc85fc821c858d83e, 0xc84b30bbc80d0cca, 0xc7ec330fc7de92a9, 0xc79d8e05c7969e1d, 0xc70f75d0c670d327, 0xc666e47ec65a0279, 0xc63facd1c63230ef, 0xc6267f21c5c639fc, 0xc5c38003c5b53ddd, 0xc53dafe6c53d50f4, 0xc52afab7c51a8025, 0xc514c831c4fabe54, 0xc463b740c44789eb, 0xc3c88b50c3beb5e6, 0xc39d8681c387c6a0], fw [0xdb3f3a57db396939, 0xdb152106dae4c141, 0xdae4720ddae2e131, 0xdadcd15bdac1f3a6, 0xda8c971bda7b111f, 0xd9c7bb45d9b5ab2f, 0xd99d471ad923a56d, 0xd8fb36bad8e85b94, 0xd8dd7962d8c4a002, 0xd8a02b86d883bd80, 0xd86f15b9d7f7a5a1, 0xd7cccf32d7b70ffa, 0xd7b50149d7a6e9ed, 0xd71a2bf6d7054a38, 0xd703a4e0d6b96737, 0xd6ab8c43d64c02fa, 0xd627bd8ed619bcb9, 0xd6133fd4d612287b, 0xd5f14030d5e478d0, 0xd584820ed5700f84, 0xd56daac6d50e6aa8, 0xd4f8d009d4f1e2a9, 0xd4e9c6f6d4e10c40, 0xd4d0a3ded45b8dcd, 0xd3c78135d3253f2d, 0xd2e3ad81d2dfbeaf, 0xd2bd05c8d2b5e4d5, 0xd297b90bd268e25c, 0xd254378ed22cdffd, 0xd2185c8cd1ae3161, 0xd1949be5d188b41b, 0xd0f6b35ccfb4648b], fw [0xe7838037e743abf3, 0xe737b11fe70b1b81, 0xe6d450cfe6c41475, 0xe6755faee60276a9, 0xe5ec3ce4e5cffa7f, 0xe5553c8fe50e3656, 0xe50313f7e4e58abd, 0xe4c1633ae489a8d3, 0xe44a20aee447a8ca, 0xe4195d8ae3f69482, 0xe3e2d456e3df5ccf, 0xe3d70597e360580f, 0xe3256c43e3163e26, 0xe3098233e2e7c967, 0xe2c1c780e2a5f10a, 0xe2a0c7bbe29f892e, 0xe28dae08e27fdc14, 0xe27161ebe22ac7ff, 0xe1966685e0f15869, 0xe0ba43bbe0aa0e2b, 0xe0a9f893e094b453, 0xe092d2c8e06deeaf, 0xdf219f0edf1c56a8, 0xdeef4743dea9773f, 0xde8b2033de895396, 0xde73344edded42a3, 0xddc0ad05dce3b2ba, 0xdcc2114fdca1ce68, 0xdc5c90afdc3679d7, 0xdc1771d7dbe59b2e, 0xdbc89218dbb5b0ff, 0xdba9fdbbdb481403], fw [0xf599b132f5974083, 0xf56bf32bf553b4c3, 0xf5473729f4dad1fa, 0xf4a0b6a3f492f9c5, 0xf4603944f43785fe, 0xf3eee425f3d7700b, 0xf39f36aaf39bbcbc, 0xf36ce2c6f3560ee5, 0xf32d85aaf316ad3e, 0xf2f5cc97f2835039, 0xf2168e1af1705dde, 0xf1597835f0fd2953, 0xf0fc6126f0cdeeb3, 0xf02c42ddf02b0170, 0xeffc1a0eeeace85e, 0xee8e3f95ee77ea75, 0xee54c2eaee3d35a4, 0xee08aab6edf59f8a, 0xed80230eecccf30e, 0xec53f0afec176566, 0xeb5d91caeb274c48, 0xeb1eec61eb072344, 0xeb02f3ebeaed1782, 0xea833f5dea5bdc3f, 0xea04f2e5e9e683d8, 0xe9d355c8e9d087a9, 0xe9cc3ec2e916f953, 0xe8ed2a4be89edb97, 0xe887c52be87dce48, 0xe86c0d8ae866c524, 0xe850485ce82af3e5, 0xe80f09b9e7e7a762], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffc879e, 0xff8a1988ff61fc15, 0xfee80d29fede9e41, 0xfebea064fe815454, 0xfe1806b9fe0e0950, 0xfd6a065ffd191826, 0xfd04f0adfc7bb271, 0xfb5c9f93fb33858d, 0xfb1c89fdfa9bd85e, 0xf916e644f90c7796, 0xf8ba95bdf8703de7, 0xf85121def8429dfb, 0xf8141b7df7f76c65, 0xf7d8220ff7d7aa94, 0xf76cddecf701a5b2, 0xf6b15bc7f68c7e2d, 0xf5e87862f5e045af, 0xf5c353b7f5a0f49a]]
def HTl7 : List ℕ := [fw [0xdbfcd760d12d628, 0xd08f5270cc9452c, 0xc90f28e0c43ed93, 0xb920c210b88267a, 0xb4e036a0b3a3ba2, 0xad734470aa12345, 0xa91ed8e0a7a3188, 0x9e242d709ba9b42, 0x9ba241b09799c67, 0x92b9ba8090bd028, 0x8f02c1908d9f600, 0x85ad27f08364681, 0x81bde5f07e54bf1, 0x75cc408074850f7, 0x712bbb60703bda3, 0x6f265ae06cec2c9, 0x6c732e306bde124, 0x65532390619db6d, 0x61775890602ad98, 0x600a0d305f9c752, 0x5c9b95205a98a4e, 0x58123500574a550, 0x4f327be04ee7c86, 0x4c8eb790465a060, 0x41c49ca040a1a40, 0x3f5f53f03be86ab, 0x3b4bd440376f6a4, 0x36e55e603434dd0, 0x325b2ec02f4c4fc, 0x2cb6ebb02911f09, 0x8429b4005de6ef, 0x36fd5a00004d5f], fw [0x1cfab8731ce533e1, 0x1cc3352c1cb3b645, 0x1c1f08841c0ac8c2, 0x1c09195c1b90a9c0, 0x1b3849171ab760bc, 0x1a9118721a12d2e3, 0x1a0f4ef61a08c142, 0x1912610818cb5f81, 0x18b48e3e189aa370, 0x18980656183228d4, 0x18176fd217b8f5c8, 0x17a102b5179e4f7f, 0x17974639178c6407, 0x15f399b115d628e2, 0x15b6bd2314be9712, 0x14a1e87614451420, 0x1421e9bd13fde2af, 0x13d6db6613cf8623, 0x13b4a6b4135008a0, 0x1346333613209ea4, 0x12d3aa8112c40ae3, 0x12beaae0129b3861, 0x129218d512780ef8, 0x1224647c11ea1ed9, 0x11cf6b5e11c765f2, 0x113250121104181c, 0x10c3aa4c101ccd7c, 0x1002cc8b0fdd87d0, 0xf7a28740f629e18, 0xef44fdc0ee4d0f5, 0xecb91cc0ec28773, 0xdfa23790df96dd4], fw [0x2d5ef9ec2d534c82, 0x2d4e599d2d18c9e9, 0x2cb6a7142cad294d, 0x2ca2471b2c8a8338, 0x2c7550bd2c649c69, 0x2c38ba9e2c2df45b, 0x2c1df1d72bfa197d, 0x2b9d04412b6bb894, 0x2b282ed62acb6c0e, 0x2a6aba962a0b2887, 0x2985355428fbbe79, 0x28c564a72875260c, 0x28471bc4282c399c, 0x27054f4326e451f2, 0x26a09e8c266891cf, 0x262f97e6259c7381, 0x2595d79e24ff4aa7, 0x247604c223db3d07, 0x232ae24122f1bf0b, 0x229e14c6224df482, 0x22128a5222069c9e, 0x21ddc05a21ccc7ff, 0x2144d1d921061ddc, 0x20aec77e20a10532, 0x209e098e209b46b5, 0x205d0f53202187af, 0x1fed175b1fe50916, 0x1fb904291f927a9b, 0x1f90149c1e73ca2f, 0x1e3aef681db77b5d, 0x1db72f5a1dac6d57, 0x1d95295b1d6c5839], fw [0x3a7c0e9d3a712c6b, 0x3a4a43b23a3078fb, 0x3a28b9fa3a253d37, 0x3a0678d239b905b2, 0x398c23be3982c68b, 0x392ee39e390a563e, 0x38fd9b5538d2f432, 0x38c12dd038564385, 0x3807a21f37a5d7b9, 0x37286d66371d08b7, 0x37174ac136ac9ae8, 0x36a2b6df36633865, 0x365ced3c35d69d74, 0x354cc731354487f9, 0x349b4a3d34416519, 0x336115f433559703, 0x3336a20633326800, 0x33026894330177a5, 0x32c2506b31c4f96e, 0x31bf948831a1fc91, 0x3166ced431184ddf, 0x30fc259e30a68cd4, 0x30850bfa306f7170, 0x303af66f30379a3e, 0x300213852fcd43d0, 0x2faa8ae92f9350b4, 0x2f76bf542f469e01, 0x2eb375eb2e9e470e, 0x2e879c922e7c59ab, 0x2e6ceede2dfad648, 0x2de25abd2dde3ea3, 0x2dbbfcab2dade96a], fw [0x49f632ab49c44f73, 0x49b62aee49ac087d, 0x4930ab5b48e12b6d, 0x486db0cb484e4dc9, 0x4765ce6b474d8dac, 0x4742ab7a470b8603, 0x46e6710c4689c83a, 0x45da008445d6876f, 0x45cf1a6445ccb205, 0x45ca154f457824a1, 0x4554fb3844f752b6, 0x44baa50f446f51a1, 0x4468627544573d18, 0x43e8ec3e43bdbd28, 0x43bb392043abe703, 0x436fabb3436515e0, 0x432a643842ebc64d, 0x42558e77423f8a58, 0x411c874e4118109f, 0x40b2e755409135bb, 0x4061ae094036cd9d, 0x3fb5d5c23f7d3941, 0x3f1067693f09125d, 0x3ebf28f03e757224, 0x3d9c29203cc5f78f, 0x3cab84703c82a714, 0x3c76c1cc3c5d4317, 0x3c463ed03bb4e014, 0x3b7cceba3b75afbb, 0x3b3e6ded3b0821d1, 0x3ae0acb13ab13d50, 0x3a8d7bba3a814016], fw [0x59bc8417598534b5, 0x598342f859716f68, 0x590ff31358933353, 0x589138c0587e9033, 0x5834285258318f95, 0x57f3941456db9040, 0x56a0112a55b01385, 0x55ac7c3b553a28fb, 0x5488423d53dc8031, 0x5391b23f537df172, 0x5360f9c152fe73ef, 0x52bf769552a8067e, 0x526a7fb951c8d1c5, 0x51988a28515f6e1d, 0x512d478050e7f6a2, 0x50dd579a50ccf236, 0x5072159b5055ea86, 0x4fd33a9c4fae3f66, 0x4f92deb44f3758d3, 0x4f1c5be64f1483cb, 0x4eeb512d4ec2931d, 0x4e81cca54e742e48, 0x4e137e694e0bb9de, 0x4df0c5824dafc243, 0x4d806be94d62b4ca, 0x4d57ac1f4ce11580, 0x4c1aac884bc259a8, 0x4bbd81914b89f8d4, 0x4b8856b34b46f133, 0x4acd40d14a813879, 0x4a6da82f4a62aa45, 0x4a5c3aa249faa7f1], fw [0x67566a6a67541a05, 0x674fd15e672ed5ac, 0x67104715670a1bc0, 0x66e1895166af7d7d, 0x65ac90106584a8cb, 0x656f91116516d3d1, 0x65030ea464a9513f, 0x64118b7063cd8d28, 0x63a35d286395cce5, 0x63892a016362c17e, 0x631b5bc7630fa915, 0x630bacae62bbdde4, 0x62ac511a61f4d8bb, 0x61e8829d618b785a, 0x617b334e6174b5d0, 0x613ec38160a13d08, 0x5fe01aaa5fce4351, 0x5fbdca2b5f97d7a1, 0x5f91e8195f709807, 0x5f676f785f62d3c9, 0x5f3ab7b45f2274b2, 0x5f1848745f12425d, 0x5f097def5ede6374, 0x5e79f0815defd34b, 0x5d2bd6aa5ceb4136, 0x5cc85fee5c8616fc, 0x5c71a07b5c622194, 0x5c48e26b5b534bb4, 0x5b5097f25b0d9f24, 0x5ae4fd785ac8bbcb, 0x5a670ba65a32ca3f, 0x5a1c702259c13e32], fw [0x7a1f97ba7a1a317d, 0x79b244057984d98e, 0x790f0dff78dad8cd, 0x78ac06a478674add, 0x784869d1783db5ca, 0x776c19307765c8a9, 0x7747ea94773ba120, 0x772135ad76b4d676, 0x76a18cb07657d3b7, 0x754de96a75024b61, 0x74a2404874867b1b, 0x74685ef274259914, 0x742483de73dc1c73, 0x738fd395736fa26c, 0x7360d5f77330c9fe, 0x72ec2a6672c34ee3, 0x726268f870b7b2fd, 0x708d572c7009d150, 0x6f22b2586ecf1747, 0x6e99260c6e1b5a2d, 0x6d89cb626d887638, 0x6d6a67fa6d0d653b, 0x6cf8f0866cdf6dbe, 0x6c38ee876c24610e, 0x6bb5f43e6b528033, 0x6b4c19ca6af93d27, 0x6ae737d26ac5a1ca, 0x6a70b80869e158a1, 0x69bcc045697a5224, 0x69696ef66942a952, 0x68b3e2c868b1ddf4, 0x6858e91b67c45efd], fw [0x8876c63188545975, 0x87a631ff876e4bef, 0x87631a8986de699c, 0x86b9d27586aa9809, 0x869502eb8656589d, 0x860e5d1c85b166e7, 0x8584f2be857f0709, 0x852b534a84e72b75, 0x84b3bc8784a5be05, 0x848f21098475a885, 0x8438956c843630ef, 0x83fa5d1f8374e868, 0x836a063682fbd7b3, 0x8255606b823df0c5, 0x81fe4ece81f67520, 0x819b23a18199b418, 0x8160a415815eb8e5, 0x812cf92680fa82f8, 0x80d8963c80aa51d9, 0x80712a1b803fa10a, 0x800c50c67fe264d9, 0x7fcc071d7f869b1c, 0x7f00fdb27eebb546, 0x7e9f45e87e23dd73, 0x7dd3a90a7db35c66, 0x7d4a946f7d33dee3, 0x7cda42117cc3eea0, 0x7ca10a687c88250c, 0x7c15c6b07c0fade2, 0x7bf76c657b2b3a09, 0x7b241b0a7ac0435b, 0x7a8574257a2a79ec], fw [0x9a26ff7b99fd0e89, 0x993313d59910da52, 0x982f232597e449ac, 0x97dffae4977aa670, 0x975c8e1c9748caf5, 0x9729ea0a9728c9bc, 0x970c58349697d0c4, 0x964b93fc957668ed, 0x952750159525d884, 0x949dabc2947f0280, 0x93e77bca93cf1512, 0x9399e47993436d1b, 0x931ba1e59248d962, 0x92077abc91ff60f2, 0x912590f690f3e5f8, 0x900132418fea3bfb, 0x8fbe8af88f26df7a, 0x8ecf613a8e5c36a1, 0x8e3037f48e156d3c, 0x8e0a7fba8df02c81, 0x8dd80c848dc1e9b8, 0x8d9f30d18d56a710, 0x8d55806c8d5398de, 0x8ce2118b8c81fc44, 0x8c3668918b2bfa58, 0x8ae616408abf6d4f, 0x8abdcccf8aa92761, 0x8a92e4148a8620a4, 0x8a59ab9689e49aed, 0x89d1bf6a89c651b5, 0x898a0f868933d23f, 0x88ab318888aaa3ab], fw [0xa84c3d37a7f3fd3d, 0xa7cbf3d9a78dd80f, 0xa72260a3a70ef4d3, 0xa7028554a6e668af, 0xa646c248a62566cf, 0xa5e9c8a6a5e5d611, 0xa5e41b01a5d8a679, 0xa53f5538a5171555, 0xa5001f0fa4e8cb2b, 0xa4db3d84a485d249, 0xa3be5882a3901a2f, 0xa3875c7ea37219b5, 0xa3337b50a2f2f718, 0xa2edef98a2e19346, 0xa24ba528a23c374f, 0xa12cf4bca12b52f3, 0xa12a6960a0bafa8d, 0xa0786ed8a0251ed9, 0x9feb732f9f50e6c9, 0x9f15dac79efa7e01, 0x9ef476469ed8f9cb, 0x9e9f1ce69e7eb6c8, 0x9e0f6d999dfc4096, 0x9dc1149c9d682311, 0x9cda41f99c99ac85, 0x9c6fd4179c644a76, 0x9c58a44d9bf56d1c, 0x9b90cf089b86f99e, 0x9b7d8a5d9b261b6f, 0x9b227e2e9adbfec9, 0x9ab3a1899aabc65b, 0x9a52e8119a50e194], fw [0xb8cc23afb87bbcd7, 0xb86178fbb803d2ac, 0xb78cdf10b7168b88, 0xb712ab8cb7128632, 0xb6cfa0fcb6b165d5, 0xb67eacddb6413607, 0xb5cd537fb59412ea, 0xb549df48b53a54f5, 0xb5227d9eb4fd2077, 0xb4f76d7cb4f1908e, 0xb4a562d1b49d72e8, 0xb462eeaeb43d9055, 0xb30a67f0b2e5faa5, 0xb2cf045fb2a3bcfe, 0xb27d7425b1dde124, 0xb16e8761b140ff05, 0xb0bcd4e8b04cf3d0, 0xb03bfe83b02b7728, 0xafce5a75afcb2789, 0xaf65114caefe57ac, 0xae4b3008ae2db1fe, 0xae26bd66ae183b4d, 0xadbcaf06ad712181, 0xad2c7f9cacdd5fad, 0xacc96351acbd9933, 0xac81bbe5ac5bb413, 0xabe6441aabc5f555, 0xab8ff9ecab5a20a7, 0xaafb862caadedb2e, 0xa9f86c0ba9b22779, 0xa9724aeca8afc78d, 0xa8624e17a8604943], fw [0xc5d2b7fcc5bd2a82, 0xc56f4a0ec551bd6c, 0xc5415a3cc5239abb, 0xc4f69860c4bdf51d, 0xc4880c6ec4521aba, 0xc4101b57c3e49c3e, 0xc3502becc3389c85, 0xc29c2a0dc27db359, 0xc22a2d02c21b7435, 0xc203cbbac1f92787, 0xc1c088ebc1a506d8, 0xc10d2434c097ae89, 0xc00ae10ebfb779b4, 0xbfa0836ebf551e73, 0xbf5071bbbf3d6cb1, 0xbf253743be5c6935, 0xbe35039cbe1e9cfe, 0xbe127e14be0ae3d3, 0xbd9ab90fbd8e53f7, 0xbd8721efbd19e8e5, 0xbd133a3dbcdc10a5, 0xbc6e4d72bc1676ab, 0xbbfc4bc3bbf5a2b6, 0xbbe14d29bba7bbb0, 0xbb9c2331bb6b2096, 0xbb5ca55cbb1c63d2, 0xbaf09245bab840d7, 0xbaa1924aba76c2fd, 0xba5a0fafba175abb, 0xb9f67caeb99ae260, 0xb949e23fb93344dd, 0xb8e0b588b8dfbe86], fw [0xd3ce5e39d3a2012c, 0xd37d8061d37845f4, 0xd3699aacd311d4a9, 0xd3103f8cd2df9ca9, 0xd2bf2b80d2a4370b, 0xd29927ded22dd309, 0xd21bf1d3d206bd86, 0xd1b5e60bd1a47bba, 0xd14d3340d0e19a66, 0xd0cde23cd09b894c, 0xcfd058b1cf7bf56b, 0xcf6ccfe4ced39b1c, 0xce9caabace6fa678, 0xcde5b3e6cdb8eb09, 0xcd03ebbbcce38b9c, 0xccc34490ccbf205a, 0xcc0eebc0cbe5297b, 0xcb4e3a36caf7b0e7, 0xcadc62e2ca859631, 0xca5792b0ca4e23d8, 0xca29b94cc9cb3113, 0xc9802ab9c974bd04, 0xc966e5c5c92e41ec, 0xc92b8aacc909c912, 0xc8c721c5c85fc821, 0xc83c40cbc8370711, 0xc802c4c4c7f47f15, 0xc7c6dc5dc7a5c205, 0xc777f4cfc70f75d0, 0xc6e9f8b3c6e5278b, 0xc67727d9c6683dc4, 0xc656796ac5e1f254], fw [0xe3759dafe360580f, 0xe349bb5fe3098233, 0xe2e4f0e9e2bbf945, 0xe1f96eb0e123c3b1, 0xe098f284e070b298, 0xdfe1be9bdfac56a0, 0xdf9b7945df72447b, 0xdf219f0edf1c56a8, 0xdee74bc5dea2e195, 0xde9c1bd5de7cc8d9, 0xde187686ddf96270, 0xdded42a3ddc0ad05, 0xdda33dd3dd254bfd, 0xdca4da53dca1ce68, 0xdc9adf61dc8dd7e3, 0xdbd6bad2db8cc6bb, 0xdb74efeadb3f3a57, 0xdb005487daf7d568, 0xdad0e97dda6ea080, 0xda2e2321d9ff4ce3, 0xd9eba4e9d9bd5d1b, 0xd9bd3fdbd9570f8a, 0xd92aa110d9146127, 0xd7dd8e74d7cccf32, 0xd7a6e9edd792097f, 0xd72ccf82d7035985, 0xd69cb022d64eaf63, 0xd64e5a37d5fd09bb, 0xd5daaedbd5ad919d, 0xd5182805d4aef3f4, 0xd458cf57d4179646, 0xd3e25dcdd3d05381], fw [0xf5c23d1cf59839c7, 0xf4cad0a8f4c239b4, 0xf4a0b6a3f488d3b7, 0xf4603944f428f265, 0xf3b2aaa0f3602574, 0xf2cc6aa6f29465f4, 0xf27d6faef1d9a581, 0xf1b86380f1aa9a37, 0xf0ef6a54f0eabdba, 0xf0c4cda4f06b4037, 0xf04df5fcf032ffd4, 0xeffc1f95efc85400, 0xefb4bd77ef88851a, 0xef48a6ebef29b059, 0xeed94fd7eddee1e3, 0xedc2b6ceeda26f78, 0xecc184f4eca7ec93, 0xec8bcafcec7f8907, 0xec77cea0ec4bae29, 0xeb3e653beaed1782, 0xeaba869dea96d551, 0xea5cbd33e9cc3ec2, 0xe9c3df17e9b98a71, 0xe944e07ce93c9800, 0xe937cba5e8c6bab8, 0xe89ada05e80f09b9, 0xe7ed5011e7838037, 0xe77a5f28e6c907e6, 0xe6c319c0e5e3c550, 0xe489a8d3e433afbe, 0xe41b57f9e40a926e, 0xe3e97e30e37c76ed], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff7786a8, 0xff61fc15ff1be333, 0xfef6ba32feebd800, 0xfee7ff96fe89e28f, 0xfdb94f22fd7e3a6e, 0xfcd43bc0fcd030a9, 0xfcb83f17fc99d30f, 0xfbded470fbc7de2a, 0xfba412bafba40e05, 0xfb6dd6f0fb678f5a, 0xfa9e8d66fa96c140, 0xfa87de29fa76d1e3, 0xfa3bdda4fa39d8d0, 0xf9de6cc3f9ceeddc, 0xf9b5aeb3f9518795, 0xf91d2d38f8f81cd6, 0xf8a19459f86002ad, 0xf845f8d0f82ea9ac, 0xf81e55c5f7fad3fd, 0xf7ceea3df7cd353c, 0xf7ba83c8f72e3c42, 0xf72e0a7af7123633, 0xf62e07d5f62d182c]]
def HTl8 : List ℕ := [fw [0xf27d6faef0ef6a54, 0xf06b4037ec77cea0, 0xeb3e653be77a5f28, 0xe489a8d3dea2e195, 0xdb3f3a57dad0e97d, 0xd9ff4ce3d1b5e60b, 0xcdb8eb09cd03ebbb, 0xca5792b0c974bd04, 0xc802c4c4c203cbba, 0xc10d2434b93344dd, 0xa8624e17a7028554, 0x9f15dac79c99ac85, 0x9b90cf0897dffae4, 0x8e3037f48dc1e9b8, 0x8584f2be84a5be05, 0x803fa10a7e23dd73, 0x7d4a946f7b2b3a09, 0x7a2a79ec7a1f97ba, 0x78ac06a46e1b5a2d, 0x6d6a67fa6d0d653b, 0x617b334e5f676f78, 0x5c71a07b5c622194, 0x59c13e32537df172, 0x52fe73ef5072159b, 0x457824a1423f8a58, 0x3a253d37336115f4, 0x3166ced42f76bf54, 0x2d18c9e92bfa197d, 0x2a0b28872875260c, 0x232ae24112beaae0, 0x9799c6708d9f600, 0x581235003be86ab], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffeebd800, 0xfdb94f22fba40e05, 0xf62d182cf29465f4]]
def NB : ℕ → ℕ
  | 3 => 1
  | 4 => 1
  | 5 => 4
  | 6 => 19
  | 7 => 17
  | 8 => 2
  | _ => 0
def HB : ℕ → ℕ
  | 3 => 0x3d47cdf7
  | 4 => 0x4a4dde4
  | 5 => fw [0xf3b190f7a2b080ac, 0x4e02992200d03c25]
  | 6 => fw [0xf5a0f49a, 0xe7e7a762db481403, 0xcfb4648bc387c6a0, 0xb5cdeaaba8026b67, 0x99cfd8d18d56a710, 0x7eb290c272250785, 0x621d4d405147518e, 0x46e05aaa38b07ef9, 0x28ae934117b4135a, 0xb433a4c007374e3]
  | 7 => fw [0xf62d182c, 0xe37c76edd3d05381, 0xc5e1f254b8dfbe86, 0xa86049439a50e194, 0x88aaa3ab7a2a79ec, 0x67c45efd59c13e32, 0x49faa7f13a814016, 0x2dade96a1d6c5839, 0xdf96dd400004d5f]
  | 8 => 0xf29465f403be86ab
  | _ => 0
def HT (s b : ℕ) : ℕ :=
  match s with
  | 3 => HTl3.getD b 0
  | 4 => HTl4.getD b 0
  | 5 => HTl5.getD b 0
  | 6 => HTl6.getD b 0
  | 7 => HTl7.getD b 0
  | 8 => HTl8.getD b 0
  | _ => 0
def PTl3 : List ℕ := [fw [0x4230002, 0x52410026331000f3, 0x300193030007301]]
def PTl4 : List ℕ := [fw [0x16252000425, 0x5430100063300, 0x6242000423200a, 0x824000b723000563, 0x3007e214001c312, 0xa7303003db0300, 0x6d23000002320017, 0x3230007220000b21, 0x4000221200502140, 0x1f2030079221001, 0xc302003624300652, 0x21002d224000c210, 0x13242004b30300, 0x3db10003e3200003, 0x3420037313005221, 0x4006423200832050, 0x35232008d221003, 0xdb13008920200412, 0x120086220000e302]]
def PTl5 : List ℕ := [fw [0xd0332027ea1400, 0x9c24101ea314009c, 0xa510311312002d21, 0x300b022501297020, 0x29e25002c4314007, 0x9214002721000a83, 0x6100a0204027ea53, 0xa6351008d21502, 0x58224002f3510023, 0x321047e25200e620, 0x602a621302992230, 0x9ca41020b24200b, 0x4310001321400792, 0x16027ea230278213, 0x9ca54003420203, 0xcf320015421301d3, 0x24003cd320003420, 0x3009c0000129b130, 0x1efa53028631202b, 0x722103aa32002493, 0x41029b232028f232, 0x352212004724100, 0x66223019225201a7, 0x22400de251020f30, 0x300c1a50027eb040, 0x1efa1300af224043, 0xeb03015b234012b3, 0x2101b2205001d320], fw [0x21325300c1a4101, 0x29b0300ec360000c, 0x2120125315008c30, 0x2008932104682050, 0xc1a21032133001c, 0xd3510129a4100b52, 0x401c824201ec232, 0x73205003421300, 0xc171303cb2340288, 0x23201d0214008923, 0x2733000372300, 0x3d02500026302018, 0xd35101aa22401b32, 0x15015b351016e252, 0x235313016225201, 0x5325101bc2300150, 0x2520129b02004b31, 0x2018222503442410, 0x9e203012b331013, 0x9232004b302043ea, 0x42032523400c1624, 0x27321005e30200, 0x13216043130300fd, 0x25200e935100f324, 0x1041b33001233500, 0xa223000cb34100d, 0x252016124101e53, 0x303cd34002e0351], fw [0x1ef702018d23201, 0x5f34102b9303004e, 0x25201efa40039b25, 0x26304009cb030, 0xc2020143232034, 0x335201a523200c72, 0x250026231027eb03, 0xc213003421201, 0x9c301000c203009d, 0x2130224240009ca5, 0x3009cb0101a72050, 0x3a824003c0232009, 0x3202032d20500d63, 0x12006f2140003301, 0x12c213018620501, 0x5f36101efb2300c9, 0x232012b20302c623, 0x2002732001492120, 0x4b2140042213012, 0x93020053260029e2, 0x43009ca2302ca214, 0x22623202bc21502, 0xb2250008521300ce, 0x3120047342009c74, 0x2a32100f82130, 0x35300bf320012, 0x9b2300c731300a83, 0x140026253001d243], fw [0x25820603933600, 0x42120501b1232027, 0x82030166340008c2, 0x31010425100fb241]]
def PTl6 : List ℕ := [fw [0x44225035121300, 0x33000003000000cd, 0x23103e1340026b20, 0x6002b00002adb240, 0x2ab204036c330001, 0x1b5100ef22003e02, 0x5009124000fd646, 0x2ad702006033001, 0x32a2401c5a63001e, 0x3dc350012832, 0x1000da1200936140, 0xf36450337212017, 0xd350026a35001073, 0x3000140000044226, 0x382340001100000, 0xf3a620167a60002d, 0x2310057a60000721, 0x3852040122a140, 0xd0000161204035, 0x83300250224000a0, 0x2b42040050343, 0x27db03004e33202, 0xfa2050052b410050, 0x320024520301b220, 0x4026c35000e63120, 0x14e31202e3204027, 0x6206009724203062, 0x701d02600151a63], fw [0x68000000334302, 0x4020401e23400266, 0x205003fa6200a9a0, 0x6008a31202622050, 0x39136000ed24000d, 0xc2140064000005f2, 0x1203452070264212, 0x294207002922101, 0xd934003343040033, 0xa640132635009634, 0xd321402502210, 0x7c2250057000016, 0x7a54005300000520, 0x1d6240002ba63, 0x37d340012663501, 0x634000ae203008e, 0x20501bd204012263, 0x5004424301073120, 0x1c0321023920401d, 0xf221033f312002a2, 0x40014a2300b1303, 0x24ca60011b64104, 0x2ba6000fda050030, 0xa50003f0000010a2, 0x4039137001516200, 0x2f330024b30400b, 0x832500a73400238a, 0x210373360025a330], fw [0x23215009c20500, 0x4130200b4304010e, 0x2120132a21027620, 0x5031b37002742040, 0x31b305009371200a, 0xb2250012213014a2, 0x21000e2030080206, 0x145232024234000, 0x7e2400067205012a, 0x25202a9207015e35, 0x39076001b92240, 0x390b04000c204021, 0xf203013d34000283, 0x21002323200f7313, 0x1a0a640068a6400, 0x8d000011b2500248, 0x3300093702016763, 0x1038321201d22140, 0x3043400106350007, 0xc21300b834303062, 0x5027831201c5a23, 0xf4214017e32100, 0x5f206015364502b2, 0x340010632101c371, 0x201d935001ce2040, 0x178206042ba50006, 0xc0000111205027a3, 0x400042a6302a9204], fw [0x234204031437002, 0x62600205203003b, 0x23100ee00000cd25, 0x1eca6000382430, 0x1332050037241034, 0x220501fd25000342, 0x5102e7205005f215, 0x1eca53039220400, 0x732100011a610373, 0x34001e0a53027b35, 0x26c340038d2040, 0x1ee313026b212004, 0xd32000d2217001c2, 0x41002ba130318205, 0x4a212001325200, 0xe734000eeb520344, 0x370006460503c631, 0x2034430500492150, 0x1e60402a9205035, 0xf30301a0635015d2, 0x3000a9a05014d260, 0x26420400a660404, 0xa3400255a530346, 0xb1301b520601a620, 0x501c5a5400282160, 0x1be32101bd203014, 0xc205019820500a90, 0x12f30200cd212], fw [0x21b36000d431200, 0x2a260010920500b4, 0x350001eb41009d21, 0x50076240037d3500, 0x231a53008e203002, 0xd301016f20600352, 0x200070252019d340, 0x6e25103d8a6000, 0x4a20200fda240068, 0x742031e203006824, 0x100f3a6401a0a120, 0x1ec624004d25200a, 0x9a030052a6103552, 0x30068a610013301, 0x6523100eea6202, 0x9420400503620201, 0x205031b304011300, 0xeb20400802250, 0x6a321012f702033, 0x43500181221024ca, 0x6103922030390b03, 0x1cb203007721400, 0xdaa24028f213006d, 0x3210077202007023, 0x101fa330012b6200, 0xba226006a216002, 0x9252006620503e32, 0x7013b3120025204], fw [0x203340006221002, 0x2d330008a252037c, 0x30502a4330034a20, 0x3001921300b73030, 0x512720342204009, 0xd232019720500c32, 0x1603452050074312, 0x5f205011f30600, 0x8d613012ba620026, 0x33003e3205003d22, 0xc421200502320, 0x4e2210113a60012, 0x6a1301ef20302632, 0x6002556200169b03, 0x1267500122a2301, 0x83305001a221008d, 0x742008f243024ca5, 0x30169b51029a3040, 0x11ba64002a221005, 0x2a400033b5100263, 0x50016e205011b650, 0x10b350010022103, 0x44304024524001b4, 0x221011f3040113a6, 0x300ae21200013400, 0x2520500d2216038, 0x5206009f21401732, 0x501c23020222702], fw [0x177a61013721001, 0x7820501697140040, 0x3400309204020335, 0x124210037f2400, 0x7215027420700d, 0x221402412210132b, 0x300ff2240047204, 0x1cf2060169a6100, 0xa332101302250167, 0xa2302ae232010421, 0x40068702008db040, 0x1dd212000721600c, 0xe24200b831202546, 0x4500f124303b1640, 0x315a6200c924101, 0x13a5000c52430023, 0x3120320205007a21, 0x8020502b23300, 0x153a340151a6400a, 0x6b41021d2500030b, 0x51027134000da640, 0x6d34002e820300, 0xf3b0201ad3500136, 0x2260192321005124, 0x3009224000fda210, 0x6cb03002330200d, 0x4320011ba41029c2, 0x7002832140046212], fw [0x3a343011833003, 0xa720400743300358, 0x3400011a520315a1, 0x20011b13002bb040, 0x2082210053a50015, 0x212000aa2102392, 0x2102062500057a61, 0x53304011a21203, 0x1560402f0214015e, 0x34001c3702004d30, 0x60361204024d3140, 0x9024301fc20603b, 0xd2130107362015a2, 0x1000373010136225, 0x2e434000b823201, 0x6822403143500282, 0x6420373370038320, 0x4013121501dc2400, 0x20306012320701b, 0x5204001172301c46, 0x31008232100a6625, 0x30a400068a5000, 0xf3740007a32102d2, 0x21400f2251040235, 0x21522500072170, 0xc832101bb350003, 0xc21000b034000be3, 0x1200ec2410314340], fw [0x1f320401bb33000, 0x79342010a2320011, 0xa420077206037430, 0x402fea6003652040, 0x280205012ba40031, 0x5a530052a5201b52, 0x7016273000be303, 0x77212022a36002, 0x12070068b230269, 0x32101fe21700db34, 0x3000923200f93500, 0x10a26100a7330015, 0x3740031022101517, 0x4103832060331212, 0x32020702f530401, 0x9206000f3100053, 0xb04000e204010026, 0x20347302034c3300, 0x3f6240009c204005, 0x37020282a6104043, 0x200f363102c9204, 0x128250020622100, 0x55320034c3500030, 0xb2103b2340017820, 0x4041d20600123010, 0x3913500042b0102d, 0xe31301df20400e63, 0x3001583210382330], fw [0x337205006420502, 0xcf321032020400a4, 0x34302ec204007f34, 0x151b51014c2040, 0x52a4200e920601c, 0x34000d3215008e2, 0x202f6207017e240, 0x26322102bb20500, 0x7232023e2070150, 0x204035524001ba21, 0x2037c304000b2050, 0x3272300152204025, 0xf350007432003583, 0x5000f93300077205, 0x185b0202fe63103, 0x5836000b730201ae, 0x21202a0226017c22, 0x10028303008db230, 0x17b23202ef205001, 0xea01009871402463, 0x12001d305012f635, 0x3a720602ed63402, 0x63250003522400d4, 0x330029e204017d36, 0x6a22402603400, 0x17222100ca32100c, 0x8330013320402713, 0x50038520701c1230], fw [0x2d9231020624001, 0x52100321a0201d6, 0x241002520601be26, 0x29b3320346b410, 0x29a3050293232004, 0x323201c236202c4b, 0x400872140254a24, 0x1d9360026e20700, 0x3c23202af34000e9, 0x2050350a03040234, 0x11a600014a600, 0x4233200131205022, 0x273002c533001d93, 0x21013e2050298312, 0x2d02210282b0301, 0xe3232021f20400dc, 0x21700dd330018f20, 0x4034c34003272200, 0x3ee2250064a6001b, 0x5205020120601a22, 0x401fe21600a9a02, 0xd321702c232102, 0x2822602972500023, 0x330015935002f620, 0x5029325103e32040, 0x24c6040006102014, 0xc2060358370004e3, 0x1024ca010107302], fw [0x33a23024b36001, 0x22a60007833000ea, 0x3300030a53001922, 0x4020120400cc2140, 0x1fe215009a221030, 0x6204038a22102b12, 0x4022822500b7312, 0xc1225017d32102, 0x5d22500c02140024, 0x313001ea530282a6, 0x402e535003122050, 0x2b42070162614016, 0xf203006a3300010a, 0x1303d63140126760, 0x217216017322102, 0x16204000aa23031a, 0x330023e20603e027, 0x1e6251000f3210, 0x1fc2050209215002, 0xc20400cc210022a3, 0x700274205016e204, 0x27b304005b21000, 0x1610000052020397, 0x3400098a21018571, 0x2034520402f26140, 0x317250007023001c, 0x3b0202f422603102, 0x400255a01014f203], fw [0x14c207014a20501, 0x4165100672210066, 0x23002f6204031a32, 0x103202060068a530, 0xbb2100044212005, 0xc2250162b02023e2, 0x5036e2250319240, 0x1bf20601a822102, 0xc33050064a2302c4, 0xa6100f2250030620, 0x60151b1300902200, 0x3b235000f620600f, 0x5212034f2040053a, 0x130052a530104250, 0x10a60029e20600, 0x64a0500772070221, 0x251023d214037335, 0x262204021d2510, 0x3043210042a5100a, 0x6a600282a4203d53, 0x4200b83020236204, 0x215241026220601, 0x51640024422101c7, 0x352011a202007720, 0x401da22104113300, 0x21b3300032213000, 0x333202df32102b42, 0x600ad2030186204], fw [0x41e3200153b0201, 0x8225002fa204006b, 0x24000a3340026a32, 0x102fea6301537120, 0x42a6103e1350005, 0x121200ee6200098a, 0x5300f42320139215, 0x180321011ba5000, 0x28225016f2120093, 0xa5302eda63028c21, 0x3008da13021a2040, 0x11a500033a63004, 0xf202001b21200363, 0x100973400196221, 0x30a63016e20603, 0xb2070253352002b, 0xa62004d330033436, 0x1d304037b3320, 0x29c20502b420500d, 0xc2320005212001ea, 0x63004e3510245205, 0x276204011930302, 0x6b20400d130103d8, 0x624027721400d323, 0x202722210010a230, 0x1d2232000da62003, 0xb2210346a60016e2, 0x7000aa630270212], fw [0x2d230002520701, 0xdc22100daa1303be, 0xa600164204003fa4, 0x3027b37002463300, 0x15532002f321701c, 0x3b240036331000aa, 0x6003782320126730, 0x33a01006ca6201, 0x6d205037430501cb, 0x2050068a630030a4, 0x1006871201253320, 0x2ba54002ba12003, 0x64000e9207006a3, 0x20003b25002ba221, 0x4f21201a934302, 0x183210064a630149, 0x30500eea60005621, 0x20401204020e2320, 0x1fc204001ea21021, 0x92700151a6102ae2, 0x1502e82040032343, 0x316a230014a5100, 0x30240004a2040324, 0x2210033a21015221, 0x30011a430053a630, 0x52a630029260000, 0xda53000aa54012e2, 0x14006ca140343205], fw [0x31002c4a2101, 0x51b410190a13018f, 0x221014631300a9a0, 0x40197204031b3600, 0x1232050255b51039, 0x735001af24002142, 0x4002fea50006ca12, 0x28a621027420601, 0x23000ff23101f3, 0x205026c321010122, 0xfda1300336450, 0xfa3210390750008, 0xd213026930300612, 0x400162a51027b360, 0x64a14007f36001, 0x682310080221017d, 0x370012320403fd30, 0x40190a1402622070, 0x39220502b2350027, 0x5204022a304011f3, 0x500098a6300f7304, 0x93a630057a4200, 0x53a54008da63008d, 0x752028f204001463, 0x4000da140350a240, 0x186212026a34000e, 0x2a13012674000106, 0x4502a92060381215], fw [0xc20501c330203, 0x30224003d24300ae, 0x26200e2a23006ca6, 0x1000721402b33520, 0x30a61006c635030, 0x5241022333002762, 0x700686410012201, 0x7521400daa2302, 0xf620600bd2120013, 0x2600314360034436, 0x11710000c92400, 0x12a2120009210028, 0xd20400b1305004d3, 0x120033b040098a24, 0x53712011f37000, 0xba22002f32150093, 0xa14012134300eb20, 0x502a434000ab3050, 0x13a21403e4340013, 0xa232008a320002e2, 0x21021c20400b0330, 0x2e5330011ba2300, 0x8a330001b202000c, 0x2210334370026421, 0x3006931002673210, 0x342500385205004, 0x263401b221503913, 0x4012fb020087313], fw [0x27db02032423002, 0xbd303033b3020151, 0x3410068b03015220, 0x300e2a64005f2020, 0xe033200e920400a, 0x6a61011ba6301e43, 0x3000e7330024b370, 0x169a21004331302, 0x4b305012320600da, 0xa65004e314010224, 0x300bd30401ed2060, 0x3d2260169a5300f, 0x623400eea5001f82, 0x303466040075232, 0x162a5202a533001, 0x834001aa204008d, 0x64500fda23001220, 0x302ac20400f37500, 0x4c203008e21201d, 0x937003e320600831, 0x3452060099230, 0x49232025564001, 0xcb20401782070015, 0x32100bf33101bc20, 0x5031924102112050, 0xa6a53036f226005, 0x624303dc304027d7, 0x1300d72210118312], fw [0x1a62, 0x32017d3400089303, 0x2bb204036b20300, 0xe26050093b03022a, 0x3500137213003b23, 0x3733300132b410, 0x852400190a52008, 0xd71202c230302802, 0x401962040132a61, 0x35520502fb20503, 0x3c340035e2150243, 0x30300eea4303e925, 0x119305019f2320, 0x1ca312023920501c, 0x830400a9635001ea, 0x6000d22150177a53]]
def PTl7 : List ℕ := [fw [0x20321001010600, 0xa7400226300032, 0xb410013a73000fa5, 0x1aa63002a7210, 0x77300019a72001, 0x3b50003b2060018a, 0x73001e100002b713, 0x4a50000300000, 0x2570400367040023, 0x2210002000002a71, 0x50039e6500006040, 0x2c1000003b40000, 0xd6420025a5100391, 0x5003f704002aa70, 0x1a50001634000, 0x17605000b6050005, 0xb600039f030012a2, 0x30003a40000fa530, 0x271000001000001, 0x2203003a7050031b, 0x21002bb020035205, 0x1be200004b7000, 0x2c22100000000000, 0x70500232040042a0, 0x3000eb300035a050, 0x10a610020b60000, 0xea53000c63500187, 0x5003fa700003a30], fw [0x2100003060500, 0x15a420014a240018, 0x70300146040004a7, 0x30020a610044b700, 0x1b404003ba06001, 0x3a6100356040006a, 0x7000151060041705, 0x32604001d60600, 0x1be63001d2210022, 0xa700036617000a10, 0x27614001bf150, 0x1b4050005b40004, 0x4304000c100000a6, 0x210007b500022100, 0x31b600017a7300, 0x426060012a61001d, 0x6030011a53002360, 0x3003670300053210, 0x3a730004000000, 0xf624002ba51002bb, 0x30002a730016a73, 0x1b70001675000, 0x2aa71000eb600010, 0xa43000cb700000a0, 0x500177030021b600, 0xe6140015a61001, 0x4a730001a2300022, 0x4001bf200028a30], fw [0x18a15003d62600, 0x2a600009000003b, 0x603001da73001ca7, 0x200166450005a720, 0x11000017100001, 0x6a40000ea6000080, 0x1be240012100, 0x39e500038b6100, 0x3fb6000070000014, 0x6150013a70001832, 0x100060000007a700, 0x1b720000b604001, 0x3645001be500028b, 0x30000ea400030607, 0x1da05001810000, 0x1aa50003ab700005, 0x1bf14003d10, 0x2040022a610, 0xda400017a70001, 0x7a24002ba41000cb, 0x5000441000012645, 0x1aa730006b6200, 0x27a5100116240019, 0xa02002aa61001661, 0x91010018a230, 0x8101003db50000, 0x67040033a60001be, 0x23002b1010039f50], fw [0x1da15001ca0400, 0x3520700186460030, 0x604000d000001b50, 0x500077200038a500, 0x44b04000ea70003, 0x5a07001ba53001eb, 0x50000aa740017705, 0x23a73002530300, 0x1b51003e604000d, 0xb700030100000bb7, 0x9a620007a600, 0x13a71001b106000, 0x8a62003560300352, 0x4000c0000007a13, 0x32603001a60400, 0x421000035a040021, 0xa7300352060006a7, 0x20002603000b0000, 0x4a200012606000, 0x1a510035a06002fa, 0x30041703000eb40, 0x3f702001fa7200, 0x16b500012a21000a, 0x24e200028b5, 0x1761500306060, 0x5100001aa54000, 0x5b7000236060013b, 0x600019a64001ea23], fw [0x407030002b6000, 0x3f6040002a700022, 0xa300034a03001da7, 0x1e64500356210, 0x1d646001c635000, 0xea200041b7000022, 0x600004b600023a65, 0x1b6240023a0300, 0x31a70000f0000025, 0x3040022a54001e70, 0x3001be640032a600, 0x1ba600036a03001, 0x46210002703002f2, 0x3000da740042605, 0x3aa60001010100, 0x12605000e000003a, 0x305003ab400024e2, 0x40016a410015a300, 0x4b30003fa30000, 0xb100001630300211, 0x3a1000020a54, 0x1fa540001b3000, 0xca73001b4030028, 0xa500002a04002ab6, 0x2a1000016a710, 0x27e02001a621003, 0x8a70001da03000ba, 0x7300196350002b51], fw [0x10a620024e1400, 0x1be600031705001a, 0xa600010720003172, 0x1002c70400142040, 0x26a53000da30000, 0x3621001bf1200407, 0x5002c603000f604, 0x14b610014b7000, 0x7b6000120000015, 0xa600001b10001420, 0x5002364100342030, 0x226320024403000, 0x3b70002f605000a2, 0x21002ca700003a70, 0x100000020a6000, 0xf7040021b500009, 0x1040034604002450, 0x50039e6000151010, 0xfa720025a54000, 0x81050024a530021b, 0x700027740003cb70, 0xeb70002162400, 0x3ab05001db700000, 0x603002bf40002c60, 0x5000ea710013b400, 0x206320000a04001, 0xd605001f63000072, 0x120002221000ba70], fw [0x3b600027e6400, 0x28b70000a704001d, 0x100003ea500030a7, 0x10005a600014a710, 0x31703001bf65000, 0x7150026624003ba, 0x700041b400033a50, 0x2a703000db5000, 0x28a6000222300038, 0x603000ab600013a7, 0x40039f040007b200, 0x1bf50003e602000, 0x172100170000020b, 0x7000126210035221, 0x34a04000b62100, 0x28a20000d1000013, 0x100001bf10001600, 0x6b60002ab700, 0x2bf500003100001, 0xaa70003ea600024e, 0x30001b4020014221, 0x27f50002750100, 0x12a24000fb600015, 0x140000011a7, 0x200256200020b300, 0x40b700024624004, 0x26030018a70002a7, 0x50006b410013000], fw [0x602002fa0500, 0xdb210027f530026, 0x7200004a40001b00, 0xfb70000fa200, 0x1be61001bf61001, 0xaa720036706000da, 0x700027f020019a03, 0x7b700018a2400, 0x3ab600004320001a, 0x1000024406000b60, 0x3002a64100026600, 0x3b6050024402000, 0x4a700030a03003fa, 0x5000101040031321, 0x2bf600024f3000, 0x3db300024f40001b, 0xf640039f020024e6, 0x1a00000066030, 0x4b500001b20001, 0x80000003a600012a, 0x400296340002704, 0x24f62001bf6000, 0x2c6040030603003f, 0xb700017a71001bf2, 0x3001860600286350, 0x407040034204002, 0xa32100276340016a, 0x740014714001be62], fw [0xcb300027f6100, 0x2ca050020a73000e, 0xa5000217030027f6, 0x1d205001fa730, 0x25b620039e02003, 0x6705001fb6000207, 0x210030203001be14, 0x426040011b4000, 0x7a20001ea240024, 0xf140027e50000db3, 0x1da74001ca730, 0x137210027405003, 0x2a500036100001ba, 0x62000a6050004b10, 0x2b500002740300, 0x2f606000b705003b, 0x10000426070003b3, 0x2100000346060, 0x17b700000621002, 0x4f23001aa2100151, 0x40025b500011a40, 0x81030012a0300, 0x60100126030024, 0xe120001a300000a2, 0x1002bf02000ca500, 0x1bf430001b21001, 0x9604000ca400007b, 0x400024f15001cb60], fw [0x257240024e6400, 0x1a221001bf620027, 0xe60003fa60002600, 0x25a720000a700, 0x127070012704000, 0xb700024a12002bf, 0x620000100000fa70, 0x1bf30002bf6400, 0x14a70001be300018, 0xb700027e40001be5, 0x4000f7030024e500, 0x447060027f64002, 0x5b600024f430000b, 0x60001be12001b504, 0x28a70002b40500, 0x23a74001b503001f, 0xa300007a30002710, 0x20022a73001b4000, 0x12100016350002, 0xf2050016b410024e, 0x1600201000024f16, 0x21721000cb4000, 0x16740003d330002b, 0xe600027e63000572, 0x10004a6000261010, 0x3ca610027500002, 0x7f620021a72000ca, 0x60001bf130041b60], fw [0x6a50002be6500, 0x27e540026710002b, 0xf650044705001960, 0x50003a610002a610, 0x2c6060013b21002, 0x3b700028a730007a, 0x500025b700024e62, 0x24504000b60600, 0x27a63000db600017, 0xb60002a640002370, 0x500245030009a400, 0x3a210001a71002, 0x310000091030007b, 0x3000081040000a63, 0x7213003670700, 0x28b400024f50003d, 0x730002be50000360, 0x20001a410016b510, 0x2bf61003ea30001, 0xeb70003865000287, 0x400024f630012221, 0x16b60001c10000, 0x1ab60003cb50001b, 0xe15001d203001621, 0x23203000d7210, 0x1b1050027e65002, 0xb1020000a6000382, 0x500005b300027f65], fw [0x32a70004130300, 0x2bf5300016100018, 0x7060013b70001770, 0x4001d62100167030, 0x14b600027e14000, 0xa73002fa07001b6, 0x150038a40000aa60, 0x20b500006b7000, 0x3b203003eb300024, 0x100002be51000fb2, 0x2510000007040, 0x27e530027504000, 0xea30001ab70000da, 0x600024e650016101, 0x27e52002aa2400, 0x241050004a12002f, 0x6070020b21002570, 0x3001460300091020, 0x21b210024f12000, 0x66040023a040014a, 0x6000081020027f30, 0x16613003b60400, 0x47200001a40000e, 0xb20002bf130016b6, 0x1000060500236210, 0x1b100003f602002, 0xc205003b6060024e, 0x54001f2300029a73], fw [0x1a64000871000, 0x44703002be020004, 0xa72003e702003ba0, 0x3000a603003db600, 0x24f600000a25001, 0x3a60002be410016b, 0x3000cb60002ca71, 0x39500000262100, 0x410000321000013, 0xa400022a500005b2, 0x5a61001b5000, 0x25a62002b501000, 0x2b410023a700027e, 0x510013321000ab70, 0x1b40003eb6000, 0x2b50300271010025, 0xa70002be520001b5, 0x3fb50001a7040, 0x352030007330000, 0x1a700001b410027f, 0x63002ca03001bf40, 0x35a03002f60300, 0x1b6100346070018, 0xb21001eb51000fb5, 0x2360500261050, 0x2cb700002605002, 0xbe320024e40002c0, 0x346050031100], fw [0x3e704003161000, 0xda50002be400041, 0xb0300391000004a6, 0x400386400030a230, 0x16350002604002, 0x5a60002f1000028b, 0x2000197050010102, 0x2fa24000064100, 0xca610004a300028, 0xb600038240000a60, 0x4000ba21003ea700, 0x2b100003db70003, 0x30000029b30000aa, 0x63000eb50003cb60, 0x2be54002fa0600, 0x2ea730005a50002b, 0x1040009a51001960, 0x3003510000346030, 0x3a520016100001, 0x1b700004212003fb, 0x300002a24002f207, 0x25b72002132100, 0x356050007a400019, 0x7060041100001eb4, 0x187210007a720, 0x277300002b70003, 0x9e040040b600016b, 0x700017a600006a61], fw [0x22604003f33000, 0x35a240042203000f, 0xa610038a60000aa7, 0x3002fa040001a600, 0x3eb500004635000, 0xea620009a6100141, 0x2f2060003221, 0x24500001f70400, 0x3a500008a61003a, 0x7030039e03002c20, 0x300002210039f600, 0x4a100012607002, 0x8340000db400007a, 0x12003cb30000fa60, 0x16625000020100, 0x34a240001b310019, 0x6070012604002f60, 0x4001970700381000, 0x6a600040100001, 0x4a040035607003eb, 0x700016a70002a240, 0xd321000da6300, 0x5b500033a610003, 0x634002bf03003171, 0x400026350021b400, 0x1a310000703001, 0xea400031b7000341, 0x14a050035606], fw [0x39e32000662400, 0x14605000ea720012, 0x2040039f63002f20, 0x4003c100000ca240, 0x3cb400035a21002, 0xda6000105000018a, 0x71000ba640004b40, 0x95000012a7300, 0x39e640011a600005, 0x62400331040027f4, 0xaa210023a210, 0x257140024f20002, 0xbe0300127050010a, 0x51001be400001b60, 0x4b20000da7300, 0x16b400027e300011, 0xa300008a530029b6, 0x7320002ca210, 0x25b030007a64000, 0x1321002c62100091, 0x600236040002a21, 0x5a300006a5300, 0x8106000b2210038, 0xa740000205001fa6, 0xf60300061000, 0x1a610019203001, 0x6a620036a24001eb, 0x600001b710005a53], fw [0x39e540027, 0xb020043730001da2, 0x1001ca600017a630, 0xb6350037104001, 0x87040016a630014a, 0x210031704000a645, 0x31a71003950400, 0x447040019703002a, 0xb210028a40003f73, 0x20b4000137030, 0xda510009623003, 0x95030015a510014a, 0x630039e62002ab40, 0x8624000aa7000, 0x5b210025a610025, 0xb040005a40001a60, 0x300011010022a600, 0x1d604003db40000, 0x76350013a2300136, 0x30022b70001c605]]
def PTl8 : List ℕ := [fw [0x503000050200, 0xe500000e200000, 0xf520000e530000a6, 0x10000f3200000000, 0xe650000f65000, 0xf6300001000000f, 0x120000e610000f60, 0xf64000040500, 0x4010000f510000, 0x6130000e63000040, 0x200005040000a420, 0x1060000e13000, 0xa600000f530000f, 0x300000e120000e30, 0x4030000e6200, 0xf5400004040000, 0xa500000f13000040, 0x60000e640000e410, 0xe420000101000, 0xf410000e520000f, 0x6200004000000103, 0x500000050100, 0xe320000e400000, 0xf500000f42000010, 0x2000010500005060, 0xf100000e10000, 0x5050000f200000f, 0x400000e600000f43], fw [0xe5400001040000f, 0x610000e430000e51]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 3 => PTl3.getD b 0
  | 4 => PTl4.getD b 0
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | 7 => PTl7.getD b 0
  | 8 => PTl8.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 112 (Sgen 112 9 xsT PT) NN (idxGen NB HB HT) id poolT s
theorem z_0 : span (Z 0) 0 0 = true := rfl
theorem z_1 : span (Z 1) 0 0 = true := rfl
theorem z_2 : span (Z 2) 0 0 = true := rfl
set_option maxRecDepth 1000000 in
theorem h_3_0_6 : span (Z 3) 6 0 = true := by decide +kernel
theorem z_3 : span (Z 3) 6 0 = true := h_3_0_6
set_option maxRecDepth 1000000 in
theorem h_4_0_12 : span (Z 4) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_12_12 : span (Z 4) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_24_12 : span (Z 4) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_36_7 : span (Z 4) 7 36 = true := by decide +kernel
theorem j_4_0_24 : span (Z 4) 24 0 = true := @span_join (Z 4) 12 0 12 h_4_0_12 h_4_12_12
theorem j_4_24_19 : span (Z 4) 19 24 = true := @span_join (Z 4) 12 24 7 h_4_24_12 h_4_36_7
theorem j_4_0_43 : span (Z 4) 43 0 = true := @span_join (Z 4) 24 0 19 j_4_0_24 j_4_24_19
theorem z_4 : span (Z 4) 43 0 = true := j_4_0_43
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
theorem h_5_192_9 : span (Z 5) 9 192 = true := by decide +kernel
theorem j_5_0_24 : span (Z 5) 24 0 = true := @span_join (Z 5) 12 0 12 h_5_0_12 h_5_12_12
theorem j_5_24_24 : span (Z 5) 24 24 = true := @span_join (Z 5) 12 24 12 h_5_24_12 h_5_36_12
theorem j_5_48_24 : span (Z 5) 24 48 = true := @span_join (Z 5) 12 48 12 h_5_48_12 h_5_60_12
theorem j_5_72_24 : span (Z 5) 24 72 = true := @span_join (Z 5) 12 72 12 h_5_72_12 h_5_84_12
theorem j_5_96_24 : span (Z 5) 24 96 = true := @span_join (Z 5) 12 96 12 h_5_96_12 h_5_108_12
theorem j_5_120_24 : span (Z 5) 24 120 = true := @span_join (Z 5) 12 120 12 h_5_120_12 h_5_132_12
theorem j_5_144_24 : span (Z 5) 24 144 = true := @span_join (Z 5) 12 144 12 h_5_144_12 h_5_156_12
theorem j_5_168_24 : span (Z 5) 24 168 = true := @span_join (Z 5) 12 168 12 h_5_168_12 h_5_180_12
theorem j_5_0_48 : span (Z 5) 48 0 = true := @span_join (Z 5) 24 0 24 j_5_0_24 j_5_24_24
theorem j_5_48_48 : span (Z 5) 48 48 = true := @span_join (Z 5) 24 48 24 j_5_48_24 j_5_72_24
theorem j_5_96_48 : span (Z 5) 48 96 = true := @span_join (Z 5) 24 96 24 j_5_96_24 j_5_120_24
theorem j_5_144_48 : span (Z 5) 48 144 = true := @span_join (Z 5) 24 144 24 j_5_144_24 j_5_168_24
theorem j_5_0_96 : span (Z 5) 96 0 = true := @span_join (Z 5) 48 0 48 j_5_0_48 j_5_48_48
theorem j_5_96_96 : span (Z 5) 96 96 = true := @span_join (Z 5) 48 96 48 j_5_96_48 j_5_144_48
theorem j_5_0_192 : span (Z 5) 192 0 = true := @span_join (Z 5) 96 0 96 j_5_0_96 j_5_96_96
theorem j_5_0_201 : span (Z 5) 201 0 = true := @span_join (Z 5) 192 0 9 j_5_0_192 h_5_192_9
theorem z_5 : span (Z 5) 201 0 = true := j_5_0_201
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
theorem h_6_1176_11 : span (Z 6) 11 1176 = true := by decide +kernel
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
theorem j_6_1152_35 : span (Z 6) 35 1152 = true := @span_join (Z 6) 24 1152 11 j_6_1152_24 h_6_1176_11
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
theorem j_6_0_192 : span (Z 6) 192 0 = true := @span_join (Z 6) 96 0 96 j_6_0_96 j_6_96_96
theorem j_6_192_192 : span (Z 6) 192 192 = true := @span_join (Z 6) 96 192 96 j_6_192_96 j_6_288_96
theorem j_6_384_192 : span (Z 6) 192 384 = true := @span_join (Z 6) 96 384 96 j_6_384_96 j_6_480_96
theorem j_6_576_192 : span (Z 6) 192 576 = true := @span_join (Z 6) 96 576 96 j_6_576_96 j_6_672_96
theorem j_6_768_192 : span (Z 6) 192 768 = true := @span_join (Z 6) 96 768 96 j_6_768_96 j_6_864_96
theorem j_6_960_192 : span (Z 6) 192 960 = true := @span_join (Z 6) 96 960 96 j_6_960_96 j_6_1056_96
theorem j_6_0_384 : span (Z 6) 384 0 = true := @span_join (Z 6) 192 0 192 j_6_0_192 j_6_192_192
theorem j_6_384_384 : span (Z 6) 384 384 = true := @span_join (Z 6) 192 384 192 j_6_384_192 j_6_576_192
theorem j_6_768_384 : span (Z 6) 384 768 = true := @span_join (Z 6) 192 768 192 j_6_768_192 j_6_960_192
theorem j_6_0_768 : span (Z 6) 768 0 = true := @span_join (Z 6) 384 0 384 j_6_0_384 j_6_384_384
theorem j_6_768_419 : span (Z 6) 419 768 = true := @span_join (Z 6) 384 768 35 j_6_768_384 j_6_1152_35
theorem j_6_0_1187 : span (Z 6) 1187 0 = true := @span_join (Z 6) 768 0 419 j_6_0_768 j_6_768_419
theorem z_6 : span (Z 6) 1187 0 = true := j_6_0_1187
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
theorem h_7_1068_1 : span (Z 7) 1 1068 = true := by decide +kernel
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
theorem j_7_1056_13 : span (Z 7) 13 1056 = true := @span_join (Z 7) 12 1056 1 h_7_1056_12 h_7_1068_1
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
theorem j_7_0_192 : span (Z 7) 192 0 = true := @span_join (Z 7) 96 0 96 j_7_0_96 j_7_96_96
theorem j_7_192_192 : span (Z 7) 192 192 = true := @span_join (Z 7) 96 192 96 j_7_192_96 j_7_288_96
theorem j_7_384_192 : span (Z 7) 192 384 = true := @span_join (Z 7) 96 384 96 j_7_384_96 j_7_480_96
theorem j_7_576_192 : span (Z 7) 192 576 = true := @span_join (Z 7) 96 576 96 j_7_576_96 j_7_672_96
theorem j_7_768_192 : span (Z 7) 192 768 = true := @span_join (Z 7) 96 768 96 j_7_768_96 j_7_864_96
theorem j_7_960_109 : span (Z 7) 109 960 = true := @span_join (Z 7) 96 960 13 j_7_960_96 j_7_1056_13
theorem j_7_0_384 : span (Z 7) 384 0 = true := @span_join (Z 7) 192 0 192 j_7_0_192 j_7_192_192
theorem j_7_384_384 : span (Z 7) 384 384 = true := @span_join (Z 7) 192 384 192 j_7_384_192 j_7_576_192
theorem j_7_768_301 : span (Z 7) 301 768 = true := @span_join (Z 7) 192 768 109 j_7_768_192 j_7_960_109
theorem j_7_0_768 : span (Z 7) 768 0 = true := @span_join (Z 7) 384 0 384 j_7_0_384 j_7_384_384
theorem j_7_0_1069 : span (Z 7) 1069 0 = true := @span_join (Z 7) 768 0 301 j_7_0_768 j_7_768_301
theorem z_7 : span (Z 7) 1069 0 = true := j_7_0_1069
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
theorem h_8_60_9 : span (Z 8) 9 60 = true := by decide +kernel
theorem j_8_0_24 : span (Z 8) 24 0 = true := @span_join (Z 8) 12 0 12 h_8_0_12 h_8_12_12
theorem j_8_24_24 : span (Z 8) 24 24 = true := @span_join (Z 8) 12 24 12 h_8_24_12 h_8_36_12
theorem j_8_48_21 : span (Z 8) 21 48 = true := @span_join (Z 8) 12 48 9 h_8_48_12 h_8_60_9
theorem j_8_0_48 : span (Z 8) 48 0 = true := @span_join (Z 8) 24 0 24 j_8_0_24 j_8_24_24
theorem j_8_0_69 : span (Z 8) 69 0 = true := @span_join (Z 8) 48 0 21 j_8_0_48 j_8_48_21
theorem z_8 : span (Z 8) 69 0 = true := j_8_0_69
set_option maxRecDepth 1000000 in
theorem h_9_0_1 : span (Z 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z 9) 1 0 = true := h_9_0_1

set_option maxRecDepth 1000000 in
theorem lower : ∀ t : ℕ, HasCircuitSize 7 fT t → 10 ≤ t := by
  refine prove_base 7 112 9 fT rowsT xsT poolT NN NB HB HT PT
    ⟨fun i => (10 : ℕ).testBit i.val, fun i => (74 : ℕ).testBit i.val, by decide +kernel⟩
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

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [15, 11]⟩], 16⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_98366__k10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_98366__k10 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340256053900341879072992929004350603264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340256053900341879072992929004350603264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_98366__k10.upper, PEqualNP.Outside.V_meta_98366__k10.lower⟩
