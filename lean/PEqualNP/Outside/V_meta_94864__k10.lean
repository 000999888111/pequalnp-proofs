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
namespace PEqualNP.Outside.V_meta_94864__k10
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0x1515155515151555) 64) 0x1515155515171557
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
def rowsT : List ℕ := [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 120, 122, 124]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0x808, 0x202000, 0x80800000, 0x20200000000, 0x8080000000000, 0x2020000000000080, 0x8000000000020200, 0x8080000, 0x2020000000, 0x808000000000, 0x202000000000008, 0x800000000002020, 0x808000, 0x202000000, 0x80800000000, 0x20200000000000, 0x8080000000000202, 0x80800, 0x20200000, 0x8080000000, 0x2020000000000, 0x808000000000020, 0x2000000000008080, 0x2020000, 0x808000000, 0x202000000000, 0x80800000000002, 0x200000000000808, 0x202000, 0x80800000, 0x20200000000, 0x8080000000000, 0x2020000000000080, 0x8000000000020200, 0x8080000, 0x2020000000, 0x808000000000, 0x202000000000008, 0x800000000002020, 0x808000, 0x202000000, 0x80800000000, 0x20200000000000, 0x8080000000000202, 0x80800, 0x20200000, 0x8080000000, 0x2020000000000, 0x808000000000020, 0x2000000000008080, 0x2020000, 0x808000000, 0x202000000000, 0x80800000000002, 0x200000000000808, 0x202000, 0x80800000, 0x20200000000, 0x8080000000000, 0x2020000000000080, 0x8000000000020200, 0x8080000, 0x202fffffff, 0xffffffc000000000, 0xffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff000000, 0x3ffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffffc00, 0xfffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffff000000000, 0x3fffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffc00000, 0xffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffff00, 0x3ffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffc00000000, 0xfffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffff00000, 0x3fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffc0, 0xffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffff00000000, 0x3ffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffc0000, 0xfffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfc0000000000000f, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff], fw [0x49524a92549151, 0x25492a4952454495, 0x24a9254915125492, 0xa495245449524a92, 0x54915125492a4952, 0x45449524a9254915, 0x125492a495245449, 0x524a925491512549, 0x2a495245449524a9, 0x254915125492a495, 0x245449524a925491, 0x5125492a49524544, 0x9524a92549151254, 0x92a495245449524a, 0x9254915125492a49, 0x5245449524a92549, 0x15125492a4952454, 0x49524a9254915125, 0x492a495245449524, 0xa9254915125492a4, 0x95245449524a9254, 0x915125492a495245, 0x449524a925491512, 0x5492a49524544952, 0x4a9254915125492a, 0x495245449524a925, 0x4915125492a49524, 0x5449524a92549151, 0x25492a4952454495, 0x24a9254915125492, 0xa495245449524a92, 0x54915125492a4952, 0x45449524a9254915, 0x125492a495245449, 0x524a925491512549, 0x2a495245449524a9, 0x254915125492a495, 0x245449524a925491, 0x5125492a49524544, 0x9524a92549151254, 0x92a495245449524a, 0x9254915125492a49, 0x5245449524a92549, 0x15125492a4952454, 0x49524a9254915125, 0x492a495245449524, 0xa9254915125492a4, 0x95245449524a9254, 0x915125492a495245, 0x449524a925491512, 0x5492a49524544952, 0x4a9254915125492a, 0x495245449524a925, 0x4915125492a49524, 0x5449524a92549151, 0x25492a4952454495, 0x24a9254915125492, 0xa495245449524a92, 0x54915125492a4952, 0x45449524a9254915, 0x125492a495245449, 0x524a925491512549, 0x2a4952454fffffff, 0xffffffffffffffff, 0xffff000000000000, 0x3fffffffffffff0, 0x3fff, 0xffffffffffffffff, 0xfffffffc00000000, 0xfffffffffff, 0xffc0000000000000, 0xffffffffffffffff, 0xfffffffffff00000, 0x3fffffff, 0xffffff0000000000, 0x3ffffffffffff, 0xf00000000000003f, 0xffffffffffff0000, 0x3ffffff, 0xffffffffffffffff, 0xffffc00000000000, 0xfffffffffffffc, 0xfff, 0xffffffffffffffff, 0xffffffff00000000, 0x3ffffffffff, 0xfff0000000000000, 0x3fffffffffffffff, 0xfffffffffffc0000, 0xfffffff, 0xffffffc000000000, 0xffffffffffff, 0xfc0000000000000f, 0xffffffffffffc000, 0xffffff, 0xffffffffffffffff, 0xfffff00000000000, 0x3fffffffffffff, 0x3ff, 0xffffffffffffffff, 0xffffffffc0000000, 0xffffffffff, 0xfffc000000000000, 0xfffffffffffffff, 0xffffffffffff0000, 0x3ffffff, 0xfffffff000000000, 0x3fffffffffff, 0xff00000000000003, 0xfffffffffffff000, 0x3fffff, 0xffffffffffffffff, 0xfffffc0000000000, 0xfffffffffffff, 0xc0000000000000ff, 0xffffffffffffffff, 0xfffffffff0000000, 0x3fffffffff, 0xffffffffffffffff, 0xfffffffffffffff0, 0x3fff, 0xffffffffff000000, 0x3ffffffff, 0xfffff00000000000, 0x3fffffffffffff], fw [0x92649324992262, 0x49924c9264898926, 0x4932499226249924, 0xc926489892649324, 0x99226249924c9264, 0x8989264932499226, 0x249924c926489892, 0x6493249922624992, 0x4c92648989264932, 0x499226249924c926, 0x4898926493249922, 0x6249924c92648989, 0x2649324992262499, 0x24c9264898926493, 0x2499226249924c92, 0x6489892649324992, 0x26249924c9264898, 0x9264932499226249, 0x924c926489892649, 0x32499226249924c9, 0x2648989264932499, 0x226249924c926489, 0x8926493249922624, 0x9924c92648989264, 0x932499226249924c, 0x9264898926493249, 0x9226249924c92648, 0x9892649324992262, 0x49924c9264898926, 0x4932499226249924, 0xc926489892649324, 0x99226249924c9264, 0x8989264932499226, 0x249924c926489892, 0x6493249922624992, 0x4c92648989264932, 0x499226249924c926, 0x4898926493249922, 0x6249924c92648989, 0x2649324992262499, 0x24c9264898926493, 0x2499226249924c92, 0x6489892649324992, 0x26249924c9264898, 0x9264932499226249, 0x924c926489892649, 0x32499226249924c9, 0x2648989264932499, 0x226249924c926489, 0x8926493249922624, 0x9924c92648989264, 0x932499226249924c, 0x9264898926493249, 0x9226249924c92648, 0x9892649324992262, 0x49924c9264898926, 0x4932499226249924, 0xc926489892649324, 0x99226249924c9264, 0x8989264932499226, 0x249924c926489892, 0x6493249922624992, 0x4c9264898fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfc00000000000000, 0x3fff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffff00000000000, 0x0, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffc0000000, 0x0, 0x3ffffffffffff, 0xffffffffffffffc0, 0x0, 0x3ffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff00000000000000, 0xfff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffc0000000000, 0x0, 0x3fffffffffffffff, 0xffffffffffffffff, 0xfffffffff0000000, 0x0, 0xffffffffffff, 0xfffffffffffffff0, 0x0, 0xffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffc0000000000000, 0x3ff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffff0000000000, 0x0, 0xfffffffffffffff, 0xffffffffffffffff, 0xfffffffffc000000, 0x0, 0x3fffffffffff, 0xfffffffffffffffc, 0x0, 0x3fffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfff0000000000000, 0xff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffc000000000, 0xffffffffffff, 0xffffffffffffffff, 0xffffffffffffc000, 0x0, 0x3ffffffff, 0xffffffffffffffff, 0xffc0000000000000], fw [0xe3871c38e1c383, 0x8e1c70e3870e0e38, 0x71c38e1c3838e1c7, 0xe3870e0e3871c38, 0xe1c3838e1c70e387, 0xe0e3871c38e1c38, 0x38e1c70e3870e0e3, 0x871c38e1c3838e1c, 0x70e3870e0e3871c3, 0x8e1c3838e1c70e38, 0x70e0e3871c38e1c3, 0x838e1c70e3870e0e, 0x3871c38e1c3838e1, 0xc70e3870e0e3871c, 0x38e1c3838e1c70e3, 0x870e0e3871c38e1c, 0x3838e1c70e3870e0, 0xe3871c38e1c3838e, 0x1c70e3870e0e3871, 0xc38e1c3838e1c70e, 0x3870e0e3871c38e1, 0xc3838e1c70e3870e, 0xe3871c38e1c3838, 0xe1c70e3870e0e387, 0x1c38e1c3838e1c70, 0xe3870e0e3871c38e, 0x1c3838e1c70e3870, 0xe0e3871c38e1c383, 0x8e1c70e3870e0e38, 0x71c38e1c3838e1c7, 0xe3870e0e3871c38, 0xe1c3838e1c70e387, 0xe0e3871c38e1c38, 0x38e1c70e3870e0e3, 0x871c38e1c3838e1c, 0x70e3870e0e3871c3, 0x8e1c3838e1c70e38, 0x70e0e3871c38e1c3, 0x838e1c70e3870e0e, 0x3871c38e1c3838e1, 0xc70e3870e0e3871c, 0x38e1c3838e1c70e3, 0x870e0e3871c38e1c, 0x3838e1c70e3870e0, 0xe3871c38e1c3838e, 0x1c70e3870e0e3871, 0xc38e1c3838e1c70e, 0x3870e0e3871c38e1, 0xc3838e1c70e3870e, 0xe3871c38e1c3838, 0xe1c70e3870e0e387, 0x1c38e1c3838e1c70, 0xe3870e0e3871c38e, 0x1c3838e1c70e3870, 0xe0e3871c38e1c383, 0x8e1c70e3870e0e38, 0x71c38e1c3838e1c7, 0xe3870e0e3871c38, 0xe1c3838e1c70e387, 0xe0e3871c38e1c38, 0x38e1c70e3870e0e3, 0x871c38e1c3838e1c, 0x70e3870e0fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffc000, 0x0, 0x0, 0x0, 0x0, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffc000000000000, 0x0, 0x0, 0x3ffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffff000, 0x0, 0x0, 0x0, 0x0, 0x3fffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffff000000000000, 0x0, 0x0, 0xffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffffc00, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffc00000000000, 0x0, 0x0, 0x3fffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffff00, 0x0, 0x0, 0x0, 0xffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffc00000000, 0x0, 0x0], fw [0xfc07e03f01fc03, 0xf01f80fc07f00fc0, 0x7e03f01fc03f01f8, 0xfc07f00fc07e03f, 0x1fc03f01f80fc07, 0xf00fc07e03f01fc0, 0x3f01f80fc07f00fc, 0x7e03f01fc03f01f, 0x80fc07f00fc07e03, 0xf01fc03f01f80fc0, 0x7f00fc07e03f01fc, 0x3f01f80fc07f00f, 0xc07e03f01fc03f01, 0xf80fc07f00fc07e0, 0x3f01fc03f01f80fc, 0x7f00fc07e03f01f, 0xc03f01f80fc07f00, 0xfc07e03f01fc03f0, 0x1f80fc07f00fc07e, 0x3f01fc03f01f80f, 0xc07f00fc07e03f01, 0xfc03f01f80fc07f0, 0xfc07e03f01fc03f, 0x1f80fc07f00fc07, 0xe03f01fc03f01f80, 0xfc07f00fc07e03f0, 0x1fc03f01f80fc07f, 0xfc07e03f01fc03, 0xf01f80fc07f00fc0, 0x7e03f01fc03f01f8, 0xfc07f00fc07e03f, 0x1fc03f01f80fc07, 0xf00fc07e03f01fc0, 0x3f01f80fc07f00fc, 0x7e03f01fc03f01f, 0x80fc07f00fc07e03, 0xf01fc03f01f80fc0, 0x7f00fc07e03f01fc, 0x3f01f80fc07f00f, 0xc07e03f01fc03f01, 0xf80fc07f00fc07e0, 0x3f01fc03f01f80fc, 0x7f00fc07e03f01f, 0xc03f01f80fc07f00, 0xfc07e03f01fc03f0, 0x1f80fc07f00fc07e, 0x3f01fc03f01f80f, 0xc07f00fc07e03f01, 0xfc03f01f80fc07f0, 0xfc07e03f01fc03f, 0x1f80fc07f00fc07, 0xe03f01fc03f01f80, 0xfc07f00fc07e03f0, 0x1fc03f01f80fc07f, 0xfc07e03f01fc03, 0xf01f80fc07f00fc0, 0x7e03f01fc03f01f8, 0xfc07f00fc07e03f, 0x1fc03f01f80fc07, 0xf00fc07e03f01fc0, 0x3f01f80fc07f00fc, 0x7e03f01fc03f01f, 0x80fc07f00fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x3ffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xc000000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xf000000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x3fffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffff000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0], fw [0xfff8003ffe0003, 0xffe000fff8000fff, 0x8003ffe0003ffe00, 0xfff8000fff8003f, 0xfe0003ffe000fff8, 0xfff8003ffe000, 0x3ffe000fff8000ff, 0xf8003ffe0003ffe0, 0xfff8000fff8003, 0xffe0003ffe000fff, 0x8000fff8003ffe00, 0x3ffe000fff8000f, 0xff8003ffe0003ffe, 0xfff8000fff800, 0x3ffe0003ffe000ff, 0xf8000fff8003ffe0, 0x3ffe000fff8000, 0xfff8003ffe0003ff, 0xe000fff8000fff80, 0x3ffe0003ffe000f, 0xff8000fff8003ffe, 0x3ffe000fff800, 0xfff8003ffe0003f, 0xfe000fff8000fff8, 0x3ffe0003ffe000, 0xfff8000fff8003ff, 0xe0003ffe000fff80, 0xfff8003ffe0003, 0xffe000fff8000fff, 0x8003ffe0003ffe00, 0xfff8000fff8003f, 0xfe0003ffe000fff8, 0xfff8003ffe000, 0x3ffe000fff8000ff, 0xf8003ffe0003ffe0, 0xfff8000fff8003, 0xffe0003ffe000fff, 0x8000fff8003ffe00, 0x3ffe000fff8000f, 0xff8003ffe0003ffe, 0xfff8000fff800, 0x3ffe0003ffe000ff, 0xf8000fff8003ffe0, 0x3ffe000fff8000, 0xfff8003ffe0003ff, 0xe000fff8000fff80, 0x3ffe0003ffe000f, 0xff8000fff8003ffe, 0x3ffe000fff800, 0xfff8003ffe0003f, 0xfe000fff8000fff8, 0x3ffe0003ffe000, 0xfff8000fff8003ff, 0xe0003ffe000fff80, 0xfff8003ffe0003, 0xffe000fff8000fff, 0x8003ffe0003ffe00, 0xfff8000fff8003f, 0xfe0003ffe000fff8, 0xfff8003ffe000, 0x3ffe000fff8000ff, 0xf8003ffe0003ffe0, 0xfff8000fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffc000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffc00000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0], fw [0xffffffc0000003, 0xffffff0000000fff, 0xfffc0000003fffff, 0xf0000000ffffffc0, 0x3ffffff0000, 0xffffffc000000, 0x3ffffff0000000ff, 0xffffc0000003ffff, 0xff0000000ffffffc, 0x3ffffff000, 0xffffffc00000, 0x3ffffff0000000f, 0xfffffc0000003fff, 0xfff0000000ffffff, 0xc0000003ffffff00, 0xffffffc0000, 0x3ffffff0000000, 0xffffffc0000003ff, 0xffff0000000fffff, 0xfc0000003ffffff0, 0xffffffc000, 0x3ffffff000000, 0xffffffc0000003f, 0xfffff0000000ffff, 0xffc0000003ffffff, 0xffffffc00, 0x3ffffff00000, 0xffffffc0000003, 0xffffff0000000fff, 0xfffc0000003fffff, 0xf0000000ffffffc0, 0x3ffffff0000, 0xffffffc000000, 0x3ffffff0000000ff, 0xffffc0000003ffff, 0xff0000000ffffffc, 0x3ffffff000, 0xffffffc00000, 0x3ffffff0000000f, 0xfffffc0000003fff, 0xfff0000000ffffff, 0xc0000003ffffff00, 0xffffffc0000, 0x3ffffff0000000, 0xffffffc0000003ff, 0xffff0000000fffff, 0xfc0000003ffffff0, 0xffffffc000, 0x3ffffff000000, 0xffffffc0000003f, 0xfffff0000000ffff, 0xffc0000003ffffff, 0xffffffc00, 0x3ffffff00000, 0xffffffc0000003, 0xffffff0000000fff, 0xfffc0000003fffff, 0xf0000000ffffffc0, 0x3ffffff0000, 0xffffffc000000, 0x3ffffff0000000ff, 0xffffc0000003ffff, 0xff0000000fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]]
def NN : ℕ → ℕ
  | 4 => 16
  | 5 => 184
  | 6 => 574
  | 7 => 493
  | 8 => 79
  | 9 => 1
  | _ => 0
def HTl4 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xeb3b8f1ce3ea5f2a, 0xda646142b4cbe8ec, 0xaccad0709c2a1777, 0x83203f335166d1d4, 0x408fa3fa31b4fed1, 0x2cd32d4b17360297, 0x103c699f0be86c4d, 0xad3a02d0a267928]]
def HTl5 : List ℕ := [fw [0x61555caf60acf150, 0x60a5e4e15c9f8e71, 0x5b04eb805a60aac5, 0x5987dd5058551e9f, 0x57e43fab57406e82, 0x561608a752b48f02, 0x51e21315519ef51e, 0x507e2ed54fdd49d0, 0x4fceb7074de9b24a, 0x4b7a1fff4a4dd198, 0x466f0dfb456c704e, 0x451f31fc445995cc, 0x40dc0822401dcaf0, 0x3ee23b813d03af4b, 0x3cf3247e3b44f3fe, 0x38a8fb8a33b44f4e, 0x3319269b3139cc51, 0x2f9ae2ad2f7f8d32, 0x2f67fc042c2172e1, 0x2a6dc6242a0ddce1, 0x2877b1322814466f, 0x2752bfeb26ff7a4f, 0x2543bfb2248a3653, 0x235832252250ae38, 0x1e9afbfd1e31a017, 0x1a450e7c18f2afd2, 0x162e5eeb161fbc14, 0x12f239a0102287dc, 0xe7e6bf30dad7290, 0xd76da620a609e83, 0x9e84e19034cb5e9, 0x1035dd700bf4a1a], fw [0xbe806152b4163369, 0xb0031c33afc0521d, 0xae6b1f83acad10a4, 0xac761d32aaa05c6a, 0xa99f2764a874487a, 0xa7f3690aa7b2bfb5, 0xa6da15b8a5e4e269, 0xa328b631a09f4ff2, 0x9fdbe2249c2b3fc3, 0x9a1b55dc99cc9cf1, 0x995885c598c7f98a, 0x979d1aa0970b2d5d, 0x96f0cf03963a8dbb, 0x94be02a694a09d94, 0x949fabed94490909, 0x936eecdc8f985e30, 0x8f0179148cb4c961, 0x8bfd35618b30c8ed, 0x8780a1718533072c, 0x833073d581af1b7f, 0x7f9f6a707f955c03, 0x7f5164ee7f00bd7f, 0x79a55dda77ec7b59, 0x763bef07761ef91a, 0x75c3fabc7188569f, 0x6e9521406cc1c537, 0x6a634c3468179c5c, 0x670dc2c16700d630, 0x668cb55c64c05783, 0x63fba49363df18ea, 0x6336c6e0628e1994, 0x62308e5361d405b6], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff9270e9fd92dffd, 0xfcd644b1fccd3480, 0xfca0c466fb8f62e6, 0xfaaf78f2f98970a4, 0xf9859edaf8eb69c6, 0xf8c5bbe5f83bca4a, 0xf6d0a050f6212882, 0xf60eb52ef52cbbc7, 0xefeac5efefe81c3b, 0xeed98805ed713463, 0xed2b0d54ec9a28b4, 0xec1a1b07ebb6d05d, 0xea607414e95bb688, 0xe7da5e32e57ca7a1, 0xe54edd47e1cea15f, 0xe12ff2afdf118e90, 0xde2e5314dbcb30a4, 0xda9cb1f5d9c58a91, 0xd8f37dd1d8d79810, 0xd7b98e8bd69b1f2f, 0xd5aab3f5d4ba94b7, 0xd2ed07ead1d73b42, 0xd1927f1bd0c0379f, 0xcd71f850cbf31387, 0xc85bd106c7c73578, 0xc5f5b853c2cad124, 0xc1302e33c0bb5141, 0xc0abde0ec08bed78]]
def HTl6 : List ℕ := [fw [0x189ce57c184ac555, 0x183da4de18077f96, 0x17f8624a17bb3d0d, 0x179964231772b1d0, 0x16fac8ad162e5eeb, 0x158dd7fd1518d59b, 0x151743ed145ce674, 0x139e65f212fc7a77, 0x129974c1125ca963, 0x123a8f5511fe7f6d, 0x111975a910e4e009, 0x10d90dda10d55ba0, 0x104d9dd0100cdd39, 0xf84d7b80f0fd556, 0xe8dfde70d37d274, 0xd0a312a0ce74604, 0xc7bac4e0bdd8654, 0xbd51a4a0adbdfc4, 0xa8176c00a7cecf3, 0x9e4f22009bdabb0, 0x8d94068084918d9, 0x845f52e0803c8ff, 0x7fbecbc07d3261b, 0x7b8406f075435ea, 0x7010a5e06936124, 0x6267b0905e3834f, 0x56e80ed051b46a7, 0x4d4f37b0478767b, 0x473ecae046bced9, 0x2d2890802c157a4, 0x13a8b5b010464bd, 0x100510a000c8115], fw [0x3e1aab5c3d3fb281, 0x3c8d511b3c8a1e4c, 0x3bc0353f3bb0b0d6, 0x39dcd98838120685, 0x378b384e36ef3d46, 0x355ccbf635584229, 0x3507b74a3489c598, 0x34859f9a347ac0bf, 0x34641ea1331a99db, 0x326b220d324b9636, 0x32022fe731ad7264, 0x319e6f47319a2140, 0x315bba6c3093e133, 0x300143f82f940002, 0x2f8fa1062f3597a7, 0x2ea88c012e37b7f6, 0x2cdf29732b97f960, 0x2b3de4f229fa7e95, 0x29700811295598d0, 0x28be997e27dcb646, 0x273e15ec272c84ad, 0x261ce9c625a7cc22, 0x256d71f8252a0691, 0x23cb305f20aaa99c, 0x206e3d002029faa5, 0x1f6947b11ef4454f, 0x1dfc21281de33832, 0x1dd61b191d2f37f9, 0x1ac04fbd1ab0cb54, 0x1a54162f1a1c534f, 0x19fbf1bf19fb5bf6, 0x19d847cf18d31a96], fw [0x5ade9f535abdbcd9, 0x5ab9330c5aae8e9e, 0x5a589ddd59bb4d58, 0x592f896d5783a8a6, 0x577eda5157406e82, 0x5578478254d4d5ac, 0x544820a753f70357, 0x5398a8d95397c8fc, 0x5346fcfc5318b536, 0x529bc45f52309050, 0x4fc44c224f4500bd, 0x4ea5d2314d230f6e, 0x4cfca3034cdebb44, 0x4ccd29d34c3a3272, 0x4c1a97644bcfd0e1, 0x4bbec2584a68dd87, 0x4990a9224949e020, 0x48b2550d48877e52, 0x478e9ab7476a8a31, 0x4669c08a46529e0c, 0x4647dfa74639b703, 0x4617c05845dddf48, 0x45d5feca45c6b284, 0x45319f9944451e7a, 0x43d8717242f67e70, 0x42c522ef42556122, 0x415bdb7f40e4450c, 0x40b79ac4408d6dd3, 0x40692d333ff42ad1, 0x3fce2c903f44ac8a, 0x3ee7d4dd3eac0e9e, 0x3ea19e843e45ccce], fw [0x7155e4dd7088a679, 0x7055bb6c6fe465be, 0x6f773fa26f49889a, 0x6f3d080b6f3cd362, 0x6e93fc2f6e818093, 0x6e75ec096e66b47b, 0x6dfe68ce6dd8d998, 0x6d3bd5916cc6d32f, 0x6c51f2756b68c309, 0x69ac7d01698763d4, 0x68c32a516892dd9d, 0x6883593468179c5c, 0x68060b7e667995e4, 0x6636401c662ba812, 0x661e37ce66049382, 0x65f02b4965ca1e16, 0x65a854ed656c42f1, 0x65551bb46534a023, 0x65020ba064db621a, 0x64a6eff86429dd6a, 0x6313e4a262f14062, 0x62efb6f9622f7454, 0x622aea8761d09df0, 0x61ba421a61984a70, 0x61212622610307eb, 0x60dc20f960db023a, 0x5f9974745f456cbd, 0x5efed4275d1fd883, 0x5d07e2445c9d5b82, 0x5b8efe3b5b6d34a7, 0x5b68aada5b4a78e9, 0x5b0a60545b02fe73], fw [0x924ad33c91efd4de, 0x904b2bb98f2febb4, 0x8f2362b78ee9dc31, 0x8ebc9d538e642174, 0x8d9429868d2c234d, 0x8be842fe8be6d499, 0x8ba90dcc8b354d1b, 0x8acf764b8a0e6adb, 0x896a2a208960f7d6, 0x891ea7a1886d3936, 0x883c6e38882a7ea3, 0x87e78573875e9dfa, 0x8609875785a23d01, 0x832cb052827d1ea4, 0x8245803081cd9e18, 0x817a66ae81559db5, 0x80f2f9228032fb27, 0x7f8eba6c7e7e5b53, 0x7e2e54927df9edda, 0x7db1f1177d7f27b4, 0x7d6094f07c107055, 0x7bca12b67bc49dd3, 0x7bb5cfd37a9f1442, 0x7a5552ae7a29fae2, 0x7a28374479d3d9d6, 0x7985ba2777b4494c, 0x777a2e0176a5310c, 0x7688365f75586913, 0x74eb23197404deb5, 0x73f1e96573b65c1d, 0x737a00427223496a, 0x7212ca1471a5f0ca], fw [0xad17fa9dad0a331f, 0xacd16207aca8f34e, 0xac4e719fabc43852, 0xab68669cab325c4d, 0xab0e505daa6a0fa2, 0xa8ef89bba86139c3, 0xa85e837ca6dd2b26, 0xa5636558a485340d, 0xa41823b5a3c03352, 0xa3bcf0e8a3ac7b93, 0xa36af534a357bc47, 0xa2ef158aa28796a5, 0xa2558337a22e9f6d, 0xa1c108e9a1328af7, 0xa131904ca0d42ae1, 0xa07f1264a00c5b4b, 0x9fd14c869f2b959f, 0x9e7674509db67b01, 0x9d81004e9d809bb4, 0x9d5c05709bcb4492, 0x9b8e9b9b9b7f972f, 0x9b670c729b285523, 0x9a0d555b995c5dac, 0x99402c7b98fed26b, 0x98b42ece983b6b67, 0x97f45c6a97979999, 0x9732d6789709d9de, 0x96e62f2f965a0c32, 0x960f48d395d717a2, 0x95b7987c954bf98f, 0x94d51fe79496ffbe, 0x948c21a49418557b], fw [0xcd71f850cd284040, 0xccdf530ecc645d66, 0xcbaa5713cba5cd46, 0xcb822faccb6df005, 0xca90ee11ca689e7b, 0xca08d0abc8cfbb3c, 0xc8cdb9c9c8b9917f, 0xc81442fbc80408f2, 0xc803b900c722d3de, 0xc69abb42c623e99d, 0xc596eccdc586d72c, 0xc571f6c0c56cb6a8, 0xc4854313c477beec, 0xc44f11f1c43dd627, 0xc4039f7ac07f5629, 0xc043d8ddbf7d98b5, 0xbe0af86fbccb2a14, 0xbc8ccb00bc8a0a5b, 0xbc787acabb2f085d, 0xbaae2a62b9feb7ed, 0xb93d3132b9060e5a, 0xb8ef36a9b8993cb8, 0xb857f5afb7f4806b, 0xb7a08658b774fc26, 0xb774574fb695b831, 0xb6472ffeb62656dc, 0xb42f88bbb3f0c5ae, 0xb2f12eaab2e94c52, 0xb239f330b00a42d6, 0xb0031c33af4c5eea, 0xae5ae449ae4e5e37, 0xae268876ad237f4d], fw [0xe60501b1e5f96e0e, 0xe47d04cbe3892c87, 0xe368c297e2f8ff3a, 0xe2db92c5e2c574f0, 0xe22edbefe22c1af7, 0xe22266eae16f9aac, 0xe13f4779e07cd378, 0xdfff1c89df413fad, 0xdf0c9b8edf0addf1, 0xde8103cddc2a1e6a, 0xdc25dbaadbc6e861, 0xda28a495d9fd2c0a, 0xd97b9bacd8eb70d5, 0xd894d584d88467f7, 0xd84a5be1d7e0f8bb, 0xd7a1fc12d79ae413, 0xd73cb800d73385b6, 0xd6b6b850d6978489, 0xd65e3dc1d641b5ee, 0xd5fccf06d541000e, 0xd5312bdad51f52eb, 0xd3f888a1d3edd4d9, 0xd3d46049d2d81bb7, 0xd2b95bffd2848741, 0xd274ffa2d25ec5a3, 0xd20dc05cd209e431, 0xd1de9b37d1b8805c, 0xd11eb90ed09ae109, 0xd07a7853d06f4140, 0xcfcb0085cf5ac9cb, 0xcf282b95ceaae32f, 0xce6eec2dcdbf745f], fw [0xffffffffffffffff, 0xff6e4d1fff410039, 0xff2a151efef079c9, 0xfedde9bcfeab6a0e, 0xfe8b28bafe48cc44, 0xfd92dffdfd5bccd1, 0xfd536276fd4a9db0, 0xfc2d7229fc0fbb76, 0xfad7220dfad29840, 0xfa490044fa1e08a0, 0xfa193296f9db3d05, 0xf99012eef962ba78, 0xf94a4163f904bee6, 0xf8f90fe8f89ac995, 0xf8164e89f7c8e90d, 0xf7ba58dff719713f, 0xf62d5f6ef6278283, 0xf607ea39f5d275d7, 0xf5aa7fd3f56b327c, 0xf55432a5f54ea56a, 0xf52d640df4bbbaae, 0xf48f6427f3b20e0d, 0xf2bc7d8df21e5b73, 0xf1863048f1608fce, 0xefafc6c9ef9bc074, 0xeea9bd98ee99e20e, 0xee19a118ed28b393, 0xec0a4ba3ebcd7fb4, 0xe99dd272e8f8ecad, 0xe8f10bc9e7f5b02a, 0xe7d77a98e6d87e2a, 0xe6d1604be6a7e99d]]
def HTl7 : List ℕ := [fw [0x2396a2802380100c, 0x2085a3681ecee352, 0x1e660fa01de2284d, 0x1d56e1141d02a3c5, 0x1cc7b22b1a72035d, 0x1a5770a418f0ab07, 0x17ec828517cf5f17, 0x174b17951688356f, 0x15dadfab158407a4, 0x14c4bb3712952c7e, 0x11682ee410cb7027, 0x1048c6d90f1f8704, 0xf189ffe0f15897d, 0xe6928300d84fc6d, 0xd76ae180d65c8a6, 0xd2c81de0c0f442b, 0xbff6ff70bdd8654, 0xb402eb40b339dca, 0xad597bf0a5c7a58, 0x92d09c008e2c95b, 0x8115a5b07d720c3, 0x66d572505f66fb2, 0x5ae15e2053d304a, 0x498104a048db87c, 0x47e4e3a047def07, 0x427cee0040354bf, 0x3ee6bbf03ce7739, 0x3045851027e4a41, 0x25073c90196df4c, 0x1582e16014f1aae, 0x9fa2e000963ad9, 0x6456e0000c8115], fw [0x46531bd045c8c70a, 0x446b836f446b3d17, 0x42daf65f4280480e, 0x4248c3e841ecefea, 0x419bfd3f40ec8571, 0x40826c0e401ef964, 0x3fe923c63fd2f440, 0x3ed20d173ead4bf6, 0x3e4254773cc679e9, 0x3cb1c7673c9d69da, 0x3ba337933aaa2eba, 0x39dcd98839b6af34, 0x39a0cd203954880a, 0x37d2a8d5370c9334, 0x36dca57636dac52d, 0x3579ae2b3433b436, 0x316ab8a83148ac5b, 0x30e776b330188580, 0x2f690db22e4a7f99, 0x2e09f0172daf539f, 0x2d0135c22cdf2973, 0x2c33834c2b940cad, 0x2a8b210e2a621f8e, 0x29c998b7298ac1aa, 0x2913202628e61dca, 0x27057d5026f8357d, 0x266a04912643089c, 0x262ab65e261ce9c6, 0x257801b5256d71f8, 0x2568262b25051a8a, 0x246f0fe52427b7c5, 0x23f6f7b023afcea2], fw [0x63ad6d8b628f35e4, 0x626dc22862663d78, 0x6248603c622f7454, 0x622aea87613d7a5f, 0x60ee2467602ac9d5, 0x5ee7357c5e7fac8c, 0x5e44bfe75e1b54b9, 0x5ceb2dde5cb947f5, 0x5c64c1e35c3bb610, 0x5c32934e5bfa06b2, 0x5b0a60545a997477, 0x5a71a6f059062baa, 0x59017df258ec9c72, 0x57f4cf9857dc8af8, 0x57c818d95759150c, 0x56b047b056a99d3e, 0x56378bc954ca6540, 0x54c0dbd3537412d8, 0x52c36d7a5243ebfd, 0x5194742f51225a47, 0x50ebf8c150c9a00e, 0x508ff8c34f4a651b, 0x4f4673fd4deca925, 0x4d0ef3474cfca303, 0x4cd1d69a4c5c1c15, 0x4b9cdad24b1a42ee, 0x4a6caa0a4a4f702a, 0x49fe938949f5639d, 0x48b4cd39486e0679, 0x485e3cec48108c7e, 0x47e7b9c147e3a8e0, 0x4769bf144744abbb], fw [0x81607a4580aadca8, 0x80325bb57f809925, 0x7f55c26a7f3fbec4, 0x7f1d1a847ecd850c, 0x7decf3a97d3d7bdb, 0x7d2ee20d7d1623bf, 0x7d0bfc277d07fb1b, 0x7ca442e27c94f69c, 0x7c1d0d797bffe3b1, 0x7b0f005d7a74348d, 0x78c7fe5b77990ec9, 0x7737714b76da68c0, 0x75e933db75e7277a, 0x757a52b6756fe29c, 0x755acdcc74bb1173, 0x74ab55fe718e254d, 0x718c3d1a7175cb98, 0x7022dd796fc3a31e, 0x6fc1dd3b6f7d5cab, 0x6f73fe136e669c35, 0x6e664b3d6dc793c4, 0x6d3bd5916cc6d32f, 0x6c4931dc6bf92d00, 0x6a98d3556a53d366, 0x6892dd9d68835934, 0x687bb67c686cb35f, 0x684671866829fe84, 0x67a50f5166cf8810, 0x66b831fa6694b7a9, 0x665de51e661735cf, 0x65a00345651d8f09, 0x64794e4e63d3b4ba], fw [0xa651c113a60b177a, 0xa5ce00dfa59aa6b9, 0xa4c74c63a4a71db0, 0xa469b3c9a40a19a9, 0xa3e7dc6da3cbfa1e, 0xa2356179a1d9a865, 0xa0b90814a055a7ec, 0xa0088de79f01e97d, 0x9ed8670c9e7800d7, 0x9e28ef3e9db2fdec, 0x9d47d9fc9d1ed344, 0x9c98622e9c7e2339, 0x9c02e43b9b25f7fa, 0x9b13d3e19af82182, 0x9964c0759962d7c8, 0x991a1c9d98f8e938, 0x98a4a10a983b6b67, 0x97d14c03965a0c32, 0x963eb48795ec1e33, 0x9580c3c7952f25db, 0x91d1428b8f5794cf, 0x8f406a678db2a8bb, 0x8d49175e8d18e7a3, 0x8ba319c48ac5476f, 0x8a154114896a0877, 0x8931e4e988fed468, 0x87a157d987949d2b, 0x872c557786912176, 0x8625732884af3356, 0x84026cad8302bcfd, 0x82f85fe582e8db7c, 0x82a57006829e14f9], fw [0xcf8272e6cf282b95, 0xcdd81df6cd28504a, 0xccf65d0cc9dd3eb3, 0xc93c22e1c7e133fd, 0xc7963778c79440be, 0xc7196fd1c586d72c, 0xc50bdf74c408d8c2, 0xc2810e69c2721a65, 0xc0836c2bbfecebb9, 0xbef8c2bbbe2ce212, 0xbe0a46a7bd946b1b, 0xbd6da0cfbc79b997, 0xba3ecc76ba1bbfbc, 0xb87b0a70b823e1cd, 0xb7ac3b55b4abbc5c, 0xb489a6eab4674589, 0xb44d6bccb3ba7ee0, 0xb392311bb359800f, 0xb30270b3b2aa0841, 0xb1d91fabb1d5283c, 0xb1a6429ab189bc8b, 0xb0bf8e7ab0635cc2, 0xafa41b7faec0b247, 0xae828d64ae487219, 0xada505dcad8930d6, 0xacf58e0eaad04ca8, 0xaac43043aa5a5c7d, 0xaa110b65aa0fdc9d, 0xaa0bbb03a9c003a8, 0xa9a629eba957fd6f, 0xa8de647aa8dd5931, 0xa82428f5a719339e], fw [0xef3ca590eed76cdf, 0xee429b67ee2a1615, 0xee103f61ec7d9fbc, 0xeaa73f0ee99dd272, 0xe98daddde9083748, 0xe8cf29e2e834704d, 0xe6faf867e6d1604b, 0xe6d02337e5f752d7, 0xe597f038e42fe314, 0xe3d827c0e2f74d7c, 0xe1b86c7be17a9e2a, 0xe105eaa5e0b4c582, 0xe02f799cdfec5974, 0xdfd51911df890fbf, 0xdf79b290df2cc794, 0xdf0c9b8ede6d8651, 0xde5d7705ddc68b32, 0xdd9aa7a8dd8e802b, 0xdbb071a5dba972d7, 0xdb3eb1f8da472541, 0xd97b9bacd9484df6, 0xd9430e07d923c74f, 0xd8da26d8d800cf0f, 0xd7e0f8bbd73cb800, 0xd5f9d9b7d5aba1de, 0xd5690b54d5312bda, 0xd48c12c5d379ec72, 0xd28b5faad21b9b1e, 0xd1fc35c3d1f6993b, 0xd1bdf54dd19cc4c3, 0xd14cfa92d064fc81, 0xd0191829d00e7093], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffff58b2d, 0xffd12a5cff9dff54, 0xff87d597ff18199c, 0xfeaa089afe8b28ba, 0xfdf117f6fd8f772b, 0xfd6a1875fc551b44, 0xfc3afac0fc35b3ad, 0xfc2d7229fbbc0a8f, 0xfb4f2dccfb0c92c1, 0xfa786bdafa036978, 0xf9721dd6f917e16d, 0xf7d7085bf74d9a41, 0xf6c30272f6afe711, 0xf6547eb7f5cf73e6, 0xf5c04f94f4c3f1a7, 0xf3e11df4f3584e73, 0xf2e02c2ff2467b03, 0xf1c5b4f4f1add963, 0xf1a23a48f11dce3f, 0xeff1731eefeda764, 0xefe3dedcefbd7ac1, 0xef96ae22ef7a7ae5, 0xef6780d0ef3e2f96]]
def HTl8 : List ℕ := [fw [0xcf72e522cd28504a, 0xcd0cf89fc480ecd3, 0xc0002901ba1bbfbc, 0xb973b41eb82ebe5d, 0xb4674589b3fd2625, 0xb1dd4475a6f12191, 0xa6902153a59aa6b9, 0xa5348f55a40a19a9, 0xa167176d9f14b59e, 0x954df0a48fcfc20a, 0x8fbae08a84af3356, 0x80c3a7b57f2c8104, 0x7e12efd37c1d0d79, 0x79170800786a4157, 0x77bac9897394be01, 0x736badf263ad6d8b, 0x626250c5613063a6, 0x6097dccf5e1b54b9, 0x5ceb2dde5c3bb610, 0x59062baa5753e780, 0x4744abbb41a3dbd7, 0x412abe703fb10d73, 0x37647ef136dac52d, 0x345dbb482cdf2973, 0x2c8e93b1260ae9ad, 0x25a5b0fc2175832b, 0x17d42ec21647f6ad, 0x15dadfab1115695e, 0xbff6ff70b402eb4, 0x959a3c708e9df3b, 0x81b3eaf08115a5b, 0x5f66fb2027e4a41], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffc551b44, 0xf6afe711f462af33, 0xf0ea03d4ef494e88, 0xeb57eb02e8a763c3, 0xe8a36c54e0d9ff1b, 0xdde777b6dc9c44f7, 0xdb37f7e1da9a3e36, 0xd4814204d34c6751]]
def NB : ℕ → ℕ
  | 4 => 1
  | 5 => 3
  | 6 => 9
  | 7 => 8
  | 8 => 2
  | _ => 0
def HB : ℕ → ℕ
  | 4 => 0xa267928
  | 5 => fw [0xc08bed78, 0x61d405b600bf4a1a]
  | 6 => fw [0xe6a7e99d, 0xcdbf745fad237f4d, 0x9418557b71a5f0ca, 0x5b02fe733e45ccce, 0x18d31a96000c8115]
  | 7 => fw [0xef3e2f96d00e7093, 0xa719339e829e14f9, 0x63d3b4ba4744abbb, 0x23afcea2000c8115]
  | 8 => 0xd34c6751027e4a41
  | _ => 0
def HT (s b : ℕ) : ℕ :=
  match s with
  | 4 => HTl4.getD b 0
  | 5 => HTl5.getD b 0
  | 6 => HTl6.getD b 0
  | 7 => HTl7.getD b 0
  | 8 => HTl8.getD b 0
  | _ => 0
def PTl4 : List ℕ := [fw [0x341003730400, 0xa634100053020010, 0x3040066301000e30, 0x4003534000353300, 0x33020075340008, 0xc340003532000163, 0x4200143420042320]]
def PTl5 : List ℕ := [fw [0xe2350001834200, 0xdd34001023510059, 0x32500fc352001833, 0x200f235101c62020, 0x133010036603004, 0xf31501cd35000af3, 0x500b67430090351, 0xb6741002f34100, 0xde330002623100ef, 0x35000d035201ac34, 0x1a734000c73420, 0x1020300ca303006, 0xf341005b34000863, 0x3100b43520226340, 0x85342010334101, 0xf305012a32100e5, 0x32500d5354008632, 0x1009635300e81000, 0x2d33000f5303002, 0xd340022633001913, 0x4001cb34001c5202, 0x1c2340002f35100, 0x4c331015f3510036, 0xa32100d135, 0x20104340017f3400, 0x2e3410090354002, 0x4341007135000133, 0x310048352000b312], fw [0x3610401ff30400, 0x69320004c341008f, 0x340023574000de32, 0xf30500403410, 0xe810300b664001c, 0xe315005630400343, 0x41002e351007a305, 0x2435100cc35100, 0x6f33100ce221000b, 0x302001334100b610, 0x30037331006b3050, 0xb352015330500c, 0xc3210002350014d3, 0x4015b3050085352, 0x170350017f30301, 0x47305001f30400b0, 0x3150016340014f35, 0x13834200463050, 0x90341014334101a, 0xc303001d35101403, 0x42017e3540085302, 0x2830500d623200, 0xa231500123250163, 0x354004030101da35, 0x200c335100d83020, 0x36101009e351006, 0x1350001633000693, 0x21010c351009b305], fw [0x343310, 0x2d3200013351007, 0x13020057351003a3, 0x5201123410024331, 0xa1351001031200, 0x4231500b61000030, 0x35100dd350002d35, 0x200de350000b3500, 0xb342005435400f, 0x5340009330302351, 0x153520003350, 0x20f305003610300, 0xe734100de340022e, 0x341003f35401bf10, 0x6933101383120, 0x2f3540052305005, 0x8315006933201453, 0x5101d030100e1312, 0x1da302003734100, 0x5e30200e864000e8, 0x6420086341001731, 0x2000435400361020, 0x45303006b302003, 0x6100003670201da3, 0x1200ca3400036704]]
def PTl6 : List ℕ := [fw [0x19233000ad36000, 0x7b36100c83620109, 0x35000dd33000d571, 0x4004233100403320, 0x90354008e36500d, 0x4103003e30200ba1, 0x2008b36500d4b40, 0x10c20400d475001, 0xb860200323030083, 0x32600cf103009d36, 0x1236100383310, 0x6a362007f36500d, 0x410500f836100ab1, 0x200691010004361, 0x1dc220001e00000, 0x5821200cf10500ba, 0x1030043330019010, 0x4033000443620, 0x1916020095360007, 0x136500d472000393, 0x300179360003e361, 0x9075000ba10501, 0x93360006d36500d4, 0x653001e754006b36, 0x500ba104003b3300, 0x1e7510067365004, 0x130400cf65300466, 0x400ba7520000000], fw [0x16b342009b36000, 0xf8351016834100cf, 0x101005c361003022, 0xd410000913300, 0x17934000ba101009, 0x43200114332001e7, 0x2004b35100c4306, 0x95352009335100, 0x69741001e704004b, 0x36200cd365004860, 0x5013436100ca3650, 0x90b5400c8365009, 0x630400c536200697, 0x5301ce35200ab101, 0x10000bc36500, 0x8136201013210137, 0x30200d5610006f35, 0x145316004e3050, 0x99220004800001b, 0x210000460000191a, 0x500aa3650157303, 0x8c305009010200, 0x9f36500d41020046, 0x10000cf100005333, 0x1012a35200cf1020, 0x27361009836501d, 0x1201005936000963, 0x6500d510100d4730], fw [0x93361000a35200, 0xb9741004736100d8, 0x36000ce100009534, 0xb975201473320, 0xd4320001331200f, 0xf340000e35200487, 0x15000a34200dc352, 0xa6216003a36201, 0xe36200467050179, 0x30300ac342009835, 0x20033362004b3200, 0x1cb3300053361001, 0xe104007533101003, 0x6200303620027351, 0x9836200ba74000, 0x1a36000db26101b2, 0x7500090743004235, 0x1007836000f43650, 0xf2365011f332001, 0xa33000f136500f03, 0x2600d5650010c203, 0xe2302011c10200, 0xb910000907530026, 0x32600cf702011c72, 0x4001235100001040, 0xd4101000e361003, 0x8351008d33100e53, 0x6500e43260048b21], fw [0xf5260006f32600, 0x3234001747210111, 0x34201563510197b3, 0x1a340001e1000, 0x197b40018c601019, 0xd35000bc361013a3, 0x650056104001e601, 0x186351005c35100, 0xda303000065200b7, 0x303001d36000b136, 0x100d433000e23120, 0x48101015f305001, 0xe70300b734000486, 0x2300a22210046105, 0x1af342009064200, 0x46621004861300d4, 0xb300016351000f36, 0x12436500fa3520, 0xa23630020340000, 0xf3200016301000e3, 0x62004b352019a360, 0xa362004871400, 0xf2342009a2030134, 0x34101a160100b736, 0x104360019a3300, 0x133520145305000, 0xe31200b974301e61, 0x1d33000d1350], fw [0xac302005730601, 0x753620028341013a, 0x3400026350001330, 0x20137350009a3610, 0xce70301df750004, 0xc306019710201333, 0x5001da35000a3316, 0x1c30600c034001, 0x6e365010f30500f1, 0x3620048100001633, 0x1016c365009a3210, 0x12635000b9753010, 0x93400039326018c1, 0x423610164365, 0xce652009230600, 0x5306018636100fe, 0x36101a836000fd36, 0x6c20600602160, 0x1483060069752017, 0xe1000197b2000403, 0x5200383610082306, 0x87206011635000, 0x136001513650150, 0x36500c0360019536, 0x1e652006a2300, 0xcc362003834101d, 0xf640004034201741, 0x200907400109330], fw [0xdb22001ea34001, 0x5236000001010147, 0x23000ab753011e75, 0xba75000007120, 0x713008d36100b, 0xa1000000103015d3, 0x310100305001e653, 0x16b312004034000, 0xcc35200dc306003f, 0x3600069642015333, 0xb910300001050, 0x613610112360011, 0xca400192340014e3, 0x3000ab7500032360, 0xf330500a731600, 0x3b340003a3300076, 0x23000ab100011536, 0x1006330600901000, 0x3d330008d341011, 0xc7500190a0500cc3, 0x21017e7120151340, 0x653004731200, 0xa020200163610137, 0x34200dd260018a34, 0x3f32300466200, 0x1976010069750018, 0xa330002d31200ce7, 0x120124361019a340], fw [0x48321014336000, 0x2835100fd34000ba, 0x64201af312000736, 0x5006534000ce1010, 0x1a636001cb340003, 0xd260012336001741, 0x19d33000a2303, 0xda340000231601, 0x1c72001882010016, 0x3410051260018a36, 0x174b5000ab6420, 0x1573600030350019, 0x1100011d350001a3, 0x5000b9750011e602, 0x1e102000071401, 0xaf30201143600124, 0x3510074340001833, 0x17f34000f73610, 0x7e3600147250018, 0x933101bb36000333, 0x5000b96400139230, 0x11c100015230300, 0x953300000b01001e, 0x103015234000fe32, 0x600ac31200001020, 0xe0360017435000b, 0x3306005a33000d47, 0x40001e10500d4104], fw [0x12d202003736501, 0xda3300035365002b, 0x306005f306004872, 0x1016f35100433400, 0x467250034326004, 0x35001b274100313, 0x65009010500e0340, 0x2f365001e10100, 0x1930501b2751003b, 0x350002c365011e75, 0x3002a36500561000, 0x19d340002d302006, 0x9100002736500083, 0x60004b3610025365, 0x51320015734000, 0x2436500223650021, 0x36500d4652017836, 0x10020365001f3650, 0x1df10000b836001b, 0x2740007436000c03, 0x30048102002d352, 0x19d360001932600, 0xcf652004610200ab, 0x64001a0321004872, 0x4004b32100487250, 0x467230046724009, 0x4330001436501e66, 0x4000123650010365], fw [0xab105002d3500090, 0x101018135000f834, 0x1003d221001d3200, 0xb21600d434001b, 0x810000ab104003c3, 0x600ef33001aa360, 0xba643002d34201, 0x1e10100fd330005d, 0x36200ab75201a830, 0x5010736000007540, 0x1906020013342004, 0x610100e0303000e3, 0x4200da360000a332, 0xb521601e675000, 0x74330006974001cb, 0x36000e335001da34, 0x9010300283310, 0xe1340009065200a, 0x5251005032601953, 0x500de3300090104, 0x84206004860400, 0x1b362004536500ad, 0x3050000a05005a34, 0x90741000c3020, 0x101220007733100d, 0x4b20000c36100093, 0x5100cc320009d305]]
def PTl7 : List ℕ := [fw [0x3a663000076400, 0x10f32002f3700001, 0x6510037653002a65, 0x40006730000f2500, 0x12b650009740000, 0xd330003761400076, 0x600001a200037712, 0x9000000a37000, 0x266530046250000b, 0x370000f240000975, 0x2002610600097430, 0x326510009741003, 0x642004d660002f3, 0x30002f350001a602, 0x7000002636000, 0x600000097620016, 0x3720010e31003b20, 0x60010e5400020000, 0x267200004361000, 0x1000000676300077, 0x430012b060007741, 0x43270000675400, 0x4db2000177050000, 0x7600006751003710, 0xb3500, 0x1000004371000, 0x2754000275100133, 0x2700017530010101], fw [0x1104003927000, 0x761002d2700000, 0x1040032100001040, 0x4003f3600010f540, 0x10f510017765000, 0x602001437000177, 0x6200383500031370, 0x326530010f5200, 0x3064300177140039, 0x2500000712002634, 0x26010001a300, 0xb360001a603003, 0x106000976300120, 0x182210032b06, 0x11307001275200, 0x3536000127430011, 0x3510009651003926, 0x70300077630, 0x100000012762001, 0x7712000676000104, 0x100104030047360, 0x27640000a0500, 0x4db300001764001b, 0x6030026b60001910, 0x1075400163610, 0x107510007740002, 0xab06000765100067, 0x400012a040006661], fw [0x11000002b6000, 0x7765003eb40003f, 0x3700006340002632, 0x4627000096600, 0x3e106001c760002, 0xd3710010e05001c0, 0x1b0000007753, 0x1765001a00000, 0x2326000067640006, 0x330004e7020010f0, 0x40019000002c3720, 0x2b3720006b30001, 0x27630032101001b7, 0x540001754001a753, 0x9103001a10000, 0x1a6500019761003a, 0x6640019754001975, 0x20046203004d6010, 0x11205002a602001, 0x12610026b4000077, 0x620037654003e340, 0x14360000710300, 0x61040032a05003e, 0x7020010500000276, 0x200293720010f020, 0x21040010405001, 0xf03000d36000017, 0x6200371060017000], fw [0x10e410032a3100, 0x1960200153500033, 0x2510038360001c76, 0x40026750001b7610, 0x1a7640010f42000, 0x4350001ca0500383, 0x400044350000d350, 0x5220003064000, 0x3537200082700012, 0x7610006b40001210, 0x30016370004a3700, 0x2a1000007642000, 0xd340001b65200066, 0x52001a6510007650, 0x2652001966200, 0x10f4300383700010, 0x5020004270003c36, 0x3065000313720, 0x4db400010104001, 0x601000976500006, 0x510010e210047370, 0x6360001b36100, 0x48350001b6040017, 0x7150033350004037, 0xf230003a1000, 0x97530005360003, 0xc3700010f01002b3, 0x7000197060009650], fw [0x6100001533000, 0x10e4300207610000, 0x10500042510010f4, 0x1002010300066530, 0x10f530019704002, 0x6730000265300126, 0x41001c7630007106, 0x1b763001c10400, 0x1a7620010400001b, 0x1010026764001a10, 0x4003a614001b6120, 0x6530002106004, 0xe740004436000191, 0x400053700001106, 0x10e32001b35100, 0x1b7130010652003a, 0x7120026100000010, 0x60048370002f3400, 0x4d6530006b20001, 0xe420012765000f2, 0x600038330001b714, 0x2b206000534000, 0x17713001a7040017, 0x1050012753001760, 0x20010f0500306600, 0x207630024371004, 0x8360000d370001bb, 0x6100105040049206], fw [0x12642000136500, 0x342500020641001c, 0x6130012106000426, 0x19613001c6530, 0x377600005350001, 0x653002a10100183, 0x7000196530002b40, 0x67200001b4000, 0x1b10000071020026, 0x7620010402000610, 0x2002610400021020, 0x207650017613000, 0x1102004437000001, 0x1003a7140016302, 0x21206002436100, 0x6103001b7650012, 0xb05001a7650010e5, 0x2001761500332600, 0x267600017663000, 0x2103000266100332, 0x7000096420001103, 0x1b751000166100, 0x1a75400001030002, 0xb300001105000066, 0x2004e7600010f310, 0x197640019a05002, 0xa703004326000091, 0x600362500041221], fw [0xe376000d32700, 0x3e100002a653000f, 0x270003e750000c37, 0x600107040001b650, 0x91010002660002, 0xa6140019b06004e3, 0x40002a7120030762, 0x26652001c70400, 0x1c1000010e02004d, 0xb600046260000b37, 0x6002327000007040, 0x176640011306002, 0x6740000a32700071, 0x100093650006101, 0x1c712000f37200, 0x10e010000a31002f, 0x3600037602000210, 0x1000831700101000, 0x19712001a660000, 0x11010010e04003ea, 0x3000003600010703, 0x2c306000010200, 0x2a76100073650015, 0x3700032602000537, 0x20004376004e7500, 0x3e740002c370001, 0xf20700033270010e, 0x3002a6130001701], fw [0x153600037, 0x6130018250004e10, 0x35370003e7600, 0x63200013306001, 0x5010002763000b2, 0x20004eb40003d270, 0x26330000075400, 0x176300007520030, 0x765003a6020009b6, 0x50026b3000007630, 0x15340001c651002, 0x10600327640006b, 0x60000f3760037101, 0x17100003c35000, 0x26b200000b60001c, 0x6020019651001770, 0x4001c1060002b200, 0x1b1060013370004, 0x62400007b6500067, 0x500005330001a106]]
def PTl8 : List ℕ := [fw [0xe21000064100, 0xf500000e310000, 0xf610000765000050, 0x30000e3000007530, 0xf310000e53000, 0xf32000050100007, 0x610000e510000103, 0xe100000f6300, 0x5050000e540000, 0xf5100007630000f5, 0x4000040400004060, 0x6500000403000, 0xf430000f400000f, 0x410000f620000000, 0xf60000040000, 0x40200007520000, 0x7430000740000076, 0x20000f210000b650, 0xf530000e20000, 0xe430000e6400001, 0x5000000365, 0xf100000e4000, 0xe6000005040000, 0xe420000e62000010, 0x1000050600001020, 0x6600000e50000, 0x5020000f6400001, 0x500001040000751], fw [0x64200, 0x10600004010000, 0x4050000e610000f5, 0x20000e410000e630, 0xf200000e65000, 0xe320000f300000f, 0x420000f650000e52]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 4 => PTl4.getD b 0
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | 7 => PTl7.getD b 0
  | 8 => PTl8.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 3996 (Sgen 3996 9 xsT PT) NN (idxGen NB HB HT) id poolT s
theorem z_0 : span (Z 0) 0 0 = true := rfl
theorem z_1 : span (Z 1) 0 0 = true := rfl
theorem z_2 : span (Z 2) 0 0 = true := rfl
theorem z_3 : span (Z 3) 0 0 = true := rfl
set_option maxRecDepth 1000000 in
theorem h_4_0_12 : span (Z 4) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_12_4 : span (Z 4) 4 12 = true := by decide +kernel
theorem j_4_0_16 : span (Z 4) 16 0 = true := @span_join (Z 4) 12 0 4 h_4_0_12 h_4_12_4
theorem z_4 : span (Z 4) 16 0 = true := j_4_0_16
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
theorem h_5_180_4 : span (Z 5) 4 180 = true := by decide +kernel
theorem j_5_0_24 : span (Z 5) 24 0 = true := @span_join (Z 5) 12 0 12 h_5_0_12 h_5_12_12
theorem j_5_24_24 : span (Z 5) 24 24 = true := @span_join (Z 5) 12 24 12 h_5_24_12 h_5_36_12
theorem j_5_48_24 : span (Z 5) 24 48 = true := @span_join (Z 5) 12 48 12 h_5_48_12 h_5_60_12
theorem j_5_72_24 : span (Z 5) 24 72 = true := @span_join (Z 5) 12 72 12 h_5_72_12 h_5_84_12
theorem j_5_96_24 : span (Z 5) 24 96 = true := @span_join (Z 5) 12 96 12 h_5_96_12 h_5_108_12
theorem j_5_120_24 : span (Z 5) 24 120 = true := @span_join (Z 5) 12 120 12 h_5_120_12 h_5_132_12
theorem j_5_144_24 : span (Z 5) 24 144 = true := @span_join (Z 5) 12 144 12 h_5_144_12 h_5_156_12
theorem j_5_168_16 : span (Z 5) 16 168 = true := @span_join (Z 5) 12 168 4 h_5_168_12 h_5_180_4
theorem j_5_0_48 : span (Z 5) 48 0 = true := @span_join (Z 5) 24 0 24 j_5_0_24 j_5_24_24
theorem j_5_48_48 : span (Z 5) 48 48 = true := @span_join (Z 5) 24 48 24 j_5_48_24 j_5_72_24
theorem j_5_96_48 : span (Z 5) 48 96 = true := @span_join (Z 5) 24 96 24 j_5_96_24 j_5_120_24
theorem j_5_144_40 : span (Z 5) 40 144 = true := @span_join (Z 5) 24 144 16 j_5_144_24 j_5_168_16
theorem j_5_0_96 : span (Z 5) 96 0 = true := @span_join (Z 5) 48 0 48 j_5_0_48 j_5_48_48
theorem j_5_96_88 : span (Z 5) 88 96 = true := @span_join (Z 5) 48 96 40 j_5_96_48 j_5_144_40
theorem j_5_0_184 : span (Z 5) 184 0 = true := @span_join (Z 5) 96 0 88 j_5_0_96 j_5_96_88
theorem z_5 : span (Z 5) 184 0 = true := j_5_0_184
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
theorem h_6_564_10 : span (Z 6) 10 564 = true := by decide +kernel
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
theorem j_6_552_22 : span (Z 6) 22 552 = true := @span_join (Z 6) 12 552 10 h_6_552_12 h_6_564_10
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
theorem j_6_528_46 : span (Z 6) 46 528 = true := @span_join (Z 6) 24 528 22 j_6_528_24 j_6_552_22
theorem j_6_0_96 : span (Z 6) 96 0 = true := @span_join (Z 6) 48 0 48 j_6_0_48 j_6_48_48
theorem j_6_96_96 : span (Z 6) 96 96 = true := @span_join (Z 6) 48 96 48 j_6_96_48 j_6_144_48
theorem j_6_192_96 : span (Z 6) 96 192 = true := @span_join (Z 6) 48 192 48 j_6_192_48 j_6_240_48
theorem j_6_288_96 : span (Z 6) 96 288 = true := @span_join (Z 6) 48 288 48 j_6_288_48 j_6_336_48
theorem j_6_384_96 : span (Z 6) 96 384 = true := @span_join (Z 6) 48 384 48 j_6_384_48 j_6_432_48
theorem j_6_480_94 : span (Z 6) 94 480 = true := @span_join (Z 6) 48 480 46 j_6_480_48 j_6_528_46
theorem j_6_0_192 : span (Z 6) 192 0 = true := @span_join (Z 6) 96 0 96 j_6_0_96 j_6_96_96
theorem j_6_192_192 : span (Z 6) 192 192 = true := @span_join (Z 6) 96 192 96 j_6_192_96 j_6_288_96
theorem j_6_384_190 : span (Z 6) 190 384 = true := @span_join (Z 6) 96 384 94 j_6_384_96 j_6_480_94
theorem j_6_0_384 : span (Z 6) 384 0 = true := @span_join (Z 6) 192 0 192 j_6_0_192 j_6_192_192
theorem j_6_0_574 : span (Z 6) 574 0 = true := @span_join (Z 6) 384 0 190 j_6_0_384 j_6_384_190
theorem z_6 : span (Z 6) 574 0 = true := j_6_0_574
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
theorem h_7_492_1 : span (Z 7) 1 492 = true := by decide +kernel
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
theorem j_7_480_13 : span (Z 7) 13 480 = true := @span_join (Z 7) 12 480 1 h_7_480_12 h_7_492_1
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
theorem j_7_0_96 : span (Z 7) 96 0 = true := @span_join (Z 7) 48 0 48 j_7_0_48 j_7_48_48
theorem j_7_96_96 : span (Z 7) 96 96 = true := @span_join (Z 7) 48 96 48 j_7_96_48 j_7_144_48
theorem j_7_192_96 : span (Z 7) 96 192 = true := @span_join (Z 7) 48 192 48 j_7_192_48 j_7_240_48
theorem j_7_288_96 : span (Z 7) 96 288 = true := @span_join (Z 7) 48 288 48 j_7_288_48 j_7_336_48
theorem j_7_384_96 : span (Z 7) 96 384 = true := @span_join (Z 7) 48 384 48 j_7_384_48 j_7_432_48
theorem j_7_0_192 : span (Z 7) 192 0 = true := @span_join (Z 7) 96 0 96 j_7_0_96 j_7_96_96
theorem j_7_192_192 : span (Z 7) 192 192 = true := @span_join (Z 7) 96 192 96 j_7_192_96 j_7_288_96
theorem j_7_384_109 : span (Z 7) 109 384 = true := @span_join (Z 7) 96 384 13 j_7_384_96 j_7_480_13
theorem j_7_0_384 : span (Z 7) 384 0 = true := @span_join (Z 7) 192 0 192 j_7_0_192 j_7_192_192
theorem j_7_0_493 : span (Z 7) 493 0 = true := @span_join (Z 7) 384 0 109 j_7_0_384 j_7_384_109
theorem z_7 : span (Z 7) 493 0 = true := j_7_0_493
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
  refine prove_base 7 3996 9 fT rowsT xsT poolT NN NB HB HT PT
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

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [15]⟩], 16⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_94864__k10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_94864__k10 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (28023258817032628496375371120541898071 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (28023258817032628496375371120541898071 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_94864__k10.upper, PEqualNP.Outside.V_meta_94864__k10.lower⟩
