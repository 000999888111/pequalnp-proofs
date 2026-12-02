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
namespace PEqualNP.Outside.V_meta_126073__k10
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
def fT : BFn 6 := fun x => (11938821883599790592 : ℕ).testBit (tableIndex x)
def rowsT : List ℕ := [0, 1, 1, 2, 3, 4, 5, 5, 5, 7, 8, 8, 10, 11, 12, 12, 15, 15, 16, 17, 17, 18, 19, 19, 20, 22, 24, 25, 25, 26, 27, 28, 30, 38, 38, 39, 39, 39, 43, 43, 43, 46, 46, 47, 47, 52, 52, 52, 54, 54, 57, 57, 57, 57, 59, 59, 59, 60, 60, 60, 62, 62, 32, 9, 33, 34, 35, 36, 13, 21, 37, 23, 9, 40, 42, 9, 13, 44, 13, 31, 48, 21, 49, 50, 23, 51, 21, 23, 56, 9, 29, 58, 31, 29, 31, 34, 36, 35, 37, 55, 35, 41, 42, 42, 44, 45, 63, 36, 48, 53, 50, 55, 41, 49, 56, 61, 51, 58, 63, 44, 56, 61, 58, 63]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0xa5ba63e76f6d9f5, 0x81fc19f858db23d6], fw [0xc70c4dad8b88486, 0x31c31fff62e33218], fw [0xac8af0d74d2f0f8, 0x3e03fe3f8303c3e0], fw [0xfed07e07f00ff10, 0xbffc1fc1fc03fc00], fw [0xf7ef4087dff80a0, 0x3fffe001fffc0000], fw [0xfffffff892d264f, 0x7ffffffe00000000]]
def NN : ℕ → ℕ
  | 5 => 71
  | 6 => 953
  | 7 => 878
  | 8 => 51
  | 9 => 1
  | _ => 0
def HTl5 : List ℕ := [fw [0xeacb3995e54818ce, 0xe46671ffe0f8c3d1, 0xe0df5778e071d8e8, 0xd62fa297d29f10b2, 0xd16628b9d0b52e0d, 0xcf7d0282ca0ebcf5, 0xc813f4a2c7b2bc49, 0xc5bfbf8bc0e22ef7, 0xbd4695b8bb2db65f, 0xb54af27cb52de404, 0xaeb694d6ae619931, 0xadc4d624ab91661a, 0xa0ae56b19f86b01a, 0x9f310caf9b092614, 0x903e571a8f055e24, 0x8c5e165c886da794, 0x88456b418178e472, 0x811dc4c27d8d2ab2, 0x7cbfacd17a9d78cb, 0x756bc3d76f368b10, 0x6b6afcf366f4f3fd, 0x633e0c345db85beb, 0x53aa43ce48cee78c, 0x45ef3be443693d6d, 0x434bc6c53d828135, 0x396046a2361df6da, 0x3087c3692c7a2211, 0x28b17a4a273f3529, 0x253f51762371974a, 0x22ce0afc19dcca64, 0x1802ead60ce20c11, 0xaad0a390a13e793], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffb4adf4, 0xfa3dd011f4375226, 0xef45f58eee244ebb, 0xebc0eba6eb3c1d88]]
def HTl6 : List ℕ := [fw [0x11cb9f4911ca348f, 0x1161b4b3114cd4b1, 0x1147ab4710c620ae, 0x109967281002a4d3, 0xeae642f0e74febf, 0xe3649220e334e9f, 0xdd800bb0dbfd76a, 0xd8f5c060d4b8147, 0xce794bd0ccaaffd, 0xca2e1f30c64fe03, 0xc200a270bdc2cd1, 0xbcd0d0d0b895e63, 0xae1046f097eeb8e, 0x8dfcee208d66e31, 0x889e2a10876978f, 0x86fba6a086db69d, 0x84eab78082de9de, 0x7e0bc200789dc0e, 0x744434a06c44f6c, 0x618989c061694cf, 0x6005e6b0542b8b5, 0x53475a00513c445, 0x4f7dbed04ed217c, 0x48e71f0045cf427, 0x3f4db2d0310ed70, 0x302056402f376c8, 0x2ddd1a7025d9b59, 0x21d27eb021b241e, 0x15af27700f723cb, 0xf1b0cb00ee59cd, 0xb43c6a007962a0, 0x3307aa000304e5], fw [0x260a6fcb256469e6, 0x24a92b7724a1ab05, 0x249e582e242be4c4, 0x233780c922fe9eeb, 0x22cb0ee12235f87e, 0x220f0c2c21b4245c, 0x2170a5ad210a7fb0, 0x20a2e77d1fefde52, 0x1feb850e1fea0826, 0x1fd865e01fac57c6, 0x1f8866ce1e9a2874, 0x1e75482c1e628c91, 0x1e4569081dbb7978, 0x1d9951351d600bee, 0x1d10b35c1cdf239d, 0x1cca307f1cc5f4d3, 0x1c9cec501c6dc303, 0x1c56b94a1c18537b, 0x1bb72c6c1b3d3d5e, 0x1a340dce1977e64f, 0x194eb9b518a81c72, 0x18a063431832b514, 0x17b7358d17906dff, 0x1725e303170818e4, 0x17069c4a1704987d, 0x16ffd99b16eaa23c, 0x16c31f4916494175, 0x15db252a15a273ae, 0x159db0c915669d4a, 0x1476a09e1471a162, 0x144fdde6131d427c, 0x12e388a912ab07c8], fw [0x397b2c3b394dfb9e, 0x3903137638cf21b7, 0x382f9f9636a96d69, 0x3648392b362dd254, 0x36064aea358c5bdc, 0x358be494355d499b, 0x34873852347bdd7a, 0x3420d91233cd71f7, 0x33a80594334d51a6, 0x33423a5b32ac061e, 0x32659e7f323b5c06, 0x3212a16531a13876, 0x318009e331573762, 0x3150071e3127a83e, 0x3088b8d13069ccc5, 0x3053c48d2fe2e94e, 0x2f698bd22f2a180e, 0x2e8266ee2e558f36, 0x2df194472d9190d1, 0x2d89d7a22d6bb69a, 0x2d37864f2d2ede32, 0x2c62900a2c598748, 0x2be1391d2b7e43bf, 0x2b32b5d42b0a68e5, 0x2ad7a1c329db261f, 0x29c78a29293b1f61, 0x288a1c7e282439e9, 0x28060c7b27aeaad0, 0x2737452326f579fc, 0x26f3dd2926d66681, 0x26c93e4426c667bb, 0x26bef6f826150cb0], fw [0x4cf881704cdb0ac8, 0x4c31cbb44c14550c, 0x4b87462d4b1b2e9e, 0x4b08cb234ac4e888, 0x4abe3a6e4a6e5635, 0x4a33c74849d68495, 0x4854a08448546685, 0x48539e8348519ab6, 0x47faf5f7476b5c24, 0x47683361470d5a72, 0x46eab30246c68176, 0x46950c474692d063, 0x465e77534646de38, 0x4614441145ba2d48, 0x458c355b458248ad, 0x4537a986449eccbb, 0x4470da764465f6ca, 0x445363ce44232658, 0x43f80a0143d816ff, 0x439def14432f1072, 0x42552af942121d6f, 0x4203859a41954ca8, 0x418a9fc4418a39ab, 0x4142fba7404aec33, 0x3ffb66683fbe8a1e, 0x3fb388643fac63cc, 0x3ec49a7e3e3de240, 0x3e3496f63dcc2b80, 0x3d36227e3c8854a5, 0x3c20b9823c1725c1, 0x3b4be4083ac0f37d, 0x3ab735ba39849bce], fw [0x5a4957a05a0f360a, 0x59dab4775993427b, 0x598fa3df5926fc01, 0x592302e658e7789d, 0x58deb73658b0be0e, 0x5884475c58469d9c, 0x5841e0175801adbd, 0x579e0acd57959b76, 0x5779ddca5752f188, 0x574c2e0657360af1, 0x56d4347056af611d, 0x56599c40565643bb, 0x564de6ef56291030, 0x5625ad3455fa33c7, 0x55a6596b55279235, 0x54c26828544a0ba9, 0x5423173b54063d0c, 0x53dfdfa45372e961, 0x5301269552e0f37d, 0x52c37cd5529d5c3d, 0x526ef8df525e2b8f, 0x51e683e751d2eb41, 0x51c90d3f50e83cd0, 0x50cac62850c341d6, 0x50ae1b3a509a677a, 0x509848a35090a492, 0x4fd6817a4fa4716e, 0x4ed656d04ead0e27, 0x4e8d6e384e831c45, 0x4e1a05ae4e0f1302, 0x4df7627a4d60ed29, 0x4d5fecf14d3df600], fw [0x69ed34f969b84abe, 0x6919c5fa691127fd, 0x68efb16b68adc3a8, 0x687aac22687559f3, 0x682c90176784dab4, 0x676128f067479fee, 0x6680ea326640fac0, 0x66238a5465a8ab21, 0x656a974c652db8e6, 0x6512505c644cab5d, 0x6429c86463bc06ac, 0x638e07366365b83f, 0x63585db063497dcb, 0x631dcbb462a4399b, 0x622bf701622819a3, 0x61a0c6c661938044, 0x613248356063628f, 0x5fd4d5335faca63d, 0x5fa2715e5f8f2f95, 0x5f3a4c1d5ed6d9db, 0x5ebff8f45e99301b, 0x5db85beb5d7663d1, 0x5cc26f845ca65ad6, 0x5ca4f8dc5ca0796e, 0x5c7fb80d5c6657d8, 0x5c420e4d5c1290ca, 0x5bf6ced15bf47561, 0x5bd964825baf276e, 0x5b7b0c0e5b7a24b4, 0x5b51c9295b4c194c, 0x5ac8ad945aab36ec, 0x5a9f1b365a58cf8b], fw [0x7a842f1a7a65be00, 0x7a64f3e47a6055cb, 0x7a30297879fbc4bb, 0x79ac9356798aa82b, 0x7963007d7954efce, 0x78f9262078ca5229, 0x78c8273b78a79989, 0x78812d1b787c2b35, 0x784f2c9e783ec6c6, 0x78221c0577118e02, 0x76e6198c76b76c17, 0x76610a877634b8c7, 0x761bbc9475c7848f, 0x75b4edef75a57197, 0x7517cc1274f2a27f, 0x73ae484a73a22d32, 0x734e4fc9728ffde0, 0x70cf0ea870c9af7b, 0x70c2d8e170a035ad, 0x6ff577e96fedac9e, 0x6fb2166e6f63ba7c, 0x6eeb3a5a6ddaf792, 0x6dc401d16d6de001, 0x6d6dbbbb6d30475a, 0x6d3011fb6d0c98ae, 0x6c36fc916c35a265, 0x6c0da4776c08b316, 0x6bc846ef6bbc7892, 0x6b375b4e6afd39b8, 0x6af3dff66aae9cc5, 0x6a8cd9716a3d9e59, 0x6a1637ba6a110694], fw [0x8e91aec18db3c688, 0x8d43d10a8d299c15, 0x8d1ef26d8cc99f24, 0x8ca8a2a78c8b2bff, 0x8c8970f88c844145, 0x8c5a4b8a8c18cd6f, 0x8bcd10248ba89798, 0x8b1e2d268ac98af7, 0x8a2e835e8995f78a, 0x8973bce788e9cdf3, 0x88da4718881b4f62, 0x879dc61e876bf22a, 0x86420136862576d1, 0x857cfb6c8540ac9b, 0x84c4e9d8844eedf2, 0x844bcfcf843c5377, 0x841906c1840a7683, 0x8407693c8326ce02, 0x8308958082c69210, 0x829d6796827b75be, 0x82382ebc8206480b, 0x81e8e0c481e8d163, 0x81e769b381b0476e, 0x819a8c99815542c9, 0x81101509809a85ca, 0x7f459a487e169183, 0x7dfa9c5c7df6c25e, 0x7de938c47db4d6bd, 0x7da0a7c57d362e44, 0x7d03630a7cc59209, 0x7c874b467c5e1deb, 0x7c04c1e17bdad261], fw [0xa02abec29fb1356b, 0x9f53c2dc9f1291dd, 0x9ee46b9a9e803db0, 0x9e7d14349e64f97a, 0x9dd39cf49dbc4d42, 0x9d82a49e9d57b3fe, 0x9cec386b9c845d87, 0x9c5566899c4a3bf1, 0x9c337b5e9c1a9213, 0x9c0dd7ac9b5e08cd, 0x9ae8fae99a95169d, 0x99f4187699e7c18a, 0x99d82c4398ff4f5b, 0x98e1d8b398d59238, 0x987050c298041be1, 0x97eb0ab197cdec6b, 0x96d8d5be96a82d8d, 0x9699a5ec968ab6e5, 0x958983c79555fe8b, 0x9521723594d43652, 0x94bbd9ce9492373d, 0x94550b7c93581e6a, 0x92fb6e9e92acbcdc, 0x929e4b1c928f4634, 0x9255e6d092538a0e, 0x922c4e0b920e4cc6, 0x91fb2a17917d61db, 0x9116852590ef8713, 0x90ebd57090dcacd3, 0x907fc2a4900cfb2d, 0x8fa408498fa111ba, 0x8f723f5f8ecb8152], fw [0xb74d2ddcb7282ee6, 0xb65ed3a3b6528f85, 0xb628e884b58955b0, 0xb555900fb5381967, 0xb4e9f971b4dd41e4, 0xb438146db34e6dd9, 0xb2d07c1fb28a0cb8, 0xb25450bcb2533a5f, 0xb0f74c0bb0f3242f, 0xb06b0059b00f6e3c, 0xafd26f48af479e95, 0xaed27fe6aec1a0a2, 0xae471d6badb3e9f4, 0xacfbdb5aaced0dae, 0xac885a83ac56d0ce, 0xac01550dabeec8b2, 0xab831a4bab48c6f4, 0xaac7f5a5aa45496a, 0xaa0ac8f5aa07f2b1, 0xa9ea246ca99c2ed7, 0xa923c3caa8bc8d2e, 0xa8872d2fa7ce79be, 0xa796313ba778ba93, 0xa768becda6f7c125, 0xa6beae2fa6a13787, 0xa696c7dfa664ce4b, 0xa62759eaa58cf8c4, 0xa4678c61a44a15b9, 0xa4138938a3ad5e19, 0xa334b0e9a20fdb1a, 0xa1c883b9a13b8d68, 0xa0920bf7a04732c4], fw [0xc50ea7f6c4c2a88c, 0xc4668417c4490d6f, 0xc4441f92c3eb4d55, 0xc3c838f6c3a2ed47, 0xc390c1b7c3223516, 0xc2c9f1dfc2a95845, 0xc29a2866c28fd049, 0xc2818b74c27cb1be, 0xc2327d1fc1f77341, 0xc1e54fb9c1d1a5b2, 0xc10dccadc0c89d15, 0xc0c50166c0957e82, 0xc083e96bc07bcbf1, 0xc06f9978c06672c3, 0xc051d365c030ec51, 0xc01375a9bffea784, 0xbf83b04bbf516e77, 0xbeda367fbed9e6f8, 0xbeb6aadfbe3e5cb4, 0xbe1380c3bd99c37e, 0xbd65cfa8bd26377e, 0xbcd0c474bc9c32a0, 0xbc82c52abc77cd81, 0xbc74527abc6b2f5f, 0xbbc4d884bba8228e, 0xbb8aabe6ba42ec03, 0xba4073b1b981a8f1, 0xb977b2e0b95100c0, 0xb9338a18b8aba787, 0xb8a03815b8875479, 0xb82a34b6b7d7379c, 0xb792f3b0b760fc39], fw [0xd672eb70d5f7410c, 0xd5f252d4d5e15868, 0xd54b913cd4bc0bee, 0xd4462f00d4077457, 0xd3a01f3ed375e869, 0xd349c8c4d3440459, 0xd31196d6d2b4f0d4, 0xd1df0e30d1c547a9, 0xd18e5b4cd177c0fb, 0xd01ec0b5cfe1d454, 0xcfa4ae8dcf2c6062, 0xcf209f2dcf06341d, 0xcef1324dced399e1, 0xcea42493ce3b2ac5, 0xce1936bbcdc79ee7, 0xcd70c8d8cd527203, 0xccaa62a3cbea766c, 0xcbe928efcbccffc4, 0xcb252e7ccb034149, 0xcaf9fda6caf71a03, 0xcada58aacac1eba2, 0xca3f046eca370e60, 0xca218dc6c99b3898, 0xc9920721c8fbeac4, 0xc8d580a6c8b809fe, 0xc8a6e8a0c8a530a9, 0xc859a03ac7ffd285, 0xc7671304c759f96a, 0xc719f57fc716b8e6, 0xc6a4c8f6c675a1f9, 0xc6656bcec5e438be, 0xc5cbecd0c5a20db5], fw [0xe5b3e662e5a5d840, 0xe5966fbae5297728, 0xe5274e12e4f9b7a7, 0xe4d9f4c8e4cdac09, 0xe4b03561e49b7012, 0xe48e22ece3919eb1, 0xe3249f24e2f44f27, 0xe2b0c3b7e297607d, 0xe26af10de2444e44, 0xe22b280ee1aea712, 0xe1adf9c6e157ae59, 0xe1465db1e11f7181, 0xe0bf58e0e00ea2db, 0xdfd40640df2b8648, 0xdef5db89debf9ed8, 0xdebb6107deb5a295, 0xdeb0b4b8de48dd93, 0xdd674715dd5a31ad, 0xdce946e4dcd01c84, 0xdc73f754dc3adb61, 0xdc35838cdc06c4f6, 0xdbd8958fdbceea08, 0xdb55214bdb1946e3, 0xdad307e9da9ab54e, 0xda800acfda20d667, 0xd9e5780fd93f6eb5, 0xd8e33374d8dd8b9d, 0xd8c5bcccd844c35e, 0xd84338e5d7e2f1b3, 0xd7a62cf3d7a2b30a, 0xd792cca4d702ee72, 0xd6e0e7a0d6920862], fw [0xf3e7fd1af3ce8dad, 0xf388e238f36b6b90, 0xf3653714f33251f2, 0xf27aff92f25acee6, 0xf2116b6ff1490de1, 0xf11ef7ebf1073686, 0xf0c9a559f0c209ee, 0xf09e70b0f02a4fe1, 0xf003ad18efe98ef8, 0xefd9ff50ef49a215, 0xef1064adee954d7e, 0xee7560feee429170, 0xee230c10ee1c1f41, 0xedf9d8deede2164d, 0xed945dd0ed1d46e3, 0xecf524c7ecd7ae1f, 0xecb0abb5ec7530e9, 0xebb0fda3eb9b7e01, 0xeb7aa8e9eb6a5894, 0xeb2f2d83eb26ce75, 0xeb199081eae98997, 0xeae60d14eac4b519, 0xeac4a5c2eaa72f1a, 0xea9e02f9ea85701c, 0xea808c51ea3ec185, 0xea335628ea30e1ad, 0xe9e91ca2e9d42b16, 0xe992c150e8821da4, 0xe7726b09e6a80548, 0xe6a29248e6851ba0, 0xe63ae74be63994ea, 0xe6338315e60ffb38], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffb58a2a, 0xffb4adf4ff49d470, 0xff411ed6ff3b43e9, 0xff291346ff1cca87, 0xff0b5124febdcb11, 0xfea1a4fafe8a57b6, 0xfe50b2d8fe409356, 0xfe0e4657fdc19364, 0xfce9fd08fce67efb, 0xfcbf4b86fcb9edf0, 0xfcb541b8fcb30121, 0xfc9a071ffc980352, 0xfbfa0bcffbf9910a, 0xfb8c06a7fb6e8fff, 0xfb506a28fb4e9246, 0xfb311b9efb0e775e, 0xfab738b6fa215d47, 0xf9d7d995f9c4efcb, 0xf9b7c993f8ee8c57, 0xf8763e2cf85be945, 0xf83e729df82c725f, 0xf81ea594f7fe2059, 0xf7eab7b1f7c2a432, 0xf760a7c5f74975d4, 0xf67ce260f6528551, 0xf5bade96f573684d, 0xf519a5c0f4ae3cf7, 0xf45f45acf45dc912, 0xf441cf04f425c092]]
def HTl7 : List ℕ := [fw [0x132ff8791317bc50, 0x12d6f7e712d06121, 0x12ab07c812a0f8d6, 0x1166c85f11378ceb, 0x105c2f69103ca142, 0x100a601c0fb8db6d, 0xfa6b63f0f576cf6, 0xf0fa6910f0a0f6e, 0xeae642f0e49782a, 0xdd800bb0d94a18b, 0xd526cd50d4e3a6e, 0xd17b71b0ce794bd, 0xccf4a3d0c2e3b57, 0xbbc323d0ba8dab2, 0xb354f890b16e7ab, 0xaf0b8650ad6f723, 0xab9807b0a3d41b3, 0x9db430d09c62e40, 0x98ab37409125899, 0x84eab78083ea92e, 0x7c9d6710744434a, 0x6bda815065d398c, 0x5827fd50513c445, 0x501bb4704ff75ef, 0x4ed217c04401607, 0x359ca2f02fb2dab, 0x27d426e027858b6, 0x1ec55c201eb3262, 0x1bf0a3401b0f29d, 0x13cfcab0104b0ec, 0xf1b0cb0045b191, 0x2a45af000304e5], fw [0x231ed2bb22954825, 0x226c5c21225543de, 0x2216feee21d68480, 0x21c52fa121b8be9c, 0x21b4245c216b446b, 0x21602bc12129a86e, 0x203cc4a41ffdaa3f, 0x1f0909f31ed286a0, 0x1e74270b1e4fbd4d, 0x1e1b8e3d1dfde0c5, 0x1dee4ed61de06a1d, 0x1dc9bef01dbf778e, 0x1d600bee1d2d04d5, 0x1cca307f1c93f442, 0x1c70da611c5363b9, 0x1bd142de1bc4d7b8, 0x1b0d99421ad715ef, 0x1977e64f196be67a, 0x18b5e41e18986d76, 0x186414d118469e29, 0x17e4a20a17c136d0, 0x17ae847417069c4a, 0x1704987d16a87e93, 0x168f33c1166b18dd, 0x160d8b6315db27b6, 0x15db252a15a7ef23, 0x15a42c10159db0c9, 0x158a787b15716bd0, 0x1553f5281534281f, 0x15261268143811f3, 0x141725ac13b99aad, 0x137210da13567967], fw [0x358c5bdc34101363, 0x33b368e23338349b, 0x3314de953305029c, 0x32b3334f324078ce, 0x3192b3ca317972fb, 0x315ffe5231573762, 0x31364cbd306e75d0, 0x30304a5330198a22, 0x3014a2b23012d3ab, 0x2ff70da12fe33431, 0x2fc08a4e2f98d063, 0x2e262fd32e0ae12c, 0x2d8c12632d89d7a2, 0x2d033c6d2c8d103d, 0x2c3f580c2bfe65b9, 0x2b5667d12b32b5d4, 0x2aaef8932aae2c05, 0x2a9181eb2a2f991b, 0x29b61d632990a1b2, 0x298cd6dc284409ad, 0x282916ff27f686f5, 0x27d6959e27cc3c88, 0x275efb9527374523, 0x265913b126321bb6, 0x26029d6225d1f531, 0x25833923252615a1, 0x251fec64251012fc, 0x250152a1246e20bc, 0x2459c5d02445144e, 0x242af793241c516f, 0x240d80eb23d9d1f2, 0x23838f6b23638ae4], fw [0x4b9201424b7cdbb1, 0x4b18b6c24a9f5a28, 0x4a7f68d14a5ddaef, 0x4a4d08d54a1bb656, 0x4964671348d896ca, 0x48c194f44875c64b, 0x47fe52f447c55a35, 0x46642b3045786ebe, 0x456e3867456427e5, 0x44fe171144c62443, 0x44c42d5644050be6, 0x4376d5734355c335, 0x429ce9b14256f192, 0x42552af941bf9c91, 0x41bb398d417aa613, 0x4172c7b6415c797e, 0x4142fba73f607a24, 0x3f43037c3f1a429c, 0x3e97c1cd3e7a1611, 0x3e06cb283d05c438, 0x3cbb7a9f3c20b982, 0x3c0d1d973befa6ef, 0x3be886f13bde25dd, 0x3bd7d9913b6ba6c0, 0x3af45feb39916523, 0x392e88ad38ec520f, 0x3893c11c386b6add, 0x384cff4337ea931c, 0x3785684c3706c56f, 0x36bff8df36b8e205, 0x3667353136643c3b, 0x364ebd803595f472], fw [0x610d8c8760a6710f, 0x607e8e146009d6a9, 0x5fe62b855fb8459a, 0x5fb39b4a5f58f2de, 0x5ebff8f45ea429e3, 0x5df7fe9e5dd8b578, 0x5c7800ec5bf6ced1, 0x5bb82a995b91591e, 0x5b63dd595b5d822d, 0x5ac385e15a808166, 0x5a630abe5a155241, 0x5a0cbc2459f4396b, 0x59af98a2599e3b54, 0x59761938591942ff, 0x5897477d57c25034, 0x5767b48857459a33, 0x571ef76a56ae8f11, 0x567317da565c3c15, 0x5652807a563509d2, 0x55f7d80e55da6166, 0x559df152551092ba, 0x54bf4c9f54507584, 0x53a5e2ce532386b9, 0x5226ccb1521eddf4, 0x520abc9a51d1213e, 0x51365b98512163ba, 0x51152209509a677a, 0x501293224df8cbc5, 0x4dbddc9a4da065f2, 0x4d9e23594d694713, 0x4c6edcab4c50c227, 0x4bd5295b4baf77ea], fw [0x715bf63470eebc54, 0x70c2d8e170a19ef8, 0x708d0b617077c39a, 0x706f94b97046f68c, 0x6fe89a766fc7184a, 0x6f5ec6136f156ff4, 0x6efc066d6ede8fc5, 0x6eb37f8a6e8f8321, 0x6d6dbbbb6d3011fb, 0x6d22fcb16ce959eb, 0x6cac24066c8ead5e, 0x6c474ba36c35a265, 0x6c203fbc6c085e1a, 0x6bf64c156bd8d56d, 0x6ba2f0be6b375b4e, 0x6afd39b86ac187c7, 0x6a1106946a0a72b8, 0x69d8f4b2699a017c, 0x695bf3d268efb16b, 0x683356ac6829f051, 0x680cfb18674f5993, 0x67479fee66a251b8, 0x6680ea326638be04, 0x662447d9661b0412, 0x65fe966865e970d7, 0x656023cb64814386, 0x64526f51645204d5, 0x6424a80964003588, 0x63e19c36639c9760, 0x6244d32e620abd18, 0x61b014ac616dd99e, 0x61440fda612f3168], fw [0x85902ea88489b4ed, 0x843c537783a6d76f, 0x83586c05835068e9, 0x834b1b65833af55d, 0x832beee582df98ac, 0x82c570dd829557da, 0x8282752a8232931f, 0x81d2ce4a8127535b, 0x80f56584806e4f0f, 0x803257467eb6494c, 0x7e37226e7dfa9c5c, 0x7cb8ac327c72de5e, 0x7c4fcea37c4547ff, 0x7bcc6b0a7baeb2a1, 0x7afeb7507ab4430b, 0x79fbc4bb79ee2631, 0x79d52a2d79b5fbf4, 0x78d1784f78b401a7, 0x78a04e0678915057, 0x786460a4785d213d, 0x784f2c9e77ae88b3, 0x77118e02770d343f, 0x76efbd9776dad32a, 0x769fb745764b194a, 0x763c7e87761bbc94, 0x760d3ed675f2b580, 0x755766e57557629d, 0x7517cc1274cf9fe4, 0x7461b08c740ad07a, 0x72c7a84c725e83a4, 0x7211ce2571d11e09, 0x71ad0aab71920110], fw [0x96413c34960caca2, 0x95caaab5956b4c76, 0x950b386e94d43cc8, 0x949a6831943d44af, 0x93fd3b85932f3239, 0x932096cd929e4b1c, 0x91b9763f915c52bd, 0x915a33e6910fc7bd, 0x909ef7809041d3fe, 0x9019ece98fdf95d4, 0x8f76bfed8f487432, 0x8f31b4d08f10a8a3, 0x8e6e835b8e528f70, 0x8e28066c8e0dee49, 0x8dc9b9928d8e6ca8, 0x8d4df3728cde5b57, 0x8cb986d58c6afc92, 0x8c10881a8baa1d9e, 0x8b8ca6f68b394d61, 0x8b1e2d268b1bd6b9, 0x8afc9adb8adc29df, 0x8ad4b1e28ac65d74, 0x8abeb3378a97992d, 0x8a45c9e089c05c44, 0x8983ae8a894b24eb, 0x88be162487be31ca, 0x87a93e4e87a3f09e, 0x8789a432875320df, 0x875175ae873cc40d, 0x872a16b986fb4284, 0x86d678c5868ddcf2, 0x867b756f86456a93], fw [0xa6061004a5f93c1c, 0xa5d4c218a5c24076, 0xa5886bdfa52b485d, 0xa4eabd6aa41d35e7, 0xa41b292fa40762fc, 0xa32aab4aa31a1851, 0xa301942aa2b25d1f, 0xa2939b9ca211ff62, 0xa1eea131a1db5842, 0xa193f8c5a12e8947, 0xa11ac2aca0fa7218, 0xa0f6c595a0abc84c, 0xa0920bf79fd8f936, 0x9f85134b9f679ca3, 0x9f547dcf9f493c2d, 0x9f3be2419eb7bd40, 0x9e6d22e99dc5012b, 0x9da78a839d2df17d, 0x9d107ad59d01ed00, 0x9c90ada29c8d64fd, 0x9c5566899b873013, 0x9b4dcb7c9ad683a2, 0x9aca470f9a2066c8, 0x99e790c99959fd51, 0x9939b596992ff5b7, 0x982ff2159821a7b7, 0x97b11dfe977e0d11, 0x977b4086977a766a, 0x97625a3c974b98a1, 0x97480776972b5e96, 0x96f189ff96eafb73, 0x9694667d96874166], fw [0xb95100c0b9338a18, 0xb9301499b8d974cc, 0xb8c1c7f9b86aae01, 0xb84844bdb83640e1, 0xb8141fa9b7a33958, 0xb7926cccb77d0ffb, 0xb6fae2f4b6f9bc48, 0xb6a045feb6193d30, 0xb614d1e1b5f75b39, 0xb555900fb5381967, 0xb519658db4fac760, 0xb45c5edbb3a63821, 0xb3819f4ab34e6dd9, 0xb33cea6eb2c7d2a4, 0xb1422f33b117568e, 0xb0f74c0bb0e50423, 0xb0b39311b0986482, 0xb0961c69b0373fdb, 0xafd26f48afb004de, 0xaf64ad9faec1a0a2, 0xae66c747ae1bf52b, 0xadfe7e83adeed2a6, 0xadbb1d2cacfbdb5a, 0xac9d2df5ab831a4b, 0xab3d4fe9aa2f72fd, 0xaa27b944a9e59740, 0xa9df796ca97d3dc9, 0xa8e62e1ba8885278, 0xa859de5ca8360b24, 0xa796313ba778ba93, 0xa7261bfba6f7c125, 0xa68f0c4da61ca21d], fw [0xc8343589c7d98d1d, 0xc7d876acc75acbf0, 0xc72f1110c7204b7b, 0xc7018fe1c6e19075, 0xc6d9c3f7c698d3a0, 0xc66863bcc6394650, 0xc5d4c087c5c68fa1, 0xc5aa675dc56ff09c, 0xc50ae989c4ba41c8, 0xc482a229c46d9906, 0xc44806abc3db238c, 0xc3cb615fc2ba08cf, 0xc2b36f1ec2a954f6, 0xc1e54fb9c1cd0e7f, 0xc1332981c1303cf7, 0xc115b2d9c10dccad, 0xc0eeee4dc0c637a1, 0xc095499cc0873178, 0xc075cde0bf9f91a9, 0xbf75ecb1bf5497a9, 0xbf372101bf1e50a9, 0xbeb6aadfbeaff8a6, 0xbe73f822bd912cf9, 0xbd8b31a3bc9bf4de, 0xbc6bcfafbc292c18, 0xbba8228ebb8aabe6, 0xbb7a7c00bb218759, 0xbb067c40bb0410b1, 0xbabdd85dba982724, 0xba90076eba852327, 0xba14ade1b9d431c9, 0xb97975dcb96453c4], fw [0xd98d5007d8bda514, 0xd8a02e6cd7a3c1b6, 0xd7a1bde9d792cca4, 0xd78900f1d782b1ff, 0xd7653b57d7463e55, 0xd6e0e7a0d6d811db, 0xd6d56e18d6d4bdf8, 0xd6784a96d61c9de0, 0xd5ff2738d5f7410c, 0xd58630e4d570a5d7, 0xd5422e4ad521edfd, 0xd4acc176d46bcf23, 0xd3a01f3ed2eb0c7c, 0xd22356d2d20bb796, 0xd205e02ad18d2dc4, 0xd18ac033d063f05f, 0xcfa4ae8dcf2c6062, 0xcf28fd4acef48cbc, 0xceef9bcbce08a6b5, 0xcdc2e92bcd84ba29, 0xcd70c8d8cd1ca9c4, 0xcceb661fcc623675, 0xcc079f6ccb7326d5, 0xcb1dbf6ecb0cd447, 0xcb02b18fcaf24198, 0xca944451ca3f046e, 0xca259a1dca218dc6, 0xc9c9a21dc989f1ac, 0xc96c7b04c943fae2, 0xc94363f0c8ebd0e4, 0xc8b5e5c5c8b5b279, 0xc8aa2e0ec86b13a9], fw [0xe9f816abe9e057ba, 0xe96121e2e900077a, 0xe8eee94ee8ca1234, 0xe818c3cfe7d46a8f, 0xe6b0a15be6743492, 0xe65da441e63994ea, 0xe5732da2e4f26d17, 0xe48e22ece475e1b2, 0xe3dff59de3d9102a, 0xe37aee54e35bf025, 0xe33aee9de3249f24, 0xe2f9bb44e26ec070, 0xe25149c8e21ebfe4, 0xe2061e23e1d4da7e, 0xe1844214e17e2f8e, 0xe0e3cccfe0ddbb7c, 0xe0838a8de01eaf69, 0xe01b2209e015ae1f, 0xe00ea2dbdfe0f0ec, 0xdf7db8b0deb5a295, 0xde8dd915de3d9225, 0xde234f33ddfacb83, 0xdddb9370ddd80124, 0xddab0108dd6755eb, 0xdd674248dce946e4, 0xdce85c1edc113ffd, 0xdbdef9a3dba89ab4, 0xdb8471a2db8247ff, 0xdb2c7ba5daddb1f6, 0xdad307e9da800acf, 0xda31fe90da150bbb, 0xd9c74c1cd9a3b627], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff1cca87feff514f, 0xfdab0ea3fd8bd2ad, 0xfd1b0270fcbddeee, 0xfc546cf6fc4fb3c8, 0xfb8c06a7fb6e8fff, 0xfa096593f9b815e2, 0xf97aa181f91c477c, 0xf7c93bfef7b037d4, 0xf687f880f6275628, 0xf56ea0d0f53a2114, 0xf480bdf6f47a325e, 0xf35573ddf33251f2, 0xf30cc392f28b54e7, 0xf27060bdf2172e5c, 0xf1d1d07df17a275a, 0xf14f9d12f1156671, 0xf0c209eef08b6aef, 0xf06bbc5eeffe5cad, 0xee873c77ee26fd0e, 0xed34433bec727550, 0xebcfdb40eb8e2146, 0xeb213402eab32d5e, 0xea933c07ea75db83]]
def HTl8 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffcbddeee, 0xf30cc392f1d1d07d, 0xf06bbc5eec727550, 0xe48e22ece3d9102a, 0xdb8247ffd9a3b627, 0xd5f7410cd570a5d7, 0xd3a01f3ed063f05f, 0xcfa4ae8dcb02b18f, 0xca3f046eca218dc6, 0xc86b13a9c1e54fb9, 0xb9d431c9b8141fa9, 0xb77d0ffba5f93c1c, 0xa5886bdfa52b485d, 0x9da78a83932096cd, 0x915c52bd8adc29df, 0x894b24eb86fb4284, 0x86456a9374cf9fe4, 0x70a19ef87046f68c, 0x680cfb1865fe9668, 0x59af98a2565c3c15, 0x4a7f68d144fe1711, 0x3e7a16113c20b982, 0x384cff4336bff8df, 0x3305029c32b3334f, 0x2ff70da12fc08a4e, 0x252615a115db252a]]
def NB : ℕ → ℕ
  | 5 => 2
  | 6 => 15
  | 7 => 14
  | 8 => 1
  | _ => 0
def HB : ℕ → ℕ
  | 5 => 0xeb3c1d880a13e793
  | 6 => fw [0xf425c092, 0xe60ffb38d6920862, 0xc5a20db5b760fc39, 0xa04732c48ecb8152, 0x7bdad2616a110694, 0x5a58cf8b4d3df600, 0x39849bce26150cb0, 0x12ab07c8000304e5]
  | 7 => fw [0xea75db83d9a3b627, 0xc86b13a9b96453c4, 0xa61ca21d96874166, 0x86456a9371920110, 0x612f31684baf77ea, 0x3595f47223638ae4, 0x13567967000304e5]
  | 8 => 0x15db252a
  | _ => 0
def HT (s b : ℕ) : ℕ :=
  match s with
  | 5 => HTl5.getD b 0
  | 6 => HTl6.getD b 0
  | 7 => HTl7.getD b 0
  | 8 => HTl8.getD b 0
  | _ => 0
def PTl5 : List ℕ := [fw [0x1d253000a24303, 0x4b3100233231020f, 0x3010302213021720, 0x4000d21000ee3100, 0xc73130270204030, 0x630101dd24203632, 0x10046203038a310, 0x8d313008831401, 0x55103022220402d9, 0x2130313210017e24, 0x1017624200e73010, 0x57314015574001b, 0x521000fd21401551, 0x201002010141301, 0x165201023620400, 0x77210015e20400c3, 0x204027131000f531, 0xb521001262100, 0x1de23200e5204008, 0x8320019821401551, 0x4018a2010155b23, 0x155101034130100, 0x97310025c312026e, 0x3020155100019235, 0x201cc21002e82010, 0x2f230103b8201015, 0x6351028f20101b73, 0x23020731002e6223], fw [0x342100045301003, 0xc242002820402c92, 0x100242420263301]]
def PTl6 : List ℕ := [fw [0x89205008632101, 0xe5312001b2240223, 0x2160077103020035, 0x1a5321002f0000, 0x15f10001d7350006, 0x5642002d0000153a, 0x302132210234232, 0x28000007710500, 0xcf204010c3210176, 0x3210065104024036, 0x1435100962410, 0x16d3310286330006, 0x5101005d10300362, 0x5100546130051231, 0x14330002132100, 0x6510501863140016, 0x82251005410, 0x1004423203203030, 0x287200030340001, 0x20000269212000f0, 0x5d1050034221, 0x233321002025201, 0xbd101001f2410175, 0x3210065103005410, 0x2003623201621000, 0x1f41000003000036, 0x3204004a105013f3, 0x21024b2040000000], fw [0x17d100025ba0200, 0x30330028024000bf, 0x104018ea0100d220, 0x60217a12004a1000, 0x30410002ac205007, 0x700001ec21002482, 0x500bf105019c210, 0x16872001de31500, 0x3b100004b2320000, 0x10000df10101c222, 0x1004234001d43130, 0x2d1000314206000, 0x5210009d210003d2, 0x31001b23000c8221, 0x28432100b410501, 0x89a03034d100032c, 0x204012c313010236, 0x5d00000c22630, 0xc340009264200f, 0x8206005033001152, 0x50016522100b4b42, 0x22202005300000, 0xcc23200b41030030, 0x3600092104000310, 0x2bc340004a0000, 0x16eb5202aa221001, 0x6100034e20500776, 0x3200bf102003b000], fw [0x19564100e823101, 0xd910000a934002a0, 0xb02029b340023032, 0x1010a103036b2040, 0x1a30100e5100003, 0xd240010136002633, 0x41010d2420123240, 0x1f6321031730302, 0x7d3500054b5001fe, 0x32100a120402d436, 0x2b034003072040, 0x2f1010000105013, 0xd3600004250000fa, 0x2001042510150205, 0x2a820501e735001, 0x933001192210105, 0x2320057340003922, 0x80232004a1010, 0x2b032100b034000d, 0xf10502a723200bf7, 0x5100a0000016e723, 0xb635001cf25001, 0x626210137100003f, 0x3320206203006c24, 0x3003ba4100920000, 0xbf64200dfb4300d, 0xf10202a8204000e2, 0x4001c83320314204], fw [0x6c221006a21501, 0x53b5301531040132, 0x1000200330011624, 0x1005d104004e2230, 0x170206015a101013, 0x7102034220400c63, 0x6100541050053104, 0x29635002de10001, 0x5f103010b241004a, 0x104023931002de62, 0x116210014d2210, 0x159232019774000e, 0xf3100357340004b2, 0x1001f6340004b215, 0x137b53000060301, 0x3710400b23210016, 0xa41015310201cf22, 0x1015a602004e2100, 0x10d221010a642013, 0x4204016110000ff2, 0x31003d23000cf205, 0x2f104017436001, 0x79210010a104021f, 0x25000a2321002810, 0x400d03210242a210, 0x2922030017201013, 0x710101d975001b92, 0x5000a61000030350], fw [0x7121300f536101, 0x20304010e214019a, 0x22100ac321015f10, 0x5002b23200c23120, 0x9b2250003103008, 0x2140168101015a1, 0x401293300000104, 0x16e100011135101, 0x6810501232210199, 0x33000a0a20009321, 0x5016a315005f2140, 0x10a1000238340030, 0xe1000197103015f1, 0x200df1000339340, 0x9340015a10502, 0xd775101113410077, 0x104006c225006a21, 0x300de21201891010, 0x802160168b23026, 0x23500168104004c2, 0x24004921400b7221, 0xde362003821001, 0x8120300dd3610053, 0x631015f104015136, 0x6710401632410, 0x15a103014b314002, 0x21201b734000eb3, 0x6001212420260321], fw [0xd5343019764300, 0x1825001aa1020099, 0x21002ea250008823, 0x1007c21502813050, 0x1523520197104005, 0x520200fa231002f1, 0x2007b2320150206, 0x2d103014735101, 0x3b36102507300189, 0x10201ac221019c21, 0x40197105010f3610, 0x314205018a321000, 0x6350017d623006d2, 0x32001671200bd332, 0x13b35101f474001, 0x7d102012c3520169, 0x305012b351016873, 0x10016103002b2100, 0xe20301a1203011, 0x3240005b21300121, 0x3005a2320075221, 0xf10300fd36200, 0x9321301c62210064, 0x2100076350017d10, 0x5012b341013c3400, 0x15f653017a213019, 0xd2200189b5301891, 0x40030221015a642], fw [0x24210000c322102, 0x82510012b0300be, 0x216001e301002a23, 0x201b735001681000, 0x14c22102de101000, 0xc360003e33000603, 0x60002a2100316330, 0xcc312034c30400, 0xa423200ba2210153, 0x100032f20500d135, 0xaf21500143010, 0x22b250003236000f, 0x2343004020200671, 0x2015310100e5104, 0xef33200df10400, 0x9f2250100202003f, 0x301023d340015921, 0x4001e361002e2600, 0x1aa641006e231001, 0xb321027d330000e2, 0x23004d1020039321, 0x3d20201aa10401, 0xa160300972210014, 0x361011e321007d22, 0x1015b33200ad2030, 0x127360002b21500e, 0x5a1301ea251003b1, 0x30195720009e301], fw [0x1aab50005736001, 0x321040244b42007e, 0x2210334a14005b25, 0x2005a251018a2300, 0xf1221034a33100e, 0xe23101af2040092b, 0x51003e32000fd302, 0xa421400d220402, 0xce24000963400245, 0x100012325001de30, 0x5005f23202e23050, 0x77b41018910001e, 0xa241002d73000372, 0x51006b360011c321, 0x22c241005922101, 0xa622500c2303010e, 0x340019f330009135, 0x5410000552210, 0x4c231000e250004, 0x9232010a10501a02, 0x15007632101eb221, 0x1d9720006c22000, 0x2b216031810100a4, 0x21000dfa21005db4, 0x1018c21501a11000, 0x18420400c1221011, 0xe24000c3226004f3, 0x40003d21200f8204], fw [0x125242018233201, 0x192300149250025b, 0x10400a4216015c20, 0x40266105011f2410, 0x197410125231016, 0x7340025064201412, 0x1300ad2210161105, 0x23d3500266a4102, 0x521040045304025b, 0x1050250104000d22, 0x100e510301122410, 0x266b42026610300d, 0xf103014926001013, 0x5000423210016750, 0xd323024510402, 0x501050244103013e, 0x2140020203011524, 0xe22101363600, 0xdc2600106241014, 0x924001da22402451, 0x500503020244105, 0x94221030625000, 0xa04006d26100a6, 0xb420044210025010, 0x302e9205010a1010, 0x31f203003d250013, 0x710500a0b41013e2, 0x1500f820500f1203], fw [0xc32101f333000, 0x19a0201371030101, 0x321007f221007a31, 0x4026c00001543310, 0x483430146232006, 0x62020150204011b2, 0x2000531010151350, 0x261000003ba5203, 0x32350029d3500062, 0x31401aa105017d61, 0x400b8210002e2500, 0xfe2210252000001, 0x210000e622101702, 0x50147310007b210, 0x10e21201a110200, 0xc6332015224102ba, 0x2120089204005031, 0x3019710202b42310, 0x185321002631300e, 0x6340004331302440, 0x18e10200ba250, 0x26d653026c64200, 0x19a520189105004a, 0x75000b0360026d10, 0x5026c104015c2030, 0x2bf203003b750017, 0xd1010019101025b6, 0x4300a531000d0303], fw [0xe5a14016e10300, 0xb134300ae332010d, 0x24001f410200a6a4, 0x10124231007c2320, 0x2ac2030162103018, 0x734100de35201611, 0x2000224000dd341, 0xec310017f23200, 0xb21203422030239, 0x23102fa100002810, 0x7433100853430, 0x261b10031a340008, 0x33320168723012c3, 0x62012b36101aa100, 0xe361010425001, 0x5510400fd3430295, 0x7033200a675, 0x34e204031b1020, 0x172341012931200c, 0x230400f5332003b1, 0x101642320190215, 0x280321009732402, 0x24231005e33200c6, 0x341008f313024b20, 0x6008e314027e0000, 0x2a724101eb25000e, 0xc332006133201113, 0x610132b400113260], fw [0x19d225000e20102, 0x5071000e921300be, 0x232016e724007d20, 0x500f5310000f1010, 0x4a6140212205007, 0x3321032a61000b62, 0x210227101030b221, 0x1a1104001663200, 0xd333100603500003, 0x10100ab321000f63, 0x1002e3210197a410, 0x226203019510202a, 0x100017a21400ce3, 0x3201273210149221, 0x39360009f23101, 0x52362009d2320003, 0x6310266a31001e33, 0x200e5a120065a030, 0x2d8331001b310013, 0x4213001f21202512, 0x21014736101a2342, 0x28d100028c10001, 0x8e6230213204030e, 0x60300ec351011332, 0x100f232000143320, 0x1f4a410198341010, 0x4230020732102492, 0x12010f332031b103], fw [0xb54001910300, 0x10101f4623022b, 0x231009b360021320, 0x5027fa30027ea200, 0x62510001201006, 0x5a42027a321026b2, 0x401d91040197750, 0x12101000f10201, 0xbe225035835002d4, 0x30300a12210162a5, 0x20106324032c2500, 0x4d62001b2215006, 0x7100004020301702, 0x4016523000fb321, 0x163240000310203, 0x1a3500000103010f, 0x301016f601002f10, 0x4240016c3500, 0x10931201ab21400f, 0x7221005310001627, 0x2400da3210199321, 0xf1202018e10001, 0x51321013b31000ee, 0x323031a330024410, 0x4014a2510019a310, 0xf0221031635000c, 0x3243002020201a1a, 0x301c02210050312], fw [0x1c923200b724001, 0x212002d1020019, 0x105004d101002810, 0x1000365201523020, 0x35836001b1350002, 0x8b40024820400e92, 0x301ac2500012102, 0x3105028921400, 0xd220501377200130, 0x32300d7205018122, 0x1012d324027a2600, 0x357360001e204001, 0x9102012a32101263, 0x2401253340016104, 0x1c232001b25100, 0x3e3120248206002e, 0x2400022212002d10, 0x100ac33000001020, 0x2232320155b04030, 0x7206012031400121, 0x4011f324006f321, 0xf104002810302, 0x95a2001f410100e5, 0x1010040221001910, 0xa320500072210, 0x1971000112324000, 0x3104026535000ca2, 0x10019f22100eb340], fw [0xa32100652420, 0x296360002d641026, 0x8232026b20500792, 0x10005d1020068221, 0xc722101d225100, 0x2862300197510065, 0x100003b105002d10, 0x401f47500153a520, 0x2b92600155720000, 0x93600054104001f2, 0x3201551000028102, 0xb8320004d10303, 0x2a650004ab42004a, 0x103036b250000b24, 0x1006510200eb3500, 0x2f1050019643002, 0xd10501ea232003bb, 0x43003b102002b214, 0x46212002810501, 0xb221001ac2300019, 0x1040195101001265, 0x100d8321003c2510, 0x2762050316340010, 0xe320002fb4200541, 0x3002f1030012105]]
def PTl7 : List ℕ := [fw [0x14b04000ca6100, 0x1fb4000246030002, 0x241000bb600008e3, 0x1001062100051010, 0x11060004101002, 0x9f2000084020029e, 0x3000085030018100, 0x20730001210000, 0xe2500002b500018, 0xa050003103000210, 0x1000720400005050, 0x7a600019a60002, 0x6b30001cb60002ab, 0x600000e420001b52, 0x1103001275000, 0x32a2000046040023, 0xe020012721001232, 0x4002870300327100, 0x641000f613001, 0x2740000bb4000182, 0x6000fb300028b60, 0x1040029f3000, 0x20f400025e500001, 0x101002a100001460, 0x3000fa500025f200, 0x5010001a40003, 0x2b200000105000fb, 0x400009706000c350], fw [0xf530008f4200, 0x23f50000a1030005, 0x1050006106000410, 0x2000040500081020, 0x22e200003623000, 0x26410008e2000084, 0x300031020002104, 0x8e50001fb3000, 0x51060007b540002, 0xa400007101000410, 0x60000f2300012400, 0x267400015323000, 0xea300006b0300061, 0x40009103000ca60, 0x3106000210600, 0x81010019a400005, 0xb2300051040004b5, 0x30004104002ba600, 0xf6100014705001, 0x12040001221002bb, 0x300001641000da51, 0xba60000762100, 0x3b140007, 0x1030004221000310, 0x50002b5300021020, 0x26b40000fa61000, 0x110400061020022e, 0x4000106030011723], fw [0x12321000a10600, 0xc1030000e400008, 0x5050005000000400, 0xf6300000f300, 0xa1000014704002, 0x6340002a1010027e, 0x30000bb630002a30, 0xa102000b10400, 0x300000096130002, 0x1cb500019a5, 0x50200091010, 0x86310028101001, 0x8a030008f500008e, 0x400000f400008103, 0xab14002c70400, 0xa105001cb400007, 0x6230009102001662, 0x1001770400066520, 0x8501000b101002, 0x4100000710200081, 0x5000ca400007a21, 0x26b50000610500, 0x16210001000000e, 0xa400003703000570, 0x4000565100004010, 0x25e300009b64000, 0x4621000910500166, 0x30004a600007106], fw [0xe1020022f5000, 0xd6430008401000b, 0x1f760000410, 0xeb600008f520, 0x1db60000d104000, 0x56030008405000c6, 0x53000a7250030100, 0xc105000f10200, 0x6b60000d1060002, 0xa50002e1020002b6, 0xe10100186050, 0x111000007221000, 0xa7050003604000fa, 0x60000c102001da40, 0xe240000db5200, 0xd101002c7030018, 0x6030009000003261, 0x8e30000a7040, 0x8000000cb64000, 0xc101000b6510007b, 0x600019a300008e54, 0x7704000b10500, 0x2ba400016a04000b, 0xa30000a621000700, 0x27f500025f400, 0xd1030003601001, 0x2b40000a6630015a, 0x620000f20000b102], fw [0xe310007a0400, 0x29e20000ea500012, 0x1060009603001110, 0x1001010500182050, 0xa6050001640001, 0x2b500010a21000e2, 0x300011102000fa20, 0x10705001010200, 0xfa400012b240012, 0x1010028100000d62, 0x3002c705000d0000, 0x22f40000f652001, 0x5b400008f10000c7, 0x21000e6410018606, 0xf105001410000, 0xf21000c0000011, 0xb6400111050010b6, 0x1001010400116030, 0xe1040001703000, 0x8400000d100000f1, 0x600121030028b50, 0xd740002350000, 0x22f100029e50000e, 0x10600102210015a5, 0x10011103000fb130, 0xf1040010103000, 0xfb20002bb50000da, 0x400023e03000eb53], fw [0x131060003a6000, 0x1430400110000016, 0xb010018101001610, 0x4001000000096050, 0xe54000fa30001, 0xba400015b2300151, 0x400171030001b60, 0x102000720300, 0x36050025e200014, 0xb140014105000960, 0x6001525100161000, 0xdb500013b51001, 0x31040019b2000032, 0x3000d3600012760, 0x2c304000cb4000, 0x1b1000000f43002c, 0xb040016221001610, 0x30013a6000005000, 0x2ea600007205001, 0x5101002975000126, 0x5300166040004b60, 0xe0000019b6000, 0x2e1000020f100014, 0x1030005102000c70, 0x30000f4100121050, 0x131030001a60001, 0x161300106530008e, 0x1000031010032b50], fw [0x5621001865100, 0xc32100136050019, 0xb53001c1030032b3, 0x191010020e100, 0x1b1010017653002, 0x2e10001a10200181, 0x5002ba30000cb60, 0x1fb60001710500, 0x3a210000f100018, 0x1020018203000110, 0x2001710200157300, 0x166530000e51000, 0x7603001910200156, 0x5100123500016105, 0x3100000360300, 0x18b6300181040024, 0x605002a704001462, 0x300151050023a030, 0x136230005221001, 0x6a610017104000db, 0x60001bb30000a101, 0x9703001234000, 0x1410200161060013, 0x1020015100001f36, 0x660400151060, 0x19b500000e50002, 0x9f500014106000c7, 0x5000107240025e40], fw [0x136030008e5300, 0x19710001e102001c, 0x102001d102001b10, 0x4001a1040002b300, 0x27e400018000001, 0x6204001761300170, 0x30604001c106, 0x1b106001a10600, 0xcb2100071040017, 0x703000e6500025e1, 0x196420020e500, 0x6103000da42000, 0xdb210027f3000267, 0x1000016030000e10, 0x19104003060600, 0xe30001cb540019, 0xa410016613000a20, 0x5001b1030000e230, 0x67030005a50002, 0xea50001a10300051, 0x30004103001bb40, 0x25f10000660200, 0x191060012b210000, 0xe530025f30000310, 0x4000210300146040, 0x20f500026b20000, 0x6a5000097040022f, 0x30002ba500013000], fw [0x3a62001c00000, 0x26a200020403001a, 0x6020001602001f10, 0x6001da50002ba200, 0x22f20001e106001, 0x1a040020e300002b, 0x21001d1060008e51, 0xf54000bb3000, 0xf52002e6030012, 0xb300019b40000d72, 0x10000e200008b400, 0x3725001fb53001, 0xf1040018a04001d7, 0x10000a604001db40, 0x2bb20001eb5300, 0x19000001db53001d, 0x1040019a200008f5, 0x4002bb4000032210, 0x2ea40002b710001, 0x6060023f400017b, 0x600032b400000400, 0x27f40001c10000, 0x15b30000bb500024, 0x6040013621000a60, 0x30030603001c6230, 0xf310027e50001, 0xf101001b64100171, 0x1a6420020e40], fw [0x23104002210300, 0x26a5000205050008, 0xf400029500000fa5, 0x10005a600002b200, 0x15b600000f42001, 0xd0000020e3100056, 0x40003a030024106, 0x23502002250100, 0x2310500221050003, 0x7040014b600017b5, 0x18a0600211060, 0x262410005100002, 0xe41000d1020026a, 0x6000201030009100, 0x23f13001010000, 0x19b51000fb100022, 0xb420015a300001b4, 0xf2300023f030, 0x21b530021104000, 0x8e52002040000201, 0x50027f100023100, 0x1f620001bb5000, 0x1db500026b60000f, 0xb60001e642001d61, 0x20005b600020f420, 0x1da600020b41002, 0x102001e10400052, 0x50001d101000f614], fw [0x8f53001010100, 0x17a6000126230023, 0xe400002b40001f10, 0x32a6000286530, 0x25400002cb60002, 0xa7030017a510023e, 0x500026a400020e20, 0x12a520025e4200, 0x27e420000f510018, 0x6040013100002661, 0x4704000e6400, 0xe520020000002, 0x664100235050020e, 0x5400225050025641, 0x7a03000db4000, 0x106040025e520001, 0x1000008504002610, 0x40016a510022e320, 0xda500025104000, 0x97210019b300008f, 0x21001db20000ea60, 0x24653000f71300, 0x2364200226310025, 0x5010016a210007a0, 0x50022e420013a210, 0xf6120001a50002, 0x7e200024105001f0, 0x7605002c100], fw [0x2100002340200, 0x2240100116040001, 0xa2100153300025f2, 0x30023f530019b610, 0xe430013221001, 0x6050000e21001bb, 0x6000004020023405, 0x22405001f22000, 0x1d61000066030029, 0xe54000c1000032b6, 0x32a5000270000, 0x27e540016714002, 0x7e100019b3100116, 0x6002b6100020500, 0x25000000232100, 0x20f520000503002b, 0x6160002a62002040, 0x50007604000d3210, 0x25f500029505000, 0x8e420019610001da, 0x300009604001f623, 0x6704000db3000, 0x2750500063030010, 0x70400220000020f1, 0x20023e510022e540, 0x27f200005a21001, 0x27240016704001d6, 0x130032a300003602], fw [0x9705000b10000, 0x4030020f200017, 0x10100005040026a3, 0x255020009b210, 0xfa100012b60000, 0xa2210032a400002a, 0x6000001000029f10, 0xcb500006a6000, 0x1c7030023f020029, 0xf530029100001da2, 0x1610100225020, 0x27401002bb60002, 0x9405000f7100016a, 0x500027f530008e41, 0x7b62000d76000, 0x46030016a600000, 0x6200007100002740, 0x5000b3210008e340, 0xe1000025401000, 0x3b600029f2300131, 0x100027210015723, 0xe630000d34000, 0x2b71400287040029, 0xf4000306050027f2, 0x300255000000f500, 0x8f200009321001, 0x2360001db3000205, 0x1000a606001aa40], fw [0x27a100022e300001, 0xb500008e32001b10, 0x2000850000097140, 0xf714000f313000, 0x103000fb5000004, 0x40004a210015b50, 0x24a60001470300, 0x2a4100077240005, 0x6500008502001160, 0x50012a500029e400, 0x1010001601002, 0xf30002ab50000aa, 0x21001eb600008f30, 0x22e50000370500, 0x1820400046050009, 0xb200013604000362, 0x10029502000b7210, 0x1a7030027502000, 0xaa050000e410008f, 0x51000bb21001fb50]]
def PTl8 : List ℕ := [fw [0x5, 0x100004000000f52, 0x4050000f1200, 0xe540000, 0x5050000e31000063, 0xe4100001030, 0x5000000105000, 0xf420000b4100001, 0x200004030000100, 0xe30000040200, 0x5030000e320000, 0xe100000401000050, 0x20000f500000e510, 0xf410000e40000, 0xe340000f310000e, 0x420000f530000f51, 0x5040000f2000, 0xe120000e520000, 0xe500000f540000e5, 0x300001010000f320, 0x4040000f40000, 0xf300000f340000e, 0x200000f100000104]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | 7 => PTl7.getD b 0
  | 8 => PTl8.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 62 (Sgen 62 9 xsT PT) NN (idxGen NB HB HT) id poolT s
theorem z_0 : span (Z 0) 0 0 = true := rfl
theorem z_1 : span (Z 1) 0 0 = true := rfl
theorem z_2 : span (Z 2) 0 0 = true := rfl
theorem z_3 : span (Z 3) 0 0 = true := rfl
theorem z_4 : span (Z 4) 0 0 = true := rfl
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
theorem h_5_60_11 : span (Z 5) 11 60 = true := by decide +kernel
theorem j_5_0_24 : span (Z 5) 24 0 = true := @span_join (Z 5) 12 0 12 h_5_0_12 h_5_12_12
theorem j_5_24_24 : span (Z 5) 24 24 = true := @span_join (Z 5) 12 24 12 h_5_24_12 h_5_36_12
theorem j_5_48_23 : span (Z 5) 23 48 = true := @span_join (Z 5) 12 48 11 h_5_48_12 h_5_60_11
theorem j_5_0_48 : span (Z 5) 48 0 = true := @span_join (Z 5) 24 0 24 j_5_0_24 j_5_24_24
theorem j_5_0_71 : span (Z 5) 71 0 = true := @span_join (Z 5) 48 0 23 j_5_0_48 j_5_48_23
theorem z_5 : span (Z 5) 71 0 = true := j_5_0_71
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
theorem h_6_948_5 : span (Z 6) 5 948 = true := by decide +kernel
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
theorem j_6_936_17 : span (Z 6) 17 936 = true := @span_join (Z 6) 12 936 5 h_6_936_12 h_6_948_5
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
theorem j_6_912_41 : span (Z 6) 41 912 = true := @span_join (Z 6) 24 912 17 j_6_912_24 j_6_936_17
theorem j_6_0_96 : span (Z 6) 96 0 = true := @span_join (Z 6) 48 0 48 j_6_0_48 j_6_48_48
theorem j_6_96_96 : span (Z 6) 96 96 = true := @span_join (Z 6) 48 96 48 j_6_96_48 j_6_144_48
theorem j_6_192_96 : span (Z 6) 96 192 = true := @span_join (Z 6) 48 192 48 j_6_192_48 j_6_240_48
theorem j_6_288_96 : span (Z 6) 96 288 = true := @span_join (Z 6) 48 288 48 j_6_288_48 j_6_336_48
theorem j_6_384_96 : span (Z 6) 96 384 = true := @span_join (Z 6) 48 384 48 j_6_384_48 j_6_432_48
theorem j_6_480_96 : span (Z 6) 96 480 = true := @span_join (Z 6) 48 480 48 j_6_480_48 j_6_528_48
theorem j_6_576_96 : span (Z 6) 96 576 = true := @span_join (Z 6) 48 576 48 j_6_576_48 j_6_624_48
theorem j_6_672_96 : span (Z 6) 96 672 = true := @span_join (Z 6) 48 672 48 j_6_672_48 j_6_720_48
theorem j_6_768_96 : span (Z 6) 96 768 = true := @span_join (Z 6) 48 768 48 j_6_768_48 j_6_816_48
theorem j_6_864_89 : span (Z 6) 89 864 = true := @span_join (Z 6) 48 864 41 j_6_864_48 j_6_912_41
theorem j_6_0_192 : span (Z 6) 192 0 = true := @span_join (Z 6) 96 0 96 j_6_0_96 j_6_96_96
theorem j_6_192_192 : span (Z 6) 192 192 = true := @span_join (Z 6) 96 192 96 j_6_192_96 j_6_288_96
theorem j_6_384_192 : span (Z 6) 192 384 = true := @span_join (Z 6) 96 384 96 j_6_384_96 j_6_480_96
theorem j_6_576_192 : span (Z 6) 192 576 = true := @span_join (Z 6) 96 576 96 j_6_576_96 j_6_672_96
theorem j_6_768_185 : span (Z 6) 185 768 = true := @span_join (Z 6) 96 768 89 j_6_768_96 j_6_864_89
theorem j_6_0_384 : span (Z 6) 384 0 = true := @span_join (Z 6) 192 0 192 j_6_0_192 j_6_192_192
theorem j_6_384_384 : span (Z 6) 384 384 = true := @span_join (Z 6) 192 384 192 j_6_384_192 j_6_576_192
theorem j_6_0_768 : span (Z 6) 768 0 = true := @span_join (Z 6) 384 0 384 j_6_0_384 j_6_384_384
theorem j_6_0_953 : span (Z 6) 953 0 = true := @span_join (Z 6) 768 0 185 j_6_0_768 j_6_768_185
theorem z_6 : span (Z 6) 953 0 = true := j_6_0_953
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
theorem h_7_876_2 : span (Z 7) 2 876 = true := by decide +kernel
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
theorem j_7_864_14 : span (Z 7) 14 864 = true := @span_join (Z 7) 12 864 2 h_7_864_12 h_7_876_2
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
theorem j_7_0_96 : span (Z 7) 96 0 = true := @span_join (Z 7) 48 0 48 j_7_0_48 j_7_48_48
theorem j_7_96_96 : span (Z 7) 96 96 = true := @span_join (Z 7) 48 96 48 j_7_96_48 j_7_144_48
theorem j_7_192_96 : span (Z 7) 96 192 = true := @span_join (Z 7) 48 192 48 j_7_192_48 j_7_240_48
theorem j_7_288_96 : span (Z 7) 96 288 = true := @span_join (Z 7) 48 288 48 j_7_288_48 j_7_336_48
theorem j_7_384_96 : span (Z 7) 96 384 = true := @span_join (Z 7) 48 384 48 j_7_384_48 j_7_432_48
theorem j_7_480_96 : span (Z 7) 96 480 = true := @span_join (Z 7) 48 480 48 j_7_480_48 j_7_528_48
theorem j_7_576_96 : span (Z 7) 96 576 = true := @span_join (Z 7) 48 576 48 j_7_576_48 j_7_624_48
theorem j_7_672_96 : span (Z 7) 96 672 = true := @span_join (Z 7) 48 672 48 j_7_672_48 j_7_720_48
theorem j_7_768_96 : span (Z 7) 96 768 = true := @span_join (Z 7) 48 768 48 j_7_768_48 j_7_816_48
theorem j_7_0_192 : span (Z 7) 192 0 = true := @span_join (Z 7) 96 0 96 j_7_0_96 j_7_96_96
theorem j_7_192_192 : span (Z 7) 192 192 = true := @span_join (Z 7) 96 192 96 j_7_192_96 j_7_288_96
theorem j_7_384_192 : span (Z 7) 192 384 = true := @span_join (Z 7) 96 384 96 j_7_384_96 j_7_480_96
theorem j_7_576_192 : span (Z 7) 192 576 = true := @span_join (Z 7) 96 576 96 j_7_576_96 j_7_672_96
theorem j_7_768_110 : span (Z 7) 110 768 = true := @span_join (Z 7) 96 768 14 j_7_768_96 j_7_864_14
theorem j_7_0_384 : span (Z 7) 384 0 = true := @span_join (Z 7) 192 0 192 j_7_0_192 j_7_192_192
theorem j_7_384_384 : span (Z 7) 384 384 = true := @span_join (Z 7) 192 384 192 j_7_384_192 j_7_576_192
theorem j_7_0_768 : span (Z 7) 768 0 = true := @span_join (Z 7) 384 0 384 j_7_0_384 j_7_384_384
theorem j_7_0_878 : span (Z 7) 878 0 = true := @span_join (Z 7) 768 0 110 j_7_0_768 j_7_768_110
theorem z_7 : span (Z 7) 878 0 = true := j_7_0_878
set_option maxRecDepth 1000000 in
theorem h_8_0_12 : span (Z 8) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_8_12_12 : span (Z 8) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_8_24_12 : span (Z 8) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_8_36_12 : span (Z 8) 12 36 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_8_48_3 : span (Z 8) 3 48 = true := by decide +kernel
theorem j_8_0_24 : span (Z 8) 24 0 = true := @span_join (Z 8) 12 0 12 h_8_0_12 h_8_12_12
theorem j_8_24_24 : span (Z 8) 24 24 = true := @span_join (Z 8) 12 24 12 h_8_24_12 h_8_36_12
theorem j_8_0_48 : span (Z 8) 48 0 = true := @span_join (Z 8) 24 0 24 j_8_0_24 j_8_24_24
theorem j_8_0_51 : span (Z 8) 51 0 = true := @span_join (Z 8) 48 0 3 j_8_0_48 h_8_48_3
theorem z_8 : span (Z 8) 51 0 = true := j_8_0_51
set_option maxRecDepth 1000000 in
theorem h_9_0_1 : span (Z 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z 9) 1 0 = true := h_9_0_1

set_option maxRecDepth 1000000 in
theorem lower : ∀ t : ℕ, HasCircuitSize 6 fT t → 10 ≤ t := by
  refine prove_base 6 62 9 fT rowsT xsT poolT NN NB HB HT PT
    ⟨fun i => (0 : ℕ).testBit i.val, fun i => (32 : ℕ).testBit i.val, by decide +kernel⟩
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

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 12]⟩], 15⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11938821883599790592 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_126073__k10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_126073__k10 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11938821883599790592 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11938821883599790592 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126073__k10.upper, PEqualNP.Outside.V_meta_126073__k10.lower⟩
