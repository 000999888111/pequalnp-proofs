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
namespace PEqualNP.Outside.V_meta_126352__k10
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
def fT : BFn 6 := fun x => (17341853274267626411 : ℕ).testBit (tableIndex x)
def rowsT : List ℕ := [2, 2, 4, 4, 6, 10, 10, 10, 12, 12, 12, 14, 14, 16, 16, 16, 18, 18, 20, 20, 22, 22, 34, 34, 36, 36, 38, 42, 43, 43, 43, 43, 44, 44, 44, 46, 46, 48, 48, 50, 52, 52, 54, 54, 56, 56, 56, 57, 57, 57, 57, 58, 58, 59, 59, 59, 0, 3, 0, 5, 7, 8, 11, 26, 8, 13, 28, 15, 30, 0, 17, 24, 19, 26, 21, 28, 23, 30, 32, 35, 32, 37, 39, 40, 11, 35, 41, 47, 40, 45, 60, 47, 62, 32, 49, 51, 53, 60, 55, 62, 24, 40, 60, 25, 41, 49, 61, 26, 62, 27, 51, 63]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0xe785caf6954a, 0x5ae78000f0000000], fw [0xf80c98b4b318, 0xd2f80c98fcf318f3], fw [0x944f1e863c1e, 0x18000f1f073c1f1c], fw [0xbdfa1fd82a9f, 0xe0fff01ff8001fe0], fw [0xfedfd4003fd4, 0x80ffffe0003fe000], fw [0xd76fffefc000, 0xffffffffc00000]]
def NN : ℕ → ℕ
  | 4 => 11
  | 5 => 122
  | 6 => 1304
  | 7 => 1000
  | 8 => 53
  | 9 => 1
  | _ => 0
def HTl4 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffc4ce67a, 0xfc13555bf389c10f, 0xe23fbcacde73e43f, 0xb6344010a79f3bea, 0xa2dea2bca2119fcf, 0x1605b4120a9611b7]]
def HTl5 : List ℕ := [fw [0x7cd9ec7679aa9fc2, 0x77fb997075b836c6, 0x749a7e36730316f3, 0x72c175a4723da218, 0x713e0c5f70dc0910, 0x70cea5c9705b3b09, 0x6dc18bf06bf4e421, 0x6ab4bd09685b094d, 0x6793749860e98455, 0x5e4a70095cc2f772, 0x5c1fb8e3594a4960, 0x5910b84157a41e0e, 0x56921cc855983f29, 0x555a2d2d54fb0b50, 0x53e567db531fb85d, 0x52a9e8f3509993ff, 0x508723f54f9b8cf1, 0x4bf24e454a486d64, 0x47755c88441e5a81, 0x439ab63a41ee6882, 0x3f3d1f923ebbc8a1, 0x3b714725396b1c6f, 0x393263ee38876738, 0x3749b93a35396446, 0x301a79281eda70e8, 0x1e90cd051e77b4c9, 0x1e1c532c1bf61cc7, 0x1a3234451982d9af, 0x1331a2f6132e0595, 0x110191e10ecdb90b, 0xea59dfe0bebaede, 0x71e4b5806d68499], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffdc059dfe22a9f1, 0xfba7931af3571370, 0xf230197bf1ed5c56, 0xee38ee79ee0d81e5, 0xedbdbfdee9090bd9, 0xe8b8b715e62ee297, 0xe23fbcace216e635, 0xd945cc47d5a56d1d, 0xcd7daf5bca863106, 0xc1165c37bcd0e93d, 0xbcbc2eedbc8bb1ec, 0xbc6b82cfbae15399, 0xb98e9b7fb3abad35, 0xb3737d36b2f81226, 0xb0cd6373b093d254, 0xadcf48e4a776ea7b, 0xa5ee6af7a554acb1, 0xa41bea4fa3d6b18d, 0xa2acbe70a144b252, 0x9ecb83659e3bf200, 0x9dff70dc9c9b9721, 0x994ff72d9831ea1c, 0x96c039a595741128, 0x92f4613891ff8508, 0x8ffaadef8d48c006, 0x8c2ed5828b41577f, 0x8919ee7285e48299, 0x85b19f338583f4f5, 0x8237d28480b1bcb1]]
def HTl6 : List ℕ := [fw [0x921adc10910209c, 0x901fb6508fb3f53, 0x8d1e40908cca65f, 0x8a339860865e4d4, 0x831ee5a0829686f, 0x7e5df3307e42fad, 0x7d759cb07c717e3, 0x7bdca4d077aabe0, 0x766638e07184531, 0x6d30c6f06b4cdb2, 0x6a6b5a406a45232, 0x69b2097067fb293, 0x612f4c706088ac2, 0x56440e005467ec1, 0x53a8979051e7000, 0x4d9373e0471ca74, 0x4674f3a046615ed, 0x455ccdc041c09ea, 0x41a06c6040fb06c, 0x40c511403fa5298, 0x3ca77aa03c68220, 0x3994e2d02dc853b, 0x289d61702520f97, 0x223b7a80219ed87, 0x20a57a101219498, 0x11c3d4e01194d35, 0x10b80db00eb2f44, 0xd4147300ce5847, 0x891f85007f8314, 0x72cb3e00712280, 0x5ce9900055aeb9, 0x33a0420003647b], fw [0x15c6054f15c415c1, 0x15b10f7c15993d0f, 0x158d9f04156a014e, 0x155d633d15486642, 0x15330a7514ecbd8f, 0x14ae0ab31494ad0f, 0x143ef81c140e1b24, 0x13d2b95d1367a43e, 0x12caed0212879a3b, 0x11ef372411b16285, 0x1186b8771166c853, 0x113f6e84113543ec, 0x10bdbc60102d75d7, 0x101bcbd11018748f, 0xfff23080f20cf89, 0xf1693490e539e6b, 0xdcac6590da002ca, 0xd91353a0d696b7f, 0xd5f15250d3dfbbf, 0xd1cbe180d19dc63, 0xcfa02fb0cdbf909, 0xc4ff3640c4c9c22, 0xc48cd7f0c0dfe84, 0xc05614c0bf5dcf9, 0xbd93ad00ba61af2, 0xb46844d0b369114, 0xb0f29f20b0be88f, 0xa7753430a503c7a, 0x9e89c1f09decd34, 0x9daaa2609d4632f, 0x983cb68097b8849, 0x970c4ed092bbd3f], fw [0x237986b42369ea90, 0x2333bb8d23268783, 0x231fc66b22da8da9, 0x229399352235f7cb, 0x222948fd21f5b832, 0x21ef48cf21dcb82c, 0x21b37005219286b4, 0x2077cb752075611a, 0x2036bea71fe34ae5, 0x1fa381901f9e1223, 0x1f429ae11f2e61f1, 0x1ef8fda21eed2c01, 0x1ec278fd1eac879b, 0x1e92e0e81e692496, 0x1e5d70901e0dd87a, 0x1db671bb1d7a31c5, 0x1d3fddf51d1a77d2, 0x1cd7fa631cb22409, 0x1c3b88961bacfcab, 0x1b6135b31af0596d, 0x1ad7fbc21a42000d, 0x1a37a9b31a33dad6, 0x1a32d1f11a108e49, 0x19f270f119ea994e, 0x19d6fd2a19cbc936, 0x19afd564198fee2e, 0x197353e51954515a, 0x1932fc1c192ef642, 0x18b1cf5e17fd3a47, 0x17cb180a179e91ca, 0x169c538d16774ad3, 0x165372a8163d8330], fw [0x2e48126b2e2b1cbb, 0x2d8faec02d03e943, 0x2cc0d1012c9cf8e7, 0x2c8320462c53542a, 0x2c253e012c021ddd, 0x2be1f39c2bb5f1a5, 0x2bad716a2b426dba, 0x2b4065112b201e60, 0x2b1e14832b1cb654, 0x2b1222652b08dc9b, 0x2af33bd12acce9a3, 0x2aac59de2a607f1a, 0x2a53ad9f2a523ea2, 0x2a1025b429a64048, 0x296819e6295bf309, 0x29356009291afb2f, 0x28d1207a27e7486c, 0x27e198fd27998708, 0x278f5fba27855219, 0x278393ec2730134c, 0x2726379126f7e4c0, 0x26eb9ed826a66616, 0x2694a6ad268f42ae, 0x2688e56026633fd1, 0x2640bd872607673f, 0x25bb213c2575ca93, 0x256d1d34254f22c2, 0x25313e2d24fd10d5, 0x24dbb80224b09a6c, 0x2496730b2464c6ac, 0x24249b7f23e18bbf, 0x23b979ac23af2352], fw [0x3b5b5e933b3162a2, 0x3b03b1493b00a899, 0x3a9ab8003a64044a, 0x3a1248443a0471ee, 0x39b97d00395bb4d4, 0x394dea8f39305812, 0x391ec4fb3913786e, 0x3909221438eddff2, 0x38ea516538c3e952, 0x38c23c7f3882aec6, 0x386cb6c138677f22, 0x3824c3f9381a8f54, 0x378347bf3701f0f2, 0x3688abc63676abd9, 0x363edebd36317317, 0x362ef046361da0c2, 0x356c7a9a35596d3b, 0x34f927b534ab6625, 0x349d84cc34942ff3, 0x3485c17934658a04, 0x34129bba33c95bdc, 0x3389659d336be5f1, 0x3367d73c333ee638, 0x32e69a3e32a2d003, 0x326254da31f05e85, 0x31859381315a696f, 0x30c85786309db130, 0x30212b7630005eff, 0x2fc4c0592f72d7c6, 0x2f3303d12f25acb3, 0x2f181a692ee9ecf0, 0x2eb77e602e93af26], fw [0x4a9f4b9e4a50a46c, 0x4a0767d449f48e21, 0x49ee2eb549df6b0e, 0x49aa46c649a8b2cd, 0x488a4e214879d01e, 0x485c594348172081, 0x4815b1c847efc32c, 0x47b26987472cea46, 0x46b28dbc46904a14, 0x46367feb461849c2, 0x45c32fcc45afa095, 0x459c2b29458cea9c, 0x4553f289454013b0, 0x4504715844fb3b4d, 0x449c12d1447c5783, 0x447b2ae84432baf1, 0x43ac228043aa6d65, 0x43664979434223fb, 0x4312f32042f80dbb, 0x42d32e734239b61e, 0x41efe09d41aaa7db, 0x41148d2840af527b, 0x40578c24400369ea, 0x3f61c3fc3f3d1f92, 0x3ec6f2073ec64d0f, 0x3e1492db3e0994b9, 0x3dece9853d9a6b6b, 0x3d7cdc203d0a698b, 0x3cdf50db3cb5e402, 0x3c73cb133c4cc670, 0x3bf079123bb1b993, 0x3b8347e63b6c872c], fw [0x5688f50856711391, 0x55d9711455c8f093, 0x55bc1ff955504473, 0x5504813b54ee4656, 0x54d624d754bdebde, 0x5464e230543cf7b2, 0x543bd7ec538f424d, 0x5389275b537fb22c, 0x534c005e531edc1c, 0x529bc45a527dc146, 0x5274bfb752466c99, 0x5201c7c051d6db92, 0x5191a2d0514d5b70, 0x514a77d45135495b, 0x511448b251061e0f, 0x50feee1d50711f45, 0x505aa75b502f7182, 0x502edf1d502b585e, 0x501d4f61501b3892, 0x501182eb4fe9a65b, 0x4f8e72584f3b742a, 0x4f18aeea4f124aac, 0x4ec3f6f34eb940fe, 0x4eb78d4f4e78c3bd, 0x4e35ef534e2cb496, 0x4e1abe614d904778, 0x4cb7ebbe4c5176f4, 0x4c4351bd4c00dfba, 0x4b46723f4b36515f, 0x4b345f884aebb4e2, 0x4aeb5c714ac5ccfc, 0x4ac57e134ab352e8], fw [0x62f1285c62df687b, 0x62694bea625f058a, 0x625022726241b39a, 0x6228d90161f3d20e, 0x61edddf361669e78, 0x6123a21e60bdd428, 0x60b66efe608faa0a, 0x6022c9365fd6c391, 0x5faaa32e5f601752, 0x5f5d786a5f183fa8, 0x5e7144275e65bff5, 0x5dd3cee05d79000b, 0x5d7428495d6c70a2, 0x5d33c7495d028ca8, 0x5cb933405c9655bb, 0x5c7452745c133df9, 0x5c12ead35c0aeb24, 0x5bfdab1e5bec3956, 0x5bce05375b2e2e36, 0x5b0f699b5b0ec24f, 0x5adb82725a99e788, 0x59d529aa5994c900, 0x59445faa58f24ee1, 0x58f1088458ca7d4e, 0x589010325889c44b, 0x58520c7d584ad770, 0x5847658c5830ba9d, 0x57fafc4857f697d3, 0x57e50f7757cd8dda, 0x577c194f575e5437, 0x571abefd570af5a0, 0x56b3602656a6ce71], fw [0x6f44b0066f2ec855, 0x6efbd0776eeec7c2, 0x6ee68f996ed14d7a, 0x6ec55ae96e76f324, 0x6e60a0506e26b01e, 0x6e1984d26de3c30d, 0x6dcc277c6d9c29eb, 0x6d5d425c6d3dbca6, 0x6d3cca956d38b1f9, 0x6d36cbe86c8ec9fb, 0x6c71db1c6bc1709f, 0x6ba300df6ba052a0, 0x6b90fd8e6b7c37dd, 0x6b22ef556aab1ab7, 0x6a94c7e36a23443e, 0x6a004f0f69f20665, 0x69c9886269c2f06b, 0x69accda36996f674, 0x697482f7694a57a0, 0x690b6c5568cdcf73, 0x68bacbe568701e60, 0x68616df2682c2a2e, 0x67f3fa2f67e8bdc6, 0x67d47a33678eacb6, 0x66f079aa66ab40e8, 0x658c6b4765774e23, 0x656b81ad65624f8c, 0x6547328564e926b1, 0x647d92ef646c496e, 0x6454addd641ce559, 0x63bfd2db636ef654, 0x63614d356324a13d], fw [0x7c4a786c7c2d39a7, 0x7c053faa7bbc50fa, 0x7bb25db97b771838, 0x7b7517aa7af1b746, 0x7adb05567acda11c, 0x7a9dd29c7a927c92, 0x7a4d43d07a3eef21, 0x79f630c479ce4a1c, 0x79b7e9d1798e7236, 0x798e265378e7d676, 0x78daaf7d78c52546, 0x7891c1c778816429, 0x78734a16783a7e0d, 0x78268fde77e6854c, 0x77c657dd77bae91e, 0x779c93ce777ebdad, 0x7701c8af76f65eb3, 0x76b02b9876803c90, 0x765e11c076134cae, 0x75b3e58f7596d930, 0x754185f0752f268f, 0x7508772d74c5e95a, 0x749a7e367452931f, 0x73fa7f70739651de, 0x73809a3873289a41, 0x72b2680672747942, 0x724db94b723de46b, 0x723ae41a72241852, 0x7204534c71f0547d, 0x7161bc2c71463818, 0x713c9ec07108a302, 0x70856e3c6f61d092], fw [0x8c0ce4c78bf6b1fe, 0x8bddb7b88b69f3e4, 0x8b697f378b4b46bb, 0x8aeafd148ac32ce6, 0x8a7a8c668a6275ef, 0x8a5f189f8a4a8d9d, 0x8a37ebc78a25ea16, 0x89e53a0a89d43838, 0x89b7edc089445ea5, 0x891a03d687b725cd, 0x879039808700bd8a, 0x86fa5ede85ed7271, 0x85a839af85333922, 0x849eec6b843998d8, 0x83fd392c83dffd18, 0x83ba9f128345c4db, 0x8326263e830d0f5c, 0x82fb10e3828e52ff, 0x826427d782527727, 0x821eef1581cbca4d, 0x81477dfc81027ea4, 0x80e8870e80d313fe, 0x8093b0038083e42e, 0x806435e08055e5cc, 0x7fc6a3497fc49124, 0x7f79ec6e7f1574de, 0x7f0ff4bf7e90eaa9, 0x7e67c1147e656b17, 0x7ddbf4a57da1f7d8, 0x7d42bc887d395181, 0x7cdd649f7cab989f, 0x7c77a92d7c7101b6], fw [0x9a3b5b8d99f3a774, 0x99a3f78c9914fd2f, 0x98489d23981eced3, 0x97dccb1f979e45e8, 0x974899339737d784, 0x96c039a596a26380, 0x96a00f4f9697632e, 0x9694541b966424c4, 0x964566d5963a2556, 0x96173cc3960ef47e, 0x95be34a29559200f, 0x955049e294fe62b2, 0x94fa314b94e0f8d6, 0x948fba5b943a61cd, 0x93f2060593a091d5, 0x9370c7da935c8eea, 0x9325727192bbd844, 0x92795d6d926c82cc, 0x9122efb891152069, 0x9110a7ac910c5c7b, 0x90e89a66906d687d, 0x9068301f90279fde, 0x8ffaadef8ff3187f, 0x8fd823c48f6ff8b5, 0x8f610dc38f2848de, 0x8eefffd78e56b6a3, 0x8e16660a8e0a5696, 0x8debc0898dc64940, 0x8db196768db11277, 0x8d7e8e6d8d38b5ab, 0x8d369f8f8cf6021c, 0x8c7125888c17a57f], fw [0xa94c04c7a929b28e, 0xa8efb126a8c99c95, 0xa8c76834a88820f9, 0xa815d706a7960435, 0xa776ea7ba73e9d76, 0xa739b65ca6f5b0bb, 0xa6be978da6304223, 0xa5d3b9c2a5bd9cd7, 0xa55dda21a4b7648a, 0xa4ac9558a471db08, 0xa3fb16bca3b9ede2, 0xa38a9703a37064cc, 0xa329d84ea31bb317, 0xa30b1139a2ebdda7, 0xa2dd2b1ea27cb583, 0xa25a135ca2330eb9, 0xa22dc5e5a1cd7500, 0xa14f2b17a112f65b, 0xa098191ba087f9f4, 0xa01788ee9fdb9e63, 0x9fd74f919fd2502c, 0x9fa48c5f9f898a0f, 0x9ed099ae9e779000, 0x9e61ed789e4f07cd, 0x9e3d6d369e0733fa, 0x9d8988d29d33d46e, 0x9cbc21879c4bb081, 0x9c1323239c0fc5f6, 0x9bf3dfbc9be1068d, 0x9b0cc3219adc9aec, 0x9ac78a5f9a83cd15, 0x9a595fff9a4be347], fw [0xb740496fb7301418, 0xb66eff5cb66cd53f, 0xb5f0b6a6b5e1f8b6, 0xb5de74c9b5d9983c, 0xb57187b0b55480f7, 0xb5359d25b5244bc9, 0xb5115c6cb4516165, 0xb44c89a3b40f0a8f, 0xb40c28a3b3da6a5d, 0xb36132bcb356c533, 0xb34cb3ceb2a326ea, 0xb20dbfcfb1e72803, 0xb182153ab1618d51, 0xb121b2c3b10d7dd4, 0xb0eb0956b0d2764e, 0xb0c1340db06d2a5a, 0xb0451574afa96f71, 0xafa74bd4af89768f, 0xaf443dcdae7dd8d1, 0xae2f9329ae04e682, 0xae03a0bcade3aa9e, 0xad9e71dcad96f6e0, 0xad41a567ad398940, 0xad374f0dad0c0ed3, 0xacf2164bacad4786, 0xaca151edaca129d9, 0xac957502ac793d07, 0xac6b17d0ac621e9d, 0xabfacf80abb174b8, 0xab07f721aa8a6ffa, 0xaa68d963aa3af798, 0xa9d342faa97a7c94], fw [0xc55f458ac52adbb7, 0xc4c96e8dc488d454, 0xc456d770c41fca89, 0xc35d424fc34c6750, 0xc3072e8ec2e7197d, 0xc2c94b34c2bb25fd, 0xc25855aac25758bd, 0xc24addadc215a406, 0xc1fb50afc1f9331c, 0xc1ef73c4c1de06f5, 0xc1cd712cc1ae603a, 0xc1936d1dc13da13c, 0xc13426b3c114767f, 0xc06c2bd2c04e903a, 0xbfe46ebcbf8e9c2a, 0xbf24fc33beef4d90, 0xbed8972abeadf5c2, 0xbddf7965bdc8db04, 0xbda0c61ebd9bee5c, 0xbd83a242bd5b8d5c, 0xbd37105cbd23534b, 0xbc9c1887bc6ab07a, 0xbc4faf7dbc16f891, 0xbc058f9bbbe7cbeb, 0xbb788a40bb4f4c90, 0xbad88307ba83f230, 0xba38adacb9fd0297, 0xb9e35482b9bc8f13, 0xb9b7c9d5b9a6a01c, 0xb9675db6b8c63f4d, 0xb8a0f053b7a8918f, 0xb7a34b57b76a7b6b], fw [0xcfdfc31ccfd19de5, 0xcfc44f55cf92ac6e, 0xcf7f2fe7cf204e47, 0xcf168dd5cf12df67, 0xceee3894ceed20fc, 0xcee58a74ced491e1, 0xcec23b24ce80c799, 0xce634f7dce4aa4d8, 0xce3b6f40ce0356a3, 0xcd816a59cd589dea, 0xccba8cc1cc812c01, 0xcc79a23fcc5b5a2e, 0xcc460a25cc40c4d3, 0xcc32a607cbb3577a, 0xcb4eb286cb4ab568, 0xcb3396fecb0a2a25, 0xcafae94fcaccbaec, 0xca7e4a8bca7482ea, 0xca523f42ca26d27b, 0xca18ae23c9b591ec, 0xc9b10e05c974ad15, 0xc96dc950c92bddc3, 0xc91a18aec87ebf29, 0xc87a31b8c811efbf, 0xc7b21feac7ae8289, 0xc7945e56c74f2594, 0xc7183fbdc6f4492f, 0xc6d306fbc69523a1, 0xc6677c96c62a4aa7, 0xc607b648c5d95524, 0xc5c7291cc59f1436, 0xc59dbc43c57f7c78], fw [0xd902ada7d8af8cc5, 0xd89a7667d876f03a, 0xd865b233d8624420, 0xd84c0b80d83fb90a, 0xd82349f6d81524bf, 0xd7ebb7e6d7d7523e, 0xd7a4a0d9d799b6f3, 0xd714ea9ad70d5c33, 0xd6cb6683d6a802a3, 0xd5f577bfd5c60c37, 0xd53ec1ced4e4fd68, 0xd4c6dfb8d499d9c6, 0xd4803313d45d3b6d, 0xd40fa276d3f7e7da, 0xd3f0d44bd3ebfc89, 0xd3dbff06d3cdde86, 0xd3c9b8e1d3bb37ad, 0xd3b1e539d3ab9b89, 0xd39027c2d322d9c6, 0xd3061bdbd2ec26b4, 0xd2dda104d2baf634, 0xd29cd020d28ad6d2, 0xd2868c61d275bd72, 0xd241539fd1eae067, 0xd1c5e281d1b0c947, 0xd189a6c7d1890484, 0xd17b7b33d0ffa92d, 0xd0d79223d0be0a79, 0xd0916300d03c7456, 0xd024fbded020241c, 0xd016d6a7d00c9d40, 0xd00a769bcffde074], fw [0xe5291dade512fede, 0xe4d92ea9e4d883fc, 0xe4d59174e44e095d, 0xe427172de4127694, 0xe40b0cd5e3f41b55, 0xe39c071ae30a9aee, 0xe25dd04be212e419, 0xe211f006e1f10ed9, 0xe1eb82bbe1d3a101, 0xe1a43869e19ac395, 0xe16d3b32e15d4540, 0xe1387e00e125698b, 0xe0ebd86ce0e030c9, 0xe0a69faae02271d0, 0xdf675dacdee14318, 0xdeb63b6dde9a2bd7, 0xde741770de536930, 0xddc5236ddd6ca593, 0xdd68f238dd684dea, 0xdd32b14cdd295ed8, 0xdd231528dcdb297e, 0xdcdae091dcd634b5, 0xdc95a7cfdc723e7f, 0xdc607156dc2d05bd, 0xdc11c9c1dbef2263, 0xdbc5b58adb977227, 0xdb89f37bdb5cc62e, 0xdb27ce39daea6300, 0xdab9444cda4fbfde, 0xda38db68d9b8c328, 0xd99c757dd9573cbb, 0xd93fa294d934d608], fw [0xeef6743feeb2524d, 0xeeb13b7deea95464, 0xee8b9f99ee8363be, 0xee3eec11edf4a2af, 0xedbfb0f5eda60a42, 0xed828674ed3c861e, 0xecf810d0ec6ee95c, 0xec448f46ec1ce07c, 0xec11ec17ebf30723, 0xebe70467ebccb355, 0xeb688878eb4a315b, 0xeae679e0ea8e61f6, 0xea492934ea4622e7, 0xea34f044ea348d18, 0xea31e55fe9fb2df9, 0xe9b6ae07e9648f8c, 0xe96075f4e94ad30d, 0xe945fb4be92c3863, 0xe923b7a3e9059a4b, 0xe8f322d1e8ea2684, 0xe8ded74be8749b48, 0xe8462576e81daf94, 0xe7edebb0e7cf085b, 0xe71473d2e6f49c5d, 0xe6b6b362e6a7fa7b, 0xe65e5e51e6415efb, 0xe6213055e5b75b28, 0xe5b10793e5a7bc2a, 0xe59b69b4e58bc63f, 0xe5746511e5669c02, 0xe5628368e53d2f29, 0xe53ad8aee529c74b], fw [0xfbe75043fbc8e646, 0xfba7931afafc09f5, 0xfade371efacdb7c0, 0xfa98fe5cfa972deb, 0xf9cbbd9ff9bc9482, 0xf9bb8ce5f9a67ab9, 0xf99d9a96f99657de, 0xf9789126f9665c79, 0xf8c7dfebf8a5e205, 0xf815bd7ff800aec8, 0xf7c2bf51f7aa1af4, 0xf76c1c4ef7545337, 0xf701df53f6b3ffbd, 0xf68bead7f63a87f5, 0xf5f54f33f5f0bc15, 0xf571ffc6f5304dc6, 0xf5287e5bf48bb753, 0xf4103a2ff3f6e6e4, 0xf3bd9c86f3988ded, 0xf38454fdf37d3b3a, 0xf372a798f3500630, 0xf2e82750f2dc4a65, 0xf2d7ef93f2c24cac, 0xf298dfd3f28cb00e, 0xf27d13eaf253a711, 0xf1563e21f155a778, 0xf11bc4c2f0d1455d, 0xf07c58e6f0451ae3, 0xf01f741aeff1c419, 0xefa6cf2bef99aa4c, 0xef6e94c3ef4c3016, 0xef0d438bef0c1726], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffee677bffeb19b7, 0xffd5042afed65c3b, 0xfeba74b6feac982c, 0xfe6e658ffe6a338d, 0xfe5012bcfe4ff288, 0xfe421533fe38d60d, 0xfe1e06f9fe16fed0, 0xfe0da577fd8d7cf1, 0xfd3234e6fce24bf6, 0xfc5a8ae1fc44b6d9, 0xfc378c09fc206d9f, 0xfbf5d97cfbea8fdc]]
def HTl7 : List ℕ := [fw [0xcf59e9f0cdbf909, 0xcbdde320c999691, 0xc91af780c78a570, 0xbe569880bded130, 0xb90b22d0b56568c, 0xae82a7a0a69732f, 0x9e89c1f09d4632f, 0x9b9231909a90225, 0x98da9d6095315ed, 0x929c63208bc54e5, 0x86720e60831ee5a, 0x83184480821e824, 0x7e5df33079fb154, 0x784670c073f2e4a, 0x721db6c06dcafc0, 0x67b397e0659aad8, 0x5ebabe005cdd869, 0x5b18916058189f7, 0x576e70b04f877b8, 0x4b33ef6049b4879, 0x49af45d04560fb7, 0x3e208a403cfadc6, 0x39962a703992be3, 0x3926415035cc025, 0x35037da034d2b53, 0x30b35b602fe2d4b, 0x2e078ed02dfaeea, 0x2abc9860241110c, 0x21fd37301e4d7d4, 0x1de8cac0172827c, 0x139b8cc00617d25, 0x3647b00015ddc], fw [0x1b45aaa21b1cc040, 0x1b1788a11aeb028a, 0x1ab532ed1a6ffa2b, 0x1a2ccc5f1a049389, 0x19f7a70d19a04607, 0x198fee2e192f050f, 0x18fe0fe818f54918, 0x18e5d3481839844e, 0x173491ca16744f07, 0x167072df166a1ec1, 0x165372a815e71b71, 0x15db355e15d46d9a, 0x15c415c115875caf, 0x1560df8d14bc8156, 0x14b8c428145fa419, 0x14258de313b8d7e8, 0x13475c8a130223c8, 0x12879a3b12741267, 0x1268776211f97d04, 0x11c823e81180e901, 0x113543ec10ee784f, 0x1093cbac10656efe, 0x1062b2ff103c0225, 0x1028cc6810258673, 0x101bcbd11001cbdd, 0xff223210fd22d85, 0xfbb5c410faeab2f, 0xf82b5240f22d6f1, 0xede57590df06e90, 0xd5982430d348b2a, 0xd3253d00d27565f, 0xd1f127f0cf6c5d0], fw [0x2a9c9cff2a436dba, 0x2a08e61529b9a2db, 0x296b63bf293008ed, 0x29223929291afb2f, 0x29004f2d287870ea, 0x2873394b282e0089, 0x2824eb9827f9e064, 0x27f01d2f27d0f72e, 0x27855219272c3c4d, 0x272b22a326fbf6b1, 0x26b6bdef26a9356a, 0x263d0da825d6a476, 0x25c0eca825245431, 0x251659f1248ed5d4, 0x243fda7124190303, 0x24051ec123b979ac, 0x23af2352236f20ac, 0x2369ea90235f4a36, 0x2351ca7323484134, 0x22b38105225d4ce7, 0x222948fd21bb54c3, 0x21a6cf6d21844aba, 0x21761c01214d3846, 0x20916c761fe7ec7e, 0x1fb3778f1fa3483f, 0x1f23d4921ede9bd0, 0x1ebde5eb1eaad959, 0x1e91747a1e8b61b4, 0x1e597d8f1e4a055b, 0x1e0dd87a1e0da5f0, 0x1db671bb1d59d0b1, 0x1b75d8051b70f6a3], fw [0x3ca9cebf3c7d88ce, 0x3c6495fd3bbe9a7a, 0x3b813a833b732f58, 0x3b628cd43b00a899, 0x3af76f0b3ab23649, 0x3a6def6a3a09dd34, 0x39ecc8df39d2dfde, 0x39c0abc13998a8fb, 0x3936302f392d6b2a, 0x38c91f6e38418923, 0x37b74ba9379100de, 0x378d8c553775318d, 0x376496bf371f5dfd, 0x36aa6b44360385bc, 0x35c0b545354bcdd9, 0x3546f61735382e95, 0x352ca7d835069517, 0x34e76f163499cf38, 0x34942ff334860c1b, 0x345b0e6134472042, 0x33f07c4c3381c9f8, 0x3381981e336a82a1, 0x3290762632268f6d, 0x3210d4c3316796ce, 0x30f8262630cad156, 0x30859894302a0c21, 0x30273e0a2f69194c, 0x2f5acf272f4e1e15, 0x2f0280172efa44c9, 0x2e4ec7152d9bbe61, 0x2d5b068b2bad716a, 0x2b8245a82b00b989], fw [0x4eb84ca34eb78d4f, 0x4e530a5e4e485bd6, 0x4e0323144daf683f, 0x4d1b5ee04cfa7971, 0x4cb2e4da4c328143, 0x4c1ef8224bf85e79, 0x4bd9bf604b966b0e, 0x4b94869e4ac5e3ce, 0x4a54f4414a0fbb7f, 0x492ea1044908796f, 0x48db96e0489fc213, 0x483c08ae4820974d, 0x47d80d7047a653a6, 0x470e628b46c19590, 0x4665ccf94662a10e, 0x4601d0ab455d997e, 0x44a81cd7447b2ae8, 0x4477658143c35ccf, 0x43a8c5d74382ffd2, 0x43586ede42d32e73, 0x4293df3f428fbd8c, 0x424d21bb41767f15, 0x4152459f40ecab2c, 0x40c2e8b8406f8bc5, 0x403d5a973f9d6c7c, 0x3f62e4d73edde0fb, 0x3ecd4e773ec34778, 0x3e8b912c3e7e0eb6, 0x3e56eeed3de39c71, 0x3d9a84c73d866d32, 0x3d2af5f03d20d2bf, 0x3cf943973cdf50db], fw [0x6121b6f96115f1fb, 0x609297e65ff8479f, 0x5fe71b6a5f5864a5, 0x5e65bff55e3ca877, 0x5e0006b75df661d3, 0x5d702e1f5d68fc85, 0x5d6460b45d4a198e, 0x5d320c325c9655bb, 0x5c133df95bec3956, 0x5bddda435b88d9c2, 0x5b83b8fa5b7adaa6, 0x5b4e6e375aa6797c, 0x5a562a1b5a35217f, 0x5a2a89665a10f159, 0x59b8da4759a127a5, 0x5994c90058eb46f9, 0x58d824f058d7b01c, 0x58b6ee065889c44b, 0x584d549a5830ba9d, 0x58200cad579e785c, 0x57974a4256d63b01, 0x56a8e2e65646a9ee, 0x55c8f093547ee834, 0x543cf7b2541d463a, 0x53d80d7853a057a6, 0x52842510526bd904, 0x525342595201c7c0, 0x51a16b3651277229, 0x50a4ea90509ad89b, 0x501d4f61500d4bdb, 0x4ffc062c4f157be2, 0x4f124aac4ef39bd6], fw [0x724957fd72214317, 0x71839e547176c55a, 0x71334e017118fadb, 0x71183392708a7912, 0x705d1ac6704fbb78, 0x7019e9346fe0d38e, 0x6eeec7c26edee74d, 0x6eb0c3046e71a2a5, 0x6e60a0506e2c69e3, 0x6e271d156e17cc91, 0x6dd2016a6dcc277c, 0x6cd0dc2d6c3178fc, 0x6bd858ed6ba052a0, 0x6b52127d6b4395a8, 0x6b2f5cb86b0cd9bb, 0x6aaf320569b5f60f, 0x6940d8bc692a227a, 0x68d1de5e68a4224a, 0x686e279e67e8bdc6, 0x67d02c2c67778056, 0x673b145966f723a6, 0x66f079aa66ca847b, 0x66ab40e8669b8bc5, 0x668170eb662e7155, 0x65ff7b906566afeb, 0x6515455564d23717, 0x6409f3886400a4d1, 0x63aba7e963848638, 0x63207c9263083f00, 0x62846de062642797, 0x62547833620652bf, 0x61c650c161775002], fw [0x83844286835ecdb4, 0x834018fa83133e8d, 0x830eaed282e05598, 0x829e1ef481d91ae3, 0x81819ae9815c6c2b, 0x8124f2c98116c2e8, 0x80c7c38a8051a6f9, 0x7fbedf267f7b6648, 0x7f68d2037f49ac02, 0x7ef9d7a57dfd881d, 0x7d630da07d552306, 0x7d2233cd7d13d3ed, 0x7cf27dc27cd17f18, 0x7bf660837bb25db9, 0x7b98bcb67b7e900d, 0x7ae7d5807ad0d9c4, 0x7acda11c7aaac7a0, 0x79e6062d79d601bb, 0x79d4946579584d2d, 0x7905a6ab7891c1c7, 0x785ed14b785660ec, 0x782bdde677ae6c31, 0x767e02f6766ff0bd, 0x765e83ee764855cc, 0x762edd337608bbf8, 0x75ec96a87594f378, 0x758c74c07567e5c5, 0x7508772d74d33100, 0x748df83e748a887f, 0x743e055e738858dc, 0x735a057973506095, 0x72903d75727c7d5f], fw [0x937d395f93414ed4, 0x92bbd844923aee2e, 0x92389ad6922b7dda, 0x920b15b191e8cae3, 0x913b7f919036145a, 0x8f73d79b8f5c8e7b, 0x8f2e93278eb24bef, 0x8e8790e18e696238, 0x8e1cf2768e16660a, 0x8db112778db05fae, 0x8d82cc9e8c57cf37, 0x8bff30ef8bd801b8, 0x8bbfd5168ba2548e, 0x8b287f9c8b278629, 0x8abbb8748a4a8d9d, 0x8a2d2fc289e7f700, 0x891a556488e9361d, 0x88e04ba288715144, 0x885c7bff87d3ac81, 0x8733808f8730450f, 0x86eb0c4d86da873f, 0x86d9f67c86c6d2e9, 0x86b3fdd7868b4d8c, 0x86723254866ec515, 0x8669f761862188b5, 0x85b21196856cd8d4, 0x855f921c85463198, 0x85147335850a1cdb, 0x84ea3b4c84c4e419, 0x84a578d7849753a0, 0x84939bf7843367e5, 0x83b0e21d83a40676], fw [0xa71d72f1a6f5b0bb, 0xa63ac6bfa61dd41f, 0xa607ef6ea56a5193, 0xa4bcd096a4915b7f, 0xa4732e45a4452355, 0xa43d3736a3d2dacb, 0xa3aac5e5a3456d72, 0xa32871c2a31c5c02, 0xa22dc5e5a1788dc9, 0xa087f9f4a01788ee, 0xa007025e9fdb9e63, 0x9f9cd16b9f994c21, 0x9f447b8d9f112f64, 0x9eff42cb9e3a4a64, 0x9e0733fa9de7cfd4, 0x9dcb50069dacb55c, 0x9da5c8ba9d8111a9, 0x9d0f3bef9ce36df5, 0x9c3486019bc3f623, 0x9b8a52e79a5b612c, 0x9a496beb99b5393c, 0x99adb22e996724cd, 0x98f177869892f38d, 0x986560009801142a, 0x97b8c6f1978e098f, 0x96e1adfe96d23157, 0x963bfc4c95f6c38a, 0x95cd01ee959b4c60, 0x9587c92c94e0f8d6, 0x9471f86b943637e9, 0x93f2060593f0ff27, 0x93c5a80b93806f49], fw [0xb6d28c8bb6929e8b, 0xb6444603b5f0b6a6, 0xb5e459adb5d9983c, 0xb5b9c05db5b63fdb, 0xb59f20ebb597f13b, 0xb56f16a7b552ebb1, 0xb5496094b53ba7c2, 0xb52154ccb4f79867, 0xb492e974b3bd6ad4, 0xb39111d0b2ffc77c, 0xb2eaa1cbb1da6114, 0xb1820c1fb15922e9, 0xb12e8b75b10d7dd4, 0xb0e952b3b0c29eae, 0xb0a5ca06b06d4435, 0xb06d2a5ab049633f, 0xb0451574b019eea3, 0xafae046faed43e73, 0xae8f05b1ae6bb5ff, 0xae0e88a7ae08d51e, 0xadbe55b9ad9e5e1d, 0xad223f84acf74c67, 0xaca151edac957502, 0xac914d7eabe578a2, 0xab1efa9eaae94b5e, 0xaac6f90faa8a6ffa, 0xaa3cfcb1a9b0cabf, 0xa9566717a9362a00, 0xa908e302a888a903, 0xa862e775a85b23de, 0xa7767e28a77339f5, 0xa75cc75ea742c9a5], fw [0xc6f5d833c6d306fb, 0xc69523a1c6816f52, 0xc5d75f9bc5c7291c, 0xc55f458ac4fb5b13, 0xc3f1d91fc3724db1, 0xc362d3e0c346d46e, 0xc32ab91ac318547b, 0xc2e4e058c2c94b34, 0xc2bb25fdc2ae6923, 0xc27c3e46c268fbf1, 0xc1e34c31c0a2d74e, 0xc085de40c01b69c8, 0xbfa67544bf9f2290, 0xbf3611bebef0d8fc, 0xbef0352abeb32161, 0xbea88d86be9d364f, 0xbe78ad9ebde2a7c5, 0xbdc8db04bd9b333c, 0xbd83a242bd6e3782, 0xbd4732dfbcf9ab8a, 0xbc8f2b2fbb6485c8, 0xbb5f9644bb1f4d06, 0xbb1b9d8bbaefc289, 0xba7df02eba38b76c, 0xba38adacba03bebd, 0xb9fad412b9e4bdd4, 0xb9bc8f13b99eecf4, 0xb92cd98db8f18252, 0xb8d649d0b8c4f5fb, 0xb88ea6cfb87aab48, 0xb7dd70f7b7dc0283, 0xb7059934b6db6137], fw [0xd58fabd8d4d086cd, 0xd46e5d85d44a33ec, 0xd42924c3d3f0d44b, 0xd3ebfc89d3e5e000, 0xd3c9b8e1d3bdbe21, 0xd3ab9b89d39027c2, 0xd30d816bd2ec26b4, 0xd2e82fa7d21bebde, 0xd1f2aee6d195f7cc, 0xd14d4939d0fd4c80, 0xd0ea4dfcd0d10201, 0xd0cdfe5bd09861bd, 0xd088c599d06f36df, 0xd02d799fd0234959, 0xd00c9d40cfcf15c0, 0xcf7f2fe7cf5698c8, 0xcf272105cf168dd5, 0xceb826a7ce305258, 0xce26d679ce0f1e82, 0xcdc10aa0cd215ca2, 0xccfb4c29ccb0ccc4, 0xcc7fdd49cc4c8d37, 0xcc40c4d3cc40471f, 0xcbe75a31cbb1bbf1, 0xca9828b8ca74d6e7, 0xc99607ccc943b74f, 0xc8bb46eec87b3547, 0xc84b7333c81b81c4, 0xc8063a71c7f7f23f, 0xc785d2e1c7345fd6, 0xc7322480c72f6952, 0xc7183fbdc712acdb], fw [0xe74cada8e73fdeb7, 0xe7234cf7e6d85809, 0xe64c38f5e6444cbe, 0xe63da004e6227060, 0xe5669c02e53d2f29, 0xe4bb620ae3d8a830, 0xe35eba60e32a4358, 0xe2684066e19ac395, 0xe14cb8dce0f9680f, 0xe0ef899de0edac9c, 0xe0e836e5e0590076, 0xdfea0618dfe6a539, 0xdfb5cc3bdf4a4c70, 0xdeb63b6ddeac6fb4, 0xde533c13de4c33bc, 0xde48006cddef8f11, 0xdde2ac35dd684dea, 0xdd5d599fdd505afd, 0xdd32b14cdd231528, 0xdd0d5742dc6cab9d, 0xdc4487bcdc433ec4, 0xdc289aa5dbef2263, 0xdbb09040db6bfd51, 0xdb0bae5ada894377, 0xda7c27ffda3e1184, 0xd9ff53a0d99c757d, 0xd9573cbbd8f732f7, 0xd8da0e48d8cc4c73, 0xd865b233d85b7e22, 0xd84c0b80d82fa046, 0xd7fd5423d7a024e4, 0xd6974080d682a52c], fw [0xf456569ff44faa81, 0xf3d0ee9cf3bd9c86, 0xf3a1ff2ef3a0692a, 0xf37e210af373bf5d, 0xf372a798f36914e7, 0xf2d7ef93f2cb7371, 0xf2c24cacf27d13ea, 0xf26adaf9f1c3fa45, 0xf1c220bff193f698, 0xf14fa322f1213ab7, 0xf0ffac11f0fd1539, 0xf0b13cbef08fb0f8, 0xf0898760ef9b9dae, 0xef8b0f30ef715f93, 0xeecf7e66eeb2524d, 0xee52f9d0ee336831, 0xee254d6aede4e4a5, 0xedd9a971edc81e2b, 0xedba0f58ed92e0e5, 0xed828674ed23ad39, 0xed2244f3ecf810d0, 0xecf19e99ecbf39c7, 0xec4f8483ebdfba05, 0xeba58726eba3b116, 0xeb5e7854eb286fc2, 0xea9e1db6ea19b02e, 0xe971cfaee96caad1, 0xe9617fb7e8e09060, 0xe8ded74be855a93e, 0xe813e198e809e291, 0xe7bf632ce7b2efb6, 0xe79adcbce77e8d8e], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffe1eb59ffd08187, 0xffcd8a35ff75fa18, 0xff622d83fe0f95e7, 0xfe02fde3fde6499c, 0xfd9bd325fcdcd637, 0xfc74323cfbcbab03, 0xfb979ec6fb620f8c, 0xfb4b8f9ffb0b7037, 0xfacdb7c0fa28b65d, 0xfa044037fa00d31c, 0xf9ff387df9bc9482, 0xf9bc7e47f93b6aaf, 0xf8f631edf8f1429d, 0xf86e4426f8213677, 0xf7c2bf51f79cc709, 0xf73f97caf7097411, 0xf6b3ffbdf65cddf0, 0xf63bf25ff636b366, 0xf5d0a306f54cff8e, 0xf516e83cf4c0312e]]
def HTl8 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffb0b7037, 0xfa28b65df79cc709, 0xf73f97caf636b366, 0xebdfba05e5669c02, 0xde48006cdd684dea, 0xdd231528d00c9d40, 0xcc40c4d3c712acdb, 0xc69523a1c3724db1, 0xb9bc8f13b1da6114, 0xb06d2a5aae08d51e, 0xad223f84a888a903, 0xa3d2dacba1788dc9, 0x91e8cae388e04ba2, 0x8871514486da873f, 0x8669f7617cd17f18, 0x79d4946579584d2d, 0x785660ec764855cc, 0x677780566115f1fb, 0x5df661d35994c900, 0x4cfa797140ecab2c, 0x3ec347783e7e0eb6, 0x3cf94397316796ce, 0x2f4e1e152a08e615, 0x27d0f72e27855219, 0x236f20ac19a04607, 0x165372a8145fa419, 0xd59824305ebabe0]]
def NB : ℕ → ℕ
  | 4 => 1
  | 5 => 2
  | 6 => 21
  | 7 => 16
  | 8 => 1
  | _ => 0
def HB : ℕ → ℕ
  | 4 => 0xa9611b7
  | 5 => 0x80b1bcb106d68499
  | 6 => fw [0xfbea8fdc, 0xef0c1726e529c74b, 0xd934d608cffde074, 0xc57f7c78b76a7b6b, 0xa97a7c949a4be347, 0x8c17a57f7c7101b6, 0x6f61d0926324a13d, 0x56a6ce714ab352e8, 0x3b6c872c2e93af26, 0x23af2352163d8330, 0x92bbd3f0003647b]
  | 7 => fw [0xf4c0312ee77e8d8e, 0xd682a52cc712acdb, 0xb6db6137a742c9a5, 0x93806f4983a40676, 0x727c7d5f61775002, 0x4ef39bd63cdf50db, 0x2b00b9891b70f6a3, 0xcf6c5d000015ddc]
  | 8 => 0x5ebabe0
  | _ => 0
def HT (s b : ℕ) : ℕ :=
  match s with
  | 4 => HTl4.getD b 0
  | 5 => HTl5.getD b 0
  | 6 => HTl6.getD b 0
  | 7 => HTl7.getD b 0
  | 8 => HTl8.getD b 0
  | _ => 0
def PTl4 : List ℕ := [fw [0x1d241002934, 0x1001f33100022030, 0x153410007340002, 0x5242000c324000b3, 0x31003a3310003241]]
def PTl5 : List ℕ := [fw [0x10c33400fe33403, 0x2b21000e72510051, 0x21000d931401a025, 0x1043330100a92520, 0x24831000ca33400c, 0x734502e7201008d2, 0x5200c720300db323, 0x150a12002221500, 0x5125100cf3010045, 0x251005f325005d31, 0x502c7340014a2020, 0x24f3210045323004, 0x2345003831302d73, 0x102d3a0401a7340, 0x150101001c31400, 0x533402903400036, 0x23201a620102f572, 0x300ac250000c3120, 0x3f5210015010403a, 0xb21001c334200b13, 0x101492250122340, 0x1d8310010020103, 0x3710102793400253, 0x6410258323012834, 0x1025c34103052130, 0x2531010102341044, 0x210022933002073, 0x420011201037f201], fw [0x934, 0x1001d205008c3310, 0x69341006434202c, 0x5330018634000503, 0x21004e3310253721, 0x171201023020101, 0x5033002202230150, 0xb300110340007d31, 0xd9330020d2320, 0x27d323008021000d, 0x5321050430102403, 0x2304193100150730, 0x51331039d30100, 0x5250005d340042c, 0x310003b301008231, 0x12330000c3430, 0x9353032230102d, 0x310001af32302713, 0x101e5313038c341, 0x15201038934000, 0x6f32000293300154, 0x2520373301005133, 0x13d25201543340, 0x33e342014a334025, 0x310000c2321005b2, 0x13016820102f7201]]
def PTl6 : List ℕ := [fw [0x21221003e10302, 0x7535000f8b1302f9, 0xb3101c236101f633, 0x200f5205002a0000, 0x2bb243002700002b, 0x7243023d70400023, 0x300057105027f205, 0x17c331024120602, 0x4020600ec260029a, 0x340004f104013d23, 0x17965002232060, 0x3210300e2220013, 0x936001e410500112, 0x21000e22101d3330, 0x1a221002a10401, 0x9571301cf2060027, 0x101009f75303a210, 0x400be350009d7510, 0x2b2350012132101b, 0x3b01009771402212, 0x13023732101d8105, 0x2c0206009024000, 0x4e260029c263000a, 0x350036e206029b26, 0x301a536201a23620, 0x2cf103011e714003, 0x3105003210200583, 0x302213620001000], fw [0x321102002d22000, 0x8310100d5341002a, 0xb53014aa21000110, 0x1002a734026c7040, 0x1a22501be312032, 0x5330008310401b93, 0x6001536300228350, 0x73221005d00002, 0xef10002cf10201b1, 0x360000421600f930, 0x3001722001323210, 0x28c1000023301007, 0x510501f236002f72, 0x6025a20602b2360, 0x175262008433203, 0x34a5200571040001, 0xb5302e2350003722, 0x1000173400663210, 0x3e000004f102006, 0x710502ce26100c27, 0x5301df6140010303, 0x97615026ab3002, 0x8e205029f72003c1, 0x2400151a3102ad21, 0x1e220600330000, 0x231206011e100001, 0xa202004e240004a2, 0x2601222060026213], fw [0x1ac321006b71200, 0x1423100342200067, 0xb530111342004726, 0x3e10400962200, 0x2c3600308204003, 0x9206006d22102232, 0x2102af221031c261, 0x3a2b30005db4200, 0xa8215009d1010033, 0x1040032104006a34, 0x100c9313016fa150, 0x1ac34001cc206019, 0x9350009710400850, 0x1f22100f9351, 0x27104033620402, 0xa6b30003d2250294, 0x210007b212018f36, 0x100da22102461000, 0x85103009f10102b, 0x5350033910301a02, 0x60003e7230007232, 0x1704022833003, 0x1c324003f2100170, 0x705010e35001aab4, 0x263a0400971020, 0x3a22102e236001f, 0x3240006a33200f81, 0x10031310004f101], fw [0x215313011e65101, 0xee303016b35002ef, 0xb0300ad230004121, 0x30037203022db310, 0x3d210001bb23000c, 0x321006b10301e12, 0x610292a140093221, 0x6710400db10500, 0x5f2430057704012b, 0x342005e243023932, 0x1022eb4001293410, 0x17a3500201321023, 0xd1000211360017f3, 0x21013e71000b8000, 0x9c23000b622100, 0x5d10302f33400193, 0xb5000002010399a5, 0x1009622101e82050, 0x271000018260001, 0x62600222b4000571, 0x102c8205039e260, 0x22221038710003, 0x11204004022101fa, 0x32100b8104012924, 0xa4360011e7540, 0xf2430349206011, 0x5342003b36001573, 0x4000a0000006bb41], fw [0x5c3600263a0501, 0x1e1020076221000f, 0x221023521001a530, 0x20001a5102753600, 0x77232015231003a, 0x720602f236000a01, 0x3009f1040156352, 0x15c753009d10301, 0x4165402ed31200b6, 0x22500b5221006826, 0xdbb4000971050, 0x26c1000083a1500b, 0x8b23015171000b87, 0x3400e33600292105, 0x3e036001de23000, 0x9f10001ee3210151, 0x75100d120202b033, 0xc31300c03500, 0x1100013d231018, 0x3210085104009f6, 0x14027d20602d1213, 0x14a715017a34003, 0x1c24000e921600db, 0x1040212205023d72, 0x302ec20502142060, 0x1417530139331013, 0x6216008d226003c2, 0x60026fa15036b321], fw [0x7e206033c36000, 0x1235002d33400020, 0x212034a33200f875, 0x14203014a1020, 0x32b34000ac21300a, 0xb2310126312010c3, 0x400159321016ea50, 0x11873000ae23201, 0xc2310016e7500301, 0xa030067b2100b424, 0x3006132101853400, 0xe221503a1260005, 0x7100005e22103362, 0x30006a301011c341, 0xb313014435003, 0x1eb2101b83210097, 0x10001d3340009e22, 0x1015c65400dbb530, 0xdb73403a3221011, 0xe104017321603162, 0x602ba1050301213, 0x23352010735203, 0x3710000fe2210151, 0x653011ea0501dfa0, 0x5030822100af1030, 0x2b5321016f754008, 0xc23101b9350014a6, 0x1002b435000fd340], fw [0x240221036221201, 0x26302015300001a8, 0x321000d26101d120, 0x601523510243b400, 0x15c1030007262013, 0xf202002c32300482, 0x400063500192221, 0xfb212009121601, 0x6f10201dd35000de, 0x2320000221002620, 0x2011eb23011e7340, 0x1e3210211350035, 0xf216014735101743, 0x5000ba32100a0a01, 0xc6232003310300, 0xce243015a1010145, 0x3210100be36, 0xcd23103af3600, 0x13a2210012315014, 0x1000004d203015a1, 0x50039202002a102, 0x14a105002710300, 0x3d22103451000179, 0x100014510402ef10, 0x5019424301411030, 0x57a5103e320500f, 0x721502b536000663, 0x60015110400bf321], fw [0x188302019310100, 0xe6221002433003a2, 0x74000bf36201a610, 0x4006e32302a83410, 0x6a3340345704013, 0xe650003d22600a73, 0x4003513500075102, 0x2a103018734000, 0x11206000e2060035, 0x2320176340037a34, 0x5a31400f93500, 0x2293400145734007, 0x5b31022933000262, 0x302a6b510135205, 0x27b12005d65001, 0xdd35101082210133, 0x205004a345022d10, 0x4f100006e3300, 0x165341011e101000, 0x5310004234000923, 0x62001a22600a9216, 0x3d205001e21002, 0x28340003a205016f, 0x104001f26100b620, 0x6001d26102293500, 0x2b03600001103003, 0x831302f9a4003b02, 0x60151b4001bd221], fw [0x423201a134001, 0xe82400161104027f, 0x204005f221000b22, 0x1022e75101013210, 0xc3312016f650015, 0xc104006b101001b2, 0x21016f10102c2321, 0x671030141b3003, 0xe320600e33030079, 0x2210179b43016f62, 0xd21001c91050, 0x1797310153104029, 0x363000ee33201d81, 0x5d10200e7226, 0x8633100d422100, 0xe6226015110303ad, 0x223003b331032b35, 0x23635001dd3210, 0x971030044360006, 0xa26201ad20300622, 0x2101a6103037b220, 0x80304016172300, 0x5f2630145105010e, 0x3600057b42005e26, 0x300d633200733450, 0x141104003e102005, 0x52320347100037e3, 0x5000782040153b53], fw [0x195105015b34001, 0x93104012f34300af, 0xb20012e343000f24, 0x1007822100db1020, 0xc8323006c221003, 0xd206003a20600b22, 0x21002c22100c5314, 0x1d5232007322000, 0x8f321015635102b4, 0x34002c3221008633, 0xec24002122400, 0x19510003c3260013, 0xf312022e65300023, 0x12029a36002ba100, 0xc1334014930301, 0x5cb3000c032500a2, 0x221011b221009620, 0x3009b26202467510, 0x831020156301010, 0x235100b8323023c3, 0x5102226530376731, 0x367260009435002, 0x8e204011d3600033, 0xa4102eb2600085b3, 0x1026f101015a7040, 0x10d21603a1230014, 0xf23201c910100751, 0x303bf35000b8101], fw [0xdb103015a10000, 0x6023103a12050246, 0x10200dc26001f836, 0x2007823002431040, 0x1c91020259303022, 0x20000073243011ea, 0x51022d1020042360, 0xef22100e221601, 0x18102000f326004a, 0x22000fb334027b32, 0x100f5313013b3500, 0x31c230022e104022, 0xd105017010003a12, 0x400032210018220, 0xc210200e933400, 0xc7221003424301c9, 0xb54019036001c974, 0x101f635100a43210, 0x33100004a243022, 0x210400b810300aa3, 0x3001d33600309210, 0xd8312002621203, 0x4c60201502100105, 0x3600246654026375, 0x1037a35001202600, 0x24365200bc232002, 0xc350011d35001e53, 0x32001a20300b6226], fw [0x18321003310100, 0x4f10502c224000fe, 0x20601d8a050075b2, 0x102a2321004e3210, 0x27a321011e251003, 0x2100026c1020170a, 0x210336260003e105, 0xb5243010734200, 0x3b340039d2060228, 0x360003e62001a6a1, 0x5013e10300ec3210, 0x383030051314022, 0x535201c722101292, 0x6000331020032105, 0x263a03000421000, 0xe332100943130073, 0x241024610103a271, 0x100b3102342210, 0x21e2030364221011, 0xf334011e32301f23, 0x500144360002e303, 0x341203011b32400, 0xf7216004e2300016, 0x2200022360015435, 0x100fb2620195a020, 0x1272020115221032, 0x17100133203008d2, 0x4303b3a1001df100], fw [0x220231001326000, 0xce21400f723200e9, 0x232011c351015021, 0x6008510501933120, 0x831050032721025, 0x83130260351013e1, 0x1033410002ac221, 0x67a4000b720601, 0x79102039e250026d, 0x1000241221027036, 0x1003c240027e1020, 0x1073620171203028, 0xa305017010301402, 0x21009fa04016e102, 0xbd22100b335003, 0x9e204025034000b5, 0x24100c8221000431, 0x2006b10501ba3100, 0x1332060222103012, 0x6352015c10201362, 0x6200a9232034d350, 0x1612002b32000, 0xb8710017436000c1, 0x232026c10403d336, 0x5d105011e1030, 0x196305022db54016, 0x4312022d742009d1, 0x31a340002e321], fw [0x4c321032026000, 0x1922101ce3610189, 0x2610049321017910, 0x30019202026c1050, 0x4b32100c2105032, 0xb36000d3221019d3, 0x35023c3500170104, 0x27e742038835000, 0xc631503362500027, 0xb5200b8105016533, 0x101a610201252500, 0x174216013734000a, 0xf10501d8a0400b87, 0x2401b73610006310, 0x1772610057b3102, 0x6c62500e721300e6, 0x24303a2750016823, 0x2039961003d27040, 0x25321002432100b, 0xa32500a010502fb3, 0x60009f1050067b31, 0x9d105033910001, 0x1132003a83600046, 0x210029f105012636, 0x2015234102393400, 0x533400192204003, 0x9301039d20502461, 0x40386350013a206], fw [0x7510003e320401, 0xbb22100f8105012a, 0x206013e10001b926, 0x202bcb5402fe1010, 0xba20302f0000003, 0xb330029a350003f3, 0x1202843400058352, 0x3c36101aab2001, 0x5023201d1314016e, 0x100012f312006710, 0x22936002cf1000, 0x7b3130073331023, 0x7240028c10100977, 0x23024a3200165351, 0x1d810102cf60401, 0x44221002b36001be, 0x3350259352002836, 0x29f74503656050, 0x2b72210057b5202c, 0xe206027e105000e2, 0x4002d3210145b41, 0x38834001c910301, 0x993030399b4000c9, 0x330001836102c721, 0x110200163610, 0x5f3140157321002, 0x9342004f74100dc2, 0x30036220603b7604], fw [0x33510101a235203, 0x34101023336101f3, 0x20200a0b41019121, 0x2dd10000873510, 0x126343026f10000a, 0x821601f4331009c2, 0x21003635003b7100, 0x1e526200c034002, 0x5e20401f83460239, 0x350002e36001b934, 0xf932103112050, 0x721200ba340015, 0x3a01010e32101d92, 0x6201c2341011c332, 0x1f03130033b5003, 0x7a36002853510077, 0x26100dc204029f71, 0x50256204009b3130, 0x1411000067b5100f, 0xb20600be34002072, 0x21030820500df302, 0x1f820300b810002, 0x18360021736000b5, 0x323038330300b432, 0x4003521201001050, 0x1de323027e101011, 0x9221005436001c32, 0x62005236100e8310], fw [0x208206030b22101, 0x4110503d13400093, 0x2200301100000230, 0x2013e10502f01040, 0x1c23510147332022, 0xa324020b22101112, 0x4100d536000fc330, 0x2d5206022533500, 0xb872301a6101033e, 0x36003df230008134, 0xa134100c12160, 0x1042300321a40022, 0xd103005632000e13, 0x101dfa140067631, 0x58302008733202, 0xb234000de3130014, 0x20202dd105016e10, 0x100afb4002db1040, 0x195b4200b8650004, 0xe250003d2040193b, 0x12003a2040185360, 0x11f21000dc20501, 0x4a10000f6220016f, 0x1000190350008132, 0x100dc221005d6200, 0x3651000205324029, 0x934101a531200083, 0x1001d8102008e261], fw [0xad206000721602, 0xfa1010097a010006, 0x321009db40030b20, 0x60252332029f1010, 0x2713200190340028, 0x4350009320300b52, 0x20005a2400335602, 0x308206021134003, 0x6330303131030066, 0x350009c206028e20, 0x600ce26203017250, 0xcd26202fe72101c, 0x9100038710503877, 0x4009433001e8221, 0x10e340009b30401, 0x51105027f2060263, 0x1000011201002930, 0x102e2340000e2010, 0x7826002dd102028, 0xf36002db10202212, 0x6302b53030220263, 0x38030302fd10401, 0x5233200e0331014a, 0x101018233000a434, 0x34f36101b3b410, 0xd7332009da31008, 0xd22000f731200163, 0x21011c3610118100], fw [0x34c104017421200, 0x3c341003b341007e, 0x20501d121201b133, 0x2c826001033510, 0x11f2160020302003, 0xe753013d323002a7, 0x4008a321013e723, 0x365b2401cd32101, 0x1d34003657410247, 0x2020095206034c10, 0xdf34300293410, 0x1be2310032753023, 0xd10102c436001523, 0x6102bc1010162350, 0x1c3361026132403, 0x4340026033500ed, 0x2610335104011733, 0x1031e704001f2060, 0x1b62210100b41023, 0x4360017910501187, 0x5002dda020066340, 0x30633002c824000, 0x9fa0500663300147, 0x3610311206001334, 0x200ff226016f1050, 0xcc3320010321000, 0x320100fd22600523, 0x100856100027604], fw [0xb6205020021300, 0x75331006e3210301, 0x102023b21002fe10, 0x201c2332004f6530, 0x79202005831201f, 0x72210078250021b2, 0x32016f723027a340, 0x12020400c720602, 0x5736001493210216, 0x321006d24002ec26, 0x1aa10502792320, 0x6b7520001105005, 0xf226005e22601f92, 0x160194220028a315, 0x4d221005c33203, 0x6510501fb33201e3, 0x2210033624003265, 0x40185321000c3300, 0xfc3120104361020, 0x8221002a10101503, 0x1201a53430103332, 0x54340005233102, 0x66232011e7230039, 0x212028c103004f75, 0x201e721602ec2400, 0x260262016536100f, 0x5206026c60500192, 0x3003f34201d9361], fw [0x2203620, 0x4235000f8730029, 0x1212002a105015b3, 0x310027105012c321, 0x15d33003ce30303, 0x96100007f21602b4, 0x360008375301d335, 0x8134102883400, 0x3cd206028ca0502f, 0x1221000110402753, 0x30028a2320120250]]
def PTl7 : List ℕ := [fw [0x31a60000310400, 0x2cf03002e5030009, 0x604002bf40001eb4, 0xca50002ef450, 0x46060002106000, 0x8765000734100333, 0x300003405001ca20, 0x11030006e3200, 0x29e500009100002c, 0x403002e750000772, 0x1002b40100067520, 0x21b60002ce12002, 0xbe42000e72100051, 0x2ef100010504, 0x1210000, 0x1a40001c6140023, 0xf20000d713000c72, 0x3002c5030006e530, 0x2b5010001105000, 0x57610031a400005a, 0x50002cf150010e23, 0x4665002bf4500, 0x19621001fa300010, 0xf13001a7050022b3, 0x3260400001040, 0x23e50000fa31000, 0xda06002ef15000ba, 0x6100036530006f53], fw [0x101000970300, 0xa66400064050001, 0xb520001723001570, 0x50003f3000051050, 0x40000031260000, 0x3e100009665002be, 0x40001b7100001610, 0x11b300003e4000, 0x27f300003f100003, 0x1e730000260, 0x5000410100296500, 0x10e100016604000, 0xa21001ca5000020, 0xb1000008661, 0xb53000073400, 0x31020017a400010, 0x5020010505000a76, 0x3000762500066530, 0x1b6300002104002, 0xe403000fa6100117, 0x210004102000fb30, 0xe321001110000, 0x10f2400141000023, 0xe300009764002ee4, 0x1001cb60002db500, 0xd6210001000003, 0x26030005b600011a, 0x400005662002ef21], fw [0xe6640018a4000, 0x80000002105001c, 0x6100004625001660, 0x600092050023f500, 0x2cf02000d665000, 0xc6640007a60000fa, 0x50000a1050007000, 0x6000000566000, 0x31b200004b240004, 0x741000b615000810, 0x50009102002fa600, 0x27030016706000, 0x3e420009626000b7, 0x500071010006102, 0x3b41000500000, 0x37120029f100000, 0x6050024b30000110, 0x40001b10001a3400, 0x2b620002706001, 0xfa600002724000e7, 0x630008102001bb40, 0x25e20000510100, 0xd764000c7610000, 0xa060006e30003171, 0x640100071060, 0x96030006104001, 0x57040000221000b7, 0x14002f6040010405], fw [0x9b230003f4500, 0x97340015a61001e, 0xb30000fb200010e4, 0x30004221000d1040, 0xc101000eb50002, 0x2704000460400127, 0x60007b400008621, 0x10f50000b10400, 0x5102002d1000018, 0x7100010e240009a0, 0x6000e1050008b240, 0x8745000f615000, 0xb6050006e42000d1, 0x20024b40000d603, 0x7b64000c10500, 0x77410003f500010, 0xa400006f200005a4, 0x1cb5000337300, 0xb1060018b40000, 0x3f20002f10000017, 0x16000f7150002602, 0x326050005b5400, 0x574100077400016, 0xa410014704001fa4, 0x9000002cf050, 0x41050018b50000, 0xa103000f71400031, 0x300091040010e54], fw [0x6502000d20500, 0xd625000d613000c, 0x6230006f45001960, 0x4000f0000010e300, 0x102000db01000, 0x3e30000cb520000a, 0x61000c7210012665, 0xbb63000b73400, 0xf1040002604002e, 0xf300004706002410, 0x1cb2000137640, 0x11664000e100000, 0xa1040004a6100007, 0x400221000006f30, 0x9105001e33000, 0x11a500011730002e, 0xf40000f1060006f1, 0x50005221002ce020, 0x321000010f30001, 0x27640003402000a6, 0x200316600001a51, 0xe703002ee3000, 0x810100096250020, 0x603000ab50001572, 0x3000a70300117610, 0x1b210012604000, 0x35020007105000e1, 0x3000b0000006103], fw [0x6e10000aa5000, 0x18a6000146610003, 0xf42000fa60001134, 0x260300131050, 0x110000005a52002, 0xc500000010300121, 0x400187640008206, 0x2ca04000c22100, 0x15b300022b60001e, 0x705000f610000262, 0x10002103000fb630, 0x177610011101000, 0xf7340016761000e6, 0x40010000000e706, 0x12606000b70400, 0x15714001b2300004, 0x6030000261001510, 0x121020010e200, 0x247600014764000, 0xe104001010300111, 0x5002b100000d105, 0xc104000110100, 0x64020008603000b, 0x10500302060006e4, 0x1001366000117500, 0x104010010105000, 0xd1000008606001c7, 0x1200276200002100], fw [0x1d764001b66500, 0x25f30000eb210027, 0xf1000041040018a5, 0x1a61600171050, 0x3f430019661001, 0x6105001010400151, 0x60001a30000da21, 0xb321000ca5200, 0xb520003e520005, 0x6210003101001410, 0x50006e4000021020, 0x192210011b53000, 0x7b410033b3000117, 0x310016a500003f32, 0x1c763001ca6000, 0x1b76400017100024, 0xb6000022210010e5, 0x30000601001a7150, 0x24b500010b52001, 0x976400107230006f, 0x500018661001e605, 0x4621000bb2100, 0x7a4000011020008, 0xa210017760001310, 0x40017664000ba600, 0x166640000604000, 0x9a21000f10500156, 0x15000b7210023e04], fw [0x1ab40001473400, 0x1616000bb30001a, 0x1050027e40001910, 0x4001e7650006f430, 0x117600010f21001, 0xf605001050300086, 0x5000fb610019a50, 0x1c1050006e5200, 0x1b1010000603001a, 0x1020030604000ea5, 0x27f5000191050, 0x13100001e740000, 0x6b20001d66500007, 0x300051040016a30, 0x9323001bb2000, 0x25e04001c710000a, 0x6030016000001810, 0x4000e350002f6050, 0xa6060030a06000, 0x34010018a2000121, 0x50014b500013a20, 0xbb60001710100, 0x2ee500001b510016, 0x101000fb21002436, 0x13b5300137340, 0x151040022723002, 0xdb30001810500111, 0x4001c6640014104], fw [0x2ce05000350500, 0xd2060023e410020, 0x62100181010025e5, 0x4602001a1000, 0x7a500000106003, 0x100001710400161, 0x40031b300022764, 0x1d104003123000, 0x236040015105001f, 0x625001ba50000fa2, 0x2ee100006f400, 0x14101001e661002, 0x3f300029f2000296, 0x200018b530018734, 0x17b30001f72500, 0x6500001b0000009, 0xa050021b400001a2, 0x1000d614000c6210, 0x1a0000005a30000, 0x6f410016b53001bb, 0x60002ee400016731, 0xa704000d60600, 0xd616000c6260020, 0x100001ab30001c10, 0x30003f410010f400, 0x3f12001b104001, 0x1b500010403001f7, 0x210010e510014b53], fw [0x29f40002310500, 0x127050007b31002b, 0xe030029e40002010, 0x5002210500065050, 0x86040001613001, 0xf000002110600235, 0x4106002d740, 0x82210013a5000, 0x9221002ca05001f, 0x1010003105001876, 0x6f10001db030, 0x20106001d734001, 0xc104000430400021, 0x1001b105001e105, 0x18b300031b6000, 0x2fa300001a60001a, 0x1060018b31002466, 0x2001f106001ca300, 0x29f500010f20003, 0x1a20000c60400127, 0x3000e102001b615, 0x22661000962100, 0x11060021620000d, 0x101000c102001bb1, 0x30029e10001b7340, 0x2d3400006e15001, 0xab240024341001a7, 0x45000d715000c724], fw [0x18a510008a0600, 0x870600251040020, 0xb640011330002474, 0x17b5000207450, 0xc1000006e12000, 0x7a3000316300027e, 0x3000006210003e20, 0x161000001b5000, 0x8106002ef200007, 0xb6000136040010e4, 0x7102001fb640, 0x6105001f741002, 0x54020025f040027e, 0x20001f3020014a51, 0x251050019a0600, 0xfb60001eb24001e, 0x745000e603002410, 0x1000a60400034030, 0x17b600013a60000, 0x51060023101000d2, 0x21001eb60000f710, 0xd6040031b5000, 0x2704001e3400022, 0x1040020606002110, 0x50031a5000337040, 0x13b600024105001, 0xa6060007b5000234, 0x20003e41001d105], fw [0x21705002573400, 0x27000000b101000b, 0xa3000231040010b3, 0x10f10002bf030, 0x26010018a31002, 0x8103000fa4000035, 0x3001f1000027103, 0x11350002b50000, 0x18a61001bb500000, 0x7140006e50000960, 0x50003e1200261040, 0x17130024b54002, 0x47410006403001ba, 0x400023e510003e15, 0x7060018b6100, 0x23b5300274010023, 0x731000da05000ca2, 0x1000270500016140, 0xd6150008704000, 0xc6240012605000a1, 0x60021b640021745, 0x17360003370500, 0x26106001ba300013, 0x260001ab21001f10, 0x50027f4000091060, 0xfb400012101002, 0xce03002bf0500071, 0x47230005b40], fw [0x21b32001b61400, 0x28b5200065030028, 0x723001b313002434, 0x27e5000052600, 0x1b400027723002, 0x5704001ba200006b, 0x400001a20002db60, 0x1a10000c70300, 0x17102001bb300018, 0xa300006f120026b6, 0x30007b2100267340, 0x4a510001a50000, 0x1b20000020100151, 0x200231000017b40, 0x3501001826100, 0x3504001e1000031, 0x610000fa300006e1, 0x30003e450019a210, 0x3f130012704001, 0x96030029000001fb, 0x320031b400009606, 0x25500000e10600, 0x27e100002a21002c, 0xf04001b610000d10, 0x60029f30000c1060, 0x25e540027f20001, 0x8614001ca400005a, 0x600025b530000602], fw [0x18610000c60300, 0x1ea610011b600000, 0x764002ee200018b6, 0xd605002a1030, 0x113210025404002, 0x5e520023e200003e, 0x500027f150029103, 0x25f32000070500, 0x255040014b300021, 0x1000006400000650, 0x40021b6200171000, 0x7b30002d360002, 0xbf020006e450022b, 0x50001d6040033706, 0x19102000d30100, 0x1ba600025e300007, 0x321000c302001cb3, 0x2810400006060, 0x11b210009723002, 0x7104000260600234, 0x100206050023e52, 0x2d1010005a2100, 0x306050029b42002b, 0x101001a740000470, 0x5002610500073400, 0x326060009206000, 0x34040023f3200235, 0x1001fb62000f101], fw [0x2be020003e1300, 0x29f21001e261002d, 0x1050015605002ce0, 0x4002940000113600, 0x3e530018360000, 0xc606002c104002b1, 0x30029f450015b60, 0x6e20002740300, 0x25f500018b200010, 0x404001a706001b61, 0x2001910000097060, 0x6610020604003, 0x1a300003f53002c1, 0x1b600020a21, 0x27f21001cb4000, 0x470300275030001, 0x7630023f04002510, 0x1b3000196060, 0x1e324002d760001, 0xb71600117400026b, 0x200029e20002ce13, 0x2be41001a72100, 0x10e520003f52000e, 0x7500030606000640, 0x40010e5000002060, 0x46050029f15001, 0xea410003e430025f, 0x200004b040010e13], fw [0x2be050, 0x10e140029e30003, 0x603000470400026, 0x150021b300000100, 0x331000004a2100, 0x1050014b60002e, 0xf50000fb500006f5, 0x2000460100202210, 0x1d6020003f40000, 0x4761000810000192, 0x60014a50002cf25, 0x2bf250006e4300, 0xe7040003e32001a, 0x321000a702002950, 0x166400037520, 0x29e41002db40001, 0xd7060011b40000ca, 0x4100041000002714]]
def PTl8 : List ℕ := [fw [0x4020000e400000f, 0x1000005020000f45, 0xf05000010300, 0xe420000b410000, 0x7120000000000010, 0x2000040000001040, 0x4050000653000, 0xe3200007520000e, 0x130000e530000f53, 0xf520000e4300, 0x40400005010000, 0x5040000e450000f1, 0x300005030000e120, 0xf020000e15000, 0xe0300004030000e, 0x410000e020000105, 0x5050000e1000, 0xf410000f120000, 0xe0500004010000f4, 0xf430000e520, 0x1010000f32000, 0xf4200001000000f, 0x1500005000000f03]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 4 => PTl4.getD b 0
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | 7 => PTl7.getD b 0
  | 8 => PTl8.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 56 (Sgen 56 9 xsT PT) NN (idxGen NB HB HT) id poolT s
theorem z_0 : span (Z 0) 0 0 = true := rfl
theorem z_1 : span (Z 1) 0 0 = true := rfl
theorem z_2 : span (Z 2) 0 0 = true := rfl
theorem z_3 : span (Z 3) 0 0 = true := rfl
set_option maxRecDepth 1000000 in
theorem h_4_0_11 : span (Z 4) 11 0 = true := by decide +kernel
theorem z_4 : span (Z 4) 11 0 = true := h_4_0_11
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
theorem h_5_120_2 : span (Z 5) 2 120 = true := by decide +kernel
theorem j_5_0_24 : span (Z 5) 24 0 = true := @span_join (Z 5) 12 0 12 h_5_0_12 h_5_12_12
theorem j_5_24_24 : span (Z 5) 24 24 = true := @span_join (Z 5) 12 24 12 h_5_24_12 h_5_36_12
theorem j_5_48_24 : span (Z 5) 24 48 = true := @span_join (Z 5) 12 48 12 h_5_48_12 h_5_60_12
theorem j_5_72_24 : span (Z 5) 24 72 = true := @span_join (Z 5) 12 72 12 h_5_72_12 h_5_84_12
theorem j_5_96_24 : span (Z 5) 24 96 = true := @span_join (Z 5) 12 96 12 h_5_96_12 h_5_108_12
theorem j_5_0_48 : span (Z 5) 48 0 = true := @span_join (Z 5) 24 0 24 j_5_0_24 j_5_24_24
theorem j_5_48_48 : span (Z 5) 48 48 = true := @span_join (Z 5) 24 48 24 j_5_48_24 j_5_72_24
theorem j_5_96_26 : span (Z 5) 26 96 = true := @span_join (Z 5) 24 96 2 j_5_96_24 h_5_120_2
theorem j_5_0_96 : span (Z 5) 96 0 = true := @span_join (Z 5) 48 0 48 j_5_0_48 j_5_48_48
theorem j_5_0_122 : span (Z 5) 122 0 = true := @span_join (Z 5) 96 0 26 j_5_0_96 j_5_96_26
theorem z_5 : span (Z 5) 122 0 = true := j_5_0_122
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
theorem h_6_1296_8 : span (Z 6) 8 1296 = true := by decide +kernel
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
theorem j_6_1248_56 : span (Z 6) 56 1248 = true := @span_join (Z 6) 48 1248 8 j_6_1248_48 h_6_1296_8
theorem j_6_0_192 : span (Z 6) 192 0 = true := @span_join (Z 6) 96 0 96 j_6_0_96 j_6_96_96
theorem j_6_192_192 : span (Z 6) 192 192 = true := @span_join (Z 6) 96 192 96 j_6_192_96 j_6_288_96
theorem j_6_384_192 : span (Z 6) 192 384 = true := @span_join (Z 6) 96 384 96 j_6_384_96 j_6_480_96
theorem j_6_576_192 : span (Z 6) 192 576 = true := @span_join (Z 6) 96 576 96 j_6_576_96 j_6_672_96
theorem j_6_768_192 : span (Z 6) 192 768 = true := @span_join (Z 6) 96 768 96 j_6_768_96 j_6_864_96
theorem j_6_960_192 : span (Z 6) 192 960 = true := @span_join (Z 6) 96 960 96 j_6_960_96 j_6_1056_96
theorem j_6_1152_152 : span (Z 6) 152 1152 = true := @span_join (Z 6) 96 1152 56 j_6_1152_96 j_6_1248_56
theorem j_6_0_384 : span (Z 6) 384 0 = true := @span_join (Z 6) 192 0 192 j_6_0_192 j_6_192_192
theorem j_6_384_384 : span (Z 6) 384 384 = true := @span_join (Z 6) 192 384 192 j_6_384_192 j_6_576_192
theorem j_6_768_384 : span (Z 6) 384 768 = true := @span_join (Z 6) 192 768 192 j_6_768_192 j_6_960_192
theorem j_6_0_768 : span (Z 6) 768 0 = true := @span_join (Z 6) 384 0 384 j_6_0_384 j_6_384_384
theorem j_6_768_536 : span (Z 6) 536 768 = true := @span_join (Z 6) 384 768 152 j_6_768_384 j_6_1152_152
theorem j_6_0_1304 : span (Z 6) 1304 0 = true := @span_join (Z 6) 768 0 536 j_6_0_768 j_6_768_536
theorem z_6 : span (Z 6) 1304 0 = true := j_6_0_1304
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
theorem h_7_996_4 : span (Z 7) 4 996 = true := by decide +kernel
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
theorem j_7_984_16 : span (Z 7) 16 984 = true := @span_join (Z 7) 12 984 4 h_7_984_12 h_7_996_4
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
theorem j_7_960_40 : span (Z 7) 40 960 = true := @span_join (Z 7) 24 960 16 j_7_960_24 j_7_984_16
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
theorem j_7_0_192 : span (Z 7) 192 0 = true := @span_join (Z 7) 96 0 96 j_7_0_96 j_7_96_96
theorem j_7_192_192 : span (Z 7) 192 192 = true := @span_join (Z 7) 96 192 96 j_7_192_96 j_7_288_96
theorem j_7_384_192 : span (Z 7) 192 384 = true := @span_join (Z 7) 96 384 96 j_7_384_96 j_7_480_96
theorem j_7_576_192 : span (Z 7) 192 576 = true := @span_join (Z 7) 96 576 96 j_7_576_96 j_7_672_96
theorem j_7_768_192 : span (Z 7) 192 768 = true := @span_join (Z 7) 96 768 96 j_7_768_96 j_7_864_96
theorem j_7_0_384 : span (Z 7) 384 0 = true := @span_join (Z 7) 192 0 192 j_7_0_192 j_7_192_192
theorem j_7_384_384 : span (Z 7) 384 384 = true := @span_join (Z 7) 192 384 192 j_7_384_192 j_7_576_192
theorem j_7_768_232 : span (Z 7) 232 768 = true := @span_join (Z 7) 192 768 40 j_7_768_192 j_7_960_40
theorem j_7_0_768 : span (Z 7) 768 0 = true := @span_join (Z 7) 384 0 384 j_7_0_384 j_7_384_384
theorem j_7_0_1000 : span (Z 7) 1000 0 = true := @span_join (Z 7) 768 0 232 j_7_0_768 j_7_768_232
theorem z_7 : span (Z 7) 1000 0 = true := j_7_0_1000
set_option maxRecDepth 1000000 in
theorem h_8_0_12 : span (Z 8) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_8_12_12 : span (Z 8) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_8_24_12 : span (Z 8) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_8_36_12 : span (Z 8) 12 36 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_8_48_5 : span (Z 8) 5 48 = true := by decide +kernel
theorem j_8_0_24 : span (Z 8) 24 0 = true := @span_join (Z 8) 12 0 12 h_8_0_12 h_8_12_12
theorem j_8_24_24 : span (Z 8) 24 24 = true := @span_join (Z 8) 12 24 12 h_8_24_12 h_8_36_12
theorem j_8_0_48 : span (Z 8) 48 0 = true := @span_join (Z 8) 24 0 24 j_8_0_24 j_8_24_24
theorem j_8_0_53 : span (Z 8) 53 0 = true := @span_join (Z 8) 48 0 5 j_8_0_48 h_8_48_5
theorem z_8 : span (Z 8) 53 0 = true := j_8_0_53
set_option maxRecDepth 1000000 in
theorem h_9_0_1 : span (Z 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z 9) 1 0 = true := h_9_0_1

set_option maxRecDepth 1000000 in
theorem lower : ∀ t : ℕ, HasCircuitSize 6 fT t → 10 ≤ t := by
  refine prove_base 6 56 9 fT rowsT xsT poolT NN NB HB HT PT
    ⟨fun i => (2 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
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

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 11]⟩], 15⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17341853274267626411 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_126352__k10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_126352__k10 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17341853274267626411 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17341853274267626411 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126352__k10.upper, PEqualNP.Outside.V_meta_126352__k10.lower⟩
