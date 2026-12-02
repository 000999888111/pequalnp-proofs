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
namespace PEqualNP.Outside.V_meta_126089__k10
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
def fT : BFn 6 := fun x => (17072196899946987699 : ℕ).testBit (tableIndex x)
def rowsT : List ℕ := [2, 2, 3, 3, 3, 6, 6, 6, 8, 9, 10, 11, 11, 12, 13, 13, 13, 14, 14, 17, 17, 17, 21, 21, 21, 21, 24, 24, 25, 28, 28, 29, 29, 32, 33, 33, 34, 35, 35, 36, 36, 38, 38, 41, 42, 43, 43, 44, 46, 46, 48, 48, 49, 49, 52, 52, 52, 56, 57, 57, 60, 60, 0, 18, 1, 7, 19, 4, 7, 22, 0, 1, 26, 15, 27, 4, 5, 15, 45, 15, 30, 1, 16, 19, 5, 20, 23, 53, 16, 26, 27, 20, 30, 31, 61, 0, 1, 37, 50, 39, 51, 4, 37, 39, 54, 45, 58, 47, 59, 45, 47, 62, 16, 50, 51, 53, 20, 53, 54, 58, 59, 61, 61, 62]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0x72c7adb64daf697, 0xc30686d93f9da1c], fw [0x9c6dd9c3649a736, 0x8003767000061cff], fw [0xe78ebea78f1fa3a, 0x31c38781e3c7e0e0], fw [0xf80fe007601e700, 0x3e03f801fc07ff00], fw [0xfff95147fed0524, 0xbffc0001fff80000], fw [0xfeeffde40804000, 0x3ffffffe00000000]]
def NN : ℕ → ℕ
  | 3 => 1
  | 4 => 3
  | 5 => 107
  | 6 => 1228
  | 7 => 987
  | 8 => 53
  | 9 => 1
  | _ => 0
def HTl3 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffff9629564e]]
def HTl4 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff33cabe, 0x79d9e5b4248f4545]]
def HTl5 : List ℕ := [fw [0xa40ec99fa33b7364, 0xa255e4b79aec6b66, 0x98358d8b982a5a99, 0x9447cdce9341cf5b, 0x8f0d7c018d99b9b5, 0x8c3f2d5e8b5b6a97, 0x81888e137c45066b, 0x7c24c6a17a7231d2, 0x7a103538747c0ffd, 0x72ab9e8572a93b64, 0x71fc194f67f65888, 0x6785fbe7642f0b82, 0x633faaeb628cd80b, 0x60bac02f60321f3f, 0x6001f1b05f333a8a, 0x5e2a59155cfba1bc, 0x599d751b5594ead4, 0x5532ab4e53d65b96, 0x52c46db042e1a7fe, 0x3cc6a0fc3bf65a36, 0x3b2eea2d39d04cab, 0x39448a3a38de78dd, 0x37f5d03235a11265, 0x31c860e930673792, 0x2d10aed528998d8e, 0x26955248251b06b2, 0x2275dd2d21e470b7, 0x1b9f47281a032dba, 0x1917e442188a4ec0, 0x160b6b201218fdba, 0x1024b04909304664, 0x83fd4ab06698e5e], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffc983cb, 0xfc949275fb1c34c5, 0xfa1d5010f964553d, 0xf7be0824f6eb465a, 0xf6273ac0f53d9d37, 0xf3533e57f30bdfec, 0xf0bb1834efdbc6ae, 0xefa514e3ee4e33f1, 0xeac1bb71e4d6ac7c, 0xe3042722e2e45a24, 0xdef92f4cde4789e4, 0xdc9e8d19d50dc414, 0xd43586d2d3242268, 0xd2560710d054fbe3, 0xcfdfa903cfac2e75, 0xcbaf4232cab05d7d, 0xc9c523d1c8030410, 0xbb3072e9b5d79897, 0xb29f37e2b1510893, 0xb0f580a6ae6cf7b9, 0xaa3554cda92c8a38, 0xa84e19baa628095e]]
def HTl6 : List ℕ := [fw [0xee03d2e0ed78364, 0xe8559610e79cedc, 0xe3b0c5e0e16d7ea, 0xe0898300de7f5a6, 0xdd89eaf0d23b0cc, 0xcd698a20ca40ba0, 0xc1f45f10bd1ea9d, 0xbcbef210b9a7879, 0xb96a5010b93f690, 0xb50dc330b20aff9, 0xaad563f0a7c26a1, 0x9d9c53f09883c1c, 0x961ab27095d1ef1, 0x8dae08a08593e8e, 0x7da8c1107b76d0b, 0x7a87e9007a633b5, 0x785678a07508810, 0x74e2d4a05f556b0, 0x5ee019705e3f5d3, 0x598117e058c4048, 0x4d9e131048ec364, 0x466651c0453013d, 0x3fad4af03db42b7, 0x3dafc7c03a9cc0f, 0x3a568b50385c997, 0x356577f02faa7ed, 0x2bccb7802a8e354, 0x28abdf70265c52b, 0x1f8c7460172dfbb, 0x17148000155ebbf, 0x1118d7c00f438f3, 0xc4b02e006980e3], fw [0x1ece88721ecc3a32, 0x1e9002961e67b4a9, 0x1e66966f1df9a4eb, 0x1dc2f37f1d840219, 0x1d7a7c011d058ef4, 0x1ce461431cc40eca, 0x1ca594e81c74bd79, 0x1c5d50d71c2fe9d2, 0x1baa882b1b8b9baf, 0x1b197a481afb4e7b, 0x1addd3981acc954a, 0x1a97eeae19db3abe, 0x19a6c9c61922ab06, 0x1903e59518fb9530, 0x18bf06fc18a7e511, 0x18a532e61843cb35, 0x181f87021815e4a8, 0x18093cfb17fd7d4e, 0x17f8339017a64e31, 0x178c7866164cb269, 0x161b8004156ccdaf, 0x1522b0c514ca2b99, 0x14adde6e13df99cc, 0x138ced961325f21d, 0x1313d1ad1296a4e8, 0x126f4d671218b646, 0x120ae8301170262c, 0x11503f6411219620, 0x110c27fd106b4253, 0x1051670510285dd9, 0xf901dd50f6f75a7, 0xf1f40030f077ce5], fw [0x281979d827fe19ec, 0x27de300b27c6b729, 0x27a894fd2785ffd4, 0x276e6683275405b9, 0x274602df27213c7c, 0x26f897e826ecc1a5, 0x26b8c0fd269791f9, 0x25ff8cd22598ad44, 0x2552d2832543efc2, 0x25380ad02532ebbb, 0x2471180a245c7e0b, 0x2457d7a124401f2b, 0x23fd23e923fab3d7, 0x23f1f16823d82813, 0x23bfc76d2395e012, 0x2357749b23570fe5, 0x2327e33622c1d395, 0x22c0e2b822a1c2b2, 0x228e6fe7226e7f47, 0x22110e6d220a05d1, 0x21e8b6b321d8ccb6, 0x21aecb3d21a3df02, 0x21927e12216c1f24, 0x2166b82a2107af95, 0x21065d232067d375, 0x200e14dd20058762, 0x1ffb94311fc6c0b4, 0x1fc476ad1fbeba02, 0x1f9cb75c1f7d24d0, 0x1f7b448c1f5f3b7f, 0x1f1b81eb1f10214c, 0x1f06a2ad1efe8bbd], fw [0x3786eafc3768ecd1, 0x375b619536f80558, 0x36e4379a36c98793, 0x3677c7e935dbe695, 0x3597f97d3578e334, 0x34f7fc5534f525a5, 0x3428b9c53412bbf6, 0x33f7431d3343823c, 0x333c09363312ecc6, 0x32976c9d32377227, 0x32178b5f31681be8, 0x3142492031411df1, 0x310408e930d1fb68, 0x30bbd3ae307a38e4, 0x305debb92fb85987, 0x2f8290a82f534da3, 0x2ed982842eb5c38a, 0x2e83abf32e525ebb, 0x2e50e1942e46b233, 0x2e3596502e20e813, 0x2dae8fc62d97a7d9, 0x2d22035e2ced13d5, 0x2cdb34912c9b779a, 0x2c99a1722c6c9194, 0x2c61c4742c5e2b67, 0x2c4e137a2c3b115a, 0x2be28cdc2bb32223, 0x2b6993ef2b4f2ec5, 0x2aab14c92a6a035a, 0x2a1919ef29d52e3b, 0x29943d7528d817aa, 0x28c87d102849c263], fw [0x41d42b0741b14021, 0x416d2f8e41605f59, 0x410d596941060227, 0x4104afb540dbe2c1, 0x40c3f7fb40ac3122, 0x4066079f405ecf96, 0x402872be401b5df4, 0x400a98883fe0ce17, 0x3fd8118b3fc51346, 0x3fb206463f9c2fb5, 0x3f63cdb63f5dd07a, 0x3f4e958e3eb32191, 0x3e73c46c3e64e901, 0x3e2e5f233e29dc0f, 0x3deb237c3dd75b46, 0x3da89bd03d8c423c, 0x3d86fd053d2d2119, 0x3cd1b7623cc3e0b0, 0x3c2e3c643c084d1d, 0x3be7482c3bdaef94, 0x3bd2d2ad3bbe2228, 0x3b9f86953b88666d, 0x3b50d6273b1e93ad, 0x3ac370a33a7a3e50, 0x3a50f8583a400fe1, 0x3a3e0c4b3a374c9a, 0x39fa23d6399c65cb, 0x39793d54394f3541, 0x3917d5ee38f9e6c1, 0x38b216fa3897c1c7, 0x386c0fb5385a464a, 0x3802d72137bad46a], fw [0x4e79b55c4e2d1d29, 0x4e2bfe294dfeb497, 0x4dda61164db25c83, 0x4d7ad0a74d6cebe1, 0x4d4aa7434d215c0c, 0x4cd0013d4cbf747f, 0x4c60ddf94c227757, 0x4bcb3f8a4b88c470, 0x4b8183154b7b7784, 0x4b73dbcd4b586410, 0x4ac9cb984abbfaea, 0x4a322e5a49cbf5da, 0x49a2e19149251109, 0x48a7839e48a5cc44, 0x48a3412147f5cf2f, 0x47c5ae8647b240a4, 0x47a6e78f4797a116, 0x4765262347632f6e, 0x475eddf446ec7057, 0x467d66d746354217, 0x4620a0674600b99f, 0x45ed8ba245d74e91, 0x4555637c454eada1, 0x45365d62450042ad, 0x44e2b5c644e20e48, 0x44b4ea3b449f740e, 0x446bac2d445dc147, 0x443f64a6443d878e, 0x43d68f9c432881cd, 0x431521cb42ee8ef5, 0x42338deb4204e6dc, 0x4203946a41dae87b], fw [0x5c1614ea5bdee54a, 0x5b480c345b0b7ef4, 0x5af858545ae8eb44, 0x5acee6dd5a6a2ecf, 0x5a5d405f5a2bda2a, 0x59fdcd4f59ba0afd, 0x599452f559335bb0, 0x591532c358e5ca7a, 0x5898fdf95888a24e, 0x579a726556f90cbc, 0x56b2518056950dad, 0x5677fef15625ed21, 0x55f2a34055c12c98, 0x551c50bb54c247e3, 0x54be8f185497dbfe, 0x5415ebb4538fc690, 0x53805545535fcbdb, 0x53379db85334e6dd, 0x52bbee35529ee01c, 0x5279e0a5527483c8, 0x5246f93c5244ed3b, 0x5201403051cf32af, 0x51c623c851a1d512, 0x5137234d5107ac6c, 0x5104887951025b7b, 0x50f11f9550d04dfa, 0x50a68d07509c6320, 0x500576884fd8c710, 0x4fd3a65d4fbec59d, 0x4fa750684fa0ce7f, 0x4f182d8f4f0eab08, 0x4ee4b24a4ebfe0e8], fw [0x69511827693b5f6c, 0x693434476923639b, 0x68a4f43a6894d85d, 0x68874d526855517e, 0x682780b467fec957, 0x67e9a79e677cee16, 0x673f374d66eac2e9, 0x66a51c75664ebb5a, 0x6630277c65fe79c1, 0x65c7797c657ea6c6, 0x656b4716652c86c1, 0x6513f6316510c504, 0x6445321d6389fcbf, 0x6388c955636dde7b, 0x634cbcc16316232a, 0x63015bcf62d1624e, 0x62c68fbd626a66d5, 0x624dd80c61d27d99, 0x61595a3a6133d583, 0x611266e36108c265, 0x60321f3f5ff595d1, 0x5f71d76d5f458426, 0x5f4192505f1c9bfd, 0x5ed4928d5ec17655, 0x5ea5292a5e847c1f, 0x5e4f9ba75e3cdb66, 0x5e22c1385dde2531, 0x5dd5add85db3a1b5, 0x5d583a525d20bff5, 0x5ce844225cdb96ab, 0x5cc4fbb25cb4bd00, 0x5c8defa45c5b2aa0], fw [0x77dd92f477cb1aa5, 0x77799d7b776989d7, 0x775853c27713c7f4, 0x768878937687018a, 0x7614e33f76029b0c, 0x75f97e1575aa6cdf, 0x758993de756f51d0, 0x7565a9e27513a818, 0x750944ce74251883, 0x74075ad573b027af, 0x735483c47309c87b, 0x72c9b9f471fe2451, 0x71b2656f71745aeb, 0x716b248a714a491b, 0x7118d761710f8877, 0x70f6e55b70c2e364, 0x70c081fe7090dd14, 0x706e9c637047e949, 0x701ba5d36efd8284, 0x6ecb979b6e8ee481, 0x6de02ab76dc10297, 0x6d6d22786d1c89f0, 0x6cd052566cc876d1, 0x6c90ffbd6c569a52, 0x6c06d11a6bc9921c, 0x6bb932316ba600c8, 0x6aba4d7c6ab3edff, 0x6aa8488c6a94fdd7, 0x6a8c017b6a6b4e54, 0x6a537c9b6a224850, 0x6a055f9969a3d8ef, 0x6964d47c695497e6], fw [0x860dfc4b85d856f3, 0x85513551850f1796, 0x8509c86584c1b3f5, 0x84c075158477ac77, 0x84723c85845d045d, 0x8450155083a3e06d, 0x8346251c8280fa69, 0x8269f49581e4f454, 0x81e0263181dd3d82, 0x81adcde8818215b4, 0x80ef8e3e80392368, 0x7fd93d757fbead9c, 0x7fa260717ebfc8e7, 0x7ea37bbc7e4f6de4, 0x7e2004817e1df73c, 0x7dee8dd97de80bf0, 0x7db207ec7d9a4ba6, 0x7d8b26eb7d68b519, 0x7d1f12877d001a59, 0x7cf37a1d7cdc1c91, 0x7cca95ab7cbf5b61, 0x7cb422e87ca19f01, 0x7c8c42367c24fb5a, 0x7be63dd97bdd37dc, 0x7bb0373f7b8636b8, 0x7b16f3807aae885d, 0x7a849fd87a6121c8, 0x7a1faca479bd9785, 0x79a6a50e799c54de, 0x7985bb237961531d, 0x7911c46778dc77a9, 0x788022b178391938], fw [0x93c995b093c5e667, 0x9388242b931b82f7, 0x931b03d292b6c826, 0x92ae4026922fcadb, 0x9217af1891d6d472, 0x91d13a309198b431, 0x9161fd9a91130041, 0x90ccf6f790844b58, 0x9047548690449366, 0x90276dbe9007a7b1, 0x9002f9f08f99657f, 0x8f884f738f8658e5, 0x8f59a4548f486fd1, 0x8f3c70798f288909, 0x8f1d329b8e8575fa, 0x8e3d98598e2f0e8b, 0x8e2d806c8e156b7e, 0x8e04c6458dfd43bb, 0x8d9644b58d895165, 0x8d043dfe8cfd6f6f, 0x8c9861058c92d169, 0x8bfadf268b73aa67, 0x8b340d888b2b4d92, 0x8b0296e08afbfa71, 0x8aa8f9978a71a6d3, 0x8a5d525b8a43a338, 0x8a03b22b8a00f481, 0x898484998972c21e, 0x8951fe27894ccded, 0x8915aa0c88a180f4, 0x8878841c87aae970, 0x871355ab86e146c3], fw [0xa0bcb5329fbfd277, 0x9f789d9e9f1d3bc8, 0x9f185c0e9f123a49, 0x9f0c8e0b9eebc520, 0x9ee543379eb5d9d4, 0x9eb124549e8f26ba, 0x9e1e57139e135594, 0x9dece06b9de65e82, 0x9cfdfa729cec4755, 0x9c93ef349c610722, 0x9c5eeafb9c3143fc, 0x9b404c709b040c5f, 0x9b00713e9acf9b67, 0x9a9dd7c39a6df109, 0x9a39b33c9a2f2101, 0x99ff7b2f99ebdaff, 0x99cef8d999ce0487, 0x98fcc6ce98e044d8, 0x98d2dd0a98cf1fd2, 0x98be0aba98394390, 0x97fcfe4197963556, 0x978438d1970faeff, 0x96f6b55c96b5689c, 0x96a7a42696865342, 0x964606c895f7d0a7, 0x95b60d7195a8bf71, 0x957715fb95116068, 0x94fe782794e5f55c, 0x94cd346c94c9fe16, 0x94a6100c94788e70, 0x942251a894131fab, 0x93f4b63393d0c5be], fw [0xad76e51bad72ab4f, 0xad71d479ad280fee, 0xad03a5f2acf8166d, 0xacb1cc29ac7b1098, 0xac3458a3ac292b39, 0xac12810aabf931b8, 0xab5a89a2ab2f7684, 0xaa98aed6aa853936, 0xaa82ae13aa70c058, 0xaa5ba4edaa377ba7, 0xaa1fcc0baa037e9c, 0xa9e6b276a9dbd46d, 0xa9d53c21a9998268, 0xa968466fa9395eb0, 0xa9043ed5a8cbdd49, 0xa8711173a86961ba, 0xa7ccf894a7af14a7, 0xa7a8cf25a77a342f, 0xa6b55e65a5e8d3d3, 0xa5c80796a5c002b2, 0xa56ec053a533c818, 0xa4e7f71fa46fdb9e, 0xa412fadda3e453ce, 0xa3e3015ca3b74188, 0xa32f77bba2f29825, 0xa2af566da2a364ed, 0xa291540ea28f89cb, 0xa2795b95a25c7396, 0xa1ff1190a1d69f24, 0xa1b071b8a1917338, 0xa18961f3a12e5903, 0xa128c920a0e4a1db], fw [0xbe2d7a60bdfa8903, 0xbdeae678bde509b6, 0xbdcf8ce4bd73c961, 0xbc98e95bbc831e21, 0xbc2236c3bc0b6393, 0xbba30ff1bb9b0f0a, 0xbaf9f88bba9c2a55, 0xba955082b9b48e93, 0xb9966bcdb98317eb, 0xb9159faab8747a9f, 0xb77f9fdbb779fd3f, 0xb7433e0fb6bfc18d, 0xb680ae44b6274630, 0xb5547f98b511055a, 0xb4fdddc7b4a48283, 0xb43bbe67b3ae9fa1, 0xb3416f90b2e7195e, 0xb2e3f56bb2ce7177, 0xb1cf8cc2b19e328f, 0xb177177fb152193c, 0xb0f79a81b0d57595, 0xb0cbd094b0b3081e, 0xb0ab6249b0978cab, 0xb07a5079b059224e, 0xb056db9bb0387bbd, 0xafccebdfafae9d7e, 0xaf82c8baaf7d4827, 0xaf7b6bc4af57f6e6, 0xaf00c8feaef6e1b0, 0xaeb39a30aeb247be, 0xae9ee171ae1d03d0, 0xade9ac78adb0b0de], fw [0xcb1c6b1acb1c2d3e, 0xca524551c9ce9de5, 0xc9c91490c9a17030, 0xc932f8ffc91ea0d0, 0xc8ca2fdbc8c0d140, 0xc887af95c85d978a, 0xc848f131c8489943, 0xc846b8a0c81541f8, 0xc78f6938c757ceb8, 0xc7165d43c6ef519c, 0xc6a1e22ac63dd467, 0xc614f12dc5e3bf5c, 0xc52743a8c4e0c8c1, 0xc4cd1c6bc4b0cf40, 0xc48e0ea0c45e9ce3, 0xc449d3c7c437193f, 0xc3860009c3589dd9, 0xc32db87dc32c660b, 0xc2c98f3bc2ba0dbe, 0xc2a6d6d0c29995ba, 0xc1f5a4fec1ecc99c, 0xc1ea8b60c1cec58c, 0xc19f066ec162c068, 0xc1599172c149aba6, 0xc0f8b6c3c0f4aca8, 0xc0dad7e7c0378db3, 0xbfd62fc6bfb3111b, 0xbf930ea7bf8c5e01, 0xbf33b437bf328c62, 0xbeb42c66beaff384, 0xbe8d794cbe844893, 0xbe7de603be55f2ba], fw [0xd7bcf8d4d7b21892, 0xd78581c0d7809c21, 0xd7500a90d7400406, 0xd6d0fba4d6be141f, 0xd5ded33ed5cf75f3, 0xd5897fdad555c355, 0xd535dc8dd4f85510, 0xd4bd843ed4985af2, 0xd48a9b25d46f4bae, 0xd405b74ed3af555a, 0xd399763dd3583984, 0xd32a0a8ad2f80450, 0xd29912a6d24a2f24, 0xd222436dd1dd355a, 0xd16d52f5d1510eff, 0xd0e7973ed0da311c, 0xd0d8917fd0a3b107, 0xd04a9896d0239221, 0xcfc3ded3cfa286fd, 0xcf8015a2cf63595a, 0xceb2c60bceafbf48, 0xcea7e3c3ce7e7ec2, 0xce4f15c9ce4a2dad, 0xce2b8832cdd6c92a, 0xcdb9f585cda9f893, 0xcd94caebcd7f9a0d, 0xcd65c442cd426772, 0xcc90cb1ccc6b6e6d, 0xcc492c9ccc029e85, 0xcc01b542cbf10804, 0xcbcf8a7fcbaf4232, 0xcb8345e1cb6650d8], fw [0xe42baa97e40e72ce, 0xe3fa33efe3f50478, 0xe3ef615ee3aa62c4, 0xe3853354e356f06b, 0xe30454d3e2e42dad, 0xe25ff7afe23c4a88, 0xe22cda04e2275f56, 0xe1de52d1e1bdbdc9, 0xe1a223e2e16112fa, 0xe153eb52e150013e, 0xe03e1bebdfae7a17, 0xdf4e0f37df0ca97b, 0xdf0871e3def3bdd4, 0xdedc7356deccc42b, 0xdec1d4fedebb8983, 0xde4905c7de44658e, 0xde171ededdcddf76, 0xddcb0d30ddb14a3c, 0xdd4a2112dd099ebd, 0xdd014d27dcbb0b3a, 0xdc70ddd5dc41f201, 0xdbf7ee4fdbe60c76, 0xdbb612f5dba7900e, 0xdb855f17db84f4ec, 0xdb40c00fdaf9099a, 0xdabbe49bdaa23496, 0xda7b9614da7aa577, 0xda4a63e6da28e026, 0xd9c0199ed9772a25, 0xd91fd034d89b1f71, 0xd867e585d847cb23, 0xd80d92edd7c2028f], fw [0xf2367ebdf226c178, 0xf206dab0f1d5c8c6, 0xf1aee339f1a0e84e, 0xf17f833ef13c5cf5, 0xf0d6e411f0a20399, 0xf098f1f2f069d2f8, 0xf068f871f03d7840, 0xf01f58f9efe6b6d1, 0xef590be2ef11ed6b, 0xef1179a8eee7d21c, 0xee76b53eee5a272d, 0xedf14872ede8ac5c, 0xedda4c18edc49041, 0xedb45702ec6d60f0, 0xec59d19aec5113c5, 0xebfd5343ebe3d85a, 0xeb8d7eeaeb63f18b, 0xeb4b19f1eaccaa90, 0xeac89648ea7d2f22, 0xea39da3fe9e5eccb, 0xe98acfe5e9462878, 0xe943efe7e912793f, 0xe8ea5ea1e8dc8df3, 0xe85689c6e852c163, 0xe8450b32e813948a, 0xe7dda93ee7bdc53c, 0xe729ff7de70cbe28, 0xe6dab0a7e6951f8a, 0xe639db4de55bdc84, 0xe5576e67e5455aea, 0xe4ca4395e4bad5ea, 0xe460675be455d520], fw [0xfccc79a7fcc5bc33, 0xfcbf0479fc830d00, 0xfc6e0a8dfc51acde, 0xfc2adb1efc0e8df3, 0xfbfd2dcafbf640e1, 0xfbc6d77efb78cd5b, 0xfb1c34c5fafc29b4, 0xfaf760e7fabe40ca, 0xfab6741afa8e3617, 0xfa79e8a6fa76c50e, 0xfa05494af9fd44ff, 0xf9f7546df9a3fc46, 0xf9615787f9492400, 0xf94373eff8d6224e, 0xf8c7dad1f8b15a72, 0xf87dd368f81e6058, 0xf7de32b8f7de0437, 0xf7dce046f7b14a34, 0xf79fc23af79bc904, 0xf764de1af6f0cd5a, 0xf683e340f679f799, 0xf6701ecaf63337ed, 0xf5da3f63f5b501cf, 0xf58b5222f5654a6a, 0xf5503448f546ea8c, 0xf53d1992f446802a, 0xf40e6978f3f15dcc, 0xf3533e57f3479b75, 0xf326f5f2f3066cf5, 0xf2c0721ff2bf1fad, 0xf2bcaf9ff2ab033e, 0xf2875609f2395978], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffcdb9fcff2dc648, 0xff2491e6ff155dac, 0xff009f55fe7f1820, 0xfe677420fe04ee32, 0xfddcf489fdd3f52f, 0xfdcf1b0bfcf52596]]
def HTl7 : List ℕ := [fw [0x11f463d7116c3c3e, 0x10e32c8810adcb03, 0x10871c2a104e8e8d, 0xf97604d0f1aabff, 0xf077ce50ef1399e, 0xed783640e80d256, 0xe084f680ddc6230, 0xd2c27550d14a5e5, 0xd096ab30cb90470, 0xc24940f0c1ef647, 0xbfc02790bf115e2, 0xbd54f5f0bbfd6e5, 0xb1601f20b14c6fa, 0xaf2312d09d9c53f, 0x9986ebf098b238e, 0x977578508ea8ecf, 0x8dae08a08c5ebec, 0x8ba2fa9085a67d3, 0x7efe5c407e40068, 0x7ad80de0746ab68, 0x745aee4071d4831, 0x70135ae06de41e0, 0x6797678066b2334, 0x633121005b7d5c8, 0x58b7d930521a86c, 0x48c98de0482bf0d, 0x46680320421f33c, 0x4105bd60354d896, 0x19aa74501397bed, 0x12d9f1a00a1f937, 0x9e70da009bc290, 0x7edb150044d761], fw [0x232439fc22f5bc2f, 0x226f64c1226e7f47, 0x21f4eb1521bdfd13, 0x2166b82a20e14c50, 0x20b692ff205dfff9, 0x2022d05e200dc24f, 0x200587621fa90525, 0x1f234ace1ef8ae49, 0x1eb594b81dd589d7, 0x1dc2f37f1dac879e, 0x1d0ca26e1d002862, 0x1ceb82091cc40eca, 0x1cc3aa391c6ab53c, 0x1b635e661b447302, 0x1afe17511af001b6, 0x1a5e2e5119a6c9c6, 0x199acbe119704ccc, 0x19097ca618a532e6, 0x188de1ed182890e1, 0x182675cd17f9669e, 0x17cef6e317a64e31, 0x170e071316d72b6f, 0x168d1c38167e4d9e, 0x161205ee159ecf4d, 0x15104b7114b59de9, 0x14a1eaea1478c09e, 0x1454046c142c353c, 0x142a4e8813fa7fdc, 0x13b8dfd3132d5087, 0x12f8839212d630f7, 0x12b9fb1e12721dbc, 0x123e129c12165a39], fw [0x3293dfd83270704e, 0x31aa7883314bc5d4, 0x313dc886310953e4, 0x30df4a8c30c058bc, 0x30a7b50330a49188, 0x309ec67e3052d172, 0x304ce11f2f8290a8, 0x2ebd8cb62e562201, 0x2e5467c42e20e813, 0x2e13609d2e11dd2c, 0x2de92a7b2dc943b3, 0x2d12f8772c8b46e5, 0x2c7489842c649367, 0x2c4e137a2be294de, 0x2bdd4ded2bda81de, 0x2bb1a33a2ba22edd, 0x2b51d0792b15b589, 0x2a33456b29ccae9c, 0x299cb51b2987fd8d, 0x2912f99b28f50a4a, 0x28b0657a28aab825, 0x289fa2332836b0c3, 0x28137cc827e2839e, 0x27abd370279b8c2a, 0x274633cf26db2fe9, 0x26c4d445269ca775, 0x269791f9254641df, 0x250d931d25013a77, 0x24c5d8df2483989d, 0x246a3cf4240eae68, 0x2405ea3223ee4654, 0x23d8c308236b57eb], fw [0x4204e6dc4203946a, 0x41d3ed4440c3f7fb, 0x408f71884075e62a, 0x40512c623fc7cf6a, 0x3fc67c2d3fb2cbff, 0x3fb206463f6b2720, 0x3f63cdb63ee94ea4, 0x3eb3e74a3e4f769a, 0x3dea82b03de9d9ac, 0x3de8b9503dc14591, 0x3dac6d983d2d2119, 0x3cd1b7623ca68d02, 0x3c21ffcd3aaca14c, 0x3aa8bb943a4a71f0, 0x3992dd28395d66c2, 0x38fe9dcd38e3e6ce, 0x38b103a6389642de, 0x38814384385a464a, 0x3852e155385168ea, 0x37a51eab376fda7c, 0x374e04423731cc40, 0x3677c7e9362116db, 0x361300ca35f29216, 0x35de1955355b6a9d, 0x3548731f35257f51, 0x351b506735141c15, 0x34802bce34661862, 0x344ec2ca33e2f341, 0x33d6ead833bfcf8d, 0x339d691b3392c48d, 0x33814719336f5503, 0x336ecec53312279f], fw [0x517b3660513cf9a0, 0x50ff84b150f43db6, 0x4fbec59d4f99f1bf, 0x4f701a814f6c2adc, 0x4e79b55c4e6da689, 0x4de604c74d987b59, 0x4d78b3264d215c0c, 0x4d14e5d64cf70977, 0x4c9369574c7f711e, 0x4c358dac4be7b43d, 0x4b5286d34ac9e5e3, 0x4a9b35284a99ec62, 0x4a07db42493e16f4, 0x49373f274920cbd2, 0x49047ea748dfbae5, 0x48ab800148a5cc44, 0x48695a0e48182b93, 0x47f5cf2f47e0d630, 0x47c1beb947a8fdcd, 0x47801572476a7559, 0x4761b0854756be70, 0x4718f23f470a1c64, 0x46ed452146ec7057, 0x46a91614466db33e, 0x4643792646354217, 0x45ed8ba245e6e32a, 0x45c886724593a6c3, 0x45449471452074dd, 0x4432a3e643e6be0e, 0x4351a7b7434b9975, 0x4337ab0343109648, 0x428b3d34424cb4c0], fw [0x62dd9d3162d1624e, 0x626ba645620726b2, 0x60d0822860b01e1b, 0x601546a06009c25c, 0x5fd341ec5fb285a8, 0x5f99e2885f07962d, 0x5ed4928d5e7de17f, 0x5e54b9c05db3a1b5, 0x5cad6d805c991fa7, 0x5c84e59d5c5190eb, 0x5c29131f5b2074bd, 0x5a9243b45a8686a6, 0x59b1b4b259a10a77, 0x593aa40b591a2d50, 0x5908eeab58c1f0e2, 0x58b834485847f988, 0x58372677582f0387, 0x58285a6a581bd226, 0x57f5287c57bb7736, 0x57301ed2571a575a, 0x56bc92815645aa66, 0x5622b6985615708e, 0x55c12c985546c5b1, 0x5523d1e3550c11b6, 0x5493f419547ee765, 0x5464b51653c5269b, 0x537ac663533f6f39, 0x532122f35316be37, 0x52fe118d52b17a65, 0x52a62bf952051481, 0x5203604e52014030, 0x51cf32af51a74744], fw [0x732b55cf73204bfb, 0x72ca64a572afccf7, 0x729c35be723c81cc, 0x723a30e7722dfb7f, 0x7192d6e6713b4c32, 0x7131726170d27aa5, 0x7093f2317021c7af, 0x6fe7bc5a6f60cae5, 0x6ebd239b6ead5984, 0x6e495a996dd082d4, 0x6db926f46dafa983, 0x6d442ed66d21787a, 0x6d035b906cc876d1, 0x6cc217d56c2054b7, 0x6bdefd116bb93231, 0x6b6281236a60f54e, 0x6a34766e6a224850, 0x6a1c01ec6a0be4d8, 0x69cfb94469a3d8ef, 0x69621099693591b9, 0x68eff90568d0d48f, 0x68822a9f687f59fe, 0x684de35667f4e4b0, 0x67e9a79e67e59af7, 0x676aea85673c1035, 0x6702941e66eac2e9, 0x65efbb1f65ee42c1, 0x65b717ed65618a16, 0x64ee243f64caeeac, 0x64281603641a6ebb, 0x63fef6fe637a1437, 0x633022bd63060b67], fw [0x86b44f34867e63e8, 0x86563b48860dfc4b, 0x8549ee05853c9541, 0x84dfe69084c13ace, 0x82db318a82c378e6, 0x8280fa6982689825, 0x81a7acb68169b370, 0x81454efe81127de7, 0x80dae89080a4c42c, 0x80916d548004cd74, 0x7fbead9c7fa26071, 0x7f4baf637f05e8bf, 0x7e7316187e1df73c, 0x7dfd9ef77d8b26eb, 0x7cdc1c917c5ed1e1, 0x7c10f7567beadbbc, 0x7bd791077bcb8201, 0x7b7a38d37ab702bc, 0x7a849fd87a69d96c, 0x7a2deeca79dba863, 0x79b8f9d17999c444, 0x78dc77a9789fc936, 0x789704d3787dc3d2, 0x77e8253e7761ef93, 0x7713c7f4768b4786, 0x76887893765bf669, 0x765a34a3760eaff7, 0x760ba22e760948fd, 0x7602e87875eff61f, 0x75a8edf6750a6448, 0x74d7740e74bca7d8, 0x73d88f5973aeb1ac], fw [0x95a565b8959a0d0b, 0x95596b79955506dd, 0x954ec1f59549d18f, 0x94eebd9d933fd023, 0x933561b0932b32c6, 0x92d0eff692900e2d, 0x927e33709240eb6e, 0x922c4e1191e8561f, 0x91cfb1ec91bc4671, 0x919129789177602e, 0x911540f690d0cd37, 0x90c9671b909244c3, 0x9047548690436a98, 0x90276dbe8ff14a1e, 0x8fba5ae28f6297b1, 0x8f3121098f17bf99, 0x8ebb762d8e4c85c3, 0x8dee29b48dbe54ba, 0x8d8963d08d888cc6, 0x8d7b4ca38d19e783, 0x8d0ce9548c27610e, 0x8bfadf268becbca3, 0x8b51e7f58b2f189a, 0x8b0296e08adee80e, 0x8a8a25178a71a6d3, 0x8a11b77889ed304c, 0x89a9bc558997b678, 0x8984849989761272, 0x88ee7c3788ee4b97, 0x88c238c188bc30ab, 0x884e85df877c5e77, 0x8748ac2486ed000f], fw [0xa3d1e080a38ac4e1, 0xa3210836a313cd60, 0xa2d9841ca2b2be63, 0xa2af566da2a1456a, 0xa2428645a1bc3cfa, 0xa1a2d4fea19238f1, 0xa1729210a143a190, 0xa114cbb6a111a216, 0xa0fc93daa0ad2aed, 0xa0517c5ea04177e1, 0xa01f7b97a01e0857, 0x9fe3cfa39f1d3bc8, 0x9eebc5209ee54337, 0x9ed515c09ec5ed9f, 0x9ebf03e39e182408, 0x9dfa79289dd56499, 0x9d45d1f49d3d7256, 0x9d03974b9ca55eeb, 0x9c8c30079c5769b1, 0x9c54d1779be3d0c8, 0x9b5419359b312567, 0x9ac090809aa2f45e, 0x9a96fb8b9a77f707, 0x9a6792289a203842, 0x99fa81f199f7f44f, 0x99cfd69499ce0487, 0x99233cd89910d7fc, 0x989dffa997b7b29e, 0x97879e5296f6b55c, 0x96c1bdba96a7a426, 0x96a6253d962cd868, 0x95ad772f95a74088], fw [0xb4bb962eb49826a4, 0xb458d84fb43298f7, 0xb42aeb28b359f39a, 0xb333b442b2f22c7a, 0xb2ce7177b2a60e1d, 0xb2749775b2563288, 0xb175b2c0b1678c85, 0xb144c5bbb0ceb681, 0xb0cbd094b0b11079, 0xb056db9bb014f6e0, 0xaff9dc9daff86d04, 0xaf8b18bfaf7bbfe2, 0xaf42e53daf3aaecd, 0xaf1a53a7af16122b, 0xaef9b445aef6fa60, 0xae8c229eade1337e, 0xadca106aadb0b0de, 0xad280feeacf8166d, 0xacc19973aca952d5, 0xac617f53abf931b8, 0xab6d87d7ab5a89a2, 0xaabf27d7a9fc930e, 0xa9d41e04a9d389c6, 0xa96e6205a968466f, 0xa937b334a8cbdd49, 0xa8752c3ba86f75d5, 0xa8434bc0a822e618, 0xa7b3376ea79b0f05, 0xa77b9b2fa6a9ba27, 0xa63664bea56ec053, 0xa53ef3f3a403e5a4, 0xa3ff17aaa3d868d1], fw [0xc65743ccc5ecd9ee, 0xc5cedbc3c54bf294, 0xc5133c43c4e7c07f, 0xc4ddb6dbc43967e9, 0xc3e19b44c3910f00, 0xc31d5b24c2f45dba, 0xc2d169ecc263936a, 0xc20fb34bc20ed95d, 0xc1ca61bec10ff4a8, 0xc0db9da0bfb3111b, 0xbf8c5e01bf736968, 0xbec3daabbe463922, 0xbdb6361dbda9c4e7, 0xbda75d52bda573a2, 0xbcf7e251bcaca125, 0xbc88a38ebc56a4ef, 0xbb9b0f0abb64c96f, 0xbb37e6fcbb1d6f89, 0xbb17b7ccbabd4fdf, 0xba955082ba487bce, 0xba191115ba0e7079, 0xba0e0f43b911682a, 0xb8bd207bb84040bd, 0xb8251758b802238a, 0xb7ef4d94b7b8b3fd, 0xb773f321b7489fb6, 0xb7433e0fb72a0faf, 0xb712c7c9b6f068df, 0xb66b39a9b64708d6, 0xb62b2afab61c52d8, 0xb58e6e39b5482421, 0xb52ee6bbb4c64e93], fw [0xd843d07fd839a195, 0xd831e4ccd7e8b5ef, 0xd7bcf8d4d7b59f76, 0xd79e7cfcd76e7c07, 0xd74b8839d6e329c2, 0xd6de20bbd69f9847, 0xd69c14cad67e6c98, 0xd5fc1c3ad5cd75f2, 0xd5c91e60d58e1e9e, 0xd5897fdad582e229, 0xd55f729fd4c8c9b1, 0xd4be49f7d4985af2, 0xd476a518d4199dd9, 0xd40cb858d399763d, 0xd33be370d2cb4785, 0xd23cdc79d224011e, 0xd1ae47c0d0463f9d, 0xd001fac8cfa48f4a, 0xcefb9f1bce7e7ec2, 0xce68e4bace056c27, 0xcc556ad5cc13e360, 0xcaa52bdfca9db944, 0xca9c0ee8ca9ad5c1, 0xca088c86ca058118, 0xc9ee555fc9c91490, 0xc9726382c8ca2fdb, 0xc8c7a956c89e4285, 0xc87ad2fbc8737ecd, 0xc853d874c81541f8, 0xc7a7cd4ac76c4ac7, 0xc7159d53c6fdb0b9, 0xc6858600c6637446], fw [0xe8b5b07ee8998f10, 0xe88e9d4de83396c2, 0xe813948ae7d6947d, 0xe75958f9e750f514, 0xe72511b0e6d21b20, 0xe6cc130ae6ba3feb, 0xe67ee3c2e5cd2e55, 0xe5b2f8eee4efbf8a, 0xe48e4647e4761d6d, 0xe455d520e42db3a0, 0xe42ae046e3eb2908, 0xe3d7b014e3a1f6a6, 0xe38f6192e33fa6b5, 0xe32806cde2d19f5e, 0xe2b7fc51e26492c1, 0xe25ff7afe2075117, 0xe1e9a49ee1e43a66, 0xe1a2e99be19ad5cf, 0xe165d880e0f33235, 0xe09d6ff9e05d6500, 0xe01555fcdee8e43b, 0xdecd686fdeccc42b, 0xde840401de4905c7, 0xddeb38dddd53dc36, 0xdc623c68dc01f4b9, 0xdbf7ee4fdbb5e67e, 0xdbb4940cdb4ef71e, 0xdae6def9da738d52, 0xd9eac283d9c0199e, 0xd99f49b1d9887e1a, 0xd9664368d957d528, 0xd8b874efd8699b16], fw [0xf878ff45f843f464, 0xf8422311f835c802, 0xf812d434f7b3f208, 0xf7830644f7321a9e, 0xf6ff0469f69be3a0, 0xf5c5b2f9f59e3278, 0xf599e2fdf58c17db, 0xf52365aff50a9fb8, 0xf509ef9ff4d7834d, 0xf46f7b1ff446802a, 0xf3af1edef370966a, 0xf3630288f32efdf0, 0xf3213865f2195521, 0xf1d5c8c6f1a0e84e, 0xf199c7d4f1368007, 0xf06e5742eff9b02a, 0xefe6b6d1ef46ac72, 0xee605ff1ee0a6257, 0xed609b8ded3a817f, 0xed0b181cecb380c8, 0xec1b8b4cebf1246a, 0xebd09d78ebcc9d3e, 0xebc9891deb99462f, 0xeb5d480feb51285e, 0xeb2e3490eaf88ae5, 0xeaf3de96eacfd881, 0xeac331fceaa3e643, 0xea9a617aea4e686b, 0xe96c8ee9e96c1069, 0xe948a0dfe943efe7, 0xe912793fe8e6d7a0, 0xe8dc8df3e8c32f51], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffd9e61a, 0xff3ff466ff3ec181, 0xff28d256ff253ee6, 0xfeddaff7fedb373c, 0xfeb906c1fe7e6540, 0xfe3fdcccfd47d2b5, 0xfcf52596fcc5bc33, 0xfc690e36fc387e7e, 0xfc1cc502fbf640e1, 0xfb857126fb78cd5b, 0xfb5577a5fafc29b4, 0xfa1f2123f99b4628, 0xf94107c6f8b2d6bd, 0xf885922ff87dd368]]
def HTl8 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffcf52596, 0xf94107c6f8b2d6bd, 0xeb99462fe912793f, 0xe6cc130ae48e4647, 0xd4985af2c9c91490, 0xc9726382c20ed95d, 0xb72a0fafb64708d6, 0xb43298f7b2749775, 0xb014f6e0acf8166d, 0xa3d868d1a2428645, 0x96a6253d932b32c6, 0x92900e2d91cfb1ec, 0x919129788fba5ae2, 0x89ed304c8004cd74, 0x760948fd73aeb1ac, 0x723a30e76a34766e, 0x67e9a79e66eac2e9, 0x582f03875645aa66, 0x5622b69848dfbae5, 0x46ec705746437926, 0x3fb2cbff336f5503, 0x314bc5d42e11dd2c, 0x28aab825250d931d, 0x1dc2f37f18a532e6, 0x142c353c0e084f68, 0xbf115e209d9c53f, 0x58b7d93019aa745]]
def NB : ℕ → ℕ
  | 3 => 1
  | 4 => 1
  | 5 => 2
  | 6 => 20
  | 7 => 16
  | 8 => 1
  | _ => 0
def HB : ℕ → ℕ
  | 3 => 0x9629564e
  | 4 => 0x248f4545
  | 5 => 0xa628095e06698e5e
  | 6 => fw [0xfcf52596f2395978, 0xe455d520d7c2028f, 0xcb6650d8be55f2ba, 0xadb0b0dea0e4a1db, 0x93d0c5be86e146c3, 0x78391938695497e6, 0x5c5b2aa04ebfe0e8, 0x41dae87b37bad46a, 0x2849c2631efe8bbd, 0xf077ce5006980e3]
  | 7 => fw [0xf87dd368e8c32f51, 0xd8699b16c6637446, 0xb4c64e93a3d868d1, 0x95a7408886ed000f, 0x73aeb1ac63060b67, 0x51a74744424cb4c0, 0x3312279f236b57eb, 0x12165a390044d761]
  | 8 => 0x19aa745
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
def PTl3 : List ℕ := [0x332]
def PTl4 : List ℕ := [fw [0x1c2, 0x4300013420001330]]
def PTl5 : List ℕ := [fw [0x3e525302a933000, 0xe320201d71000346, 0x20103aa212016325, 0x19920300f82010, 0x2243400246201008, 0x323100e321401d63, 0x5003cd31001cb340, 0x2ba324030a25200, 0x335202ff241020f, 0x301003b323015331, 0x16931401293410, 0x1aa3300043224002, 0x8220029e24000392, 0x2501403400136350, 0x35e203007a30402, 0x7325000ff35200ba, 0x31402d524202bb30, 0x103d331002c42030, 0x106301024d301000, 0x7210018a314028c2, 0x4203e62010224330, 0x4f335025920100, 0x6e201024824201fd, 0x3010238241006c30, 0x1001821003542100, 0x1d230101d710203e, 0x220302e020102982, 0x5000032310082324], fw [0x1d7101019125, 0x1003b31301802420, 0x4b3340190203027, 0xd321016b24101d71, 0x300062100418310, 0x2731402f520401, 0x78223001d3200218, 0x2500109212005e20, 0x100ff24300ae2240, 0xd021000e824100c, 0x731300c224103873, 0x100002430378210, 0x4320000224100, 0x5b2210245205007c, 0x252007323104bb20, 0x1014835204303010, 0x445231001924201d, 0xb30104c721003fa2, 0x42027634001bb301]]
def PTl6 : List ℕ := [fw [0x75312003500000, 0x8a22401be330017f, 0x25201f2321003710, 0x5008735100351050, 0xae7430241340017, 0x5340008732501863, 0x21020e6510153103, 0x1af323019a10300, 0xa573200033210209, 0x10501f1203000031, 0x37a0401392040, 0x255310001f000000, 0xe306014210100763, 0x120141103007cb05, 0x5f350006120400, 0x4b25000ad305029a, 0x2210079101013b10, 0x302ad10102383610, 0x200362003e221013, 0x71010209a1200952, 0x61023236201f5105, 0x60b52003432100, 0xd5a5200743060065, 0x32500a63210141b5, 0x4030720500fc1010, 0x79641007c753029, 0x6640019d320005f3, 0x3501731030079732], fw [0x2fb343005822102, 0x9102013530600f3, 0x7210079a41002c20, 0x101a6b5301a2a320, 0x16022103d5350006, 0x8000011d10000cd3, 0x25027124000ea732, 0x1fd360024832101, 0xfc101002e221019e, 0xb5400bd350009b22, 0x1022b25000600000, 0x3f24300bd325019, 0x2310025b26000601, 0x400152010178331, 0x1a5241030532100, 0xd510100af20500b5, 0x335005600001f510, 0x200a5b5102752210, 0xad315007e31201e, 0xb103017310200ae6, 0x20017010403c9205, 0x10ea52009423202, 0xb635003652050012, 0x2040218351007132, 0x3bf26001d43100, 0x23232000c203018, 0x6251009433502603, 0x6102e72100037000], fw [0x8a20301fc10302, 0x5b250010e1010120, 0x74301fca0300e620, 0x3004d33200ca2600, 0xf8313011d742035, 0xb35000b5331008b0, 0x1e0250008b105, 0x22710300ef31601, 0xe742019ab5101f5, 0x103025d360012f35, 0x123212014a3500, 0x16f3210067232027, 0x910502cf240000c2, 0x600060b30024a321, 0xb625000af20602, 0xc824001a61020001, 0x206004a22100ff62, 0x2d422101482120, 0x620301eb10200e, 0x432501a210100163, 0x400232020009324, 0xfe732007910401, 0xe61030073000019e, 0x1010030331033325, 0x6922100b93210, 0x19a10200cd22102d, 0x731000ffa03036d1, 0x73104004e212], fw [0x23b241011022100, 0x68641038a350019d, 0x362013931500d500, 0x17d32101eb1010, 0xd510501e3730020, 0xa241026810201683, 0x5001e61020177332, 0x120100000120400, 0xa5a01022710401cd, 0xb500171330039e26, 0x13b10001427410, 0x14174302e9202012, 0x43150123315028b2, 0x40003221002f2340, 0x119325010a35000, 0xb21040148262004b, 0x315010622101fc10, 0xae00002883400, 0x8d22100ae105010, 0xa325002132101773, 0x6101eb10001e3100, 0x1cd103025f20400, 0xa500000d433201ea, 0xa510173a52019723, 0xa510401053150, 0xd8212003c32102b, 0x6360003931503743, 0x50027f25001cda21], fw [0x148343005535000, 0x9c20500b62030268, 0x103008431300fe10, 0x4021110300ac3210, 0x35a53017310100d, 0x431000d5b2001623, 0x2500343520199221, 0x3c610000a933200, 0xf5000011da31001e, 0x3010209103015b33, 0x500f5104012b2320, 0xf310500ea712005, 0x4351008232101737, 0x420141100019d343, 0x330600ea00000, 0x5c1000211a2100ea, 0x104023335001fc10, 0x202da35000561010, 0x14d3150346753003, 0x5712001922101472, 0x21025d3500119251, 0xc72600209b5400, 0x34330005f3310285, 0x310033b752023525, 0xe9710026d3060, 0x245221017136001a, 0x2a5100bb232006d6, 0x3000f31000279103], fw [0x4d301024132103, 0x7025000606200137, 0x100020120500a935, 0x1009d20401a21000, 0x76302017eb51029, 0xd100016f33001321, 0x201a67320063360, 0x1853130060a4201, 0x84335015f22103d6, 0x26001a27410035a0, 0x2003f22102687400, 0x93520361100003, 0x43200079715011d0, 0xe52300170b31, 0x120105006920400, 0x9e3520178316014d, 0x250000930200cc32, 0x1003931302271010, 0x20eb50010d000017, 0x233500ea101009f3, 0x25010e105034c204, 0x175330016b32101, 0xe524002791040008, 0x341037c203020f22, 0x5008f31402c92400, 0x14e3600248241000, 0x6260009431500862, 0x2001320200e6223], fw [0x1c2325015022101, 0x93250028c3600038, 0x221000533202e636, 0x25a36002003310, 0x21936001a2a02014, 0x321014e32101442, 0x2100582030057341, 0xfc751027910101, 0x9432101c92300189, 0x232036d74001f833, 0xa24301dc2610, 0x1530000279b50015, 0x31050266102001d2, 0x320035b040241330, 0x35b4303a220403, 0x3d36001dba210014, 0x231016d332002135, 0x29732100bd3210, 0x3872050142000014, 0x1000028a24302271, 0x2f136001c2340, 0x36d104014210501, 0x9e603014110200de, 0x21200feb5100e835, 0x19432503363100, 0x643010193315026, 0x6b5300cd305023d2, 0x1401d510000be351], fw [0x5922503a510000, 0x1c2210084341019a, 0x10400ed204001924, 0x300fea4103632140, 0x17b2210001201007, 0xc64203b535000023, 0x2101e9325004d361, 0x10a321004821301, 0xb2321004b2140004, 0x360022e332007363, 0x101fc742009d2050, 0x29e103029221400f, 0x571002cf24101f83, 0x210123305006d621, 0x22b240012a20502, 0x9871200686320168, 0x22101ea10000fa32, 0x1026875000372140, 0xaea520153b3100a, 0x22101a422101c22, 0x2100943130030362, 0x1b1351022e36102, 0xb8242026536000a5, 0xa4100e6221017310, 0x5005c642033c2240, 0x1e67420154232009, 0xf35002b222100566, 0x5301ac3510086203], fw [0x1d5105000434001, 0xfe22101fa32101c4, 0x203004e301002410, 0x3006925000566230, 0x3152530215b51000, 0x9361001f10400802, 0x32009a22101f1221, 0x279100009e31200, 0x8a221006b350019a, 0xb21036e30600aeb4, 0x2022c220017d2500, 0x2df1020059221019, 0xd241011535003042, 0x3200a5b310244b13, 0x161360014e34002, 0xd910400852210205, 0x325009c221004f33, 0x2029671002bb2230, 0x2f22410165221018, 0xa221022570300a13, 0x30014334002d9a32, 0x2f222101a610400, 0x24752008b642001f, 0x75302e6340013e31, 0x201d623201783300, 0x14a30400d3350008, 0x93400211743019a0, 0x1dd35000cc350], fw [0x54301035c32100, 0xe9b3001fc10502fe, 0x33001ae36000f563, 0x201e526000a23600, 0x1706300312213014, 0x1a210035b1300332, 0x4002a33320073752, 0xe964200e422101, 0x42650002f251010e, 0x10001cdb30019e10, 0xac36000333610, 0xa9361002f362027, 0xc261022235201e60, 0x2213520266732, 0x21930402fb32100, 0x2a32100dc63201e6, 0x10501b5203023e32, 0x1005321001773140, 0x30f2210284b3003b, 0x8214002533201293, 0x50015b34001c4221, 0x7b321003510400, 0x992210073b500020, 0x33001a9221009822, 0x1004230202853320, 0x2103210056724009, 0x421400c032100523, 0x100dcb500244100], fw [0x384740030236001, 0x3762303432050214, 0x2210379241037e25, 0x13265302572210, 0x37c221027c342017, 0xd24000b275302ada, 0x301426400026213, 0x2a35001b526000, 0xb13020172351038a, 0x36000d13210170a5, 0x1008bb3101af3210, 0x253610184305022, 0x5105007c10502a73, 0x2103d62040354b31, 0x351020060b3200, 0x663630006240012e, 0x33002d7332011d63, 0x1004b32001173300, 0x197221009b302003, 0x7a1402aa260027f3, 0x250024105010d643, 0xb6221006d10302, 0x8e100011db04001f, 0x10500e3321009622, 0x1006810400d72320, 0x2c9221008d204028, 0x13600117350026d3, 0x16019d32102d7361], fw [0x7910003c810003, 0x5b360006d6500064, 0x332014534000ea75, 0x2006d10500241010, 0x2aa34100e9713014, 0x6221006865101403, 0x400068105001f102, 0x16620401a135001, 0x3d32101572210352, 0x64000b210200e961, 0x2004125000543320, 0x6010502df732030, 0x2321009536201232, 0x402b6315027f321, 0x17d260005c10100, 0x60101008f36201fc, 0xb0400561020354b4, 0x1035320402763050, 0x6526000ed25000a, 0xeb3000b730101762, 0x21000320302ae321, 0x42343024610500, 0x6b32100843620037, 0x6130106205010531, 0x20331350013b6410, 0x170b21017ea41029, 0x673000dc1000354b, 0x510271260028b260], fw [0xa5105008123200, 0x41221002032002e8, 0x3320007230005610, 0x30037614008d2050, 0x5671400f3102000, 0x2241022121003847, 0x5000e13310120723, 0x35b0302da33002, 0x9610501bb305015c, 0x221025a340021026, 0xea103011d7520, 0xff1000114210001, 0x5221005e32100d63, 0x6002193500290105, 0x10d752034936002, 0x9da04017eb310065, 0x25000c9332009732, 0x1039f102008b1010, 0x3d5340008f351028, 0x4105003710300ff7, 0x51003510301f3206, 0x18830302e633000, 0x89350005d23102dd, 0x3160079105005920, 0x303a4b5202a82500, 0xc7230008435100f, 0x575100df20500731, 0x5024f232033d350], fw [0x12f36100e910101, 0xd564101c22500042, 0x2530040241017f31, 0x300ea10001706310, 0x321008b102002, 0x4a100288350001fa, 0x210024b5300dc651, 0x1fb5400dc10500, 0xfd221010e7400032, 0x232007c10200c231, 0x201c534001343500, 0x2163500120104007, 0x31010275260011d1, 0x401f3204003f225, 0x1a221033334000, 0xd5a14006d1010068, 0x102013b75303d536, 0xa420300371040, 0x1e9350005c614007, 0xc10000b210501e22, 0x501453600137751, 0x127301036835000, 0x5662500ca2400124, 0x30500dc740014036, 0x21f32101327140, 0x1b32100ff104000, 0x8242003710002ea3, 0x6000f5b50005c102], fw [0xec360027122101, 0x6132101201020003, 0x310016e360006e21, 0x2011d10501593610, 0xc1221008b104006, 0xa241006924101943, 0x5003847410112105, 0x14824201ebb0401, 0xd10502202040064, 0x2520086204016833, 0x24825003cd3100, 0x3710201be362003, 0x510100b2101002d3, 0x21029a205038a304, 0x5a23201b820500, 0xff105005724201e4, 0xb0400e834001f5b5, 0x13d34300731030, 0xdb2320053231004, 0x20401ca20500192, 0x2500a5101026e332, 0x290703025d34000, 0xf510502a8203004c, 0x2310024102017073, 0x4002921001b02210, 0x134331001f103014, 0x210401bc22100043, 0x3000672150045232], fw [0x1330102c920302, 0xe334000093310144, 0x2030079102019e10, 0x4024034000731020, 0xfc10201bf210013, 0xd3520060b5000e96, 0x1400f51020036201, 0x32d10400f310301, 0x7d361011e306018c, 0x1040000330006232, 0x100bb21503c0b120, 0x17a3210079b5300e, 0x9102017736202033, 0x50013b10500b2100, 0x9362008a24302, 0x6a31001d8303006a, 0x3400137105006010, 0x30083212024ca200, 0xd5b100173730005, 0xc103032d10101321, 0x10014330036c205, 0x302303013210002, 0x90101005610400dc, 0x102017a25001fb36, 0x9d22301cf1000, 0x7d205019e75102a, 0x3314017b20401db2, 0x400d51030012305], fw [0x17e65200df25200, 0xae10300ff1030041, 0x2400063340013710, 0x3023120501ba2040, 0x2fe3210096203013, 0xb623013210300a51, 0x2025a350006a221, 0xf5103009121300, 0xf310400d224100b2, 0xb520194360015b36, 0x7535003a5b050, 0x2143400170103009, 0xe21000e910401693, 0x2100f5b1000e1350, 0x32120500be24201, 0x6f35001201010324, 0xb3000a5b53002625, 0x100fc100008b1030, 0x2a63100112102003, 0x7a520035a5102633, 0x602ea3400023251, 0x10e103010d10301, 0xd572300003600150, 0x204023a23000dc10, 0x300b5350000b3010, 0x19a7300073100036, 0xc20600d510400743, 0x21014332100a6232], fw [0x17072401ac35202, 0x257130089360013b, 0x104003220200fcb5, 0x3018020500843610, 0x1092520037101013, 0x71020035100017c2, 0x5001e313010f212, 0xd3360035b34000, 0x2d30601092320016, 0x32100cc36001a610, 0x500eab5300357410, 0x12335010530301e, 0xb104001c33000d51, 0x201e523001dd321, 0x307204020975301, 0x9e105015310200f4, 0x232028464201d433, 0x2005825001883210, 0x797130033260000, 0x5321025f26000247, 0x320293321005f240, 0x2f261018c10500, 0x1f743019d352012f, 0x3600142102010820, 0x4031a610017d2300, 0xb210300a0224026, 0x360013b10100e22, 0x4201b12520039210], fw [0x9e330003334101, 0x753600011350027a, 0x321013c24101eba0, 0x2010e102022e3100, 0x18c101002f352002, 0x3210013b24100e33, 0x2000eab510301205, 0x8f33200c724001, 0xc42040241360003d, 0x3510308360003923, 0x201f57400120b240, 0x18e2210135252013, 0x324102c9260008d2, 0x60007f30100cd203, 0xff101013bb5000, 0xfe102015310400ef, 0x22400a0230039e24, 0x3933503692040, 0x16a3400086212020, 0x91040034335015b3, 0x5000f510100b7221, 0x3c360009735000, 0xf310100fb210008f, 0x3610142103007924, 0x1027222103066100, 0xea10200ffb5400f, 0xeb53018836000e91, 0x30258350021b203], fw [0x14a, 0x360019e103039326, 0x17821202091000, 0x120103005531501d, 0x8321008bb30010e7, 0x1400a4250001d212]]
def PTl7 : List ℕ := [fw [0x257630030f4000, 0x1c102002de200017, 0x614000b7530020a0, 0x40018100002cb040, 0x177140024752002, 0xb6130004000000ea, 0x40009703000a741, 0x4105000510000, 0x2e450004b510007, 0x5020003000001862, 0x10011610001b1060, 0x191010003106000, 0x20000019a030010b, 0x500030e500006403, 0x2104002fb6000, 0x1810300091000010, 0x1000011a20000975, 0x40003b6000171020, 0x24e530006f53000, 0x65040021730001cb, 0x3000036030023764, 0x1000001670400, 0x11050017b40001a, 0xb210022764000875, 0x1002110400000000, 0x4b30001a106002, 0x1a20002ce5000001, 0x50026b600002e30], fw [0x8b210017b6100, 0x570300052210002, 0xe430032b30001923, 0x1002710400296040, 0x1b6060004a40000, 0x7e45003234000046, 0x100026105001b103, 0xd754000e70400, 0x7000001b6050030, 0xe200031100000ff0, 0x2000710400251050, 0x87250026b30000, 0xc750001e6030006e, 0x5100097050024103, 0x20603002de4000, 0x2976100060000017, 0xa60001ea50002072, 0x50002f2100211060, 0x6105001ea60003, 0x27600019621001cb, 0x5000277630011b61, 0x1a103001c72500, 0xa740000a7030020, 0x1020005000000250, 0x30033b40001f1060, 0x5102001e106001, 0x1a50001d106000c7, 0x530030f10002f703], fw [0x1d710000c10200, 0x2e510003b200025, 0x106000a721002860, 0x4001ab610024f510, 0x30f300020604001, 0xa704000b106000e2, 0x40017a610011b20, 0x4b50002410500, 0x29606000a0000003, 0xb500017b60000a10, 0x50004a300017b500, 0x7e100024100000, 0x47120002f430024e, 0x3200211010009714, 0x20624000ca4100, 0x2cf50000ff500024, 0xf320007f52002210, 0x2cf030024e300, 0x90000004640002, 0x103000750300107, 0x230009102001f102, 0x8740001e10100, 0x6f32001d1020030, 0x640000e723000800, 0x23106001c1010, 0x19b510006f14000, 0x81020021b3000206, 0x2500291040022106], fw [0x8303002123100, 0x2f20000a3210022, 0x6210006e120008b5, 0x23a600007f430, 0xd000000f100002, 0x1b20002f3600003b, 0x40000d1020024400, 0x9a61000ea4100, 0xe7030024e210010, 0xb40001e221000610, 0x34e500010b600, 0x24f40001bb61003, 0x4f5000286050021b, 0x4000316030023103, 0xeb60000250100, 0x32b5000076300029, 0x10600196040010a6, 0x2671500221030, 0xf401002c104002, 0xb105001da300017a, 0x200007e430027106, 0xff41000f50300, 0x2f520014e200002, 0x4040017b20000375, 0x23b500007f100, 0x117120026101000, 0x4b1000025040000a, 0x500024f50002de30], fw [0x2f30001771300, 0x3643000c721000c, 0x35000187030032b6, 0x16b06000a3400, 0x286250031a60001, 0x8604002072300163, 0x60005a210018a60, 0x9604000750100, 0x291030021a300028, 0x1030020705002661, 0x40001642001c7210, 0x27102000fe45000, 0xab600004b610000a, 0x40002ce410031204, 0x7404001260600, 0x1925000101050019, 0x6030007f21002610, 0x2000750400065020, 0x21b50000ca40002, 0x86210003b21000f0, 0x630002cf41, 0xb40002ca0300, 0xf104000a7600011, 0xa410007e51000e10, 0x50021b510011b410, 0x6f13000aa62000, 0x640500266150026a, 0x500006f420006505], fw [0xea50000762100, 0x81000014f500006, 0xf520003100000fe0, 0x20008b6100087500, 0x6f040002e20001, 0xa714002c102002b1, 0x30011a400006642, 0x2e50000ca6000, 0x2b750002fb400006, 0xe02002ce32002ce1, 0x200191000007e320, 0x127030005653001, 0x17130024f300026a, 0x400005604002df51, 0x2f530003b1000, 0x2b7030007f32001c, 0xa40001db50001310, 0x5002a1030014f400, 0x120000002500001, 0x9650002d10500121, 0x20011105000ff12, 0x23b620034e3000, 0x250500226060017, 0x6130008a40002910, 0x46320022b620, 0xff53001da60000, 0x2f410034e400030b, 0x2000252040014e50], fw [0x2ea21000a62300, 0x28a210014f530019, 0xa500005705000110, 0xff51000f4040, 0x14504002df30000, 0xff32000f5040007e, 0x400004761001b100, 0xfe52000aa4000, 0x10400037210009, 0x6130019a310006f5, 0x19a210004b310, 0x347200026712000, 0x7f530010b3000027, 0x520011a61001db40, 0xba60000834000, 0x864300074020004, 0xa10002d1010014f3, 0x16102001b7140, 0x1d6100030e10000, 0x7e500007505002f1, 0x600003100006f43, 0x17630002f4000, 0x64000014000002d, 0xe310007f41002e10, 0x6002de2100064040, 0x1b603000ea60002, 0xb7040002e5300007, 0x620006501001db60], fw [0x11060002f3200, 0x226040032360000e, 0x603002de500033b3, 0xd61300237240, 0x1060004240001, 0xda200030f500014e, 0x100022724002e603, 0x51060021b6100, 0x1cb400001a50000a, 0x36000043610007e5, 0x2001a10200226030, 0x301010004b20000, 0x332100192210007f, 0x5000096030017b30, 0x2f103000e60400, 0x2ce0200041040006, 0x7130030e310006e1, 0x40030e21001cb210, 0x2e103001c350000, 0x31050033100000c6, 0x410007e53001a721, 0x66120004a2000, 0x2103001cb60000b, 0x642002a703000571, 0x40000b20000db600, 0x29603000f502001, 0x4f21001da5000201, 0x14e40000b704], fw [0x12605002a10000, 0x91050005101000c, 0x7630028714003160, 0x4001db30000f4030, 0xb7030019703000, 0x5602002ce030014f, 0x200014f520022a21, 0xb30000810500, 0x14500000f5050026, 0xb200014f310003a5, 0x1440000033500, 0x26b50002db50000, 0xa7610000a6000046, 0x600004106000ff42, 0x14e510021a3100, 0x106410021a210002, 0xf51000ea210003a6, 0x3102000ab210, 0x24e40000f632002, 0x5100000e64100065, 0x2105002f100, 0x9764000710300, 0x206050001b500005, 0x605000e621000922, 0x1001ea210018a210, 0x1b1020002f50000, 0x2e320026a6000256, 0x5000eb500008761], fw [0x2b100000010300, 0x9a0300041020014, 0xe43001a100000835, 0x2de1000017040, 0x196060007f30000, 0xd7640007f510014f, 0x43002df10002a714, 0x3103001c75000, 0x96060017710000a, 0xb50000c1050011b3, 0x765000071050, 0x2101000da60000, 0x6e500020a6000256, 0x4000b105001b604, 0x19706001363200, 0x24e500004a410030, 0xf20000a6030006f1, 0x20026a3000126430, 0x11612000a104000, 0x2e210001102002df, 0x500004b41000ff03, 0x25a04001e10000, 0xdb500006101002d, 0xf40000fe03002bb5, 0xc10000286140, 0x24b510012100000, 0x83610000100000ff, 0x310034e100014501], fw [0x26710000c10600, 0x1da4000096010009, 0xa210014e30001440, 0x3000e10200071010, 0x4a60000b100000, 0xb64001450500237, 0x300166060032740, 0x6614000fe4000, 0x1c3210000b50001a, 0xb6000025020011b4, 0x26b4000166530, 0xa1060007e21001, 0xd712000876000187, 0x500046120002e52, 0x29a50000610200, 0x670300002300017, 0xa50002cf04000d10, 0x5001463100286030, 0x2c1000010763000, 0x6e420002e1000091, 0x60006e320028221, 0x5103000f75100, 0xfe530010a300032, 0x100000e763001860, 0x50021a6000011040, 0x56240008106002, 0x62500021b6000186, 0x30017a300001604], fw [0xb102000862300, 0x2e6210011b50001a, 0x6530005b16001310, 0x40030e4000041010, 0xf400000a103001, 0x21050011104000e1, 0x56030001a60, 0x31010014e5400, 0xd10600021020018, 0x2210021a400004b6, 0x4002f76000091030, 0x11a300032b40002, 0x45000021a500003b, 0x250005706000f500, 0x2a10000110300, 0x8b6000227040019, 0x6310011a600002b5, 0x30004a5000081030, 0x13760002e604003, 0x4f200018613000da, 0x5000127610011763, 0x1db20000d70300, 0x1020017642000c, 0x3210013b300007f2, 0x14f100008b400, 0x1b600014f32000, 0x2f4500101020014f, 0x54000d1000002e40], fw [0xfe32002064300, 0x2560300197620021, 0x330000fe12001f64, 0x2001210600111060, 0x16106001e621001, 0xd642002c50000176, 0x100007e300009621, 0x6e53001872400, 0x2e22100117100002, 0xe41001c641000d10, 0x300151030034f100, 0x17763000ff40001, 0x41040002405002bb, 0x60001a703000fe50, 0x2ea500002f1000, 0xa102000d704001b, 0x65300061030034f3, 0x2fb500031a040, 0x16714000eb52002, 0xa705000ff5200091, 0x100101060005104, 0x24f20001336000, 0xb6040014752000c, 0xb400021b01000c10, 0x10014e5300057040, 0xf1050023100000, 0xe10600187040002e, 0x420004b600017a40], fw [0xcb60002df2000, 0x96050002f310014, 0x10500056060026a2, 0x2261300074050, 0x11b600001603001, 0x260300167050014e, 0x420023b60001c100, 0x1703002560600, 0x202040007f400006, 0xe520004a31000970, 0x40010a400014f420, 0x31a410016703000, 0xcb3000191040007e, 0x2000092030006401, 0xcb21001a76400, 0xd1010006e030024, 0xe200034e20000074, 0x20018105001ea400, 0x171010006e43000, 0xc2410007f42002db, 0x200010101002e100, 0x34f40002370400, 0xf10200087030021, 0x631000e1010004a5, 0x100281000030e300, 0x1a321002a704001, 0xa7050006f5400131, 0x6000ca500020b05], fw [0x16100001260400, 0x14e310002f420002, 0x4000014e21002450, 0x50019106000eb620, 0x17b510003a40003, 0x3b50002ab600007e, 0x420024f410020721, 0x12705001810200, 0x1f7630022221001e, 0x763001d763001710, 0x60005764002ea600, 0x316050008360000, 0xe241001c72300037, 0x30006e540026650, 0xe221000a10000, 0x33b600028a60000c, 0xb500013102000474, 0x10017a51000ab400, 0x2ce040005621001, 0xb7640004b400000b, 0x6000161010012103, 0x11102002661000, 0x37510002e310016, 0x7060008a500014f5, 0x10006e040006f020, 0x47100007e41000, 0x4260001510500236, 0x1300027320008721], fw [0x20105001610, 0x3001f1050008b030, 0x2cf020008603002, 0x1a010007e31001e1, 0x4001d1050022a50, 0x15100000434100, 0x1c10500296230007, 0xf3100141010006f0, 0x300192030024f530, 0x2b3500002402001, 0xb620000a300000a, 0x2000217620008321]]
def PTl8 : List ℕ := [fw [0x1000000e200000e, 0x100000f500000105, 0xe310000f3100, 0x10300007510000, 0xe520000e530000f2, 0x10000f5300004020, 0x5050000f40000, 0x6200000e320000f, 0x3200005000000f51, 0x4040000f2000, 0x5040000e500000, 0xf430000e430000f1, 0xf5200005030, 0xe450000000000, 0x10400004010000f, 0x4100005020000e30, 0x7310000f3000, 0xe420000e400000, 0x4050000e210000f4, 0x20000e4100001010, 0xb530000f45000, 0x5010000e5100001, 0x200004030000400]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 3 => PTl3.getD b 0
  | 4 => PTl4.getD b 0
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | 7 => PTl7.getD b 0
  | 8 => PTl8.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 62 (Sgen 62 9 xsT PT) NN (idxGen NB HB HT) id poolT s
theorem z_0 : span (Z 0) 0 0 = true := rfl
theorem z_1 : span (Z 1) 0 0 = true := rfl
theorem z_2 : span (Z 2) 0 0 = true := rfl
set_option maxRecDepth 1000000 in
theorem h_3_0_1 : span (Z 3) 1 0 = true := by decide +kernel
theorem z_3 : span (Z 3) 1 0 = true := h_3_0_1
set_option maxRecDepth 1000000 in
theorem h_4_0_3 : span (Z 4) 3 0 = true := by decide +kernel
theorem z_4 : span (Z 4) 3 0 = true := h_4_0_3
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
theorem h_5_96_11 : span (Z 5) 11 96 = true := by decide +kernel
theorem j_5_0_24 : span (Z 5) 24 0 = true := @span_join (Z 5) 12 0 12 h_5_0_12 h_5_12_12
theorem j_5_24_24 : span (Z 5) 24 24 = true := @span_join (Z 5) 12 24 12 h_5_24_12 h_5_36_12
theorem j_5_48_24 : span (Z 5) 24 48 = true := @span_join (Z 5) 12 48 12 h_5_48_12 h_5_60_12
theorem j_5_72_24 : span (Z 5) 24 72 = true := @span_join (Z 5) 12 72 12 h_5_72_12 h_5_84_12
theorem j_5_0_48 : span (Z 5) 48 0 = true := @span_join (Z 5) 24 0 24 j_5_0_24 j_5_24_24
theorem j_5_48_48 : span (Z 5) 48 48 = true := @span_join (Z 5) 24 48 24 j_5_48_24 j_5_72_24
theorem j_5_0_96 : span (Z 5) 96 0 = true := @span_join (Z 5) 48 0 48 j_5_0_48 j_5_48_48
theorem j_5_0_107 : span (Z 5) 107 0 = true := @span_join (Z 5) 96 0 11 j_5_0_96 h_5_96_11
theorem z_5 : span (Z 5) 107 0 = true := j_5_0_107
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
theorem h_6_1224_4 : span (Z 6) 4 1224 = true := by decide +kernel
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
theorem j_6_1200_28 : span (Z 6) 28 1200 = true := @span_join (Z 6) 24 1200 4 j_6_1200_24 h_6_1224_4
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
theorem j_6_1152_76 : span (Z 6) 76 1152 = true := @span_join (Z 6) 48 1152 28 j_6_1152_48 j_6_1200_28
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
theorem j_6_768_460 : span (Z 6) 460 768 = true := @span_join (Z 6) 384 768 76 j_6_768_384 j_6_1152_76
theorem j_6_0_1228 : span (Z 6) 1228 0 = true := @span_join (Z 6) 768 0 460 j_6_0_768 j_6_768_460
theorem z_6 : span (Z 6) 1228 0 = true := j_6_0_1228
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
theorem h_7_984_3 : span (Z 7) 3 984 = true := by decide +kernel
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
theorem j_7_960_27 : span (Z 7) 27 960 = true := @span_join (Z 7) 24 960 3 j_7_960_24 h_7_984_3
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
theorem j_7_768_219 : span (Z 7) 219 768 = true := @span_join (Z 7) 192 768 27 j_7_768_192 j_7_960_27
theorem j_7_0_768 : span (Z 7) 768 0 = true := @span_join (Z 7) 384 0 384 j_7_0_384 j_7_384_384
theorem j_7_0_987 : span (Z 7) 987 0 = true := @span_join (Z 7) 768 0 219 j_7_0_768 j_7_768_219
theorem z_7 : span (Z 7) 987 0 = true := j_7_0_987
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
  refine prove_base 6 62 9 fT rowsT xsT poolT NN NB HB HT PT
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

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 12]⟩], 15⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17072196899946987699 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_126089__k10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_126089__k10 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17072196899946987699 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17072196899946987699 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126089__k10.upper, PEqualNP.Outside.V_meta_126089__k10.lower⟩
