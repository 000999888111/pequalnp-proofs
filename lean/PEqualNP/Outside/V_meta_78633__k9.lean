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
namespace PEqualNP.Outside.V_meta_78633__k9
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
def fT : BFn 6 := fun x => (17215835218375272608 : ℕ).testBit (tableIndex x)
def rowsT : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 5, 7, 11, 13, 14, 15, 17, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 33, 35, 37, 38, 39, 41, 42, 43, 45, 46, 47, 49, 51, 53, 54, 55, 57, 58, 59, 61, 62, 63, 5, 7, 11, 13, 14, 15, 17, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 33, 35, 37, 38, 39, 41, 42, 43, 45, 46, 47, 49, 51, 53, 54, 55, 57, 58, 59, 61, 62, 63, 5, 7, 11, 13, 14, 15, 17, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 33, 35, 37, 38, 39, 41, 42, 43, 45, 46, 47, 49, 51, 53, 54, 55, 57, 58, 59, 61, 62, 63, 5, 7, 11, 13, 14, 15, 17, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 33, 35, 37, 38, 39, 41, 42, 43, 45, 46, 47, 49, 51, 53, 54, 55, 57, 58, 59, 61, 62, 63, 5, 7, 11, 13, 14, 15, 17, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 33, 35, 37, 38, 39, 41, 42, 43, 45, 46, 47, 49, 51, 53, 54, 55, 57, 58, 59, 61, 62, 63, 5, 7, 11, 13, 14, 15, 17, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 33, 35, 37, 38, 39, 41, 42, 43, 45, 46, 47, 49, 51, 53, 54, 55, 57, 58, 59, 61, 62, 63, 5, 7, 11, 13, 14, 15, 17, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 33, 35, 37, 38, 39, 41, 42, 43, 45, 46, 47, 49, 51, 53, 54, 55, 57, 58, 59, 61, 62, 63, 5, 7, 11, 13, 14, 15, 17, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 33, 35, 37, 38, 39, 41, 42, 43, 45, 46, 47, 49, 51, 53, 54, 55, 57, 58, 59, 61, 62, 63, 5, 7, 11, 13, 14, 15, 17, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 33, 35, 37, 38, 39, 41, 42, 43, 45, 46, 47, 49, 51, 53, 54, 55, 57, 58, 59, 61, 62, 63, 5, 7, 11, 13, 14, 15, 17, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 33, 35, 37, 38, 39, 41, 42, 43, 45, 46, 47, 49, 51, 53, 54, 55, 57, 58, 59, 61, 62, 63, 5, 7, 11, 13, 14, 15, 17, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 33, 35, 37, 38, 39, 41, 42, 43, 45, 46, 47, 49, 51, 53, 54, 55, 57, 58, 59, 61, 62, 63, 5, 7, 11, 13, 14, 15, 17, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 33, 35, 37, 38, 39, 41, 42, 43, 45, 46, 47, 49, 51, 53, 54, 55, 57, 58, 59, 61, 62, 63, 5, 7, 11, 13, 14, 15, 17, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 33, 35, 37, 38, 39, 41, 42, 43, 45, 46, 47, 49, 51, 53, 54, 55, 57, 58, 59, 61, 62, 63, 5, 7, 11, 13, 14, 15, 17, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 33, 35, 37, 38, 39, 41, 42, 43, 45, 46, 47, 49, 51, 53, 54, 55, 57, 58, 59, 61, 62, 63, 5, 7, 11, 13, 14, 15, 17, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 33, 35, 37, 38, 39, 41, 42, 43, 45, 46, 47, 49, 51, 53, 54, 55, 57, 58, 59, 61, 62, 63, 5, 7, 11, 13, 14, 15, 17, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 33, 35, 37, 38, 39, 41, 42, 43, 45, 46, 47, 49, 51, 53, 54, 55, 57, 58, 59, 61, 62, 63, 5, 7, 11, 13, 14, 15, 17, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 33, 35, 37, 38, 39, 41, 42, 43, 45, 46, 47, 49, 51, 53, 54, 55, 57, 58, 59, 61, 62, 63, 5, 7, 11, 13, 14, 15, 17, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 33, 35, 37, 38, 39, 41, 42, 43, 45, 46, 47, 49, 51, 53, 54, 55, 57, 58, 59, 61, 62, 63, 5, 7, 11, 13, 14, 15, 17, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 33, 35, 37, 38, 39, 41, 42, 43, 45, 46, 47, 49, 51, 53, 54, 55, 57, 58, 59, 61, 62, 63, 5, 7, 11, 13, 14, 15, 17, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 33, 35, 37, 38, 39, 41, 42, 43, 45, 46, 47, 49, 51, 53, 54, 55, 57, 58, 59, 61, 62, 63, 5, 7, 11, 13, 14, 15, 17, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 33, 35, 37, 38, 39, 41, 42, 43, 45, 46, 47, 49, 51, 53, 54, 55, 57, 58, 59, 61, 62, 63, 5, 7, 11, 13, 14, 15, 17, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 33, 35, 37, 38, 39, 41, 42, 43, 45, 46, 47, 49, 51, 53, 54, 55, 57, 58, 59, 61, 62, 63, 5, 7, 11, 13, 14, 15, 17, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 33, 35, 37, 38, 39, 41, 42, 43, 45, 46, 47, 49, 51, 53, 54, 55, 57, 58, 59, 61, 62, 63, 5, 7, 11, 13, 14, 15, 17, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 33, 35, 37, 38, 39, 41, 42, 43, 45, 46, 47, 49, 51, 53, 54, 55, 57, 58, 59, 61, 62, 63, 5, 7, 11, 13, 14, 15, 17, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 33, 35, 37, 38, 39, 41, 42, 43, 45, 46, 47, 49, 51, 53, 54, 55, 57, 58, 59, 61, 62, 63]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0x2dbdb7b6, 0xf7db7b6f6defb6f6, 0xdedbdf6dedbdb7be, 0xdbdb7b6f7db7b6f6, 0xdefb6f6dedbdf6de, 0xdbdb7bedbdb7b6f7, 0xdb7b6f6defb6f6de, 0xdbdf6dedbdb7bedb, 0xdb7b6f7db7b6f6de, 0xfb6f6dedbdf6dedb, 0xdb7bedbdb7b6f7db, 0x7b6f6defb6f6dedb, 0xdf6dedbdb7bedbdb, 0x7b6f7db7b6f6defb, 0x6f6dedbdf6dedbdb, 0x7bedbdb7b6f78000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffe0000, 0x0, 0xfffffff, 0xffe0000000003fff, 0xffffff8000000000], fw [0x36d6dadb, 0x5b6dadb5b6b6db5b, 0x6b6d6db6b6d6dadb, 0x6d6dadb5b6dadb5b, 0x6b6db5b6b6d6db6b, 0x6d6dadb6d6dadb5b, 0x6dadb5b6b6db5b6b, 0x6d6db6b6d6dadb6d, 0x6dadb5b6dadb5b6b, 0x6db5b6b6d6db6b6d, 0x6dadb6d6dadb5b6d, 0xadb5b6b6db5b6b6d, 0x6db6b6d6dadb6d6d, 0xadb5b6dadb5b6b6d, 0xb5b6b6d6db6b6d6d, 0xadb6d6dadb5b0000, 0x0, 0x3ffffff, 0xfff8000000000000, 0x0, 0x7fffff, 0xffff000000000000, 0x0, 0xfffff, 0xffffe00000000000, 0x7fffffff, 0xff00000000000000, 0x3fffffffff8, 0xfffffff, 0xffffffffffffc000, 0x0], fw [0x38e71ce3, 0x9df1ce39c73be39c, 0x738e77c738e71cef, 0x8e71ce39df1ce39c, 0x73be39c738e77c73, 0x8e71cef8e71ce39d, 0xf1ce39c73be39c73, 0x8e77c738e71cef8e, 0x71ce39df1ce39c73, 0xbe39c738e77c738e, 0x71cef8e71ce39df1, 0xce39c73be39c738e, 0x77c738e71cef8e71, 0xce39df1ce39c73be, 0x39c738e77c738e71, 0xcef8e71ce39dffff, 0xffffff0000000001, 0xfffffffffc000000, 0xfff, 0xffffffe000000000, 0x3fffffffff800000, 0x1ff, 0xfffffffc00000000, 0x7fffffffff00000, 0x3f, 0xffffffff80000000, 0x0, 0x3ffffffffff, 0xfffffffff0000000, 0x0, 0x0], fw [0x3f07e0fc, 0x1e7e0fc1f83cfc1f, 0x83f079f83f07e0f3, 0xf07e0fc1e7e0fc1f, 0x83cfc1f83f079f83, 0xf07e0f3f07e0fc1e, 0x7e0fc1f83cfc1f83, 0xf079f83f07e0f3f0, 0x7e0fc1e7e0fc1f83, 0xcfc1f83f079f83f0, 0x7e0f3f07e0fc1e7e, 0xfc1f83cfc1f83f0, 0x79f83f07e0f3f07e, 0xfc1e7e0fc1f83cf, 0xc1f83f079f83f07e, 0xf3f07e0fc1e7fff, 0xfffffffffffffffe, 0x0, 0xfff, 0xffffffffffffffff, 0xc000000000000000, 0x1ff, 0xffffffffffffffff, 0xf800000000000000, 0x3f, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffc0000000000, 0x0, 0x0, 0x0], fw [0x3ff800ff, 0xe07ff001ffc0ffe0, 0x3ff81ffc007ff03, 0xff800ffe07ff001f, 0xfc0ffe003ff81ffc, 0x7ff03ff800ffe0, 0x7ff001ffc0ffe003, 0xff81ffc007ff03ff, 0x800ffe07ff001ffc, 0xffe003ff81ffc00, 0x7ff03ff800ffe07f, 0xf001ffc0ffe003ff, 0x81ffc007ff03ff80, 0xffe07ff001ffc0f, 0xfe003ff81ffc007f, 0xf03ff800ffe07fff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffff000, 0x0, 0x0, 0x1ff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffc0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0], fw [0x3fffff00, 0x7ffffe0000ffff, 0xfc0001fffff80003, 0xfffff00007ffffe0, 0xfffffc0001fff, 0xff80003fffff0000, 0x7ffffe0000fffffc, 0x1fffff80003ff, 0xfff00007ffffe000, 0xfffffc0001fffff, 0x80003fffff00007f, 0xfffe0000fffffc00, 0x1fffff80003ffff, 0xf00007ffffe0000f, 0xffffc0001fffff80, 0x3fffff00007fff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffffe00, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]]
def NN : ℕ → ℕ
  | 2 => 10
  | 3 => 62
  | 4 => 382
  | 5 => 991
  | 6 => 654
  | 7 => 53
  | 8 => 1
  | _ => 0
def HTl2 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xf1ca136ae1700075, 0xba05f9d29f4487f6, 0x88f026c57fd1e406, 0x78abda132cbc2d01, 0x2b5ed12816c1a682]]
def HTl3 : List ℕ := [fw [0xffffffffffffffff, 0xfce2eb91f83d1e55, 0xf2a8b071ef412454, 0xec692213ea4130f3, 0xe24297d6de7469a4, 0xde4da727da325aec, 0xd88b2a86d2e327f3, 0xd1216523cfe8799b, 0xca2385f5c9964644, 0xc8c47a1fc7ebf983, 0xb9fc3899b907568a, 0xb3adb958b341e513, 0xb1dcc475acf0f1ce, 0xa9f63a25a74d2f97, 0x9c4cd82f99b9598d, 0x95900d88923d3c65, 0x8f80548b8f36d66f, 0x7fd1e406794d4d18, 0x7423f6816ebcac23, 0x6345f10556a608e3, 0x525fdbef525d3d2f, 0x51a94fc350fbbf45, 0x50836ad14c70e159, 0x4b52d55f47e1054c, 0x411364d0404118b2, 0x3fcfa0473f38cafc, 0x38e46b61339955cd, 0x2f89a2862dde9a63, 0x2cf02a15214a08e2, 0x1fa983c51d8943eb, 0x18a34b1f108508b1, 0x1044f9c0023546fb]]
def HTl4 : List ℕ := [fw [0x3320f1b33287734f, 0x32806b9e3262b7c7, 0x31cc5e5e30cae054, 0x305429c02f9f7fd1, 0x2f7fe14d2ec6e25e, 0x2ca6fcff2c03ec1a, 0x2bcb41952b30eda8, 0x2b10e50f28607385, 0x279a83762784e6d5, 0x26de0cd82630fa47, 0x25299e122495fd5b, 0x23915016219bf4bd, 0x2199ac3a1fe9fb1a, 0x1fa45cc21eeeff55, 0x1dde2e8819f2ba3c, 0x199c2b6018dc58da, 0x183e1c921757c60b, 0x16bc39aa16bae066, 0x1659378315f270d6, 0x13d0c18c131f3848, 0x122c95741155b023, 0x1051f5860f9ea3ea, 0xf58c7040d84d135, 0xd1faa1e0cac9de0, 0xc9456290bacbec7, 0xb4bb9bb0adac2bc, 0xab9bc550a9f9b3a, 0xa12ce33078bd289, 0x6d72f9d04f37bbf, 0x4f129110484193f, 0x42b50d903821305, 0x2e67919010b6679], fw [0x619e4763618b0bb2, 0x5ee8692a5bdd4199, 0x5b0145e45ab7c7c8, 0x5a93c8cc5a21b3fb, 0x59c957c859941ec2, 0x584aa1e8576663a0, 0x558c4ba2555eb15f, 0x553a2b9a552bdf4e, 0x538015b453256c0a, 0x52cfe143529b2e6f, 0x5224a3ba50cead44, 0x50bb73c24fad417f, 0x4f4e1d594d82722b, 0x4be669f14b9bc730, 0x4b6345ed4b52d55f, 0x4b4f4fc549fb4213, 0x49158b234866d0a7, 0x48495dca4744803a, 0x44d2fcf944cb137e, 0x43aa23cc42bc66eb, 0x427e703042501c42, 0x41f74d6640e28bb7, 0x3fe3d9353fa72ea9, 0x3f5b82743c551c7e, 0x3be1c39b3b11812d, 0x3998734d3985807f, 0x386d94c2385475fc, 0x383cf2bc380d4be1, 0x37ea846a37e0fd30, 0x368f9bb635574d5c, 0x34de4d2a33aeac6d, 0x33a95c9633585f0c], fw [0x87f993ab87adfbcf, 0x850e607484c30430, 0x843ae2a982dd60cc, 0x82ca28ec821577ff, 0x81a7ad4a8040718a, 0x7fdccabd7ebff0af, 0x7e2bae6e7e022b24, 0x7de8e11d7d947dae, 0x7d5db5ce7cb469f4, 0x7c81c0887bfb0e11, 0x7b4d7d937ac83412, 0x7ac4a5ee7a837e03, 0x78585ac1782ff4c4, 0x76ff3dcd76c29fa7, 0x769bc535746f174a, 0x7321c6bf730ebff4, 0x729321377222a89c, 0x71cb4d1d6fb3d7c1, 0x6f765a966eaec65f, 0x6d72a3d36ccb59bc, 0x6b352614698a894a, 0x6957698469442dd3, 0x692cfbf367fab5a0, 0x67ee8f0d67d8247c, 0x66e5fce06650cee9, 0x660afb4c6593d608, 0x653a4ae664c8958e, 0x647ab582644d0d2a, 0x6361525962d9de18, 0x620e226461eccac7, 0x61d2835061ce135e, 0x61cc7e3d61c22f98], fw [0xb80365ddb5c58f0b, 0xb57271f5b5545548, 0xb44b3a61b39c51de, 0xb1d66f92ae3f835b, 0xae21964bae0b2516, 0xac73e186a92c1c1b, 0xa8d2ead4a5e2e5c6, 0xa543f02ca4af83d4, 0xa411fa81a3d6bdeb, 0xa3d2f773a38393a8, 0xa2514f2ea1e7dab3, 0xa1da4963a19300b5, 0xa186c13ba07dc12f, 0x9f1d3e329ee690fe, 0x9e71652d9dabbfbe, 0x9d51281e9ca2567c, 0x9c58d8609b696af4, 0x9a7bdc9f9a74e669, 0x9a2f44e799d9de94, 0x99cd9f1a98eecd1a, 0x97d7eb0e977ac186, 0x972fa7fe95f29d9d, 0x957c79f79514b009, 0x94c87fd0936ceadc, 0x923d3c659162f17f, 0x910738d590c54d64, 0x90b875ef90aba3ec, 0x8f977b028f388af2, 0x8f36d66f8da6d50e, 0x8d3792748d0f5daf, 0x8c8791c28aa786e2, 0x89a9cf5e8920ec8c], fw [0xdc4e1bf5dc0ef185, 0xdc0ba293dc05fa05, 0xdb0d473dd9f52b5e, 0xd9af49edd863c369, 0xd7f9fb10d7e2c16e, 0xd7db61e4d792d8af, 0xd7749e42d6635a66, 0xd63f201bd620e0b2, 0xd57fed61d447f873, 0xd19eede5d1942885, 0xd0e32949d072c7d6, 0xd02bb5f1d0223fc3, 0xceee19b9ce7c9c52, 0xcdc6cb40cda5c696, 0xcd4692a8cd3b3d7c, 0xcae1ad95c9db9d3b, 0xc9ca8595c86c48f3, 0xc7e9019cc7e3849e, 0xc701d7f0c6d040b2, 0xc64342dac63a5f36, 0xc6071380c5eca475, 0xc5418f28c530a12a, 0xc4a80846c4481cd4, 0xc43d9131c427950e, 0xc312abc1c2d26d48, 0xc151728ec0d67e0e, 0xc04f6f05c0330e23, 0xbfe1cbd6be29a1ca, 0xbcf8e9dbbc8efab3, 0xbb4a111ebaab9105, 0xba3da36cb9fc3899, 0xb97f1701b963f6a5], fw [0xffffffffffffffff, 0xff84302cff7d8c6d, 0xff1a4721fe604257, 0xfe4df02afdb24d4d, 0xfcef9ae3fc308f0c, 0xfbd375d7fbc8f0df, 0xfb9129edf908a33c, 0xf85fdc1bf82bb9b5, 0xf78f28c5f6ec2ccd, 0xf687a8d5f49869bd, 0xf46a306ff3d807cc, 0xf3c0113df316386d, 0xf2c364f5f0c41037, 0xf091e1f7efcbaeed, 0xef991896ef6c4545, 0xeed0f5c7edd95c0d, 0xed76cf81ecdf479c, 0xec071908eb9691ef, 0xeb3844c5eb0a42d4, 0xe8b0e388e8305dfe, 0xe824771ae7399f09, 0xe706da6fe6842dfa, 0xe4797a9ce4670f17, 0xe44df6e7e4243c73, 0xe38cbd82e2c02b2c, 0xe253d1fae1aaf283, 0xe171a3dce086578c, 0xe06b54f9e03889b9, 0xe01511cadf4d6c04, 0xdf473f8dded2e119, 0xde91ff1cddead41f, 0xdd61f147dcc20269]]
def HTl5 : List ℕ := [fw [0x1276356d122c9574, 0x12240af711dc8114, 0x11923aec11128557, 0x10b14c211062b8b9, 0xfb2ed9b0f9ea3ea, 0xf93a7640f5d8748, 0xf5147ce0f1f0894, 0xebb41fd0ea951c1, 0xe3b31030d6b5263, 0xd5a8df20cfe6a3a, 0xcfd8d440cb350b2, 0xca5904d0c989050, 0xc7e2b740c0a0061, 0xbfb12270b764651, 0xb0022ab0adfcf25, 0xadac2bc0ac2269f, 0xa61772a0a4c2884, 0x9db23bf08a99698, 0x735465306dfacaa, 0x6820ee2063c1ea3, 0x5ff773805e3b835, 0x5b230420596bac7, 0x51b23b604faf57c, 0x4f37bbf049d8cc2, 0x43da067037b07f9, 0x36e8dec032a7dc2, 0x2e6791902df82e9, 0x2b5627902930663, 0x25e4af002347fc1, 0x1c65c95018cf90e, 0x14c935e0097689b, 0x2b2f96000aa317], fw [0x26de0cd8269faf52, 0x25268798241cc232, 0x238ecdca2353d755, 0x22f7807e22f748fd, 0x227d78082229076b, 0x21f78a3a218475fe, 0x2132b3c820d72dfa, 0x20cda9c520c05094, 0x207d5bf420211b50, 0x200dcb541f372da1, 0x1f01070d1eea2810, 0x1ec6e5ad1e569388, 0x1ddee38d1ddd60da, 0x1ccf6a391cb068e1, 0x1c973d521c5df7f3, 0x1c2b7c0c1c08a391, 0x1ba0e44c1b6afa58, 0x1b57e1b51ae3a04a, 0x1ae0a23c1aa64f83, 0x1a9d930d1a45e262, 0x1a332c881995a335, 0x195a669f1956a027, 0x194d868b19073c5c, 0x19072e7318e33726, 0x18aca97517d4f7e2, 0x176b83671716a969, 0x170a69ef1674641e, 0x15f270d615e7412c, 0x158a031814de1b31, 0x14374d95142f92d1, 0x13f8af06137ba890, 0x1327801b12d4d0d2], fw [0x36c61d87367529c6, 0x35bfcc7f352c810a, 0x350b7aa334cf3e55, 0x34c51f2c3477be4e, 0x34648c813460985b, 0x341664db33f5f435, 0x33e7eb3a33cac463, 0x3387856333585f0c, 0x3328e65432d1d7ee, 0x32c4ce66327c928f, 0x326c14a1321a8992, 0x3205a36a313962a6, 0x31391ab43081ea93, 0x305429c0302f39b9, 0x302d2eb02f7fe14d, 0x2f7a6a242f3a5541, 0x2f1e9d552f02bfb5, 0x2f008c372ee79f59, 0x2eb32e492e88784e, 0x2e689ac22e5e91dc, 0x2e58d1732e3b94d0, 0x2e0169b92d67f1e0, 0x2d4320f12d0bfd0b, 0x2cfd8e8e2c8c8dbd, 0x2b4937bf2af61aa9, 0x2ac08fe02ab0a29f, 0x29d7276a29cee315, 0x29847c3f296cf34a, 0x293c6d9728d2796e, 0x28c822b828954711, 0x2890501b2795f64b, 0x2769261b26fa0c28], fw [0x43296f4a42ca3b5c, 0x42699fd941ea4244, 0x41a9845941772cbf, 0x416dd41441496eb6, 0x40655649402d6073, 0x400b140b3fbeed4b, 0x3fae4daa3f8f22c0, 0x3f8cc1c23f7acbaa, 0x3ef17d6d3ed5ce96, 0x3ecc1d6b3ec8c65e, 0x3ec1d6923eb31c44, 0x3eae39e93eac428b, 0x3e3724553d70f696, 0x3d6caa503d5a433c, 0x3d3c14a13d1002a7, 0x3cf5dd363ce5a32b, 0x3caecee73c33512f, 0x3c30e06f3c25f78f, 0x3c1b45dd3be36152, 0x3bce6bf03bc6eb8e, 0x3b9232903b704d29, 0x3b20d86e3b0a3e9d, 0x3ac537dc3ab449de, 0x3a860ec93a637da5, 0x39c139e539bec58b, 0x39b81b6e389c33a2, 0x38836f6d38743e52, 0x385f308f385615fc, 0x385475fc3851f1ea, 0x381f2f313805cb2a, 0x3708b47136fe5c2e, 0x36d8665336c7de88], fw [0x5415a7d0536e7cd3, 0x535d027552fd0eae, 0x52ec65ef52e599fb, 0x52e0267552cb7b6d, 0x529b2e6f526faac3, 0x5229f51951fb475d, 0x51d1c4a9515fe76b, 0x514b49d851304090, 0x50fdb7b750df11ce, 0x50552dd7503e6382, 0x503171224fcee877, 0x4fbf279a4f78d412, 0x4f5809824f32f2a1, 0x4f2681cf4f0524f8, 0x4e17cf674e0c00b1, 0x4de76c1d4da163bb, 0x4d82722b4d7da3c4, 0x4d5f0a984d168163, 0x4d0cefaa4cf846f6, 0x4caf7bd24c7ec013, 0x4c5e11964c231d13, 0x4beb6a884b7e1796, 0x4b03961549771e6f, 0x4925efad49158b23, 0x481793a947a805e4, 0x466564ac45e455ea, 0x45b8447c45af5ea5, 0x45a5e87744c59df2, 0x44acfd7244881654, 0x4471c26d443710f0, 0x43f470a943ee9d66, 0x43df19b0434a73f4], fw [0x651cc14a64b55abc, 0x644d0d2a6429a5df, 0x63ac89e0639774d1, 0x637c16916328f9af, 0x631851236262f050, 0x62432b0962336d1a, 0x618dad23618b0bb2, 0x618ac1bc615f57bd, 0x6150746c6149c77a, 0x613106dd60f74b2b, 0x60bbed795fb5397f, 0x5f0a25405df064a9, 0x5db406b25da81fce, 0x5d6c51cf5d2481dc, 0x5cbd47bd5c8a8323, 0x5c3528875c2a43d9, 0x5c07d6ae5bdd4199, 0x5b9d856b5b81379c, 0x5b603d9f5b301867, 0x5b1c9ea25af15851, 0x5ab7c7c85ab39ea7, 0x59eab7cb59d19f9b, 0x59a6c54b5936757d, 0x5919098c59139974, 0x58f097ca5843d3e0, 0x5751031f572e9b37, 0x5704685556dfa3f0, 0x5619f74456170478, 0x55eefdad556b5fbb, 0x5568b9f55562a35d, 0x550a115454cae841, 0x54689df35442b9b7], fw [0x7494d2a574872ffb, 0x73d198de738821e9, 0x7385bbc6734fbd90, 0x7335f60172590bf8, 0x71e5cba671e29015, 0x71b437c0714c9993, 0x71341e0d708f3aa3, 0x705136796ff3f7fa, 0x6fec9c116f88368f, 0x6f725ece6f37ed8d, 0x6f32919f6ee43189, 0x6eb366146e1040d7, 0x6de384cf6da650ab, 0x6d946b9d6d57ab68, 0x6d4ad7186d12d179, 0x6d0e25396cf87d1b, 0x6ca1da906c6537bd, 0x6c5c35b26c58f843, 0x6bbada7b6b7831a1, 0x6b6836126b3d4fb8, 0x6a736d416a3e9294, 0x6a3d254d6a1c1271, 0x69edd92369ad40c2, 0x691879de6909968d, 0x6902e99b687df6c6, 0x6837d29a67fab5a0, 0x67d8247c6778093f, 0x6741f1f3662c31d3, 0x66188d7066158aab, 0x6609066b65c3be2a, 0x6593d6086572018b, 0x654f57a1652451b2], fw [0x85cb09bb85224c99, 0x8519336d8518bae0, 0x84dc6fb38458552f, 0x841b1616836ef4a1, 0x830879e482dd60cc, 0x82b1f6b182a352cd, 0x8299c11481a96a72, 0x8139bf7381333c98, 0x80e7355c80cf626a, 0x80b11a91806abf55, 0x805e6b6b802343e9, 0x7ff2c4877fedbf7a, 0x7f6201c47f5f8c8d, 0x7f1e1bae7ebff0af, 0x7d772a587d219f91, 0x7d0f7b387cfcd9ef, 0x7cedb2b97c8a10ef, 0x7c5ad84c7c2eb164, 0x7ba2c3677b206b92, 0x7a93e28d7a77246e, 0x7a74d1c07a6fa8cc, 0x79aef9887905bbb4, 0x78f7f87078d0f4c6, 0x78b8139d786dc7a8, 0x786a21c878485cc4, 0x7839a266782d8df5, 0x780e50c377a8dfa3, 0x76f4a26d76f10fae, 0x76e9b28d769d53aa, 0x768f0f2875d9ffdc, 0x75a10e13754d8dbe, 0x7510cd897507d8e0], fw [0x963b66ab9611daf1, 0x95f29d9d9586e462, 0x9566e10495280571, 0x948cdcc79472a804, 0x945441a394478e05, 0x9427da1f937ee09e, 0x932ecb0b92873547, 0x92871c01924a86ed, 0x92199e2990f48515, 0x90a28d379024e358, 0x8fedcca48fe59456, 0x8f9182c28f8e959f, 0x8f7bbee28f7662eb, 0x8f3a52ac8f1fd40f, 0x8f1a53dc8ecc73d0, 0x8e657f518e600189, 0x8ddc1d848dc1c541, 0x8db41f8c8d92fee9, 0x8d36ea2e8d1cca1d, 0x8cdb6eba8cd1dd01, 0x8cc6bfac8c8e6be4, 0x8c8afccc8c771e82, 0x8c3e89158c24419e, 0x8b7619858ab7eb6c, 0x8a9164cc8a365882, 0x89a9cf5e89a3f719, 0x89546a3b88fb3d2a, 0x88f2e194886b0b91, 0x885d878687b03e23, 0x877c15f286d9529b, 0x869fa099866d4ba0, 0x8617c3e585d59e35], fw [0xa5d7d26fa5710897, 0xa52170aaa4b3f322, 0xa49c0954a4679f84, 0xa459c90ba439abbd, 0xa411fa81a3eaaf8c, 0xa39e2a09a309ae8e, 0xa2b909d5a2b1c404, 0xa2963764a27dac79, 0xa22aa5aea116395f, 0xa0f64ddba09f8370, 0xa082fde1a0522469, 0xa03137af9fdf852a, 0x9f2327069f1aba20, 0x9ed1f3489e3eea06, 0x9de41c349d9907c0, 0x9d607e429d1e2c25, 0x9d088f849c8f6a89, 0x9c641aa29c61b587, 0x9c58d8609c45fee8, 0x9c3159be9c0d63c4, 0x9be507e89b637fb8, 0x9adcf55e9ac07e36, 0x9aa495779a8d4f69, 0x9a4d20a39a05960f, 0x99d9de9499cd9f1a, 0x99cae45d99af486b, 0x992da804992c20b8, 0x98ada73698294063, 0x982888e397e6dcae, 0x979eb677974f1cec, 0x9734e103971f9d6c, 0x971d54e9969ba7ff], fw [0xb56781e4b566f3c1, 0xb4e8413bb4a09e82, 0xb474863bb463a2bf, 0xb4056df4b35be32d, 0xb33bd948b307c855, 0xb2f6ae22b2aae479, 0xb1f9b49eb1a1a147, 0xb1656c4ab1579ba1, 0xb08f2b94b0762d48, 0xb0328697b00366ca, 0xaf1c1bfcaf14c27e, 0xaf09292eaed0328b, 0xae5971d3adf13d71, 0xadd81eabadce7787, 0xadc6bc29ad64a5df, 0xad2f1f1aad2cc2b6, 0xacda92cbac9958ae, 0xac786a61ac6d1543, 0xac552b75ac134465, 0xac0748e5abf3d72e, 0xabb97b12aba2c10c, 0xab82b727ab003e19, 0xaaf1c258aadaf60b, 0xaace5d5daaa7e1e6, 0xaa53d272a9fee159, 0xa932551ca92d0545, 0xa916cd5ba8a49a62, 0xa883c702a86a2a87, 0xa853e972a804144d, 0xa750070da7062842, 0xa6b034afa6a04fb2, 0xa687ebc2a633fc15], fw [0xc63f1c71c57f65d5, 0xc56d0debc4f4ee0a, 0xc4d1c608c4a6ba44, 0xc44bef4ac3e7a2e3, 0xc38ad893c377c30e, 0xc31fe0e6c306abc7, 0xc3061adac296c5ef, 0xc26d1e26c23e9107, 0xc16a12a0c0d2f874, 0xc0400c49c02d9150, 0xbfa0fd6abf6aa0c5, 0xbed46d51be9933d2, 0xbdc643b4bd9f3863, 0xbd9b9346bd959bfd, 0xbd81a735bd2015e2, 0xbcfe6638bcf47ee3, 0xbcf055a3bcc828e9, 0xbcc4a8bfbca3811e, 0xbc8efab3bc2e80c2, 0xbc2da85cbc10e032, 0xbbf9006fbbbea0ed, 0xbb1a51d6baab9105, 0xba9b00adba58d6c6, 0xba56a5a8ba2596cd, 0xb9bc3500b927a599, 0xb8114b35b7eeba11, 0xb7d5ea2ab7425af1, 0xb72c73cbb6e35725, 0xb6d95010b6663466, 0xb652735fb63269e4, 0xb5f326bcb5aa6b9d, 0xb59c8e47b57abfbd], fw [0xd61cdaf0d5f655f7, 0xd571d23dd4b51ea9, 0xd4700023d46c11d9, 0xd42ce1e9d41f34b8, 0xd3735aa1d3460afa, 0xd2f3f661d2d47e78, 0xd27ee456d1b20bae, 0xd160ea48d0afe95a, 0xd081baf4d040dc13, 0xd03b7077d017717b, 0xd00f71cccffd5693, 0xcfa55caacf38b7dd, 0xcf17c771ced68644, 0xcea3e165ce881575, 0xce8025b8ce63b8cf, 0xce3f0fddce3d33d6, 0xce287c39ce153b88, 0xcdffc2a3cdce4a97, 0xcdc6cb40cd17f346, 0xcc2c07b1cbeffa8b, 0xcb8ce8d9cb520dca, 0xcb4f0ba4cb1b5c57, 0xcae25a0ecad90307, 0xcabdd449ca9c1c12, 0xca71a095ca008207, 0xc964fb12c9044aad, 0xc8985796c887b9f2, 0xc85389f2c81ed71e, 0xc7f92e6ac7a2e66c, 0xc7246aadc66360f5, 0xc65c1967c659a3a2, 0xc65255f3c646a082], fw [0xe966b116e8e2aa4d, 0xe8d70513e89268a3, 0xe87dc9fae8324b71, 0xe816c9e6e7b6efe3, 0xe7a6514be724bd30, 0xe7111855e6323570, 0xe6093332e59bcf6c, 0xe4fa0345e4ed4e54, 0xe4b7ee98e4879f3c, 0xe44df6e7e3d50628, 0xe31856d8e2f9f496, 0xe2cff8efe26b7952, 0xe255242be235925e, 0xe229fd0ee2206b55, 0xe1002c17e06b54f9, 0xe057806de03c6557, 0xdffe3266dfd35b2c, 0xdfae1651deb0a4a2, 0xde818affde71a7d9, 0xddead41fdddc3959, 0xdd7e5e4fdd7237bc, 0xdd661be0dd655e96, 0xdd5bcd2bdd45646f, 0xdc6e40cadc69a58f, 0xdb96d465db497c21, 0xdb177eb7db0b63fa, 0xda582bb0d9d0b5d9, 0xd9c064f3d8ef1829, 0xd8e4fb08d85d86c7, 0xd80e4292d77ed4e3, 0xd7562bffd751bc0d, 0xd75026ecd69ac20d], fw [0xf745337bf6d48eba, 0xf69fc6bdf5e2a26b, 0xf5c41a39f5617b9e, 0xf5228d78f51836a2, 0xf5092479f4f396e3, 0xf4a3f2def47bf707, 0xf443995ef4289016, 0xf3d807ccf3bb8a03, 0xf385d3d3f37abf16, 0xf36b3690f34d73c8, 0xf318265df2702fcc, 0xf253b8c3f250c755, 0xf23812a3f2200503, 0xf21efb69f20ac881, 0xf1c690f3f1948d3c, 0xf178307ef04bdcc1, 0xf0484e9df00726b2, 0xef1b6c99ee9447f4, 0xee586fd5ee3789f6, 0xedc638e1edba6cfc, 0xeda8597ded530dbc, 0xecdf479ceca67075, 0xec836f57ec6f6df5, 0xec2c8007eb75d340, 0xeb6aec6eeb60851a, 0xeb36ae70eb268eb0, 0xeb1e2bd6eb0a42d4, 0xeace50d2eab316b7, 0xea8e4847ea891b10, 0xea74d08bea249b73, 0xe9f2bff9e9f07429, 0xe9ed42b5e9e434af], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffd4832a, 0xff4c697dfea4953b, 0xfe1bc1c2fdf6bfa0, 0xfde441a5fddd98a1, 0xfd7d3c5afd589c00, 0xfd31a47efd1a9dbf, 0xfcacb904fb9554b4, 0xfb43eb07fb3c2350, 0xfb207125fae630a6, 0xfa46acdffa2951ed, 0xfa09e976f96abc23, 0xf96965fcf9681381, 0xf892381df861097b, 0xf85e8665f85180f1, 0xf7b97959f793475c, 0xf7775ddef75dc2e4]]
def HTl6 : List ℕ := [fw [0x1995a335196e5840, 0x1921d2bd19072e73, 0x189e4f8c183cb289, 0x1819e0181750f71b, 0x1699e213165d361c, 0x16232c241606a695, 0x14de1b3114bbd597, 0x149e62d414559bfc, 0x13c292ba13367680, 0x1327801b12e426f6, 0x1213133d11dc8114, 0x11b5027211910c78, 0x1168b09c11379bb4, 0x10e7286c10609e12, 0x10283e2b102029d6, 0xf6c4fb60f5d8748, 0xf5147ce0f4e8d11, 0xf32f11f0eb150b8, 0xddcd94e0c7e2b74, 0xc45165c0bd53687, 0xbbf0f5f0b8407c5, 0xaff977b0add4b13, 0x9d7ea5709940d9a, 0x902895208b273bf, 0x8a99698086707b5, 0x7b7da3307031777, 0x6820ee2057d895b, 0x571755805693d0a, 0x5152b76048b1bd5, 0x35fc63803494c78, 0x337c84001fac736, 0x1a7ea52003b9420], fw [0x327827973273fe57, 0x3254cfd732485173, 0x3205a36a31b22976, 0x31b15110317ca923, 0x314249a1309dfa8a, 0x302f39b92fa93f81, 0x2f3d3d1c2d5992de, 0x2d0bfd0b2bb61298, 0x2b76cf702b2036fb, 0x2afe68712aea9c75, 0x2a6be9ef29f82eef, 0x29dc5c48298916a8, 0x28bf81fc288b7109, 0x282e8d2d27f6b8e4, 0x26fa0c28269faf52, 0x258c46d524cbb443, 0x24986b322427a761, 0x23eb4094234a64dd, 0x22f7807e22b2c7ce, 0x22b06b6a225e3b7f, 0x21fc131521f0bdf7, 0x21d8d42921b1daf8, 0x21065fdb2083e6cd, 0x20756b0c1f3ad4fb, 0x1e9a760f1e7a4e69, 0x1e076fb61dedd33b, 0x1dd792261c89d0f6, 0x1c0b94761c027798, 0x1bb148d61ba37e73, 0x1b31f1f11aa5195e, 0x1a379bd61a1fb208, 0x19eb483819bd5471], fw [0x47a9dcf64735b462, 0x469679944633920e, 0x460563a845c484c7, 0x45931a8045898f8b, 0x4578113844c59df2, 0x440bbe294403ce6c, 0x43e7618343c2b891, 0x43c0dc8a43ac24ed, 0x4398e43c43836b57, 0x434a73f4431a93cc, 0x429b9bfa4286c566, 0x41c346b64173a33f, 0x416f8ab24110918d, 0x40d5b67e405cabbb, 0x401fc4c63edd5773, 0x3eac428b3e87f361, 0x3e1c004a3e0b62a6, 0x3dbeef173d268f20, 0x3c86038f3c25f78f, 0x3bdfc21b3bdd4c56, 0x3bca49363b030e89, 0x3af0b69f3ace3bb4, 0x39cf97fe396b4b97, 0x38fb6bc238a3899a, 0x388a547b38743e52, 0x3851f1ea373b52ca, 0x3708b47135bc88d4, 0x3567de14352c810a, 0x3503e3ee3477be4e, 0x345816053349ec68, 0x33108a3033054fe9, 0x32a3be9632820eec], fw [0x633e15b0632c0231, 0x62d6b6706270ed7f, 0x6262f0506207180b, 0x61f316a96150746c, 0x60ba57246051f986, 0x6036bf6b600cc3c4, 0x5ff8793f5e7e5f21, 0x5d3a98975ca865e4, 0x5c94c1095bb5de24, 0x5a70f7085a0b47f0, 0x59d19f9b5958aedc, 0x594f1d2358c02c2d, 0x587d9d4a5853a1a3, 0x57b93b1257a41409, 0x5751031f5698a477, 0x5683d4cb55eefdad, 0x55db2921556b5fbb, 0x555703e05531bf05, 0x540533b353f5508d, 0x53c5189c536e7cd3, 0x536d66ff535fe20d, 0x5332ec8552e9074a, 0x52c90d2351f1e97e, 0x515fe76b50cd24d5, 0x4f2681cf4e72c0dd, 0x4df42e3b4caf7bd2, 0x4c1e6ac14ba083a4, 0x4b79feab4ac4fb8f, 0x4a38c75d4a3438cc, 0x49b08a9d49a2dd6c, 0x49771e6f4925efad, 0x48c9b3ae4868168b], fw [0x7c05b7917b35d8f1, 0x7a7e9e2b7a213571, 0x79ccaea078feb0a8, 0x78f2369b786a21c8, 0x7839a26678390b28, 0x77e1f39f77acc9d3, 0x77a8dfa3774a0544, 0x773f4c4b7727627d, 0x7710a1bd76d03c0d, 0x76b644e7769d53aa, 0x761b114a75d79c91, 0x758e4bc675582bde, 0x74d01231737a6854, 0x7367ea5973614155, 0x730e161372dc44b4, 0x72bce751729e4673, 0x7118fd6870c793bb, 0x70bfcc04708f3aa3, 0x7069d95a6facfaa1, 0x6f37ed8d6eee64d7, 0x6ee431896e706111, 0x6e15e0d16dd529a5, 0x6d946b9d6d16f010, 0x6c236f716b664b1f, 0x6ae524526a9bdf56, 0x6a279b9269ff9fbb, 0x69ac38ca693f32b7, 0x691dc40868eedf44, 0x68cb1f9567f3d880, 0x67d76177671835f0, 0x66fbd93266df9acc, 0x6417f0a863bb32aa], fw [0x95ab3a0f95a4c3ff, 0x94f4aedf94dc3387, 0x94bad650948cdcc7, 0x946dd0bf945441a3, 0x944a8e5c93628c3c, 0x925312e891e1a0a2, 0x91af24bb90eea307, 0x90db8a64906748f9, 0x90519cdd8fe59456, 0x8fc98b118f7bbee2, 0x8ec2d8208eb9d9eb, 0x8e8ad7228e49fa16, 0x8df7b7008c88460a, 0x8bf80ccd8b761985, 0x8b0dabc78a9164cc, 0x89a93c4388ff513f, 0x888ad3e78868877f, 0x87f9de1c87f24cea, 0x87b03e23871f4a06, 0x8715e39b86ffdf64, 0x86962e068634f4d0, 0x85e661688543169f, 0x85224c998518bae0, 0x84a2b143848e53e3, 0x843eeaac82eefb12, 0x828135f3821c38ff, 0x818da910817ebad6, 0x8139bf7380b63cf9, 0x80abd9ee805e6b6b, 0x80245bcc7fba7843, 0x7e2d3f477e0e1050, 0x7d2292a07cb8ef02], fw [0xadd59a99ad8973d9, 0xad2f1f1aac8c5d20, 0xac4b8737ac49c636, 0xabfb28c0ab82b727, 0xaab029b9aa52e704, 0xa9fb66fda9799ce4, 0xa96b93e9a94e6d12, 0xa90b2e12a8ac8f03, 0xa855809da8487715, 0xa79e3241a76798b4, 0xa74077d2a6bd0b55, 0xa6bcc363a6a04fb2, 0xa581f550a52170aa, 0xa4bdfdf0a4b3f322, 0xa4a24604a49c0954, 0xa48434e6a411fa81, 0xa3bf3d7fa28fa5ba, 0xa1767d00a0ef11f8, 0xa0344b4e9f5ad019, 0x9f3d17649ef09bf9, 0x9e56221d9e4bcb67, 0x9e18efc09e184202, 0x9e13f8ca9da6b580, 0x9cc611679c61b587, 0x9c58d8609c235801, 0x9be507e89b13131b, 0x99a06ae1998db404, 0x993c854298d1f9ab, 0x987b292d987af1ac, 0x97d6d9a497acb01a, 0x965ad6a996515274, 0x9643f943960104a3], fw [0xc662ba7dc646a082, 0xc4fb88f5c4dbb231, 0xc4aa2a7ec3250c6a, 0xc31fe0e6c3061ada, 0xc2332481c22b2f4f, 0xc20268c2c1e1ba45, 0xc1a6c5c2c16f1337, 0xc101c045c0a5d038, 0xc033b2a6bf4e8322, 0xbefac71ebea9985c, 0xbe9933d2bdc643b4, 0xbc2e80c2bbe90d5b, 0xbbbea0edbb67fe99, 0xbb3bed2bba4946a1, 0xba0bbf03b9b01659, 0xb7ed4888b778a77d, 0xb72d2d08b6fad56e, 0xb6f17cc3b6cd1765, 0xb5b10922b58ebcba, 0xb5854dbfb566f3c1, 0xb54295fab531f659, 0xb5106a71b474863b, 0xb4597745b44fc61a, 0xb44c6f0db431e298, 0xb42feb3ab3bacd04, 0xb2ddebebb2bfbd50, 0xb293ab56b2694bda, 0xb2327796b1b6f9de, 0xb1b4891eb19eee8c, 0xb1670a01b0d3cd42, 0xb08de74caf3bc41d, 0xae07181cadf7e701], fw [0xe1f7a8dae1dfde61, 0xe0ebdec1e0885d43, 0xdffc29ebdfc0cdfc, 0xde86924addbb7b49, 0xdd6ce94ddcfbb1ee, 0xdcc59aa2db9c361f, 0xdb4766d9db34efbc, 0xdaf5aa3adaa7fa61, 0xd9d0b5d9d9ad4e8e, 0xd930328fd91b1d80, 0xd90d6806d8ffbf40, 0xd89bf9d2d7b715c9, 0xd71155d2d6cd7029, 0xd67af3dad4f9a034, 0xd4b51ea9d48dcdef, 0xd3740d58d2a82a8b, 0xd1adec88d160ea48, 0xd1505508d0b3c116, 0xd068f1cacfd645eb, 0xcf2a6dfaceba1e2c, 0xce974223ce63b8cf, 0xccd4abcecc881104, 0xcc634c9fcb9aad27, 0xcb8ce8d9cb1b5c57, 0xcaef086acadcda1a, 0xca1ea085c9ec46a2, 0xc9c66266c887b9f2, 0xc8700e9ec863cf24, 0xc85037fbc84f241c, 0xc81ed71ec7ecd4c7, 0xc7bf7538c77ef00c, 0xc6e3901ac6b3e93f], fw [0xf793475cf6bd6822, 0xf6b6e547f66ade0b, 0xf582d9a2f5617b9e, 0xf538063ff4f396e3, 0xf4e5aa73f4e3353c, 0xf4ca88b7f4b29ee9, 0xf4a1c45df443995e, 0xf4289016f2a54840, 0xf280829ef2715b68, 0xf2702fccf20db99e, 0xf1b25a13f1266c16, 0xf0e80ec2f0a41441, 0xf0178b3cef1b6c99, 0xee549d75ee3bbc4c, 0xedcc0573edbd4b15, 0xedb136a4eda8597d, 0xed91f972ed2c8852, 0xec74b85dec6f6df5, 0xec20fc59ebfb9d7d, 0xeb928797eb5da88b, 0xeb24b6c2ea0ad8aa, 0xe9096475e8d3663f, 0xe7697455e76638c4, 0xe75d3b58e74a1d00, 0xe724bd30e6b7c6bc, 0xe612e352e5d4df28, 0xe5a5f33ae50bdf3e, 0xe4f6077de4ed4e54, 0xe4bb963ce4b63a4e, 0xe46ad738e467da38, 0xe4370ec3e393e986, 0xe2f9f496e26b7952], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff97562ffe768a43, 0xfddd98a1fd45b4af, 0xfcffbea1fc5cfb4a, 0xfc2ec503fb994cbc, 0xfb4eb26afa9cdc1c, 0xf9dbfddef92b0876, 0xf861097bf85180f1]]
def HTl7 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffff6bd6822, 0xed2c8852ec6f6df5, 0xe612e352e4bb963c, 0xe467da38ccd4abce, 0xcaef086ac4aa2a7e, 0xc2332481befac71e, 0xbea9985cba4946a1, 0xb42feb3aadf7e701, 0xadd59a99aab029b9, 0xa9fb66fd9c58d860, 0x987b292d8e8ad722, 0x7e2d3f476ee43189, 0x6dd529a56d16f010, 0x6ae5245267f3d880, 0x632c023161f316a9, 0x5ca865e4587d9d4a, 0x4a38c75d43e76183, 0x4110918d3edd5773, 0x3e0b62a63bca4936, 0x38a3899a3349ec68, 0x31b22976314249a1, 0x2aea9c7529f82eef, 0x22b2c7ce21065fdb, 0x1aa5195e1a379bd6, 0x1a1fb2081995a335, 0x11dc81141168b09c, 0x9d7ea57086707b5]]
def NB : ℕ → ℕ
  | 2 => 1
  | 3 => 1
  | 4 => 6
  | 5 => 16
  | 6 => 11
  | 7 => 1
  | _ => 0
def HB : ℕ → ℕ
  | 2 => 0x16c1a682
  | 3 => 0x23546fb
  | 4 => fw [0xdcc20269b963f6a5, 0x8920ec8c61c22f98, 0x33585f0c010b6679]
  | 5 => fw [0xf75dc2e4e9e434af, 0xd69ac20dc646a082, 0xb57abfbda633fc15, 0x969ba7ff85d59e35, 0x7507d8e0652451b2, 0x5442b9b7434a73f4, 0x36c7de8826fa0c28, 0x12d4d0d2000aa317]
  | 6 => fw [0xf85180f1, 0xe26b7952c6b3e93f, 0xadf7e701960104a3, 0x7cb8ef0263bb32aa, 0x4868168b32820eec, 0x19bd5471003b9420]
  | 7 => 0x86707b5
  | _ => 0
def HT (s b : ℕ) : ℕ :=
  match s with
  | 2 => HTl2.getD b 0
  | 3 => HTl3.getD b 0
  | 4 => HTl4.getD b 0
  | 5 => HTl5.getD b 0
  | 6 => HTl6.getD b 0
  | 7 => HTl7.getD b 0
  | _ => 0
def PTl2 : List ℕ := [fw [0x431, 0x3002221300093320, 0x123030005331000, 0x23210000313003b2, 0x130021312000c313]]
def PTl3 : List ℕ := [fw [0x1634001082040108, 0x3310032340001c24, 0x3002c340000b3040, 0x10c32100f2203000, 0x4243005831200002, 0x2400e033200de321, 0x5234300a430300, 0x8e24000963410009, 0x30100de331002333, 0x1001c30200af3320, 0x8b2040056303003, 0xa342001d213008b3, 0x130058303000c213, 0x7b332002630100, 0x62321005421400e2, 0x312002a313003633, 0x1008d20400352310, 0x2332100ac241007, 0x7324011734300482, 0x42000b3100063321, 0xf332003e33100, 0x95321000b332005d, 0x2040094331008431, 0x7432100502040, 0x56324006023200d, 0xd213012633100262, 0x400a6304011f223]]
def PTl4 : List ℕ := [fw [0x28a32500af34000, 0xe935001442150285, 0x3350159243000a32, 0x3017271200402130, 0x18c7140169302014, 0xc350002d24000683, 0x400021a130263354, 0x2603150110a0400, 0x1c25100543400011, 0xa02012d305021e32, 0x3024235301152520, 0x1727410182350023, 0x8325009320502263, 0x54017b3040220354, 0x21e32500fb25100, 0x11a04021335400f0, 0x340004900001d235, 0xe6253003e0000, 0x14c3400200353003, 0x600001d935101f73, 0x5301a83410097312, 0xbb304030f20501, 0x60225002100000b9, 0x221000b62400a274, 0x300f935001dd3310, 0x1100000e9340014, 0x421401ab35001d43, 0x25000b00001c5354], fw [0x2ed350003030100, 0xbf20500003310157, 0xa04006b303007622, 0x501e221501f92430, 0x32735401ba350030, 0x7304018c72400962, 0x5006522501b3204, 0x6b31200eb24100, 0x21a14003120300bd, 0x340012e31202b635, 0x102ed30402fb3150, 0x152130042205019, 0xf325023635001572, 0x401c32310213341, 0x932001c521300, 0x5935200ed25002b6, 0x341038b350021635, 0x9724100743500, 0x63241004f341004, 0x222101ae25000ff3, 0x2100216130030352, 0x2b135100b064202, 0x8135002a93250284, 0x2510014302009a34, 0x20097352014f3050, 0x24c351029a325029, 0x233201a635000e13, 0x24028c3250029301], fw [0xf4314000e25102, 0x1a3500169241018f, 0x3300145323007434, 0x2fa35000903310, 0xc4304017e205004, 0x2202025320200f62, 0x1200f035001b3205, 0x157604028425201, 0x6e340028420101f9, 0x31501da205002624, 0x101d934103db2040, 0x18ca2101d035000a, 0x562302e5205017b3, 0x50001d3500021614, 0x1ba34000ee20400, 0x6835001837100036, 0xa0400bf204006430, 0x5005435001837130, 0xbb332030735000b, 0x9343007c350003d2, 0x20049614007e350, 0x15a20501e931200, 0xc935000c5323025d, 0x350022325200eb23, 0x100c1323016c2500, 0x346325033b350004, 0x232021225200cb3, 0x51023f3510093321], fw [0x230241008f33200, 0x8e335030e350008a, 0x315033730500b632, 0x5009035000c22050, 0x7b335007535302b, 0x3305006835402483, 0x3102e52040057353, 0x14310005535200, 0x543540052325004e, 0x354004d354029030, 0x5004c354004b3350, 0x2b035000c7713030, 0xf20401ed22100143, 0x500403540299205, 0x2310029120501, 0x321202fa3400037, 0x3350034352003332, 0x5022534102152500, 0x2c3540002340002, 0x4332002335201837, 0x20001e35200bb350, 0x21213005b35203, 0x8b34001623400018, 0x353018b603001335, 0x2028030501573210, 0xc354023db21000, 0x835300a2b4300013, 0x350041350017d603], fw [0x133354001431203, 0x81350038f205022d, 0x2500128335012635, 0x40121354011e3350, 0x6251011d35400c, 0xb341000525203162, 0x100cd3410274250, 0x113345019f30300, 0x772140195340025d, 0x3130225351010a35, 0x4010935401053350, 0x23e205006630100f, 0xf3540026251029e2, 0x500f733202ac305, 0x2c6350025435100, 0xa8340026f2230103, 0x204022122400d835, 0x4029e204011d3210, 0xd635400b320500d, 0x2353012230500e02, 0x2400cf3520097302, 0x9333100c835400, 0x87305032d205002d, 0x25000d734101a130, 0x302f1350003f2500, 0x7721000eb221002, 0x301010e30500212, 0x14009e353009c351], fw [0x1, 0xc0353007721500b9, 0x32000f235001bd35, 0x201b935402023510, 0xfb20502d335101b, 0x4335006332500903, 0x21000e2410077253, 0x1a235200ef20301, 0x62350006a24200ed, 0x2400046305009034, 0x22d240009b3500, 0x67201005c253018, 0x1332007224203a42, 0x5002c622302ec350, 0x17e204001222100, 0xe022503db2050047, 0x2530004301035f35, 0x2350003f2510, 0x163354016235400e, 0x7340002d23001553, 0x54003f2030297225, 0x16022400a835000, 0x292530083232000f, 0x3500172b41003f30, 0x1023e33100a33130, 0x2913210142335028, 0xf331013f351005e3, 0x20012e3020107305]]
def PTl5 : List ℕ := [fw [0xe3b40008820501, 0x6eb5000013100159, 0x3650157354005b60, 0x5000f65201ce3500, 0x11c331013c360002, 0x1f00000861, 0x100b73120071b21, 0xb651012c71200, 0x621000103240014d, 0x326012b340015422, 0x7b720001a0000, 0x14b326014a363012, 0x430601d2230022b2, 0x600882520075752, 0xfa0101d735000, 0xcb350000f0000140, 0x3160075721000b00, 0x1d32050137a200, 0x1c306013e316027, 0xaa030236250013d3, 0x650062330013c363, 0x176250013a36200, 0xa171401907130138, 0x3520282350013360, 0x301be35001353610, 0xd16030132336012, 0xf361011910000a92, 0x4000003410129365], fw [0xf251006200000, 0x14226000a2120041, 0x2050137b50005433, 0x8862101b93600, 0x63130231304006, 0x2a30021010301833, 0x650006212003c614, 0x8eb40010922100, 0xc6206017b36501d4, 0xa010179365017736, 0x5005123101763650, 0xad7250158313026, 0x5360003364301743, 0x540173363016e100, 0x47340003c60301, 0x582120170361002d, 0x6420140360007172, 0x1003c60500756040, 0x2210200a420400f, 0xb6210113b0500683, 0x50003c000008b100, 0x16736200a524001, 0x772030020643001f, 0x6140165362016432, 0x5021010401443140, 0x33000001a654008, 0xb605028b70400cc7, 0x25002d000009c242], fw [0x8870501e336002, 0x48100000d3340071, 0x60401b6336007165, 0x4000c30100eb7540, 0x1137210012221001, 0x9312000631201b23, 0x31000c212009a305, 0xcc6050178b5101, 0xae336015d240010a, 0x36001ad363000c20, 0x2006924001a93620, 0xe07540062340004, 0x3350009ab0500eb2, 0x32003936100c2b50, 0x14212010534001, 0xa133600312050055, 0x3520062721020e36, 0x2001736000626530, 0x8d71400d872501d, 0x360028d36000710, 0x152623008b603, 0xd334001ae25000, 0x8ea20005b653018d, 0xa3100da205016d36, 0x198365003ca210, 0x133a0500e8212019, 0x5365019336501b8b, 0x101b8a010042350], fw [0xf4304014b25000, 0x603140231360011c, 0xb3101d8713008d10, 0x1018da2100d33500, 0x8e614008d65201d, 0x736201a471301ba2, 0x501d53650062a50, 0x8b723008d71301, 0x1c101005b100008b, 0x654011f36000c021, 0x2002630100c2a300, 0x1b921601aa34001a, 0x671401cc35401ab3, 0x1400062260088652, 0x18db21008661300, 0x86624001632001c6, 0x3160018312008536, 0x27c34000163620, 0xe6304011370501a, 0x271401b320501e33, 0x5001e02050282360, 0x263330005836200, 0xe37500149a30011c, 0x7510015323001b20, 0x30025341000b2050, 0x1430100fc26100b, 0x721200123030062b, 0x3000ac36001bb361], fw [0xf6305000030100, 0xd73410046326011c, 0xb4101ff33001a671, 0x5005b604008d2150, 0x1d2260016eb40003, 0xca20023a340005bb, 0x20006936000c3653, 0x1d36000c265300, 0xcca300063750012b, 0x3600137b40022e36, 0x20635001b8a510, 0x232040054323028, 0xb70500a0260027c3, 0x60006522301fa362, 0x13320500d860302, 0x3934000ea35100e9, 0x3610096204005033, 0x400b6642018db410, 0x1d921201f2365001, 0xb22100ad643000b6, 0x2004722000c2330, 0xab36001ba20600, 0xa165301bd1010149, 0x10000d4330022634, 0x383120086a020, 0x1e33630246340022, 0x736000ccb3200337, 0x5009a6420017303], fw [0x183231008b70301, 0x1c35101302120144, 0x212008eb30008860, 0x5022d360018c2120, 0x51202015422601b, 0xdb51015f21200713, 0x2100eb6320099360, 0x83200119a4001, 0x5272101d81010096, 0x214015375200e365, 0x400cc604012b3500, 0x15d241005c36000d, 0xe654011533000652, 0x21002db500088a52, 0x1ce340021e35400, 0x66360005e316001a, 0x721000d30401b921, 0x4014675400713500, 0x1213600272603002, 0xc21001e910102073, 0x2000d165300bf312, 0x2536101aa35000, 0x6933401932210214, 0x35400cf65301e9b0, 0x1014960400253010, 0xf613012ca53008, 0x8a03012d340021c2, 0x400cc624020b365], fw [0xd11000119b5000, 0x225000b61010086, 0x714020e212010834, 0x137b2000693400, 0x1b8a4101df205009, 0x935000cc70500ac3, 0x23001821201ce360, 0x26a36001a471400, 0xf72400a933401ea, 0x613000c22300b610, 0x2011c741013a2400, 0x24e205004236001b, 0xe360000b71300563, 0x3006262300b8351, 0x336230020b5200, 0x3c604001fb250248, 0x603023626001a273, 0x2017a72401053600, 0xf636000e3a50006, 0x520301d224000886, 0x300af3600091360, 0x1a0e13021b30601, 0xee31202482040062, 0x35001a410101d8b5, 0x1016c72102117130, 0xa4214000a362017, 0x8101016e2510178a, 0x4100d336001ac312], fw [0x1fe741003122001, 0x6a31200373300000, 0x35101b8b51022421, 0x4009a705010a3400, 0x1a0a42007336100e, 0xa34100e93510146a, 0x400d9334012d330, 0x27c36500eba3201, 0xa0f01012d350003f, 0x71200c1325013765, 0x30264360012c7130, 0x8eb50015f31200e, 0x3350008b6240088a, 0x401dd350026f361, 0x1a01010241a2101, 0x306003c7030086, 0x61500c2b3000c274, 0x18e34001d03400, 0x1f4260024635000a, 0xf350027ab0100e3a, 0x4001ea6150023205, 0x78301011c65300, 0xc3100000fa51003c, 0x71300c630200e826, 0x201196240071a500, 0x3fb5400e063000c, 0x3120119b4000553, 0x6201d7360010a350], fw [0x17316008bb5102, 0x8b305016e70301ea, 0xa020231350000833, 0xce25000133620, 0xf43500033721001, 0x1363000f651008eb, 0x2000e13600162643, 0x225260022635001, 0x37b3000163400009, 0x3630008332000735, 0x4021c206001b2020, 0xa52300062730022, 0xd304000d203008b6, 0x14011e313007c340, 0x532600dd22500, 0x333600b83610075, 0xb52000b10001df25, 0x10152653027c3500, 0xe63500071100000, 0x2362005f32100013, 0x65006c3500000336, 0x32220025436000, 0x2d350000b6050265, 0x3400052215014962, 0x100e220602653500, 0x52210014231200c, 0x2b400137a30002db, 0x20061361001d340], fw [0x18e350006f36000, 0x4432600433620042, 0x365004133601c926, 0x40336003f3540, 0x3e363003d336028, 0xb100003a363015e2, 0x260039336000ba05, 0x222330003733100, 0xe3b3000353360034, 0x3260047350017136, 0x18236000d16050, 0x313610030336002, 0xf31600e0a0201f87, 0x25002c365011f305, 0x1eba04002b36502, 0x23a010010210000b, 0x2010028362002936, 0x2002836300273160, 0x253650024354014, 0x1331000f71400c43, 0x60027fa010248604, 0x20352001f32500, 0xfb51001d363000d, 0x2040189342023935, 0x1b035001a2b010, 0x233260016e65101d, 0x3206005636001053, 0x5000d22040246360], fw [0x24a250000a30100, 0x6b365023a3500006, 0x30101f0362006832, 0x6023936000673650, 0x663630069350006, 0x5365005221601413, 0x21008535000a5260, 0x248a04004736000, 0xf872401153600049, 0x340005f36500af30, 0x400b836001a86530, 0x4a240013f206008, 0xf361005c361001d3, 0x50005a3650059365, 0x58336000b70400, 0x5733200563620055, 0x36500ce2300071b5, 0xc036201d4b030, 0x2263600053365005, 0x23650051365010c2, 0x601413600146a05, 0x24860500ce26000, 0xfbb420081303004f, 0x365010d250004d33, 0x6004c363004b3650, 0x1d03500099304004, 0xa365000226000d73, 0x1000f1010023206], fw [0x66350009632600, 0x953620137a4000fd, 0x2050062a40009331, 0x60092365027fb010, 0x91326002e301008, 0xf363003021001a92, 0x6000d160401aa360, 0xfb723025723101, 0x6ea50017f2030119, 0xb3000fbb54006021, 0x2001c303001b3010, 0x28b70300ccb30006, 0x3b50008236200813, 0x260080321007f365, 0x7e36501d225000, 0x7c36501627500088, 0x2030019301007936, 0x501b036000783630, 0x183010015330007, 0x5352006274001153, 0x5000663400074362, 0x1182600062b5000, 0x87205012d3600072, 0x3650020623013a26, 0x16ea51000d2050, 0x160203008b713007, 0x316006f316023b2, 0x61006e363006d321], fw [0xca36500c936501, 0x38b52006030100a5, 0x25001ba20400c536, 0x500bf212024e2060, 0xb72140271a5301a, 0x100008b72500be3, 0x65005930100a9340, 0xbb33600ba36201, 0x9e36000fbb4100b9, 0x3650196360005221, 0x401bb36001153400, 0x1ac3620025351003, 0xc10000b4363000b6, 0x100b236500b1365, 0xb036300af32600, 0xae354025435000ad, 0x3250015230022430, 0x600a831600463010, 0xa5365000b705008, 0x9210019f20500a43, 0x6200fbb5100a3316, 0x8b705004a26000, 0x33b0500a0362009f, 0x316003b3010146a0, 0x3003e21001a0e010, 0x9c36501c6360006, 0x93300099336000f6, 0x1401ff3400036301], fw [0x62b40009ab0202, 0x3a360002c243015c, 0x3620000361025434, 0xf136501d32040, 0x8c301000a312008, 0x331200cd306008b6, 0x40153a04000c312, 0xd20600ec36300, 0x8820400ea36301fa, 0x260008330100e636, 0x50004100005f3500, 0x8661400ac340005, 0xba2000e136100e03, 0x54008d6130070360, 0x176260003c71500, 0xdc365018b36000db, 0x326000d34200c235, 0xc832000ed2050, 0x164604000d262008, 0xea30018e36000a16, 0x1200d2365021c205, 0x20636000d036500, 0x8261002d750013b, 0x352001122000ff36, 0xc210002252500, 0xce24000d7351028, 0x2340000124101c13, 0x51001735000cb365], fw [0x1c236100f526000, 0x8ea5000c273001be, 0x30400b73010248a2, 0x1005b70401fe1000, 0x5e301010d32600a, 0x171300b9301003f7, 0x540033305010a363, 0x4b221001636001, 0x83650073360024e, 0x20400aa301001921, 0x200e6360004a2410, 0xb6040062750007, 0x1704014b26000fc3, 0x3001033650268205, 0x14b240011034100, 0x6d220008da150280, 0xb0100a1615006372, 0x100ff361003c6010, 0x3c70500fb354024, 0x861400fa31300062, 0x2301bdb010020721, 0x71750003426000, 0xf736200dd3130280, 0xa01006335000f636, 0x100f53610137a500, 0xf436500f3313003, 0xd262022d35000207, 0x52004a250001f725], fw [0x12836501, 0x27365022f603000b, 0x703005b60300a171, 0x500c360501d73040, 0x122365013a250012, 0x36500c136200502, 0x400006314011d363, 0x71703008671300, 0x5f243011a35400f4, 0x36001183260190b5, 0x4000b60300881000, 0x3fa3100e934100c, 0x301010d26000b65, 0x28bb0500ad721]]
def PTl6 : List ℕ := [fw [0x3631002560500, 0x2653001e7150011, 0x76200256040007b0, 0x5001e10200216060, 0x107540020704000, 0x2b50002e360000f7, 0x230024b520033605, 0x2a10000f76200, 0x2420500246030034, 0x6040000100001110, 0x165100020000, 0x27b21002e730001, 0xa101001570300006, 0x4200126500031340, 0x7305000a70400, 0x136030024606000e, 0x726000b360000d76, 0x5000c7260015a600, 0xc623001e505002, 0x5b620001000001ef, 0x40023713001f640, 0x1f365000000000, 0x1ef320023b620022, 0xf02000b726001160, 0x3002a60400171010, 0xa7650002a40000, 0xb50000770300131, 0x1ca200029750], fw [0x15a40002b10000, 0x102001da200007, 0x3600003e10000a62, 0x400137050003e510, 0x26b600006350000, 0xf1000005750001d7, 0x400022e03001fa60, 0x34a600031b5000, 0x271000003e520004, 0xe310003f32001ee4, 0x2003310000045030, 0x66030004f30001, 0xe40400053500022e, 0x1000b7600015765, 0x9623001376000, 0x1ef020008a50001e, 0x7120003e21001db4, 0x761400277030, 0x4e430005624001, 0xe40200035020024a, 0x4001bb40001ef52, 0x1cb30001476500, 0xc703000f7030026, 0xa300008b30001f10, 0x1e400001ee120, 0x137620032100000, 0x3e530003e420003e, 0x32000e704000cb50], fw [0x1c765001db2000, 0x41050030b600033, 0x6040004f42002eb4, 0x2e750001b7650, 0x221010020100001, 0x16050001b10002b6, 0x21001b100000f604, 0x4e50000410100, 0x29340002a6130026, 0xa60001a754001ee5, 0x2001db60001e4010, 0x3e43002e100000, 0x4f430005b6000031, 0x500273210016b40, 0x9b600003f4000, 0x1976500097030018, 0x7600024206000760, 0x4001f60300031010, 0x4f530016a40000, 0x7760001cb600004e, 0x120004e510003f42, 0x6750002250400, 0x2536200177540022, 0xf030016660000010, 0x50022f210032f050, 0x233620015a50000, 0x3f5200167610016a, 0x300004e530002a60], fw [0x24605000340300, 0xab60001ee03000a, 0x2040006b600001b2, 0xc3600016a500, 0x2ba500004504000, 0x4e30000fa6000001, 0x300057040003103, 0xbb600002b1000, 0x207060001b400024, 0x2030031730003176, 0x1f76500005000, 0x56040023604003, 0x1b600022e310032f, 0x30005a50002e330, 0x25603002240300, 0xab620008a200002, 0xa500024b62001ef5, 0x3002935000297600, 0x16b600000104002, 0x6a2000276030004f, 0x320022f010015100, 0x22401002910000, 0x32e050022f410015, 0x6210004f10000450, 0x1e5000003f200, 0x1ef130009a41001, 0xca50001eb01001e6, 0x120013614001d765], fw [0x25b60001bb6000, 0xaa04000f605000b, 0x7210016b30002770, 0x5001330500225000, 0x336030009b50000, 0x7b26001e713000e6, 0x40006b620005b65, 0x5b50003010000, 0x32e020004b540007, 0x6030005760000450, 0x1001ca3000045020, 0x216030027706002, 0xa60600217260008b, 0x2000216210004400, 0x2ba60000ab5200, 0x1370400313620011, 0x70500041030022e4, 0x1000c1000003b540, 0x2b160024100000, 0x3501000536000035, 0x26a400029730, 0x3e31000e70300, 0x710000277040004, 0x404000f603002072, 0x6000a10000101050, 0x31020001603000, 0x1b60001cb200001b, 0x620025a050007a60], fw [0xfb62002060600, 0x121030028754000a, 0x6030001360000a60, 0x40001362001cb400, 0x5100000ab61001, 0x102000170300206, 0x3000aa600009b52, 0xeb260022e0200, 0x2060500063600027, 0x721000db650003f5, 0x3000cb2600016230, 0x17600004f40000, 0xb3500009b62002e3, 0x500012104000a723, 0x26765002576200, 0x2eb30000bb260024, 0x2040032f04000db4, 0xab6500101030, 0x216050004f31002, 0x4765003133000313, 0x6000231000023762, 0x1bb500004f5000, 0xe1000007b600002, 0xb300006b500022f4, 0x2000c760000f7250, 0x4712000c724000, 0x9b650003f210008b, 0x650032e040008a60], fw [0x3f410001a5000, 0x9365000e7060034, 0xa5000247040024a0, 0x500083650003f100, 0xcb400003f43000, 0xdb50000ab5000336, 0x60023a60002b604, 0x1b50000b70400, 0x13b05002e7650015, 0xb65000b6030016b5, 0x29360002d7650, 0x73260029b50000, 0x63620025a6000053, 0x65000b7500004354, 0xf704002a60500, 0x32f020014b650004, 0xf520002a30002c76, 0x5001ca400033a050, 0x1fa50000db30001, 0x3b620004f02001e1, 0x2b765001f240, 0x3354002a60300, 0x23160011b620006, 0xa60002a721002972, 0x60010b540003f500, 0xd7210006760000, 0xab51001b703000aa, 0x50001bb620026b30], fw [0x4e52001035400, 0x1ab540008a400003, 0x4000016b20000f36, 0x200332050003f300, 0x116210004102000, 0x2b400016a6000156, 0x3000e6060031762, 0x19b65003076500, 0x3f540003e500029, 0x330000e326000d36, 0x50004e54000c3260, 0x91000034100000, 0x310000116040017b, 0x54000f713001ef05, 0x31b30000b70300, 0x251000002a20001b, 0x1020004f410016b6, 0x1000b3260004e400, 0x6703001db30000, 0xa365001170300311, 0x21100001da50, 0x3e54000c60300, 0x77040017103000e, 0x7130004f120002b2, 0x23603001bb520, 0x1ca60000cb60000, 0x1010005703002e7, 0x4000317500003503], fw [0x2660002060400, 0x572100017240032, 0xe0300056030004e0, 0x20030b50000e7250, 0x6100000bb50001, 0x37030001100001ef, 0x430001a40002eb50, 0x313500005a6000, 0x9a600026b20001e, 0xf0300246040011a6, 0x9b400026a500, 0xda40000b100002, 0x4a0600153650004e, 0x32002b6030004403, 0x1b713001d34000, 0x32f530021703001e, 0xe05002e760000d10, 0x2b60001cb500, 0x143650003e20001, 0x7a20000440200346, 0x300133620022100, 0x3402001db6500, 0x1cb65001b723001d, 0xa4000113620031b4, 0x770500325000, 0x216040025205001, 0xbb65002a7240013b, 0x600011b600004f54], fw [0x1c3650003f3100, 0x29b60001da30001e, 0xf12001b365000772, 0x600133600004f510, 0x26b400006762000, 0x57650026b50002e3, 0x4000047540024a03, 0x8b50000410000, 0x1a3540016a200020, 0x7030023605000672, 0x10029b3000297400, 0x162600009603000, 0xe6050004e42002a1, 0x1fa400019365, 0x207130003f5100, 0x1b62300037540004, 0x4050002716001ef1, 0x5001db500030b300, 0x30b400023704001, 0xda60002eb600008a, 0x30000e7230012101, 0x17354000a70300, 0x3e400001a600000, 0x6500006704001f71, 0x30022f040003e300, 0xe6030001762000, 0x2100001010100317, 0x4000163610002260], fw [0x1ee04001b7210022, 0xe0400097650008b6, 0x29b400012b500, 0x87650010730000, 0xdb600008b40001ee, 0x20004a31001d365]]
def PTl7 : List ℕ := [fw [0xf310000f5100007, 0x540000e400000e30, 0x4050000e2000, 0x40200004000000, 0xf300000f540000e5, 0x1000000e540, 0x5030000f41000, 0xf100000f4300003, 0x540000f500000f53, 0xf210000b5400, 0x50100005000000, 0xe310000102000040, 0x3000040400001030, 0x5040000f20000, 0x4010000e4300001, 0x50000f400000101, 0xf420000f5200, 0xe100000e510000, 0xe520000f320000e2, 0x100005020000e530, 0xe420000e32000, 0x631000000000005, 0x50000e410000104]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 2 => PTl2.getD b 0
  | 3 => PTl3.getD b 0
  | 4 => PTl4.getD b 0
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | 7 => PTl7.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 975 (Sgen 975 8 xsT PT) NN (idxGen NB HB HT) id poolT s
theorem z_0 : span (Z 0) 0 0 = true := rfl
theorem z_1 : span (Z 1) 0 0 = true := rfl
set_option maxRecDepth 1000000 in
theorem h_2_0_10 : span (Z 2) 10 0 = true := by decide +kernel
theorem z_2 : span (Z 2) 10 0 = true := h_2_0_10
set_option maxRecDepth 1000000 in
theorem h_3_0_12 : span (Z 3) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_12_12 : span (Z 3) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_24_12 : span (Z 3) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_36_12 : span (Z 3) 12 36 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_48_12 : span (Z 3) 12 48 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_60_2 : span (Z 3) 2 60 = true := by decide +kernel
theorem j_3_0_24 : span (Z 3) 24 0 = true := @span_join (Z 3) 12 0 12 h_3_0_12 h_3_12_12
theorem j_3_24_24 : span (Z 3) 24 24 = true := @span_join (Z 3) 12 24 12 h_3_24_12 h_3_36_12
theorem j_3_48_14 : span (Z 3) 14 48 = true := @span_join (Z 3) 12 48 2 h_3_48_12 h_3_60_2
theorem j_3_0_48 : span (Z 3) 48 0 = true := @span_join (Z 3) 24 0 24 j_3_0_24 j_3_24_24
theorem j_3_0_62 : span (Z 3) 62 0 = true := @span_join (Z 3) 48 0 14 j_3_0_48 j_3_48_14
theorem z_3 : span (Z 3) 62 0 = true := j_3_0_62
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
theorem h_4_72_12 : span (Z 4) 12 72 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_84_12 : span (Z 4) 12 84 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_96_12 : span (Z 4) 12 96 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_108_12 : span (Z 4) 12 108 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_120_12 : span (Z 4) 12 120 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_132_12 : span (Z 4) 12 132 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_144_12 : span (Z 4) 12 144 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_156_12 : span (Z 4) 12 156 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_168_12 : span (Z 4) 12 168 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_180_12 : span (Z 4) 12 180 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_192_12 : span (Z 4) 12 192 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_204_12 : span (Z 4) 12 204 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_216_12 : span (Z 4) 12 216 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_228_12 : span (Z 4) 12 228 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_240_12 : span (Z 4) 12 240 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_252_12 : span (Z 4) 12 252 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_264_12 : span (Z 4) 12 264 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_276_12 : span (Z 4) 12 276 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_288_12 : span (Z 4) 12 288 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_300_12 : span (Z 4) 12 300 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_312_12 : span (Z 4) 12 312 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_324_12 : span (Z 4) 12 324 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_336_12 : span (Z 4) 12 336 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_348_12 : span (Z 4) 12 348 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_360_12 : span (Z 4) 12 360 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_372_10 : span (Z 4) 10 372 = true := by decide +kernel
theorem j_4_0_24 : span (Z 4) 24 0 = true := @span_join (Z 4) 12 0 12 h_4_0_12 h_4_12_12
theorem j_4_24_24 : span (Z 4) 24 24 = true := @span_join (Z 4) 12 24 12 h_4_24_12 h_4_36_12
theorem j_4_48_24 : span (Z 4) 24 48 = true := @span_join (Z 4) 12 48 12 h_4_48_12 h_4_60_12
theorem j_4_72_24 : span (Z 4) 24 72 = true := @span_join (Z 4) 12 72 12 h_4_72_12 h_4_84_12
theorem j_4_96_24 : span (Z 4) 24 96 = true := @span_join (Z 4) 12 96 12 h_4_96_12 h_4_108_12
theorem j_4_120_24 : span (Z 4) 24 120 = true := @span_join (Z 4) 12 120 12 h_4_120_12 h_4_132_12
theorem j_4_144_24 : span (Z 4) 24 144 = true := @span_join (Z 4) 12 144 12 h_4_144_12 h_4_156_12
theorem j_4_168_24 : span (Z 4) 24 168 = true := @span_join (Z 4) 12 168 12 h_4_168_12 h_4_180_12
theorem j_4_192_24 : span (Z 4) 24 192 = true := @span_join (Z 4) 12 192 12 h_4_192_12 h_4_204_12
theorem j_4_216_24 : span (Z 4) 24 216 = true := @span_join (Z 4) 12 216 12 h_4_216_12 h_4_228_12
theorem j_4_240_24 : span (Z 4) 24 240 = true := @span_join (Z 4) 12 240 12 h_4_240_12 h_4_252_12
theorem j_4_264_24 : span (Z 4) 24 264 = true := @span_join (Z 4) 12 264 12 h_4_264_12 h_4_276_12
theorem j_4_288_24 : span (Z 4) 24 288 = true := @span_join (Z 4) 12 288 12 h_4_288_12 h_4_300_12
theorem j_4_312_24 : span (Z 4) 24 312 = true := @span_join (Z 4) 12 312 12 h_4_312_12 h_4_324_12
theorem j_4_336_24 : span (Z 4) 24 336 = true := @span_join (Z 4) 12 336 12 h_4_336_12 h_4_348_12
theorem j_4_360_22 : span (Z 4) 22 360 = true := @span_join (Z 4) 12 360 10 h_4_360_12 h_4_372_10
theorem j_4_0_48 : span (Z 4) 48 0 = true := @span_join (Z 4) 24 0 24 j_4_0_24 j_4_24_24
theorem j_4_48_48 : span (Z 4) 48 48 = true := @span_join (Z 4) 24 48 24 j_4_48_24 j_4_72_24
theorem j_4_96_48 : span (Z 4) 48 96 = true := @span_join (Z 4) 24 96 24 j_4_96_24 j_4_120_24
theorem j_4_144_48 : span (Z 4) 48 144 = true := @span_join (Z 4) 24 144 24 j_4_144_24 j_4_168_24
theorem j_4_192_48 : span (Z 4) 48 192 = true := @span_join (Z 4) 24 192 24 j_4_192_24 j_4_216_24
theorem j_4_240_48 : span (Z 4) 48 240 = true := @span_join (Z 4) 24 240 24 j_4_240_24 j_4_264_24
theorem j_4_288_48 : span (Z 4) 48 288 = true := @span_join (Z 4) 24 288 24 j_4_288_24 j_4_312_24
theorem j_4_336_46 : span (Z 4) 46 336 = true := @span_join (Z 4) 24 336 22 j_4_336_24 j_4_360_22
theorem j_4_0_96 : span (Z 4) 96 0 = true := @span_join (Z 4) 48 0 48 j_4_0_48 j_4_48_48
theorem j_4_96_96 : span (Z 4) 96 96 = true := @span_join (Z 4) 48 96 48 j_4_96_48 j_4_144_48
theorem j_4_192_96 : span (Z 4) 96 192 = true := @span_join (Z 4) 48 192 48 j_4_192_48 j_4_240_48
theorem j_4_288_94 : span (Z 4) 94 288 = true := @span_join (Z 4) 48 288 46 j_4_288_48 j_4_336_46
theorem j_4_0_192 : span (Z 4) 192 0 = true := @span_join (Z 4) 96 0 96 j_4_0_96 j_4_96_96
theorem j_4_192_190 : span (Z 4) 190 192 = true := @span_join (Z 4) 96 192 94 j_4_192_96 j_4_288_94
theorem j_4_0_382 : span (Z 4) 382 0 = true := @span_join (Z 4) 192 0 190 j_4_0_192 j_4_192_190
theorem z_4 : span (Z 4) 382 0 = true := j_4_0_382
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
theorem h_5_420_12 : span (Z 5) 12 420 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_432_12 : span (Z 5) 12 432 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_444_12 : span (Z 5) 12 444 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_456_12 : span (Z 5) 12 456 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_468_12 : span (Z 5) 12 468 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_480_12 : span (Z 5) 12 480 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_492_12 : span (Z 5) 12 492 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_504_12 : span (Z 5) 12 504 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_516_12 : span (Z 5) 12 516 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_528_12 : span (Z 5) 12 528 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_540_12 : span (Z 5) 12 540 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_552_12 : span (Z 5) 12 552 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_564_12 : span (Z 5) 12 564 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_576_12 : span (Z 5) 12 576 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_588_12 : span (Z 5) 12 588 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_600_12 : span (Z 5) 12 600 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_612_12 : span (Z 5) 12 612 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_624_12 : span (Z 5) 12 624 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_636_12 : span (Z 5) 12 636 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_648_12 : span (Z 5) 12 648 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_660_12 : span (Z 5) 12 660 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_672_12 : span (Z 5) 12 672 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_684_12 : span (Z 5) 12 684 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_696_12 : span (Z 5) 12 696 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_708_12 : span (Z 5) 12 708 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_720_12 : span (Z 5) 12 720 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_732_12 : span (Z 5) 12 732 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_744_12 : span (Z 5) 12 744 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_756_12 : span (Z 5) 12 756 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_768_12 : span (Z 5) 12 768 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_780_12 : span (Z 5) 12 780 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_792_12 : span (Z 5) 12 792 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_804_12 : span (Z 5) 12 804 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_816_12 : span (Z 5) 12 816 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_828_12 : span (Z 5) 12 828 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_840_12 : span (Z 5) 12 840 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_852_12 : span (Z 5) 12 852 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_864_12 : span (Z 5) 12 864 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_876_12 : span (Z 5) 12 876 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_888_12 : span (Z 5) 12 888 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_900_12 : span (Z 5) 12 900 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_912_12 : span (Z 5) 12 912 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_924_12 : span (Z 5) 12 924 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_936_12 : span (Z 5) 12 936 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_948_12 : span (Z 5) 12 948 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_960_12 : span (Z 5) 12 960 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_972_12 : span (Z 5) 12 972 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_984_7 : span (Z 5) 7 984 = true := by decide +kernel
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
theorem j_5_408_24 : span (Z 5) 24 408 = true := @span_join (Z 5) 12 408 12 h_5_408_12 h_5_420_12
theorem j_5_432_24 : span (Z 5) 24 432 = true := @span_join (Z 5) 12 432 12 h_5_432_12 h_5_444_12
theorem j_5_456_24 : span (Z 5) 24 456 = true := @span_join (Z 5) 12 456 12 h_5_456_12 h_5_468_12
theorem j_5_480_24 : span (Z 5) 24 480 = true := @span_join (Z 5) 12 480 12 h_5_480_12 h_5_492_12
theorem j_5_504_24 : span (Z 5) 24 504 = true := @span_join (Z 5) 12 504 12 h_5_504_12 h_5_516_12
theorem j_5_528_24 : span (Z 5) 24 528 = true := @span_join (Z 5) 12 528 12 h_5_528_12 h_5_540_12
theorem j_5_552_24 : span (Z 5) 24 552 = true := @span_join (Z 5) 12 552 12 h_5_552_12 h_5_564_12
theorem j_5_576_24 : span (Z 5) 24 576 = true := @span_join (Z 5) 12 576 12 h_5_576_12 h_5_588_12
theorem j_5_600_24 : span (Z 5) 24 600 = true := @span_join (Z 5) 12 600 12 h_5_600_12 h_5_612_12
theorem j_5_624_24 : span (Z 5) 24 624 = true := @span_join (Z 5) 12 624 12 h_5_624_12 h_5_636_12
theorem j_5_648_24 : span (Z 5) 24 648 = true := @span_join (Z 5) 12 648 12 h_5_648_12 h_5_660_12
theorem j_5_672_24 : span (Z 5) 24 672 = true := @span_join (Z 5) 12 672 12 h_5_672_12 h_5_684_12
theorem j_5_696_24 : span (Z 5) 24 696 = true := @span_join (Z 5) 12 696 12 h_5_696_12 h_5_708_12
theorem j_5_720_24 : span (Z 5) 24 720 = true := @span_join (Z 5) 12 720 12 h_5_720_12 h_5_732_12
theorem j_5_744_24 : span (Z 5) 24 744 = true := @span_join (Z 5) 12 744 12 h_5_744_12 h_5_756_12
theorem j_5_768_24 : span (Z 5) 24 768 = true := @span_join (Z 5) 12 768 12 h_5_768_12 h_5_780_12
theorem j_5_792_24 : span (Z 5) 24 792 = true := @span_join (Z 5) 12 792 12 h_5_792_12 h_5_804_12
theorem j_5_816_24 : span (Z 5) 24 816 = true := @span_join (Z 5) 12 816 12 h_5_816_12 h_5_828_12
theorem j_5_840_24 : span (Z 5) 24 840 = true := @span_join (Z 5) 12 840 12 h_5_840_12 h_5_852_12
theorem j_5_864_24 : span (Z 5) 24 864 = true := @span_join (Z 5) 12 864 12 h_5_864_12 h_5_876_12
theorem j_5_888_24 : span (Z 5) 24 888 = true := @span_join (Z 5) 12 888 12 h_5_888_12 h_5_900_12
theorem j_5_912_24 : span (Z 5) 24 912 = true := @span_join (Z 5) 12 912 12 h_5_912_12 h_5_924_12
theorem j_5_936_24 : span (Z 5) 24 936 = true := @span_join (Z 5) 12 936 12 h_5_936_12 h_5_948_12
theorem j_5_960_24 : span (Z 5) 24 960 = true := @span_join (Z 5) 12 960 12 h_5_960_12 h_5_972_12
theorem j_5_0_48 : span (Z 5) 48 0 = true := @span_join (Z 5) 24 0 24 j_5_0_24 j_5_24_24
theorem j_5_48_48 : span (Z 5) 48 48 = true := @span_join (Z 5) 24 48 24 j_5_48_24 j_5_72_24
theorem j_5_96_48 : span (Z 5) 48 96 = true := @span_join (Z 5) 24 96 24 j_5_96_24 j_5_120_24
theorem j_5_144_48 : span (Z 5) 48 144 = true := @span_join (Z 5) 24 144 24 j_5_144_24 j_5_168_24
theorem j_5_192_48 : span (Z 5) 48 192 = true := @span_join (Z 5) 24 192 24 j_5_192_24 j_5_216_24
theorem j_5_240_48 : span (Z 5) 48 240 = true := @span_join (Z 5) 24 240 24 j_5_240_24 j_5_264_24
theorem j_5_288_48 : span (Z 5) 48 288 = true := @span_join (Z 5) 24 288 24 j_5_288_24 j_5_312_24
theorem j_5_336_48 : span (Z 5) 48 336 = true := @span_join (Z 5) 24 336 24 j_5_336_24 j_5_360_24
theorem j_5_384_48 : span (Z 5) 48 384 = true := @span_join (Z 5) 24 384 24 j_5_384_24 j_5_408_24
theorem j_5_432_48 : span (Z 5) 48 432 = true := @span_join (Z 5) 24 432 24 j_5_432_24 j_5_456_24
theorem j_5_480_48 : span (Z 5) 48 480 = true := @span_join (Z 5) 24 480 24 j_5_480_24 j_5_504_24
theorem j_5_528_48 : span (Z 5) 48 528 = true := @span_join (Z 5) 24 528 24 j_5_528_24 j_5_552_24
theorem j_5_576_48 : span (Z 5) 48 576 = true := @span_join (Z 5) 24 576 24 j_5_576_24 j_5_600_24
theorem j_5_624_48 : span (Z 5) 48 624 = true := @span_join (Z 5) 24 624 24 j_5_624_24 j_5_648_24
theorem j_5_672_48 : span (Z 5) 48 672 = true := @span_join (Z 5) 24 672 24 j_5_672_24 j_5_696_24
theorem j_5_720_48 : span (Z 5) 48 720 = true := @span_join (Z 5) 24 720 24 j_5_720_24 j_5_744_24
theorem j_5_768_48 : span (Z 5) 48 768 = true := @span_join (Z 5) 24 768 24 j_5_768_24 j_5_792_24
theorem j_5_816_48 : span (Z 5) 48 816 = true := @span_join (Z 5) 24 816 24 j_5_816_24 j_5_840_24
theorem j_5_864_48 : span (Z 5) 48 864 = true := @span_join (Z 5) 24 864 24 j_5_864_24 j_5_888_24
theorem j_5_912_48 : span (Z 5) 48 912 = true := @span_join (Z 5) 24 912 24 j_5_912_24 j_5_936_24
theorem j_5_960_31 : span (Z 5) 31 960 = true := @span_join (Z 5) 24 960 7 j_5_960_24 h_5_984_7
theorem j_5_0_96 : span (Z 5) 96 0 = true := @span_join (Z 5) 48 0 48 j_5_0_48 j_5_48_48
theorem j_5_96_96 : span (Z 5) 96 96 = true := @span_join (Z 5) 48 96 48 j_5_96_48 j_5_144_48
theorem j_5_192_96 : span (Z 5) 96 192 = true := @span_join (Z 5) 48 192 48 j_5_192_48 j_5_240_48
theorem j_5_288_96 : span (Z 5) 96 288 = true := @span_join (Z 5) 48 288 48 j_5_288_48 j_5_336_48
theorem j_5_384_96 : span (Z 5) 96 384 = true := @span_join (Z 5) 48 384 48 j_5_384_48 j_5_432_48
theorem j_5_480_96 : span (Z 5) 96 480 = true := @span_join (Z 5) 48 480 48 j_5_480_48 j_5_528_48
theorem j_5_576_96 : span (Z 5) 96 576 = true := @span_join (Z 5) 48 576 48 j_5_576_48 j_5_624_48
theorem j_5_672_96 : span (Z 5) 96 672 = true := @span_join (Z 5) 48 672 48 j_5_672_48 j_5_720_48
theorem j_5_768_96 : span (Z 5) 96 768 = true := @span_join (Z 5) 48 768 48 j_5_768_48 j_5_816_48
theorem j_5_864_96 : span (Z 5) 96 864 = true := @span_join (Z 5) 48 864 48 j_5_864_48 j_5_912_48
theorem j_5_0_192 : span (Z 5) 192 0 = true := @span_join (Z 5) 96 0 96 j_5_0_96 j_5_96_96
theorem j_5_192_192 : span (Z 5) 192 192 = true := @span_join (Z 5) 96 192 96 j_5_192_96 j_5_288_96
theorem j_5_384_192 : span (Z 5) 192 384 = true := @span_join (Z 5) 96 384 96 j_5_384_96 j_5_480_96
theorem j_5_576_192 : span (Z 5) 192 576 = true := @span_join (Z 5) 96 576 96 j_5_576_96 j_5_672_96
theorem j_5_768_192 : span (Z 5) 192 768 = true := @span_join (Z 5) 96 768 96 j_5_768_96 j_5_864_96
theorem j_5_0_384 : span (Z 5) 384 0 = true := @span_join (Z 5) 192 0 192 j_5_0_192 j_5_192_192
theorem j_5_384_384 : span (Z 5) 384 384 = true := @span_join (Z 5) 192 384 192 j_5_384_192 j_5_576_192
theorem j_5_768_223 : span (Z 5) 223 768 = true := @span_join (Z 5) 192 768 31 j_5_768_192 j_5_960_31
theorem j_5_0_768 : span (Z 5) 768 0 = true := @span_join (Z 5) 384 0 384 j_5_0_384 j_5_384_384
theorem j_5_0_991 : span (Z 5) 991 0 = true := @span_join (Z 5) 768 0 223 j_5_0_768 j_5_768_223
theorem z_5 : span (Z 5) 991 0 = true := j_5_0_991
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
theorem h_6_648_6 : span (Z 6) 6 648 = true := by decide +kernel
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
theorem j_6_624_30 : span (Z 6) 30 624 = true := @span_join (Z 6) 24 624 6 j_6_624_24 h_6_648_6
theorem j_6_0_96 : span (Z 6) 96 0 = true := @span_join (Z 6) 48 0 48 j_6_0_48 j_6_48_48
theorem j_6_96_96 : span (Z 6) 96 96 = true := @span_join (Z 6) 48 96 48 j_6_96_48 j_6_144_48
theorem j_6_192_96 : span (Z 6) 96 192 = true := @span_join (Z 6) 48 192 48 j_6_192_48 j_6_240_48
theorem j_6_288_96 : span (Z 6) 96 288 = true := @span_join (Z 6) 48 288 48 j_6_288_48 j_6_336_48
theorem j_6_384_96 : span (Z 6) 96 384 = true := @span_join (Z 6) 48 384 48 j_6_384_48 j_6_432_48
theorem j_6_480_96 : span (Z 6) 96 480 = true := @span_join (Z 6) 48 480 48 j_6_480_48 j_6_528_48
theorem j_6_576_78 : span (Z 6) 78 576 = true := @span_join (Z 6) 48 576 30 j_6_576_48 j_6_624_30
theorem j_6_0_192 : span (Z 6) 192 0 = true := @span_join (Z 6) 96 0 96 j_6_0_96 j_6_96_96
theorem j_6_192_192 : span (Z 6) 192 192 = true := @span_join (Z 6) 96 192 96 j_6_192_96 j_6_288_96
theorem j_6_384_192 : span (Z 6) 192 384 = true := @span_join (Z 6) 96 384 96 j_6_384_96 j_6_480_96
theorem j_6_0_384 : span (Z 6) 384 0 = true := @span_join (Z 6) 192 0 192 j_6_0_192 j_6_192_192
theorem j_6_384_270 : span (Z 6) 270 384 = true := @span_join (Z 6) 192 384 78 j_6_384_192 j_6_576_78
theorem j_6_0_654 : span (Z 6) 654 0 = true := @span_join (Z 6) 384 0 270 j_6_0_384 j_6_384_270
theorem z_6 : span (Z 6) 654 0 = true := j_6_0_654
set_option maxRecDepth 1000000 in
theorem h_7_0_12 : span (Z 7) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_12_12 : span (Z 7) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_24_12 : span (Z 7) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_36_12 : span (Z 7) 12 36 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_48_5 : span (Z 7) 5 48 = true := by decide +kernel
theorem j_7_0_24 : span (Z 7) 24 0 = true := @span_join (Z 7) 12 0 12 h_7_0_12 h_7_12_12
theorem j_7_24_24 : span (Z 7) 24 24 = true := @span_join (Z 7) 12 24 12 h_7_24_12 h_7_36_12
theorem j_7_0_48 : span (Z 7) 48 0 = true := @span_join (Z 7) 24 0 24 j_7_0_24 j_7_24_24
theorem j_7_0_53 : span (Z 7) 53 0 = true := @span_join (Z 7) 48 0 5 j_7_0_48 h_7_48_5
theorem z_7 : span (Z 7) 53 0 = true := j_7_0_53
set_option maxRecDepth 1000000 in
theorem h_8_0_1 : span (Z 8) 1 0 = true := by decide +kernel
theorem z_8 : span (Z 8) 1 0 = true := h_8_0_1

set_option maxRecDepth 1000000 in
theorem lower : ∀ t : ℕ, HasCircuitSize 6 fT t → 9 ≤ t := by
  refine prove_base 6 975 8 fT rowsT xsT poolT NN NB HB HT PT
    ⟨fun i => (0 : ℕ).testBit i.val, fun i => (5 : ℕ).testBit i.val, by decide +kernel⟩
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
    )

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 11]⟩], 14⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215835218375272608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_78633__k9

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_78633__k9 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215835218375272608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215835218375272608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_78633__k9.upper, PEqualNP.Outside.V_meta_78633__k9.lower⟩
