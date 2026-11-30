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
namespace PEqualNP.Outside.V_meta_78171__k9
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

def StGen (k : Nat) (xs : List Nat) (PT : Nat → Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => xs
  | d + 1, s, j =>
    let e := fld (PT s) 28 j
    mv (mask k) (e % 4096) (StGen k xs PT d (s + 1) (e / 4096))

def Sgen (k cap : Nat) (xs : List Nat) (PT : Nat → Nat) (s j : Nat) : List Nat :=
  StGen k xs PT (cap - s) s j

def idxGen (NN HT : Nat → Nat) (s : Nat) (zs : List Nat) : Nat :=
  bsr (HT s) 32 (hk zs) 16 0 (NN s)

theorem prove_base (n k cap : ℕ) (f : BFn n) (rows xs pool : List ℕ)
    (NN HT PT : ℕ → ℕ)
    (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y')
    (hlen : rows.length = k + k)
    (hxs : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)).map (fun a => encL a rows) = xs)
    (hgoal : encL f rows = goal k)
    (hprop : ∀ zs ∈ xs.sublists, zs ≠ xs → (cov k zs &&& lo k) ≠ lo k)
    (hNcap : 0 < NN cap)
    (hchk : ∀ s ≤ cap, ∀ i < NN s,
      bar k (Sgen k cap xs PT) NN (idxGen NN HT) id pool s i = true) :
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
def fT : BFn 6 := fun x => (18369900232523557544 : ℕ).testBit (tableIndex x)
def rowsT : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 3, 5, 7, 9, 11, 13, 15, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 3, 5, 7, 9, 11, 13, 15, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 3, 5, 7, 9, 11, 13, 15, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 3, 5, 7, 9, 11, 13, 15, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 3, 5, 7, 9, 11, 13, 15, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 3, 5, 7, 9, 11, 13, 15, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 3, 5, 7, 9, 11, 13, 15, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 3, 5, 7, 9, 11, 13, 15, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 3, 5, 7, 9, 11, 13, 15, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 3, 5, 7, 9, 11, 13, 15, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 3, 5, 7, 9, 11, 13, 15, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 3, 5, 7, 9, 11, 13, 15, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 3, 5, 7, 9, 11, 13, 15, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 3, 5, 7, 9, 11, 13, 15, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 3, 5, 7, 9, 11, 13, 15, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 3, 5, 7, 9, 11, 13, 15, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 3, 5, 7, 9, 11, 13, 15, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 3, 5, 7, 9, 11, 13, 15, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0xab6d5b6adbfead, 0xb56dab6ffab6d5b6, 0xadbfeadb56dab6ff, 0xab6d5b6adbfeadb5, 0x6dab6ffab6d5b6ad, 0xbfeadb56dab6ffab, 0x6d5b6adbfeadb56d, 0xab6ffab6d5b6adbf, 0xeadb56dab6ffab6d, 0x5b6adbfeadb56dab, 0x6ffab6d5b6adbfea, 0xdb56dab6ffab6d5b, 0x6adbfeadb56dab6f, 0xf000000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffff, 0xffffc00000000000], fw [0xcdb66db36d5736, 0xd9b6cdb55cdb66db, 0x36d5736d9b6cdb55, 0xcdb66db36d5736d9, 0xb6cdb55cdb66db36, 0xd5736d9b6cdb55cd, 0xb66db36d5736d9b6, 0xcdb55cdb66db36d5, 0x736d9b6cdb55cdb6, 0x6db36d5736d9b6cd, 0xb55cdb66db36d573, 0x6d9b6cdb55cdb66d, 0xb36d5736d9b6cdb5, 0x5000000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x3fffffff, 0xffff000000000003, 0xfffffffffff00000, 0x3fffffffff, 0xff000000000003ff, 0xfffffffff0000000, 0x0], fw [0xf1c78e3c719bc7, 0x1e38f1c66f1c78e3, 0xc719bc71e38f1c66, 0xf1c78e3c719bc71e, 0x38f1c66f1c78e3c7, 0x19bc71e38f1c66f1, 0xc78e3c719bc71e38, 0xf1c66f1c78e3c719, 0xbc71e38f1c66f1c7, 0x8e3c719bc71e38f1, 0xc66f1c78e3c719bc, 0x71e38f1c66f1c78e, 0x3c719bc71e38f1c6, 0x6000000000003fff, 0xffffffff00000000, 0xf, 0xffffffffffc00000, 0x0, 0x3fffffffffff000, 0x3fffffff, 0xfffffffffffffffc, 0x0, 0x3fffffffff, 0xfffffffffffffc00, 0x0, 0x0], fw [0xfe07f03f81e3f8, 0x1fc0fe078fe07f03, 0xf81e3f81fc0fe078, 0xfe07f03f81e3f81f, 0xc0fe078fe07f03f8, 0x1e3f81fc0fe078fe, 0x7f03f81e3f81fc0, 0xfe078fe07f03f81e, 0x3f81fc0fe078fe07, 0xf03f81e3f81fc0fe, 0x78fe07f03f81e3f, 0x81fc0fe078fe07f0, 0x3f81e3f81fc0fe07, 0x8fffffffffffc000, 0x0, 0x3fffffffffff0, 0x0, 0xffffffffff, 0xfc00000000000000, 0x3fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffc000000000, 0x0, 0x0, 0x0], fw [0xfff8003ffe03ff, 0xe000fff80fff8003, 0xffe03ffe000fff80, 0xfff8003ffe03ffe0, 0xfff80fff8003ff, 0xe03ffe000fff80ff, 0xf8003ffe03ffe000, 0xfff80fff8003ffe0, 0x3ffe000fff80fff8, 0x3ffe03ffe000ff, 0xf80fff8003ffe03f, 0xfe000fff80fff800, 0x3ffe03ffe000fff8, 0xfffffffffffffff, 0xffffffffffffffff, 0xfffc000000000000, 0x0, 0xffffffffff, 0xffffffffffffffff, 0xffffffffc0000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0], fw [0xffffffc00003ff, 0xffff00000ffffffc, 0x3ffffff00000, 0xffffffc00003ffff, 0xff00000ffffffc00, 0x3ffffff00000ff, 0xffffc00003ffffff, 0xffffffc0000, 0x3ffffff00000ffff, 0xffc00003ffffff00, 0xffffffc00003f, 0xfffff00000ffffff, 0xc00003ffffff0000, 0xfffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffff0000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]]
def NN : ℕ → ℕ
  | 2 => 4
  | 3 => 104
  | 4 => 663
  | 5 => 1297
  | 6 => 732
  | 7 => 54
  | 8 => 1
  | _ => 0
def HT : ℕ → ℕ
  | 2 => fw [0xa51fd1683fd662f9, 0x33e8a7ad154bbb88]
  | 3 => fw [0xfb9c13c9fa3fcfc8, 0xf83c3e9bf49fc6f7, 0xf177da3bf0c26ed3, 0xf0b94dfaf03feee5, 0xecfcb0e9ec8ad2da, 0xeb410a4fe9b674df, 0xe983c5a6e6b14f82, 0xe51db823de4c0102, 0xd19c3dddd08e6569, 0xcf96164ace5333af, 0xccfbac61c99323f9, 0xc610ae53c5342589, 0xc1cdb3d0bb968c64, 0xbae63c5eb9862b04, 0xb7f572a0b360d34c, 0xb32f8929b21358fc, 0xad7b6a6aacb33445, 0xabf68bccabdf25e2, 0xa47473cea3c7b482, 0xa2f3738f9741fc6b, 0x973a35df96dee650, 0x927b2d82916b924c, 0x8d0a1e878d06b7ec, 0x8c4ece828688f6bd, 0x862b6122833ddeb6, 0x80eb371c7a82c26b, 0x79f2ac4c7677576a, 0x70bb60f46ea28f4e, 0x6c514cbd690b326e, 0x666352e863d88479, 0x5f7ad5d15db5b21e, 0x5da531e85b69b6b1, 0x5970fde155e87cc4, 0x55dc8a2e4c90bfc5, 0x4ac3eb2b459af000, 0x44b2360d4284bff9, 0x40cf44863f03d6a5, 0x3845405b373b1906, 0x368311a1356738f8, 0x31737e1431017c2c, 0x2e9c8ce32e53027e, 0x2b0c5fe828719041, 0x251192442456ace7, 0x218c7b321f67a974, 0x1f41bac11f175bde, 0x1d76b6fb1c0d07d2, 0x17e92ab1177c8095, 0x1710208b12d0c313, 0x1036795b0e8e00f5, 0xbfc3a6a0b2f28c8, 0xa6ba0ed088b1c43, 0x61e9a2b02165b81]
  | 4 => fw [0xff81a03a, 0xfe49f864fe00cba2, 0xfcb6df80fcb13f43, 0xfc9862f8fc96e01e, 0xfc85955dfc646dda, 0xfb9c13c9fb88ddf6, 0xfb696530fa6453fe, 0xf9f11e62f96fc608, 0xf872a1b0f745e373, 0xf7132179f6b72d43, 0xf6a74decf696938b, 0xf571d4baf5649cc2, 0xf5135753f50904c9, 0xf4eb9c07f4582b9a, 0xf4093617f2fcb566, 0xf2e8361ef2e06346, 0xf262422af2486043, 0xf228af73f1cf1fce, 0xf11f5f8ff10ebc07, 0xf09f2906f05e6c01, 0xefb406bfef89684b, 0xef46a19fee7d3f83, 0xedd75703edbce2d4, 0xedb4fe94eda7d983, 0xeda09d87ed6da243, 0xeccd409dec5f4fd9, 0xec497fc3ec1afb8b, 0xebfd2b8eeaf63ec4, 0xeac03c36eab2fd02, 0xea231986ea0afc6a, 0xe99203ece9219fc5, 0xe8ce8956e71db670, 0xe6b74af6e6265aea, 0xe5ba2e36e539a8f8, 0xe5387fd0e51db823, 0xe4d90c51e4cd9e4c, 0xe43be65ce406a861, 0xe3edc94de3c85ac0, 0xe2f39a0de2801a53, 0xe21a8da1e16ebb6f, 0xe152dec8e0af2c84, 0xe0904213e06bbec6, 0xe0004273df2e5b6f, 0xdf148250de5e4634, 0xde245cb7dcb7b34b, 0xdc8e8ceedc2a9793, 0xdbe4b921db833f38, 0xdaed348bdac19e80, 0xdab73474da73f306, 0xda4f306ad9946800, 0xd944c034d935f733, 0xd7aeefb0d79e9bd1, 0xd668eabfd6256a47, 0xd4df84dcd4ce73f4, 0xd47c2a39d449b667, 0xd42ec633d35026f1, 0xd26c15d1d22b2baa, 0xd1e8c15cd198cdf1, 0xd1876d7bd17c9abf, 0xd0473a58cfe14762, 0xcf816d56cf7f6025, 0xcf6ad547cedeb165, 0xce61bbb3cd3ab1ae, 0xcd093425cbf582d2, 0xcbd53b5acb31c627, 0xca9c5588ca414350, 0xc9e2dd2fc9c499a7, 0xc980637ec94d3634, 0xc8125cc9c7524e49, 0xc6f5950fc6e3c1ef, 0xc67efa03c63186e7, 0xc623c784c5c4cbeb, 0xc5bf9f6fc487e4aa, 0xc4722a7ec3f5b327, 0xc3d7dbc2c3cc8461, 0xc3ae7d60c348b880, 0xc2dce75cc27ee78f, 0xc1dabce7c1873482, 0xc175a358c15ec274, 0xc112bc27c0ae6ec8, 0xc02d6aa2c0229216, 0xbf5fee89bea844dc, 0xbe5ff554be26ec59, 0xbdfb7cc1bdcb0ac3, 0xbdc69f7dbc938b6e, 0xbba390c5ba7f1a54, 0xba34ad3dba0e284b, 0xb9fcd5cfb9a6a434, 0xb9a27ddeb90311b0, 0xb8b60e59b88886c0, 0xb8051aabb803fd3d, 0xb7f572a0b7c8577c, 0xb77e9948b76ea846, 0xb7543a65b6ecb17a, 0xb66ff1aab66366bf, 0xb5983068b5587f00, 0xb5475962b53e022e, 0xb52f9e0cb45e0a6a, 0xb3f80817b34e8d59, 0xb2d1cb94b22eadad, 0xb203c8c9b0f043d5, 0xb0dec75fb075567c, 0xb06f66c2affaf20e, 0xaf43bef7aedabb22, 0xaeb19312ae8f431f, 0xae4a22e2ad6e25f1, 0xad51d7bdac7cc86d, 0xabef870dab6f09a2, 0xab495433aaef0e5a, 0xaadcb869aab7733c, 0xaa8b77cfa973d6ae, 0xa971a7afa955229d, 0xa8d10c7ca8d0e205, 0xa87c0c72a868bc4f, 0xa7dcd465a7d05af0, 0xa7a874b0a7a53764, 0xa70bbe52a6fb3e1c, 0xa6051b6ea6015bd5, 0xa5ca0ae3a51ade9a, 0xa426611ca41abef1, 0xa3b762fca343dbef, 0xa2f1cb4aa220b051, 0xa1b017aca1887c75, 0xa131436ca09caef1, 0xa011911e9fde4c37, 0x9fa7a6939f329662, 0x9f2028879ec10730, 0x9e3f22919d4eee4b, 0x9bdb828b9ba17dc5, 0x9b3b7efe9afd542e, 0x9af990bd9af753a5, 0x9af298eb9a58299c, 0x99759fc9989fc7ce, 0x98077bf597dde529, 0x97719c6d96f48553, 0x96dbd3d59652d6a5, 0x95e6cbf995b6a53d, 0x95a4e1af958be331, 0x9584496c955a35fa, 0x95252b3e94f30574, 0x94e0470194b070db, 0x93b8f35d93a66a61, 0x932de1c1926f482b, 0x91deafb2917b3a57, 0x916b924c9103f2e9, 0x90e1e65490d2a2b5, 0x90c391b490b26a24, 0x905fd435902da569, 0x901f6b138ff51856, 0x8fccc93f8f86bfc8, 0x8ee92d848ea24615, 0x8e195deb8d5adc31, 0x8c872ed08bdacc2d, 0x8b60ac678a751c66, 0x8a5bbab989db6b34, 0x895d6e9488b9dea3, 0x88b232f68815cabb, 0x87617059872c41ad, 0x8642ffb4862e2409, 0x8547f91b853c3ba3, 0x85398f758471ceb7, 0x843e52f48385437e, 0x82e7da4a823c239e, 0x8219ee0f817d3218, 0x816b2eb4815cc8c9, 0x80beecf0809dee37, 0x804f0a62801e32aa, 0x800fa85c7fd91dd5, 0x7f7ae9607f4806e7, 0x7f2a18687e953b91, 0x7e8322ef7e779616, 0x7e4bdecd7d230ee4, 0x7c8fecb57c3be471, 0x7ba606ea7b85f1a1, 0x7b2637587a99912b, 0x7a7d386e7a6a0ef2, 0x7a5690047a2a65b0, 0x79c6c51d79517ea7, 0x793af3267866a45c, 0x785ec694782feae0, 0x77f29917777ae294, 0x773cf53176477429, 0x762b0a9775dbba3e, 0x7597632474dea234, 0x72ea4a7b729a0489, 0x71de8b0571cdf85f, 0x71c79c757196b9b8, 0x717cb53d711d9958, 0x70e314b37025db5d, 0x6fc8f6516fa28b8f, 0x6f50f6e66f272e0d, 0x6e679e786dacb91b, 0x6d61df906cb34be0, 0x6cb348a96c3294d6, 0x6c27dfef6ba1c07d, 0x6b92b64a6b681956, 0x6b5838ce6b4af897, 0x6adf689b6a00aa98, 0x69a0a189699d1180, 0x696b38026915c0ae, 0x690c120268e2941c, 0x6887d5f3686d6812, 0x67ed62b767dfa87a, 0x67d2f4d6678f7d97, 0x672ac35666a3c73e, 0x6671acad666352e8, 0x65e0fc2665de9207, 0x65d1c8666550ebd9, 0x64dc00d664450189, 0x6438dccf63fe789f, 0x63cb3221639b7066, 0x635784e7625e7a45, 0x6241cb7b623d5d02, 0x621b791e6203a661, 0x61d3328961d00285, 0x6188946f6131e6ca, 0x6128abb860a889e5, 0x60a261595fccac27, 0x5fadbd7a5f519435, 0x5ebe138c5eadb3ff, 0x5e9252715ddaf095, 0x5d95f61a5d710415, 0x5cd611eb5ccbe12c, 0x5c7591b05c70102d, 0x5b594f365a89c1e7, 0x59dcb79758fe2c29, 0x57bcd792573d1ba8, 0x5719405e5704aad5, 0x5664e71e55a23914, 0x5578495d55637bb3, 0x54917ded548f8b81, 0x548534fc546e18e3, 0x543fa9f4542fcb1d, 0x540fa45153c48f40, 0x52eee69e52c5d77a, 0x5263e1595257310c, 0x5254b7ae5235434c, 0x51c593b251853775, 0x513a093b504e5388, 0x4fecd4554fc6ef31, 0x4fbfe3164faed3dc, 0x4ebfcbea4e8fe995, 0x4e6cac1a4e597b82, 0x4e3695004dd93434, 0x4daf5e944d7b832c, 0x4d43337a4d2ca2c2, 0x4cf4b0384c88502e, 0x4c5237e24b6c67b5, 0x4b64bc614b3dbc21, 0x4acd49744a503788, 0x49ffdf3a49ba6913, 0x49a78e2a48cb2efc, 0x48b991a647783728, 0x47279535458145aa, 0x4567d5c844063098, 0x43ee508543bacf30, 0x4395dc014389b156, 0x437309ea43620d30, 0x42a0e5ca42280a03, 0x420de6a141e387be, 0x41adc07a413c8ab6, 0x413898c040aa1924, 0x40a7586b3fe3d090, 0x3fcd21673f85fb5e, 0x3f4fba343f354c53, 0x3d8411903cffa60d, 0x3bded4bd3b30521b, 0x3adb53a73ab55691, 0x3a48ac7539f1011e, 0x3885bd5a37d83690, 0x37a65d03363ed16d, 0x35e0df1335ba96fc, 0x34927c8534244106, 0x340f67fd33f8ef5a, 0x33ea08de3355514b, 0x32d9d1df3275f676, 0x326c21be32197141, 0x31d4fa0c315a2cd5, 0x3114437130c793ee, 0x3059583c30561e92, 0x30294ab12fb7ff70, 0x2f1760eb2efa2689, 0x2daf77662d830f10, 0x2c3f65052bda0105, 0x2bc090c52b833c9f, 0x2b5748232b1451cf, 0x2afa4fdd2adcaa6a, 0x2a5dec2429bcdae7, 0x29ad052b292dbeee, 0x2919567129129041, 0x28eac60b28992c9a, 0x26ec7712269e3bee, 0x26840abf24190eca, 0x24042bfd23a5872e, 0x23018c8222dd5c43, 0x2236c70521d194d9, 0x218c7b32210cd75a, 0x20e235781f90a6ba, 0x1f56db0d1f2ea487, 0x1f175bde1f04ce27, 0x1ec5d5491e728da2, 0x1d410d9c1d30eedc, 0x1cd9da9b1c610caf, 0x1c297f2a1bb096d7, 0x1b73b9281aaeb86c, 0x1a95e7cb1a941603, 0x1a10a4851992a01a, 0x198327e0192815a8, 0x18ec228318758e2a, 0x1859002717ea298a, 0x17d7f12c172c5a43, 0x160d619d153820c1, 0x1518593f13df907e, 0x13c2f777138e9ab8, 0x119e2e21113cdd5b, 0x10b4bc5110aeaa99, 0x106e06da105c75b0, 0xfc8dcce0e8a31c2, 0xce24f190ca93b68, 0xb6a70480b5e2e47, 0xb4e3a490b33114c, 0xb2f28c80af5e544, 0xa255d83097a65b5, 0x7e9e40807655af2, 0x6069511050e45f2, 0x509342b048737b1, 0x456127603e0cc00, 0x3cb635703845da5, 0x36030e701f7e17c, 0x1182ce700d910c3, 0xa4db38009ac1fc, 0x3c84af00150a91]
  | 5 => fw [0xffc5fdde, 0xffb972f3ff83df2b, 0xff5b0cd2ff3cc94a, 0xfef89321feee3c9c, 0xfee0a5c5fec94338, 0xfec565d7feb88ef7, 0xfea45761fe85aa40, 0xfe5d0547fe39d31a, 0xfd239409fd18df5d, 0xfcc6b9eefc8be303, 0xfc6093e0fc3b5726, 0xfbc753c1fb9bf727, 0xfb84b9e1faf1d6ee, 0xfaefeb40fa9c5ba2, 0xfa7a3b89fa18362f, 0xfa101110f9bbf7f4, 0xf9b65580f9841de5, 0xf96de2caf944b404, 0xf935169ff930aa11, 0xf926ad03f8b06526, 0xf85516fff8423bd4, 0xf830c756f8098aae, 0xf7ffb6e5f7ed3c7a, 0xf79bd1eaf79a9fd4, 0xf7867dbef7292209, 0xf6edd2fbf6c379ce, 0xf68aebcaf617cf1c, 0xf59ac1b9f57ebc3f, 0xf525154ff512f072, 0xf4eb9c07f4e59fda, 0xf4d81e2cf4c515d6, 0xf4bbc0b2f432c49d, 0xf42370b3f420747f, 0xf3d824f7f39f1bfc, 0xf3985161f3962dbd, 0xf373ac64f359b9c3, 0xf33ecf20f2fcb566, 0xf2c7b3e3f1fda79c, 0xf1d218a6f1c2dec6, 0xf1bec883eff9b619, 0xeff749f7efed2e84, 0xefd56005efacdce0, 0xef750572ef70dff5, 0xef70471eef4b7e28, 0xeee49740eecd336e, 0xeebc3386eea1c5a5, 0xede55120eddf179b, 0xedd75703eda09d87, 0xed983792ed7c6d50, 0xed7c2ce0ed40871f, 0xed03dee0ece6d7e9, 0xecdfd670ecce5c74, 0xeccc6a08ec68306a, 0xec4c8f5eeb76bc85, 0xeb74cff1eade88a9, 0xead0aea3eab631d1, 0xea57aefcea206d46, 0xe9d63a0de9c2f82c, 0xe9c1c0efe99e53f3, 0xe97037bae8fdb2c7, 0xe8c6bcfce89310a3, 0xe890f7cbe849fb37, 0xe8171364e803cdb8, 0xe7ebb263e7a6dd50, 0xe75a73e1e70c24ed, 0xe6ccc81ce6687378, 0xe656f702e630809c, 0xe61612bbe5ed861f, 0xe5e79665e5a9133c, 0xe5a21422e560e3f4, 0xe539a8f8e4536062, 0xe452eac5e41ea2bb, 0xe41a5756e3c25285, 0xe3ae35d0e39d62c7, 0xe31ec667e30a27fb, 0xe2e65594e2c7521a, 0xe1f4f810e16a6eba, 0xe1227b64e1080d83, 0xe0f6702de0e73945, 0xe0c7a8a1e092cb5d, 0xe0673dfde054e80c, 0xe04a9187e02fa2df, 0xe01797e0df91d5ee, 0xdee9d752dea8991b, 0xde724bd2de4911a8, 0xde067d0fde04400e, 0xdde0ebf2ddcf9320, 0xddb0b59add8d4b7c, 0xdd550408dd488a93, 0xdd20a453dcef0319, 0xdceb8cdddcd611ba, 0xdc83edf5dc5307cc, 0xdc2ffe47dc0c3208, 0xdc0b726edbc68fdd, 0xdbbaa922dbb294b7, 0xdb8bee6bdb853fa1, 0xdb7d4b11db775d70, 0xdb423a86db3ea0c3, 0xdad1468bdac19e80, 0xda59ff1dda5087d1, 0xda28aee9da199de8, 0xd9a29d07d99e90bf, 0xd93c1d8ad92f929f, 0xd927681ed8d03bf5, 0xd8cb6212d8bc0b92, 0xd869faedd80b0d04, 0xd798dff4d728474f, 0xd72139b2d702e81a, 0xd6ecf584d6a9730f, 0xd69eacbbd69bdf1c, 0xd65f7c9cd6159413, 0xd5d5a097d59df774, 0xd589c0c1d57fc59e, 0xd498582ad4922022, 0xd48be339d43936d3, 0xd42ec633d3317768, 0xd2c71deed26c15d1, 0xd20fead7d1ed0839, 0xd1a6e702d1974a5c, 0xd180945dd0c3c0ac, 0xd071f002d06ac88e, 0xd0065f1ccff31bc2, 0xcfd0593fcf5f3cc6, 0xcf5320f8ce714c8e, 0xce61bbb3ce09b4c2, 0xcdc7daebcda8e449, 0xcd945f28cd7fab98, 0xcd5bab47cd23ced0, 0xccf4a228cce9cc10, 0xccd2a435cc710920, 0xcc424d6ecc35cde1, 0xcc26e765cbe0a3a8, 0xcbcb0648cbb60a3c, 0xcb4b57e9cb483852, 0xcb34e82fcb246904, 0xcb1d1152cb0412d4, 0xcafaa8decaaf35d2, 0xca5876a4ca28a07e, 0xca22fab7c980637e, 0xc91e9a04c8e150cc, 0xc8d0f594c880249c, 0xc80e0e43c7e777ce, 0xc77686fec7750027, 0xc7658c16c7370510, 0xc6f5aea6c6f28cfc, 0xc63bc157c623c784, 0xc5daae70c5d803d8, 0xc5979ab6c57f7694, 0xc56d47f9c544f8e2, 0xc52a42adc4fc131e, 0xc4f2f633c4f0f73c, 0xc4ed73fcc4ecdc31, 0xc47cf6cac47c438c, 0xc3ef9d5fc3ac9c38, 0xc3918d8ec31cd151, 0xc2e74d16c290ff5a, 0xc25bebfec1ff5e73, 0xc1e9e3b2c1b4d2c8, 0xc1a05e70c16a9d75, 0xc15634f8c14f6ec8, 0xc12cf1ecc11a5f8c, 0xc0bd91fdc0ba418e, 0xc0ae6ec8c076693d, 0xc03f5759bfed4c09, 0xbfd3ea5cbf539ad7, 0xbf295599bf173c6d, 0xbee14369bedb1a75, 0xbec0e946beb6578a, 0xbe2a6299be0bd274, 0xbda43183bd8dfa5e, 0xbd24557cbcdf5f10, 0xbca47150bc410a84, 0xbbfb296dbbf010bd, 0xbbe265b5bbbb2f57, 0xbba653acbb933f99, 0xbac028beba73a58c, 0xb93a4c0bb91f0285, 0xb904469fb8fd7321, 0xb8f897c3b8c37881, 0xb8a7031ab824c328, 0xb7b45341b7921db2, 0xb77c9cbbb76ea846, 0xb7630211b7543a65, 0xb6f561bbb6d4f86c, 0xb6851f3db6711fd9, 0xb6371c93b6161dda, 0xb6095814b596624d, 0xb58bd783b587d7ff, 0xb5587f00b4e8c27e, 0xb4c0368ab4ae4502, 0xb4a2480bb4a104cb, 0xb48c20d6b4118aaa, 0xb40d6b34b3efc5b9, 0xb3d01ec9b3c40e70, 0xb3b097afb38fbd94, 0xb356b6ccb2d0f48a, 0xb2c14436b2bea4ca, 0xb1b41414b11e368d, 0xb0fe2144b0fdfbf4, 0xb0e589cbb0dbc665, 0xb09e66fbb0270811, 0xb01ea11fb011c0ce, 0xaff9d372afe23e95, 0xafda6d5aaf535ab0, 0xaf3ef4c0af1fed0a, 0xaeff79a4aed8ebd8, 0xaec9ae4aae320d0a, 0xadef5ee5added3ff, 0xadd6f637adb33f98, 0xadb29558ad6e25f1, 0xad5484d3ad2892a9, 0xacdd3038acb524d4, 0xac7cc86daba33a3a, 0xab4b1883ab2b6e2e, 0xab293ebdab0f92c7, 0xaadcb869aa7ddfe9, 0xaa659930aa56d1d7, 0xa9fb8b9ea9f86d8d, 0xa9e80faea922b85b, 0xa8eb8920a8cbe03f, 0xa8889d73a8627a1e, 0xa81f7a44a7dcd465, 0xa7b24310a756baa8, 0xa7462802a730fcc9, 0xa7173d06a70ee95b, 0xa70a7ed4a6ffda09, 0xa613f160a5dd9902, 0xa5ca0ae3a59e0b00, 0xa548846ba54125f4, 0xa524847ea4f9fd1e, 0xa4ed7233a4c92689, 0xa4af5b6aa4acf274, 0xa490a05ea43ae4e5, 0xa3e7d4dca3dfce1b, 0xa2da0f33a2d48851, 0xa2471540a23a5bcb, 0xa21edbc0a1f64448, 0xa1d2be28a1b017ac, 0xa1aac479a1a00f92, 0xa16760a0a14f4ecf, 0xa143c1f6a13dbe9d, 0xa131436ca119f020, 0xa112e3c6a0ddb5ca, 0xa0d06871a0c3283a, 0x9fbaf3529f78da3b, 0x9f54a3ac9f30f0c9, 0x9f2080169f1967c1, 0x9f11a2859ee367a5, 0x9ecb2fda9ec5d368, 0x9e88c24b9e8441a5, 0x9e7232ca9e09a017, 0x9e02a5c39e000596, 0x9de78a219de597b5, 0x9d95674d9d815e17, 0x9d65bd0b9d65925a, 0x9d4b24799d22bbe4, 0x9d07ad3a9cdc0d24, 0x9cd101fb9c92f0fd, 0x9c88ec1c9c336365, 0x9c21d23b9c1bf6e1, 0x9c071f069be9dc50, 0x9bdb828b9b8c8690, 0x9b2af2749ae9b845, 0x9a99f5869a543079, 0x9a35649d9976a842, 0x9942e089991cfb65, 0x9913a0099904e010, 0x98f7367798cfb48a, 0x98a7aba498405ea8, 0x9809a52c97e5f5c9, 0x97cc531797b9fb1e, 0x9786294e977f9db0, 0x972f4068971d14b8, 0x970617e69700c412, 0x96f0aadb96e072e3, 0x96a0db5b9694cd2c, 0x9686d6f0962f3ea6, 0x961a90fc9544dbca, 0x9525ed1d94f3303c, 0x94ee1dcf94a14c66, 0x945a6c179436432f, 0x94250fec940a8214, 0x93d9bec993d4cd30, 0x93af409393a36862, 0x93532038930e25bd, 0x929112bd926eb76f, 0x924410cf922ee689, 0x92213b30920f9dda, 0x91edc15391e83fd0, 0x91cdf09b9186c7f4, 0x90bb37b4901f6b13, 0x9014dc808f7f77c0, 0x8f54e73a8f196cde, 0x8ed372178ebbbd19, 0x8e765bcc8e4072b2, 0x8e2464ae8e172477, 0x8df5722a8d709316, 0x8d542ac78d5035df, 0x8cccd6788cb54b4b, 0x8c950a268c917001, 0x8c3758018c193dce, 0x8bfc70ec8bdd16c1, 0x8b6aacab8b3993f2, 0x8b1d41d28b1a68b7, 0x8adbab568ac9e441, 0x8a98ac5f8a502516, 0x8a09ad9089fd649f, 0x89e2766689d1494d, 0x89b0c1c389a0ce1f, 0x898ae3228987d3f4, 0x896ff31e8903b1dc, 0x88aa0d5a889e8fed, 0x883e071d881d1aca, 0x87cf60af87cce751, 0x87ad72ef87a82cb6, 0x876d9c3b86caa47f, 0x86b238de8645fec2, 0x8623b0c785f40a23, 0x856503f8853812b9, 0x850a1f29850988e2, 0x849f5e698437fb8d, 0x8431c49884081938, 0x83fc001f83aec4a3, 0x835163d783470d52, 0x83278e3783240788, 0x82bb631d8298d807, 0x825ff8128247daf6, 0x823c239e8219ee0f, 0x815cc8c980b30b7d, 0x80b0f89780a71c75, 0x800359887fa23dcb, 0x7f7b606d7f3298b6, 0x7f1fbdcd7edd2bf6, 0x7ec211f67e97cdd8, 0x7e81bb6c7e633976, 0x7e31c1497e257b16, 0x7dae67677da5aa57, 0x7d69d3107d4efb8e, 0x7d4942957d401512, 0x7d15eadd7cf066cb, 0x7cc52e457c9fc4d8, 0x7c4161be7c1bba9e, 0x7c05394c7b7e766b, 0x7b783e267b3458b3, 0x7b2637587ac85ed9, 0x7a8903727a790f85, 0x79e84a7579c6c51d, 0x799cb393797a6add, 0x796680287965fa17, 0x793112fe79120fde, 0x790e0ba478eb398d, 0x78da3cd37895d2e2, 0x787c4169786e64f4, 0x77794ad9775da9cd, 0x775bb7617725f01d, 0x76b4ba5976b0c863, 0x7682d79375ce6219, 0x75b6c0b475957139, 0x7594fdf0757751f3, 0x75300d3974fe2b01, 0x74f491d774c7e9d7, 0x74ad7bf674866e4d, 0x7432911f742197ad, 0x73a885ed73855ff3, 0x7368a8be72abef6b, 0x72931b117283cb22, 0x727affbc7277d5b0, 0x726f805e726f62a5, 0x72689c7571d1468c, 0x7157046070ff0588, 0x70cb4e2d70bbee26, 0x70a560146ff44822, 0x6fda16f36fc0dc18, 0x6fac74ce6f819657, 0x6f549e776f062e1b, 0x6ea5c94b6e47d3b4, 0x6df724a96d997554, 0x6d7d98ae6d5a3831, 0x6d5066336d1e8ca6, 0x6cfb93626ceffcdd, 0x6c98af276c27dfef, 0x6b975adc6b8cd339, 0x6b875c046b85bd86, 0x6b32c69f6b100633, 0x6b0bdeef6aee47e3, 0x6ac4fe8069f22a71, 0x69d0279769bfd044, 0x699c70a9698797a0, 0x69623881692b0605, 0x68e9e43368e91f71, 0x68ace741686d6812, 0x6864bf0a684d718a, 0x67ee261967e45161, 0x67d2f4d667a50288, 0x679ea2c56791a0e4, 0x6754ebe5674d29af, 0x671f17e266d25c78, 0x66b3e5a46686fb10, 0x6655dd36663fc391, 0x662e391065d187df, 0x65a17a54654612b1, 0x64e6338764c9c55c, 0x64ae9a27648f908e, 0x6479ec5a6472562c, 0x646acb196404c4a0, 0x63ea223763b9e17f, 0x62994d4761bd420a, 0x61b794a86138c068, 0x610650a360fb6c42, 0x60e9cded60d09607, 0x608c8172607a76bb, 0x60727f806054da0d, 0x600d310c5ff422c3, 0x5f88dd8a5f75de21, 0x5f350a8a5f32739b, 0x5f2534ce5f18d601, 0x5f0d42235ee39cc9, 0x5ea5ee915e925271, 0x5e3172615e146645, 0x5e01aa775d6d7eca, 0x5cee7b3c5c64a6b5, 0x5c4105c45b970d96, 0x5b19c5e85b182cd7, 0x5a2718435a04b6cd, 0x59dcb79759d09b21, 0x597c5ba0591db6d1, 0x5879bc2557d72d96, 0x57b6e61e579ccd15, 0x576726875749c47c, 0x5704aad556e52368, 0x56c51b3a56b634be, 0x565a651b56037e09, 0x55cf18025545c00e, 0x54e6e35854cf0ab0, 0x548f8b81548534fc, 0x547cfdca5405b676, 0x52b93d3f52a6f411, 0x528c6ba252520a3e, 0x5245dc0a51e92414, 0x51d93c5251c65269, 0x5157a00d50331288, 0x5026e80f5020c2bb, 0x500c45a64fbfe316, 0x4f88d4284f231bb8, 0x4f0b90e54f0acfbd, 0x4efb57834eacd036, 0x4ea0454b4e645226, 0x4dedbdcd4dd93434, 0x4dc457474dac1eaa, 0x4d6c7c984d5020cf, 0x4d4566b84cdcff6a, 0x4ca489e64c79310b, 0x4c73cb584c191f51, 0x4bf9eace4bdebc21, 0x4bd61e2a4b9a4b11, 0x4b97010e4b859140, 0x4b0eaa204b0a8b7d, 0x4a9088e24a6b8c39, 0x4a66e34b4a503788, 0x4a3c953849ffcf3e, 0x49fae76c49ba6913, 0x49b8a2f2496a67ce, 0x493b271a492d4d2a, 0x48e15899486bc7da, 0x486099af484564a3, 0x4845003647e9edfe, 0x47a0049d47990dd3, 0x475b1fca4731f48e, 0x471799ae47165dc4, 0x46d057dd468bc7b7, 0x4671b30e4646e306, 0x462cebf446074b7c, 0x45e6367d45d4a553, 0x45bd740b45ba7a13, 0x45238deb44cf39f3, 0x44a5925b43da3195, 0x43abe82e433404d6, 0x431996f5426554d4, 0x425a7ebc42216b0b, 0x41e387be41db6130, 0x41d1aa4341ae863b, 0x41649547411facf2, 0x411ddb9040d65dea, 0x40c669ec40b8eafe, 0x40ab40ef40a59adb, 0x406e14e7400d397c, 0x3fec9fc43fc87a34, 0x3f9d8d263f85fb5e, 0x3f354c533f2fdf30, 0x3f1e4e063f1ace97, 0x3e69638c3e3fe508, 0x3e32da063e186d9f, 0x3d6213ab3ce40e97, 0x3c633fa83c52c19f, 0x3c366f7f3c2c35db, 0x3c1a19b53bcdb3bc, 0x3ba4276f3b8038be, 0x3b624c283b30521b, 0x3b252c073ab6556a, 0x3a8163ce3a5d8edd, 0x39ff675439ce4219, 0x39ad108f3958fba3, 0x3933828139197220, 0x38fc985c38fc8d48, 0x38d8608a38a5ebf0, 0x384224fd37f5fa41, 0x37ec4e5e37a55756, 0x377dd3f33770111f, 0x37553a703729c998, 0x36fde5bc36abbc5e, 0x3693531836514066, 0x36234cd6361d0adb, 0x35b4b45235a99cb6, 0x358efa58350d2d42, 0x34f9cfe234b2b740, 0x3409093b33a230f5, 0x336108a332dc9093, 0x32be668b32950828, 0x32296eeb31dc9d82, 0x31aeee36318f6773, 0x3183ca8f31144371, 0x304b26292f9fd52c, 0x2f7c67232ef6afd9, 0x2ee7f5b02e2f188a, 0x2e0b4bdc2dcbc602, 0x2da5bf042d8b2db9, 0x2d75743c2d1e66f9, 0x2d1b7f152d0cf517, 0x2cf69ffc2ced4f67, 0x2cbddcb82c8b5121, 0x2c82f5b42c2f5ceb, 0x2c2c6a8c2c1f7d94, 0x2bf5d1e92b956392, 0x2afd91862aea0462, 0x2a82a3e22a63cbaf, 0x2a22d312298165bf, 0x2940d175291124f7, 0x290f814129007040, 0x28fa5ea92874e50e, 0x286065c627da71d2, 0x27c08feb27713751, 0x275ef33e2750ca19, 0x27223e5626b71334, 0x26978f37268ed116, 0x260dbf84259807d6, 0x253ac55a252f22b0, 0x252c3667250197f3, 0x24c40d5c24bed147, 0x24b9f5e9242fccc2, 0x23f56f2b23ad7462, 0x23a53ca32388ea83, 0x234f86ab2335127c, 0x232d2e3c2320092b, 0x2318cd2f22ea7439, 0x228a7a2822457045, 0x21cda16f21be8dc1, 0x217b9c5521162449, 0x20d330c820aef5b8, 0x206e6e6c20386bde, 0x1fbef6f81fb2c36c, 0x1f9b492e1f832c12, 0x1f7d6b281f3099bf, 0x1f175bde1f138da2, 0x1f0a33941ed45923, 0x1e99cf6d1e46b8fe, 0x1ddf24b11d75e967, 0x1c992f5e1c95e618, 0x1c7b31801c6275e2, 0x1c2a15c41bec612d, 0x1be4c7a31bbb3d58, 0x1b9e8a921b91671b, 0x1b3ecd951b325dde, 0x1b3184701ab1d8a0, 0x1a513bf919f36b30, 0x19ad4205198327e0, 0x197ed809197c101b, 0x1965f8f51962bf70, 0x19408a68192815a8, 0x19105eac190904ca, 0x17f849fb17df8338, 0x17b7c7ec1792bd49, 0x1766f6f41724577f, 0x16cb0e70166fbd55, 0x165f405e16275c2c, 0x160d619d15e3ee6e, 0x15c8e14b15ac8f2b, 0x1538f8431518593f, 0x150b0be614e1f71d, 0x14a68b17145a78ea, 0x13fb815313e2e576, 0x13d675dc13b2e72b, 0x139c8c5f137e3a97, 0x1338dc88131b1962, 0x12d80b7012d66fb7, 0x12936e90122fe2f3, 0x121e118a12127f2f, 0x1203a3a911ec9289, 0x11e72a1111a9a639, 0x11a2c73b1177d1b2, 0x10fb6ee010c96824, 0x10bef719109ba520, 0x107f010b106e06da, 0x106c077010656433, 0x105c75b0104ba148, 0x10495edc1039ce28, 0x10333cf5102f641c, 0x1007e8440fec22ae, 0xfc760120f996c82, 0xf0c97a80eae26db, 0xe67e9230e12059c, 0xe01802e0de5f16b, 0xddf4a9f0dde2504, 0xdd9d7b30dbcadb1, 0xd271f580d222559, 0xd16cb790cef456b, 0xce24f190cd7284f, 0xc3cbb240c32f395, 0xbee824e0bdb57c3, 0xb9d99ef0ad6e315, 0xad45bf50aa1bcd7, 0xa6086050a46a39c, 0xa41ad6009f459e1, 0x9f3d48d09caf663, 0x9c1e60f09ac8765, 0x9a6f5db098376db, 0x8fb5a1608f286cf, 0x8c8569908b5fac2, 0x888dedd081d8f35, 0x7fe511507f49954, 0x7e9e40807e44579, 0x7df6a1b07a53836, 0x7a35b5207940782, 0x72c31b1071cabb6, 0x710fd9906eb93e8, 0x6eb43e606d2a566, 0x69486a5062a8537, 0x5ca127d05bf6a00, 0x58c21ad054c23af, 0x4f99cfe04f02a6c, 0x4cfb9e504a17736, 0x456e10d0438dbd4, 0x40e6be303d9eb5b, 0x3a656f30395175a, 0x387d72302f09e8e, 0x265bae10263bc3e, 0x23d8924016db27a, 0x14d6b02012dee2c, 0x12912ce00a9f5cf, 0x7d828300148530]
  | 6 => fw [0xfef89321fee0a5c5, 0xfe59806ffdf8543f, 0xfd96a317fd863de6, 0xfd3da128fd18df5d, 0xfceeb6a1fcaf34b3, 0xfc6abc9ffb9bf727, 0xfaf7a637fae8bfbb, 0xfa7442c1fa6b25d6, 0xfa650bd4fa101110, 0xf9f4732ff967cd02, 0xf89500f4f8098aae, 0xf7d41ba1f7621355, 0xf72d026bf6e2cd18, 0xf6c79e6bf6928f2f, 0xf6327131f617cf1c, 0xf4a1853cf48f6c10, 0xf432c49df3962dbd, 0xf3840217f33e1be2, 0xf31c6126f29c851f, 0xf1b93a27f15a9558, 0xf10b6f3cf02c75cb, 0xf011471eeff9b619, 0xeeb27baeeea1c5a5, 0xee977322ee973228, 0xee7c7642ee1f32bd, 0xed9cf2cbed829e95, 0xecf4cc5eece6d7e9, 0xecdb31b4ecce5c74, 0xeccc6a08ec68306a, 0xebfe3eedeb040726, 0xeb02e2daeaf7d026, 0xead0aea3eab3f0ee, 0xeaa43e0bea2674a5, 0xea19346eea045079, 0xe9bc51d5e989ba4d, 0xe928c752e907ed37, 0xe8cee66fe849242d, 0xe83973d9e836d46d, 0xe803cdb8e7ebb263, 0xe7caefc0e74922aa, 0xe6df2273e65db96e, 0xe61612bbe5720315, 0xe4cb8a53e4981cad, 0xe477a947e4511b7b, 0xe3aa3cade3678e88, 0xe32b6f3be32ac4fb, 0xe2e65594e2e40f13, 0xe2ccb476e2a0c24c, 0xe2727005e25be072, 0xe2555fdbe1f4f810, 0xe1c8da94e1080d83, 0xe0f6702de0c34826, 0xdff60f8cdfddc8d3, 0xdf73bb41df709d30, 0xde9ae7fede440fe2, 0xdd550408dd2a72b3, 0xdca92c6cdc7809ac, 0xdb8c2103db55c8a5, 0xdb423a86db070ed0, 0xda722cc1da08d001, 0xd93fb83fd84cb7f4, 0xd7b28b6ed76e73eb, 0xd728474fd6bbf199, 0xd6b5ee40d6a9730f, 0xd53322f5d498afb9, 0xd3ea626dd35fb9c4, 0xd2f98dbad2ddecae, 0xd2dcf639d2543cc7, 0xd20b20a0d104b633, 0xd0a32217d0122529, 0xcedef380cebb102c, 0xce6f661ace660b2c, 0xce2ab15fcdb88e4b, 0xcda8e449cd5e256c, 0xcd4482baccfe58f1, 0xcca7700bcc95445b, 0xcc7e4789cc6af766, 0xcc58a286cc35cde1, 0xcc26e765cbff0693, 0xcba76e49cb54c953, 0xca664d72ca197c09, 0xc9d29bbac951ee6c, 0xc94cfcd3c91b9805, 0xc8289c33c787cd7d, 0xc746203ec6336757, 0xc622eb68c5979ab6, 0xc548af46c47c438c, 0xc3aff625c39c9451, 0xc38f541ac36da1cd, 0xc36324bcc245061b, 0xc1916d71c174a08f, 0xc16a9d75c14f6ec8, 0xc0b1c395c010dc02, 0xbfc854b9bf4978f0, 0xbee822c1bedb1a75, 0xbe5a64b3be223cfd, 0xbd954a6dbd205c59, 0xbc42d422bc410a84, 0xbbe265b5bb9be06a, 0xbb6c39c6ba824ecc, 0xb9fb6c48b9a9f43b, 0xb8b2abf2b81107aa, 0xb7d827b5b7c00a99, 0xb7921db2b7543a65, 0xb6d4f86cb62b3b20, 0xb61f4c18b57b892b, 0xb4f39010b4c5cccb, 0xb4555b99b40ffd7b, 0xb3db6919b3cbf77f, 0xb3b097afb326970a, 0xb31dd9fab2b844b5, 0xb28e1a80b23d5de8, 0xb1b99161b17d68ef, 0xb109b34cb0f06dc9, 0xb09e66fbb0408e7c, 0xaff13f28af607a18, 0xaf3ef4c0aea942a1, 0xade69497ad47ea6d, 0xad2511ccacf17a7c, 0xacd5d970abfb0736, 0xabd7c333ab4691bc, 0xab2ef057ab0da0dc, 0xaaef8196aac711a2, 0xaa7ddfe9aa6cc17a, 0xa9fe9df0a9e10544, 0xa9aac0c2a95c8895, 0xa8408e0ba8241f0e, 0xa7fbfac5a7e7b001, 0xa749762fa6437dd0, 0xa61d8fb7a4ccce1a, 0xa47e5dbea3b66a2d, 0xa37d2477a32c537f, 0xa2f5c851a2d267d4, 0xa273c305a210deca, 0xa1a00f92a0fded29, 0xa0931ee2a08835d6, 0xa0840e92a0718ff1, 0xa03d2e239fa84201, 0x9f48573a9e9bcc42, 0x9e58cb1b9e2516e4, 0x9de597b59ddceead, 0x9dc900349d4b2479, 0x9d3d2e3d9ccd1b88, 0x9c92f0fd9c6101ab, 0x9ba668b39a26c9ca, 0x99f21bfd997cf443, 0x996251da973571ad, 0x972f40689686d6f0, 0x967e80469648c5aa, 0x95f2a65e94ee1dcf, 0x94ee0dc494aaa33e, 0x94a14c66948571c6, 0x9471752e940a8214, 0x938c95e891f77e59, 0x91cdcb5b910f3d39, 0x9091f58b90905c7a, 0x907f1a608f5a73e5, 0x8f54e73a8f4d33ae, 0x8ed372178e418add, 0x8e02e5af8df44bf1, 0x8d5035df8d4f5d39, 0x8d2f15c18d14fcb8, 0x8c5d530b8c2e6461, 0x8b7badac8b3993f2, 0x8b1d41d28aa60255, 0x8a5f12fb89db9e3e, 0x897de61988de3bed, 0x881f23b487be0bad, 0x873e820c86cfcfb0, 0x85ab422b8598f25e, 0x853812b9850a1f29, 0x84c5565f8483c088, 0x83cee73e837b8592, 0x833c86ea83244e4d, 0x82552f0d8247daf6, 0x81f160ae81dd2bac, 0x81914ef481721a71, 0x81127ab4810f30b1, 0x8086d9c37fe3bbdc, 0x7f73170f7f3298b6, 0x7f30d2957e633976, 0x7de3f77d7dbd9446, 0x7d1965887d15eadd, 0x7c8fc9517c488780, 0x7c05394c7be9e2b1, 0x7bbf12a97b7f7b1f, 0x7b32a9b67a9bbd8e, 0x7a6722357a1dc1fe, 0x792417d17893b904, 0x7891c698782d8cfa, 0x77dd8477775bb761, 0x775390d37726b5de, 0x76dcc4ea7697dc95, 0x761dca7e75d97204, 0x7585691f7581ae65, 0x7540a9d774f491d7, 0x74ad7bf67492fe3a, 0x73c92a4873b10ef3, 0x725c3e3a71db6f4b, 0x71d1468c71caf142, 0x71a4657e71295a16, 0x71272d2a70f86861, 0x70da7bcb70a56014, 0x6fd5be806f677331, 0x6ed6fb806ea5c94b, 0x6e74c7ff6d8086f8, 0x6d647e016d1d86f9, 0x6cf603966ccd6a13, 0x6cbbccbd6ca1f93b, 0x6c76155f6c0b82bb, 0x6b9b7c796b3a83dc, 0x6b2517fe6b21cc59, 0x6b0729fb6a855ce5, 0x6a5b20c6691f6733, 0x68d93846686d6812, 0x686a53d36836962e, 0x680d37cb67271dd9, 0x65c355cc65a9b9a1, 0x654612b1651804cf, 0x64f496c663a7482d, 0x63837b7f6343f5a5, 0x63035d5c6296969c, 0x6293aeb8628524ba, 0x62657f0a62360c5b, 0x61fb255761bd420a, 0x61a49a2f6156e07e, 0x610d93356075c129, 0x5ffad3855f32739b, 0x5e789fe35e728e4c, 0x5e61181a5cd722e1, 0x5cc8f9bc5cb9d556, 0x5c9a6df95c0700b9, 0x5baf27bd5b85ef27, 0x5b19c5e85aa75253, 0x5a3c3cff59a7fc65, 0x591d6c465862a3dc, 0x5802a9cb57ec43f5, 0x57c248965745d112, 0x564b606b56037e09, 0x552af30f54f59acb, 0x54a8c962548f8b81, 0x52ee190a51f36123, 0x51a2456750a9b413, 0x5041a01c4fe37ada, 0x4f6b9ad34efb5783, 0x4ef43fbe4eacd036, 0x4ea0454b4e888e4f, 0x4e81346d4da40f13, 0x4d2ffa054d2ff78f, 0x4d14cb584cdf2697, 0x4be7ecf84b4110ee, 0x4b3d09d64ab127e6, 0x4a5a26c0495b1519, 0x492b16ce48b10c2b, 0x48503b13484e9f5a, 0x480b9e3348066714, 0x47a7c2454796412d, 0x478aaed2477bd34c, 0x475f59b44721d5dc, 0x471799ae4679a042, 0x464197c7463726bc, 0x4628cf4a4613d4c3, 0x45f730ae45e43713, 0x45d4a55345c18e7f, 0x45ab6c98458017e7, 0x45119c2543e018c6, 0x431996f542a4bdcc, 0x4267750e426554d4, 0x425a7ebc424f57f2, 0x41e387be41b4eac7, 0x41ab23384198480d, 0x4166b1f1415546e6, 0x4153876640c57bff, 0x40b8eafe40a59adb, 0x404c8b984039aa08, 0x4019ec7a3fd8b5a8, 0x3f75f43f3f5d7d76, 0x3e7389b93e6ab672, 0x3e2e2a653d95bed8, 0x3d7680b83d6cc8f7, 0x3d1d67d93ca46154, 0x3c94db593c633fa8, 0x3c4ad5093c0cb648, 0x3b4242203a5d8edd, 0x39b10b77390d46fd, 0x390006c6385904dc, 0x37dbebe137d737c6, 0x37b5b8c736a14271, 0x36433c7935f5b226, 0x34fc0ed33458d56d, 0x341c870933d534ef, 0x33b202c232950828, 0x32910f053256efb0, 0x3249af7931d8c388, 0x31b386ce313f8369, 0x30ff617a30fce989, 0x30148b4a2efc4d8d, 0x2e2894ce2da8f6fe, 0x2da27e202d81ba56, 0x2d12cf7c2cfead66, 0x2ced4f672ca151b1, 0x2c4620bd2bff7983, 0x2bdab7b82b8ffec4, 0x2a9d44f72a3d457e, 0x2a33f05a29aaf445, 0x299ba05b2940d175, 0x2900704028d1e96b, 0x2874e50e28584d8d, 0x283fe38b2775d744, 0x2736f82b26cb6309, 0x25655e2c24d9a777, 0x24c3add0245cc6e8, 0x2434632e2419f54d, 0x23574743234f86ab, 0x22f49cf822580618, 0x224c338022468c1c, 0x21e0601221c4bf06, 0x20eeec2d20b37a5f, 0x2066a8f61f3b27d4, 0x1f16839b1ef42048, 0x1e0b404b1d8f430c, 0x1d7bfd601d63e20b, 0x1d639e001d3555bb, 0x1cd2a3891c7b3180, 0x1c44f7c41b9034cf, 0x1b8e42631b69c586, 0x1b2a08c51b2142e4, 0x1ab1d8a019266578, 0x1915926f1896f60f, 0x185598c817b7c7ec, 0x1766f6f416fef082, 0x16e29e6216c5a613, 0x16ad8abe166e9fd5, 0x163fd849160afb05, 0x150a059614d7eb16, 0x1420c8c313ea7b7a, 0x13e2e576137eacb7, 0x137c6fb61328e542, 0x12d66fb712936e90, 0x126732c1124e4162, 0x1203a3a911cb3774, 0x118461b01183a216, 0x1177d1b21132d8ca, 0x112ac45f11041e13, 0x10ef8d1810cf7bb9, 0x109ba5200fc8b779, 0xfb848880f91cd90, 0xf1accaf0e9f97c6, 0xe0d37860dd30303, 0xd833cac0c99695a, 0xc7b17c20c65252c, 0xc140ec40bd7ac44, 0xb4dd03f0b16271c, 0xa2896060a252867, 0xa0a4fca09a6f5db, 0x8db476d08a9a710, 0x7e4457907df6a1b, 0x7ca95dc076537e1, 0x71f16aa06f8c405, 0x4f02a6c03e97c36, 0x395175a0387d723, 0x32113f102d3daef, 0x26cd1d0023d8924, 0x19f170d0158d350, 0x12e39e400b9ee67, 0xad17d7009c98ac]
  | 7 => fw [0xf9f4732ff6e2cd18, 0xf1b93a27f15a9558, 0xeccc6a08e61612bb, 0xdff60f8cd20b20a0, 0xca664d72ca197c09, 0xc0b1c395ba824ecc, 0xb7c00a99b7543a65, 0xb3db6919b28e1a80, 0xb17d68efad47ea6d, 0xaa6cc17aa749762f, 0x9de597b5973571ad, 0x9091f58b8b7badac, 0x7c8fc9517891c698, 0x77dd8477775bb761, 0x761dca7e71db6f4b, 0x6fd5be80680d37cb, 0x62657f0a5e789fe3, 0x5cb9d5564cdf2697, 0x495b1519484e9f5a, 0x477bd34c4613d4c3, 0x431996f5390d46fd, 0x390006c637b5b8c7, 0x3458d56d32910f05, 0x2d81ba562b8ffec4, 0x2419f54d22468c1c, 0x21e060121b8e4263, 0x166e9fd5019f170d]
  | _ => 0
def PT : ℕ → ℕ
  | 2 => fw [0x9320001c3, 0x20001d3300009330]
  | 3 => fw [0x62200, 0x3634200f630300e, 0x6303003934000243, 0x4200633030081312, 0x1d343007934100, 0x34100133420071, 0x3420039343001134, 0x1000534200773240, 0xf343000e334000, 0x9343020330401672, 0x4006e314001c343, 0xaf304004831300, 0x78341009b3030022, 0x3120049321019a20, 0x300f733001252430, 0x155340003d30300c, 0xd2140068324007d3, 0x3100d33420072304, 0x5420300a132001, 0xd7343003c3230010, 0x30400a1330004634, 0x10057340000a3140, 0x1e5343013d304000, 0x4342019d34001c13, 0x4300f5304015d314, 0xc6304017033000, 0x5c22300fcb030132, 0x3040100340015533, 0x17534300a13400, 0x165343019c343005, 0x5341003932000843, 0x20005931400f8342, 0xf2342000622100, 0x3933000fc6320148, 0x321010d34300c734, 0x1009b34101113240, 0xd2340003830400a, 0x6342001731400203, 0x14004700000aa340, 0x91343000b31000, 0xc334300bc3140054, 0x204007f342004761, 0x30046312003e3120, 0x6c3410047b01001, 0x5000008a343002d3, 0x42005332100a8342]
  | 4 => fw [0x10d35400ad501023, 0x4350021632100af3, 0x5202d7204040d240, 0x49521000ae35401, 0x34301fc324017c, 0x7430234340013b32, 0x500f6340005a2030, 0x531300be23100e, 0xc354003f34100903, 0x5100e63540034350, 0x8a353044135000, 0x89351008634300e2, 0x354007f3500043a4, 0x3007e35400da3350, 0xd933501cd305012, 0xd34200d335401b7b, 0x4001427430213341, 0xcd33500cc35100, 0xca35400c7353001c, 0x31300c2335007130, 0x5001b31500322020, 0x583510017342037, 0xa203012e72300e03, 0x24032033000b5335, 0xb4353010b34200, 0x44353004235400ab, 0x35300a935400a835, 0x3007d25000303510, 0x2e352009a331007, 0x730100bb32000273, 0x41001724203d3350, 0xaa205009335400, 0x91353001b3350354, 0x232008b354008833, 0x100e630200853250, 0x823540231203008, 0x35400ac21400793, 0x5201ac7410075354, 0x73351006c32500, 0xaa204006535400cf, 0x3530063353005c35, 0x4003032300563150, 0x543540053325005, 0x1354000d35000503, 0x5400473350045354, 0x6c351003d35401, 0x7c72300383540036, 0x353002e251000a30, 0x1002d31500043010, 0x23352009b351001, 0xf353046d340012e6, 0x240001230025a205, 0x15354014270301, 0x243500001240000e, 0x332017c721008334, 0x2000635400053520, 0x23350000354008, 0xe741007d23001417, 0x42006e352028f330, 0x336a20035123000, 0x5a353000e31401e1, 0x2100231204002f31, 0x401d3350012e7430, 0x2c82040142721004, 0x37410174250004f3, 0x24045e341049a350, 0x40342008021002, 0xdd2100415312005b, 0x73203ac31200f331, 0x5001430500303410, 0xd7341002c354002, 0x9353002f324036c2, 0x5037435004f1350, 0x2035201ba32000, 0x1533104c13510276, 0x224028370301c435, 0x101b934004623500, 0x27741006533102b, 0x9215016d330007d2, 0x40044c3410008343, 0x2bb305006b31200, 0x721203213050302, 0x34003863040419b4, 0x1005220104a43400, 0x14e325028e350036, 0xf35001af35001e12, 0x4003637130363612, 0x7c730011d30404, 0x2635102713500117, 0x205010434002fe20, 0x4025c10100a03500, 0x43a0303bf350002, 0xa3120125335000b3, 0x41008b31300ad500, 0x227232008434100, 0x17312028f35000e5, 0x32104b1350025ca3, 0x1018a330010c3240, 0xc53510273352040, 0x535200a630100ade, 0x202bf314041b350, 0x383350008170300, 0x2f3150094a13000b, 0x351020235100ad40, 0x1001f304008e7310, 0x18c20501fb24301b, 0x24200f53340261a, 0x2000e53010081743, 0xef20501a830201, 0x8620404a4350008d, 0x35100adf03026235, 0x100ae33100263030, 0x3512400279340034, 0xf312008172103662, 0x4042035303bd351, 0x46d350024534101, 0x1023101c72210043, 0x73101c3351006820, 0x5002c34102323500, 0x9c2050403315021, 0xf250009c204005e7, 0x2100043250053340, 0x3a214019022102, 0xb235003fb3510311, 0x330028035004f134, 0xb833004193130, 0x32b250045131300a, 0xdf1000ad10301b93, 0x500118352010b221, 0xb331037d34100, 0x437320027b410279, 0x33001c9340010924, 0x25ca2000adf230, 0x3f9324010d203003, 0x934100b234103c83, 0x5304fe3500237203, 0x107351000431401, 0x74300f534200f2, 0x352006135003b335, 0x304b134004563500, 0x23530400ade1300f, 0x42050048350004d3, 0x23004b332036d221, 0x1c9350002e23103, 0x9f354039e3510068, 0x2040067351028f34, 0x427350033b3510, 0x2e82500338341039, 0x135301ee30400fa3, 0x1401af3400124330, 0x413201002a33502, 0x772130385354001e, 0x33400ad40001d035, 0x1ba35003123510, 0x100b42001733400c, 0xb21500ad10100ae3, 0x5100ad4030186205, 0x12d351018533103, 0x6a35402fd33102fb, 0x3240320350036435, 0x3036031500843510, 0x3b834301fb350035, 0x3335008335003503, 0x52012ea0203b2352, 0x27f351034a35403, 0x4835402d6341024e, 0x2400245351033e35, 0x4002c30101ceb130, 0x2ca3420307621024, 0x4350004f313032e3, 0x54039835203ac342, 0x2c335102c235101, 0xb02027731302c8, 0x2050218b0302a534, 0x100a7351031e3510, 0x3c2350031a335002, 0x9212031433503e73, 0x4001c43130042240, 0x96302019271403, 0x8353030734301ef, 0x35000e0352046230, 0x4033b324025c6140, 0x4a214007020500a, 0xdf0202bc33102fd3, 0x5402973320327304, 0x2f435400adf1203, 0x2330302bc3510291, 0x33100cb21002ee35, 0x403e735000593500, 0x37214001e34200c, 0x824102e533502d72, 0x5029c3500035350, 0x8241027e35202, 0xd8354003c30501d3, 0x3400267251021f24, 0xb724102723420, 0x14b303007a31300b, 0x2351025f34102186, 0x24027d3500006312, 0xba213025035300, 0x3735002b1315024e, 0x3140000302005a20, 0x20279350049a3400, 0x72230011024101e, 0x6305030772000947, 0x320231341027b304, 0x7130400bb35001, 0xf63310307b420299, 0x35101b7b4300ad10, 0x23735300c43300, 0x2353140290354019, 0x26120441340040d2, 0x50028c35400ba323, 0x6a232026435001, 0xceb14015f2130228, 0x33101b760203ac35, 0x2011720200ac2150, 0x2ca30500b1351000, 0x3310000931500622, 0x2101ce6320217352, 0x214352003e23102, 0x6833502023520034, 0x23201f8341010734, 0x101f635101e83500, 0x1f5343025435401f, 0x3352040d2300218b, 0x20086305001b212, 0xad102019c74101, 0xe83510035340000e, 0x351028731301e535, 0x2003532002403350, 0x1410000366205021, 0x8634001b214003f3, 0x103213040186203, 0x228354028a35100, 0x7cb01021d354021c, 0x315026635004b270, 0x3019c73101ceb030, 0x20b3310123250009, 0x735201b432102312, 0x5005a21200fd251, 0x20035401cd34201, 0xfa35201e83400015, 0x30101f432501f235, 0x4010c35000ef2040, 0x19f34101ec335019, 0x2713032fa13041f3, 0x5001993520186341, 0x1e2354002c35101, 0x2d34101dd35401db, 0x32501da3150100b4, 0x3009635200ade230, 0x187324023234300a, 0xdf13009b350005e7, 0x3000ad5020176351, 0x229343035125001, 0x6735300ba31301bd, 0x354017a34100ade1, 0x1b831501b73430, 0x7c74001b3353041, 0xb30401ae32501433, 0x4100ad00001ab354, 0x1cb305007c72001, 0x4634201c33140001, 0x25001a3353010062, 0x10032205013c3530, 0x19f35300e4350019, 0x2712019b35401983, 0x54008d3410039312, 0x194335003935101, 0x2d35200ade12018e, 0x3530067314008100, 0x17ca02007c0000, 0xc63510062252012, 0xc3210168354010b3, 0x52005d35101c2343, 0x5e000004f31401, 0xf535003b83050043, 0x154353003033, 0x1014c335014b3540, 0x5f21501ac341014, 0x7325014335301243, 0x400027000009e250, 0x23433000da34100, 0x61340012933500ad, 0x402012635400d333, 0x1005934000e53510, 0xcb352023721200c, 0x5352011235402643, 0x400111325005e740]
  | 5 => fw [0xf0743, 0xef741009932600, 0xe423001537410062, 0x3030048b50008730, 0x1013635102123400, 0x14da010097331024, 0x8360009636100953, 0x1600d43510029a41, 0x109a02000825000, 0x9036500377150060, 0x240007b220008c36, 0x200e336002b93600, 0x8b3260036704001, 0xe260005833001f63, 0x600114603008a331, 0xc3730009023000, 0x9936001b4a200035, 0x340000a741004e35, 0x100be36300883650, 0x33a51014da03018, 0x33260224a0500853, 0x6500843650082365, 0xcd721013636101, 0x1f304006e3010110, 0x3400114615007d33, 0x602c435000483510, 0x11836200af343007, 0xc365007b36500463, 0x60007936500ad353, 0x7b230027c20401, 0x6532400173300041, 0x3410043330004035, 0x3007535400733650, 0xa75100b975401d, 0x8360007136500bd3, 0x300096350006f361, 0x1352004a33001, 0xa4350018f2600095, 0x306006d354000aa4, 0x10115361006b3360, 0x493300012a42006, 0x9361006832502242, 0x500366030067343, 0xe4240009f33200, 0x1d360004e2200066, 0x3160052301000331, 0x4f30100623650, 0x61361008e360022, 0xea300010320015a3, 0x2500602600018313, 0x280340005e36500, 0xc1f04005d3360191, 0x350022460301b323, 0x5b321017d3600, 0x1a353005a365003, 0x3b010043323008c3, 0x5300471010114605, 0x53316013f30400, 0x1035000573520027, 0x3020200350013920, 0x4004e336005f3500, 0x114a21004d354005, 0x4b30000f34101147, 0x2300c635202b7350, 0x37634004b32100, 0x4a365020f3600086, 0x321006c360008930, 0x1004533100493510, 0x493010027301007, 0xc342004136500403, 0x1600e73400009353, 0x1d5360021236001, 0xb4a30003f3540073, 0x313003b750000bb4, 0x10068703003a3650, 0x39336000134102a, 0x536000383650048a, 0x5000f930100fae01, 0x39250003531602, 0x246040034336028a, 0x340000a731007034, 0x3003136500303650, 0x107205002e354001, 0x1342002c363005f3, 0x4000b13040006713, 0x2d202009135201, 0xb4b3000483030078, 0x7530028363012ef0, 0x1002635400022300, 0x6736100f072300e, 0xf731002432601c22, 0x600054a500013621, 0x1be232002136200, 0x61353017b323000b, 0xb01000ba21000bb5, 0x10038330010b3620, 0x1d361001c365001, 0x2705001b365001a3, 0x62011c2050019260, 0xee340001733600, 0x91362005a3430016, 0x354001436300fb33, 0x13354028f6040, 0x10363000f36500f, 0x721000e316028f1, 0x1b57340072351, 0x8260014436200, 0x4c34302d4b010048, 0xa40000ba41004834, 0x1028fa51028e7040, 0x93600054753013, 0x4230000836500486, 0x1300073540041331, 0x2836000ce36000, 0x5410001a83010005, 0x3650004363004c33, 0x336501df3500, 0xb97140001365000, 0x336000e35001d32, 0x4001537250148331, 0xb5204003a33102, 0xb07500037352006c, 0x3500094635004875, 0x1004772401861000, 0x20a3400092312026, 0x2351013426001097, 0x14016936000a8743, 0x26331009435102, 0x8236000003510032, 0x3010109a01025fb5, 0x100c372101b4a400, 0x3b7510002330010, 0x360012775000a47, 0x5400223410029b31, 0x37732003675101, 0x2f2300033754020a, 0x360002f742021760, 0x500faf1201bd6040, 0x29753000036100c, 0x771501392050029b, 0x101e735002ae713, 0x11410001ef21200, 0xd3050054b500094, 0xb0100b434000fd34, 0x1435101bd1000, 0x1097130091342005, 0x301019835002382, 0x50012c350003ba40, 0x476140013b5200, 0x947540050351025f, 0xb4100dc21002c6b0, 0x1005a20600db3230, 0x34100d2350024, 0x234000323410037a, 0x100652200094b41, 0xd5a31001372300, 0x127430094a0302a4, 0xa4100c631202c120, 0x5000432000837320, 0x2a632501cd212000, 0x6212007332100312, 0x1001f13600094701, 0x2c4340006c34000, 0xd742003d35102a0, 0x3610212350003b34, 0x48750023d2500, 0xb7530260331000, 0xa75301adb4100771, 0x400323510124304, 0x78743019134000, 0x33a0100777320006, 0x7520047714029133, 0x6002333000ae3240, 0x75a41004d62302b, 0x1205017ea3000c63, 0x62001b32301bda30, 0x1ef2520075b0101, 0xb57140198340028e, 0x70500c1f13010632, 0x3015471502853650, 0x16b1010107204012, 0xee43005221200687, 0x4300fa4020047625, 0x1b0100014d23201, 0x2ef140172b510279, 0x365004c340000a34, 0x1024d32300477130, 0x1147030061360000, 0x435000fa743009b3, 0x1201547130035350, 0x1f931200f534101, 0x4673400376350198, 0x360022ea5001b5b5, 0x300e735001a17210, 0x83351016e70301b, 0xe3400017350026b3, 0x640048100003c250, 0x54743000ba5101, 0x6eb5001f9212000a, 0x351003024000f275, 0x402ac34102a03600, 0x18e31200ef75201e, 0xd212004c36000547, 0x40022e100018d351, 0x193721001670301, 0xaab0200b87410048, 0x741006e212016ba0, 0x1004775401df3600, 0x12e72301e7340008, 0x6304005472102017, 0x4016e7040218704, 0xb835102aa34000, 0x4c35000e920400fa, 0x50300fae3201b561, 0x30075b410037a020, 0x268360025a33600f, 0xd3600036a2101f7b, 0x510201a500201613, 0x127721001d35000, 0x3b74100e42600187, 0x721025b352003710, 0x3001430200433310, 0x12e1040037752006, 0xb314006a30300367, 0x4100c22300254326, 0x241260003371400, 0x2f10401df34000cd, 0x75400faf42002f73, 0x2029d74100133030, 0x23f7140029743007, 0x326000661501f36, 0x130054b4000faf01, 0x12e101012ef0402, 0x8a3300037a0300c1, 0xe41007c32000c375, 0x401adb5102246050, 0x1b56120217603027, 0x9332024636500367, 0x230067323016ba15, 0xb3330005a20402, 0xbf360024132600cc, 0x3500057324002f50, 0xfeb4101f7b410, 0x1062310274205027, 0x87210029b41005f3, 0x2300fea410016723, 0x12b05009f23000, 0xb8101019222101d5, 0x350000661400faf3, 0x2027874301b0b300, 0x1272301fb24001e, 0xa360025b36201b56, 0x1501d323000ff231, 0x14d615004931401, 0x7eb50000a33100ec, 0x3060001362003922, 0x172b0100a13600, 0x6a0200fd350026, 0x7721000b743000a7, 0x43017eb4001b2360, 0x1aab54004b21000, 0x6742004a3240107, 0x20600167210224a0, 0x4014d73402263310, 0x75a5100e0360000, 0x6612004530100fae, 0x3102823500012721, 0x172b41006034001, 0xed33100ea36002ba, 0x62401623120201b2, 0x1003d3610172a010, 0x1342400146714010, 0x35000fea5101a1b, 0x2500f27210091312, 0x20730400e030401, 0x34001bd6240254, 0x26000c1f41001d30, 0x402b062402163650, 0x21536200fa100007, 0xd220002a30200c1f, 0x102ca7540008240, 0x5f23000fae4000, 0x89361021922100fa, 0x40400d436000d923, 0x2002f10101aab030, 0x1bda52020f316002, 0x33230224204003b3, 0x5001722410094a41, 0x1d5361020936401, 0xb0621017d3500154, 0x614002e10001aa62, 0x1016e10000757540, 0x2043650187b25001, 0x932301ce35102b63, 0x620109614008d212, 0x19e361012436000, 0x7236100376320015, 0x22000bb221006532, 0x24734001fb3650, 0x2382600011334004, 0x860300fea2100547, 0x5000c172301f6336, 0x2b0743014d71400, 0xb8732012eb42005f, 0x3600114713012c34, 0xe920601466130, 0x7f30201b8350003, 0x834001bb35102307, 0x210174b5401f1362, 0xc410400c150400, 0x130200fa1010187, 0x74001b835101ec33, 0x601ea316003bb030, 0x12ef230054730009, 0x4a510224b3100f83, 0x500002323006b351, 0x5330301e335400, 0xb8b410176360028f, 0x6050110360003c26, 0x10910101bdb320, 0x1c634200c1e0401c, 0xf623003b703005a2, 0x5012ef030033b51, 0xa6203004d75401, 0x7ea4002bab050146, 0x21e75100af35, 0x1370301be3600, 0x20736001d836301d, 0x4221005832000e53, 0x50005736200c5360, 0x172b31006724300, 0x8f231020735001b5, 0x713022472400d5b5, 0x101cf35401f23620, 0x12ee0100f335101c, 0xe336018773001833, 0x1301cb36501b0b32, 0x1c9313006630601, 0x72a3100ec361008a, 0x3600141240019633, 0x101a43600201b500, 0x493610154714003, 0x7313000bb3100487, 0x400125240026d721, 0x1c032500cc36000, 0x323610013b42014d, 0x614001e205019e34, 0x101b834000361000, 0x1d53040287205024, 0x124001bb336022b3, 0x52011c20400d2330, 0x20a350012ee0401, 0xba362024735000c1, 0x10100faf4100cf26, 0xab3101b57120, 0x1e73600048b40003, 0x7613007571300013, 0x42009410100af340, 0x12c36001b233602, 0x4430400947410241, 0x25001ea350015536, 0x16754009a2600, 0x1af33600f3341004, 0x7b0100fae12017eb, 0x2001ac31302a4a01, 0x17a31401aa35400, 0x11206007710302c4, 0x36000ec3410054a4, 0xfa50101147050, 0x12e10200ba31201a, 0x433601d535100af3, 0x6001a132500e7360, 0xfae430075b5100, 0x1c340014da320183, 0x314003761401b4a5, 0x1cfb5201cf3210, 0x671500ab36200c, 0x1e4202b930400803, 0x20024736001c6361, 0xfea31009930400, 0x753010048350004d, 0x73000feb31007330, 0x3018d36500d23600, 0x9a2500083b51021, 0xd360023074001467, 0x120023230000ab51, 0x1b834100a470500, 0xfaf4001873250085, 0x340011535100c1f2, 0x3023823000ee3300, 0x2833000b430201c, 0x74100b435000fab, 0x430011340012ef42, 0x53360018120500, 0xa7360009473200d7, 0x31400c1e13000d70, 0x50037724017a3620, 0xc1f03003671300b, 0x8b51017836100f83, 0x6000067140096360, 0x2c1204017636101, 0xb0a3000123050129, 0x36000b870100d5b4, 0x1017225100c15010, 0x21e74100d324101b, 0x4b40002126001713, 0x6500d43310170336, 0xf2b5400c632401, 0x2e50001503310083, 0xb0100bd360003310, 0x10238240016c3210, 0x2f1030146713016, 0x936100ce350012ef, 0x4300f83400005340, 0xb8b01016732601, 0x6636500e536000fe, 0xb2102b1204003710, 0x1016535200023100, 0xc4000001b220020, 0xd74100c100000d5b, 0x31019f7210037615, 0x94751007031301, 0xc83500017340017d, 0x340004236000cf20, 0x50029a3101673500, 0x157365019f753001, 0x1240023073000543, 0x40015332500e5340, 0xcdb54015236100, 0xa926201bda32000d, 0x721011736000ea35, 0x14f354000ab010, 0x12e4020167360014, 0xb3650068721008b2, 0x60007f3520006723, 0x13b212009430100, 0x48b0300c1e0100d2, 0x34000a400002bc20, 0x50075b21000e3600, 0x2872040183343022, 0x4100008310100cc3, 0x4001153410116360, 0x1a035200f075000, 0xa4605013e3630102, 0x31201073410006a0, 0x1013a33600377140, 0xd4350000bb21010, 0x53510137362000f3, 0x1202412300134326, 0xc410300c110200, 0x4d721004a3500048, 0x7030211360012e50, 0x3028e100012c3630, 0x29a5100fc34100f, 0xae42004772301a03, 0x6200b436001aa303, 0x7f212012633601, 0x2536500366050121, 0x3400124362012333, 0x20122326012d3510, 0xba3100f5362003, 0x7734011f365011e3, 0x3602423600033614, 0x19330010422100, 0x3bb500157321010b, 0x31200bd340006936, 0xaa5100192300, 0x15733200b8751006, 0x72210164260015b3, 0x41005b2200048b41, 0x36705007700000, 0xd5a510075000004a, 0x34001c0731011e34, 0x101b4b2001103630, 0x10f36300c140100b, 0x333102ac34000061, 0x100be2140017360, 0x8c360010836501, 0xec314013f3050107, 0x365001372000ec35, 0x10037b5202b93500, 0xd43610105336011, 0xe361000030101293, 0x5000e030500a6304, 0x2c1206003773500, 0xba0100c93510083, 0x6140075b54014334, 0x100c15000094b510, 0x5031401a4340011, 0x7350010a36000fd3, 0x3600c535300c2343, 0xfc36500fb32600, 0xc13420224a030221, 0x20502a4b0100fc24, 0x2011035001363410, 0x837510068b2500e, 0x42500029a0102b12, 0x6007710201b3260, 0x1a0342020170300, 0x7510100d5b010114, 0x604008a35000f633, 0x6004d00000ab3510, 0xf3365023fb0100b, 0x8341000823000f13, 0x32003d314019f743, 0xa6324003b30300, 0xee36500ed332011f, 0x3310040260004800, 0x8a30400470000, 0x287206013425000e, 0x7336007135202843, 0x400054350017f342, 0xc140200fb36000, 0xa1010224203009e, 0x34200e331601cc32, 0x50205260004db540, 0x3b000022224000e, 0x13160152350014da, 0x2007021201b4b50, 0xdf316003700000, 0x6b01009931400da, 0x33600d9361003300, 0x36703003b7400, 0xd63610013b03002, 0xf000011734000d33, 0x650006613000ab21, 0xcf326005433000, 0xce33601b324000cd, 0x3540037b03000aa3, 0x100ea30400cb3360, 0x1ea340003bb4001f, 0x434200fb34000743, 0x420090331014b304, 0xc8365003536000, 0xe9205020110001c8, 0x360017f362017ea2, 0xd5a0100ce3040, 0x19250016823000c, 0x532600c335400c15, 0x3007031200bf346, 0xbd363004771502, 0x6e340013920600b7, 0x36500b531600b436, 0x10085341017f3520, 0xbd350028f60301b, 0xe35000b0240028e7, 0x3001600000d4304, 0xb136500b036500, 0xb520500af365018a, 0x36000ae36500ad36, 0x2006034200483400, 0x130000012000007, 0x42420121350000db, 0x5000ab4100a9336, 0xac25000f535202, 0x3d26000a731600a6, 0x365013826000a536, 0x5009a23000743610, 0x3660401aa703000, 0xd000013f360002f1, 0x2009a2400052312, 0x15236000ea35101, 0xb3250000b000000a, 0x16b54014335, 0x1009f36500060000, 0x19a3240199325001, 0x3b54007f31201293, 0x40003b1000071342]
  | 6 => fw [0x10, 0x3410009326000762, 0x30010b62000df540, 0x2a1000013650000, 0x8365000cb60001f7, 0x400187540016340, 0x26b600000b6500, 0x117510023b600017, 0x7540017360000eb2, 0x10721000f7430, 0x73650032605002, 0xe603000e742001c7, 0x50006b600005703, 0x27a60000636200, 0x2e1000009704000d, 0x75300163600011a4, 0x30f3200126040, 0x167430002606000, 0x27030019b5000187, 0x160030f020016350, 0x4a10000532600, 0x197500016b30001d, 0xa200004a300011b6, 0xd40500157210, 0x53400022a60000, 0x4365000031000033, 0x5400066210022a50, 0x18a21000df0500, 0x1134000067230030, 0xf13000c753000b75, 0x3002cb4000246500, 0x141030018605001, 0x4721000a7510010b, 0x600009b310029b50, 0x28f030028e0400, 0x1310400137320018, 0x7250029a20000230, 0x60009753001af020, 0x237050004a20002, 0x510000087430004a, 0x600007b62002d100, 0x7321000962100, 0x21f030027b400030, 0xe0400031040007b0, 0x4000b34000181020, 0x53600001326000, 0x9705002f00000237, 0x30029b600006b31, 0x77240035a4000, 0x1534000267030006, 0x753000ca500026b5, 0x29a60000b3500, 0xb7600008b50003, 0x5100002fb5400197, 0x300006a600012754, 0x21712002670400, 0x3370500193400005, 0x7510005b03001174, 0x1000471300037320, 0x10741000d504000, 0x1100000f70300007, 0x3000e732000a605, 0xd401002110000, 0x1ae300013101000d, 0x105002cb50000d74, 0x30021e5000326030, 0x4a400002753002, 0x5a040001b60000de, 0x3200051000026360, 0x365001810000, 0x1eb40002eb65000e, 0xb300002602001ea4, 0x1910000096060, 0xa604000d400000, 0x175400226040029b, 0x40000de15000b330, 0x305000028f2100, 0x2db65000c743000b, 0x7430029b30002cb2, 0x6000a74100227230, 0x1f606000d715002, 0x8f010000b100027b, 0x3000067040004b50, 0x9743001136000, 0xde52001ea50000b, 0xb600008723001af3, 0x1822100307130, 0x4b300034100000, 0xfb50002bb65000ba, 0x60000de430007714, 0x2ea60000e10000, 0x11350000d3010027, 0x2300000603000674, 0x300087210000a600, 0xd1020026100000, 0x8b40002700000187, 0x150028e03001f604, 0xaa60000072100, 0xfa50001eb600000, 0x100000eb400029b6, 0x5001ea20001a7120, 0x96040022703001, 0x97210021b3100057, 0x41001ae400024000, 0x27b65000310300, 0x474300057500018, 0x6150035a600011b0, 0x30021f1200076030, 0x25b650028102000, 0x2605002f62000067, 0x250019b300009724, 0xde02001f10000, 0x10b520011703000f, 0xb400029a30000274, 0x3000660500126060, 0x23b26000de03001, 0x27260027b200021e, 0x540021f51001db40, 0x7304000171400, 0x22b650007b510000, 0xb400024102002aa6, 0xde130027a200, 0xdf53000df03002, 0x37040010302000cb, 0x30000d4040005303, 0xd100002260300, 0x28f32000d4020001, 0x7040006100001a10, 0xbb300021f500, 0xb200021b54002, 0x8500001610000096, 0x500167300028f31, 0x9703001270600, 0x2c3260034a600008, 0x750002d240000310, 0x1002676000031050, 0x211010002704000, 0x96030020b65000c7, 0x61002c340000b762, 0xb360001976000, 0xa7620030f05001e, 0x2600007b210007b5, 0x20010603000a7050, 0x7410002100002, 0x8402002c36000097, 0x26001ea30001fb26, 0x1eb30000876500, 0x87300015b40001a, 0xf500029a50000bb5, 0x17705002c3300, 0xd714001eb16001, 0xaf1200077650013b, 0x5000067050021f31, 0x16721002850100, 0x1ae0200067620010, 0x713001af430019b4, 0x1db50000a7040, 0x10a50001db30002, 0x7240001a50000273, 0x6500276300001b50, 0x17760000d61400, 0x3500001ae540025, 0x365001af510016b5, 0x21f320021e520, 0x29a400005726001, 0xeb20001010000047, 0x6500066020003754, 0x1b000001a00000, 0x1db2000106040016, 0x7400007b61000ea2, 0x1db6500077040, 0xc6600025a50002, 0x332600053500004a, 0x50000df04000de05, 0x2f630000270600, 0x223650021401002d, 0x6400024b50001bb5, 0x4000a7130001a600, 0x1ab540017000001, 0x9b65001676000233, 0x6000151000006724, 0x7a50002a60500, 0xb500005b600001, 0x726002c740001070, 0x3000cb200021f430, 0x167500018b01002, 0xc100001b102001a1, 0x100017600017b62, 0x21502002135400, 0x2c760002a603000e, 0xa400012713000160, 0x3000972500193500, 0x326040021501002, 0x1e43003370300321, 0xca300010723, 0x25604002c73000, 0xf6030027b500011, 0xb5000203650015b6, 0x16b65000ba500, 0x27a500019740002, 0x8f040014000001da, 0x4000211040006603, 0x34605001300000, 0x1a400000a1000015, 0xb650010a62001f32, 0x60000740002d7030, 0x10b41002cb30001, 0x724000ca6000007, 0x650014b540008a30, 0x16b40001e31600, 0x1f603002d723001a, 0xe52001a331001574, 0x1860300141010, 0x1703000df32001, 0x3102000874000193, 0x3000337040008350, 0x11303002d60300, 0x337060008760000d, 0xf150018604000df0, 0x2000270500056030, 0x1a4010030e02000, 0xb100002da6000110, 0xb600001a50, 0x1db60001000000, 0xab6000186210018, 0x7240005b400022b5, 0x1b1000117400, 0x7b50001d365003, 0xe030027640000a6, 0x30012b260006601, 0x1eb50000160400, 0x340000ba30001f, 0x6050011b40002a71, 0x4002ea40000d0000, 0x11b62001ae50001, 0xb3540008330001a5, 0x2001a3540007b60, 0x1f7540010b6500, 0x346030030f030012, 0x705000fb65000136, 0x193650004b400, 0x301000027b60003, 0x5a50000de04000eb, 0x65002da40001a501, 0x21e02000772100, 0x21f40002a7130026, 0x714000bb40001e75, 0x3000db010025a600, 0x1af320004b20000, 0xd6150004b60000c0, 0xb000001b104, 0x7703001a10400, 0xa0000008b60000d, 0x1030011100001ae5, 0x3000270200326060, 0x1da500019b60001, 0x63650008000000cb, 0x61000bb620022714, 0x10704002da5000, 0xab620021e400023, 0x1000005a60000b74, 0x1d7430009b260, 0x7000001da30002, 0x9b20001536500221, 0x23760001e660, 0x8b65000600000, 0x3271300215000022, 0x713001c7530027a4, 0xc26000143540, 0x17b60001a731000, 0xdf430021e03000b7, 0x5000197420007b65, 0x15b500006b6200, 0x3b200008a500005, 0x7400002603002ea5, 0x2c35000187640, 0x16b60000d500000, 0x40000003000001a4, 0x30010a52000df42, 0x18623001570300, 0x5b5000141040033, 0x1000021f02001870, 0x500186060005b260, 0x131050012100002, 0x8e010010a600004b, 0x650001b200011760, 0x3b54001f71400, 0x163300010623001e, 0xa600007613000576, 0x28e0200123260, 0xd403002cb60003, 0xf040030e0500010, 0x8b30001a505, 0x31020002b0600, 0x11750000cb40000d, 0x6130015741001f71, 0x3002560300103650, 0x28f020016a60001, 0x2605000f365000b7, 0x300027a300007100, 0x28100001bb2000, 0x25b5200177030006, 0x703000df14000e36, 0x500066040001b260, 0x147310017a60000, 0x9100000d50200137, 0x4200171000004b10, 0xca20000cb5000, 0xa500035a30002e, 0x713001af40000d50, 0x3000972300126030, 0x8340000de14001, 0x7704002520400083, 0x60000df52002a604, 0x1d713001da6000, 0x19360000ca40000c, 0x361000b362001a40, 0x40008100001a1030, 0xa3620000000003, 0x46040000a4000186, 0x260019732002c750]
  | 7 => fw [0xf10000, 0xf430000e540000f, 0x5100000000000b54, 0x1010000f2100, 0xf200000e500000, 0x4010000f42000050, 0x35400005010, 0xe420000f30000, 0x1040000e530000f, 0x3200007310000403, 0xf52000050500, 0x50200004040000, 0x10300007210000e1, 0xf540000e430, 0xe300000e21000, 0x10000001050000f, 0x530000e410000f31, 0x402000040000, 0x75400005040000, 0xe400000f410000f5, 0xe200000e320, 0xf400000e51000, 0x503000010200004, 0x50000e520000e31]
  | _ => 0
def Z (s : ℕ) := bar 828 (Sgen 828 8 xsT PT) NN (idxGen NN HT) id poolT s
theorem z_0 : span (Z 0) 0 0 = true := rfl
theorem z_1 : span (Z 1) 0 0 = true := rfl
set_option maxRecDepth 1000000 in
theorem h_2_0_4 : span (Z 2) 4 0 = true := by decide +kernel
theorem z_2 : span (Z 2) 4 0 = true := h_2_0_4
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
theorem h_3_60_12 : span (Z 3) 12 60 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_72_12 : span (Z 3) 12 72 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_84_12 : span (Z 3) 12 84 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_96_8 : span (Z 3) 8 96 = true := by decide +kernel
theorem j_3_0_24 : span (Z 3) 24 0 = true := @span_join (Z 3) 12 0 12 h_3_0_12 h_3_12_12
theorem j_3_24_24 : span (Z 3) 24 24 = true := @span_join (Z 3) 12 24 12 h_3_24_12 h_3_36_12
theorem j_3_48_24 : span (Z 3) 24 48 = true := @span_join (Z 3) 12 48 12 h_3_48_12 h_3_60_12
theorem j_3_72_24 : span (Z 3) 24 72 = true := @span_join (Z 3) 12 72 12 h_3_72_12 h_3_84_12
theorem j_3_0_48 : span (Z 3) 48 0 = true := @span_join (Z 3) 24 0 24 j_3_0_24 j_3_24_24
theorem j_3_48_48 : span (Z 3) 48 48 = true := @span_join (Z 3) 24 48 24 j_3_48_24 j_3_72_24
theorem j_3_0_96 : span (Z 3) 96 0 = true := @span_join (Z 3) 48 0 48 j_3_0_48 j_3_48_48
theorem j_3_0_104 : span (Z 3) 104 0 = true := @span_join (Z 3) 96 0 8 j_3_0_96 h_3_96_8
theorem z_3 : span (Z 3) 104 0 = true := j_3_0_104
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
theorem h_4_372_12 : span (Z 4) 12 372 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_384_12 : span (Z 4) 12 384 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_396_12 : span (Z 4) 12 396 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_408_12 : span (Z 4) 12 408 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_420_12 : span (Z 4) 12 420 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_432_12 : span (Z 4) 12 432 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_444_12 : span (Z 4) 12 444 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_456_12 : span (Z 4) 12 456 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_468_12 : span (Z 4) 12 468 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_480_12 : span (Z 4) 12 480 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_492_12 : span (Z 4) 12 492 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_504_12 : span (Z 4) 12 504 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_516_12 : span (Z 4) 12 516 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_528_12 : span (Z 4) 12 528 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_540_12 : span (Z 4) 12 540 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_552_12 : span (Z 4) 12 552 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_564_12 : span (Z 4) 12 564 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_576_12 : span (Z 4) 12 576 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_588_12 : span (Z 4) 12 588 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_600_12 : span (Z 4) 12 600 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_612_12 : span (Z 4) 12 612 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_624_12 : span (Z 4) 12 624 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_636_12 : span (Z 4) 12 636 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_648_12 : span (Z 4) 12 648 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_660_3 : span (Z 4) 3 660 = true := by decide +kernel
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
theorem j_4_360_24 : span (Z 4) 24 360 = true := @span_join (Z 4) 12 360 12 h_4_360_12 h_4_372_12
theorem j_4_384_24 : span (Z 4) 24 384 = true := @span_join (Z 4) 12 384 12 h_4_384_12 h_4_396_12
theorem j_4_408_24 : span (Z 4) 24 408 = true := @span_join (Z 4) 12 408 12 h_4_408_12 h_4_420_12
theorem j_4_432_24 : span (Z 4) 24 432 = true := @span_join (Z 4) 12 432 12 h_4_432_12 h_4_444_12
theorem j_4_456_24 : span (Z 4) 24 456 = true := @span_join (Z 4) 12 456 12 h_4_456_12 h_4_468_12
theorem j_4_480_24 : span (Z 4) 24 480 = true := @span_join (Z 4) 12 480 12 h_4_480_12 h_4_492_12
theorem j_4_504_24 : span (Z 4) 24 504 = true := @span_join (Z 4) 12 504 12 h_4_504_12 h_4_516_12
theorem j_4_528_24 : span (Z 4) 24 528 = true := @span_join (Z 4) 12 528 12 h_4_528_12 h_4_540_12
theorem j_4_552_24 : span (Z 4) 24 552 = true := @span_join (Z 4) 12 552 12 h_4_552_12 h_4_564_12
theorem j_4_576_24 : span (Z 4) 24 576 = true := @span_join (Z 4) 12 576 12 h_4_576_12 h_4_588_12
theorem j_4_600_24 : span (Z 4) 24 600 = true := @span_join (Z 4) 12 600 12 h_4_600_12 h_4_612_12
theorem j_4_624_24 : span (Z 4) 24 624 = true := @span_join (Z 4) 12 624 12 h_4_624_12 h_4_636_12
theorem j_4_648_15 : span (Z 4) 15 648 = true := @span_join (Z 4) 12 648 3 h_4_648_12 h_4_660_3
theorem j_4_0_48 : span (Z 4) 48 0 = true := @span_join (Z 4) 24 0 24 j_4_0_24 j_4_24_24
theorem j_4_48_48 : span (Z 4) 48 48 = true := @span_join (Z 4) 24 48 24 j_4_48_24 j_4_72_24
theorem j_4_96_48 : span (Z 4) 48 96 = true := @span_join (Z 4) 24 96 24 j_4_96_24 j_4_120_24
theorem j_4_144_48 : span (Z 4) 48 144 = true := @span_join (Z 4) 24 144 24 j_4_144_24 j_4_168_24
theorem j_4_192_48 : span (Z 4) 48 192 = true := @span_join (Z 4) 24 192 24 j_4_192_24 j_4_216_24
theorem j_4_240_48 : span (Z 4) 48 240 = true := @span_join (Z 4) 24 240 24 j_4_240_24 j_4_264_24
theorem j_4_288_48 : span (Z 4) 48 288 = true := @span_join (Z 4) 24 288 24 j_4_288_24 j_4_312_24
theorem j_4_336_48 : span (Z 4) 48 336 = true := @span_join (Z 4) 24 336 24 j_4_336_24 j_4_360_24
theorem j_4_384_48 : span (Z 4) 48 384 = true := @span_join (Z 4) 24 384 24 j_4_384_24 j_4_408_24
theorem j_4_432_48 : span (Z 4) 48 432 = true := @span_join (Z 4) 24 432 24 j_4_432_24 j_4_456_24
theorem j_4_480_48 : span (Z 4) 48 480 = true := @span_join (Z 4) 24 480 24 j_4_480_24 j_4_504_24
theorem j_4_528_48 : span (Z 4) 48 528 = true := @span_join (Z 4) 24 528 24 j_4_528_24 j_4_552_24
theorem j_4_576_48 : span (Z 4) 48 576 = true := @span_join (Z 4) 24 576 24 j_4_576_24 j_4_600_24
theorem j_4_624_39 : span (Z 4) 39 624 = true := @span_join (Z 4) 24 624 15 j_4_624_24 j_4_648_15
theorem j_4_0_96 : span (Z 4) 96 0 = true := @span_join (Z 4) 48 0 48 j_4_0_48 j_4_48_48
theorem j_4_96_96 : span (Z 4) 96 96 = true := @span_join (Z 4) 48 96 48 j_4_96_48 j_4_144_48
theorem j_4_192_96 : span (Z 4) 96 192 = true := @span_join (Z 4) 48 192 48 j_4_192_48 j_4_240_48
theorem j_4_288_96 : span (Z 4) 96 288 = true := @span_join (Z 4) 48 288 48 j_4_288_48 j_4_336_48
theorem j_4_384_96 : span (Z 4) 96 384 = true := @span_join (Z 4) 48 384 48 j_4_384_48 j_4_432_48
theorem j_4_480_96 : span (Z 4) 96 480 = true := @span_join (Z 4) 48 480 48 j_4_480_48 j_4_528_48
theorem j_4_576_87 : span (Z 4) 87 576 = true := @span_join (Z 4) 48 576 39 j_4_576_48 j_4_624_39
theorem j_4_0_192 : span (Z 4) 192 0 = true := @span_join (Z 4) 96 0 96 j_4_0_96 j_4_96_96
theorem j_4_192_192 : span (Z 4) 192 192 = true := @span_join (Z 4) 96 192 96 j_4_192_96 j_4_288_96
theorem j_4_384_192 : span (Z 4) 192 384 = true := @span_join (Z 4) 96 384 96 j_4_384_96 j_4_480_96
theorem j_4_0_384 : span (Z 4) 384 0 = true := @span_join (Z 4) 192 0 192 j_4_0_192 j_4_192_192
theorem j_4_384_279 : span (Z 4) 279 384 = true := @span_join (Z 4) 192 384 87 j_4_384_192 j_4_576_87
theorem j_4_0_663 : span (Z 4) 663 0 = true := @span_join (Z 4) 384 0 279 j_4_0_384 j_4_384_279
theorem z_4 : span (Z 4) 663 0 = true := j_4_0_663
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
theorem h_5_984_12 : span (Z 5) 12 984 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_996_12 : span (Z 5) 12 996 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1008_12 : span (Z 5) 12 1008 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1020_12 : span (Z 5) 12 1020 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1032_12 : span (Z 5) 12 1032 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1044_12 : span (Z 5) 12 1044 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1056_12 : span (Z 5) 12 1056 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1068_12 : span (Z 5) 12 1068 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1080_12 : span (Z 5) 12 1080 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1092_12 : span (Z 5) 12 1092 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1104_12 : span (Z 5) 12 1104 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1116_12 : span (Z 5) 12 1116 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1128_12 : span (Z 5) 12 1128 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1140_12 : span (Z 5) 12 1140 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1152_12 : span (Z 5) 12 1152 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1164_12 : span (Z 5) 12 1164 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1176_12 : span (Z 5) 12 1176 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1188_12 : span (Z 5) 12 1188 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1200_12 : span (Z 5) 12 1200 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1212_12 : span (Z 5) 12 1212 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1224_12 : span (Z 5) 12 1224 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1236_12 : span (Z 5) 12 1236 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1248_12 : span (Z 5) 12 1248 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1260_12 : span (Z 5) 12 1260 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1272_12 : span (Z 5) 12 1272 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1284_12 : span (Z 5) 12 1284 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1296_1 : span (Z 5) 1 1296 = true := by decide +kernel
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
theorem j_5_984_24 : span (Z 5) 24 984 = true := @span_join (Z 5) 12 984 12 h_5_984_12 h_5_996_12
theorem j_5_1008_24 : span (Z 5) 24 1008 = true := @span_join (Z 5) 12 1008 12 h_5_1008_12 h_5_1020_12
theorem j_5_1032_24 : span (Z 5) 24 1032 = true := @span_join (Z 5) 12 1032 12 h_5_1032_12 h_5_1044_12
theorem j_5_1056_24 : span (Z 5) 24 1056 = true := @span_join (Z 5) 12 1056 12 h_5_1056_12 h_5_1068_12
theorem j_5_1080_24 : span (Z 5) 24 1080 = true := @span_join (Z 5) 12 1080 12 h_5_1080_12 h_5_1092_12
theorem j_5_1104_24 : span (Z 5) 24 1104 = true := @span_join (Z 5) 12 1104 12 h_5_1104_12 h_5_1116_12
theorem j_5_1128_24 : span (Z 5) 24 1128 = true := @span_join (Z 5) 12 1128 12 h_5_1128_12 h_5_1140_12
theorem j_5_1152_24 : span (Z 5) 24 1152 = true := @span_join (Z 5) 12 1152 12 h_5_1152_12 h_5_1164_12
theorem j_5_1176_24 : span (Z 5) 24 1176 = true := @span_join (Z 5) 12 1176 12 h_5_1176_12 h_5_1188_12
theorem j_5_1200_24 : span (Z 5) 24 1200 = true := @span_join (Z 5) 12 1200 12 h_5_1200_12 h_5_1212_12
theorem j_5_1224_24 : span (Z 5) 24 1224 = true := @span_join (Z 5) 12 1224 12 h_5_1224_12 h_5_1236_12
theorem j_5_1248_24 : span (Z 5) 24 1248 = true := @span_join (Z 5) 12 1248 12 h_5_1248_12 h_5_1260_12
theorem j_5_1272_24 : span (Z 5) 24 1272 = true := @span_join (Z 5) 12 1272 12 h_5_1272_12 h_5_1284_12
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
theorem j_5_960_48 : span (Z 5) 48 960 = true := @span_join (Z 5) 24 960 24 j_5_960_24 j_5_984_24
theorem j_5_1008_48 : span (Z 5) 48 1008 = true := @span_join (Z 5) 24 1008 24 j_5_1008_24 j_5_1032_24
theorem j_5_1056_48 : span (Z 5) 48 1056 = true := @span_join (Z 5) 24 1056 24 j_5_1056_24 j_5_1080_24
theorem j_5_1104_48 : span (Z 5) 48 1104 = true := @span_join (Z 5) 24 1104 24 j_5_1104_24 j_5_1128_24
theorem j_5_1152_48 : span (Z 5) 48 1152 = true := @span_join (Z 5) 24 1152 24 j_5_1152_24 j_5_1176_24
theorem j_5_1200_48 : span (Z 5) 48 1200 = true := @span_join (Z 5) 24 1200 24 j_5_1200_24 j_5_1224_24
theorem j_5_1248_48 : span (Z 5) 48 1248 = true := @span_join (Z 5) 24 1248 24 j_5_1248_24 j_5_1272_24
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
theorem j_5_960_96 : span (Z 5) 96 960 = true := @span_join (Z 5) 48 960 48 j_5_960_48 j_5_1008_48
theorem j_5_1056_96 : span (Z 5) 96 1056 = true := @span_join (Z 5) 48 1056 48 j_5_1056_48 j_5_1104_48
theorem j_5_1152_96 : span (Z 5) 96 1152 = true := @span_join (Z 5) 48 1152 48 j_5_1152_48 j_5_1200_48
theorem j_5_1248_49 : span (Z 5) 49 1248 = true := @span_join (Z 5) 48 1248 1 j_5_1248_48 h_5_1296_1
theorem j_5_0_192 : span (Z 5) 192 0 = true := @span_join (Z 5) 96 0 96 j_5_0_96 j_5_96_96
theorem j_5_192_192 : span (Z 5) 192 192 = true := @span_join (Z 5) 96 192 96 j_5_192_96 j_5_288_96
theorem j_5_384_192 : span (Z 5) 192 384 = true := @span_join (Z 5) 96 384 96 j_5_384_96 j_5_480_96
theorem j_5_576_192 : span (Z 5) 192 576 = true := @span_join (Z 5) 96 576 96 j_5_576_96 j_5_672_96
theorem j_5_768_192 : span (Z 5) 192 768 = true := @span_join (Z 5) 96 768 96 j_5_768_96 j_5_864_96
theorem j_5_960_192 : span (Z 5) 192 960 = true := @span_join (Z 5) 96 960 96 j_5_960_96 j_5_1056_96
theorem j_5_1152_145 : span (Z 5) 145 1152 = true := @span_join (Z 5) 96 1152 49 j_5_1152_96 j_5_1248_49
theorem j_5_0_384 : span (Z 5) 384 0 = true := @span_join (Z 5) 192 0 192 j_5_0_192 j_5_192_192
theorem j_5_384_384 : span (Z 5) 384 384 = true := @span_join (Z 5) 192 384 192 j_5_384_192 j_5_576_192
theorem j_5_768_384 : span (Z 5) 384 768 = true := @span_join (Z 5) 192 768 192 j_5_768_192 j_5_960_192
theorem j_5_0_768 : span (Z 5) 768 0 = true := @span_join (Z 5) 384 0 384 j_5_0_384 j_5_384_384
theorem j_5_768_529 : span (Z 5) 529 768 = true := @span_join (Z 5) 384 768 145 j_5_768_384 j_5_1152_145
theorem j_5_0_1297 : span (Z 5) 1297 0 = true := @span_join (Z 5) 768 0 529 j_5_0_768 j_5_768_529
theorem z_5 : span (Z 5) 1297 0 = true := j_5_0_1297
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
theorem j_6_0_96 : span (Z 6) 96 0 = true := @span_join (Z 6) 48 0 48 j_6_0_48 j_6_48_48
theorem j_6_96_96 : span (Z 6) 96 96 = true := @span_join (Z 6) 48 96 48 j_6_96_48 j_6_144_48
theorem j_6_192_96 : span (Z 6) 96 192 = true := @span_join (Z 6) 48 192 48 j_6_192_48 j_6_240_48
theorem j_6_288_96 : span (Z 6) 96 288 = true := @span_join (Z 6) 48 288 48 j_6_288_48 j_6_336_48
theorem j_6_384_96 : span (Z 6) 96 384 = true := @span_join (Z 6) 48 384 48 j_6_384_48 j_6_432_48
theorem j_6_480_96 : span (Z 6) 96 480 = true := @span_join (Z 6) 48 480 48 j_6_480_48 j_6_528_48
theorem j_6_576_96 : span (Z 6) 96 576 = true := @span_join (Z 6) 48 576 48 j_6_576_48 j_6_624_48
theorem j_6_672_60 : span (Z 6) 60 672 = true := @span_join (Z 6) 48 672 12 j_6_672_48 h_6_720_12
theorem j_6_0_192 : span (Z 6) 192 0 = true := @span_join (Z 6) 96 0 96 j_6_0_96 j_6_96_96
theorem j_6_192_192 : span (Z 6) 192 192 = true := @span_join (Z 6) 96 192 96 j_6_192_96 j_6_288_96
theorem j_6_384_192 : span (Z 6) 192 384 = true := @span_join (Z 6) 96 384 96 j_6_384_96 j_6_480_96
theorem j_6_576_156 : span (Z 6) 156 576 = true := @span_join (Z 6) 96 576 60 j_6_576_96 j_6_672_60
theorem j_6_0_384 : span (Z 6) 384 0 = true := @span_join (Z 6) 192 0 192 j_6_0_192 j_6_192_192
theorem j_6_384_348 : span (Z 6) 348 384 = true := @span_join (Z 6) 192 384 156 j_6_384_192 j_6_576_156
theorem j_6_0_732 : span (Z 6) 732 0 = true := @span_join (Z 6) 384 0 348 j_6_0_384 j_6_384_348
theorem z_6 : span (Z 6) 732 0 = true := j_6_0_732
set_option maxRecDepth 1000000 in
theorem h_7_0_12 : span (Z 7) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_12_12 : span (Z 7) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_24_12 : span (Z 7) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_36_12 : span (Z 7) 12 36 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_48_6 : span (Z 7) 6 48 = true := by decide +kernel
theorem j_7_0_24 : span (Z 7) 24 0 = true := @span_join (Z 7) 12 0 12 h_7_0_12 h_7_12_12
theorem j_7_24_24 : span (Z 7) 24 24 = true := @span_join (Z 7) 12 24 12 h_7_24_12 h_7_36_12
theorem j_7_0_48 : span (Z 7) 48 0 = true := @span_join (Z 7) 24 0 24 j_7_0_24 j_7_24_24
theorem j_7_0_54 : span (Z 7) 54 0 = true := @span_join (Z 7) 48 0 6 j_7_0_48 h_7_48_6
theorem z_7 : span (Z 7) 54 0 = true := j_7_0_54
set_option maxRecDepth 1000000 in
theorem h_8_0_1 : span (Z 8) 1 0 = true := by decide +kernel
theorem z_8 : span (Z 8) 1 0 = true := h_8_0_1

set_option maxRecDepth 1000000 in
theorem lower : ∀ t : ℕ, HasCircuitSize 6 fT t → 9 ≤ t := by
  refine prove_base 6 828 8 fT rowsT xsT poolT NN HT PT
    ⟨fun i => (0 : ℕ).testBit i.val, fun i => (3 : ℕ).testBit i.val, by decide +kernel⟩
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

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 12]⟩], 14⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18369900232523557544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_78171__k9

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_78171__k9 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18369900232523557544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18369900232523557544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_78171__k9.upper, PEqualNP.Outside.V_meta_78171__k9.lower⟩
