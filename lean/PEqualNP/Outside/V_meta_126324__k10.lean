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
namespace PEqualNP.Outside.V_meta_126324__k10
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
def fT : BFn 6 := fun x => (9165774124515262208 : ℕ).testBit (tableIndex x)
def rowsT : List ℕ := [0, 1, 1, 2, 3, 4, 4, 5, 5, 6, 7, 16, 16, 16, 16, 18, 19, 19, 22, 22, 23, 23, 32, 32, 33, 33, 34, 35, 36, 36, 37, 38, 45, 45, 45, 45, 47, 47, 47, 50, 50, 51, 51, 54, 54, 55, 63, 63, 63, 63, 8, 9, 17, 10, 11, 12, 20, 13, 21, 14, 15, 17, 20, 24, 48, 26, 17, 27, 20, 30, 21, 31, 40, 48, 41, 49, 42, 43, 44, 52, 53, 46, 13, 41, 44, 61, 15, 43, 46, 48, 58, 49, 59, 52, 62, 53, 31, 59, 61, 62]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0x798ed2ccc, 0x365be67f4b330596], fw [0xb55c230aa, 0x1863fff08c3f8618], fw [0xde177c0f0, 0x5f83f87ff03c07e0], fw [0xf55fe75aa, 0x9aefc07f00000000], fw [0xffe218aff, 0xe513ff80003ff800], fw [0xeffbbff01, 0x3ffffffc00000]]
def NN : ℕ → ℕ
  | 4 => 1
  | 5 => 127
  | 6 => 900
  | 7 => 875
  | 8 => 51
  | 9 => 1
  | _ => 0
def HTl4 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffff3d627e78]]
def HTl5 : List ℕ := [fw [0x81eb54c780433417, 0x7b995d437ac53e38, 0x7965b7c7790ec311, 0x76c7666275746d03, 0x74f5aaaf714eddc2, 0x70285e8469dbbc26, 0x695875ef681d51e2, 0x65e1475b65525ce5, 0x62baf67c61506193, 0x5fdbbc575f7af6b3, 0x5b6d639c5984958d, 0x58313e6a549d4f1f, 0x531335d652e6628d, 0x50490fc44e174244, 0x4bf463d747e5d4bb, 0x46c4b33d45ecebaa, 0x40bd86c03f7cd839, 0x3cfdf5573ce47940, 0x3cc930da3acb45eb, 0x38fba3423323e8b6, 0x325611a732453102, 0x3115dec930a4ad86, 0x2ee79f2728cb2d6d, 0x278770a92683d0be, 0x244e22272214bb2d, 0x21ed04e41fed50b7, 0x1fcd5e7e18a2212e, 0x1832e04d1613bb87, 0x14c0da7b13f24cc7, 0xf9ce8a90df0f1e6, 0xd8a17ae0c087ee7, 0xa79c35205867daa], fw [0xffffffffff416bd6, 0xfeb4edeafe8f647f, 0xfe1d117ffbcf5a98, 0xf5e8abe5f582b5ca, 0xf4c59112f3c52fb3, 0xf115c832eb5d2f2f, 0xeafacd25e4a6bcef, 0xe45f6627e415542b, 0xe1967149e07fa653, 0xdcbeeeadd97e94d2, 0xd700e14cd6deb887, 0xd6ddacf4d4cd3bd0, 0xd476471ad22eea6b, 0xd0fbc572d0dbf10c, 0xcc612a50c9e397e3, 0xc85e65b0c6ad371f, 0xc485cca9c465da70, 0xbe0f5d29bb434060, 0xbad4a454ba762cea, 0xb92326bdb850a9b1, 0xb71961acb435649b, 0xae4de696ae4b4e2a, 0xaa846d79aa4d26a6, 0xa829e066a5272231, 0xa4e9f262a1546fb3, 0xa13bd779a067d68f, 0x9e6154899dfd3e14, 0x9463274b93f47584, 0x9028776b8d88fcb9, 0x893f38e688f7e21e, 0x8886396e86ffe3f8, 0x84dc78ea8432b176]]
def HTl6 : List ℕ := [fw [0x125eb5c01233191d, 0x12293b4811b3b999, 0x118485eb11644bac, 0x11226cef10dd55aa, 0xfebbc6e0fb36d98, 0xf9cd84c0f84ef36, 0xf6317440eb5d8df, 0xe98c30f0e7b2db9, 0xdd03d280dc87e09, 0xdb431f30d0cbbf2, 0xcabaaf70c9dd719, 0xc7d36370c2d65b0, 0xc0820fe0bebe8b0, 0xbe5e28c0bd3cbd8, 0xb8c77480b7e4090, 0xb7a3b840b4dee80, 0xa50d73c099f743e, 0x907917e090607a3, 0x8f6a95208b4ca95, 0x88edb02086d73cd, 0x8694b4a06ca7c89, 0x5efce2005e14eab, 0x5baf772055e0809, 0x5555d3504aa52ef, 0x4793eea046ef1e2, 0x4264c670422c3de, 0x3df12fe032dad80, 0x278ce4602681ed1, 0x22f354a01ee198c, 0x1deefb801ae9b6d, 0x15e25e00133245b, 0xf1f71a00a018ea], fw [0x25e82f9c25e23931, 0x25129baf24d626fa, 0x248899ce244b7873, 0x23c198052394a632, 0x2312914f228264ed, 0x2280a4c222638ef2, 0x221fd237221c382a, 0x2214bb2d21f0ee6d, 0x217f15c9213fdff7, 0x205fc42920480fac, 0x201117f81fe2752e, 0x1fdd683e1fcd5e7e, 0x1fa24c501f848e76, 0x1f35424e1efaae08, 0x1e8f59fe1d3d31c7, 0x1cdd78331cb35159, 0x1c28bbf51c165861, 0x1b8f3bc41b6a76a1, 0x1acc581a1a46ea01, 0x19e15f4619a48762, 0x18f9696618dfad88, 0x18bf50d7181b247a, 0x18143f5e17ff8d52, 0x17c3aa5e179767d5, 0x17730b6c172f858d, 0x171ae4ee169a9662, 0x1609964815d49886, 0x154f77e214bdb34f, 0x146fd5d91456c23c, 0x1444230d13860ec0, 0x12aeb962128a0dd3, 0x1279ccda12793a9b], fw [0x3805074637d85491, 0x3787e7933727f112, 0x36cd129536c3c96b, 0x35fddb6435bdaa97, 0x3584cb913581e4bf, 0x352ea9cd3524c98f, 0x34d615b534a64808, 0x3487ec38342b44ae, 0x342b42a833b0ddbb, 0x33aaf64a32e83a13, 0x32940f7832453102, 0x3219b79a31bb68f0, 0x3198254f30e3c4a1, 0x30dc777d30cce7bb, 0x2fd744b52fb5044b, 0x2f5d06702f2b23dd, 0x2e332ec12d21ec98, 0x2d20f4da2c75d6de, 0x2c738f752c5931ca, 0x2b9791f22b5b3894, 0x2aee471c2ae26df9, 0x2ae1f3ea2ad9982b, 0x2ab4c8c82a975266, 0x2a8d74912a775fd6, 0x2a2e7a2f2a19ee14, 0x295c1e322857d162, 0x284ff5b72843f058, 0x27c1b89027bd1ca0, 0x277007b72769a25b, 0x270364fa26fcfc58, 0x26b35cfd26727d92, 0x26050e5b25f2e049], fw [0x4c551fb34c1b40cd, 0x4bf9a33b4b4c55b8, 0x4b42c7154b40053c, 0x4b0e09904a502715, 0x4a206c1549d3e41e, 0x49b8545f499fc396, 0x492f14ca48d0a5a7, 0x4880eabf48607f54, 0x48357d1b4773b02f, 0x4705db4e468f2c3e, 0x4680cc1c4622c8ce, 0x45c4396c45b4780d, 0x4567bfad44f5eba0, 0x43fb5e5843db6c1f, 0x43cdd5c9439aeb0f, 0x438dba9443388ab7, 0x41631ee140d5c6f5, 0x4078ff31403fe4f5, 0x4007a2a53f4d2145, 0x3f2fd9be3efb7b2d, 0x3ef2d8663e123fad, 0x3e0110d73d9b11a4, 0x3d516aaf3d037c35, 0x3cd6e0213cad7ef7, 0x3ca64cb33c684714, 0x3c24a9de3bc807c7, 0x3bb7b03a3ac7c83b, 0x3a8662a83a807173, 0x3a6dc8a03a2bd3ca, 0x39dd4d2f398c2c9b, 0x396f4dc138fba342, 0x3892befa38466948], fw [0x5d4673c15d161f76, 0x5d07a4c55cb0d056, 0x5c4bb6a25c3c3d69, 0x5c045fda5bfd5837, 0x5ba339195b943972, 0x5adc29ef5a9a6e3a, 0x5a98b1fb5a81d2c9, 0x59d3b85c59bcad86, 0x59b5fb8859b39ed5, 0x59876be659613a29, 0x595740ec585a10b0, 0x57ff38895741afde, 0x570fd17d56f468d6, 0x56b6023d56951d60, 0x56533ea35626bd19, 0x55fe8d1655c3c4dd, 0x552112f85488e327, 0x5401c94052fc7c17, 0x529b05b452418678, 0x522df341521d21e2, 0x52149e4851f065e4, 0x51d9404c510b06cc, 0x506e0a7350174254, 0x5012e4284fccb3f9, 0x4fbfae104f967763, 0x4f729e554f604f93, 0x4f1d2e0b4ea5daff, 0x4e77abdd4e335253, 0x4da19f524d90608f, 0x4d85574a4d66437e, 0x4d59baa74c805a81, 0x4c76c9f04c723583], fw [0x6e36d0aa6df1c221, 0x6de150e36da0b9a4, 0x6d80c76b6d3970a3, 0x6c3b63f96c2dce0c, 0x6b8ad0616ad2c0de, 0x69d78d506923432c, 0x67ff44f467df5722, 0x6798e57c6773537e, 0x66baeda86615cece, 0x65bdf3f065b623ae, 0x65690f666544a231, 0x64d7a09464b958fc, 0x64b58cf864987728, 0x64828e7c645b255b, 0x6415e18e63e5b13e, 0x638ae5da63511aa4, 0x63389ea2630cd164, 0x629043e562224877, 0x620e49e761ee1b4f, 0x61c71e706195008f, 0x613b7ca1610c02f8, 0x60c442346070ab97, 0x604d2d706010d9c6, 0x5ffd29ce5fe63455, 0x5fd18d2b5f9c9eda, 0x5f8dd0705f740499, 0x5f3a09965f22f9f9, 0x5f05a1cc5ef169da, 0x5eee9c745ebe3426, 0x5daa22b55da7464c, 0x5d96b9535d96b2a9, 0x5d8a307c5d505196], fw [0x84111ee983bffb54, 0x8343116181d699f4, 0x8185b2008136ec53, 0x8081692f805f9a34, 0x7ff899ef7ff01dd7, 0x7fb82ba87fb14327, 0x7f7b713d7e1d6ee5, 0x7d92a32e7d39aa37, 0x7cfcb0717c3f4c0b, 0x7b789c017abac755, 0x7a8c26e479f1c6a4, 0x79e0f26079b51975, 0x783ac66c7835c674, 0x77e3e84477d4e648, 0x7751c1787746fa9e, 0x772143777674b885, 0x760e5bfe75ee69c5, 0x752c72d2750ceef7, 0x7508166974909442, 0x748f0e177481c162, 0x7460f1657448e2f0, 0x73f872bb73d21dad, 0x7374544b73406338, 0x72db4cb472c8f866, 0x7252be4c724f8959, 0x7230958771f79445, 0x7075c986701f18d0, 0x7002717870020300, 0x6ff544eb6fc8241a, 0x6fbe46456f80cd52, 0x6f641e206f391111, 0x6ec9a1406e9c4de6], fw [0x936c0f3393642407, 0x93264317931f009e, 0x92b9d48c91c04aa0, 0x91509d2891491a26, 0x91252ea0911d095d, 0x90feeef090954169, 0x90391f91901e182a, 0x90159ec48fef7041, 0x8fcd274e8f1861c4, 0x8ef531558ebd03a4, 0x8e9d7f4c8e772813, 0x8e743b038e2d37d2, 0x8e118dd68dde5903, 0x8da172608d668390, 0x8d62bad78d3aca5f, 0x8d3207e68d304126, 0x8d12d2bc8cf1f797, 0x8ce2afc98c95561f, 0x8c8100788c560a04, 0x8c36ad028c1ee545, 0x8b9eaa2b8b99546d, 0x8b3fd3378ab15e44, 0x89ef54fc89c993fc, 0x899ab2ca893f38e6, 0x88663c498825ec0d, 0x8821250487db137e, 0x87cb7d378741e257, 0x873c8e5986c2bc9d, 0x864977f3855e6f34, 0x8530879884c75bdd, 0x84a965148481853b, 0x8473638a84270c98], fw [0xa92ff832a8f8ce9a, 0xa8dbf4a9a8c82874, 0xa8716322a840bf17, 0xa82046d7a75a90ab, 0xa737fe7aa71547ed, 0xa6b171eba6914165, 0xa686957ea5f96268, 0xa4fe80d2a4865ce9, 0xa449e4b6a3fd8db6, 0xa39e1959a39d0124, 0xa37402c0a26448ae, 0xa2564052a1388b5f, 0xa134d628a0d40acd, 0x9fb29ce39f6f60f8, 0x9ec442fc9e96b7c9, 0x9e8812a09de5fe10, 0x9d9325d59d360276, 0x9d1112639ce5be84, 0x9c7cdca99c161feb, 0x9a8758d49a8172ee, 0x9a43cd8f9a324f15, 0x9a09ac3b99b9b4db, 0x99374bf998612791, 0x9805f4c697efd102, 0x979f9ac897924a65, 0x978943659772582c, 0x9741678b972a1ad6, 0x97213798961377fe, 0x95a87453959de380, 0x95017fca9463274b, 0x9444a01594366c25, 0x942da04c936c8b4f], fw [0xbb1f3b79bae935a6, 0xbae0e71eb991c319, 0xb97be2d4b95fa627, 0xb929446fb8b313a9, 0xb8890e6db87134ec, 0xb863cba3b842da98, 0xb7e7547eb7b6e922, 0xb76f925ab721d1e7, 0xb70bdedcb6c1b73a, 0xb69ce17bb644c9d8, 0xb6409eebb601f243, 0xb4b4f8d7b4a2ef05, 0xb49383c6b44be98a, 0xb3b003c5b3339077, 0xb26de584b26d9c28, 0xb21d8646b211e3b7, 0xb1fd0c50b1398e21, 0xb1164a08afd68e54, 0xafb5afa1afa5a0d4, 0xaf169ff5af089bb8, 0xaee9532eae7315fc, 0xae279a38ade53082, 0xada00d70ad95774a, 0xad40c455acf94572, 0xacbba013acaa2199, 0xac700300abcdac4a, 0xabadc9e8ab1fbf93, 0xab0eb7ddaaeec5a4, 0xaadc479faad1e396, 0xaa7fe0cbaa537364, 0xaa00432aa9ea2ab0, 0xa9df2fe6a9b8ec62], fw [0xca0cdd9cc99cfd53, 0xc98699fec94b37d9, 0xc9352fd2c9235a85, 0xc8bc9c5cc8bbe33f, 0xc856e2b0c810f0eb, 0xc77ad93ec758fd35, 0xc6d74f45c6b84e29, 0xc6ad371fc6a5aefa, 0xc64969cbc612f4f1, 0xc60d9b50c5d7ffce, 0xc59f2652c57a28de, 0xc5627d54c5397b70, 0xc52477b5c4e56eac, 0xc4843868c465da70, 0xc42c4030c3a8511b, 0xc383f8dcc3765f9f, 0xc34a6a01c3263438, 0xc2f21ec1c280c323, 0xc26b89dec22d8225, 0xc21b2017c217202f, 0xc1ef8374c1ba9523, 0xc0aefa6dc04cf50f, 0xc027b7b6bfeaee5c, 0xbfa826c5bf798136, 0xbf0d36e4be69aceb, 0xbe0d7c49bdfcdbc7, 0xbddbc771bd9470a9, 0xbd669828bd3d616c, 0xbcdd7ba2bcacbb50, 0xbc3ac1f4bc0252a2, 0xbbfa1cffbb4db85e, 0xbb4b5ec7bb3f2db2], fw [0xdaceb534da94ad10, 0xda88c36fda53bcbd, 0xda3be121d9cd7328, 0xd9c725bfd96d49b1, 0xd9360406d8fde995, 0xd8c3be9ad86844e8, 0xd84fd252d80c600e, 0xd7c02271d7260cb2, 0xd709c88ad6ec9289, 0xd6ddacf4d6b68ce6, 0xd69fb7abd569f145, 0xd5485a55d541fa2f, 0xd5003cabd4cdd860, 0xd470b495d423eb8a, 0xd3e58202d3d8c6f0, 0xd366d543d2f54506, 0xd2b94581d2b81f67, 0xd2968ee3d25bf437, 0xd2479604d23d0f19, 0xd2259f3fd21ff949, 0xd21b4302d1e61a63, 0xd1dc3c8ed1b32eab, 0xd1298f3bd0f1adbc, 0xd0a07891d06b777b, 0xcf9ebdb4cf5fab62, 0xcf25f083cf0c687f, 0xceaef16dce307c6f, 0xce165a57cdc1e3e7, 0xcd970dfdcd2b32e1, 0xcca9dbb0cc7a5e1d, 0xcbcbdba7cb96d408, 0xcb495fbeca5c8e6b], fw [0xee7ad2e5ee6512d1, 0xee2993b4ede34a33, 0xede16ec8ed692199, 0xed0c7f94ed09c2fb, 0xecd26b9decc7b092, 0xec0ab894eb2072c2, 0xea843292ea5cb55e, 0xe940eb7ee92e5f6a, 0xe89dcd0de88dbdcc, 0xe85cab7de84a45d8, 0xe7d8dd3ae7cd5832, 0xe76e4163e74640d2, 0xe71da288e6ba9ad9, 0xe646611de602e929, 0xe578d02ae5311805, 0xe526e4b4e50e6167, 0xe506ffc6e4a6bcef, 0xe4a01e97e38d7016, 0xe34e819be3131e9f, 0xe2915921e26cf1e9, 0xe25ea004e2346b59, 0xe21d6acae2169038, 0xe1cf3970e1a879e3, 0xe16f5c13e145fae9, 0xe0fd6f9de0d8999f, 0xe07cc019e022b59a, 0xdf514e01df1141b1, 0xdef230a1debb7d6b, 0xdebabdb7deadd195, 0xdd864109dcd8ebc3, 0xdc65befbdbfe6c82, 0xdba8b2ebdba57447], fw [0xfd1514b6fca23e8e, 0xfc7b351dfbd7ab24, 0xfb49c5aafb0eeeed, 0xfaecc628fa970908, 0xf9d53c1cf9904e75, 0xf93f2de1f90268fb, 0xf9020020f900125e, 0xf8db4971f8be33a1, 0xf88454bbf87abbad, 0xf8765df9f80bf1f8, 0xf7e7ea26f79eb738, 0xf77da3f4f7757afa, 0xf73d0f4ff6bf4097, 0xf65f985cf63cf80c, 0xf5eedcddf5b0d8d1, 0xf58a057cf5068665, 0xf4e9feadf4d67288, 0xf4b82e7cf498990d, 0xf490c136f479dd15, 0xf40c37dbf408c6cb, 0xf3831b65f3697c22, 0xf3040058f2dd8aac, 0xf29d67bef2328066, 0xf1febf70f1eb1d97, 0xf1844b4ff17afc07, 0xf14939def11109d9, 0xf1090f74f102ae81, 0xf0fafd2cefe2fdb8, 0xefd8812eefb2f69c, 0xeefa72f5eedaf36d, 0xeec296deeebef5a2, 0xeebb51d2ee8220df], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff81957ffeb6aba0, 0xfeaa9a66fdeb22d4]]
def HTl7 : List ℕ := [fw [0xf9cc7190f990e91, 0xf3c020e0f23826f, 0xed8368d0d2340e1, 0xcabaaf70c6cf05b, 0xc5682d80c22fd8f, 0xc08d8eb0c0820fe, 0xbed4e720bc4d37a, 0xbb4f9020b7a3b84, 0xb1185020b102345, 0x9d8d7ab09810468, 0x93f25ab09332de3, 0x901215008ca2853, 0x8b4ca95089f6d8e, 0x83e91920821dfde, 0x7c0aa8507bebe9b, 0x79b7dbc079469f4, 0x77c8fbc06bd5b77, 0x69a032c067764c7, 0x661b62806203d8a, 0x5e14eab05972ed5, 0x5555d3504b91e0c, 0x4aa52ef048ae9a7, 0x46615c30452a67d, 0x3b6829603b55b35, 0x3a15aa80361cfa1, 0x25e83f401f425bc, 0x1debfaa01ac63e1, 0x1605750013fac7d, 0x133245b00d4776f, 0xd0844000818e92, 0x58d5470056a0f0, 0x4ff89300003b32], fw [0x23a6d5ae2389155d, 0x23758e2723708d24, 0x235bb8b7232cf07e, 0x22edea0822e139d8, 0x22638ef22214999d, 0x219b54f321842999, 0x214a421920fbbfc1, 0x20dc52d4206cae73, 0x2027fade1f848e76, 0x1f78e9981f4579d0, 0x1ee4c2df1ebdbe40, 0x1eb84ab21de6675a, 0x1d418fe41d3d31c7, 0x1c8c16661c846b9f, 0x1be3e5611b8bb19a, 0x1b49ee971b41fad7, 0x1b10d76c1a985cc1, 0x1a39c8ef19fcea83, 0x18ff0f0d18e307c7, 0x18c97abd18150f7a, 0x17f26c4016ca7901, 0x165f8fa71649df24, 0x15ab3b31158909ad, 0x158412a715813168, 0x14bc19f51456c23c, 0x1424366513f10b5e, 0x12fc7aa912ac2c24, 0x1274bd4611e423c8, 0x116ec3aa116adf1e, 0x11568c6311226cef, 0x10b51dfa10b11331, 0x107e135310761784], fw [0x35a3fb423599ae3e, 0x353a75f735009711, 0x34798abc33d448e8, 0x33c17b3933abaee0, 0x3385524c337c224e, 0x333e5b293324d5c9, 0x32f2b21132e480f7, 0x32b93a62329e7d16, 0x32453102319b15f1, 0x3140d908311f55fd, 0x30a6e58630442422, 0x2fb5044b2f603d21, 0x2f37ce0a2f2b23dd, 0x2f0275d32ec46945, 0x2ebe684f2e7fd719, 0x2e5ee4dd2dac96be, 0x2da6ebf62d86739e, 0x2d159f1f2ca27a28, 0x2c770ba02c5931ca, 0x2bf2a0fc2b414d41, 0x2a8114962a775fd6, 0x2a6a3ec429c90513, 0x29c27ff928da50cd, 0x2874c9f92864afbc, 0x282e299028198761, 0x27fd47da27774772, 0x260634bd25fc272d, 0x25c58392253ea554, 0x253a70fd250d3a9d, 0x24ec8fca24e5be08, 0x24d9290a24c30037, 0x245dcdd2245187bb], fw [0x4892a155484c2172, 0x48357d1b480da93a, 0x479c0753477dbe0a, 0x46c4637c46c1c16c, 0x46b95995466f1f89, 0x464078f04622c8ce, 0x45d5762245310ce6, 0x44e9b61e4427c2da, 0x440c479b43f082cf, 0x43db6c1f43a8ea51, 0x43a245cf435a63ee, 0x43434fef42ce7278, 0x428ff96841f21898, 0x4123596e40c8446d, 0x3faaeb8a3f9d4965, 0x3f2e64f93f1b4a2b, 0x3eeede243edbfcbf, 0x3eb04cee3e7a1927, 0x3d7775ee3d62be28, 0x3d516aaf3d3eed71, 0x3ca64cb33c398f03, 0x3c224cff3c2120b6, 0x3bf77c753bc807c7, 0x3b8f09e03b522351, 0x3af790c23ac7c83b, 0x3a46b36a3a1d5240, 0x39ae7b6238b6de75, 0x38622b80378b3143, 0x374d483536b2b9d0, 0x36a0bc50368f73ff, 0x366f81c6363748e9, 0x361aced135f3d0f5], fw [0x5ffd29ce5fdca435, 0x5fd18d2b5fc92e75, 0x5f289cc55ddaacac, 0x5d8a307c5d66d685, 0x5cd611b85c59aa8f, 0x5c4bb6a25b934ffd, 0x5b7731275b44cf47, 0x5b3269c95b068c9c, 0x5aff0beb5a862f91, 0x5a85f2bf59714b1b, 0x596923925951e39a, 0x594c0dc2593cb76e, 0x584de41d58395049, 0x580f24d358044029, 0x570a86eb56bafa6b, 0x569f955e56951d60, 0x56533ea3561efb81, 0x55d1115c5577d8ce, 0x54f4f64a53da16a5, 0x521746ea51b4fe6b, 0x5153cf435110aa4b, 0x50673f6b4fe60d46, 0x4fa182794ef43905, 0x4e9b82324e482867, 0x4dddddbc4d9eaf40, 0x4d703f964d6f6346, 0x4ceec9694cc09eb3, 0x4c551fb34c0fe829, 0x4bd7e8a64ad616c7, 0x4a5e3f3449bcafd0, 0x499fc39648e7544a, 0x48afd88548991f13], fw [0x7252be4c71e814a6, 0x71b0470b7174511f, 0x70527f30704033b3, 0x701f18d07004d888, 0x700203006fc8241a, 0x6fbe46456f93baa1, 0x6f50d4b66f4e12dd, 0x6f229da76eaed741, 0x6e8078ba6e354aa5, 0x6e2b14ba6e0b2281, 0x6d93d6906d80c76b, 0x6d2e198e6d09d80e, 0x6cdeb3486ca43920, 0x6c6e8cf56c677a92, 0x6c2dce0c6b6e878f, 0x6b51242c6afcda21, 0x6a5890636a1603c8, 0x69ed394169d2470d, 0x699a8605698e9f86, 0x6982596f6942a4b1, 0x69293cba691ff5ba, 0x69068f4c68f6875f, 0x684a468f67f07519, 0x67a34f0d6744a36a, 0x66e7ce6066840c0c, 0x65d478df65c7a84b, 0x65256c1f64b958fc, 0x64281d3a6415b046, 0x631239aa62cfbd4c, 0x628be9ca628b7b03, 0x620e49e760e4edc2, 0x60bb8c9860029437], fw [0x827a3d1182580b34, 0x823de91c81e6a5b1, 0x81deab9581a4c6f4, 0x816a60b78146d49a, 0x81284e2981242d17, 0x8110440880e6e4bd, 0x80ae7fd880ac8b2c, 0x8082f5058057ae70, 0x80354e5d802e1868, 0x7ffa99377ff899ef, 0x7fcc57b37fb14327, 0x7f8fd1dd7f702041, 0x7ef4eb717ef10bb7, 0x7edf4d167ec8e759, 0x7ec813957e037b19, 0x7dc474a37db8cdce, 0x7d5ff1207c9c6332, 0x7c62dd537c606866, 0x7c46b61d7b0c46f4, 0x7b00fe107ad4ccf6, 0x7aca7ff27a93b21f, 0x7a6a50f57a550683, 0x7a193fe67a0c9ab7, 0x7993133a79411d0a, 0x7911094078e86f4a, 0x7840dd7e7835c674, 0x77ef6e2977d3c4e2, 0x76f649a476ce2b24, 0x767854e675ee69c5, 0x75081669747c1814, 0x747aa32a732fbe45, 0x72eb7bcb72919fbd], fw [0x9628adec96128a63, 0x95723e629542cc12, 0x95131aa69428f8a4, 0x93ebd11b93cc53e6, 0x93c83af993343572, 0x932ae1b393201dff, 0x92f7eb6892cf80f4, 0x92ce8a3e92282709, 0x9223da9a9222d457, 0x91ef5e8491e19bf5, 0x91475e5f9145b156, 0x9140b9dd8fb9390c, 0x8eb24d608e2adc71, 0x8dbb0b928d5fd238, 0x8d5f438a8d0f80b2, 0x8cccd9078c88350d, 0x8c3560208b4fb514, 0x8b34dab88b23157c, 0x8b0132368ac82403, 0x8a8a490e8a60e7e4, 0x8a58565189ce34f6, 0x89953dbb88fcd73a, 0x8868a52a88663c49, 0x88213dcf87643c1d, 0x87586746870a8613, 0x86f275ae86ca81cc, 0x868d77a5860bf99c, 0x85b7229c85ae925e, 0x857157e7854ae6c7, 0x843a2b6f84328fe6, 0x8419c11183b94b3c, 0x82e212ba829f0b1f], fw [0xaab0979eaa578594, 0xa9ea2ab0a9c2fac6, 0xa98cdb84a94c0062, 0xa8d74fdea8a9d7c7, 0xa89d7ff9a8351a39, 0xa82046d7a78000ab, 0xa74f032fa73606fb, 0xa6b34e1ea6b0a2ea, 0xa68f15baa5a76e36, 0xa5a2b437a59dcf5f, 0xa469463ba4596e79, 0xa3fe2b78a39d0124, 0xa3874ec5a335a684, 0xa2c3ca45a2326e3f, 0xa1611083a137b534, 0xa10cd46da0ee49d5, 0xa0c917b0a0c76c2f, 0x9fc288169f86a9a2, 0x9f7d15dd9f0d293c, 0x9ef1b0ee9e56c68c, 0x9e2173609db101ec, 0x9d4aa26e9d3ff687, 0x9c0c4ca49b70a121, 0x9b69b1019b538b51, 0x9b19ac6b9b0345bf, 0x9ad4d4be9ad2f174, 0x9acbf2af99b9b4db, 0x98f36e2998beb299, 0x988d780f9854aea3, 0x9772582c97213798, 0x970b6c2b96dca192, 0x96d42dde96840e94], fw [0xbd52ff2bbd054d1f, 0xbc0191f0bbe65f5e, 0xbbd29752bb94b9d0, 0xbb3f2db2bb345229, 0xbb1f3b79bad55b1d, 0xbaa4f79aba871f49, 0xba836bcbb9bd5159, 0xb9356dffb929446f, 0xb8bd8ba7b8801e68, 0xb87134ecb7b07680, 0xb7ac9c53b77a98f0, 0xb736cd5db7065618, 0xb6e118bfb6c1b73a, 0xb5d50a56b5aedbb7, 0xb55eaac9b5333c41, 0xb4becaacb47bd9cf, 0xb45278a5b3fd7de2, 0xb3b7c49ab371c58c, 0xb3677f08b3661c59, 0xb3372abdb3266f65, 0xb27fbb00b27d28dc, 0xb256c4a2b1b258b4, 0xb120e05daf8d598f, 0xaf176c03aebb7423, 0xae73cde9ae66d261, 0xae16c18cada8c06b, 0xad7b1843ad43c533, 0xacd3a37bacc93a7b, 0xabe9211fab9e22e1, 0xab778ce7ab4a2240, 0xab054a93aaeec5a4, 0xaad0ca3eaac98863], fw [0xcdac423fcda386c4, 0xcd970dfdcd94f157, 0xcd8c7dd8cd837500, 0xcd467a84cd141a89, 0xccd533c2cc56bb14, 0xcc16d533cba04fb8, 0xcb5ce886cb5741dc, 0xcb2909cbcadfbef7, 0xca9ee30bc92c04ee, 0xc91913c3c8e1ad1c, 0xc8130421c7f84747, 0xc7cee61dc7ab0ec5, 0xc75784c8c739587a, 0xc66b974dc5f4fbba, 0xc5df518cc5b0ea98, 0xc597e57cc587896e, 0xc50b3d2cc4f009de, 0xc4e56eacc4b35c4b, 0xc47f8e9bc40649f1, 0xc4025c2ac329c26e, 0xc2e4feeac2ba0c89, 0xc2b3033ec272bfe9, 0xc23acbe4c22d8225, 0xc1661e9bc164b48b, 0xc13dc269c1201779, 0xc11e5d6dc0d7136c, 0xc0759f55c05010f3, 0xbfe498c8bf9791fa, 0xbf8a1da0bf4ca9ce, 0xbe7f3b19be092662, 0xbe08b444bdacefd5, 0xbd71af32bd669828], fw [0xddfc1ec5dda2d92e, 0xdd422fe0dcfaddde, 0xdce3c7e4dccbcab1, 0xdcc48f60dc6a833a, 0xdc3c3ddfdb8f7199, 0xdb597fa0db4c3a4b, 0xdaceb534da0fffe4, 0xd9d3d42ed94814ea, 0xd8ed01c1d887aaa4, 0xd84fd252d828bd1c, 0xd7ff5bf2d7b08e23, 0xd77f7890d77ec215, 0xd74e1bb7d706c4ef, 0xd6ddacf4d6b00933, 0xd6616c62d6404df5, 0xd62b93e7d611291e, 0xd58e7c6bd569f145, 0xd53bb301d4bb1924, 0xd4b29e68d491d7e6, 0xd476258ad46ec458, 0xd41a0fb3d3fce0e0, 0xd3f20ccdd3661a09, 0xd35d4baed30fcbf5, 0xd21ff949d1aab01e, 0xd1a5c4d1d1a384eb, 0xd199a748d154f9f0, 0xd14ed1f6d12ebdee, 0xd09e6f03d08086c8, 0xd02918cad026aaba, 0xcff1689ccf7d1fa3, 0xcf4feffdcf1f2477, 0xcea9ff38cded3d87], fw [0xf35eb026f31d95af, 0xf23e8a10f1de9894, 0xf1506a11f11b8c7f, 0xf04654b2efda5844, 0xeeeacf50eeb3eeca, 0xee58b1b7eddece67, 0xed1b89ebebbfe76e, 0xeb6ea838eb524948, 0xeb3f4d91eafd9653, 0xeaeb5ccfea843292, 0xe9a41031e92e5f6a, 0xe8b82079e837869c, 0xe79c01e4e77e1454, 0xe7633ff3e7058d2c, 0xe6a651fee694a410, 0xe691e237e670c3ca, 0xe65fe68be6107b88, 0xe5f97e1ae5f029ed, 0xe5bd3f81e5995c1a, 0xe5864a91e5396d0b, 0xe4dded37e447bfee, 0xe42282a2e3f2324b, 0xe3e312d8e3b25c4f, 0xe2e18171e2a0eb4e, 0xe29e28aee2730139, 0xe2169038e1c7c281, 0xe159d322e1161667, 0xe0fd435fe0de432b, 0xdffba064dfbbbe11, 0xdf5bc5ffdecbbd54, 0xde8c15b4de556b4d, 0xde38c7dcde1fdab5], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffd0ef33, 0xff90db79ff800d2c, 0xff77eaaaff6ec047, 0xff5decd0ff1178a4, 0xfe67b64bfdee71a1, 0xfc524954fb86a363, 0xfb48e037fb10daee, 0xfaf42d42fadfad6b, 0xfa3bdfe7f9be0c6b, 0xf99db3b1f949476e, 0xf93d2679f90a8a5c, 0xf902b809f8e8964e, 0xf8be33a1f89850bc, 0xf87abbadf867fc71, 0xf83ebb33f79eb738, 0xf7951785f79298d3, 0xf7360301f6c75322, 0xf6bb5b5af69c1443, 0xf65d0709f653eff4, 0xf52259f1f4ed773d, 0xf4d67288f46396cf, 0xf43acc7df3bec441]]
def HTl8 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffff8e8964e, 0xf867fc71ebbfe76e, 0xe8b82079e691e237, 0xe42282a2db597fa0, 0xd828bd1cd7ff5bf2, 0xd08086c8cd970dfd, 0xc7ab0ec5c5df518c, 0xbd669828bb1f3b79, 0xb6e118bfb3661c59, 0xad7b1843ab054a93, 0xa9ea2ab0a4596e79, 0x9d3ff68792cf80f4, 0x9140b9dd8cccd907, 0x88663c498082f505, 0x7ff899ef7edf4d16, 0x700203006e0b2281, 0x6982596f569f955e, 0x56533ea35153cf43, 0x4d6f634648e7544a, 0x4892a15545310ce6, 0x3eeede242fb5044b, 0x2b414d412a6a3ec4, 0x24ec8fca232cf07e, 0x2214999d219b54f3, 0x1b41fad716ca7901, 0xb10234509332de3]]
def NB : ℕ → ℕ
  | 4 => 1
  | 5 => 2
  | 6 => 15
  | 7 => 14
  | 8 => 1
  | _ => 0
def HB : ℕ → ℕ
  | 4 => 0x3d627e78
  | 5 => 0x8432b17605867daa
  | 6 => fw [0xfdeb22d4, 0xee8220dfdba57447, 0xca5c8e6bbb3f2db2, 0xa9b8ec62936c8b4f, 0x84270c986e9c4de6, 0x5d5051964c723583, 0x3846694825f2e049, 0x12793a9b00a018ea]
  | 7 => fw [0xf3bec441de1fdab5, 0xcded3d87bd669828, 0xaac9886396840e94, 0x829f0b1f72919fbd, 0x6002943748991f13, 0x35f3d0f5245187bb, 0x1076178400003b32]
  | 8 => 0x9332de3
  | _ => 0
def HT (s b : ℕ) : ℕ :=
  match s with
  | 4 => HTl4.getD b 0
  | 5 => HTl5.getD b 0
  | 6 => HTl6.getD b 0
  | 7 => HTl7.getD b 0
  | 8 => HTl8.getD b 0
  | _ => 0
def PTl4 : List ℕ := [0x4b204]
def PTl5 : List ℕ := [fw [0x68102019420500, 0x48342004e2240042, 0x342003e342003734, 0x2003133201942040, 0x16531001d120300e, 0x135000d121300da3, 0x100d1215036b201, 0x149301006520400, 0xae332033b30101b3, 0x25101b1223006520, 0x5017221001a12410, 0x253232012e350019, 0x4221006a25000df3, 0x1001762520219205, 0x292321013e32100, 0xd121403263010194, 0x203008e210005631, 0x200e133002882010, 0x20101bb301016, 0x421002e034000c21, 0x2012021000c2103, 0x275203000122100, 0x3421000b53210059, 0x221027520402c521, 0x78330009f2030, 0x2e03300068103023, 0x6330006a203026d3, 0x1022d34000a3210], fw [0x1bc20101, 0x2e321029c210020b, 0x3310069252012e34, 0x342210011b3210, 0x26030100e821300c, 0x210400e8212001a2, 0x5100182300004332, 0x1ac342016e25003, 0x2b310012e33001f0, 0x22101c0250000432, 0x1005d21400711040, 0x681040078321005, 0xd21301aa30100962, 0x500583100071101, 0x145332006810103, 0x1525100d022100e1, 0x321016e230026721, 0x163210007f3010, 0x103342001d23200d, 0x73210078350032d2, 0x5002e03500065203, 0x36731002a922300, 0xe134000c43410044, 0x30200e021500aa10, 0x1032d203018b2010, 0x783400074331007, 0x234002d731000322, 0x32016f3210071102]]
def PTl6 : List ℕ := [fw [0xeb204007710400, 0xc2212001420600da, 0x3500120743004400, 0x4c26000771050, 0xaf5010179100003, 0x9101003d215011c2, 0x150129203007b221, 0x20b33000ac35000, 0x19a0100661030039, 0x239204003d21, 0x402b320500340000, 0x322160178203001, 0x3360029835000843, 0x130030000014e330, 0xa1251022534100, 0x9d26300322150120, 0x1050027000032433, 0x1aa10401c52320, 0x152213007e321001, 0x9000009425000ec2, 0x400170000014202, 0x73321010375200, 0x4e10303343600072, 0x33002f720600da34, 0xb821302103420, 0x8a223004e104020, 0xc343034e10000070, 0x4410300ee250], fw [0x71221016620500, 0xdc3310157321004e, 0x610005b20400a6a0, 0x300afe4000133500, 0x34e7200158205007, 0x70000027a5101aa1, 0x200af1020163a21, 0x12c321005533100, 0x73303024a330004e, 0x613009ab31018422, 0x100af103005c2030, 0x6e000009ab4100a, 0x6104015820300660, 0x2523100a6105, 0x9a10301af20300, 0xe222300142120108, 0x2210048351009a10, 0x4014a10000d7a230, 0x266102034b330019, 0x21400afe41003f3, 0x5102482040303330, 0x109101000123201, 0x4a105000236001a7, 0x332023b330024f34, 0x100a732100ad3320, 0x4e000002424000a, 0xc321012f20301292, 0x500fda510289204], fw [0xfd103029323000, 0xcd20401031040266, 0xb5102c3221030e36, 0xfd10401fc2060, 0x11221400afe31008, 0x2340015b36000ee2, 0x2102bf35002f7204, 0x12625102b735000, 0xed103001e34302de, 0x100004421000da36, 0x266b4100ee2030, 0x2ed100005c221020, 0x8203014a101001c2, 0x120017a0300a6000, 0x4e71300fb32100, 0xd910300d710400fd, 0xa410044610004633, 0x200fd61201797240, 0x11a321004e61400d, 0x9104032b20500ce1, 0x40044a100055330, 0xd7105001710100, 0x30a21027520500ce, 0x105015a205019c23, 0x2014e34003042050, 0x1351000161361016, 0x372302aa20300d71, 0x2723300103a52], fw [0x109000013510400, 0x3730300f5221015c, 0x32100aff31018561, 0x2db23002752040, 0x1351050015100003, 0xb210031a22401672, 0x620163a23009aa31, 0x8e301007236000, 0xd320402d334000d2, 0xa0400f4000009a61, 0x2312060266a210, 0x39741012832100e, 0xd00002ad33000d2a, 0x300afe200017a02, 0xa6100021b34002, 0x7420301c73300148, 0x25201f9221027c20, 0x4009610002e5e300, 0x5e20400bf321029, 0x325000be21200683, 0x40014222300aff32, 0x1210027420501, 0x91030075321014e, 0x32100ce000007f23, 0x201aa72400cd2050, 0x1473400109104003, 0x3332010310302d13, 0x2002362500032214], fw [0xeda4100afe2102, 0x69206034b3500135, 0xe7330000822, 0x6016310400d32050, 0x270104026d10400f, 0xd712030935000eb2, 0x21023021001ce214, 0x16310500afe1000, 0x8f35001dd2040081, 0x20401c3360008232, 0x1016236000a03600, 0x33f21400fdb31002, 0xc301002132101fc2, 0x401922600103100, 0x183205002f33201, 0x361501eb20402e5, 0xe01002833202e540, 0x10351100019a3030, 0x80343004e615011, 0xb33000aff4201db3, 0x4002db250013f103, 0x2ad35000cf23201, 0x2f20502b520402c3, 0x203002024302e550, 0x400d320601ed3610, 0x68350013f10400a, 0xf502013910403243, 0x5002c32500179a24], fw [0x225340014e36001, 0xed26001c1321016a, 0x49216020322, 0x1002232000102320, 0x271020142203007, 0x7731001910300a61, 0x101cd2050017102, 0x2e5e2000aff1001, 0x8610402bb3210110, 0x20400eb203018510, 0x30060321012b2150, 0x1292040017100027, 0x101014310000012, 0x1501b63210007103, 0x27c221000922101, 0x85104005f232010c, 0x212006c330032436, 0x30c203014b3300, 0x142205011c214006, 0x8330023720301d53, 0x21007f21002e5f21, 0x13d000001f33000, 0xf4a4100fe3120304, 0x20601db35001d722, 0x10289205030c2500, 0x372120181321017, 0x910500af40202253, 0x210139000016a104], fw [0xd9710000632101, 0x3c20401893210068, 0x221002135101fe32, 0x1016822100102120, 0x22922001db360005, 0x8202004c20301832, 0x60005c204020c321, 0xb733100e920601, 0x756130196205010a, 0x3120147221015d35, 0x10371403643600, 0xa33510278250019, 0x62040040340027a3, 0x610236230003e330, 0x1de321009b35100, 0xd4330000a22100c2, 0x320012c340015820, 0x4016f260005e2060, 0x1b5210003621300a, 0xff3000f334300441, 0x2003d2320033350, 0x88210035733000, 0x6d260034b36001c9, 0x32100aa20200ee26, 0x3332101b93310, 0x176000004e100004, 0xf216003223202482, 0x5003910200da330], fw [0x8c34001b720600, 0x2233001f320501be, 0x3400099230009aa5, 0x1005b22102281040, 0x1df20300d7a2101c, 0xd26000f833101631, 0x32b20400aff34, 0x1f35000afe3200, 0x8e321020b3500019, 0x101009a102033334, 0xa222100171030, 0x2d23300067212001, 0x5103024820603573, 0x6000fe3300029232, 0x9aa41014374000, 0x8622100961010147, 0x36000ec22101b720, 0x4033533000823410, 0x1cb221001630301d, 0x9206000710400793, 0x4201757130077331, 0xe302007331301, 0xdd2600228a4101d9, 0x2050205104007f21, 0x4022861201756140, 0xe9204014e350003, 0x1330012333200771, 0x2016b213009ab21], fw [0x13330004833202, 0x78203005b2030335, 0x360006e102007c21, 0x18a26000eb2050, 0x15102003f332013, 0xd731004e61200661, 0x202bc3600014205, 0x139731012e36100, 0x7102009a10102e7, 0x210001910000e731, 0x2000d212024a3500, 0x1b7205003136000d, 0x910200d710100053, 0x30015a20400cd221, 0xe8206021a22102, 0x3720500ce1030204, 0x70300bd342004e71, 0x20183204000a2040, 0x2c320402a7214002, 0xf22100a4221024c2, 0x10011020501b5232, 0x54330024932102, 0xb3206002822100b8, 0x2140151260013630, 0x100a735301a42320, 0x47243019833100a, 0xf101036636000301, 0x300723400228103], fw [0xa201000536002, 0x65212013c2060292, 0x72002bb360007632, 0x100cc22100071000, 0xa910100aff40001, 0x910500a610300171, 0x50017a0500b3243, 0x15105004e10100, 0x4522102c326002d3, 0x3300228712029d10, 0x4026020501201010, 0x10d332004c221009, 0x61020154331029d1, 0x50228b3100b6221, 0x23021502e5f3000, 0xe2203006d250022b, 0x2150108224003910, 0x4035b360004e7100, 0x3410101c3340003, 0x10200f934300af4, 0x1017561501cd204, 0x4d204030c20402, 0xe5f01001420402b9, 0x2500027105027910, 0x3024200000ad3610, 0x5e22100f720400f, 0xd10202e721500082, 0x2000af5040112216], fw [0x1d033000c720303, 0x5735002ad34000e9, 0x2030199321030c26, 0x2231200f02320, 0x29326001a235100a, 0xc331008d221004e1, 0x5013d3310273240, 0x30723011020600, 0x4410102a22050013, 0x3400269204005c20, 0x602aa20500e92050, 0x430100d2103013, 0x93310143102023b3, 0x5000441050058221, 0x54321020122102, 0xa2204017f10000cd, 0x203000d202013f10, 0x1023b360006e1040, 0x15b330008b250012, 0xc341004e71502e5e, 0x4000661040015723, 0x39105003410500, 0xc32102032060030, 0x1050146216001d32, 0x102fd3210096a020, 0x11d34301db330000, 0x7724029b31000aff, 0x21015122100c4301], fw [0x1a210035734002, 0xdb260006e7420068, 0x36000fa203018134, 0x3008e22102932210, 0x2d5221017e33102e, 0x5f20000f21000667, 0x4200812210034100, 0x314206031420500, 0xaf10002d022102c9, 0x26000ea202023436, 0x29210002e5f400, 0xc0212017f10201d, 0x9203016833102723, 0x5000b420600afe30, 0xaf503001f36003, 0x34340009d2210272, 0x360005b205026834, 0xa910400391000, 0x6e105017510200a, 0x6a04016b224009a1, 0x13131201f0221, 0x661050235a1300, 0xbe320000121400c5, 0x20300afe42010a33, 0xa6a0200023100, 0x13f10000d2101029, 0x3240000334001782, 0x2100833120018206], fw [0x183221006d23000, 0xd210500da32101ca, 0x22100fdb51003134, 0x18320302b32040, 0x34310000f922102c, 0xf350008d30200af5, 0x1aa100002a321, 0x18232100f410400, 0xaff200170351017f, 0x1010008224004f21, 0x40278260021b3210, 0x14422100ed104016, 0x4351026c360002b2, 0x5200492150002340, 0x2fd260002725100, 0xfdb4100212500018, 0x2040081205023120, 0x4017820601a42150, 0xea212004c20400a, 0x910501aa10300082, 0x13004e7140195353, 0x15a23032434000, 0x433203072150120, 0x10300b821602db24, 0x2f120300276510, 0x3042040007a24009, 0x610501ce21000313, 0x50029d10000aa212], fw [0x1b4250027420400, 0x3910300341030030, 0x1010052321023626, 0x77b3102d33600, 0x34104010f221003, 0x104006432101201, 0x400e2205011f104, 0x2710300c030100, 0x6425102a13100050, 0x3210085204006226, 0x200d772301431010, 0x1dd2030030100002, 0x7104005c22300191, 0x401d534001e6353, 0xe2204005432001, 0xc333001193500157, 0x3300015104029621, 0x200b420402742060, 0x19102019b204001, 0x233201af20600151, 0x101dc342015b350, 0x246310005226301, 0x9b20500e9221034b, 0x3400007105031420, 0x4004c26101d43430, 0xce1000203204002, 0x635001c732102041, 0x1000710100c7221], fw [0x1cd20301091, 0x500441040147330]]
def PTl7 : List ℕ := [fw [0x5104000a50400, 0x2ba030004101001e, 0xa21000a400000632, 0x10024e4000227240, 0x107520021b40000, 0xaa410013106002ba, 0x60014a300007203, 0x3104000100000, 0xd7040008b210011, 0x4030000000001210, 0x6000310500111050, 0x5a40000f751000, 0xcb200020b01001da, 0x6100161010009a64, 0x20a200008a5400, 0x2101001e101002a, 0x6030012a21000635, 0x770300023210, 0x22723002b203002, 0x9b500020a4000021, 0x5000e7520010106, 0x2b605000d72400, 0xb600009615001b, 0x6060024f40001ff0, 0x20007a24002b2060, 0x10a310014a40000, 0x7600021a600014a, 0x20001ba06000c763], fw [0x1ba03000860300, 0x1db60001b621000a, 0xf100006000001540, 0x4001370400151050, 0x50000001605000, 0xca630015e32000ca, 0x30002d1000014106, 0x1b604000a10200, 0x27b20000d6150014, 0xa500000a60001260, 0x4002b1000008b610, 0xa103002e606001, 0x1e10000c61400114, 0x50016b410001603, 0x91050019f0300, 0x81010011f41000a, 0xf450020a50000910, 0x2000d70500081020, 0x16040026603000, 0x2613000d7260011e, 0x350020a610031100, 0x7101002133000, 0x14b500011f500006, 0x1040009705000710, 0x5000510300127530, 0x4105001e100001, 0x9101000610200097, 0x40013b500014105], fw [0x19e04001950000, 0x15405000c1040005, 0x7210029b60001150, 0x1001b10200236040, 0x2a1000004603002, 0xb400012a5300174, 0x4000c1050020a41, 0x112400020a0100, 0x1610600136030002, 0x7210002b60000a00, 0x27040015e450, 0xd3210016703001, 0x7f20000b1030025f, 0x200027710001e603, 0x37130021b6000, 0x11f510027a60000b, 0x1040011640001ea5, 0x100090000005b210, 0x53500008000000, 0xa5010003b4100147, 0x530021b500027a40, 0x126030015f2000, 0xaf410020a600006, 0x1000011e410002a5, 0x9a21000ea520, 0x37030001704000, 0xda24001da510015e, 0x300019f050013764], fw [0x16060002a5100, 0x15b2000217100019, 0xe45002fb600015f5, 0x1002b6040020b600, 0x12102000af51001, 0x11020013a64000c0, 0x76060012104, 0x2c6060011f2000, 0x111030017f500017, 0xf510006b500011f3, 0x2b21000da610, 0x126060010103001, 0x603001d1020011f, 0x45000ca510002703, 0xb10001010400, 0x2fb300026606000a, 0xf310017e40001910, 0xf102001b2060, 0x19e030011e51002, 0x1a200019f0400043, 0x2100021000018753, 0xf104001775200, 0xaf43000af320016, 0x751000e103000d10, 0x500096210025f500, 0x16b600020b50002, 0x9721000e10400115, 0x4000d1060016b50], fw [0x1b203001750500, 0x1510300077040019, 0xf520014104001510, 0x400175010018a530, 0x13b210017a52001, 0x41010006750000db, 0x600003a41000a402, 0x17f40000072100, 0x20a310015e400023, 0xa050013101002171, 0x60011e31001a7030, 0x27610001d723000, 0xc7100013105000c7, 0x12000eb300008321, 0x11000001262100, 0x15e510023a030025, 0xe50001ea410006a4, 0x2d603000b7020, 0x22b510011400001, 0x54000017e510007a, 0x40026101001b705, 0xaf52001940500, 0x15501000bb30000f, 0x623001da41001f10, 0x1001b72300096130, 0xa5020014a53000, 0x6b40001e2210005b, 0x100020b410013b51], fw [0x9221002161000, 0x2372400115020018, 0x1040029b30002320, 0x50025f3000150000, 0x171030011a40000, 0x5b400011f400011f, 0x31001ca630016102, 0x20b300019e5200, 0x29b210014000001b, 0xa230017104000110, 0x20015f100027b610, 0xdb210011e20001, 0x610400232030020a, 0x300000103002d604, 0x1d725001550200, 0x5a300011e40000a, 0xe100023704001300, 0xcb61000d6130, 0x1aa640010704000, 0x760400217130005b, 0x500025f10001a704, 0x29b40000ae3000, 0x19502000c612002f, 0xa600003321000f60, 0x30027b41001b1000, 0x7a03002d606001, 0x2100000f2210011f, 0x430011f320008a60], fw [0x195010021a4000, 0x16b400008721000c, 0x6100011402002660, 0x4000d10000267050, 0x11e21001b104001, 0x61000019400001ea, 0x630004b10001c105, 0x2fb400008b6000, 0x2b60300170000009, 0x6060007206000d70, 0x3002360600057500, 0x8714000ba30001, 0xb1050006b6000067, 0x210015f420017e50, 0x3103001a10500, 0xcb3000306060022, 0xb600013723000ae4, 0x2660500261000, 0x217150015f43001, 0x4616000670300175, 0x2001da230004b21, 0x13703000210300, 0x17f520019103000f, 0x604002fb20001d10, 0x76050010a500, 0x19104001f100001, 0x1f520024f50001fe, 0x300015e410015e20], fw [0x19f41002ea4100, 0x2f710000af300008, 0x703001e104003010, 0x11030027a200, 0x1ff150014710000, 0x870400267250000b, 0x200019f43001ff50, 0x2ea50002a60600, 0x101001e105000c, 0xb600000b50000170, 0x2001fe520031b300, 0x15f530017f42000, 0xfa210009103001d1, 0x400186060008103, 0x17f300019e4200, 0x27b600015503000c, 0xa50001d1050017f5, 0x40017f43002e1000, 0x1f501000ae50001, 0x5f410008100000b3, 0x5000087130002a61, 0x1f502000710300, 0x14b6000076030015, 0xf520010100002910, 0x21b300017e300, 0x61030012a50000, 0x5101000710000041, 0x30017e41001c104], fw [0xae45000410400, 0x120300167500025, 0xe200014b30000af5, 0x1fe40000cb500, 0x11f10001b221002, 0x5e10000a505002aa, 0x5000127060023105, 0x19f53002d60500, 0xcb100000b510023, 0x106000eb60000310, 0x1002725000195030, 0x221040015e50000, 0x3b210019f4200047, 0x6000a4010022105, 0x2c100000910000, 0x1e60500021040017, 0xe10001ff400019f5, 0x1001a713000c7140, 0x276500021104000, 0x16020022b5000236, 0x50031b600015403, 0x17503002110500, 0x201030015e310024, 0xe50001f1030017f4, 0x1000af4000201040, 0x1ff30001f104001, 0x33210019f0200026, 0x40024f20000c713], fw [0x25e40001461000, 0x3b400025f400010, 0xa610000102002932, 0x10027b3000240000, 0x137240007706002, 0x7b400017f10002fa, 0x3000021020005321, 0x12101001ba0400, 0xa101002fa200003, 0xb5100255020031b5, 0x21a5000017060, 0x157200003b60002, 0x5f420011e5000245, 0x2002c603001ff14, 0x1ff43000910400, 0x1940300101010024, 0xf42000ea600019e3, 0x20008104000fa500, 0x41000009603000, 0x7030011e30000af, 0x210031b40001e606, 0x15f300000b2100, 0xd60300071040001, 0x1000014a60001fe4, 0x20008b5000061010, 0x1060023a04001, 0x7403000a50000241, 0x300051020017e31], fw [0x9106000310600, 0x3100009604000a, 0xe20002fa50000510, 0x960500081050, 0x3a50002fb50000, 0xae520007705000ca, 0x600025f320015f40, 0x21b20000210600, 0x231000014713001f, 0xf530025f43002a10, 0x1000b10000071020, 0x12a62002b606002, 0xe60400017030014b, 0x5100061050014714, 0x1f503001e62100, 0x3600022b300005, 0x1050004102000076, 0x1002a604001ff420, 0x3b50001f500001, 0x37210024f1000232, 0x4001db300005b60, 0x20b20001310000, 0x12a6100047050003, 0xb610025e31001b70, 0x60006b2100221000, 0x2f6100005b42000, 0xfa62001461200031, 0x200011060025000], fw [0x6751000910100, 0x100001a1000005, 0x7520008106001060, 0x600047240010b500, 0x2fb61000bb40001, 0xa705001222100101, 0x2000cb400024f53, 0x10a41002540000, 0x2b20500017050018, 0x704000f606001060, 0x4002a61300071060, 0x7a060015320000, 0xf7040025f3100245, 0x3000f1010003721, 0x6106002b20400, 0x1f403001fe320014, 0xb20001fe02000510, 0x6000970300147120, 0x41060025f52000, 0xf6210017e20000ca, 0x40000a1040024f52, 0x2e603000e10200, 0x2724001b603000d, 0x1040019e02000af2, 0xea40000a5030, 0x21a300015f50000, 0xca100024f3000306, 0x50000b40000c103], fw [0x1b1010002a2400, 0x11e520002603000b, 0x106000f706000460, 0x6000f105000ae350, 0x47210024e30002, 0x4e10000ca20001c7, 0x40004704000e105, 0x30613000d10200, 0x4703000a7410013, 0xb600000321002550, 0x2f612000c1060, 0x236030001a03002, 0x5e300002a600027b, 0x50000eb400024403, 0x3100000976400, 0x107060024e31001a, 0x715001ba210000a6, 0x100087540022b400, 0x1e604000bb60001, 0xab6000027250027a, 0x30002ba05000a403, 0xf100003060400, 0xa1050014b40000b, 0x1050027a50000ae2, 0x10002b50002ba040, 0x77240011f21000, 0x97060015e10001b6, 0x50012a41001a714], fw [0xf106000f70, 0x30003a510005b300, 0x603001d101000, 0xa5000036130004a, 0x240012704001a603, 0xe106001fe5000, 0xca6100011040000, 0xa40000b750002c60, 0x40019e050024e200, 0x121050000104000, 0x2b10001110400011, 0x50016350000ea30, 0x3603000720400, 0x3610000c101002f, 0xa400011503000010, 0x5001db50001db400, 0x30603002ca50000, 0xa405001b204000d7, 0x2100217300010105]]
def PTl8 : List ℕ := [fw [0x4, 0x20000e200000f52, 0x5020000f3000, 0xf510000f310000, 0xf430000f320000e3, 0x5010, 0xf410000102000, 0x1030000f450000e, 0x5000005040000500, 0xa410000f5000, 0xe4000004050000, 0xf400000e35000074, 0x1000040300001050, 0xe210000104000, 0x5030000e520000f, 0x2000001010000f10, 0xf21000040000, 0xe4500005050000, 0x40100001000000f3, 0x50000e320000f420, 0xe310000e10000, 0xe430000e410000e, 0x4200004040000e51]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 4 => PTl4.getD b 0
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | 7 => PTl7.getD b 0
  | 8 => PTl8.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 50 (Sgen 50 9 xsT PT) NN (idxGen NB HB HT) id poolT s
theorem z_0 : span (Z 0) 0 0 = true := rfl
theorem z_1 : span (Z 1) 0 0 = true := rfl
theorem z_2 : span (Z 2) 0 0 = true := rfl
theorem z_3 : span (Z 3) 0 0 = true := rfl
set_option maxRecDepth 1000000 in
theorem h_4_0_1 : span (Z 4) 1 0 = true := by decide +kernel
theorem z_4 : span (Z 4) 1 0 = true := h_4_0_1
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
theorem h_5_120_7 : span (Z 5) 7 120 = true := by decide +kernel
theorem j_5_0_24 : span (Z 5) 24 0 = true := @span_join (Z 5) 12 0 12 h_5_0_12 h_5_12_12
theorem j_5_24_24 : span (Z 5) 24 24 = true := @span_join (Z 5) 12 24 12 h_5_24_12 h_5_36_12
theorem j_5_48_24 : span (Z 5) 24 48 = true := @span_join (Z 5) 12 48 12 h_5_48_12 h_5_60_12
theorem j_5_72_24 : span (Z 5) 24 72 = true := @span_join (Z 5) 12 72 12 h_5_72_12 h_5_84_12
theorem j_5_96_24 : span (Z 5) 24 96 = true := @span_join (Z 5) 12 96 12 h_5_96_12 h_5_108_12
theorem j_5_0_48 : span (Z 5) 48 0 = true := @span_join (Z 5) 24 0 24 j_5_0_24 j_5_24_24
theorem j_5_48_48 : span (Z 5) 48 48 = true := @span_join (Z 5) 24 48 24 j_5_48_24 j_5_72_24
theorem j_5_96_31 : span (Z 5) 31 96 = true := @span_join (Z 5) 24 96 7 j_5_96_24 h_5_120_7
theorem j_5_0_96 : span (Z 5) 96 0 = true := @span_join (Z 5) 48 0 48 j_5_0_48 j_5_48_48
theorem j_5_0_127 : span (Z 5) 127 0 = true := @span_join (Z 5) 96 0 31 j_5_0_96 j_5_96_31
theorem z_5 : span (Z 5) 127 0 = true := j_5_0_127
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
theorem j_6_864_36 : span (Z 6) 36 864 = true := @span_join (Z 6) 24 864 12 j_6_864_24 h_6_888_12
theorem j_6_0_96 : span (Z 6) 96 0 = true := @span_join (Z 6) 48 0 48 j_6_0_48 j_6_48_48
theorem j_6_96_96 : span (Z 6) 96 96 = true := @span_join (Z 6) 48 96 48 j_6_96_48 j_6_144_48
theorem j_6_192_96 : span (Z 6) 96 192 = true := @span_join (Z 6) 48 192 48 j_6_192_48 j_6_240_48
theorem j_6_288_96 : span (Z 6) 96 288 = true := @span_join (Z 6) 48 288 48 j_6_288_48 j_6_336_48
theorem j_6_384_96 : span (Z 6) 96 384 = true := @span_join (Z 6) 48 384 48 j_6_384_48 j_6_432_48
theorem j_6_480_96 : span (Z 6) 96 480 = true := @span_join (Z 6) 48 480 48 j_6_480_48 j_6_528_48
theorem j_6_576_96 : span (Z 6) 96 576 = true := @span_join (Z 6) 48 576 48 j_6_576_48 j_6_624_48
theorem j_6_672_96 : span (Z 6) 96 672 = true := @span_join (Z 6) 48 672 48 j_6_672_48 j_6_720_48
theorem j_6_768_96 : span (Z 6) 96 768 = true := @span_join (Z 6) 48 768 48 j_6_768_48 j_6_816_48
theorem j_6_0_192 : span (Z 6) 192 0 = true := @span_join (Z 6) 96 0 96 j_6_0_96 j_6_96_96
theorem j_6_192_192 : span (Z 6) 192 192 = true := @span_join (Z 6) 96 192 96 j_6_192_96 j_6_288_96
theorem j_6_384_192 : span (Z 6) 192 384 = true := @span_join (Z 6) 96 384 96 j_6_384_96 j_6_480_96
theorem j_6_576_192 : span (Z 6) 192 576 = true := @span_join (Z 6) 96 576 96 j_6_576_96 j_6_672_96
theorem j_6_768_132 : span (Z 6) 132 768 = true := @span_join (Z 6) 96 768 36 j_6_768_96 j_6_864_36
theorem j_6_0_384 : span (Z 6) 384 0 = true := @span_join (Z 6) 192 0 192 j_6_0_192 j_6_192_192
theorem j_6_384_384 : span (Z 6) 384 384 = true := @span_join (Z 6) 192 384 192 j_6_384_192 j_6_576_192
theorem j_6_0_768 : span (Z 6) 768 0 = true := @span_join (Z 6) 384 0 384 j_6_0_384 j_6_384_384
theorem j_6_0_900 : span (Z 6) 900 0 = true := @span_join (Z 6) 768 0 132 j_6_0_768 j_6_768_132
theorem z_6 : span (Z 6) 900 0 = true := j_6_0_900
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
theorem h_7_864_11 : span (Z 7) 11 864 = true := by decide +kernel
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
theorem j_7_768_107 : span (Z 7) 107 768 = true := @span_join (Z 7) 96 768 11 j_7_768_96 h_7_864_11
theorem j_7_0_384 : span (Z 7) 384 0 = true := @span_join (Z 7) 192 0 192 j_7_0_192 j_7_192_192
theorem j_7_384_384 : span (Z 7) 384 384 = true := @span_join (Z 7) 192 384 192 j_7_384_192 j_7_576_192
theorem j_7_0_768 : span (Z 7) 768 0 = true := @span_join (Z 7) 384 0 384 j_7_0_384 j_7_384_384
theorem j_7_0_875 : span (Z 7) 875 0 = true := @span_join (Z 7) 768 0 107 j_7_0_768 j_7_768_107
theorem z_7 : span (Z 7) 875 0 = true := j_7_0_875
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
  refine prove_base 6 50 9 fT rowsT xsT poolT NN NB HB HT PT
    ⟨fun i => (0 : ℕ).testBit i.val, fun i => (8 : ℕ).testBit i.val, by decide +kernel⟩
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

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 10]⟩], 15⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9165774124515262208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_126324__k10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_126324__k10 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9165774124515262208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9165774124515262208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126324__k10.upper, PEqualNP.Outside.V_meta_126324__k10.lower⟩
