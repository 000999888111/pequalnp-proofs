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
namespace PEqualNP.Outside.V_meta_95077__k10
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0x1111111f1515153f) 64) 0x1111113f1515153f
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
def rowsT : List ℕ := [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0x50, 0x2a02a0054028015, 0x15002a01400a80a, 0x801500a005405400, 0xa805002a02a00540, 0x28015015002a0140, 0xa80a801500a0054, 0x5400a805002a02a, 0x54028015015002, 0xa01400a80a801500, 0xa005405400a80500, 0x2a02a00540280150, 0x15002a01400a80a8, 0x1500a005405400a, 0x805002a02a005402, 0x8015015002a01400, 0xa80a801500a00540, 0x5400a805002a02a0, 0x54028015015002a, 0x1400a80a801500a, 0x5405400a805002, 0xa02a005402801501, 0x5002a01400a80a80, 0x1500a005405400a8, 0x5002a02a0054028, 0x15015002a01400a, 0x80a801500a005405, 0x400a805002a02a00, 0x54028015015002a0, 0x1400a80a801500a0, 0x5405400a805002a, 0x2a0054028015015, 0x2a01400a80a801, 0x500a005405400a80, 0x5002a02a00540280, 0x15015002a01400a8, 0xa801500a0054054, 0xa805002a02a005, 0x4028015015002a01, 0x400a80a801500a00, 0x5405400a805002a0, 0x2a00540280150150, 0x2a01400a80a8015, 0xa005405400a805, 0x2a02a005402801, 0x5015002a01400a80, 0xa801500a00540540, 0xa805002a02a0054, 0x28015015002a014, 0xa80a801500a005, 0x405400a805002a02, 0xa005402801501500, 0x2a01400a80a80150, 0xa005405400a8050, 0x2a02a0054028015, 0x15002a01400a80a, 0x801500a005405400, 0xa805002a02a00540, 0x28015015002a0140, 0xa80a801500a0054, 0x5400a805002a02a, 0x54028015015002, 0xa01400a80a80157f, 0xfffffffffffc0000, 0x1fffffff, 0xffffffffffffffff, 0xfff8000000000000, 0x3fffffffffffffff, 0xfffffffffff00000, 0x7fffffff, 0xffffffffffffffff, 0xffe0000000000000, 0xffffffffffffffff, 0xffffffffffc00000, 0x1ffffffff, 0xffffffffffffffff, 0xff80000000000003, 0xffffffffffffffff, 0xffffffffff000000, 0x7ffffffff, 0xffffffffffffffff, 0xfe0000000000000f, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffff000000000000, 0x7ffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffff8000000000, 0x3ffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffc0000000, 0x1ffffffffff, 0xfff0000000000000, 0x7fffffffffffffff, 0xffffffffffe00000, 0xffffffff, 0xffffffffffffffff, 0xffc0000000000001, 0xffffffffffffffff, 0xffffffffff800000, 0x3ffffffff, 0xffffffffffffffff, 0xff00000000000007, 0xffffffffffffffff, 0xfffffffffe000000, 0xfffffffff, 0xffffffffffffffff, 0xfc0000000000001f, 0xffffffffffff0000, 0x7ffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffff80, 0x3ffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xc0000000000001ff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffe0000000000000], fw [0x62, 0x48c00c4918031246, 0x6248c018923003, 0x124600c491801892, 0x3006248c00c49180, 0x31246006248c0189, 0x23003124600c4918, 0x18923006248c00c, 0x4918031246006248, 0xc018923003124600, 0xc491801892300624, 0x8c00c49180312460, 0x6248c0189230031, 0x24600c4918018923, 0x6248c00c491803, 0x1246006248c01892, 0x3003124600c49180, 0x18923006248c00c4, 0x918031246006248c, 0x18923003124600c, 0x4918018923006248, 0xc00c491803124600, 0x6248c01892300312, 0x4600c49180189230, 0x6248c00c4918031, 0x246006248c018923, 0x3124600c491801, 0x8923006248c00c49, 0x18031246006248c0, 0x18923003124600c4, 0x918018923006248c, 0xc4918031246006, 0x248c018923003124, 0x600c491801892300, 0x6248c00c49180312, 0x46006248c0189230, 0x3124600c4918018, 0x923006248c00c491, 0x8031246006248c01, 0x8923003124600c49, 0x18018923006248c0, 0xc49180312460062, 0x48c0189230031246, 0xc4918018923006, 0x248c00c491803124, 0x6006248c01892300, 0x3124600c49180189, 0x23006248c00c4918, 0x31246006248c018, 0x923003124600c491, 0x8018923006248c00, 0xc491803124600624, 0x8c01892300312460, 0xc49180189230062, 0x48c00c4918031246, 0x6248c018923003, 0x124600c491801892, 0x3006248c00c49180, 0x31246006248c0189, 0x23003124600c4918, 0x18923006248c00c, 0x4918031246006248, 0xc01892300312467f, 0xffffffffffffffff, 0xffffffffe0000000, 0xffffffffff, 0xffffffffffffffff, 0xc0000000000001ff, 0xffffffffffffffff, 0xffffffff80000000, 0x3ffffffffff, 0xffffffffffffffff, 0x7ff, 0xffffffffffffffff, 0xfffffffe00000000, 0xfffffffffff, 0xfffffffffffffffc, 0x1fff, 0xffffffffffffffff, 0xfffffff800000000, 0x3fffffffffff, 0xfffffffffffffff0, 0x7fff, 0xfffffffffc000000, 0x1fffffffff, 0xffffffffffffffff, 0xf80000000000003f, 0xfffffffffffe0000, 0xfffffff, 0xffffffffffffffff, 0xfffc000000000000, 0x1fffffffffffff00, 0x7ffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0x80000000000003ff, 0xffffffffffffffff, 0xffffffff00000000, 0x7ffffffffff, 0xfffffffffffffffe, 0xfff, 0xffffffffffffffff, 0xfffffffc00000000, 0x1fffffffffff, 0xfffffffffffffff8, 0x3fff, 0xffffffffffffffff, 0xfffffff000000000, 0x7fffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffff8000000, 0x3fffffffff, 0xfffe000000000000, 0xfffffffffffffff, 0xfffffffffffc0000, 0x1fffffff, 0xffffff0000000000, 0x7ffffffffffff, 0xfffffffffffffe00, 0xfffff, 0xffffffff80000000, 0x3ffffffffff, 0xffffffffffffffff], fw [0x2a84, 0x930ab09261542498, 0x5584930aa124c2ac, 0x2498550926156124, 0xc2a84930ab092615, 0x424985584930aa12, 0x4c2ac24985509261, 0x56124c2a84930ab0, 0x9261542498558493, 0xaa124c2ac249855, 0x926156124c2a849, 0x30ab092615424985, 0x584930aa124c2ac2, 0x498550926156124c, 0x2a84930ab0926154, 0x24985584930aa124, 0xc2ac249855092615, 0x6124c2a84930ab09, 0x2615424985584930, 0xaa124c2ac2498550, 0x926156124c2a8493, 0xab0926154249855, 0x84930aa124c2ac24, 0x98550926156124c2, 0xa84930ab09261542, 0x4985584930aa124c, 0x2ac2498550926156, 0x124c2a84930ab092, 0x615424985584930a, 0xa124c2ac24985509, 0x26156124c2a84930, 0xab09261542498558, 0x4930aa124c2ac249, 0x8550926156124c2a, 0x84930ab092615424, 0x985584930aa124c2, 0xac24985509261561, 0x24c2a84930ab0926, 0x15424985584930aa, 0x124c2ac249855092, 0x6156124c2a84930a, 0xb092615424985584, 0x930aa124c2ac2498, 0x550926156124c2a8, 0x4930ab0926154249, 0x85584930aa124c2a, 0xc249855092615612, 0x4c2a84930ab09261, 0x5424985584930aa1, 0x24c2ac2498550926, 0x156124c2a84930ab, 0x926154249855849, 0x30aa124c2ac24985, 0x50926156124c2a84, 0x930ab09261542498, 0x5584930aa124c2ac, 0x2498550926156124, 0xc2a84930ab092615, 0x424985584930aa12, 0x4c2ac24985509261, 0x56124c2a84930ab0, 0x9261542498558493, 0xaa124c2ac24987f, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffff0000000000, 0x0, 0x1ff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffc0000000000, 0x0, 0x7ff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffff00000000000, 0x0, 0x1fff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffff8000, 0x0, 0x1fffffffff, 0xffffffffffffffff, 0xffffffffffffffc0, 0x0, 0xfffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xe000000000000000, 0x7ffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffffc00, 0x0, 0x0, 0x7ffffffffff, 0xffffffffffffffff, 0xfffffffffffff000, 0x0, 0x0, 0x1fffffffffff, 0xffffffffffffffff, 0xffffffffffffc000, 0x0, 0x0, 0x7fffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffc000000000, 0x0, 0xfffffffffffffff, 0xffffffffffffffff, 0xffffffffe0000000, 0x0, 0x7ffffffffffff, 0xffffffffffffffff, 0xfffffffffff00000, 0x0, 0x3ffffffffff, 0xffffffffffffffff], fw [0x3307, 0x1c0cc0e3819838e0, 0x66071c0cc1c70330, 0x38e0660e381981c7, 0x33071c0cc0e3819, 0x838e066071c0cc1c, 0x7033038e0660e381, 0x981c7033071c0cc0, 0xe3819838e066071c, 0xcc1c7033038e066, 0xe381981c7033071, 0xc0cc0e3819838e06, 0x6071c0cc1c703303, 0x8e0660e381981c70, 0x33071c0cc0e38198, 0x38e066071c0cc1c7, 0x33038e0660e3819, 0x81c7033071c0cc0e, 0x3819838e066071c0, 0xcc1c7033038e0660, 0xe381981c7033071c, 0xcc0e3819838e066, 0x71c0cc1c7033038, 0xe0660e381981c703, 0x3071c0cc0e381983, 0x8e066071c0cc1c70, 0x33038e0660e38198, 0x1c7033071c0cc0e3, 0x819838e066071c0c, 0xc1c7033038e0660e, 0x381981c7033071c0, 0xcc0e3819838e0660, 0x71c0cc1c7033038e, 0x660e381981c7033, 0x71c0cc0e3819838, 0xe066071c0cc1c703, 0x3038e0660e381981, 0xc7033071c0cc0e38, 0x19838e066071c0cc, 0x1c7033038e0660e3, 0x81981c7033071c0c, 0xc0e3819838e06607, 0x1c0cc1c7033038e0, 0x660e381981c70330, 0x71c0cc0e3819838e, 0x66071c0cc1c7033, 0x38e0660e381981c, 0x7033071c0cc0e381, 0x9838e066071c0cc1, 0xc7033038e0660e38, 0x1981c7033071c0cc, 0xe3819838e066071, 0xc0cc1c7033038e06, 0x60e381981c703307, 0x1c0cc0e3819838e0, 0x66071c0cc1c70330, 0x38e0660e381981c7, 0x33071c0cc0e3819, 0x838e066071c0cc1c, 0x7033038e0660e381, 0x981c7033071c0cc0, 0xe3819838e066071c, 0xcc1c7033038e07f, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffffe00, 0x0, 0x0, 0x0, 0x0, 0x7ff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffe000, 0x0, 0x0, 0x3fffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffe000000000, 0x0, 0x0, 0x0, 0xfffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffff80000, 0x0, 0x1ffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffff80000000000, 0x0, 0x0, 0x0, 0x0, 0x1fffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffff800000000000, 0x1f, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xf000000000000000, 0x0, 0x0, 0x0, 0x7ffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffc0000000000, 0x0], fw [0x3c07, 0xe00f00fc01e03f00, 0x7807e00f01f803c0, 0x3f00780fc01e01f8, 0x3c07e00f00fc01e, 0x3f007807e00f01f, 0x803c03f00780fc01, 0xe01f803c07e00f00, 0xfc01e03f007807e0, 0xf01f803c03f0078, 0xfc01e01f803c07e, 0xf00fc01e03f007, 0x807e00f01f803c03, 0xf00780fc01e01f80, 0x3c07e00f00fc01e0, 0x3f007807e00f01f8, 0x3c03f00780fc01e, 0x1f803c07e00f00f, 0xc01e03f007807e00, 0xf01f803c03f00780, 0xfc01e01f803c07e0, 0xf00fc01e03f0078, 0x7e00f01f803c03f, 0x780fc01e01f803, 0xc07e00f00fc01e03, 0xf007807e00f01f80, 0x3c03f00780fc01e0, 0x1f803c07e00f00fc, 0x1e03f007807e00f, 0x1f803c03f00780f, 0xc01e01f803c07e00, 0xf00fc01e03f00780, 0x7e00f01f803c03f0, 0x780fc01e01f803c, 0x7e00f00fc01e03f, 0x7807e00f01f803, 0xc03f00780fc01e01, 0xf803c07e00f00fc0, 0x1e03f007807e00f0, 0x1f803c03f00780fc, 0x1e01f803c07e00f, 0xfc01e03f007807, 0xe00f01f803c03f00, 0x780fc01e01f803c0, 0x7e00f00fc01e03f0, 0x7807e00f01f803c, 0x3f00780fc01e01f, 0x803c07e00f00fc01, 0xe03f007807e00f01, 0xf803c03f00780fc0, 0x1e01f803c07e00f0, 0xfc01e03f007807e, 0xf01f803c03f007, 0x80fc01e01f803c07, 0xe00f00fc01e03f00, 0x7807e00f01f803c0, 0x3f00780fc01e01f8, 0x3c07e00f00fc01e, 0x3f007807e00f01f, 0x803c03f00780fc01, 0xe01f803c07e00f00, 0xfc01e03f007807e0, 0xf01f803c03f007f, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffff800, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x3fffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffff0000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1ffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffe00000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1f, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfff8000000000000, 0x0, 0x0, 0x0, 0x0, 0x0], fw [0x3ff8, 0xfff0001ffc000, 0x7ff8000ffe0003ff, 0xc0007ff0001ffe00, 0x3ff8000fff0001f, 0xfc0007ff8000ffe0, 0x3ffc0007ff0001, 0xffe0003ff8000fff, 0x1ffc0007ff800, 0xffe0003ffc0007f, 0xf0001ffe0003ff80, 0xfff0001ffc0007, 0xff8000ffe0003ffc, 0x7ff0001ffe000, 0x3ff8000fff0001ff, 0xc0007ff8000ffe00, 0x3ffc0007ff0001f, 0xfe0003ff8000fff0, 0x1ffc0007ff8000, 0xffe0003ffc0007ff, 0x1ffe0003ff800, 0xfff0001ffc0007f, 0xf8000ffe0003ffc0, 0x7ff0001ffe0003, 0xff8000fff0001ffc, 0x7ff8000ffe000, 0x3ffc0007ff0001ff, 0xe0003ff8000fff00, 0x1ffc0007ff8000f, 0xfe0003ffc0007ff0, 0x1ffe0003ff8000, 0xfff0001ffc0007ff, 0x8000ffe0003ffc00, 0x7ff0001ffe0003f, 0xf8000fff0001ffc0, 0x7ff8000ffe0003, 0xffc0007ff0001ffe, 0x3ff8000fff000, 0x1ffc0007ff8000ff, 0xe0003ffc0007ff00, 0x1ffe0003ff8000f, 0xff0001ffc0007ff8, 0xffe0003ffc000, 0x7ff0001ffe0003ff, 0x8000fff0001ffc00, 0x7ff8000ffe0003f, 0xfc0007ff0001ffe0, 0x3ff8000fff0001, 0xffc0007ff8000ffe, 0x3ffc0007ff000, 0x1ffe0003ff8000ff, 0xf0001ffc0007ff80, 0xffe0003ffc0007, 0xff0001ffe0003ff8, 0xfff0001ffc000, 0x7ff8000ffe0003ff, 0xc0007ff0001ffe00, 0x3ff8000fff0001f, 0xfc0007ff8000ffe0, 0x3ffc0007ff0001, 0xffe0003ff8000fff, 0x1ffc0007ff800, 0xffe0003ffc0007f, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffc00000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1ffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffe0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0], fw [0x3fff, 0xfff0000001ffffff, 0x8000000ffffffc00, 0x7fffffe00000, 0x3ffffff0000001f, 0xfffff8000000ffff, 0xffc0000007fffffe, 0x3ffffff000, 0x1ffffff800000, 0xffffffc0000007f, 0xffffe0000003ffff, 0xff0000001ffffff8, 0xffffffc000, 0x7fffffe000000, 0x3ffffff0000001ff, 0xffff8000000fffff, 0xfc0000007fffffe0, 0x3ffffff0000, 0x1ffffff8000000, 0xffffffc0000007ff, 0xfffe0000003fffff, 0xf0000001ffffff80, 0xffffffc0000, 0x7fffffe0000003, 0xffffff0000001fff, 0xfff8000000ffffff, 0xc0000007fffffe00, 0x3ffffff00000, 0x1ffffff8000000f, 0xfffffc0000007fff, 0xffe0000003ffffff, 0x1ffffff800, 0xffffffc00000, 0x7fffffe0000003f, 0xfffff0000001ffff, 0xff8000000ffffffc, 0x7fffffe000, 0x3ffffff000000, 0x1ffffff8000000ff, 0xffffc0000007ffff, 0xfe0000003ffffff0, 0x1ffffff8000, 0xffffffc000000, 0x7fffffe0000003ff, 0xffff0000001fffff, 0xf8000000ffffffc0, 0x7fffffe0000, 0x3ffffff0000001, 0xffffff8000000fff, 0xfffc0000007fffff, 0xe0000003ffffff00, 0x1ffffff80000, 0xffffffc0000007, 0xfffffe0000003fff, 0xfff0000001ffffff, 0x8000000ffffffc00, 0x7fffffe00000, 0x3ffffff0000001f, 0xfffff8000000ffff, 0xffc0000007fffffe, 0x3ffffff000, 0x1ffffff800000, 0xffffffc0000007f, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffe0000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]]
def NN : ℕ → ℕ
  | 5 => 52
  | 6 => 247
  | 7 => 301
  | 8 => 73
  | 9 => 1
  | _ => 0
def HTl5 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfed2257efd8f73eb, 0xfbc1af76f565d0fd, 0xf18e558ce70d803c, 0xe2d97ae9de44177b, 0xd9ab6bbbd1bdf4af, 0xcec9a2cbc9ebec67, 0xc797596bc6f2b101, 0xc1aed512b9d07224, 0xa3fb8a7ea3b80293, 0xa2ddbfb89ef41175, 0x9a8f28c49779f1df, 0x91c5c00381c76264, 0x7c23a0847ba114f9, 0x7a2ff62571475481, 0x68cd5e1b62eabdf0, 0x56fce6c15563da27, 0x551573d54e6859e2, 0x4c9a71664ba91f54, 0x35d4136d33ff1681, 0x3251f5b32feeba12, 0x2ae2ad612a77391f, 0x249fdc48242757ef, 0x2212ef601484c89c, 0x140b1afa0f7d0528, 0xf173b090ed85cbe, 0xd367584079b8e44]]
def HTl6 : List ℕ := [fw [0x36ac92be36862e7f, 0x364724e133b1a247, 0x325544d5312b14cb, 0x2f3e4f352ae83986, 0x29a1b30c28ba44d9, 0x26b4b0e626524b7a, 0x262e6e2825f90e9f, 0x2589c5be24a2e756, 0x2428aa4823e7de84, 0x22ee5f942285ba2b, 0x21be723a1f27d237, 0x1f201a3c1e879336, 0x1e4cf7441db1a7ed, 0x1d2b915e1c19186a, 0x1bd4cb411b6de761, 0x1a61a29e18c805e7, 0x189548eb182e99e1, 0x18235d7d15be2a75, 0x15ba540615838e83, 0x15298f9b130b6280, 0x130602441273187b, 0x1248975311af56f2, 0x112cd27c1120ae3e, 0x11206b1e10126daa, 0xf4037b30f12ea8c, 0xe5ffa670e4500cd, 0xdcfd14a0da34bf5, 0xd58a3d90ca37598, 0xc173a020bef9473, 0xabfde8409c7c413, 0x84c605d083fbe91, 0x3da0cd7004b2d84], fw [0x81e199b6812b87d8, 0x80a90adf799c26f0, 0x7817530578172ddf, 0x77dfa21e772879b7, 0x7720626476d8d77e, 0x76a03e7171c2a068, 0x6c35beaf6c0178c7, 0x6bc6dcd56b7d9a17, 0x6aebd97a694eb0d2, 0x678a71cc673149fe, 0x66069cf56519c2e2, 0x63eb9e41634bda66, 0x631dfd38630a9674, 0x625a885461032cd6, 0x60c7bea160b9d2ee, 0x6047e78060152a84, 0x5ae9679b59f94d26, 0x558485695003500e, 0x4e98c3844cbb1ca8, 0x4c9a71664b8fc3dd, 0x4aeb1b734ab07f81, 0x48dcfbe848820db9, 0x4858d6564838537e, 0x480385d4470f04ec, 0x46d9c8e146a02312, 0x4541d21842842eba, 0x4170ac2f416fcf4d, 0x40a4d4063fcf08fa, 0x3e7c2b1a3bf892cd, 0x39fd272d39aba63f, 0x3939bad13906fdd5, 0x38c4586036d610b5], fw [0xc9306340c7e162b9, 0xc6e018c9c63b705f, 0xc41e5447c14ad10c, 0xc01fb806bea5135b, 0xbc2efb99baacf37e, 0xba696b93b9187496, 0xb90e93ccb7b3331e, 0xb70e8ab4b6602741, 0xb5a57a75b43bec0f, 0xb36345cfb28e0a34, 0xb189adc5b0f97c1a, 0xaed25f9eae1a2255, 0xadb13b86ad96be80, 0xad0c931caa97fcf7, 0xa8f8ee3ea8772903, 0xa800bcd3a7f1acae, 0xa41fa5ffa2fe6afa, 0xa151c99ba032905f, 0x9fb018b99b3079c0, 0x99ec07eb99d7e822, 0x95c250d094dab214, 0x935ec9d8930fa576, 0x91d9251591c5c003, 0x910e7f6190e15f25, 0x905cdd818ecae777, 0x8e0418688b977173, 0x8b93f3d28aab0277, 0x87f8bd81870d91ab, 0x855b4a0f853aafa7, 0x849e5c98849c00cf, 0x840f70c483e106c5, 0x828cb61081e80da6], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff3314b7, 0xff2644d1ff232565, 0xff01f080fed2257e, 0xfdbee93cfb0bd3a8, 0xf9efedaff9bac44f, 0xf94b4545f67f1468, 0xf658bc37f5bf0c91, 0xf5311d1ff4f5807b, 0xf0cc1d9cf05cd4bb, 0xed9a5e74ec31c0a9, 0xebbfd53beb942eff, 0xeb8d183feb44a313, 0xea130093e89e1295, 0xe86f5dafe832a97a, 0xe77af83be751cdb3, 0xe66d6d1ae57b0bcb, 0xe517c07be4108c4d, 0xe3cbcd1ee36857e8, 0xe2f66c7ae2c3af7e, 0xde732014dbf2a3d8, 0xda69d15fd9ab6bbb, 0xd95fbd56d889ff92, 0xd824e808d4303870, 0xd3c45932d1965c0a, 0xd081db24cf29ff5e, 0xce22f070cd74e2fe, 0xcce7bd08ca0c97a9, 0xc9c9ab35c93abf61]]
def HTl7 : List ℕ := [fw [0x32d9e9f932ca816a, 0x321f506131b4c448, 0x31130b9e2f796ee7, 0x2f46b1eb2ee002e1, 0x2ed4c67d2c6f9375, 0x2bdaf89b2ae83986, 0x29bccb802930919c, 0x28d3d5922860bff2, 0x27de3b7c27d2173e, 0x26c3d6aa2672f6bc, 0x25c4538c256d4fed, 0x2563a9f824f669cd, 0x2454b4f5240a0cd9, 0x2354de9821714784, 0x1ee58d041d3dad6b, 0x1afa57b11add574b, 0x1a8b75d71a6b6bdd, 0x1a38aee116fc9684, 0x15be2a7515838e83, 0x130b628011bd3cad, 0x1160ccdd10a156b4, 0x106c2d540ffcae4a, 0xf97bab10e57d18a, 0xd0a253c0c707596, 0x8bedcb2086fd7dd, 0x84cf144081a3448, 0x77d86a105fe9f1e, 0x597ccf504a0139a, 0x3da0cd70346d83a, 0x2e329ae02713e40, 0x2459804023e8144, 0x1f60c18003a0ba7], fw [0x6287f00b625d38e4, 0x62412cdd619c8473, 0x6143c2be5f0a3f56, 0x5eb4eed45dc06dec, 0x5d8b31e15cd949be, 0x5bf33b185b9973ca, 0x5b2a634c593597ba, 0x5822152f57563d06, 0x568071fa5624d921, 0x5596d734552d941a, 0x53d701be53d4d53d, 0x51977c3250ef338e, 0x50ae902d505d0f3f, 0x502b60bd4feb23d1, 0x4fb866d54dc215a7, 0x4d8779b54d37977f, 0x4d3329d34cbb1ca8, 0x4b0f4db24ab5db69, 0x4a8061de49801b73, 0x495844944906add5, 0x4531e5f9433992ff, 0x4301b535424cebd5, 0x40531c0c3f86190a, 0x3f6badd93d6619e6, 0x3caa779f3c38c83d, 0x3c2603b93b545056, 0x3b4f0c353b14af3a, 0x3ac4bdf33a801460, 0x3a5c0a75399fc894, 0x3937232b386fdb3a, 0x35d93b373538fc36, 0x346310ed33dcfa5e], fw [0xa248da73a2455cd2, 0xa225faf1a1fc512a, 0xa15c6b77a13581e5, 0x9dd62e5b9dbefaab, 0x9d3626e39bec18a7, 0x9b59cee19a926fc5, 0x993e1f1098e04fec, 0x989c3b68989976a6, 0x989302b6975a73df, 0x929066209240b3ba, 0x910e7f6190180155, 0x8ffb54908ec8bc05, 0x8ec896df8e910b1e, 0x8dd9e2b78d51a771, 0x8b1ca45588740968, 0x874e989484bf07da, 0x84301c0682e727af, 0x82e1b0ff82b2e1c7, 0x81e199b6801215e3, 0x800228947ffda949, 0x7e3bdacc7de2b2fe, 0x7a9d074179cf6638, 0x79bbff747904c8f0, 0x77dfa21e77b495d6, 0x777927a176082701, 0x7211a16d719ad09b, 0x70599b7f702da3dd, 0x6c35ee696b3e2469, 0x6ac659756aa15a9c, 0x66db415666b4b90e, 0x663fd789654a2c84, 0x64a10912636c85a8], fw [0xdd9181c9dcecd95f, 0xdbb6ac06dacfbd47, 0xd7fc3a0cd7082950, 0xd6d12106d2ed4345, 0xd2e06499cfc9dd96, 0xcfbffcccce649c1e, 0xcdbff3b4cd119041, 0xcaed550fc93f7334, 0xc9126a93c8837ebf, 0xc861ff88c83b16c5, 0xc7f0141ac7bd571e, 0xc742a38dc4cb8b55, 0xc462a486c4482780, 0xc41e5447c3bdfc1c, 0xc286acbcc14965f7, 0xbfaa573ebeb225d3, 0xbea315aebe6cecb6, 0xbd2031fcbcae468e, 0xbc7b8992bbb90d79, 0xb9e584e8b9afd3fa, 0xb9569914b6e3f95f, 0xb6650426b66181b9, 0xb6602741b5fedfac, 0xb0b0a9fab09d70eb, 0xb0895122afe38d50, 0xaf54a17cadd0f47c, 0xad96be80ac73b9d0, 0xab8c1b14aa1032d8, 0xa9b1dc0ca917fbe7, 0xa88a8e15a8122ef2, 0xa7bfe861a7381e7b, 0xa4b58168a31883f2], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffe18aca, 0xff4f7b95fee4127a, 0xfe092324fe0336b3, 0xfd1ed61afc223f79, 0xfb9353a5fab7d210, 0xfa66636efa19c0e8, 0xf9a7d57af975187e, 0xf3b58e88f3b0d9a3, 0xf2a40cd8f1a66165, 0xf19cfaadf11b3a5f, 0xf05cd4bbef760484, 0xeed65108edd5269f, 0xecc33c8fea8c2b39, 0xea1a9085e974d90c, 0xe8d3b472e8bd0d14, 0xe847c50ae817c174, 0xe804c54ae7ea2631, 0xe5db685ee59aa9b2, 0xe50bbddee4d45970, 0xe3992608e36857e8, 0xe2f66c7ae2db57f9, 0xe2c3af7edfe1cc40, 0xdeb46befdd91e6e6]]
def HTl8 : List ℕ := [fw [0xf975187eedb99250, 0xe50bbddedfc3d393, 0xdacfbd47d2ed4345, 0xd26a7679d096ede8, 0xcd119041c694f650, 0xc4825d7cc4482780, 0xbec397f2b9c9ecf2, 0xb8d763f1af91b8ec, 0xad96be80a8f21cba, 0xa7bfe861a6acbd90, 0xa1ce0d559e000194, 0x9b7070da989302b6, 0x96b3919492906620, 0x8e910b1e874e9894, 0x870b047f86df0cdd, 0x81ef8d698152c39c, 0x7b5272127939590b, 0x6cd642216c484034, 0x67a09c8e64737ea7, 0x636c85a861674469, 0x603184736009ad94, 0x59eafbff59b31e35, 0x52ea313d52d76cb9, 0x517626f3510d7375, 0x498b52f93f853e92, 0x31abc0b12c6f9375, 0x281235dd25093a8a, 0x1cb0081e1c4935f5, 0x1a8b75d71692f3cf, 0x12d3a87e1117cc73, 0xa6242a80857ca6a, 0x84e63b200cbf98a], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff6e7614, 0xfec92a74feb62e4a, 0xfe9b8f31fc4c12b2, 0xfbbd26defa19c0e8, 0xf9a7d57af98cc0f9]]
def NB : ℕ → ℕ
  | 5 => 1
  | 6 => 4
  | 7 => 5
  | 8 => 2
  | _ => 0
def HB : ℕ → ℕ
  | 5 => 0x79b8e44
  | 6 => fw [0xc93abf6181e80da6, 0x36d610b5004b2d84]
  | 7 => fw [0xdd91e6e6, 0xa31883f2636c85a8, 0x33dcfa5e003a0ba7]
  | 8 => 0xf98cc0f900cbf98a
  | _ => 0
def HT (s b : ℕ) : ℕ :=
  match s with
  | 5 => HTl5.getD b 0
  | 6 => HTl6.getD b 0
  | 7 => HTl7.getD b 0
  | 8 => HTl8.getD b 0
  | _ => 0
def PTl5 : List ℕ := [fw [0x1a354001b2, 0x500163540005215, 0x2354008d21500, 0xd725000862150011, 0x32300ce100005322, 0x5005910100552130, 0x5221300d7203006, 0x725300b6354004f2, 0x4000591020012340, 0x23213009210000, 0x420100522150061, 0x2050084205009034, 0x2008932500392150, 0x502250061204002, 0x32150043205004f2, 0x5000182050064205, 0x9f203001d21500, 0x591000043204005e, 0x315001b204001b20, 0x3009c22100413520, 0x5435000f4250002, 0x225008f212001d2, 0x14002e3240027354]]
def PTl6 : List ℕ := [fw [0x73203006035100, 0x1a75400341030058, 0x35200522040019a0, 0x2003400000533540, 0x4d2510050315011, 0x5206003a214004f3, 0x540037203004c352, 0xd20600fb20400, 0x4635200453160044, 0x362004332500bc35, 0x1b10400042060, 0x413540040361003, 0xe3510019104001b1, 0x10007105003a365, 0x39354003835400, 0x37354001b0000019, 0x703001a000003535, 0x1001900000522500, 0x11a2600052260002, 0x1215002f361001ba, 0x51001e205002d325, 0x73260002b36500, 0x346540028354008b, 0x2010027354002632, 0x1000710300242060, 0x7b3400024354007, 0xb360002226000842, 0x40007000001c352], fw [0x74323000710000, 0x911040078216003f, 0x26100a7354006930, 0x1005c261001ba020, 0x7b330005e10100a, 0x2342009e365001b1, 0x2001a1020115203, 0x34650000775000, 0x5a261004e3610019, 0x6040077260000a26, 0x1003320600563140, 0x933540090206000, 0x7751008f31500341, 0x400347520034102, 0x8c342000626200, 0x5e10400843650031, 0x361002c301001920, 0x5001b105001b1030, 0x1a101001910500f, 0x1350007a36500191, 0x300793260078354, 0x1bb31006420300, 0x6826100313510059, 0x2610034105007032, 0x5006f316004e3310, 0x1293500067351000, 0x7104000775200071, 0x200032060021216], fw [0x10236500e930500, 0x8a26200ab10400b9, 0x3120091703005636, 0x100eb20400f73520, 0x1a1000077230003, 0x12630091602009b1, 0x5009b10400aa312, 0x2e330009ba5100, 0xdc205009936100ec, 0x3160031301005220, 0x3003f21500911050, 0x301009110300e, 0x2354003134100332, 0x300e036100a9305, 0xab710004b36100, 0x7b350005a2630012, 0x351009d340005626, 0x300ab10500123610, 0x9b101008a361001, 0xb10000b235000192, 0x200472610003204, 0x19101001910000, 0xc135400bf36500be, 0x325009b10200fb20, 0x6004d261009a3400, 0xb6354005d206006, 0xa360005b20600b43, 0x150020362001d362], fw [0x3465300bc360001, 0xbb01000d204001a3, 0x5400c12060018354, 0x16365001531500, 0x1435400222500011, 0x3250010352000836, 0x100b6206000b3540, 0x412100029260000, 0x5354000435400033, 0x5200023430001324, 0x19a0500bd36101, 0x19100011831200e5, 0xb10000765400e5a5, 0x7a214009bb010, 0x19602001a105002, 0x3120009361001d3, 0x1200f1360008b241, 0x9b714010520400, 0x19605001ab540007, 0x6530006305000636, 0xab10100942620, 0x5f3120091102005, 0xa21000d3105005e1, 0x5d203005b203]]
def PTl7 : List ℕ := [fw [0xf3650028b4000, 0xc10000191050007, 0x1060041106003f10, 0x5002327000113710, 0x62700003270002, 0xf100001970500071, 0x3000e354000d204, 0x2d705000ca6000, 0x133600019b510002, 0x270001c250002f50, 0x2326000411000, 0x483700007102001, 0xd370002b360002ff, 0x1000d365003d105, 0x7000003d76300, 0x3d1030031360000c, 0x3540041206002f75, 0x41602000b3650, 0x3b106001c270003, 0xb102003ab40000a3, 0x54002e2700019602, 0x3a105003035000, 0x3a762003a1020011, 0x2700009354000835, 0x4002410000073430, 0x2fe400037105003, 0x7762001970300371, 0x200133400021306], fw [0x1e365003d10000, 0xc106000c102002f, 0xe010002272002560, 0x60041a03000cb200, 0x1c371001b270002, 0x4664002ff40000e3, 0x6000162700030370, 0x2c370001d35400, 0x1c3150013330003a, 0x640002fe02002476, 0x1001b352003bb400, 0x71050031350000, 0x77610007101001a3, 0x65000d207003e305, 0xc754001935100, 0x2ff500018354003d, 0x7600017365001632, 0x5001960400032500, 0x153650014365003, 0x2350003ba10002ff, 0x300122600028b50, 0x3f660001332500, 0x1235400002700007, 0x743000c104001135, 0x4003a66000103650, 0x47360002d706001, 0x96060025604000c1, 0x30041603001f270], fw [0x41606003237000, 0x31352002fe030004, 0x2710026104002410, 0x6001227000251050, 0x43700026103003, 0xbb50001910600246, 0x14000e3400019103, 0x1270002510400, 0x260000024712002d, 0x36500241040024a5, 0x1000f27000022040, 0x250000018270001, 0x9100002b36100313, 0x3000240000029361, 0x197510041a0600, 0x23250000c1010028, 0x3540023240002735, 0x20026b4000172700, 0x133700009270001, 0x5303003ba3000473, 0x5000243610007760, 0x25100002666500, 0x337100313400023, 0x3540022365001910, 0x4002131600246650, 0x203520026663002, 0xd703002fe50000e3, 0x70001f3610019000], fw [0x22271002d10300, 0x3710300341060025, 0x703003da51001537, 0x3410300473700, 0xe2720025602002, 0x8106002810300341, 0x20028a600027370, 0x2fe54002d76500, 0x2610500452700026, 0x7620026102001720, 0x6000f20400251060, 0x201002f105002, 0x5103002c306003bb, 0x20000e330003e370, 0x2c305002ff0200, 0x2410500247630024, 0x1030024713002fe5, 0x3000776300287540, 0x17272002d105000, 0xa360002f10300133, 0x50003e3600015272, 0x2d1040024b6100, 0x25715002fe430024, 0x301000a370002810, 0x22370000e3500, 0x261060030360002, 0x4b01001027000281, 0x400377600024613], fw [0x63540031, 0x370000cb50001720, 0x50007665003ba600, 0x5365003b754000, 0xc105000435400341, 0x500083700034101, 0x26640000335100, 0x2323000023650001, 0x3540028703004120, 0x3000cb5400076620, 0x377430024760002, 0x73500000352003a1, 0x600071040033221, 0x2d100003d61400, 0x2fe520024b51000c, 0xb40002f405003330, 0x2000776400371060, 0x2f104002f752002, 0xff54002f10200427, 0x6000266600007b43]]
def PTl8 : List ℕ := [fw [0x1010000e5300, 0x7430000e650000, 0x10600001030000f4, 0x10000e6200001020, 0xf640000e52000, 0xf430000e, 0x410000e300000e42, 0x3430000f4000, 0x6650000e540000, 0xe6300004040000f6, 0x300006620000e310, 0x1040000764000, 0xb430000f1000005, 0x50000e640000f31, 0xf530000e5000, 0x50000005040000, 0xf300000e60000076, 0x30000f200000f500, 0xf420000e51000, 0xf600000e400000f, 0x2100005010000405, 0xf510000e2100, 0xf6100006600000, 0xf620000e100000e2, 0x40100001000, 0x4000000506000, 0x50200005030000f, 0x5200004020000f32], fw [0xe430000e320, 0xe610000f54000, 0x406000040300001, 0x500007610000f65]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | 7 => PTl7.getD b 0
  | 8 => PTl8.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 3975 (Sgen 3975 9 xsT PT) NN (idxGen NB HB HT) id poolT s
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
theorem h_5_48_4 : span (Z 5) 4 48 = true := by decide +kernel
theorem j_5_0_24 : span (Z 5) 24 0 = true := @span_join (Z 5) 12 0 12 h_5_0_12 h_5_12_12
theorem j_5_24_24 : span (Z 5) 24 24 = true := @span_join (Z 5) 12 24 12 h_5_24_12 h_5_36_12
theorem j_5_0_48 : span (Z 5) 48 0 = true := @span_join (Z 5) 24 0 24 j_5_0_24 j_5_24_24
theorem j_5_0_52 : span (Z 5) 52 0 = true := @span_join (Z 5) 48 0 4 j_5_0_48 h_5_48_4
theorem z_5 : span (Z 5) 52 0 = true := j_5_0_52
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
theorem h_6_240_7 : span (Z 6) 7 240 = true := by decide +kernel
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
theorem j_6_0_48 : span (Z 6) 48 0 = true := @span_join (Z 6) 24 0 24 j_6_0_24 j_6_24_24
theorem j_6_48_48 : span (Z 6) 48 48 = true := @span_join (Z 6) 24 48 24 j_6_48_24 j_6_72_24
theorem j_6_96_48 : span (Z 6) 48 96 = true := @span_join (Z 6) 24 96 24 j_6_96_24 j_6_120_24
theorem j_6_144_48 : span (Z 6) 48 144 = true := @span_join (Z 6) 24 144 24 j_6_144_24 j_6_168_24
theorem j_6_192_48 : span (Z 6) 48 192 = true := @span_join (Z 6) 24 192 24 j_6_192_24 j_6_216_24
theorem j_6_0_96 : span (Z 6) 96 0 = true := @span_join (Z 6) 48 0 48 j_6_0_48 j_6_48_48
theorem j_6_96_96 : span (Z 6) 96 96 = true := @span_join (Z 6) 48 96 48 j_6_96_48 j_6_144_48
theorem j_6_192_55 : span (Z 6) 55 192 = true := @span_join (Z 6) 48 192 7 j_6_192_48 h_6_240_7
theorem j_6_0_192 : span (Z 6) 192 0 = true := @span_join (Z 6) 96 0 96 j_6_0_96 j_6_96_96
theorem j_6_0_247 : span (Z 6) 247 0 = true := @span_join (Z 6) 192 0 55 j_6_0_192 j_6_192_55
theorem z_6 : span (Z 6) 247 0 = true := j_6_0_247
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
theorem h_7_300_1 : span (Z 7) 1 300 = true := by decide +kernel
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
theorem j_7_288_13 : span (Z 7) 13 288 = true := @span_join (Z 7) 12 288 1 h_7_288_12 h_7_300_1
theorem j_7_0_48 : span (Z 7) 48 0 = true := @span_join (Z 7) 24 0 24 j_7_0_24 j_7_24_24
theorem j_7_48_48 : span (Z 7) 48 48 = true := @span_join (Z 7) 24 48 24 j_7_48_24 j_7_72_24
theorem j_7_96_48 : span (Z 7) 48 96 = true := @span_join (Z 7) 24 96 24 j_7_96_24 j_7_120_24
theorem j_7_144_48 : span (Z 7) 48 144 = true := @span_join (Z 7) 24 144 24 j_7_144_24 j_7_168_24
theorem j_7_192_48 : span (Z 7) 48 192 = true := @span_join (Z 7) 24 192 24 j_7_192_24 j_7_216_24
theorem j_7_240_48 : span (Z 7) 48 240 = true := @span_join (Z 7) 24 240 24 j_7_240_24 j_7_264_24
theorem j_7_0_96 : span (Z 7) 96 0 = true := @span_join (Z 7) 48 0 48 j_7_0_48 j_7_48_48
theorem j_7_96_96 : span (Z 7) 96 96 = true := @span_join (Z 7) 48 96 48 j_7_96_48 j_7_144_48
theorem j_7_192_96 : span (Z 7) 96 192 = true := @span_join (Z 7) 48 192 48 j_7_192_48 j_7_240_48
theorem j_7_0_192 : span (Z 7) 192 0 = true := @span_join (Z 7) 96 0 96 j_7_0_96 j_7_96_96
theorem j_7_192_109 : span (Z 7) 109 192 = true := @span_join (Z 7) 96 192 13 j_7_192_96 j_7_288_13
theorem j_7_0_301 : span (Z 7) 301 0 = true := @span_join (Z 7) 192 0 109 j_7_0_192 j_7_192_109
theorem z_7 : span (Z 7) 301 0 = true := j_7_0_301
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
theorem h_8_72_1 : span (Z 8) 1 72 = true := by decide +kernel
theorem j_8_0_24 : span (Z 8) 24 0 = true := @span_join (Z 8) 12 0 12 h_8_0_12 h_8_12_12
theorem j_8_24_24 : span (Z 8) 24 24 = true := @span_join (Z 8) 12 24 12 h_8_24_12 h_8_36_12
theorem j_8_48_24 : span (Z 8) 24 48 = true := @span_join (Z 8) 12 48 12 h_8_48_12 h_8_60_12
theorem j_8_0_48 : span (Z 8) 48 0 = true := @span_join (Z 8) 24 0 24 j_8_0_24 j_8_24_24
theorem j_8_48_25 : span (Z 8) 25 48 = true := @span_join (Z 8) 24 48 1 j_8_48_24 h_8_72_1
theorem j_8_0_73 : span (Z 8) 73 0 = true := @span_join (Z 8) 48 0 25 j_8_0_48 j_8_48_25
theorem z_8 : span (Z 8) 73 0 = true := j_8_0_73
set_option maxRecDepth 1000000 in
theorem h_9_0_1 : span (Z 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z 9) 1 0 = true := h_9_0_1

set_option maxRecDepth 1000000 in
theorem lower : ∀ t : ℕ, HasCircuitSize 7 fT t → 10 ≤ t := by
  refine prove_base 7 3975 9 fT rowsT xsT poolT NN NB HB HT PT
    ⟨fun i => (6 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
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

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [15]⟩], 16⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_95077__k10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_95077__k10 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22685492238499634911172364663520564543 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22685492238499634911172364663520564543 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_95077__k10.upper, PEqualNP.Outside.V_meta_95077__k10.lower⟩
