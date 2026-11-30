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
namespace PEqualNP.Outside.V_meta_94596__k10
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0x1515151715551557) 64) 0x1555155715551557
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
def rowsT : List ℕ := [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 0, 1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0x100020004000, 0x8004000800100020, 0x100020004000800, 0x4000800100020010, 0x20004000800400, 0x800100020010002, 0x4000800400080, 0x100020010002000, 0x4000800400080010, 0x20010002000400, 0x800400080010002, 0x10002000400080, 0x400080010002001, 0x2000400080040, 0x80010002001000, 0x2000400080040008, 0x10002001000200, 0x400080040008001, 0x2001000200040, 0x80040008001000, 0x2001000200040008, 0x40008001000200, 0x1000200040008004, 0x8001000200100, 0x200040008004000, 0x8001000200100020, 0x40008004000800, 0x1000200100020004, 0x8004000800100, 0x200100020004000, 0x8004000800100020, 0x100020004000800, 0x4000800100020010, 0x20004000800400, 0x800100020010002, 0x4000800400080, 0x100020010002000, 0x4000800400080010, 0x20010002000400, 0x800400080010002, 0x10002000400080, 0x400080010002001, 0x2000400080040, 0x80010002001000, 0x2000400080040008, 0x10002001000200, 0x400080040008001, 0x2001000200040, 0x80040008001000, 0x2001000200040008, 0x40008001000200, 0x1000200040008004, 0x8001000200100, 0x200040008004000, 0x8001000200100020, 0x40008004000800, 0x1000200100020004, 0x8004000800100, 0x200100020004000, 0x8004000800100020, 0x100020004000800, 0x4000800100020010, 0x20004000800400, 0x80010002fffffff, 0xfffffffc00000000, 0xffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0x3f, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffc0000000, 0xfffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xf000000000000003, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffff00000, 0x3ffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffffc00, 0xffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfc00000000000000, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffff000000000000, 0x3fffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffff00000000, 0x3fffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffc00000, 0xfffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff], fw [0x4922a5454a8a95, 0x1248a95152a2a544, 0x922a5454a8a95124, 0x8a95152a2a544922, 0xa5454a8a951248a9, 0x5152a2a544922a54, 0x54a8a951248a9515, 0x2a2a544922a5454a, 0x8a951248a95152a2, 0xa544922a5454a8a9, 0x51248a95152a2a54, 0x4922a5454a8a9512, 0x48a95152a2a54492, 0x2a5454a8a951248a, 0x95152a2a544922a5, 0x454a8a951248a951, 0x52a2a544922a5454, 0xa8a951248a95152a, 0x2a544922a5454a8a, 0x951248a95152a2a5, 0x44922a5454a8a951, 0x248a95152a2a5449, 0x22a5454a8a951248, 0xa95152a2a544922a, 0x5454a8a951248a95, 0x152a2a544922a545, 0x4a8a951248a95152, 0xa2a544922a5454a8, 0xa951248a95152a2a, 0x544922a5454a8a95, 0x1248a95152a2a544, 0x922a5454a8a95124, 0x8a95152a2a544922, 0xa5454a8a951248a9, 0x5152a2a544922a54, 0x54a8a951248a9515, 0x2a2a544922a5454a, 0x8a951248a95152a2, 0xa544922a5454a8a9, 0x51248a95152a2a54, 0x4922a5454a8a9512, 0x48a95152a2a54492, 0x2a5454a8a951248a, 0x95152a2a544922a5, 0x454a8a951248a951, 0x52a2a544922a5454, 0xa8a951248a95152a, 0x2a544922a5454a8a, 0x951248a95152a2a5, 0x44922a5454a8a951, 0x248a95152a2a5449, 0x22a5454a8a951248, 0xa95152a2a544922a, 0x5454a8a951248a95, 0x152a2a544922a545, 0x4a8a951248a95152, 0xa2a544922a5454a8, 0xa951248a95152a2a, 0x544922a5454a8a95, 0x1248a95152a2a544, 0x922a5454a8a95124, 0x8a95152a2a544922, 0xa5454a8a951248a9, 0x5152a2a54fffffff, 0xffffffffffffffff, 0xffffff0000000000, 0x3fffffffffff, 0xfff0000000000000, 0x3ffffffffffffff, 0xffffffffffffffc0, 0xfff, 0xfffffffffffc0000, 0xffffff, 0xffffffffffffffff, 0xfffffff000000000, 0x3ffffffffff, 0xffff000000000000, 0x3fffffffffffff, 0xfffffffffffffffc, 0xff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffc000000, 0xffffffff, 0xffffffc000000000, 0xfffffffffff, 0xfffc000000000000, 0xffffffffffffff, 0xc00000000000000f, 0xffffffffffffffff, 0xffffffffffff0000, 0x3fffff, 0xfffffffff0000000, 0x3ffffffff, 0xffffff0000000000, 0x3fffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0x3f, 0xfffffffffffff000, 0x3ffff, 0xffffffffff000000, 0x3fffffff, 0xfffffff000000000, 0x3ffffffffff, 0xffffffffffffffff, 0xffc0000000000000, 0xffffffffffffffc, 0xff, 0xffffffffffffc000, 0xfffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffc000000000, 0xfffffffffff, 0xfffc000000000000, 0xffffffffffffff, 0xc00000000000000f, 0xfffffffffffffc00, 0xffff, 0xffffffffffffffff, 0xfffffffff0000000, 0x3ffffffff, 0xffffff0000000000, 0x3fffffffffff, 0xfff0000000000000, 0x3ffffffffffffff], fw [0x9244c989931326, 0x2491326264c4c989, 0x244c989931326249, 0x1326264c4c989244, 0xc989931326249132, 0x6264c4c989244c98, 0x9931326249132626, 0x4c4c989244c98993, 0x13262491326264c4, 0xc989244c98993132, 0x62491326264c4c98, 0x9244c98993132624, 0x91326264c4c98924, 0x4c98993132624913, 0x26264c4c989244c9, 0x8993132624913262, 0x64c4c989244c9899, 0x313262491326264c, 0x4c989244c9899313, 0x262491326264c4c9, 0x89244c9899313262, 0x491326264c4c9892, 0x44c9899313262491, 0x326264c4c989244c, 0x9899313262491326, 0x264c4c989244c989, 0x9313262491326264, 0xc4c989244c989931, 0x3262491326264c4c, 0x989244c989931326, 0x2491326264c4c989, 0x244c989931326249, 0x1326264c4c989244, 0xc989931326249132, 0x6264c4c989244c98, 0x9931326249132626, 0x4c4c989244c98993, 0x13262491326264c4, 0xc989244c98993132, 0x62491326264c4c98, 0x9244c98993132624, 0x91326264c4c98924, 0x4c98993132624913, 0x26264c4c989244c9, 0x8993132624913262, 0x64c4c989244c9899, 0x313262491326264c, 0x4c989244c9899313, 0x262491326264c4c9, 0x89244c9899313262, 0x491326264c4c9892, 0x44c9899313262491, 0x326264c4c989244c, 0x9899313262491326, 0x264c4c989244c989, 0x9313262491326264, 0xc4c989244c989931, 0x3262491326264c4c, 0x989244c989931326, 0x2491326264c4c989, 0x244c989931326249, 0x1326264c4c989244, 0xc989931326249132, 0x6264c4c98fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffc00000000000, 0x0, 0x3ffffffffffffff, 0xffffffffffffffff, 0xfffffffffffff000, 0x0, 0xffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffc0000000000, 0x0, 0x3fffffffffffff, 0xffffffffffffffff, 0xffffffffffffff00, 0x3fff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffff00000000, 0x0, 0xfffffffffff, 0xffffffffffffffff, 0xff00000000000000, 0xf, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffc00000, 0x0, 0x3ffffffff, 0xffffffffffffffff, 0xffffc00000000000, 0xfffffffffffff, 0xffffffffffffffff, 0xffffffffffffffc0, 0x0, 0x3ffff, 0xffffffffffffffff, 0xffffffffc0000000, 0x0, 0x3ffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xf000000000000000, 0xff, 0xffffffffffffffff, 0xfffffffffff00000, 0x3ffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffff00000000000, 0x0, 0xffffffffffffff, 0xfffffffffffffff0, 0x0, 0xffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffc00000000, 0x0, 0x3fffffffffff, 0xffffffffffffffff, 0xfc00000000000000], fw [0xe3870e0e1c1c38, 0x38e1c38387070e0e, 0x3870e0e1c1c3838e, 0x1c38387070e0e387, 0xe0e1c1c3838e1c3, 0x8387070e0e3870e0, 0xe1c1c3838e1c3838, 0x7070e0e3870e0e1c, 0x1c3838e1c3838707, 0xe0e3870e0e1c1c3, 0x838e1c38387070e0, 0xe3870e0e1c1c3838, 0xe1c38387070e0e38, 0x70e0e1c1c3838e1c, 0x38387070e0e3870e, 0xe1c1c3838e1c383, 0x87070e0e3870e0e1, 0xc1c3838e1c383870, 0x70e0e3870e0e1c1c, 0x3838e1c38387070e, 0xe3870e0e1c1c383, 0x8e1c38387070e0e3, 0x870e0e1c1c3838e1, 0xc38387070e0e3870, 0xe0e1c1c3838e1c38, 0x387070e0e3870e0e, 0x1c1c3838e1c38387, 0x70e0e3870e0e1c1, 0xc3838e1c38387070, 0xe0e3870e0e1c1c38, 0x38e1c38387070e0e, 0x3870e0e1c1c3838e, 0x1c38387070e0e387, 0xe0e1c1c3838e1c3, 0x8387070e0e3870e0, 0xe1c1c3838e1c3838, 0x7070e0e3870e0e1c, 0x1c3838e1c3838707, 0xe0e3870e0e1c1c3, 0x838e1c38387070e0, 0xe3870e0e1c1c3838, 0xe1c38387070e0e38, 0x70e0e1c1c3838e1c, 0x38387070e0e3870e, 0xe1c1c3838e1c383, 0x87070e0e3870e0e1, 0xc1c3838e1c383870, 0x70e0e3870e0e1c1c, 0x3838e1c38387070e, 0xe3870e0e1c1c383, 0x8e1c38387070e0e3, 0x870e0e1c1c3838e1, 0xc38387070e0e3870, 0xe0e1c1c3838e1c38, 0x387070e0e3870e0e, 0x1c1c3838e1c38387, 0x70e0e3870e0e1c1, 0xc3838e1c38387070, 0xe0e3870e0e1c1c38, 0x38e1c38387070e0e, 0x3870e0e1c1c3838e, 0x1c38387070e0e387, 0xe0e1c1c3838e1c3, 0x8387070e0fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfc00000000000000, 0x0, 0x0, 0x0, 0xffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffc0000000000000, 0x0, 0x0, 0x3fff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffff00000000000, 0x0, 0x0, 0xf, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffc00000000, 0x0, 0x0, 0xfffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffc0000, 0x0, 0x0, 0x0, 0x3ffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffff00, 0x0, 0x0, 0x3ffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff00000000000000, 0x0, 0x0, 0xffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffc00000000000, 0x0, 0x0], fw [0xfc07f00fe01fc0, 0x3f01fc03f807f00f, 0xc07f00fe01fc03f0, 0x1fc03f807f00fc07, 0xf00fe01fc03f01fc, 0x3f807f00fc07f00, 0xfe01fc03f01fc03f, 0x807f00fc07f00fe0, 0x1fc03f01fc03f807, 0xf00fc07f00fe01fc, 0x3f01fc03f807f00, 0xfc07f00fe01fc03f, 0x1fc03f807f00fc0, 0x7f00fe01fc03f01f, 0xc03f807f00fc07f0, 0xfe01fc03f01fc03, 0xf807f00fc07f00fe, 0x1fc03f01fc03f80, 0x7f00fc07f00fe01f, 0xc03f01fc03f807f0, 0xfc07f00fe01fc03, 0xf01fc03f807f00fc, 0x7f00fe01fc03f01, 0xfc03f807f00fc07f, 0xfe01fc03f01fc0, 0x3f807f00fc07f00f, 0xe01fc03f01fc03f8, 0x7f00fc07f00fe01, 0xfc03f01fc03f807f, 0xfc07f00fe01fc0, 0x3f01fc03f807f00f, 0xc07f00fe01fc03f0, 0x1fc03f807f00fc07, 0xf00fe01fc03f01fc, 0x3f807f00fc07f00, 0xfe01fc03f01fc03f, 0x807f00fc07f00fe0, 0x1fc03f01fc03f807, 0xf00fc07f00fe01fc, 0x3f01fc03f807f00, 0xfc07f00fe01fc03f, 0x1fc03f807f00fc0, 0x7f00fe01fc03f01f, 0xc03f807f00fc07f0, 0xfe01fc03f01fc03, 0xf807f00fc07f00fe, 0x1fc03f01fc03f80, 0x7f00fc07f00fe01f, 0xc03f01fc03f807f0, 0xfc07f00fe01fc03, 0xf01fc03f807f00fc, 0x7f00fe01fc03f01, 0xfc03f807f00fc07f, 0xfe01fc03f01fc0, 0x3f807f00fc07f00f, 0xe01fc03f01fc03f8, 0x7f00fc07f00fe01, 0xfc03f01fc03f807f, 0xfc07f00fe01fc0, 0x3f01fc03f807f00f, 0xc07f00fe01fc03f0, 0x1fc03f807f00fc07, 0xf00fe01fc03f01fc, 0x3f807f00fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x3fff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffffff0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffc0000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x3ffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffff0000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0], fw [0xfff8000fffe000, 0x3ffe0003fff8000f, 0xff8000fffe0003ff, 0xe0003fff8000fff8, 0xfffe0003ffe00, 0x3fff8000fff8000, 0xfffe0003ffe0003f, 0xff8000fff8000fff, 0xe0003ffe0003fff8, 0xfff8000fffe00, 0x3ffe0003fff8000, 0xfff8000fffe0003f, 0xfe0003fff8000fff, 0x8000fffe0003ffe0, 0x3fff8000fff800, 0xfffe0003ffe0003, 0xfff8000fff8000ff, 0xfe0003ffe0003fff, 0x8000fff8000fffe0, 0x3ffe0003fff800, 0xfff8000fffe0003, 0xffe0003fff8000ff, 0xf8000fffe0003ffe, 0x3fff8000fff80, 0xfffe0003ffe000, 0x3fff8000fff8000f, 0xffe0003ffe0003ff, 0xf8000fff8000fffe, 0x3ffe0003fff80, 0xfff8000fffe000, 0x3ffe0003fff8000f, 0xff8000fffe0003ff, 0xe0003fff8000fff8, 0xfffe0003ffe00, 0x3fff8000fff8000, 0xfffe0003ffe0003f, 0xff8000fff8000fff, 0xe0003ffe0003fff8, 0xfff8000fffe00, 0x3ffe0003fff8000, 0xfff8000fffe0003f, 0xfe0003fff8000fff, 0x8000fffe0003ffe0, 0x3fff8000fff800, 0xfffe0003ffe0003, 0xfff8000fff8000ff, 0xfe0003ffe0003fff, 0x8000fff8000fffe0, 0x3ffe0003fff800, 0xfff8000fffe0003, 0xffe0003fff8000ff, 0xf8000fffe0003ffe, 0x3fff8000fff80, 0xfffe0003ffe000, 0x3fff8000fff8000f, 0xffe0003ffe0003ff, 0xf8000fff8000fffe, 0x3ffe0003fff80, 0xfff8000fffe000, 0x3ffe0003fff8000f, 0xff8000fffe0003ff, 0xe0003fff8000fff8, 0xfffe0003ffe00, 0x3fff8000fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffc000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffc000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0], fw [0xfffffff0000000, 0x3ffffffc0000000f, 0xffffff00000003ff, 0xffffc0000000ffff, 0xfff00000003fffff, 0xfc0000000fffffff, 0x3ffffffc0, 0xfffffff000, 0x3ffffffc0000, 0xfffffff000000, 0x3ffffffc0000000, 0xfffffff00000003f, 0xfffffc0000000fff, 0xffff00000003ffff, 0xffc0000000ffffff, 0xf00000003ffffffc, 0xfffffff00, 0x3ffffffc000, 0xfffffff00000, 0x3ffffffc000000, 0xfffffff00000003, 0xffffffc0000000ff, 0xfffff00000003fff, 0xfffc0000000fffff, 0xff00000003ffffff, 0xc0000000fffffff0, 0x3ffffffc00, 0xfffffff0000, 0x3ffffffc00000, 0xfffffff0000000, 0x3ffffffc0000000f, 0xffffff00000003ff, 0xffffc0000000ffff, 0xfff00000003fffff, 0xfc0000000fffffff, 0x3ffffffc0, 0xfffffff000, 0x3ffffffc0000, 0xfffffff000000, 0x3ffffffc0000000, 0xfffffff00000003f, 0xfffffc0000000fff, 0xffff00000003ffff, 0xffc0000000ffffff, 0xf00000003ffffffc, 0xfffffff00, 0x3ffffffc000, 0xfffffff00000, 0x3ffffffc000000, 0xfffffff00000003, 0xffffffc0000000ff, 0xfffff00000003fff, 0xfffc0000000fffff, 0xff00000003ffffff, 0xc0000000fffffff0, 0x3ffffffc00, 0xfffffff0000, 0x3ffffffc00000, 0xfffffff0000000, 0x3ffffffc0000000f, 0xffffff00000003ff, 0xffffc0000000ffff, 0xfff00000003fffff, 0xfc0000000fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfff0000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]]
def NN : ℕ → ℕ
  | 4 => 16
  | 5 => 150
  | 6 => 430
  | 7 => 468
  | 8 => 79
  | 9 => 1
  | _ => 0
def HTl4 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfbc5f307d739ab5e, 0xb934b296b91a52bd, 0xb7eed4d8a76fb3e5, 0x900320218ebeb3c3, 0x83758cca69efb0e5, 0x2e0fabff2dccb5e8, 0x21b4b555206ed797, 0x1e9ac4880aa85f9d]]
def HTl5 : List ℕ := [fw [0x7db402327d07296d, 0x754f2dca708270df, 0x7022367f6ea22a2c, 0x6d66ebbd67afcf8d, 0x66c4649265b08554, 0x659cb7bd62ee14ce, 0x62462879623f16cd, 0x617416325e1c10b2, 0x5d66d6d25cb4d3f6, 0x58db848c57dfc81c, 0x5687f320528298f3, 0x50fd28d0504729fe, 0x5024454b4e3823eb, 0x4cfeffe34805bb82, 0x43a4a27a4282cf73, 0x40beeead3f0877dd, 0x3d920a673c4c2ca9, 0x3b12bff33a2baa68, 0x3a277be839cef377, 0x390e1be8370ccb95, 0x3577fcf53401d34f, 0x28c8a82d285da40c, 0x269b701d1ed3df0e, 0x1be72aa61ac6387f, 0x1948f3e517e9b18e, 0x17618ec416136fb1, 0x144036be13e43a8a, 0x12e81c0b129e5ccc, 0xfe25710099c239c, 0x629d54b05fb0c31, 0x4e6e90302f065d7, 0xf3aefc0011bf32], fw [0xe7658327e6e66a0f, 0xe6a4134be6a17bba, 0xe44c9605e246537c, 0xe10075bee01701c1, 0xdc4f524bd2ce73d8, 0xd14c5ce2d08e1929, 0xd07a1aadcf566ec5, 0xcede7a57ce8cc8d6, 0xcd1570f2cbef99fe, 0xcaa9bc40c9c76474, 0xc88186b6c64ab4eb, 0xc5a8a2b9c3a8e767, 0xba9acb31b8c72cb8, 0xb7e7b728b78687e5, 0xb768485ab3d84f89, 0xb29271cbb1d62761, 0xaf401800ac5fa9a7, 0xac28b68cabc033ff, 0xab02d22daa71c375, 0xa93ef167a700f1c3, 0xa61dea4aa60f6400, 0xa32952ea9f6f3d70, 0x9c81d6099c57f57e, 0x9af6f2949aecbef8, 0x9abcff4c9a706318, 0x977f9d839718b691, 0x963bfdaf92d0a0c5, 0x9251d94f90d4a713, 0x8f1b72d786830f9a, 0x8641fb5c85b6a18c, 0x855eddc08440ab09, 0x83463b397fe1917e], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfecbe16ffc7efeb3, 0xfb2cb3a5fad1dc09, 0xf836b1a1f672d0db, 0xf5465f6df434d137, 0xf40081aff385dffa, 0xf21f9733f1e8fa9c, 0xf1bf9deef1ba2757, 0xf184d922f14c7852, 0xf0f13dcff0d9b975, 0xf05b81cdef326b0c, 0xeddee07ae8b90b1f]]
def HTl6 : List ℕ := [fw [0x2c6d2ea92b58ea5d, 0x2b3da11d2afb52de, 0x2946666f293c50ca, 0x27b2912023955187, 0x22b5c0272276fb0f, 0x21b5f0cb217110d0, 0x213f0d1020d6bf32, 0x1f8ef7ed1ecdbae9, 0x1de87dcc1d9e1ffc, 0x1d8fb4001d467222, 0x1bda12821b49c6d1, 0x1aa9ad3d199cd49a, 0x196d22b8195c74fa, 0x17d8f53d17a1d06b, 0x17700e12176b25c5, 0x16af312015799ae1, 0x1569d572141a3dc0, 0x13a3e82112052bb7, 0x10aab7fc109b3c92, 0x101575ab0fb5b436, 0xf8a65c70ecef332, 0xd94605d0d891574, 0xca4c3160c9fc605, 0xbd8db6b0bb61997, 0xaa11d0f0a9e75b2, 0x9da793e0978fdcb, 0x7a934660777ad78, 0x740d4c2066fbbf3, 0x577dec405012a1f, 0x48a8151031866ab, 0x316693a02563409, 0xee33b000e590f9], fw [0x4bc3f59a4b0b09c1, 0x4aeac6f1498b50a4, 0x4921d35948a7e46d, 0x474eaad7471188ca, 0x46dc678646bcbab7, 0x46319c5645fc5fc9, 0x4494852d43d7d965, 0x43ca1fcd42b103c1, 0x42283f854167ec7e, 0x41539b3f40f895da, 0x40732faa4022e3ef, 0x3ff8b0893f669c2b, 0x3f2cd8a33f2b65b5, 0x3f047d5b3efb6ae3, 0x3ef121203dd1cda0, 0x3d42a08c3d266c66, 0x3cb8a6c03c548546, 0x3c3c67963bc0e9f3, 0x3b628ba03af689d8, 0x3adcda7439565785, 0x39248bfc387c44f8, 0x3803354a37388e69, 0x372e21fb370ccb95, 0x3679591e342bf54e, 0x3238d39b320786d6, 0x3173bf6f31157784, 0x30a6c095304a5685, 0x3048e4df301d8bd0, 0x2ff03fb22fdf3031, 0x2f1c42292ea57042, 0x2e2372ef2df889e9, 0x2dea1d592d811fe7], fw [0x7029372070138026, 0x6ea4f0446e9afe88, 0x6d787cb46cecb7ec, 0x6cd0d4ee6bc7040d, 0x6b9470596b1e4438, 0x6b016b1c6aaa60ae, 0x6a1fdd7369d08f93, 0x68ec2a036859649e, 0x67928fef67839874, 0x659cb7bd6595e49e, 0x6508322164ff906a, 0x6418a00462ad1cf4, 0x611b0d9c60eca873, 0x5f9670f25f8654ba, 0x5f3c46b75ed9c9e0, 0x5def165e5dcf1c06, 0x5d1374355cb59014, 0x5a9e453b5976e75d, 0x58ada7e857aa54bd, 0x5707952e56f0e0e3, 0x56d7e5565691edfa, 0x563b6c3f553db6db, 0x54eb70fa546f0350, 0x546bcfbb53b11d1c, 0x5379d6155331b577, 0x5315815152ea20a7, 0x5177d991516f38df, 0x5151a08b50f9816a, 0x50742939501a7fbf, 0x4fbd87cd4fad1103, 0x4e34bd9d4e2fa69e, 0x4d6025474c5f815f], fw [0x95eaab0e95df103a, 0x9514000b91f4b257, 0x91eaeaa7916d917b, 0x8eb15b3e8d56c363, 0x8d43ad3a8cf57642, 0x8cc3b5408c67411c, 0x8bdd3d088ba339af, 0x8a761257895fdc0a, 0x894788b0894440cf, 0x89024e67879bfb44, 0x86b4178484feae31, 0x84fb568784f3f34c, 0x8440ab0982feef78, 0x82c082d881dc77b4, 0x81a7418c81511040, 0x814af80c81011904, 0x804f13de8047a914, 0x80027ab37ed17f6e, 0x7eace6c57e947c4a, 0x7e4dc38b7e0e3bb3, 0x7d9b9efc7d130fa5, 0x7cd09b847c9a407a, 0x7b6db4107adedfe6, 0x79d3a03279a9d34a, 0x79a8bf967958cae4, 0x77bb86fb77b7b971, 0x778a0c9a76bca723, 0x761f4fe475d8c6f1, 0x7575c06e74b8d99e, 0x71feaeed71388df3, 0x712b240b711732be, 0x70d2b6fe70cd0422], fw [0xc15154f1c0935b61, 0xbf70e39dbe7b1b67, 0xbe4168f2bd5d1694, 0xbceb6f7ebcc936f5, 0xbc96044abc52e5dd, 0xbbcdab40bb637a35, 0xb8f10e11b85f2b1b, 0xb6fc06fab6594d17, 0xb62118ccb4fde226, 0xb3d84f89b2f60ba3, 0xb29271cbb0e8b4c0, 0xb044d538afa2d702, 0xae707ea6ae3f23fe, 0xad936fc5ad5c7caa, 0xad2b4a80ac0a9e2b, 0xab0314f6aaf8c7e9, 0xaaa8423fa8ebbcd1, 0xa8644380a83682f1, 0xa81b39d3a7b68a47, 0xa7a7028ea7848015, 0xa72381a0a663d0f2, 0xa65e1b20a50cc0b7, 0xa2e48b2da29f8215, 0xa29b76daa1a48eb6, 0xa1a2e2c4a0fa38f7, 0xa0d796149f23904b, 0x9d7419b69d325762, 0x9ce697b19bccd4ef, 0x9bb957149b6e769c, 0x9b6b765d9ab8d655, 0x9733f5e996bf3018, 0x96a375a9964e3647], fw [0xe3fee7b7e3e84076, 0xe3d7551de3490091, 0xe28b7e44e1e862b0, 0xe1dab386e14d6faf, 0xe147b03ee120cb07, 0xe10ba9cee10b4de5, 0xe0ae1240dfc63312, 0xdf609b8cdf4a3a2b, 0xdf1f7ab4de2e21fb, 0xdd941c8fdc288fd6, 0xdbfc338ddb0b42eb, 0xdaeed33ddae03305, 0xda7eb1a7d92ee5e6, 0xd92c1b36d7a2e130, 0xd6820fefd66d6e1d, 0xd4d1d4e5d3ce39de, 0xd39180d4d365b1f8, 0xd35b47b5d3073a7f, 0xd2fbd2a5d1fb9bd5, 0xd1c61f7bd13a8744, 0xd086fb79d0347ade, 0xd01292a9cff4a986, 0xcfe09c0acf7c7809, 0xcf105728ce8cc8d6, 0xce85ab26ce638626, 0xce15e758cd3ddea7, 0xcbf8500acb3cbdec, 0xcb31b61cc9d970cb, 0xc9ce1feec93065c9, 0xc75f2d72c6e0273f, 0xc51c4679c38203fe, 0xc30eba4cc217a435], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff8a85f1ff46f7c8, 0xfedfb998fe318426, 0xfcd62e62fc23854b, 0xfab551b3fa890a7f, 0xfa672a11fa0fc41f, 0xf99fba0ff88cf647, 0xf7dd1861f7dc21b3, 0xf79e69bcf736c529, 0xf72f55c6f6db195e, 0xf5e34a87f5c9d136, 0xf57148c5f5346aef, 0xf51feb07f412aac6, 0xf31feabbf29d4096, 0xf26a80b6f1d09de2, 0xf1c78b6af12d87a5, 0xf0ed9669f06b4f4b, 0xf03cfb42eed86e2a, 0xee00cfc5ed01613e, 0xebef0091eaff1ec0, 0xea3ee98fe7ecb5c9, 0xe7d1e0d6e7518228, 0xe727a19de68dfca2, 0xe533dc1ee4ab189c]]
def HTl7 : List ℕ := [fw [0x2384d8a822614b81, 0x220eb566214df0b2, 0x213f0d10205690fe, 0x1e7fedcc1e355e1c, 0x1dd6e6a31dcb7ec9, 0x1d7818181d1cfac1, 0x1cecbdb11c0da930, 0x1ae23ecd1aa5045d, 0x1a641bce19f63287, 0x195c74fa1955574a, 0x183be644180d8acb, 0x1713cf4e1569d572, 0x15598e4f1500a17c, 0x1420eceb140011ed, 0x13f264cd13b48e0c, 0x12c7111f12b7ad5b, 0x12a9ea81108dc5d2, 0x10723315102b1965, 0x1001ac830fdaea11, 0xebddab30e3c3a0e, 0xda4e0810c840db6, 0xc1ed3c40a9e75b2, 0xa3137e10a1ceed0, 0x9de485008615680, 0x833e13f07bb1ba2, 0x777ad7805ced8fc, 0x5a9351e047ab568, 0x43e04ac0370da4e, 0x32ed73f02cac1c7, 0x24cd159015a749b, 0x128f93b0123d92b, 0xb4821b004a1214], fw [0x4024e73e3eb624cd, 0x3ea144cb3def96df, 0x3d2bdea63d266c66, 0x3d23a6073ccbdc78, 0x3c49e0ed3bbad5d9, 0x3b628ba03b3afb6f, 0x3b0ca76639a81a4e, 0x399f57c8398d2496, 0x38531d3437bb889c, 0x3789a53e34f8214a, 0x34a63339345124d0, 0x33c828ef32cc0d2d, 0x3252692431b0b9d3, 0x315da8c630bad54c, 0x30598bbe30105333, 0x2fa4e7bc2f4d02e3, 0x2ece93db2ec7e8ff, 0x2ea570422e3716a2, 0x2e1c553f2cdc708e, 0x2caa5faa2c7891a4, 0x2c175c622bb5d579, 0x2b7d02322b189be4, 0x2b1675092ab4185e, 0x2a3047b02a1f4b9e, 0x2a19e64f29ef26d8, 0x293c50ca28c70fe2, 0x2800ad6d27febaaf, 0x27e85a812777d4de, 0x26d5252826cbdfb1, 0x26a395d42650002d, 0x262859c524d9e533, 0x24acef9e24270972], fw [0x65c1e12b6568a5b6, 0x65431993646c80b9, 0x640698d36258bc55, 0x62362ce26196ff1a, 0x603981915f7d54e9, 0x5e7394405c003901, 0x5b4a74815af74a57, 0x5aef0b4c5a88a421, 0x5a85605559e3a676, 0x58c4c35b573513d5, 0x567db13f55a11824, 0x556e21d154e326ed, 0x5449494c5395ce29, 0x53828c2152ea20a7, 0x52baf16352475997, 0x521080e151e3384a, 0x51947dd650c18f43, 0x502bea974fd0d63e, 0x4f5a2d704f3cf5b6, 0x4eb583034e8640fd, 0x4df8568b4d05225d, 0x4c07a7fd4bbc8543, 0x4a5a4f0149dbaa8b, 0x49b73dda49af65bc, 0x491c6dea4812febe, 0x46b141de46aa9586, 0x469e88854584fdd7, 0x43bae13d435ca26b, 0x426e15e0423191de, 0x4206714d4123f551, 0x40e5ffcd40de5a57, 0x40b2f6ab40941903], fw [0x88e033fa88d2fade, 0x87ee9dfe865889b6, 0x84b996558463cf4c, 0x83f4381b83eb25a3, 0x834bf11782db07aa, 0x829160cb81dc77b4, 0x80dbf43f80befc33, 0x804936a0800fe97e, 0x800281c97ff09132, 0x7efba16d7e39ec5c, 0x7c35b0b47b132422, 0x7a6048617a47ffcd, 0x79b96a3379b90010, 0x797a78c479751c61, 0x7850cc067825f7fb, 0x771be8d67640831f, 0x7628967c753638d3, 0x75007f867432e527, 0x740bfce9736336cd, 0x72a1d460720f7099, 0x7187b8e4704c5862, 0x702a16ca6fd2bb61, 0x6fccf7126ec9c5af, 0x6d856c466ca24be0, 0x6ba66b516b39e06b, 0x6ac4d4a56a6dafb6, 0x6a5ea40c6a351fc6, 0x69abc84b685ccc1e, 0x684718d468161e41, 0x67c1dbcd678392c1, 0x676014a6670e578c, 0x66e2b470665b7bcb], fw [0xaae9938aaacc082c, 0xaab76299aa57adfd, 0xaa36b7c9a9a32518, 0xa920b414a8bec27d, 0xa80b8edaa7e32054, 0xa7853c33a6f596dd, 0xa663d0f2a5abfef9, 0xa446937ca2f659f3, 0xa2bed6c6a27a00dc, 0xa240e6eca1a79175, 0xa10b185e9e80c93b, 0x9dcded7a9db9ccc6, 0x9d7c9f8c9d76043f, 0x9cd7c7749c027018, 0x9b104fd399f55713, 0x99da3a8e98ff52bd, 0x98b223989877958c, 0x96ecc87796a53e6b, 0x96592f449514000b, 0x9495560193d165c4, 0x937a52789378cee6, 0x9377908c93028dba, 0x918c66d6910b9632, 0x8fdbc5808f64314c, 0x8f61afb18ede4c68, 0x8ea785848e3c1a56, 0x8ddde78c8cf57642, 0x8c23475e8c068c32, 0x8b03c44a8ac85ca8, 0x8a2bdff289fb11d4, 0x89c0cd3f89732efa, 0x8911f3f989054c1c], fw [0xd0249547cf105728, 0xcea470b8cdd10c63, 0xcd902ef7cd0446e9, 0xccae36dccc381694, 0xcc20bc5fcb31b61c, 0xcb1b08a1ca695f78, 0xc93065c9c91d6faa, 0xc6859751c655c796, 0xc640cb00c5cdcc27, 0xc5ae8c05c58a846e, 0xc5593587c4786bb5, 0xc3c6a3a8c3c608ad, 0xc28b331ac2326d4d, 0xc202ca65c0dbd072, 0xc0933d8fc0456c8d, 0xbe6e29ccbda4d8a7, 0xbd81e3c8bbe6dedd, 0xbb0da468bae32c45, 0xbad6213bba820eeb, 0xb96aaaa7b8dbbb84, 0xb8adebb1b7bc640b, 0xb795e6eeb76a2f16, 0xb709884ab6640ef8, 0xb628117eb5edf057, 0xb5d1173bb57a0ccd, 0xb5632923b4ef8992, 0xb3bbd622b394ab04, 0xb280cabbb27637c6, 0xb2623c0eb2592996, 0xb2534493b1a068d2, 0xae417674ae105bc4, 0xacb6f02eacad9ac2], fw [0xf3c6354df387590f, 0xf333ef9ff1f32dbf, 0xf19dffc3f075e8cd, 0xf070ce58eefa8f09, 0xeef8466aee7e2cc9, 0xed65e81fec926e33, 0xec743ad5eaff1ec0, 0xeace94f0ea5dc898, 0xe9f33c6ae97fcef2, 0xe9603017e893edd7, 0xe843c5d5e835930e, 0xe7ec19e6e7b643d0, 0xe6929d84e63b227c, 0xe42ce6aae3f7109f, 0xe3c0214ee306a903, 0xe202aef7e150664a, 0xe147b03ee11de266, 0xe1061e70e090d7f1, 0xe05342afe05340d2, 0xdfbd0a41df4e9951, 0xdf3ecd1fdf1f7ab4, 0xde948a5bdd81c56a, 0xdc8d5f96dc3d3d9a, 0xdbaeead8db4e38af, 0xda1a14dad9813995, 0xd981075dd7f1df50, 0xd736ed3bd6e0ad43, 0xd6d1163bd6c9c85a, 0xd6ace927d672e5ce, 0xd4df5cf0d26c444c, 0xd2467e23d2175654, 0xd20d62bdd12cdab9], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffcd8e45ff8a85f1, 0xfea9e7f9fe09f480, 0xfdc5b7c2fc8f724f, 0xfc81b26ffb28b3ec, 0xf90ed01df86a8b47, 0xf8631be4f80864a9, 0xf79e69bcf6da4a4a, 0xf699896af65c06b9, 0xf5f7ccb3f5dd2e98, 0xf5952d23f4d6ba25]]
def HTl8 : List ℕ := [fw [0xc52ff480c202ca65, 0xc005e4f2bcdf1cb8, 0xbc576503b59480c4, 0xb316c4f3b12b27ea, 0xb0918d4ab012c5b2, 0xaed644f2ad05d901, 0xa2bed6c6a14d5d5e, 0x9db9ccc69c6429f5, 0x99852f2294ab56aa, 0x9486e9f992e2aadd, 0x9180edfd917a41a5, 0x8af4935d83eb25a3, 0x7f75df587e97d50e, 0x79751c6176858198, 0x740bfce96ef6b591, 0x6ca24be066dd554f, 0x603981915ef0990a, 0x5d87597a5ad158a2, 0x5aaa9630556e21d1, 0x5500e40052475997, 0x51947dd64f0db0cb, 0x433a376b426e15e0, 0x3ccbdc78394dd8ed, 0x316249a82c20126e, 0x2c175c622b22eed3, 0x2b22ecf629ef26d8, 0x28c70fe22851718e, 0x1faf091419741cdc, 0x140011ed11107724, 0x109d784b0ebddab3, 0xbab7c9608518fec, 0x551bb0f024cd159], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffff9112293, 0xf59bb44bf5870eb8, 0xf50663e8f3f06033, 0xf2db3af9f07bab18, 0xe6929d84df650220, 0xdbaeead8d4fb8c11, 0xd3afe019d2467e23, 0xcac03d51c93065c9]]
def NB : ℕ → ℕ
  | 4 => 1
  | 5 => 3
  | 6 => 7
  | 7 => 8
  | 8 => 2
  | _ => 0
def HB : ℕ → ℕ
  | 4 => 0xaa85f9d
  | 5 => fw [0xe8b90b1f, 0x7fe1917e0011bf32]
  | 6 => fw [0xe4ab189c, 0xc217a435964e3647, 0x70cd04224c5f815f, 0x2d811fe700e590f9]
  | 7 => fw [0xf4d6ba25d12cdab9, 0xacad9ac289054c1c, 0x665b7bcb40941903, 0x24270972004a1214]
  | 8 => 0xc93065c9024cd159
  | _ => 0
def HT (s b : ℕ) : ℕ :=
  match s with
  | 4 => HTl4.getD b 0
  | 5 => HTl5.getD b 0
  | 6 => HTl6.getD b 0
  | 7 => HTl7.getD b 0
  | 8 => HTl8.getD b 0
  | _ => 0
def PTl4 : List ℕ := [fw [0x1203003220200, 0x2134000303230074, 0x3400046304007530, 0x4003734000453200, 0x3b340000c340005, 0x1341005934000193, 0x4000093410001204]]
def PTl5 : List ℕ := [fw [0x37313019634000, 0x2930501a83400041, 0x250001d313004233, 0x200df350000f2500, 0x19c340000e302008, 0xe305002f35100093, 0x2300e77020069340, 0x11c254002c34200, 0x2733000c9340012d, 0x74001a130500cf30, 0x400af30200642150, 0xd352006130500e, 0x7100006c30300b73, 0x50001e25200c1340, 0x12d104009335001, 0x2735100e710100ad, 0x604003f303008220, 0x2005200000953500, 0x9f350001735100e, 0xa340008435001153, 0x51012d1000072340, 0xa925400a335100, 0x6b34100b23200052, 0x7020106341016922, 0x1003d340016e3040, 0x912540088254002, 0xc302004234201423, 0x4000ad70200ec340], fw [0xad10101a330100, 0x1834100a43210045, 0x25400b2352012b64, 0x2010735200843300, 0x2e2540136220000, 0xb250002a25400e77, 0x1012b7400026254, 0x6b351008f34001, 0x2b1010089350012b, 0x741013720400ad10, 0x400fc30400392510, 0xce3310085351000, 0x22540137203003c3, 0x100173010097313, 0x95340007a24200, 0x532210150702001a, 0x2500000305005260, 0x300af34200283510, 0x27350012b100010, 0x9314005210400183, 0x5100693230036351, 0xea33000ef20500, 0xa420300521030063, 0x3030070205013434, 0x2b22100527040, 0x18020200e760300b, 0x8340004f21500132, 0x2100521020034250], fw [0x22340005, 0x2101007425400521, 0xa025000b2350, 0xd5330002c35200, 0x12330008334000d0, 0x350005f254005925, 0xad603005e2540, 0xa33310028314000, 0xc350002734000ab3, 0x5101042050067305]]
def PTl6 : List ℕ := [fw [0x8206002875200, 0x4d60301952600000, 0x206004d000012335, 0x2006432000141040, 0x75750010aa20003, 0x1351001f22000a4b, 0x51000d1040017216, 0x3b100010634001, 0x8e20600c6265003b, 0x713010d341000420, 0x600bc26501b26510, 0x2d00001ca30100f, 0xb260006026000286, 0x200a410000f5260, 0x28000007b33000, 0x9351014a26000bd, 0x30100f4743013f20, 0x200af26501767400, 0x11b3500075702004, 0x335000ef36200146, 0x4005d7020056201, 0x2d640001400000, 0xff330000d604002d, 0x652000d000001471, 0x4004d70200751000, 0x9c265009b262017, 0x6702018f20601d33, 0x3018c20600d8201], fw [0x158261003d20600, 0xb93010012331007a, 0x702009236300f410, 0x12731200212040, 0x5d1030021203007, 0x4203005d75300c72, 0x62001c260017e750, 0xce330017675000, 0x4d103014226001a1, 0x2600001331001461, 0x30043360000d6010, 0x4d75300c6341014, 0x6312007f362013f2, 0x600091201007a000, 0x7333001a834001, 0x6935000bc3030019, 0x26000a6350017e74, 0x3b10300b93510, 0x5d651010e206001, 0x8206003b75300f42, 0x5400aa26000ed226, 0xb3341004d70100, 0x2d1020133100005d, 0x603010ab40004a26, 0xa4702019f7010, 0xf4751012e341005, 0xd000002d64201232, 0x6000f46500028102], fw [0x64330001410200, 0xc635101592650028, 0x704000d105016620, 0x3008f260007a6520, 0x15026500a4103001, 0x410500c731600756, 0x52007f332000c260, 0x147265000d10200, 0x14302002d10101b4, 0x3500182261007334, 0x1470200622600, 0x10b3600179261000, 0xd7050009303011a6, 0x301373400177351, 0x5d652009225100, 0x23206009921400f0, 0x204004d652001f36, 0x1002d65400141030, 0x137330000d613007, 0xa10300a460300263, 0x4201d3340000d103, 0x4726100d426000, 0x7a75300a4000009a, 0x2600141312004126, 0x2016a34000482060, 0x13420600c8350003, 0xb65200c126001202, 0x6500a026000f0206], fw [0x117206009e20200, 0x3521000c7201015d, 0x260008e351004d10, 0x40001351002d6500, 0x10a000007a603001, 0x4101015a261000d7, 0x1500f5202007a102, 0x2d75301c426101, 0x932020028603003b, 0x101003f220017e10, 0xe5260017e2540, 0x4b3030137360003, 0x130100f635101772, 0x65003b1040075740, 0x154261012b34000, 0x5a206002d103014d, 0x260007a751017222, 0x6003a26000702060, 0x17e7510014605007, 0xb340007a75400281, 0x40130260000d602, 0x4d65101c770100, 0x9926100f46400045, 0x26000e226100c320, 0x200ce32000281030, 0x94206002d741000, 0x202005d60100bb3, 0x6100b82600009301], fw [0xac3200014b0200, 0xef3420133102018a, 0x3500064350000936, 0x1018c202003b7020, 0x1337520050361010, 0xa651014735100072, 0x65011a7020003265, 0x1b2100019f65100, 0x75340004d1050176, 0x3400075b40011b36, 0x176b4000b32060, 0x8e3410092241003, 0xb603011a10300992, 0x51011a753003b105, 0xce340010633000, 0x14625002d100002d, 0x743007726001d210, 0x3134100a46120, 0x430200a5361010, 0xa102010a75200502, 0x60000f26000b9341, 0x26362017610000, 0x5d6040028105013b, 0x206000626001a826, 0x5016a30300bb3010, 0x751010092261003, 0x1361007a10000123, 0x5100ac3300009341], fw [0x5f265001d26000, 0xac350002f2610107, 0x20600f4102000d62, 0x4011a10200572650, 0x2b2620036212001, 0x2341002126001512, 0x600051262004f265, 0x4e265001126001, 0x1c206011a1000046, 0x2650066206003b71, 0x400e630600f47410, 0x2810000e1260000, 0x1341011a75101c12, 0x6001336510083261, 0x8e301003822601, 0x1a7540037265000d, 0x714016e301006235, 0x100ad350005b2610, 0x3bb51003126501a, 0xc35000f020300ee2, 0x300087340002d254, 0x2c262001410000, 0xf4101001462400a5, 0x350000d100000526, 0x7b320007b3500, 0x4201002d751005, 0x82600075105011a6, 0x52010aa30009a361], fw [0x3321001d27040014, 0x72300f2260012120, 0x30133603008a2260, 0x11a101010ab10012, 0xb3300064262000d1, 0x10133a0500ce350, 0x26210008526501, 0x1523001336020081, 0x265003b60401b270, 0x40152216011a1040, 0xb1202007c26500c, 0x7302005d10000313, 0x3100f4753011a604, 0xbc340000d72300, 0x7326500722650114, 0x321004d100002635, 0x2005c20201a83030, 0xb3351001470300f, 0x410300af34000652, 0x650181206000d703]]
def PTl7 : List ℕ := [fw [0x46630028a0600, 0x2376100186500040, 0x7040043360001f10, 0x5004620600242500, 0xc7030028606001, 0xa1060021a6000202, 0x7600147200021761, 0x101001810600, 0x1433000383600000, 0x751001a613000066, 0x1001f26500171000, 0x14a650017716000, 0x1201002c370001a1, 0x500013600017714, 0x28761001810500, 0x7020016360001c, 0x2270017101000400, 0x3937100281050, 0x42b400042a20001, 0xa265001922700141, 0x6001f6600046207, 0x24361001635000, 0x182650003270001d, 0x2700013106001627, 0x6001a76200251040, 0x237530000000004, 0xf01001fb0400281, 0x141050018762], fw [0x29276000b75100, 0x47705000c1000004, 0x6520033260000b10, 0x7652000b7020, 0x231060004260001, 0x8712000c60200343, 0x50001f6500023760, 0x1b370002510500, 0x46610042a600017, 0x6120021106002627, 0x6001fa6500231050, 0x433700031b30000, 0x652004e37000336, 0x4004a370002e270, 0x31b20001770200, 0x252650027370000b, 0x7500034370001861, 0x3003175400071010, 0x242760045a30000, 0x6630040f050045b, 0x40000a3600000b40, 0x43350000774100, 0x232650007651001a, 0xa65002f260001f10, 0x6002576100041030, 0x293500004702004, 0x5b100040e020018a, 0x6500047530017610], fw [0x37276003110600, 0x3627600052500035, 0x2760000103003427, 0x6003e60300071000, 0x192070016340003, 0x1105001476000041, 0x200007620033a60, 0xf641002d27000, 0x10270000b6520032, 0x2270023750000635, 0xf65200336600, 0xa600004660003, 0x1265000c65300077, 0x420003350002c360, 0x7665003376200, 0x47540049340003f, 0x360000bb40002f27, 0x600001020045a200, 0x47510025a65003, 0x17610045a60002e2, 0x76002d2760001352, 0x3e602002c27600, 0x2b227002a2270023, 0xa65003a360000075, 0x4001810000076400, 0x28106000c101002, 0x51060021a05000b1, 0x1002c3500000753], fw [0x40e42000b10300, 0x4b2700008270000f, 0x7510003260003434, 0x637000256400, 0x33603000c752001, 0x43200040f0300493, 0x60003e1060001370, 0x146650040f4300, 0x1036000137540040, 0xf040013751001761, 0x4002426000047500, 0x40e050035360000, 0x7103000f10100137, 0x5000137020000100, 0xc102003d27600, 0xb10200041040007, 0x102003e606003310, 0x3c27600176160, 0x31a65001c207000, 0xc6600042a3000041, 0x1000f7430007750, 0x31b40001365200, 0x3a2270033106000f, 0x742000b754000f66, 0x5000b66000392760, 0x147400000104000, 0xc6650004762000b7, 0x5300482700017613], fw [0x18752002232100, 0x40e5200471000017, 0x7120017705004761, 0x200493300040e210, 0x14104002e240000, 0xf76000407010040f, 0x32002f2030015360, 0x6360001410300, 0x13104001a1020018, 0x6020018102001710, 0x2000710400047640, 0xa300005261000, 0xf763001475100421, 0x6000c7640014b20, 0xb764000410500, 0x3a37000363700040, 0xe030028206004622, 0x70040f0200493700, 0x41270000c712001, 0x7765000f10300007, 0x640017764000c104, 0x24270001537000, 0x14101000b1040040, 0xe040040100000f10, 0x2000010500163700, 0x1a6020040e53000, 0xc103000ca3100482, 0x60000ba300013102], fw [0x1f763001434000, 0x8272002d2600049, 0x3500004106002110, 0x3003ea050014b400, 0x2600028604000, 0x4100000726500093, 0x6000131050013100, 0x6276000527600, 0x1f103000e270001a, 0x76100236400004a6, 0x47702002f2500, 0x187640007760000, 0x32760000106001f1, 0x2001e2700039270, 0x2276003535000, 0xf750001a101000f, 0x7530001276001410, 0x21101000c7540, 0x18104003c270000, 0x7500017105003ea, 0x600363600014b30, 0xf104001a10400, 0x4b4000393050029, 0x3210034360000b10, 0x5003220700147300, 0x147640005351001, 0x71040047101001a7, 0x5200137640042b10], fw [0xf106004126000, 0x1a6140031601000c, 0x106000b106001476, 0x10021100001f7530, 0x122760039260001, 0x36600034330003e2, 0x60013762000f105, 0x1f104002e26000, 0x243710009270004b, 0x206000c105004050, 0x152500007a650, 0x2e250001a751002, 0x3763000c650003c2, 0x6000147500010227, 0xf265001633000, 0x187540021660000e, 0x272000d276002565, 0x21603000a3700, 0xc2650013b40000, 0xa2720021764002c3, 0x4000071060017106, 0xf761000537000, 0x23103000c762001a, 0x10000006600040e0, 0x1000b76200012500, 0x187040009227003, 0xe100000710500211, 0x400353700014754], fw [0xf64000212, 0x60000fa650028603, 0x23104002f27000, 0xca650021602002c, 0x3300015276002e23, 0x4576000142650, 0x2f2400042760002, 0x1105002b20700186, 0x6000053600025660]]
def PTl8 : List ℕ := [fw [0xe52000076000, 0xf430000f420000, 0xe540000e63000050, 0xe5100004020, 0xe430000e32000, 0xe4000007530000f, 0x6300001040000405, 0xf200000f1000, 0xf410000e200000, 0xf620000e640000e2, 0x100007630000e500, 0x4040000103000, 0x50300001020000e, 0x6500007500000400, 0x1000000f5400, 0xf520000f640000, 0x50500007430000f6, 0x1000074200006650, 0xe300000501000, 0x64000006520000f, 0x4000004060000e62, 0x1010000f5300, 0x40100007410000, 0x6510000e530000e6, 0x10000f5100000000, 0x4030000502000, 0x6620000f3100005, 0x40000f300000661], fw [0x50600, 0xf650000e410000, 0xf500000e600000e1, 0xf210000a650, 0xf600000106000, 0xe420000e3100001, 0x50000f320000265]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 4 => PTl4.getD b 0
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | 7 => PTl7.getD b 0
  | 8 => PTl8.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 4060 (Sgen 4060 9 xsT PT) NN (idxGen NB HB HT) id poolT s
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
theorem h_5_144_6 : span (Z 5) 6 144 = true := by decide +kernel
theorem j_5_0_24 : span (Z 5) 24 0 = true := @span_join (Z 5) 12 0 12 h_5_0_12 h_5_12_12
theorem j_5_24_24 : span (Z 5) 24 24 = true := @span_join (Z 5) 12 24 12 h_5_24_12 h_5_36_12
theorem j_5_48_24 : span (Z 5) 24 48 = true := @span_join (Z 5) 12 48 12 h_5_48_12 h_5_60_12
theorem j_5_72_24 : span (Z 5) 24 72 = true := @span_join (Z 5) 12 72 12 h_5_72_12 h_5_84_12
theorem j_5_96_24 : span (Z 5) 24 96 = true := @span_join (Z 5) 12 96 12 h_5_96_12 h_5_108_12
theorem j_5_120_24 : span (Z 5) 24 120 = true := @span_join (Z 5) 12 120 12 h_5_120_12 h_5_132_12
theorem j_5_0_48 : span (Z 5) 48 0 = true := @span_join (Z 5) 24 0 24 j_5_0_24 j_5_24_24
theorem j_5_48_48 : span (Z 5) 48 48 = true := @span_join (Z 5) 24 48 24 j_5_48_24 j_5_72_24
theorem j_5_96_48 : span (Z 5) 48 96 = true := @span_join (Z 5) 24 96 24 j_5_96_24 j_5_120_24
theorem j_5_0_96 : span (Z 5) 96 0 = true := @span_join (Z 5) 48 0 48 j_5_0_48 j_5_48_48
theorem j_5_96_54 : span (Z 5) 54 96 = true := @span_join (Z 5) 48 96 6 j_5_96_48 h_5_144_6
theorem j_5_0_150 : span (Z 5) 150 0 = true := @span_join (Z 5) 96 0 54 j_5_0_96 j_5_96_54
theorem z_5 : span (Z 5) 150 0 = true := j_5_0_150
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
theorem h_6_420_10 : span (Z 6) 10 420 = true := by decide +kernel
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
theorem j_6_408_22 : span (Z 6) 22 408 = true := @span_join (Z 6) 12 408 10 h_6_408_12 h_6_420_10
theorem j_6_0_48 : span (Z 6) 48 0 = true := @span_join (Z 6) 24 0 24 j_6_0_24 j_6_24_24
theorem j_6_48_48 : span (Z 6) 48 48 = true := @span_join (Z 6) 24 48 24 j_6_48_24 j_6_72_24
theorem j_6_96_48 : span (Z 6) 48 96 = true := @span_join (Z 6) 24 96 24 j_6_96_24 j_6_120_24
theorem j_6_144_48 : span (Z 6) 48 144 = true := @span_join (Z 6) 24 144 24 j_6_144_24 j_6_168_24
theorem j_6_192_48 : span (Z 6) 48 192 = true := @span_join (Z 6) 24 192 24 j_6_192_24 j_6_216_24
theorem j_6_240_48 : span (Z 6) 48 240 = true := @span_join (Z 6) 24 240 24 j_6_240_24 j_6_264_24
theorem j_6_288_48 : span (Z 6) 48 288 = true := @span_join (Z 6) 24 288 24 j_6_288_24 j_6_312_24
theorem j_6_336_48 : span (Z 6) 48 336 = true := @span_join (Z 6) 24 336 24 j_6_336_24 j_6_360_24
theorem j_6_384_46 : span (Z 6) 46 384 = true := @span_join (Z 6) 24 384 22 j_6_384_24 j_6_408_22
theorem j_6_0_96 : span (Z 6) 96 0 = true := @span_join (Z 6) 48 0 48 j_6_0_48 j_6_48_48
theorem j_6_96_96 : span (Z 6) 96 96 = true := @span_join (Z 6) 48 96 48 j_6_96_48 j_6_144_48
theorem j_6_192_96 : span (Z 6) 96 192 = true := @span_join (Z 6) 48 192 48 j_6_192_48 j_6_240_48
theorem j_6_288_96 : span (Z 6) 96 288 = true := @span_join (Z 6) 48 288 48 j_6_288_48 j_6_336_48
theorem j_6_0_192 : span (Z 6) 192 0 = true := @span_join (Z 6) 96 0 96 j_6_0_96 j_6_96_96
theorem j_6_192_192 : span (Z 6) 192 192 = true := @span_join (Z 6) 96 192 96 j_6_192_96 j_6_288_96
theorem j_6_0_384 : span (Z 6) 384 0 = true := @span_join (Z 6) 192 0 192 j_6_0_192 j_6_192_192
theorem j_6_0_430 : span (Z 6) 430 0 = true := @span_join (Z 6) 384 0 46 j_6_0_384 j_6_384_46
theorem z_6 : span (Z 6) 430 0 = true := j_6_0_430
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
theorem j_7_0_48 : span (Z 7) 48 0 = true := @span_join (Z 7) 24 0 24 j_7_0_24 j_7_24_24
theorem j_7_48_48 : span (Z 7) 48 48 = true := @span_join (Z 7) 24 48 24 j_7_48_24 j_7_72_24
theorem j_7_96_48 : span (Z 7) 48 96 = true := @span_join (Z 7) 24 96 24 j_7_96_24 j_7_120_24
theorem j_7_144_48 : span (Z 7) 48 144 = true := @span_join (Z 7) 24 144 24 j_7_144_24 j_7_168_24
theorem j_7_192_48 : span (Z 7) 48 192 = true := @span_join (Z 7) 24 192 24 j_7_192_24 j_7_216_24
theorem j_7_240_48 : span (Z 7) 48 240 = true := @span_join (Z 7) 24 240 24 j_7_240_24 j_7_264_24
theorem j_7_288_48 : span (Z 7) 48 288 = true := @span_join (Z 7) 24 288 24 j_7_288_24 j_7_312_24
theorem j_7_336_48 : span (Z 7) 48 336 = true := @span_join (Z 7) 24 336 24 j_7_336_24 j_7_360_24
theorem j_7_384_48 : span (Z 7) 48 384 = true := @span_join (Z 7) 24 384 24 j_7_384_24 j_7_408_24
theorem j_7_432_36 : span (Z 7) 36 432 = true := @span_join (Z 7) 24 432 12 j_7_432_24 h_7_456_12
theorem j_7_0_96 : span (Z 7) 96 0 = true := @span_join (Z 7) 48 0 48 j_7_0_48 j_7_48_48
theorem j_7_96_96 : span (Z 7) 96 96 = true := @span_join (Z 7) 48 96 48 j_7_96_48 j_7_144_48
theorem j_7_192_96 : span (Z 7) 96 192 = true := @span_join (Z 7) 48 192 48 j_7_192_48 j_7_240_48
theorem j_7_288_96 : span (Z 7) 96 288 = true := @span_join (Z 7) 48 288 48 j_7_288_48 j_7_336_48
theorem j_7_384_84 : span (Z 7) 84 384 = true := @span_join (Z 7) 48 384 36 j_7_384_48 j_7_432_36
theorem j_7_0_192 : span (Z 7) 192 0 = true := @span_join (Z 7) 96 0 96 j_7_0_96 j_7_96_96
theorem j_7_192_192 : span (Z 7) 192 192 = true := @span_join (Z 7) 96 192 96 j_7_192_96 j_7_288_96
theorem j_7_0_384 : span (Z 7) 384 0 = true := @span_join (Z 7) 192 0 192 j_7_0_192 j_7_192_192
theorem j_7_0_468 : span (Z 7) 468 0 = true := @span_join (Z 7) 384 0 84 j_7_0_384 j_7_384_84
theorem z_7 : span (Z 7) 468 0 = true := j_7_0_468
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
  refine prove_base 7 4060 9 fT rowsT xsT poolT NN NB HB HT PT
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

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [15]⟩], 16⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_94596__k10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_94596__k10 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (28023253904963923901353279142520755543 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (28023253904963923901353279142520755543 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_94596__k10.upper, PEqualNP.Outside.V_meta_94596__k10.lower⟩
