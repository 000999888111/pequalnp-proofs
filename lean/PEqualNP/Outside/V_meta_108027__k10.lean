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
namespace PEqualNP.Outside.V_meta_108027__k10
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0xffffff00cccc8800) 64) 0xf0f0a00080008000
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
def rowsT : List ℕ := [14, 13, 11, 7, 36, 13, 11, 30, 29, 27, 23, 37, 20, 18, 44, 73, 41, 37, 38, 21, 19, 46, 77, 43, 39, 39, 22, 22, 74, 80, 48, 67, 44, 23, 23, 78, 81, 49, 71, 46, 28, 26, 84, 50, 96, 66, 29, 27, 85, 51, 97, 67, 30, 30, 88, 56, 98, 70, 72, 40, 89, 57, 99, 71, 73, 41, 92, 58, 100, 74, 74, 42, 93, 59, 101, 78, 76, 43, 102, 96, 77, 44, 103, 97, 78, 46, 98, 80, 48, 99, 81, 49, 100, 84, 50, 101, 85, 51, 102, 88, 15, 15, 15, 15, 52, 45, 75, 31, 31, 31, 31, 53, 52, 82, 45, 75, 45, 45, 54, 53, 83, 47, 79, 47, 47, 55, 54, 86, 75, 82, 52, 75, 60, 55, 87, 79, 83, 53, 79, 62, 60, 90, 86, 54, 104, 82, 61, 91, 87, 55, 105, 83, 62, 94, 90, 60, 106, 86, 104, 104, 91, 61, 107, 87, 105, 105, 94, 62, 108, 90, 106, 106, 95, 63, 109, 94, 108, 107, 110, 112, 109, 108, 111, 113, 110, 110, 114, 112, 112, 115, 113, 113, 116, 116, 114, 117, 117, 115, 118, 120]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0x38, 0xe0d2703f00fc07e9, 0x3fbcfef38e0d2703, 0xf00fc07683db8f6e], fw [0x64, 0x2746becd37baedeb, 0xff4a7cf642746ae8, 0xc33aaace9fb426cd], fw [0x5b, 0x375f1ca2b34def4, 0xfef5fbf5b0375d14, 0x823145cf0f6e5dbb], fw [0x80, 0x377fff7df4d3c99, 0x1e3c7ef800333bef, 0x3cf0c38910e1c3e7], fw [0xff, 0xfc88b2cb2fbefb76, 0xe1c3f90b6d80030c, 0x30f3cf366c183780], fw [0xff, 0xffff6db6d9659a34, 0x7af58306db6ee69a, 0x698618a143a74810], fw [0xff, 0xffffdf7df6db65cb, 0x850a040db6dddd75, 0xd74d3458b0408000]]
def NN : ℕ → ℕ
  | 4 => 4
  | 5 => 169
  | 6 => 1030
  | 7 => 931
  | 8 => 67
  | 9 => 1
  | _ => 0
def HTl4 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xe2a67c51c6c09d90, 0x6fd05d6650936484]]
def HTl5 : List ℕ := [fw [0x5d5839bf5c3b3184, 0x59267fe958d2f565, 0x57b631a2575d1e7d, 0x5556afd95529acc8, 0x531aa9544f6c7707, 0x4cfbbf554beb827f, 0x4bdf105d46df4a15, 0x43b139c44126c1c7, 0x411ce6c03fd4e7c5, 0x3df5f1773c170485, 0x3a99c7a438acf34c, 0x384bbac83757f00d, 0x368d8d4c34c99164, 0x32abe57d3266c89f, 0x300a00752f568173, 0x2f2091902e85335d, 0x2e5b362529502fce, 0x288c2ec126579c4b, 0x24d59e5122197a46, 0x20b93c011db0d34a, 0x1d838b791cfc04f9, 0x1cd264d41b0f0552, 0x1983c81e1922bf31, 0x1705875216d2ff6d, 0x15eb165b148d0cf1, 0x136776e4122112d0, 0x11208a020e370926, 0xdbd40350c0a58d4, 0xa83569a097acb0c, 0x978ffa40713fcb0, 0x4b8ef42043556c5, 0x1140cb100741dd4], fw [0xbf770f72becd24a9, 0xbec73578bc413c5a, 0xbc3f4cd9bc014708, 0xbbc64aedbb4b0d69, 0xbb26c686baeec175, 0xb9dee964b5feab75, 0xb55f6d96b365b803, 0xb102ac28b05eb740, 0xaf7173b4ac4b102c, 0xaad37659a79fb04f, 0xa6f81807a5a95879, 0xa44504f7a3906512, 0xa255d4a6a24d52b6, 0xa0233a0c9f251be9, 0x9e7f7d729dd736de, 0x9c0abeb39bdd814b, 0x9bb01dee9b2b148c, 0x99fe7c98990d5d1f, 0x98c3f697964e09e1, 0x95cb3c518e2e93a8, 0x8b3e5aa78b1539b5, 0x8a2bc50187e6b452, 0x875ccee885c9bce5, 0x85a34b278333652a, 0x82e6849681067e25, 0x80a20bfa7f63951a, 0x7b06e78d73ed6574, 0x71f3afe171be38e8, 0x6ff197576f90a406, 0x6bbf8f4e69c2c130, 0x67d19b3b669be341, 0x64a6ace562bb3e5b], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffff8e8fd99, 0xf816a4cff6aed269, 0xf66ade3ff62ac169, 0xf5c6e957f3eb19f7, 0xf32258b2f0808aba, 0xec3e1591e50b20bb, 0xe2dfcf77e1d04de0, 0xe09346a3e0767154, 0xe05d0736dee2a787, 0xde4e161bddbcb870, 0xdc257407db336e68, 0xda72d7a1d81e8e36, 0xd6d98abfd5fbc0a4, 0xd5e5a33cd4f7c13d, 0xd1912993d11e4272, 0xd082e43fceb415bb, 0xccc500ffcc70f1b4, 0xcbbb7365c72c5739, 0xc6d34f33c434cd7d, 0xc3d6b28cc3912de6, 0xc12ccbf6c06f19a4]]
def HTl6 : List ℕ := [fw [0x11b8b1851188a47b, 0x1130ab4f11053283, 0x10e82bf510dc953f, 0x104adc6c0fea8685, 0xfdd58fc0fd52ee9, 0xfccaec50f76e5d3, 0xf61ffea0f42cd3b, 0xe92abf80e301f01, 0xde62c7f0de5c4cc, 0xdbd40350d9afae3, 0xd6536060d41dd0a, 0xd23a0180ce705ab, 0xcc7cf9c0c45334d, 0xc302dff0bb6ae55, 0xaf67d8d0aac2fa6, 0x9744b96095e2ae5, 0x93ad53c090e6f0e, 0x8ca34de0881b17d, 0x816ac4907edb8d6, 0x7d6b92b07456d05, 0x72ffe43071e2ea0, 0x6d347f206bdd433, 0x672374406479be8, 0x63fb27206337400, 0x612f3d305ec42a1, 0x5e1d7bc054d9ec3, 0x544546f04da20e4, 0x4d534d104a09c72, 0x46ca50d03e07e00, 0x349b865030504c7, 0x2ed891a017e8fe5, 0xa102f6004fef9d], fw [0x2104073620f05c35, 0x20da99f020a968ce, 0x2094d80d20544472, 0x202bb7ea201233f9, 0x1fec76a71fea8508, 0x1fd83abe1fae6c58, 0x1f5b62851f2e9262, 0x1e8681f61e419285, 0x1deb3d751dc102c2, 0x1db910831cc4c1a9, 0x1c0cff071be1430c, 0x1ba7f33a1b407f01, 0x1b37ae731b0f0552, 0x1a9598c819f14857, 0x19d3f79819a77f8a, 0x19a3f6ba190b4818, 0x18fafbc618af23d6, 0x188f4c77187f181e, 0x17e7ceca1795acfb, 0x179354b9170f8e14, 0x16fa911616e17cc4, 0x1635f5ae16272153, 0x15eb165b1597d440, 0x158fcfb8156c73a6, 0x156456691543484d, 0x153fb1a614cb9355, 0x14c161f814a77d40, 0x13fdc79113ae4407, 0x12baedbb12b37727, 0x12a0ddc4129599cd, 0x127869cb1236b223, 0x11e5acc211da64ae], fw [0x31936a103131bddd, 0x30ea4fa430c24952, 0x3067dfe33030f962, 0x301f0f812fde2fcb, 0x2fdc3f9a2fcbcca8, 0x2f92e3552f646575, 0x2efad1712ea8a2dd, 0x2e3ac6fa2e25ef87, 0x2e024fe22df591e1, 0x2d3bc5422d30814b, 0x2d268bc52d135149, 0x2b22e1f52b00bbf3, 0x2ae271802acbfd35, 0x2a7016672a1b4942, 0x29670290291001c3, 0x2826c57d280bf7ae, 0x2784b7d1275a107e, 0x27164c3026ff1c8b, 0x26b2cb41267a848e, 0x267357d62663df71, 0x265195d326373f0e, 0x261bb2aa2611631e, 0x25b07946254157fa, 0x2510f4df250ccfd5, 0x2503272124b34055, 0x248258c22457fa4c, 0x242c3ac223cb5743, 0x2396214a239344b7, 0x238556cb231c98fb, 0x229bda6b22673ed8, 0x2195fda0216e6663, 0x212f1f792125d07b], fw [0x3fd4e7c53fc9b80a, 0x3f7d474b3f4e27d3, 0x3f3f40f73f3458d8, 0x3ef2e1ca3ee34777, 0x3ec880203e820346, 0x3e663ec13e64ff31, 0x3e5c73383e216a1b, 0x3dda83603d3af2d3, 0x3c99f0353c657445, 0x3c50a2893c3b770d, 0x3bca06f73b9eeeb4, 0x3b9782253b8b43b3, 0x3b647bc23b44504c, 0x3b442d843b441254, 0x3b2fbf8b3b2fb7a4, 0x3b17e2283ac69f68, 0x3a9cbae93a6dfb51, 0x3a6bbeb23973f85e, 0x38d9d08138d46aa4, 0x3887d862388097f9, 0x384bbac83832c81f, 0x37db432f37982f98, 0x376424f737355790, 0x36ed4a6236eab300, 0x369e2b413652188e, 0x363bdaa7356e3509, 0x34fc9d3e34daad65, 0x34d89753347bd0ef, 0x344267083441bdbd, 0x33fcfef233c851ed, 0x3390ec6c332a33f5, 0x33233c3a31cc7649], fw [0x511f290c50fda2da, 0x50f8c2dc50c7e563, 0x508f7e26505785b0, 0x4fb8acc44f65c7c9, 0x4f54e9604f35174a, 0x4e96d2a44d6bcfd9, 0x4d070ab64caf5c96, 0x4c675dc74c6596db, 0x4c394c774c2de807, 0x4bfd9e714bbabe55, 0x4b7f31874b4cce7d, 0x4b2e68bd4b2352a0, 0x4aaa00334a6e844f, 0x4a14d3314a05ef8e, 0x49ff4cf3490b0518, 0x482aa7f548262869, 0x480311ef47d1daa5, 0x478673ee4676c29e, 0x464721e4463c20f7, 0x45ee284d45e39dcc, 0x45a2ac1f4567ee80, 0x44fe24de449eca00, 0x449a9cee44951537, 0x4406d46e43aae941, 0x4399881a42fac98c, 0x42da49a842d1a87b, 0x42b5ae4642b370be, 0x421f9f4f420e2445, 0x41fd247e413de24b, 0x41183bc940fec6ef, 0x40d9f63a40482588, 0x3fff8ffc3fd73895], fw [0x649606a6648a4469, 0x647ae09263b2a6f6, 0x635f68e4634feddc, 0x629f8ef66297a2fe, 0x6269bdc262287b36, 0x621cc49361eaffc8, 0x61e987626180ce45, 0x61423cd160ab1082, 0x60364a1e5fe8f09f, 0x5f0daae75ee1a9d9, 0x5ea48c8d5e3db31a, 0x5cc901725bcb2789, 0x5bbbaf245ba1e630, 0x5b6bd0a55b000657, 0x5afbf1235ad9b4e6, 0x5a9774b35a649f88, 0x5a59b93b5a36582c, 0x59da287559cbc367, 0x59b00a865997b4f3, 0x59973b2b58edf0fd, 0x58a9a7f85854a281, 0x581d23d9575d1e7d, 0x57533c0557005bc3, 0x56d65e8b56629403, 0x563269a355ee3a5f, 0x55eca7c055ca9f22, 0x55ac1425554ebc21, 0x5534e0dc545c0a32, 0x53eeec1f53ac5977, 0x5396b8b65344c097, 0x528663ea522dcc90, 0x51414c88513912bf], fw [0x7631c5ed762669ec, 0x75c9a38975662e43, 0x7536d27174fcfee2, 0x74f4a0b97466aae5, 0x743844c77343dca6, 0x7316c34172bc3342, 0x72ba631871ee86e3, 0x708b538d70878f3e, 0x7051f3dc704375bc, 0x701fb9566ff19757, 0x6fecb6fc6fe7fbdb, 0x6fe7ae286faae5f6, 0x6f760f106ef6f1b0, 0x6eecdc096eea7b0e, 0x6ee28da46ed7c060, 0x6e420f456e31a034, 0x6e1406b16df2800e, 0x6ddfa8156d4d5d16, 0x6ce72ee96cbe85e2, 0x6c71ccc06c693177, 0x6c5cb51d6c451a15, 0x6bf5bb066b93aa5a, 0x6b6870cd6affe7f1, 0x6afe3b056aa1affe, 0x6a327d186a26985e, 0x6a1b726c6a00af47, 0x6998820d68ba7cec, 0x683bb3c96803bb28, 0x6751557067007e59, 0x66620cd366597e06, 0x661a190565be3a1e, 0x651a926d64a0d70c], fw [0x8369f5fb8334c971, 0x832e2e9082377148, 0x81e79d4e81e127e5, 0x81cda65c811ee814, 0x80bdbc06807df843, 0x807b22538054d6ba, 0x803fc981800f1605, 0x7fdc26ef7fd3f0c9, 0x7f64ae457ee9aaba, 0x7ee262937ecb2d23, 0x7e8ec5617e6ec8db, 0x7e55a9087d90e915, 0x7d70e4ee7d5ecefe, 0x7d2888d67bed8c8e, 0x7ba2a9067b6cc889, 0x7b45f8007b3b6d7f, 0x7b2b46d37b2947dd, 0x7af332537aee8632, 0x7ad4cf8f7ac04f37, 0x7a6724877a2e9e75, 0x7a08b97579adabcd, 0x79aa4253795ea421, 0x7940a226793f740b, 0x7897e7e1788d2324, 0x784dcdbd7829782e, 0x780d7df977a76c50, 0x77a2777977958549, 0x775ebbe977493cc2, 0x771640277715a344, 0x76cea4cb769c3200, 0x7687b1c2765ece65, 0x7656bb5a765696a2], fw [0x951c26f2949b5e5c, 0x947222af94657a9a, 0x93631f62935e17cd, 0x92dae66c928c236a, 0x924b142b91a8047b, 0x912c830e90f9b5e3, 0x90b8ef1c90648b07, 0x9060274490209851, 0x901c60aa8ff447fb, 0x8ff0aea48fdde036, 0x8f7975ad8f6b9bbd, 0x8f340cf68ed7d47c, 0x8e91d3408e40e887, 0x8da4c9858d92c947, 0x8d4c73838d2b01d4, 0x8d22c68b8cd01551, 0x8cab0bb88c0a21c2, 0x8b2865398b15a062, 0x8acab9158a8950cb, 0x8994a895897fc381, 0x896acbb488ce4c4e, 0x888d678c87f45619, 0x875f2feb86d4ab01, 0x86ae34a38676f8bf, 0x8655c97f8641c80b, 0x860e46c78608f4cd, 0x85e97cd685a21600, 0x853b95bf8535efa2, 0x84bd977c84b659ea, 0x8476db018453e4ec, 0x8447de618400ad6e, 0x83f3127883856471], fw [0xa3eb698aa3d360d0, 0xa320cca2a312e72d, 0xa2c3c1c1a2a59512, 0xa25798a9a2165595, 0xa20bca4da121b21e, 0xa112b1b4a0fd18a5, 0xa0c04080a0579ecd, 0xa021ee68a00e9bea, 0x9faf80659f587efa, 0x9f4df0719f00c153, 0x9e424ca69e1c8552, 0x9dfea7de9deb16c5, 0x9d96d1999d59ddb0, 0x9cd258c69c8284cc, 0x9c688dda9bf9683b, 0x9bc748f69b90f588, 0x9b50d7329b2341c8, 0x9b1609d19aefbe38, 0x9ae459339ad4c009, 0x9aac47aa9a9b7310, 0x9a21967a99fe7c98, 0x99cc561099bc32df, 0x998d92cc9938887c, 0x99320ea498dce7cd, 0x98779959980bcc6c, 0x97dbccf797c70dec, 0x97c3705497a01bab, 0x97804ae9977641fd, 0x974ced9c974626dd, 0x97202fa8964d22b8, 0x95d60922958e19d1, 0x9546408b953d0fd0], fw [0xb3ae633eb390bb0b, 0xb3822a85b35a290b, 0xb319b070b20dcfaf, 0xb1d979b7b1aa1808, 0xb153bf1db14c2229, 0xb088b303b070f0a0, 0xb05eb740b04f1628, 0xb00b2af4aff20a51, 0xafeef36fafd7f74e, 0xafc6b15baf5951ed, 0xaf4f6ce3af3b61d8, 0xaea305adae782195, 0xae486475ade3c37a, 0xadd06970ad6816e2, 0xad5a0361ad02eecd, 0xaca5712babda3a07, 0xab6e614fab3f0800, 0xab3e11caab0ae060, 0xaafb0ec2aaf8d26e, 0xaad2cc77aabdfdf6, 0xaa92a768aa52b019, 0xaa49d381aa3b9b90, 0xaa2b944faa145d2b, 0xa9f9c9ffa9e24197, 0xa9a26bb0a94f1d96, 0xa90b5574a8ac4f4c, 0xa8187d65a8076e8b, 0xa7df60e7a75bc304, 0xa7272e5fa70d5431, 0xa6fb14a1a5d62770, 0xa53fdef6a502b5a9, 0xa42f9013a417a94f], fw [0xc3e5be2cc3c08937, 0xc3a63cf2c3a45f8a, 0xc254b89cc2417156, 0xc1d50a6ec102a1f8, 0xc0a61dc5c0427c3f, 0xc02cbdd2c02288c8, 0xbffcc72bbf45df80, 0xbf290c33bf0433d8, 0xbef0b808bd5690e5, 0xbd420131bd0aa990, 0xbced2887bca6b1cb, 0xbc570db5bc3d76c9, 0xbbea6ce0bbe2e56e, 0xbbd1a87abbad9932, 0xbba4ac1bbb2b1b51, 0xba11b108b9ff34d7, 0xb9e8d7efb9e12be3, 0xb9da6502b9bdfe3d, 0xb99ba8d1b950900a, 0xb94ae22bb8dd3424, 0xb8d96d87b8d3c936, 0xb8aad590b89d6050, 0xb892b10cb885fe43, 0xb8784be8b7f4c52e, 0xb7c44af3b7c448aa, 0xb6e3f9e5b65fcb42, 0xb5613ccfb55933a8, 0xb5585b45b4bc7df8, 0xb4767738b4747362, 0xb471f5fcb464b434, 0xb4631366b4571a5d, 0xb3f88998b3ccee3b], fw [0xd47c1361d4754c80, 0xd458e5bbd458e022, 0xd4589106d419da7e, 0xd3ff6935d3a422d3, 0xd3745505d2ffbb7b, 0xd2ac2da0d295e91e, 0xd267f34fd1d82e8b, 0xd1a072e6d1838da6, 0xd1357ab0d11e4272, 0xd11575c7d0978280, 0xd08a0804d082e43f, 0xd004175dcffc5dca, 0xcffc244dcff342c3, 0xcf115eb6cec8e700, 0xcec89fbace92d3e8, 0xce926713ce89de57, 0xce88ae48cdad350f, 0xcd95b962cd2b425f, 0xcc7c5188cc707bbf, 0xcc5f8ca7cc33ef4d, 0xcb56f9c1cb42e1b7, 0xcb0db2a5cae97985, 0xcac027a7ca74d045, 0xc9f0c98ac9aba6ab, 0xc995f973c8da6d95, 0xc8c84aabc8c41aa0, 0xc8a0abafc84d5d8f, 0xc802fe60c7a2e3de, 0xc7a1d252c6b575a7, 0xc63e02e2c6121604, 0xc546695fc5394996, 0xc43ebc62c3fcb999], fw [0xe35f021ee33b932d, 0xe2f4bd08e2bfe695, 0xe27deb01e25eba87, 0xe252c586e23ddd43, 0xe1fd40dee1e89170, 0xe19a79e7e1979e83, 0xe1406096e1346760, 0xe13209bae123155c, 0xe110f283e0c63102, 0xe066a93ee062b013, 0xe0258911e0031577, 0xdfc797addfa87771, 0xdf8f4abddec0736d, 0xde97a117de80a5aa, 0xde632527de11651e, 0xdddc89dfdd5f3e3e, 0xdc9456a3dc8ddd0a, 0xdc8294f6dc7efe12, 0xdc6d5f9edbf152d1, 0xdb8097d1db5c19a6, 0xdaa541e7da97aea9, 0xda858944da223011, 0xd9484719d82b3ab3, 0xd80a8ad3d805f1f4, 0xd7a6131bd760f33a, 0xd741c324d6ffc72c, 0xd6d85e47d6b7b2c4, 0xd69ef302d67981d1, 0xd6687591d6313622, 0xd5c602cfd53ae673, 0xd4dcca16d4ce993d, 0xd4bc1d0cd4bb1413], fw [0xf0114823f002f22c, 0xefd8623eefc6aa0b, 0xefaff8d4ef6980bb, 0xef57048aef467041, 0xef2f5d4aeefb30c0, 0xeef37884eec78463, 0xeec143e1ee8c05cc, 0xee73878bee2b98e9, 0xedf63f98ed1bbe69, 0xed13eeb7ecad8c3c, 0xeca19626ec6ddea8, 0xeb5b8e28eb4ec29c, 0xeae454a6eae43606, 0xeab1035bea974548, 0xea8ab7c2ea1139c0, 0xea05b4efe9c9c5af, 0xe9bc83e7e97dc91b, 0xe9638738e945967d, 0xe92eb23ee91ef7fd, 0xe895c225e8718023, 0xe86140cbe86037f8, 0xe7e85ea2e76d1acd, 0xe76cf1f1e7659f62, 0xe716a437e6fa7425, 0xe6c1746ce6b52f4f, 0xe69d6054e69c7ae2, 0xe68fb6a5e6504fee, 0xe648b121e617230b, 0xe5c8444fe5a89a23, 0xe5771f11e51f685e, 0xe4b121a0e41e9c3f, 0xe3fad560e39d146b], fw [0xfe391cb4fe19e037, 0xfe03be6cfdd7b3d1, 0xfd660422fd5ace13, 0xfd528eddfcf9a205, 0xfca5f229fc918c9d, 0xfc9087d5fc2e96c2, 0xfbec727efbcf4ede, 0xfb81f608fb794d51, 0xfb6bed81fad4a7df, 0xfac96ee6fa866013, 0xf953264bf91858ea, 0xf8fe0ca5f8f20d51, 0xf8e8fd99f8b0ec72, 0xf8952778f7f1185d, 0xf7c72a02f7bb8191, 0xf7aed387f74ac53f, 0xf72f3e21f728ae3b, 0xf64d4472f632b872, 0xf60ced29f5fded78, 0xf5de1c10f5d15c4a, 0xf5c6e957f5427179, 0xf5402965f4dda87d, 0xf4a76420f49daf33, 0xf42b7d72f3bbbbe2, 0xf3b2d773f3a2d620, 0xf3876c0cf3126dba, 0xf2dc351ff2b427f6, 0xf2a0f9f6f21f65a4, 0xf20d742ef1a74cd3, 0xf195467cf174fc40, 0xf168a811f1529a42, 0xf1460bb1f0808aba], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffab145ff80c79b, 0xff0a0f51fecb06dc, 0xfe4ead73fe4da7f9]]
def HTl7 : List ℕ := [fw [0x130c77ef129cc79a, 0x1209c4ba11e5acc2, 0x11be03a111430d2c, 0x10e82bf510df5a94, 0x104b374b0fdd58fc, 0xf58aa080f567ba1, 0xdff31020df3a79e, 0xd61cbf90d3e9317, 0xd2fa8230d2ed7a6, 0xcdd67090cc7d898, 0xcc5fa190c48375b, 0xc31a6660c302dff, 0xc02faac0bd7a0ef, 0xad1bd990a9b678f, 0xa71cd8a0a6376ae, 0xa15a2520a0ed7af, 0x9981640091f4c08, 0x8e7917608e1d1a9, 0x87dbac007ffb87d, 0x7d215f0070b5c63, 0x69ee6a0068ea7bb, 0x6544b3d064aa289, 0x573b62a0561029e, 0x4e9492404beea03, 0x47c72d10453ff7e, 0x44adda203e07e00, 0x3651f9a02db425e, 0x2cc32030231ddc6, 0x1b0108c01a3558d, 0x18ac454018a930c, 0x156320a00f66146, 0x7bf3aa002f2725], fw [0x22a0dd6a22855db3, 0x223f06ec2238359d, 0x21b4b0da21a85fc1, 0x21615ffd211eb3fd, 0x211de8ae21113372, 0x20e770d3209529b3, 0x2023e7711f7db21a, 0x1f4265b21f07c5d7, 0x1efebf7b1ebf3179, 0x1e8605401e6ba7f1, 0x1df225791dd8fa39, 0x1dcd59441d7629dc, 0x1d12f67e1c7d57db, 0x1c603dc21c1d8c99, 0x1be589231bb3497b, 0x1b00839e1abb73c6, 0x1a9735071a9598c8, 0x1a23037a19c81361, 0x19bff5fc19a0ecd2, 0x196dd5bc194b79be, 0x1920b08518f561ee, 0x18cb567518755813, 0x186d82c217e5d7e2, 0x179993f617894426, 0x1731d1a9172f908d, 0x170762951706fca6, 0x16f4a75f167d74a5, 0x16657a481644251f, 0x162228cd14ec42ff, 0x146ab7a213ab1e00, 0x138e227c13876c8e, 0x135f7d111352f91e], fw [0x309c64c830050c2c, 0x2ff944a72fde4e0c, 0x2fde2fcb2fd2c9f0, 0x2fcc31e62f872a7d, 0x2f81dc4b2ee006d8, 0x2eb34b412ea3a07e, 0x2df9e9452dcd896f, 0x2db8f7702d816ce8, 0x2d5dd93e2d4d51d9, 0x2d4481172d2537d2, 0x2d1351492cc6acef, 0x2bf93ff72bc02754, 0x2b7a42122b54fc71, 0x2b519b122b49fcab, 0x2b2c4a2f2a488457, 0x2a1363d629778a61, 0x297308a728b49a8c, 0x286baaf8280bf7ae, 0x27c9bf2427b81e9f, 0x278a4fd3278537bc, 0x2762c01626fc22e2, 0x26ee8e9b26bfa0f6, 0x26af69e82658b539, 0x265195d325b12085, 0x256c9d30250cb508, 0x24fe5e2c24e10382, 0x24b0de4b24a9bf2d, 0x2442860423e149b4, 0x23cb574323c50581, 0x23a479ab238350ff, 0x23449751233aa2f5, 0x231c98fb22a9859c], fw [0x420e866341a67c9e, 0x41897619417dc586, 0x40ed200e40292541, 0x3f8cdd4e3f4ce404, 0x3e663ec13e3f6129, 0x3e107cda3dd58a73, 0x3d8cd9983d666dd1, 0x3cdd3fdd3ca49899, 0x3c99d54e3c965bf9, 0x3c436c8b3c3860f2, 0x3c250f003bca06f7, 0x3bac1af03b978225, 0x3b8b43b33b2fbf8b, 0x3b10c2333ae0cfa6, 0x3adeb6933a4aeefe, 0x3a248df939d4d7b9, 0x39b4684f39a2ad55, 0x399c1de9397c19ae, 0x3939168b38a25e65, 0x38675a8536fb2540, 0x364e30f93612bc41, 0x35f7d14b3580590b, 0x3560382c3523684e, 0x34d8975334991eb1, 0x3487db62347f94f4, 0x3451d76133e36168, 0x3390496c33883eaa, 0x3351484a332a33f5, 0x32b3c7cc31c3e4db, 0x31a9735f3180e010, 0x31446f80313ee47c, 0x30e090af30b74490], fw [0x53e117b8539ed25c, 0x5309265652bfdd33, 0x52a6d37652a0cab8, 0x5238338d5203644e, 0x51755c4c5155e1ed, 0x513912bf513463b1, 0x512f7743511a5ce2, 0x50ada3bf508459c7, 0x4f89fd014f65c7c9, 0x4f046a394edf07d7, 0x4e2326284dec2fc8, 0x4cf257354cccd622, 0x4ca1068d4c675dc7, 0x4c5ecc594c394c77, 0x4c0891e04c0157b5, 0x4bea15554bb28c85, 0x4b98d1394b81ccdc, 0x4b79f8804b65677a, 0x4a9fa47d4a8ff759, 0x49ff4cf34986ea16, 0x49382e4648e17219, 0x48866d834853deee, 0x4761946d4744fd04, 0x467d0f8946780b63, 0x4658832545056c8c, 0x44bca23044bb2c83, 0x44ae4b5444a2ef5b, 0x449f158b44969ec7, 0x444837ec43f13083, 0x43d2272643945b2b, 0x42fac98c4274099a, 0x426707d8421f9f4f], fw [0x646a271464134cbd, 0x63b5e82a638cb958, 0x638c8ccb634355b8, 0x6340256f6336d61b, 0x62195a64620a7828, 0x613963416134f398, 0x6117f70761156b5a, 0x60f013ec60e2ad27, 0x60ac29ad5fa0540a, 0x5f5881235edb2b5b, 0x5e7bd4325e67c972, 0x5d04f8d75cd1da0a, 0x5c7892ae5c3aadbb, 0x5c310de35bf1d2bc, 0x5bdfe01b5bbbaf24, 0x5baa08435ba93ad3, 0x5b34ef325b2bf767, 0x5a649f885a49c583, 0x5a1d9fc45a1427e2, 0x59e8f11c59e241ee, 0x59da2875592dba2b, 0x5895614b583d761c, 0x582f659a5827c116, 0x5801554f57df07d0, 0x57acf15756bff67e, 0x563269a35629a740, 0x55ca9f2255ac1425, 0x559921f5557bb724, 0x5561c9f95540e4ef, 0x5525543354d581cd, 0x546d7ac3545f958a, 0x5453c0845417012c], fw [0x764bee047645b147, 0x7644efc175e8df9c, 0x75c89d0e75b99e17, 0x74f4a0b974e4ad01, 0x749f2a2373d1781b, 0x73cd1f9073c6ee54, 0x735249807269d98c, 0x722b965271a2cbaa, 0x71a032847161cc2a, 0x70878f3e6ffbb735, 0x6fedc93f6fb155ab, 0x6faae5f66f28c36d, 0x6f2426046efa7d08, 0x6ea9366d6e8a70fe, 0x6e31a0346e28363f, 0x6e0bb5d16dfdacaa, 0x6ddfa8156d677304, 0x6d21d4d96cbb62bc, 0x6c7456d46c06969a, 0x6bf91c2d6b93aa5a, 0x6b73504c6a91bc46, 0x6a00af4769e97a49, 0x69d9f008699bf00c, 0x6979ef5568e1725f, 0x6864f0306835b64b, 0x6826e9106817f16b, 0x67507035669c3f33, 0x6661652d662808c2, 0x66242b52661a1905, 0x65e86db165be3a1e, 0x658fd924651ddf60, 0x647c44d9646fd6d1], fw [0x8832d737880c9ad7, 0x87debd0e8687d614, 0x864b590b8613b6eb, 0x85cc0e3d85842f1c, 0x85650f2f855f24b7, 0x84bd977c84b3c7c0, 0x845a62958436d78a, 0x830f04218300ad45, 0x82f1596b82b32d64, 0x827921fb821b5767, 0x820f48fd81b1ed38, 0x8185a018816e9a28, 0x812e464181177f66, 0x80df690a8087e043, 0x807a4c578020f45d, 0x800ba5e87fc9be7c, 0x7f63af167f542e99, 0x7ef3b7ec7eda9605, 0x7e4e65d87dde3d36, 0x7d6457887c003e31, 0x7bcfdb167bb052d8, 0x7bacfc217b890f9b, 0x7b776f597b6911e2, 0x7b45f8007b13d178, 0x7b0cc54f7ad50e34, 0x79e4744679b65b39, 0x79b2efcc795ea421, 0x793f740b78e1c71f, 0x78d7e42f78bdbd65, 0x7899635877bceb97, 0x76d5953976aebaf1, 0x766d528f765696a2], fw [0x9b1609d19b0579a5, 0x9aefbe389ab8153e, 0x9aafb0b39a9b7e1a, 0x9a8a541f99e4dbb8, 0x99e44c1699ae6a09, 0x98e7ee2997e01acb, 0x97a4fc6e97233a0c, 0x96bf671f964ba6c0, 0x9647e39f964066cb, 0x963c70359603f960, 0x958e19d195833829, 0x94fd745994c9a5ed, 0x94a15c7b94657a9a, 0x945dffce94508012, 0x94365e3f93e8372e, 0x93debaa893dde4eb, 0x9356234991ffb368, 0x91d6cbb091d06261, 0x91b26ec791929885, 0x9149a26f9137afce, 0x91171be790f9b5e3, 0x90dad8db9083c71a, 0x903986808f5d7f1e, 0x8f46be998f3a11a1, 0x8dfd5b8d8df9f9a5, 0x8ded30fe8d897996, 0x8d82d58f8d665ea1, 0x8d04c10a8b29bcff, 0x8a74a7098a4e6620, 0x8a257538897c912b, 0x893da6df8923390a, 0x888d678c887141b3], fw [0xac257541abf77500, 0xabbc4badab8d6d38, 0xab423a41ab217151, 0xaaec5933aab0ed9e, 0xaa9acbb8aa80d638, 0xaa611b72aa2c83c7, 0xaa145d2baa03a6ce, 0xa983210ca9713670, 0xa94a79c8a8c4bd1e, 0xa7313207a7150f13, 0xa6881cd4a67a5c55, 0xa597dabfa59672ae, 0xa56800dda563e386, 0xa5483f94a502b5a9, 0xa4ebdaf2a47bf5b7, 0xa42f9013a42802ed, 0xa3e7d22ea3e0213f, 0xa2b09a6da2a4c732, 0xa279a48ca22f80dd, 0xa2263a3aa2222820, 0xa1db6ee2a16951bc, 0xa13e90a0a0d09f20, 0xa0894297a0563693, 0xa05079af9fcaf997, 0x9fb1b1019f8bc532, 0x9f587efa9ed1bf08, 0x9e31a5189e26c13f, 0x9ddf95069d9e891d, 0x9d4e9bd59cd258c6, 0x9c76b0d29c41b042, 0x9c24c0d29bd7d98c, 0x9bc118749b832441], fw [0xbfd4d56abfb2d31e, 0xbf931ba6bf92d04f, 0xbf65be62bf1a4620, 0xbe7b08bdbda2a323, 0xbd05d3febd04945a, 0xbce3226fbc51d4d9, 0xbc2fde30bbd34980, 0xbbc91327bbb7ea48, 0xbbad9932bbaa4b68, 0xbb6b869ebb492aa0, 0xbb462accbb427d9d, 0xbb2ad11fbab1697b, 0xb99ba8d1b9838fac, 0xb91bb8a9b8e3a974, 0xb8dd3424b8dc3d26, 0xb8a4c9f9b885fe43, 0xb83eb268b8102d64, 0xb79d6712b69ac4c3, 0xb67de01db63738bd, 0xb62a102fb603a468, 0xb5a06123b5840ef8, 0xb54a9831b4bc7df8, 0xb438b6a0b37e063d, 0xb2b93076b2858894, 0xb2195045b1565aea, 0xb03a82a6aff68b12, 0xafcf0e1faf3c43f9, 0xaf3001d5af1ae803, 0xaea51f63ae7ebeb6, 0xae73e4a4ae399f25, 0xad7b6ab5ad704a3d, 0xad0437a4ac710139], fw [0xd413692ed37e90f2, 0xd3745505d2fb9a9d, 0xd2e6fc1ad2dc87bc, 0xd2a11b7fd1ce8085, 0xd1907f2ed187134e, 0xd145b674d0f86abe, 0xd0ddb7bad0a2215b, 0xcff342c3cf58eb51, 0xcf3c1bc9cece117e, 0xcea7eaabce8c855c, 0xce5b6a1fcdf507a4, 0xcd68e676ccfccc21, 0xccb56774cc434453, 0xcc27c1cbcc103fb3, 0xcbfe6252cb243e34, 0xcb0db2a5cade6c39, 0xcac4a927ca86f2b3, 0xca61243cc9b5cf81, 0xc94006e1c8f398e9, 0xc8c0f923c84b07d5, 0xc808efd4c802fe60, 0xc7278773c70864dd, 0xc5915633c4b54ed1, 0xc49e8e4cc4874435, 0xc4400941c40c1dee, 0xc40761fdc35fa49c, 0xc35deecdc31ce853, 0xc2766aa4c22a5df5, 0xc1eb16a8c1879a49, 0xc16aa808c1399fa9, 0xc0fa5a66c0f49850, 0xc0d59eb8c00527c9], fw [0xe3fad560e374156e, 0xe33b932de2dc97e3, 0xe2bfe695e27b1013, 0xe239e81ee23926a3, 0xe22e70f2e1fd40de, 0xe17680ece13209ba, 0xe0e3bb5ee0c63102, 0xe0ab49c8e08a29fe, 0xe07447bfe062b013, 0xe03f7110dfdbf021, 0xdf9628dbdedaf0bf, 0xdea2d5d0dea2497b, 0xde97a117de632527, 0xde07ad59dddc6535, 0xddd4e039ddacf885, 0xdd80fa81dbe08c4f, 0xdb37ff68dacceec2, 0xdaa00f47da97aea9, 0xda47126bda22a697, 0xd9e62bf9d9d22a2f, 0xd9b2a1f1d8e5cbcd, 0xd8e24846d7c2cf57, 0xd77e09edd6ecc665, 0xd6d85e47d67fd137, 0xd67c97fed67981d1, 0xd667339dd5f2c1df, 0xd5e2076ad5e1124a, 0xd5c602cfd5a35ac5, 0xd57481e0d4d7e452, 0xd4bdd29ad4b0f0cf, 0xd46fa1a8d4630f76, 0xd460f429d4473eda], fw [0xf4064879f3a14c18, 0xf3858742f38250d2, 0xf2be9704f271ef6c, 0xf26bfb3af22d3f67, 0xf20af05ef1bd2a1c, 0xf187ade3f168890a, 0xf158b459f1529a42, 0xf13cb96cf1398987, 0xf1021b1befd3ab2a, 0xefd2b17aefca6757, 0xefb4e550efa68e74, 0xef7abacfef6980bb, 0xef57048aef4bf188, 0xeef37884eebbcc4d, 0xee9eb76fee954508, 0xee861633ee5d08d9, 0xee46ea26ee2b98e9, 0xeda4d8f7ed96821b, 0xed8caeb0ed3c60ba, 0xed1eed21eca0cc75, 0xec342c48ebef8017, 0xebd51f7eeb600494, 0xeb071023eac95436, 0xea3796d1e9507af9, 0xe8bb48c2e8a88377, 0xe88ce868e80f3e46, 0xe8054f96e7782ab3, 0xe7659f62e7534c20, 0xe6dedf70e6bb4a87, 0xe6aabb0fe69cc66d, 0xe5a89a23e4b121a0, 0xe4498429e42a61ae], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff890de8, 0xfe9c0b51fe8c24bc, 0xfe3879b4fd5ace13, 0xfd4f887cfcf9a205, 0xfcdf5db0fcd40e21, 0xfa6b1cb2fa2f5ac5, 0xfa000176f92f4a2d, 0xf8fe0ca5f8c4958e, 0xf721effff714b1d7, 0xf70ea340f70cf4df, 0xf6c05440f65dd6e2, 0xf62d6e6bf622725a, 0xf6010aa4f5f393dc, 0xf5ef5825f5e4d655, 0xf5567615f5473e2d, 0xf5206c5ef4cf673f, 0xf4bd8e15f4b104cf, 0xf44a32b8f41586f3]]
def HTl8 : List ℕ := [fw [0xf1021b1bed96821b, 0xdedaf0bfdea2497b, 0xdaa00f47d77e09ed, 0xd5e1124ad37e90f2, 0xc9b5cf81c94006e1, 0xc49e8e4cbe7b08bd, 0xbb6b869eaf3c43f9, 0xa279a48c9f587efa, 0x9ed1bf089647e39f, 0x9603f96091d06261, 0x9149a26f9083c71a, 0x8f3a11a18ded30fe, 0x8d04c10a84bd977c, 0x8436d78a7dde3d36, 0x7bcfdb167bb052d8, 0x76d595397644efc1, 0x74e4ad016efa7d08, 0x6a00af47669c3f33, 0x6117f7075fa0540a, 0x5827c1165801554f, 0x557bb7245417012c, 0x4e2326284c5ecc59, 0x4761946d44ae4b54, 0x418976193e3f6129, 0x3dd58a733bac1af0, 0x39a2ad5536fb2540, 0x364e30f93390496c, 0x2f872a7d2b7a4212, 0x27c9bf242762c016, 0x250cb50824fe5e2c, 0x135f7d110bd7a0ef, 0xa15a2520156320a], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffd5ace13, 0xf4bd8e15f187ade3]]
def NB : ℕ → ℕ
  | 4 => 1
  | 5 => 3
  | 6 => 17
  | 7 => 15
  | 8 => 2
  | _ => 0
def HB : ℕ → ℕ
  | 4 => 0x50936484
  | 5 => fw [0xc06f19a4, 0x62bb3e5b00741dd4]
  | 6 => fw [0xfe4da7f9, 0xf0808abae39d146b, 0xd4bb1413c3fcb999, 0xb3ccee3ba417a94f, 0x953d0fd083856471, 0x765696a264a0d70c, 0x513912bf3fd73895, 0x31cc76492125d07b, 0x11da64ae004fef9d]
  | 7 => fw [0xf41586f3, 0xe42a61aed4473eda, 0xc00527c9ac710139, 0x9b832441887141b3, 0x765696a2646fd6d1, 0x5417012c421f9f4f, 0x30b7449022a9859c, 0x1352f91e002f2725]
  | 8 => 0xf187ade30156320a
  | _ => 0
def HT (s b : ℕ) : ℕ :=
  match s with
  | 4 => HTl4.getD b 0
  | 5 => HTl5.getD b 0
  | 6 => HTl6.getD b 0
  | 7 => HTl7.getD b 0
  | 8 => HTl8.getD b 0
  | _ => 0
def PTl4 : List ℕ := [fw [0x13214001b3, 0x120013215002f212]]
def PTl5 : List ℕ := [fw [0x99215018d21500, 0x26214013a2320078, 0x203000b30200cf22, 0x4005122101282210, 0x1e7214005d202015, 0xc221002621600182, 0x1500d7a030139312, 0x144313003422101, 0x93215018d214006a, 0x235028b21400d700, 0x1e522100742050, 0x154a040394351004, 0x8224003f205003c2, 0x502fe2350035224, 0x98213022c21400, 0x7b203014822100d9, 0x20201e8214019321, 0x4012821501593310, 0x1262250018216006, 0x60000154a05002da, 0x301a7232008e215, 0x5300001e821501, 0x32150266221027f, 0x2060011230002d00, 0x17d23202567210, 0xd1216017323200d, 0xb21003d620201242, 0x2501912150128214], fw [0x17e361003521402, 0xd721000ae320004b, 0x23202b3b03009321, 0x502ee205000f3030, 0x17420602e7205001, 0x43130154a4301512, 0x2100ec21300e9216, 0x8f216013321400, 0xb62320154a03026c, 0x221022f216010c22, 0x1017c22100582100, 0xd121500d7b14001, 0x4302003d21500a22, 0x3603cd206009d226, 0x1e6205009821400, 0xce22001502150159, 0x32000ca226007f22, 0x6009023101013510, 0x8f2150328221009, 0x92160044216008c2, 0x21005f31400ce224, 0x66b1303e775000, 0xfe21300fe2360011, 0x2310149214004f23, 0x2000b31200143030, 0x1e721600ca225003, 0xd21601da206009c2, 0x3200902320144202], fw [0xd621003422100, 0x8e21400ec216010, 0x3214008a203000f3, 0x13002db5400e3213, 0xd1214007420302, 0x4421300322210053, 0xb5401ac72001ba22, 0x4008e21602f32050, 0x1acb14032ab04005, 0x3a03007431400192, 0x60066a400010202, 0x7b235004e21301, 0x50213000b2100035, 0x221035f221004421, 0x501252130256b030, 0x74213035520202e, 0x8221009120402832, 0x501302210011236]]
def PTl6 : List ℕ := [fw [0x2e9314028323101, 0x6322102e73140039, 0x29d30301a9b6, 0x8831200360000, 0xd6370023e227023, 0xb227006832102122, 0x602e035001e6321, 0x155224007c20600, 0xe62150388204013a, 0x312000133001f630, 0x602e731501383140, 0x15da160028000009, 0x1b63027122102cc2, 0x4038225001e7207, 0x1330500f7b6400, 0x4f2030081b6400d4, 0x22400d321601a732, 0x1015da1402ef3050, 0xcf205010a305022, 0xb625001b22502c72, 0x300e8b6300e7b63, 0x19fa62007220701, 0x37207036336001a9, 0x61601a1340009822, 0x10395b0400a32040, 0xc0000286207023, 0x3225023fb040036a, 0x1027b3060071332], fw [0x162a03016631301, 0x2c20500eb20500e6, 0xb64018331400d635, 0x135b01004d3300, 0x279305004a330019, 0xfb5102a8212017f3, 0x120218206022bb14, 0x1c121301b431202, 0xd220702182040144, 0x2050015227036334, 0x4231402452050, 0x184213005e000014, 0xbb50019fa0300b12, 0x500c622100b0212, 0x2f1b06024b34000, 0xc8b6100a420601d8, 0x3210028a03035820, 0x4003432500492130, 0x1522602ac37001a, 0x5232008721502542, 0x27029020401bb204, 0x83216002c24301, 0x1826000d632000e4, 0x2020119b5100ef31, 0x2018b370011c3120, 0x1ff31400d636000e, 0x8a14009521300092, 0x12003c00000f8215], fw [0x3220701c131402, 0x2e340003d24300ee, 0x20302f0305030ea0, 0x1009722100452120, 0x8220200b3305011, 0x9b63005a230021f3, 0x1602afa14032ea03, 0x5422702f1a6301, 0x3136000e52150051, 0x21700ab0000028a5, 0x1002a214018e3300, 0x22a205013137002c, 0x8204031620502e1a, 0x4300512160098301, 0x1b72210124b6002, 0xde2320070202032e, 0xa0100da31202a7a1, 0x4012ea0500910000, 0x34c3700081a03005, 0x832100ee212019fa, 0x520036b610015235, 0x1421202e1a1601, 0x57b6300eb2070013, 0x2320083312021335, 0x8421201ff3160, 0x5c3010182204009, 0xd312000f30401a13, 0x7000822260189312], fw [0x2e1216007623501, 0xe922102de2170157, 0xb24025d326014e20, 0x70146312020c3430, 0xe0204008321002b, 0xa325034c36001f32, 0x300ae215020a204, 0x28f3250326a5302, 0x2d205012ea0200ea, 0x1c0a03000a21, 0xe700002053150, 0x14e2050381320014, 0x4207000d206002c2, 0x25025d3200131350, 0x30c221008c21703, 0x2423200602140034, 0x32700c8a01019fb5, 0x3005c22401842150, 0x31c6050002206012, 0x6a03015a232007a2, 0x2700e6a1602afa12, 0x76221005122400, 0x4c213008c215016a, 0x204004721400cd21, 0x30ea5301142050, 0x2e535001ba204030, 0x9a5302f820600093, 0x1004521400a1324], fw [0x24520400eab6100, 0xc624302d020402f8, 0x205037720202e161, 0x60070323009a3130, 0x23722400bc21200b, 0x5214004722600372, 0x21004430100c9206, 0xe9205011f24300, 0x86340000135000aa, 0x243022a204001c31, 0x2012ea2101683300, 0x2523200cf22100e, 0x8a40003a21002ac3, 0x50010520500d5350, 0x29b30500d923202, 0x8422101a430500e7, 0xa0300b5204001522, 0x102133300264b600, 0x5931301bf30401e, 0xe36002d220603522, 0x300732250338225, 0x8c224003e21000, 0xae21700642040213, 0x34001f7225010000, 0xf761300da3500, 0x7e21301b0205012, 0xc20600e6a1400092, 0x402422250078212], fw [0x21e214005835100, 0x5121501102300088, 0x303012736000fe33, 0x27b30700022070, 0x722060096312004, 0x7321007620200522, 0x5007a2260076227, 0xfc215006133000, 0x8024300fa2210070, 0x2430387360007a33, 0x10203215015f3120, 0x15225012660500f, 0x7a5100ed21301292, 0x40035321007a210, 0x623430343a6100, 0x77210002020701e7, 0x205016a20300e321, 0x402d335002f53050, 0x13120011205012, 0xe202021336003382, 0x27012c2030072221, 0x4a302001420400, 0x70227008f2100041, 0x32102a3a14008761, 0x5026e20601e63300, 0x23531300a1326019, 0xfb64008b35001df2, 0x5005220400e9207], fw [0x2521502a761500, 0x20204004720400bb, 0xa1300d323200d732, 0x1008a20700583700, 0x69370011d312028, 0x62040100a1602592, 0x3001092210025210, 0x17c205008925002, 0x7b3050135213002f, 0x304003ca01002d22, 0x3000d20400152200, 0x2cc20600abb04003, 0x9a42022e3500261b, 0x52001f2120042301, 0x11c304007622600, 0x36a2101ba2030051, 0x2140245207023722, 0x6004d32100142060, 0x252170018340012, 0x52120184a14024b3, 0x3000ee2240196212, 0x11d21400a420700, 0x87a1400023020262, 0x3210302305013935, 0xa520402862050, 0x12a2060061340009, 0x422600af210000d2, 0x70307204014da40], fw [0x10d312012f33000, 0x73224011131300e8, 0xa1300f22120087a5, 0x30081a13005c3320, 0x1182300070221023, 0xdb6300f7b0103442, 0x4009ca030083232, 0x16f21400f823201, 0x2920501012120107, 0x24001e3215024730, 0x400642210087a160, 0x100b0200b1206029, 0x47200201b5000e86, 0x15005121002d3330, 0x188305018837001, 0x6623400fe31201b0, 0x206000a321005620, 0x3008c21400cf2030, 0x7b2040127340001, 0xf2020100b0400de2, 0x21005ea410100b03, 0x2f306013720402, 0xd334000eaa41000a, 0x2270047227017724, 0xad20502653400, 0xf5221000720402a, 0x1212003220400762, 0x2500522060098202], fw [0x33da06020f30301, 0xba213015122102c1, 0x22600f520300d1a4, 0x200b721402133700, 0x14ba3100c8a4300a, 0xe2100014207008a2, 0x4035f30500a4204, 0x33da040028b0102, 0xbc30401093610273, 0xb2402e630502d673, 0x2ff315014f2210, 0x1fc314018b304014, 0x630301c120502ce3, 0x120360214004a312, 0x2d3360002922100, 0x6d34000aba5200e6, 0xa130044204005622, 0x4028020501393600, 0x37d2050045202008, 0x920301f8303014f2, 0x30000f30302f8204, 0x110221006935000, 0x9ca13018b224003c, 0xa2102ab240020620, 0x30043304000a3100, 0x83215023c205009, 0x1a4200b520601362, 0x50163205001b213], fw [0x2f5304024120402, 0x8924001f32130336, 0xb510248204037b20, 0x402f82070162a140, 0x1713050174213010, 0x3a3200d321502d43, 0x500100a5201a3a04, 0x198b02000020102, 0x6e205012ea240082, 0x243006e324013c31, 0x200e422500eb2210, 0xc9204017332100e, 0x521400f7a5301e42, 0x3201362040162615, 0x36a04019c21400, 0x8830200c5303001e, 0x204014d710007220, 0x4015820701d22150, 0x15d21500eaa01002, 0x20500d4231029e3, 0x300e6a530032206, 0x1dd340008321702, 0x7234001883040114, 0x20600e5232014420, 0x601c6214005a2600, 0x27d23100a8225036, 0x8a03026e20700c42, 0x21013d21200e8a16], fw [0x12d24301b020401, 0x86a5103212040064, 0x20601fa32102e037, 0x4833000e23400, 0x2e630401ee35002c, 0xc20700e821603153, 0x3004231601de305, 0x24736000e521701, 0xadb010342b530220, 0x2120135a13026535, 0x2e0304018b3060, 0x1524302ee205012, 0xea5401e720401d1b, 0x4001b2240034326, 0x12c221036921200, 0x4e30300a8305001c, 0x305018e3500198b0, 0x3011d204020f3050, 0x7c20402fd605012, 0x4a1301ac33001cc2, 0x100115227015d615, 0x141203037d20401, 0x2ea03010922300c9, 0x22100e6a15010521, 0x3017725002122050, 0x583500380213028, 0x204017130400092, 0x200cb203015d616], fw [0xc92050184a5300, 0x1c315016d212018f, 0x306014930401f320, 0x501ea20400642050, 0xe86160257206002, 0x521401d530401a9a, 0x1300512320135b05, 0x1e7206038b31200, 0x27312000a2260141, 0x250015f21501f131, 0x2012ea250342b510, 0x342b600036a0301d, 0x72120198b0501d53, 0x5006e3260305225, 0x2cc20500c920700, 0xeb206023e214000d, 0x2030034312021820, 0x500f422100dc3250, 0x29f221001420501d, 0xf20202fda04012f3, 0x202c5230012a204, 0xe6613015f23200, 0xcf20400672120162, 0xa160184a1301b720, 0x7003022100b12070, 0x2a37200163207021, 0x22040342a31008a2, 0x501a3a03014ba41], fw [0x12a207014e20602, 0x972140368a050070, 0x22500c8a0302ff30, 0x5029330500963020, 0x2e0360003cb51018, 0x4a1501bf30302373, 0x5009d303023fb01, 0x283205018421402, 0x830501846140064, 0x2070162216014420, 0x400b1204015f2170, 0xb02020114207034, 0xa30400d633003522, 0x4001dc33001ada53, 0xcb5201a9a4301, 0x84b040380207002c, 0x202008c23202e1b6, 0x25d32101d1b010, 0x1ada510192204015, 0xd720014da61022bb, 0x5100bd3120273b60, 0x198a5201c9a1200, 0x5031200d63400076, 0x2430286206003032, 0x402d3370002d3140, 0xeaa21028d350033, 0xa370006936002202, 0x400e7b1400dc326], fw [0x131340002632100, 0xa630400c432500c2, 0x31200e4243018461, 0x30311a03004d3200, 0x1dd3600297312003, 0xca31010d30300eb2, 0x40050302034c304, 0xa8224004630101, 0x6261600273020182, 0x212005eb6000ac30, 0x4007c2050036a310, 0xb03160140304012, 0xa205019220701092, 0x40246b130025216, 0x20206003cb6301, 0xa9a1402d22050023, 0x2040250203018220, 0x5005eb510087a130, 0x11c3020036b5300a, 0xbb0201d1a130336b, 0x60017a2070136206, 0x38b30401caa1300, 0x6634300b7232000d, 0x205028832100d233, 0x2001c30201cab510, 0xb5231017f302010, 0x520400ae23200dc3, 0x270367b610228304], fw [0x26e204016920702, 0xf62060069340034c, 0x30500b5301000132, 0x1ac321007c2070, 0x13620700de203004, 0x520402c920401273, 0x210087b64008e321, 0x232204032c20401, 0x3c33002ea2140032, 0x20500c5313001835, 0x30320501c0a610, 0x1a430300d3214011, 0x4204023da0101cab, 0x600326b040218207, 0x2d2204014a73101, 0x31330000cb630163, 0x206003cb6100e237, 0x13720602122070, 0x14930700b1221028, 0xd360016320400212, 0x210036b510343b60, 0xf1221007220501, 0x77230008b3600201, 0xa1300bba12004335, 0x1c9a1400522070, 0x1ac3200118240028, 0x32040037202021b3, 0x3000683200308204], fw [0x245206034d21700, 0x6933002b733002a9, 0x350000133201b020, 0x7002d21001fd2270, 0x2320600eab51002, 0x2210042332014e2, 0x401e3232019fa31, 0x31ca0500f124300, 0x87a1500bbb52019f, 0xa040233227001c21, 0x12f340031c2050, 0xa42050106204027, 0xc30301de30300292, 0x4302bc360003cb24, 0x8a206009820400, 0x39b63005a25000e7, 0xa020137205010932, 0x5022522700872130, 0x36b64008321400f, 0x9221029d30400f82, 0x1400792050048350, 0x18b305033730601, 0x8f304027b30402f1, 0xb03009cb64038735, 0x2083120157a210, 0x12e6020028b64012, 0xf31201b133000bf3, 0x1028f32000e6213], fw [0x5eb2300a, 0x2252009ca0100e33, 0x300294b510028a61]]
def PTl7 : List ℕ := [fw [0x41b60000aa2100, 0x13b6300232050037, 0xb300039603001523, 0x1a31400057030, 0x353500042e40001, 0x2b74002a6020001b, 0x50002bb500032a52, 0x2a700007b7300, 0x17a210006b74001a, 0xa30003f6050011b7, 0x4000d205000aa700, 0x2000000da06004, 0xb400005b710004b, 0x7400010000026f04, 0x33b60002d10000, 0x153130025607000f, 0xb23000a703000810, 0x5000f1000041b700, 0x2e707000eb64000, 0x67050013a700000a, 0x40000f705001f603, 0x2ba60001aa2000, 0xdb010020302003d, 0x6040026e020003b4, 0x1670500067040, 0xcb52003d606000, 0xaa500000000000bb, 0x620031a41002ab70], fw [0x35610000272100, 0x56030006b60001b, 0x100000e613003510, 0xbb40003a6030, 0xeb750039604001, 0x76040017b24001df, 0x5003b740000db74, 0x15a400016b2400, 0x1aa70002b6030008, 0x103003a605000e10, 0x256030037b500, 0x34a53000cb63001, 0xdf06003f100000bb, 0x73003a1000014606, 0x10105002320300, 0x27100002db040041, 0xb3000121000033a2, 0x30042e300000a300, 0xab710015b13000, 0xe6150015b30000e7, 0x4000ea06003ea70, 0x7704000a10000, 0x36130014b240020, 0xb700031a710031b5, 0x17100001de040, 0x9b210028b50001, 0x27030003a700012b, 0x60003000000c104], fw [0x37b21000370300, 0x3a51003bb500006, 0x22100207030039a5, 0x90000017a050, 0x42f300016706002, 0x602002aa500007b, 0x700026f050016b70, 0x13621000ea0300, 0x1fb70001fa700011, 0x2210013b74002170, 0x4000da7100080000, 0x2aa700033b40000, 0xfb700015b70001ab, 0x730012b250009b40, 0xc103000561300, 0xba7200213050007, 0x37a230003a4, 0x2170500047020, 0xf6060011b25000, 0xe6140001a21002d6, 0x40027221003e100, 0x6603000460400, 0x100000ea040021, 0x6030001b700000b3, 0x1b6270026a050, 0xa600010b63003, 0x5b300025a06000fb, 0x74002d3040018b63], fw [0x141000005a5100, 0x4b70001de64001d, 0x5040021703000d71, 0x3000da0400252060, 0x100000006725000, 0xf0000019b620018b, 0x72003da53003ca02, 0x176060006b7100, 0x17621000b7210026, 0xf03000f205000470, 0x50026a0200213210, 0x1da050025a03001, 0x7b75001662600036, 0x3002a7030006703, 0x14603000d00000, 0x31b400016b75001b, 0xb600035a71000aa0, 0x3000c000000b0000, 0x265000003a50003, 0xaa13000da0700357, 0x50001a240001f100, 0xeb71001910400, 0x1aa400039a23000a, 0x15b740026f0, 0x600033400009a500, 0x14b75001fa60003, 0x8a52001cb62003f6, 0x70000a200010103], fw [0x2705002161500, 0xfb710035a510013, 0x6040039a60000ba4, 0x29621000d7070, 0xe706000e207002, 0x61000023605002a7, 0x40025100002ba70, 0x35a61001db6300, 0x3fa53001df630010, 0x50000257070031b7, 0x3d6030042e500, 0x123030004b60000, 0xe2050034704001cb, 0x730002b60000e605, 0x3ea53000bb7100, 0xd60500236070019, 0x102000b100003920, 0x3001610000026040, 0xd621000d614001, 0x17050013000000f6, 0x3001bb24001df62, 0x1d105001ab1400, 0x5a7200076040004, 0xa700006a700042f6, 0xbb21000aa400, 0x9b500033b70001, 0x4605000a221000a6, 0x21000bb300029221], fw [0x3d607002cb6000, 0x7b50001ab60002b, 0xb700024b710006a4, 0x1002ab50002e1000, 0x33b500011a21002, 0x3b24001b0000022b, 0x63001de61000c101, 0x1de14000850000, 0xa52002d7050011, 0x604001ab30001bb7, 0x21613001d1030, 0x21b250005a40001, 0xd503001df020026a, 0x40020b740018621, 0x25a05001d50200, 0xe213001fb730042, 0x1000001a030033b3, 0x1df61003a2030, 0x29605000da61000, 0xe603000e60400190, 0x18000003f606, 0xdb61000ab7000, 0x2520300097030006, 0x2030003321002960, 0x7001700000081010, 0xba520003721000, 0xd706001ab40001eb, 0x730000b400004a60], fw [0x7a700029a2100, 0xc50000265020013, 0xb700015b50000b32, 0x1001cb200026f160, 0x5b210009b70001, 0x2a710026e530026f, 0x53000ba31000e707, 0x27040003a5300, 0xd206001b6140041, 0xb400021b21001da0, 0x3002bb60001de030, 0x71000017a03000, 0x7a50001230600221, 0x3000ba70001aa50, 0x427400015a6000, 0x1de320006a04001b, 0x7210037100000270, 0x30014221000a6030, 0x40b30000d301003, 0xd1000002a130025b, 0x1001d4030002b21, 0x14607002310000, 0x101010001a230021, 0xa7000066010007b6, 0x2a6000077020, 0x132210027604001, 0xda060003b21000bb, 0x600040b50000bb70], fw [0x16b03001270400, 0x256130012b05002a, 0x603001de430007a4, 0x200206030006a510, 0xe6070025301000, 0xb70001ab5000250, 0x5a530004a52, 0x236210042e6000, 0x3e60400247030019, 0x1010037b400042f2, 0x5b600006b700, 0x2d614001de02003, 0x9a03000fa04000f6, 0x21003bb600017603, 0x42500002ba5000, 0x166030039100003e, 0x603001e603000960, 0x3002d613001cb700, 0x220000026e16000, 0x7a600014a210026e, 0x64000e206000f605, 0x31100002172100, 0x1d401003a604000f, 0xa410017205000d22, 0x1000ba6000176050, 0x116060034703000, 0x9a40002100000251, 0x10035b600025205], fw [0xd2070026e0400, 0x4033000167030026, 0xe030013100000260, 0x5002a604001de060, 0xea13000aa60000, 0x5b70000da530034b, 0x500019b50002db70, 0x2e000002e60300, 0x1ab70002d0000021, 0x2130035b50002021, 0x20013a6000264060, 0x18221000da51000, 0xba410013603001d1, 0x20018a21001bb50, 0x16b04003aa0300, 0x2b604002c0000001, 0x100000aa43002b00, 0xd703003bb300, 0xe2030002b70001, 0xc100001d500001df, 0x4001de420029000, 0x20a70002760500, 0x46030009a530028, 0x7030001704000470, 0x3000e606000ba300, 0x2b7040040b70000, 0x8a41000da03000da, 0x21000e2040020704], fw [0x15a520027a2100, 0x21b60002aa600012, 0xa70002a7020027a7, 0x17030024a400, 0x147050014a63001, 0xfa50003a2040026e, 0x42000db710026e05, 0x1d4040026f0200, 0x374000411000018, 0x603000da05002210, 0x1000bb50002e7040, 0x13a21001de62000, 0xd2040000a50000d6, 0x4000a2030016b06, 0x236040026e6300, 0x12a63003a606001c, 0xa300024100001df6, 0x4001bb04002e7030, 0x28b700000a10002, 0x5a51000db510034b, 0x600001a500040100, 0x66050011a6300, 0x120100016010006, 0x100001d406001160, 0x30005b5000166040, 0x1b321001df03001, 0xa410027603000fa, 0x510039b70000cb01], fw [0x29a07001563000, 0x137030005a70001d, 0xe52001ba53001ea6, 0x1aa5200166140, 0x287040026f14003, 0xbb70001de12001ba, 0x510011605002c101, 0x23221001df1300, 0x2fa400031a400026, 0xf430031b600000a7, 0x24b60001da020, 0x9100002ab60002, 0x6401000f2210021b, 0x700037b700017203, 0x1df53002060400, 0x20a600001603003e, 0xa60000d6030019a3, 0x10018a4100256050, 0x6a210025604002, 0xd213000fa700017a, 0x130011621000eb61, 0x16a63000260300, 0x42e2000111000010, 0x6200003b20001ab2, 0x26e4300261020, 0x17707002b702001, 0x67040012706001aa, 0x600034b700037b60], fw [0x1a600009b2000, 0x163030025b61001f, 0xa41000ba50003660, 0x3000ab60001b7030, 0x2eb030011607001, 0xbb210035b400018a, 0x700029207003a607, 0xd607002110000, 0x5b40001fa400041, 0xb500029606002eb0, 0x5001ea42002eb040, 0x1ba700015a70002, 0x7a600000b6300207, 0x20026a030003a60, 0x20b500025a0400, 0x8106001ea400030, 0x1000005100000fa2, 0x10015a20003d6050, 0x1da420014604001, 0xba50000d100000d7, 0x5001ca40002e706, 0x26f13002560600, 0x264040018b700018, 0xa500008104000ab5, 0x3b1000000b500, 0x117040015b20000, 0xba61000863000377, 0x21001de050026e12], fw [0x3b340003bb4000, 0x232100296040026, 0xa420029100003aa0, 0x40025a5300176070, 0xf204000f604001, 0x23050013a5000093, 0x2100127050015a30, 0x7603001b30400, 0x9721001b704002d, 0xb60001eb700028b6, 0x160200163040, 0x26a060003b24002, 0x5a070006a0300117, 0x700031000024a43, 0x15a500020b0200, 0x1ca70002e303000f, 0xa050026e520003b6, 0x23a510022a410, 0xf7040020a50003, 0xf6030030f630026e, 0x62001da040002b64, 0x2100002e30500, 0x25b71002e705000c, 0x105001eb40002e30, 0x40015b600001b600, 0x21a130001b64003, 0xf6040042f500039a, 0x7000296030020a12], fw [0x2da13003e60500, 0x42f400007602002d, 0x7040007b610003a4, 0x10024b500006b630, 0x12b03001ca60003, 0x31000031b3000373, 0x210002b750014621, 0x2fb600023a2100, 0x2ca31000c1020005, 0xb640004b630001b7, 0x1001630600012030, 0x2ba42000d203000, 0x9b60002d60300341, 0x2aa410023a05, 0x26e06000532100, 0x57210004704000e, 0xa070029a63004073, 0x3b500024b700, 0x28a530018100000, 0x77030027a530015b, 0x4000236030028100, 0xb100028a5100, 0xea0500126040012, 0x6260018a60000122, 0x10000b6000016210, 0xb74002b602003, 0x5b70002520400062, 0x400081020006604], fw [0x21b, 0x50006b610012b70, 0xab620030a3000, 0x40b600017221002b, 0x703002fa420003a7, 0x20009b740001a700, 0x2d7030025207000, 0x3b7100066210006a, 0x3100101020023a03, 0x20b600018a4000, 0xd6060008b620006, 0xa600027621001d10, 0x24b4000126030, 0x23606001a640000, 0x160400046020000b, 0x20002ea630003b70]]
def PTl8 : List ℕ := [fw [0xf520000f4200, 0xf6100004030000, 0xe600000f630000f3, 0x100004060000e310, 0x1000000e30000, 0xe510000e3200004, 0x50000e200000000, 0x4020000e6500, 0xe5300001020000, 0x50200005000000f6, 0x50000e410000f410, 0xb620000f62000, 0xe120000f6000001, 0x40000e630000503, 0xf10000040100, 0xb5100004000000, 0xe610000506000010, 0x10000f200000f530, 0xe540000505000, 0xf540000f300000e, 0x640000f640000105, 0xf500000f4300, 0xf5100001030000, 0xe100000f120000e6, 0x2000010600005010, 0xf400000e42000, 0x4040000e520000e, 0x430000f320000504], fw [0xa, 0x300000e400000e50]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 4 => PTl4.getD b 0
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | 7 => PTl7.getD b 0
  | 8 => PTl8.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 100 (Sgen 100 9 xsT PT) NN (idxGen NB HB HT) id poolT s
theorem z_0 : span (Z 0) 0 0 = true := rfl
theorem z_1 : span (Z 1) 0 0 = true := rfl
theorem z_2 : span (Z 2) 0 0 = true := rfl
theorem z_3 : span (Z 3) 0 0 = true := rfl
set_option maxRecDepth 1000000 in
theorem h_4_0_4 : span (Z 4) 4 0 = true := by decide +kernel
theorem z_4 : span (Z 4) 4 0 = true := h_4_0_4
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
theorem h_5_168_1 : span (Z 5) 1 168 = true := by decide +kernel
theorem j_5_0_24 : span (Z 5) 24 0 = true := @span_join (Z 5) 12 0 12 h_5_0_12 h_5_12_12
theorem j_5_24_24 : span (Z 5) 24 24 = true := @span_join (Z 5) 12 24 12 h_5_24_12 h_5_36_12
theorem j_5_48_24 : span (Z 5) 24 48 = true := @span_join (Z 5) 12 48 12 h_5_48_12 h_5_60_12
theorem j_5_72_24 : span (Z 5) 24 72 = true := @span_join (Z 5) 12 72 12 h_5_72_12 h_5_84_12
theorem j_5_96_24 : span (Z 5) 24 96 = true := @span_join (Z 5) 12 96 12 h_5_96_12 h_5_108_12
theorem j_5_120_24 : span (Z 5) 24 120 = true := @span_join (Z 5) 12 120 12 h_5_120_12 h_5_132_12
theorem j_5_144_24 : span (Z 5) 24 144 = true := @span_join (Z 5) 12 144 12 h_5_144_12 h_5_156_12
theorem j_5_0_48 : span (Z 5) 48 0 = true := @span_join (Z 5) 24 0 24 j_5_0_24 j_5_24_24
theorem j_5_48_48 : span (Z 5) 48 48 = true := @span_join (Z 5) 24 48 24 j_5_48_24 j_5_72_24
theorem j_5_96_48 : span (Z 5) 48 96 = true := @span_join (Z 5) 24 96 24 j_5_96_24 j_5_120_24
theorem j_5_144_25 : span (Z 5) 25 144 = true := @span_join (Z 5) 24 144 1 j_5_144_24 h_5_168_1
theorem j_5_0_96 : span (Z 5) 96 0 = true := @span_join (Z 5) 48 0 48 j_5_0_48 j_5_48_48
theorem j_5_96_73 : span (Z 5) 73 96 = true := @span_join (Z 5) 48 96 25 j_5_96_48 j_5_144_25
theorem j_5_0_169 : span (Z 5) 169 0 = true := @span_join (Z 5) 96 0 73 j_5_0_96 j_5_96_73
theorem z_5 : span (Z 5) 169 0 = true := j_5_0_169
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
theorem h_6_1020_10 : span (Z 6) 10 1020 = true := by decide +kernel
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
theorem j_6_1008_22 : span (Z 6) 22 1008 = true := @span_join (Z 6) 12 1008 10 h_6_1008_12 h_6_1020_10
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
theorem j_6_960_70 : span (Z 6) 70 960 = true := @span_join (Z 6) 48 960 22 j_6_960_48 j_6_1008_22
theorem j_6_0_192 : span (Z 6) 192 0 = true := @span_join (Z 6) 96 0 96 j_6_0_96 j_6_96_96
theorem j_6_192_192 : span (Z 6) 192 192 = true := @span_join (Z 6) 96 192 96 j_6_192_96 j_6_288_96
theorem j_6_384_192 : span (Z 6) 192 384 = true := @span_join (Z 6) 96 384 96 j_6_384_96 j_6_480_96
theorem j_6_576_192 : span (Z 6) 192 576 = true := @span_join (Z 6) 96 576 96 j_6_576_96 j_6_672_96
theorem j_6_768_192 : span (Z 6) 192 768 = true := @span_join (Z 6) 96 768 96 j_6_768_96 j_6_864_96
theorem j_6_0_384 : span (Z 6) 384 0 = true := @span_join (Z 6) 192 0 192 j_6_0_192 j_6_192_192
theorem j_6_384_384 : span (Z 6) 384 384 = true := @span_join (Z 6) 192 384 192 j_6_384_192 j_6_576_192
theorem j_6_768_262 : span (Z 6) 262 768 = true := @span_join (Z 6) 192 768 70 j_6_768_192 j_6_960_70
theorem j_6_0_768 : span (Z 6) 768 0 = true := @span_join (Z 6) 384 0 384 j_6_0_384 j_6_384_384
theorem j_6_0_1030 : span (Z 6) 1030 0 = true := @span_join (Z 6) 768 0 262 j_6_0_768 j_6_768_262
theorem z_6 : span (Z 6) 1030 0 = true := j_6_0_1030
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
theorem h_7_924_7 : span (Z 7) 7 924 = true := by decide +kernel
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
theorem j_7_912_19 : span (Z 7) 19 912 = true := @span_join (Z 7) 12 912 7 h_7_912_12 h_7_924_7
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
theorem j_7_0_96 : span (Z 7) 96 0 = true := @span_join (Z 7) 48 0 48 j_7_0_48 j_7_48_48
theorem j_7_96_96 : span (Z 7) 96 96 = true := @span_join (Z 7) 48 96 48 j_7_96_48 j_7_144_48
theorem j_7_192_96 : span (Z 7) 96 192 = true := @span_join (Z 7) 48 192 48 j_7_192_48 j_7_240_48
theorem j_7_288_96 : span (Z 7) 96 288 = true := @span_join (Z 7) 48 288 48 j_7_288_48 j_7_336_48
theorem j_7_384_96 : span (Z 7) 96 384 = true := @span_join (Z 7) 48 384 48 j_7_384_48 j_7_432_48
theorem j_7_480_96 : span (Z 7) 96 480 = true := @span_join (Z 7) 48 480 48 j_7_480_48 j_7_528_48
theorem j_7_576_96 : span (Z 7) 96 576 = true := @span_join (Z 7) 48 576 48 j_7_576_48 j_7_624_48
theorem j_7_672_96 : span (Z 7) 96 672 = true := @span_join (Z 7) 48 672 48 j_7_672_48 j_7_720_48
theorem j_7_768_96 : span (Z 7) 96 768 = true := @span_join (Z 7) 48 768 48 j_7_768_48 j_7_816_48
theorem j_7_864_67 : span (Z 7) 67 864 = true := @span_join (Z 7) 48 864 19 j_7_864_48 j_7_912_19
theorem j_7_0_192 : span (Z 7) 192 0 = true := @span_join (Z 7) 96 0 96 j_7_0_96 j_7_96_96
theorem j_7_192_192 : span (Z 7) 192 192 = true := @span_join (Z 7) 96 192 96 j_7_192_96 j_7_288_96
theorem j_7_384_192 : span (Z 7) 192 384 = true := @span_join (Z 7) 96 384 96 j_7_384_96 j_7_480_96
theorem j_7_576_192 : span (Z 7) 192 576 = true := @span_join (Z 7) 96 576 96 j_7_576_96 j_7_672_96
theorem j_7_768_163 : span (Z 7) 163 768 = true := @span_join (Z 7) 96 768 67 j_7_768_96 j_7_864_67
theorem j_7_0_384 : span (Z 7) 384 0 = true := @span_join (Z 7) 192 0 192 j_7_0_192 j_7_192_192
theorem j_7_384_384 : span (Z 7) 384 384 = true := @span_join (Z 7) 192 384 192 j_7_384_192 j_7_576_192
theorem j_7_0_768 : span (Z 7) 768 0 = true := @span_join (Z 7) 384 0 384 j_7_0_384 j_7_384_384
theorem j_7_0_931 : span (Z 7) 931 0 = true := @span_join (Z 7) 768 0 163 j_7_0_768 j_7_768_163
theorem z_7 : span (Z 7) 931 0 = true := j_7_0_931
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
theorem h_8_60_7 : span (Z 8) 7 60 = true := by decide +kernel
theorem j_8_0_24 : span (Z 8) 24 0 = true := @span_join (Z 8) 12 0 12 h_8_0_12 h_8_12_12
theorem j_8_24_24 : span (Z 8) 24 24 = true := @span_join (Z 8) 12 24 12 h_8_24_12 h_8_36_12
theorem j_8_48_19 : span (Z 8) 19 48 = true := @span_join (Z 8) 12 48 7 h_8_48_12 h_8_60_7
theorem j_8_0_48 : span (Z 8) 48 0 = true := @span_join (Z 8) 24 0 24 j_8_0_24 j_8_24_24
theorem j_8_0_67 : span (Z 8) 67 0 = true := @span_join (Z 8) 48 0 19 j_8_0_48 j_8_48_19
theorem z_8 : span (Z 8) 67 0 = true := j_8_0_67
set_option maxRecDepth 1000000 in
theorem h_9_0_1 : span (Z 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z 9) 1 0 = true := h_9_0_1

set_option maxRecDepth 1000000 in
theorem lower : ∀ t : ℕ, HasCircuitSize 7 fT t → 10 ≤ t := by
  refine prove_base 7 100 9 fT rowsT xsT poolT NN NB HB HT PT
    ⟨fun i => (14 : ℕ).testBit i.val, fun i => (15 : ℕ).testBit i.val, by decide +kernel⟩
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

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 15]⟩], 16⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_108027__k10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_108027__k10 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282346701911064941663184615282606080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282346701911064941663184615282606080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_108027__k10.upper, PEqualNP.Outside.V_meta_108027__k10.lower⟩
