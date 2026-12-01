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
namespace PEqualNP.Outside.V_meta_95070__k10
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0x1111111f1115111f) 64) 0x1111111f1115131f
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
def rowsT : List ℕ := [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 3, 4, 8, 9, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 97, 98, 99, 100, 104, 108, 112, 116, 120, 124]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0x500500a02500a0, 0xa01404a01401402, 0x8094028028050128, 0x500500a02500a00, 0xa01404a014014028, 0x940280280501280, 0x500500a02500a00a, 0x1404a0140140280, 0x9402802805012805, 0x500a02500a00a0, 0x1404a01401402809, 0x4028028050128050, 0x500a02500a00a01, 0x404a014014028094, 0x280280501280500, 0x500a02500a00a014, 0x4a0140140280940, 0x2802805012805005, 0xa02500a00a0140, 0x4a01401402809402, 0x8028050128050050, 0xa02500a00a01404, 0xa014014028094028, 0x280501280500500, 0xa02500a00a01404a, 0x140140280940280, 0x280501280500500a, 0x2500a00a01404a0, 0x1401402809402802, 0x80501280500500a0, 0x2500a00a01404a01, 0x4014028094028028, 0x501280500500a02, 0x500a00a01404a014, 0x140280940280280, 0x501280500500a025, 0xa00a01404a0140, 0x1402809402802805, 0x1280500500a0250, 0xa00a01404a01401, 0x4028094028028050, 0x1280500500a02500, 0xa00a01404a014014, 0x280940280280501, 0x280500500a02500a, 0xa01404a0140140, 0x2809402802805012, 0x80500500a02500a0, 0xa01404a01401402, 0x8094028028050128, 0x500500a02500a00, 0xa01404a014014028, 0x940280280501280, 0x500500a02500a00a, 0x1404a0140140280, 0x9402802805012805, 0x500a02500a00a0, 0x1404a01401402809, 0x4028028050128050, 0x500a0257fffffff, 0xffff000000000001, 0xffffffffffffffff, 0xfffffff800000000, 0xfffffffffffff, 0xffffffffffc00000, 0x7fffffffff, 0xfffffffffffffe00, 0x3ffffff, 0xffffffffffffffff, 0xf000000000001fff, 0xffffffffffffffff, 0xffff800000000000, 0xffffffffffffffff, 0xfffffffc00000000, 0x7ffffffffffff, 0xffffffffffe00000, 0x3fffffffff, 0xffffffffffffff00, 0x1ffffff, 0xffffffffffffffff, 0xf800000000000fff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffff0000, 0x1ffffffff, 0xfffffffffffffff8, 0xfffff, 0xffffffffffffffff, 0xffc000000000007f, 0xffffffffffffffff, 0xfffffe0000000000, 0x3ffffffffffffff, 0xfffffffff0000000, 0x1fffffffffff, 0xffffffffffff8000, 0xffffffff, 0xfffffffffffffffc, 0x7ffff, 0xffffffffffffffff, 0xffe000000000003f, 0xffffffffffffffff, 0xffffff0000000000, 0x1ffffffffffffff, 0xfffffffff8000000, 0xfffffffffff, 0xffffffffffffc000, 0x7fffffff, 0xfffffffffffffffe, 0x3ffff, 0xffffffffffffffff, 0xfff000000000001f, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffffe00, 0x3ffffff, 0xffffffffffffffff, 0xf000000000001fff, 0xffffffffc0000000, 0x7fffffffffff], fw [0x608600c10600c1, 0xc01820c01821803, 0x418030430060830, 0x608600c10600c10, 0xc01820c018218030, 0x4180304300608300, 0x608600c10600c10c, 0x1820c0182180304, 0x1803043006083006, 0x8600c10600c10c0, 0x1820c01821803041, 0x8030430060830060, 0x8600c10600c10c01, 0x820c018218030418, 0x304300608300608, 0x600c10600c10c018, 0x20c0182180304180, 0x3043006083006086, 0xc10600c10c0182, 0xc01821803041803, 0x430060830060860, 0xc10600c10c01820, 0xc018218030418030, 0x4300608300608600, 0xc10600c10c01820c, 0x182180304180304, 0x300608300608600c, 0x10600c10c01820c0, 0x1821803041803043, 0x608300608600c1, 0x600c10c01820c01, 0x8218030418030430, 0x608300608600c10, 0x600c10c01820c018, 0x2180304180304300, 0x608300608600c106, 0xc10c01820c0182, 0x1803041803043006, 0x8300608600c1060, 0xc10c01820c01821, 0x8030418030430060, 0x8300608600c10600, 0xc10c01820c018218, 0x304180304300608, 0x300608600c10600c, 0x10c01820c0182180, 0x3041803043006083, 0x608600c10600c1, 0xc01820c01821803, 0x418030430060830, 0x608600c10600c10, 0xc01820c018218030, 0x4180304300608300, 0x608600c10600c10c, 0x1820c0182180304, 0x1803043006083006, 0x8600c10600c10c0, 0x1820c01821803041, 0x8030430060830060, 0x8600c1067fffffff, 0xfffffffffffffffe, 0x3ffff, 0xffffffffffffffff, 0xfff000000000001f, 0xffffffffffffffff, 0xffffff8000000000, 0xffffffffffffff, 0xfffffffffc000000, 0x7ffffffffff, 0xffffffffffffe000, 0x3fffffff, 0xffffffffffffffff, 0x1ffff, 0xffffffffffffffff, 0xfff800000000000f, 0xffffffffffffffff, 0xffffffc000000000, 0x7fffffffffffff, 0xfffffffffe000000, 0x3ffffffffff, 0xfffffffffffff000, 0x1fffffff, 0xffffc00000000000, 0x7fffffffffffffff, 0xfffffffe00000000, 0x3ffffffffffff, 0xfffffffffff00000, 0x1fffffffff, 0xffffffffffffff80, 0xffffff, 0xffffffffffffffff, 0xfc000000000007ff, 0xffffffffffffffff, 0xffffe00000000000, 0x3fffffffffffffff, 0xffffffff00000000, 0x1ffffffffffff, 0xfffffffffff80000, 0xfffffffff, 0xffffffffffffffc0, 0x7fffff, 0xffffffffffffffff, 0xfe000000000003ff, 0xffffffffffffffff, 0xfffff00000000000, 0x1fffffffffffffff, 0xffffffff80000000, 0xffffffffffff, 0xfffffffffffc0000, 0x7ffffffff, 0xffffffffffffffe0, 0x3fffff, 0xffffff8000000000, 0xffffffffffffff, 0xfffffffffc000000, 0x7ffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffff800000000000], fw [0x2a8528550a48550a, 0x50aa1490aa14a154, 0x2921542942a85242, 0xa8528550a48550a5, 0xaa1490aa14a1542, 0x921542942a85242a, 0x8528550a48550a50, 0xaa1490aa14a15429, 0x21542942a85242a8, 0x528550a48550a50a, 0xa1490aa14a154292, 0x1542942a85242a85, 0x28550a48550a50aa, 0x1490aa14a1542921, 0x542942a85242a852, 0x8550a48550a50aa1, 0x490aa14a15429215, 0x42942a85242a8528, 0x550a48550a50aa14, 0x90aa14a154292154, 0x2942a85242a85285, 0x50a48550a50aa149, 0xaa14a1542921542, 0x942a85242a852855, 0xa48550a50aa1490, 0xaa14a15429215429, 0x42a85242a8528550, 0xa48550a50aa1490a, 0xa14a154292154294, 0x2a85242a8528550a, 0x48550a50aa1490aa, 0x14a1542921542942, 0xa85242a8528550a4, 0x8550a50aa1490aa1, 0x4a1542921542942a, 0x85242a8528550a48, 0x550a50aa1490aa14, 0xa1542921542942a8, 0x5242a8528550a485, 0x50a50aa1490aa14a, 0x1542921542942a85, 0x242a8528550a4855, 0xa50aa1490aa14a1, 0x542921542942a852, 0x42a8528550a48550, 0xa50aa1490aa14a15, 0x42921542942a8524, 0x2a8528550a48550a, 0x50aa1490aa14a154, 0x2921542942a85242, 0xa8528550a48550a5, 0xaa1490aa14a1542, 0x921542942a85242a, 0x8528550a48550a50, 0xaa1490aa14a15429, 0x21542942a85242a8, 0x528550a48550a50a, 0xa1490aa14a154292, 0x1542942a85242a85, 0x28550a487fffffff, 0xffffffffffffffff, 0xfffffffffffc0000, 0x0, 0x1f, 0xffffffffffffffff, 0xffffffffffffffff, 0xff00000000000000, 0x0, 0x7ffffffffff, 0xffffffffffffffff, 0xffffffffc0000000, 0x0, 0x1ffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff80000000000000, 0x0, 0x3ffffffffff, 0xffffffffffffffff, 0xffffffffe0000000, 0x0, 0x7fffffffffffffff, 0xffffffffffffffff, 0xfffc000000000000, 0x0, 0x1fffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffff800, 0x0, 0x0, 0x3fffffffffffffff, 0xffffffffffffffff, 0xfffe000000000000, 0x0, 0xfffffffff, 0xffffffffffffffff, 0xffffffffff800000, 0x0, 0x3ff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffff000000000000, 0x0, 0x7ffffffff, 0xffffffffffffffff, 0xffffffffffc00000, 0x0, 0xffffffffffffff, 0xffffffffffffffff, 0xfffff80000000000, 0x1fff, 0xffffffffffffffff, 0xffffffffffffffff], fw [0x330630660c70660c, 0x60cc18e0cc18c198, 0x31c1983183306383, 0x30630660c70660c6, 0xcc18e0cc18c1983, 0x1c19831833063833, 0x630660c70660c60, 0xcc18e0cc18c19831, 0xc198318330638330, 0x630660c70660c60c, 0xc18e0cc18c19831c, 0x1983183306383306, 0x30660c70660c60cc, 0x18e0cc18c19831c1, 0x9831833063833063, 0x660c70660c60cc1, 0x8e0cc18c19831c19, 0x8318330638330630, 0x660c70660c60cc18, 0xe0cc18c19831c198, 0x3183306383306306, 0x60c70660c60cc18e, 0xcc18c19831c1983, 0x1833063833063066, 0xc70660c60cc18e0, 0xcc18c19831c19831, 0x8330638330630660, 0xc70660c60cc18e0c, 0xc18c19831c198318, 0x330638330630660c, 0x70660c60cc18e0cc, 0x18c19831c1983183, 0x30638330630660c7, 0x660c60cc18e0cc1, 0x8c19831c19831833, 0x638330630660c70, 0x660c60cc18e0cc18, 0xc19831c198318330, 0x638330630660c706, 0x60c60cc18e0cc18c, 0x19831c1983183306, 0x38330630660c7066, 0xc60cc18e0cc18c1, 0x9831c19831833063, 0x8330630660c70660, 0xc60cc18e0cc18c19, 0x831c198318330638, 0x330630660c70660c, 0x60cc18e0cc18c198, 0x31c1983183306383, 0x30630660c70660c6, 0xcc18e0cc18c1983, 0x1c19831833063833, 0x630660c70660c60, 0xcc18e0cc18c19831, 0xc198318330638330, 0x630660c70660c60c, 0xc18e0cc18c19831c, 0x1983183306383306, 0x30660c707fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffe0, 0x0, 0x0, 0x0, 0x0, 0x7ffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffe0000, 0x0, 0xf, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffc0000000000, 0x0, 0x0, 0x0, 0x7fffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffe000000000, 0x0, 0xffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xc000000000000000, 0x0, 0x0, 0x0, 0xfffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffffc00, 0x0, 0x0, 0x1fffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffff800000000, 0x0, 0x0, 0x0, 0xffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffe000, 0x0, 0x0], fw [0x3c07c0780f80780f, 0x80f01f00f01f01e0, 0x3e01e03e03c07c03, 0xc07c0780f80780f8, 0xf01f00f01f01e03, 0xe01e03e03c07c03c, 0x7c0780f80780f80, 0xf01f00f01f01e03e, 0x1e03e03c07c03c0, 0x7c0780f80780f80f, 0x1f00f01f01e03e0, 0x1e03e03c07c03c07, 0xc0780f80780f80f0, 0x1f00f01f01e03e01, 0xe03e03c07c03c07c, 0x780f80780f80f01, 0xf00f01f01e03e01e, 0x3e03c07c03c07c0, 0x780f80780f80f01f, 0xf01f01e03e01e0, 0x3e03c07c03c07c07, 0x80f80780f80f01f0, 0xf01f01e03e01e03, 0xe03c07c03c07c078, 0xf80780f80f01f00, 0xf01f01e03e01e03e, 0x3c07c03c07c0780, 0xf80780f80f01f00f, 0x1f01e03e01e03e0, 0x3c07c03c07c0780f, 0x80780f80f01f00f0, 0x1f01e03e01e03e03, 0xc07c03c07c0780f8, 0x780f80f01f00f01, 0xf01e03e01e03e03c, 0x7c03c07c0780f80, 0x780f80f01f00f01f, 0x1e03e01e03e03c0, 0x7c03c07c0780f807, 0x80f80f01f00f01f0, 0x1e03e01e03e03c07, 0xc03c07c0780f8078, 0xf80f01f00f01f01, 0xe03e01e03e03c07c, 0x3c07c0780f80780, 0xf80f01f00f01f01e, 0x3e01e03e03c07c0, 0x3c07c0780f80780f, 0x80f01f00f01f01e0, 0x3e01e03e03c07c03, 0xc07c0780f80780f8, 0xf01f00f01f01e03, 0xe01e03e03c07c03c, 0x7c0780f80780f80, 0xf01f00f01f01e03e, 0x1e03e03c07c03c0, 0x7c0780f80780f80f, 0x1f00f01f01e03e0, 0x1e03e03c07c03c07, 0xc0780f807fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffff80000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0xf, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0x8000000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffff000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1fffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff00000000000000, 0x0, 0x0, 0x0, 0x0, 0x0], fw [0x3ff8007ff0007ff0, 0xffe000ffe001ff, 0xc001ffc003ff8003, 0xff8007ff0007ff00, 0xffe000ffe001ffc, 0x1ffc003ff8003f, 0xf8007ff0007ff000, 0xffe000ffe001ffc0, 0x1ffc003ff8003ff, 0x8007ff0007ff000f, 0xfe000ffe001ffc00, 0x1ffc003ff8003ff8, 0x7ff0007ff000ff, 0xe000ffe001ffc001, 0xffc003ff8003ff80, 0x7ff0007ff000ffe, 0xffe001ffc001f, 0xfc003ff8003ff800, 0x7ff0007ff000ffe0, 0xffe001ffc001ff, 0xc003ff8003ff8007, 0xff0007ff000ffe00, 0xffe001ffc001ffc, 0x3ff8003ff8007f, 0xf0007ff000ffe000, 0xffe001ffc001ffc0, 0x3ff8003ff8007ff, 0x7ff000ffe000f, 0xfe001ffc001ffc00, 0x3ff8003ff8007ff0, 0x7ff000ffe000ff, 0xe001ffc001ffc003, 0xff8003ff8007ff00, 0x7ff000ffe000ffe, 0x1ffc001ffc003f, 0xf8003ff8007ff000, 0x7ff000ffe000ffe0, 0x1ffc001ffc003ff, 0x8003ff8007ff0007, 0xff000ffe000ffe00, 0x1ffc001ffc003ff8, 0x3ff8007ff0007f, 0xf000ffe000ffe001, 0xffc001ffc003ff80, 0x3ff8007ff0007ff, 0xffe000ffe001f, 0xfc001ffc003ff800, 0x3ff8007ff0007ff0, 0xffe000ffe001ff, 0xc001ffc003ff8003, 0xff8007ff0007ff00, 0xffe000ffe001ffc, 0x1ffc003ff8003f, 0xf8007ff0007ff000, 0xffe000ffe001ffc0, 0x1ffc003ff8003ff, 0x8007ff0007ff000f, 0xfe000ffe001ffc00, 0x1ffc003ff8003ff8, 0x7ff0007fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffffff0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xe000000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0], fw [0x3fffff8000007fff, 0xff000000fffffe00, 0x1fffffc000003, 0xfffff8000007ffff, 0xf000000fffffe000, 0x1fffffc000003f, 0xffff8000007fffff, 0xfffffe0000, 0x1fffffc000003ff, 0xfff8000007fffff0, 0xfffffe00000, 0x1fffffc000003fff, 0xff8000007fffff00, 0xfffffe000001, 0xfffffc000003ffff, 0xf8000007fffff000, 0xfffffe000001f, 0xffffc000003fffff, 0x8000007fffff0000, 0xfffffe000001ff, 0xfffc000003fffff8, 0x7fffff00000, 0xfffffe000001fff, 0xffc000003fffff80, 0x7fffff000000, 0xfffffe000001ffff, 0xfc000003fffff800, 0x7fffff000000f, 0xffffe000001fffff, 0xc000003fffff8000, 0x7fffff000000ff, 0xfffe000001fffffc, 0x3fffff80000, 0x7fffff000000fff, 0xffe000001fffffc0, 0x3fffff800000, 0x7fffff000000ffff, 0xfe000001fffffc00, 0x3fffff8000007, 0xfffff000000fffff, 0xe000001fffffc000, 0x3fffff8000007f, 0xffff000000fffffe, 0x1fffffc0000, 0x3fffff8000007ff, 0xfff000000fffffe0, 0x1fffffc00000, 0x3fffff8000007fff, 0xff000000fffffe00, 0x1fffffc000003, 0xfffff8000007ffff, 0xf000000fffffe000, 0x1fffffc000003f, 0xffff8000007fffff, 0xfffffe0000, 0x1fffffc000003ff, 0xfff8000007fffff0, 0xfffffe00000, 0x1fffffc000003fff, 0xff8000007fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]]
def NN : ℕ → ℕ
  | 5 => 19
  | 6 => 158
  | 7 => 277
  | 8 => 73
  | 9 => 1
  | _ => 0
def HTl5 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffff9730c79, 0xedb608a2ad32137f, 0xa24ad7f4a1750fa8, 0x9773f7d08cec63a2, 0x8c79419481ce643a, 0x7c8bb51157e294cc, 0x51bdf11c44ce9d9e, 0x3c53868f3587eb4b, 0x29cae774257ac21b, 0x10a299900fc8c868]]
def HTl6 : List ℕ := [fw [0x651c7dfa62e87bad, 0x6097031c5f70ec58, 0x5f6df5075d27f386, 0x5abd35cf5a14df98, 0x53434ae75174ff40, 0x4f5581604cfcf68f, 0x4cdde1a04cab90d4, 0x494a782a484b399d, 0x4822cb8945b1a5dd, 0x456ecd4c44b9b016, 0x4462e5e5442511de, 0x41fe8b2a4120ddc9, 0x40ee8cfd3e950c66, 0x3ce331f13c386525, 0x363680fc32d8088f, 0x30e4c48530479682, 0x2e491a912caec435, 0x2c8e756a2875a80d, 0x28139bf8271ebebd, 0x26ec6df126bf4863, 0x2563852021f342fe, 0x1f70d0c31efa8d33, 0x1d9ab5dd1d7d003c, 0x1bd8bf231b32cad2, 0x19ffca0217e1e2dd, 0x16a202be12649a47, 0x1251dd6511122bd8, 0xd66d4ca0be69605, 0xbe3404207fb43c7, 0x694d98e059c5630, 0x22fe92a0152a8be, 0x3220fc00155ac2], fw [0xcb703dc5c7b19365, 0xc513b43cc0b5588c, 0xbbf48f8ebb5e3fa2, 0xbaf5522ab9056e3f, 0xb7851008b6648a16, 0xb47ccd28b3b8ab1b, 0xb30256a6b2f447f4, 0xb2dbe007b01fd8ce, 0xaf388514ad9e2740, 0xad9d6693aa4be60b, 0xa71edc30a1f27082, 0x9ef54be59e8ee234, 0x9e822e6098f228e8, 0x98d0853b94f07407, 0x94a9abf6949ead5f, 0x912a5aa58e4c2af2, 0x8d3866a48d352511, 0x8d1cbd248b9dc83b, 0x8986e65088eca81f, 0x88a8fb3586580e99, 0x85a0fdc384d11356, 0x848cc328844b131a, 0x838bf005831e8b88, 0x81eb8ab8807c58b2, 0x7dc9e2797c329991, 0x79505cde7813d68b, 0x765b5be9759bdfa0, 0x74bf54db729b1eaf, 0x727a933d6eea8913, 0x6d91ff546b6f485a, 0x6b2df02f6962d05b, 0x66f21ad6656d8a14], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfe378486fd34b077, 0xfc9fe3adfa275f06, 0xf7db92f5f595a4e2, 0xf5799cfef0e2dfd6, 0xee4d613be9bc9927, 0xe90a9df1e7a16ea3, 0xe63001ebe5372c1e, 0xe4cefcd2e0b4750d, 0xdeee9fd0de4efadf, 0xdb9385d6da8d23ec, 0xd8c17989d87fe053, 0xd4f77136d3c3f347, 0xd3319bf9d264de44, 0xd1953dc6d02b20fa, 0xcf1d031fcec7b118]]
def HTl7 : List ℕ := [fw [0x3245e89630e4c485, 0x30cd878a3082febc, 0x3011dcc92f9916b6, 0x2e4b154f2e3ec3cf, 0x2df7f9132dc5a847, 0x2c3dd3592b031562, 0x2ab303af29ba4d3b, 0x2942c6002858424f, 0x2688e4bf25bd577e, 0x24d803d623d35280, 0x23003ab020b1890c, 0x207c731a1f0e085a, 0x1d527c981b32cad2, 0x1a7040b41a11708b, 0x1985df7f19538eb3, 0x192ecb9c18522e6c, 0x17caa5e2175a7a60, 0x16d58853154833a7, 0x1489d4b013f5da07, 0x13c3893b139663ad, 0x133cb606123aa06a, 0x102da3580fd3bc22, 0xf8d27e40f633204, 0xee745be0bdf87cf, 0xb8edf430a541b86, 0x95c0ea70838d630, 0x8068564067d9c93, 0x4ce069f04c30808, 0x48f5cd503fb2a58, 0x3748afc030db846, 0x2f4f2840203ce06, 0x7280490063605e], fw [0x735c138071b56751, 0x717703627163de72, 0x6e36d4976aa0fdc3, 0x697e98e969716f3f, 0x689a10ab6892ed73, 0x6627383965a6da9b, 0x64bcae2963327733, 0x61d11b7461967025, 0x6151a9d56146ab3e, 0x5d27f3865bc1a45d, 0x5bb8dc3a5bb6a5c6, 0x5b868b6e59fda29d, 0x592dedfe58c931c9, 0x577b306256f1601e, 0x53c93620516bbb36, 0x50d8cfb65004a086, 0x4fdd390b4f01e8e3, 0x4ee948fb4da6872e, 0x4d2456914d036d93, 0x4c70f7e04c4807a2, 0x4a8aaaeb494a782a, 0x4794511946cd0af3, 0x45b1a5dd43ff9364, 0x43e0fde44274a324, 0x4235c62940399480, 0x3f4b26f33f30208e, 0x3f22d1303e32e60c, 0x3bd74d423b2b2f35, 0x3a88023237d5ee0e, 0x37ce396c371a39f4, 0x3491099a328f16b3, 0x3288c1273256705b], fw [0xaf1acbd7ad8c73d6, 0xad5c72ecac2845e6, 0xab79a8daaa1ba1ba, 0xa8cbaad8a8177e32, 0xa7cc6d74a74f2b6e, 0xa5c6ab09a384a690, 0xa379a7f9a33ba560, 0xa1f3a703a19582e6, 0x9fd971f09cf6f418, 0x9cc4a34c9c0f699d, 0x9b7c1d599ae7c092, 0x9a7481dd9a423111, 0x990759f798b94840, 0x9886bf8e977ea189, 0x93f5f77a924bbbd3, 0x8ff6c5928f781aee, 0x8f57534c8ec98bcc, 0x8d3f34e28b8eae02, 0x8b65fd7e8a5f7054, 0x876c266e87131084, 0x85f53e7b85102031, 0x84f25e5884db9dfa, 0x83efe1e5830c87f5, 0x82701d738133ae8a, 0x807090947f83dde6, 0x7d7c827d7c1ad0a3, 0x7b3d31847a548b7d, 0x7a498ce67a0c405b, 0x7a08eac979f3d86e, 0x789a42f37832de0e, 0x77e123f276f3e3ea, 0x75c3c36975b8c4d2], fw [0xe672f974e640a8a8, 0xe4c2be6ee4b7bfd7, 0xe4b2ae3fe375cef7, 0xe295ca23e26cc02c, 0xe2404c33e2354d9c, 0xe15f412ce0b4750d, 0xe032dbb3db247c85, 0xd693b471d68c8dff, 0xd67b9ddcd550ab6c, 0xd4f77136d4203158, 0xd28e81ccd1712833, 0xd0fc8887d0956b2a, 0xce529088ce12f8ef, 0xcdfaa698cd51d116, 0xcb44b2adcb261629, 0xca7ae74fca534fe3, 0xc86aa120c8261c0e, 0xc74a195ec65f5494, 0xc53f84b0c42a94d6, 0xc428531fc32d0c0c, 0xc1ce8c80c1b6daa1, 0xc008b743bfc8ca15, 0xbed27ed0be6c5910, 0xbd678924bd023c44, 0xbccfeb78bcad9d49, 0xbc4dc9c4bb9ecc62, 0xbb4702a7baf5522a, 0xb9d80de4b9916033, 0xb926e0a5b8dab82b, 0xb8c4906cb7e6a7a7, 0xb797ebfbb7851008, 0xb69d6bf3b4bb9150], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff282737, 0xfe6fd4a9fce2c50b, 0xfcad0ab4fa64f883, 0xf96d31d5f7e28648, 0xf3871f19f2654c1d, 0xf19a0455f13f1b19, 0xf0a0b356ef8f6fa7, 0xef7d6dc4eea8c081, 0xee14c0e5eafea793, 0xea364174e96d94f5, 0xe8bddaf6e6fd8840]]
def HTl8 : List ℕ := [fw [0xddeef670d77f02f1, 0xd62f9f24d408f45d, 0xd293f0e9c65f5494, 0xc1ce8c80bcdd6ed7, 0xbb97f35fb57b1522, 0xb4889869b36e890e, 0xb2169ffab20e8639, 0xb130ad73ad5c72ec, 0xa7cc6d749cb8d004, 0x9c9889209c197542, 0x9c0f699d9886bf8e, 0x93ea64bd8ff6c592, 0x88e684e7885338a3, 0x86e0c27c7fdea5bf, 0x7a548b7d7a498ce6, 0x6c38a50169a4404c, 0x699ac16c66273839, 0x6611cfb7651ae5c5, 0x6509f95860a91a46, 0x5e7e55495d81d5bb, 0x5687bab754313231, 0x52c0e4c150d8cfb6, 0x47df9ba63f17a557, 0x382da3d934acc86a, 0x33b248623288c127, 0x3256705b30cd878a, 0x2e4b154f29ce3821, 0x277dbd7625fa944c, 0x1619e14a11e37ff3, 0xd538e640d17eb69, 0x50501f401c5b785, 0x184ea310013d150], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffe1807f, 0xfe2d7ba8fd9083fe, 0xf96c45daf081e499, 0xef8f6fa7e6fd8840, 0xe48ea26ae3175544]]
def NB : ℕ → ℕ
  | 5 => 1
  | 6 => 3
  | 7 => 5
  | 8 => 2
  | _ => 0
def HB : ℕ → ℕ
  | 5 => 0xfc8c868
  | 6 => fw [0xcec7b118, 0x656d8a1400155ac2]
  | 7 => fw [0xe6fd8840, 0xb4bb915075b8c4d2, 0x3256705b0063605e]
  | 8 => 0xe31755440013d150
  | _ => 0
def HT (s b : ℕ) : ℕ :=
  match s with
  | 5 => HTl5.getD b 0
  | 6 => HTl6.getD b 0
  | 7 => HTl7.getD b 0
  | 8 => HTl8.getD b 0
  | _ => 0
def PTl5 : List ℕ := [fw [0x23, 0x100053210026302, 0x2c321000130100, 0x12351004e3520012, 0x331003e352000830, 0x2001435200223520, 0x1351001b351000, 0x2341000d34100053, 0x51006f304008b340]]
def PTl6 : List ℕ := [fw [0x8c36000dd36000, 0x11306002f3510079, 0x3600000301004935, 0x10015361000d3610, 0x5340010f35000c, 0x2750001a36100193, 0x6200132010012351, 0x8c350000c30100, 0x2f34100567540015, 0x331005b36100c210, 0x3000c361000b3610, 0x553620006351000, 0x5330010b35000493, 0x6200283010056102, 0x12341002334200, 0x56100010c36000c2, 0x740000c351000b33, 0x10018342000a3510, 0xc210500c2104004, 0x935200f4101000e3, 0x42002d361000d301, 0xde360003e10100, 0x2675200fa305003e, 0x7530024360004731, 0x300dd35000a03600, 0x2d351003e74300c, 0x9330002610100df3, 0x6300dd362005c360], fw [0x90360009e35200, 0x6d10500537130092, 0x352003e102003131, 0x20012361002d3010, 0x8d3510090305005, 0x610500af35200703, 0x210086361000a361, 0xbc20500c136100, 0x6361007c361007b, 0x3610092342010f30, 0x40074361005b3140, 0x55321003e105004, 0x5330006c331006a3, 0x510011305006d704, 0x10b360004932100, 0x7b35100c2100007a, 0x3510060331003e10, 0x6d10400261050, 0x1053300074351000, 0xe360007930500261, 0x4003b3600055361, 0x7a341010230400, 0xe33000053500029, 0x36100d8360004936, 0x1004536000561040, 0x603610045350002, 0x4304003f35100553, 0x20053101010f360], fw [0x6d10000243500026, 0x742010236200ca10, 0xce36300f13620, 0x26732005371500e, 0xd75000c9360006d1, 0x300ca6510026100, 0x3e104005e31200, 0xd5351002933100ca, 0x652003e70300af36, 0x200e436000843120, 0x5610300d5341004, 0x5340000b321002f3, 0x6100261030029341]]
def PTl7 : List ℕ := [fw [0x14742004236000, 0xc000000eb41000b, 0x6600033250000b00, 0x22765000e7610, 0xd7640043660004, 0x2b20000f370000b7, 0x5300073510043630, 0x14732000936000, 0x1eb040033260001a, 0x3710011340000534, 0x2004276000413300, 0x423200014106001, 0xc271000e102000d1, 0x20001350002f712, 0xc101001c37000, 0xf360000b101000c, 0x660000e751000737, 0x2000536000003510, 0xc7530042103000, 0x13700006372002b1, 0x236160034270, 0x41370000e60200, 0x42720000e741000d, 0x754000c743001476, 0x5001410300463700, 0xb743002f613003, 0x3270000c76200113, 0x60000b762001eb60], fw [0x3b3700028a4000, 0x146610028753002a, 0x7430042b30002360, 0x50022b3000193500, 0x9370000f220002, 0x8743002136000053, 0x700019360001e764, 0x23102002210100, 0x1e3600023764000e, 0x1010022743000d10, 0x4000c10300413600, 0x43640000b103002, 0xa100000e100000c6, 0x6100140000023754, 0x47306000736100, 0xb6610014660001e, 0x1020043650002276, 0x200147520028b600, 0x1e350001e754001, 0x9370000e34100473, 0x7000221060024240, 0x24372002130500, 0x1360002c3600024, 0x2300006270001e71, 0x40032360000a3720, 0x14101001e602004, 0x3050028a1000413, 0x400000302000d000], fw [0x41350000e70300, 0x300000003370000a, 0x370003c270003075, 0x2002425000073020, 0x213700025351002, 0x31040022103002f7, 0x510028b300008270, 0x2f760000c76300, 0xc76500253020026, 0x3420022661000b76, 0x3000d101001e1000, 0xb105001d302002, 0xb751002a763002c3, 0x7000280000038270, 0x1e104002f10200, 0x15370003f2700028, 0x7630037260004210, 0x1934000323700, 0xf3050028b50000, 0x5340001b361002b1, 0x2000cb30000d605, 0x47305002a10200, 0x2b741000e6040011, 0x3700013302002200, 0x1e70400141020, 0x2a753001e703001, 0xb351004036000281, 0x1001b3720022753], fw [0xe104000d10500, 0x23101000c104002f, 0x1000006260000237, 0x39662000b7650, 0xb104000d100002, 0xf3510011350000e7, 0x600397600030102, 0x24270003e37000, 0x2b3510042b600019, 0x330002c350002f10, 0x1000c66400113300, 0xb664003e271002, 0xa602002276000053, 0x30001e760000d706, 0x2f662002d27000, 0x2b6600000201002b, 0x1010032350002371, 0x5001a270001b3020, 0x2a1030039100002, 0x5361004633000073, 0x700009350000e103, 0xd103002b66200, 0x307600005350000c, 0x102002b341000d60, 0x20028b2000281030, 0x42b50000b102000, 0xbb30001eb50001e3, 0x4001e7500024260], fw [0x3, 0x3240003537000372, 0x70000a303000c106, 0x2a604000b10600, 0x4037000452700025, 0x2700008260001466, 0x3003a10200231000, 0x237120023602003, 0x3361003b360003f2, 0x600353300035220]]
def PTl8 : List ℕ := [fw [0xf50000050000, 0x40100005050000, 0xe100000000000075, 0x20000f300000f310, 0xe300000e60000, 0xf5300005020000e, 0x4200004030000100, 0x7420000f6300, 0x5040000e620000, 0x7320000761000040, 0x6000010600004020, 0xf210000f32000, 0xf10000076500001, 0x30000e530000f54, 0x405000066300, 0xf6100005030000, 0xf5200005010000e4, 0x5060000f600, 0xe610000e41000, 0x1010000f650000e, 0x640000e310000404, 0xe63000076200, 0x76400001050000, 0x1040000e510000e3, 0x20000f400000f420, 0xf430000e20000, 0xe650000f510000f, 0x410000e520000f62], fw [0xf640000e540, 0xe500000f20000, 0x400000010200006, 0x600000e210000e43]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | 7 => PTl7.getD b 0
  | 8 => PTl8.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 3807 (Sgen 3807 9 xsT PT) NN (idxGen NB HB HT) id poolT s
theorem z_0 : span (Z 0) 0 0 = true := rfl
theorem z_1 : span (Z 1) 0 0 = true := rfl
theorem z_2 : span (Z 2) 0 0 = true := rfl
theorem z_3 : span (Z 3) 0 0 = true := rfl
theorem z_4 : span (Z 4) 0 0 = true := rfl
set_option maxRecDepth 1000000 in
theorem h_5_0_12 : span (Z 5) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_12_7 : span (Z 5) 7 12 = true := by decide +kernel
theorem j_5_0_19 : span (Z 5) 19 0 = true := @span_join (Z 5) 12 0 7 h_5_0_12 h_5_12_7
theorem z_5 : span (Z 5) 19 0 = true := j_5_0_19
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
theorem h_6_156_2 : span (Z 6) 2 156 = true := by decide +kernel
theorem j_6_0_24 : span (Z 6) 24 0 = true := @span_join (Z 6) 12 0 12 h_6_0_12 h_6_12_12
theorem j_6_24_24 : span (Z 6) 24 24 = true := @span_join (Z 6) 12 24 12 h_6_24_12 h_6_36_12
theorem j_6_48_24 : span (Z 6) 24 48 = true := @span_join (Z 6) 12 48 12 h_6_48_12 h_6_60_12
theorem j_6_72_24 : span (Z 6) 24 72 = true := @span_join (Z 6) 12 72 12 h_6_72_12 h_6_84_12
theorem j_6_96_24 : span (Z 6) 24 96 = true := @span_join (Z 6) 12 96 12 h_6_96_12 h_6_108_12
theorem j_6_120_24 : span (Z 6) 24 120 = true := @span_join (Z 6) 12 120 12 h_6_120_12 h_6_132_12
theorem j_6_144_14 : span (Z 6) 14 144 = true := @span_join (Z 6) 12 144 2 h_6_144_12 h_6_156_2
theorem j_6_0_48 : span (Z 6) 48 0 = true := @span_join (Z 6) 24 0 24 j_6_0_24 j_6_24_24
theorem j_6_48_48 : span (Z 6) 48 48 = true := @span_join (Z 6) 24 48 24 j_6_48_24 j_6_72_24
theorem j_6_96_48 : span (Z 6) 48 96 = true := @span_join (Z 6) 24 96 24 j_6_96_24 j_6_120_24
theorem j_6_0_96 : span (Z 6) 96 0 = true := @span_join (Z 6) 48 0 48 j_6_0_48 j_6_48_48
theorem j_6_96_62 : span (Z 6) 62 96 = true := @span_join (Z 6) 48 96 14 j_6_96_48 j_6_144_14
theorem j_6_0_158 : span (Z 6) 158 0 = true := @span_join (Z 6) 96 0 62 j_6_0_96 j_6_96_62
theorem z_6 : span (Z 6) 158 0 = true := j_6_0_158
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
theorem h_7_276_1 : span (Z 7) 1 276 = true := by decide +kernel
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
theorem j_7_264_13 : span (Z 7) 13 264 = true := @span_join (Z 7) 12 264 1 h_7_264_12 h_7_276_1
theorem j_7_0_48 : span (Z 7) 48 0 = true := @span_join (Z 7) 24 0 24 j_7_0_24 j_7_24_24
theorem j_7_48_48 : span (Z 7) 48 48 = true := @span_join (Z 7) 24 48 24 j_7_48_24 j_7_72_24
theorem j_7_96_48 : span (Z 7) 48 96 = true := @span_join (Z 7) 24 96 24 j_7_96_24 j_7_120_24
theorem j_7_144_48 : span (Z 7) 48 144 = true := @span_join (Z 7) 24 144 24 j_7_144_24 j_7_168_24
theorem j_7_192_48 : span (Z 7) 48 192 = true := @span_join (Z 7) 24 192 24 j_7_192_24 j_7_216_24
theorem j_7_240_37 : span (Z 7) 37 240 = true := @span_join (Z 7) 24 240 13 j_7_240_24 j_7_264_13
theorem j_7_0_96 : span (Z 7) 96 0 = true := @span_join (Z 7) 48 0 48 j_7_0_48 j_7_48_48
theorem j_7_96_96 : span (Z 7) 96 96 = true := @span_join (Z 7) 48 96 48 j_7_96_48 j_7_144_48
theorem j_7_192_85 : span (Z 7) 85 192 = true := @span_join (Z 7) 48 192 37 j_7_192_48 j_7_240_37
theorem j_7_0_192 : span (Z 7) 192 0 = true := @span_join (Z 7) 96 0 96 j_7_0_96 j_7_96_96
theorem j_7_0_277 : span (Z 7) 277 0 = true := @span_join (Z 7) 192 0 85 j_7_0_192 j_7_192_85
theorem z_7 : span (Z 7) 277 0 = true := j_7_0_277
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
  refine prove_base 7 3807 9 fT rowsT xsT poolT NN NB HB HT PT
    ⟨fun i => (5 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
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

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [15]⟩], 16⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_95070__k10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_95070__k10 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22685492237261675392125242413828870943 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22685492237261675392125242413828870943 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_95070__k10.upper, PEqualNP.Outside.V_meta_95070__k10.lower⟩
