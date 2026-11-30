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
namespace PEqualNP.Outside.V_meta_94610__k10
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0x1555155515551757) 64) 0x1555155515551777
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
def rowsT : List ℕ := [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0x420000, 0x124000002100000, 0x920000010800000, 0x4900000084000002, 0x4800000420000012, 0x4000002100000092, 0x10800000490, 0x84000002480, 0x420000012400, 0x2100000092000, 0x10800000490000, 0x84000002480000, 0x420000012400000, 0x2100000092000001, 0x800000490000008, 0x4000002480000042, 0x12400000210, 0x92000001080, 0x490000008400, 0x2480000042000, 0x12400000210000, 0x92000001080000, 0x490000008400000, 0x2480000042000001, 0x2400000210000009, 0x2000001080000049, 0x8400000248, 0x42000001240, 0x210000009200, 0x1080000049000, 0x8400000248000, 0x42000001240000, 0x210000009200000, 0x1080000049000000, 0x8400000248000004, 0x2000001240000021, 0x9200000108, 0x49000000840, 0x248000004200, 0x1240000021000, 0x9200000108000, 0x49000000840000, 0x248000004200000, 0x1240000021000000, 0x9200000108000004, 0x9000000840000024, 0x8000004200000124, 0x21000000920, 0x108000004900, 0x840000024800, 0x4200000124000, 0x21000000920000, 0x108000004900000, 0x840000024800000, 0x4200000124000002, 0x1000000920000010, 0x8000004900000084, 0x24800000420, 0x124000002100, 0x920000010800, 0x4900000084000, 0x24800000420000, 0x124000002100000, 0x920000010800000, 0x497fffffffffffff, 0xfc00000000000000, 0x1fffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffe00000, 0xffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffff000000000000, 0x7ffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffff800, 0x3fff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffff00000000, 0x7ffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xf800000000000000, 0x3fffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffc00000, 0x1ffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffe000000000000, 0xfffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff], fw [0x152a549454a9, 0x5248a952a4a2a54a, 0x92454a9525152a54, 0x922a54a928a952a4, 0x9152a549454a9524, 0x8a952a4a2a54a924, 0x54a9525152a54922, 0xa54a928a952a4915, 0x2a549454a95248a9, 0x52a4a2a54a92454a, 0x9525152a54922a54, 0xa928a952a49152a5, 0x49454a95248a952a, 0x4a2a54a92454a952, 0x5152a54922a54a92, 0x8a952a49152a5494, 0x54a95248a952a4a2, 0xa54a92454a952515, 0x2a54922a54a928a9, 0x52a49152a549454a, 0x95248a952a4a2a54, 0xa92454a9525152a5, 0x4922a54a928a952a, 0x49152a549454a952, 0x48a952a4a2a54a92, 0x454a9525152a5492, 0x2a54a928a952a491, 0x52a549454a95248a, 0x952a4a2a54a92454, 0xa9525152a54922a5, 0x4a928a952a49152a, 0x549454a95248a952, 0xa4a2a54a92454a95, 0x25152a54922a54a9, 0x28a952a49152a549, 0x454a95248a952a4a, 0x2a54a92454a95251, 0x52a54922a54a928a, 0x952a49152a549454, 0xa95248a952a4a2a5, 0x4a92454a9525152a, 0x54922a54a928a952, 0xa49152a549454a95, 0x248a952a4a2a54a9, 0x2454a9525152a549, 0x22a54a928a952a49, 0x152a549454a95248, 0xa952a4a2a54a9245, 0x4a9525152a54922a, 0x54a928a952a49152, 0xa549454a95248a95, 0x2a4a2a54a92454a9, 0x525152a54922a54a, 0x928a952a49152a54, 0x9454a95248a952a4, 0xa2a54a92454a9525, 0x152a54922a54a928, 0xa952a49152a54945, 0x4a95248a952a4a2a, 0x54a92454a9525152, 0xa54922a54a928a95, 0x2a49152a549454a9, 0x5248a952a4a2a54a, 0x92454a9525152a54, 0x927fffffffffffff, 0xffffffffffffffff, 0xe000000000000000, 0xfffffffffffffff8, 0x3f, 0xfffffffffffffe00, 0xfff, 0xffffffffffff8000, 0x3ffff, 0xffffffffffffffff, 0xffffffffff000000, 0x7ffffff, 0xffffffffc0000000, 0x1ffffffff, 0xfffffff000000000, 0x7fffffffff, 0xfffffc0000000000, 0x1fffffffffff, 0xffffffffffffffff, 0xfff8000000000000, 0x3fffffffffffff, 0xfe00000000000000, 0xfffffffffffffff, 0x8000000000000003, 0xffffffffffffffe0, 0xff, 0xffffffffffffffff, 0xffffffffffffc000, 0x1ffff, 0xffffffffffffffff, 0xffffffffff800000, 0x3ffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffff800000000, 0x3fffffffff, 0xfffffe0000000000, 0xfffffffffff, 0xffff800000000000, 0x3ffffffffffff, 0xffe0000000000000, 0xffffffffffffff, 0xffffffffffffffff, 0xc000000000000001, 0xfffffffffffffff0, 0x7f, 0xfffffffffffffc00, 0x1fff, 0xffffffffffff0000, 0x7ffff, 0xffffffffffffffff, 0xfffffffffe000000, 0xfffffff, 0xffffffff80000000, 0x3ffffffff, 0xffffffe000000000, 0xffffffffff, 0xfffff80000000000, 0x3fffffffffff, 0xffffffffffffffff, 0xfff0000000000000, 0x7fffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff], fw [0x264c99189932, 0x64713264c8c4c993, 0x2389932646264c99, 0x1c4c9932313264c8, 0xe264c99189932647, 0x13264c8c4c993238, 0x9932646264c991c4, 0xc9932313264c8e26, 0x4c99189932647132, 0x64c8c4c993238993, 0x2646264c991c4c99, 0x32313264c8e264c9, 0x918993264713264c, 0x8c4c993238993264, 0x6264c991c4c99323, 0x13264c8e264c9918, 0x993264713264c8c4, 0xc993238993264626, 0x4c991c4c99323132, 0x64c8e264c9918993, 0x264713264c8c4c99, 0x32389932646264c9, 0x91c4c9932313264c, 0x8e264c9918993264, 0x713264c8c4c99323, 0x89932646264c991c, 0x4c9932313264c8e2, 0x64c9918993264713, 0x264c8c4c99323899, 0x32646264c991c4c9, 0x932313264c8e264c, 0x9918993264713264, 0xc8c4c99323899326, 0x46264c991c4c9932, 0x313264c8e264c991, 0x8993264713264c8c, 0x4c99323899326462, 0x64c991c4c9932313, 0x264c8e264c991899, 0x3264713264c8c4c9, 0x932389932646264c, 0x991c4c9932313264, 0xc8e264c991899326, 0x4713264c8c4c9932, 0x389932646264c991, 0xc4c9932313264c8e, 0x264c991899326471, 0x3264c8c4c9932389, 0x932646264c991c4c, 0x9932313264c8e264, 0xc991899326471326, 0x4c8c4c9932389932, 0x646264c991c4c993, 0x2313264c8e264c99, 0x18993264713264c8, 0xc4c9932389932646, 0x264c991c4c993231, 0x3264c8e264c99189, 0x93264713264c8c4c, 0x9932389932646264, 0xc991c4c993231326, 0x4c8e264c99189932, 0x64713264c8c4c993, 0x2389932646264c99, 0x1c7fffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0x0, 0x3f, 0xffffffffffffffff, 0xfffffffffffff000, 0x0, 0x3ffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffff8000000, 0x0, 0x1ffffffff, 0xffffffffffffffff, 0xffffff8000000000, 0x0, 0x1fffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffc0000000000000, 0x0, 0xfffffffffffffff, 0xfffffffffffffffc, 0x0, 0xff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffe0000, 0xfffff, 0xffffffffffffffff, 0xfffffffffc000000, 0x1fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffc000000000, 0x0, 0xfffffffffff, 0xffffffffffffffff, 0xfffc000000000000, 0x0, 0xffffffffffffff, 0xffffffffffffffff, 0xfffffffffffffffe, 0x0, 0x7f, 0xffffffffffffffff, 0xffffffffffffe000, 0x0, 0x7ffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffff0000000, 0x0, 0x3ffffffff, 0xffffffffffffffff, 0xffffff0000000000, 0x0, 0x3fffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff80000000000000, 0x3ffffffffffffff, 0xe000000000000000], fw [0x3870e1e0e1c3, 0x8781c3870f070e1c, 0x3c0e1c38783870e1, 0xe070e1c3c1c3870f, 0x3870e1e0e1c3878, 0x1c3870f070e1c3c0, 0xe1c38783870e1e07, 0xe1c3c1c3870f038, 0x70e1e0e1c38781c3, 0x870f070e1c3c0e1c, 0x38783870e1e070e1, 0xc3c1c3870f03870e, 0x1e0e1c38781c3870, 0xf070e1c3c0e1c387, 0x83870e1e070e1c3c, 0x1c3870f03870e1e0, 0xe1c38781c3870f07, 0xe1c3c0e1c387838, 0x70e1e070e1c3c1c3, 0x870f03870e1e0e1c, 0x38781c3870f070e1, 0xc3c0e1c38783870e, 0x1e070e1c3c1c3870, 0xf03870e1e0e1c387, 0x81c3870f070e1c3c, 0xe1c38783870e1e0, 0x70e1c3c1c3870f03, 0x870e1e0e1c38781c, 0x3870f070e1c3c0e1, 0xc38783870e1e070e, 0x1c3c1c3870f03870, 0xe1e0e1c38781c387, 0xf070e1c3c0e1c38, 0x783870e1e070e1c3, 0xc1c3870f03870e1e, 0xe1c38781c3870f0, 0x70e1c3c0e1c38783, 0x870e1e070e1c3c1c, 0x3870f03870e1e0e1, 0xc38781c3870f070e, 0x1c3c0e1c38783870, 0xe1e070e1c3c1c387, 0xf03870e1e0e1c38, 0x781c3870f070e1c3, 0xc0e1c38783870e1e, 0x70e1c3c1c3870f0, 0x3870e1e0e1c38781, 0xc3870f070e1c3c0e, 0x1c38783870e1e070, 0xe1c3c1c3870f0387, 0xe1e0e1c38781c38, 0x70f070e1c3c0e1c3, 0x8783870e1e070e1c, 0x3c1c3870f03870e1, 0xe0e1c38781c3870f, 0x70e1c3c0e1c3878, 0x3870e1e070e1c3c1, 0xc3870f03870e1e0e, 0x1c38781c3870f070, 0xe1c3c0e1c3878387, 0xe1e070e1c3c1c38, 0x70f03870e1e0e1c3, 0x8781c3870f070e1c, 0x3c0e1c38783870e1, 0xe07fffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffc0, 0x0, 0x0, 0x0, 0x3ffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffe00000000, 0x0, 0x0, 0x0, 0x1fffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xf000000000000000, 0x0, 0x0, 0xff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffff00000, 0x0, 0x0, 0x1fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffff00000000000, 0x0, 0x0, 0x0, 0xffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffff80, 0x0, 0x0, 0x0, 0x7ffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffc00000000, 0x0, 0x0, 0x0, 0x3fffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfc00000000000000, 0x0], fw [0x3f80fe00fe03, 0xf801fc07f007f01f, 0xc00fe03f803f80fe, 0x7f01fc01fc07f0, 0x3f80fe00fe03f80, 0x1fc07f007f01fc00, 0xfe03f803f80fe007, 0xf01fc01fc07f003f, 0x80fe00fe03f801fc, 0x7f007f01fc00fe0, 0x3f803f80fe007f01, 0xfc01fc07f003f80f, 0xe00fe03f801fc07f, 0x7f01fc00fe03f8, 0x3f80fe007f01fc0, 0x1fc07f003f80fe00, 0xfe03f801fc07f007, 0xf01fc00fe03f803f, 0x80fe007f01fc01fc, 0x7f003f80fe00fe0, 0x3f801fc07f007f01, 0xfc00fe03f803f80f, 0xe007f01fc01fc07f, 0x3f80fe00fe03f8, 0x1fc07f007f01fc0, 0xfe03f803f80fe00, 0x7f01fc01fc07f003, 0xf80fe00fe03f801f, 0xc07f007f01fc00fe, 0x3f803f80fe007f0, 0x1fc01fc07f003f80, 0xfe00fe03f801fc07, 0xf007f01fc00fe03f, 0x803f80fe007f01fc, 0x1fc07f003f80fe0, 0xfe03f801fc07f00, 0x7f01fc00fe03f803, 0xf80fe007f01fc01f, 0xc07f003f80fe00fe, 0x3f801fc07f007f0, 0x1fc00fe03f803f80, 0xfe007f01fc01fc07, 0xf003f80fe00fe03f, 0x801fc07f007f01fc, 0xfe03f803f80fe0, 0x7f01fc01fc07f00, 0x3f80fe00fe03f801, 0xfc07f007f01fc00f, 0xe03f803f80fe007f, 0x1fc01fc07f003f8, 0xfe00fe03f801fc0, 0x7f007f01fc00fe03, 0xf803f80fe007f01f, 0xc01fc07f003f80fe, 0xfe03f801fc07f0, 0x7f01fc00fe03f80, 0x3f80fe007f01fc01, 0xfc07f003f80fe00f, 0xe03f801fc07f007f, 0x1fc00fe03f803f8, 0xfe007f01fc01fc0, 0x7f003f80fe00fe03, 0xf801fc07f007f01f, 0xc00fe03f803f80fe, 0x7fffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffc0000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1fffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffff00, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff00000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x7ffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffc00000000000, 0x0, 0x0, 0x0, 0x0, 0x0], fw [0x3fff0000fffc, 0x1fff80007ffe0, 0xfffc0003fff00, 0x7ffe0001fff800, 0x3fff0000fffc000, 0x1fff80007ffe0000, 0xfffc0003fff00007, 0xffe0001fff80003f, 0xff0000fffc0001ff, 0xf80007ffe0000fff, 0xc0003fff00007ffe, 0x1fff80003fff0, 0xfffc0001fff80, 0x7ffe0000fffc00, 0x3fff00007ffe000, 0x1fff80003fff0000, 0xfffc0001fff80007, 0xffe0000fffc0003f, 0xff00007ffe0001ff, 0xf80003fff0000fff, 0xc0001fff80007ffe, 0xfffc0003fff0, 0x7ffe0001fff80, 0x3fff0000fffc00, 0x1fff80007ffe000, 0xfffc0003fff0000, 0x7ffe0001fff80003, 0xfff0000fffc0001f, 0xff80007ffe0000ff, 0xfc0003fff00007ff, 0xe0001fff80003fff, 0xfffc0001fff8, 0x7ffe0000fffc0, 0x3fff00007ffe00, 0x1fff80003fff000, 0xfffc0001fff8000, 0x7ffe0000fffc0003, 0xfff00007ffe0001f, 0xff80003fff0000ff, 0xfc0001fff80007ff, 0xe0000fffc0003fff, 0x7ffe0001fff8, 0x3fff0000fffc0, 0x1fff80007ffe00, 0xfffc0003fff000, 0x7ffe0001fff8000, 0x3fff0000fffc0001, 0xfff80007ffe0000f, 0xffc0003fff00007f, 0xfe0001fff80003ff, 0xf0000fffc0001fff, 0x80007ffe0000fffc, 0x3fff00007ffe0, 0x1fff80003fff00, 0xfffc0001fff800, 0x7ffe0000fffc000, 0x3fff00007ffe0001, 0xfff80003fff0000f, 0xffc0001fff80007f, 0xfe0000fffc0003ff, 0xf00007ffe0001fff, 0x80003fff0000fffc, 0x1fff80007ffe0, 0xfffc0003fff00, 0x7fffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffe00000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffff80000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0], fw [0x3fffffff0000, 0x1fffffff80000, 0xfffffffc00000, 0x7ffffffe000000, 0x3fffffff0000000, 0x1fffffff80000000, 0xfffffffc00000007, 0xffffffe00000003f, 0xffffff00000001ff, 0xfffff80000000fff, 0xffffc00000007fff, 0xfffe00000003ffff, 0xfff00000001fffff, 0xff80000000ffffff, 0xfc00000007ffffff, 0xe00000003fffffff, 0x1fffffff8, 0xfffffffc0, 0x7ffffffe00, 0x3fffffff000, 0x1fffffff8000, 0xfffffffc0000, 0x7ffffffe00000, 0x3fffffff000000, 0x1fffffff8000000, 0xfffffffc0000000, 0x7ffffffe00000003, 0xfffffff00000001f, 0xffffff80000000ff, 0xfffffc00000007ff, 0xffffe00000003fff, 0xffff00000001ffff, 0xfff80000000fffff, 0xffc00000007fffff, 0xfe00000003ffffff, 0xf00000001fffffff, 0x80000000fffffffc, 0x7ffffffe0, 0x3fffffff00, 0x1fffffff800, 0xfffffffc000, 0x7ffffffe0000, 0x3fffffff00000, 0x1fffffff800000, 0xfffffffc000000, 0x7ffffffe0000000, 0x3fffffff00000001, 0xfffffff80000000f, 0xffffffc00000007f, 0xfffffe00000003ff, 0xfffff00000001fff, 0xffff80000000ffff, 0xfffc00000007ffff, 0xffe00000003fffff, 0xff00000001ffffff, 0xf80000000fffffff, 0xc00000007ffffffe, 0x3fffffff0, 0x1fffffff80, 0xfffffffc00, 0x7ffffffe000, 0x3fffffff0000, 0x1fffffff80000, 0xfffffffc00000, 0x7fffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffe0000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]]
def NN : ℕ → ℕ
  | 3 => 3
  | 4 => 51
  | 5 => 196
  | 6 => 508
  | 7 => 460
  | 8 => 78
  | 9 => 1
  | _ => 0
def HTl3 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffb6df06a7, 0x62bd5ce20df5eb0e]]
def HTl4 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffd6166d7, 0xf9e1c4aff865dd05, 0xf5958152efecb7e0, 0xe95526e5df823372, 0xdeebdea8d30ece85, 0xcd60ebe2c9285f92, 0xc21a7e41be223fc0, 0xbe01a729bbd11073, 0xbb73d758b7c6d700, 0xb692219f9ae659fa, 0x99e5f0c395a8efe4, 0x922b107182595505, 0x718b71336b644c64, 0x5d8bd7665cb24a71, 0x56a2d56e562d0e57, 0x54f3fe89509688f4, 0x4f46a4724ee85c5a, 0x4ab2706f45f5aa1c, 0x3c7d59393c42701f, 0x396467f93927272d, 0x382e24b935cc208a, 0x28a3bf4626fbfeed, 0x2216a7d11dc8c451, 0x1d7b5f881960f474, 0x12950b450fe4be0a, 0xecb5526021cfcac]]
def HTl5 : List ℕ := [fw [0x4c4c87764ba8e6ad, 0x48cea80345bc0ca0, 0x4537149044d09507, 0x445041bc44134e24, 0x40d3775740c2926a, 0x4034a4923edf54d6, 0x3e847e7f3e79db63, 0x3e31d8d63e12452f, 0x3d4b37e23c7996ba, 0x3aab5ac5393d8fef, 0x3895e7083869ce44, 0x371c57b5363b4c53, 0x353eeb7034603e71, 0x326befe93190ebfc, 0x2df7eb722c38ed72, 0x2c22821b2bf666e0, 0x2bce1ef32972322b, 0x286dd404282f08c5, 0x280f4bd927efe259, 0x269aa99a26781cc8, 0x214aa4791fc17054, 0x1e1a3f0a1d7b5f88, 0x1bd62d431ae12797, 0x18522c3517eb2573, 0x1586999c15760dbc, 0x127f8589109272e8, 0xe17cc250d57c29a, 0xd466d000ba87262, 0xa9f449708e86216, 0x7deda42061d5977, 0x5bbdf3304db0275, 0x4a17add021cfcac], fw [0xa741afcea69bde27, 0xa5f2102ca09d4659, 0x9fb8f8589d1506e4, 0x9c4252119c05d74b, 0x9b68c51c9a6918fa, 0x9a4fd6de9884488c, 0x9625cb0496051b55, 0x94e38902945000b7, 0x93aa7934934d8945, 0x923adabe91fc7df6, 0x8f4d039f8e6973cb, 0x8dfd1f1d8af01682, 0x8a1091d789b26617, 0x8800e0a587912225, 0x83babe8181b772d7, 0x7fb2f62c7df3aad7, 0x7cd880e77b33d3e4, 0x7af8eaca79504172, 0x79042ad078f19ddb, 0x781ae2a477ff788e, 0x77a574b576e49f64, 0x768f131974233141, 0x724055e371eaf460, 0x6e8eac116c097cc1, 0x6754ae5265220d4b, 0x60fa14d35d89c8b9, 0x5cbe883b5c7f3efc, 0x5c20d89b5ac32482, 0x58a99abe56751a6d, 0x55298612548162d8, 0x517445755084198f, 0x4e9b38b54d81cfd1], fw [0xf6dd5acbf6678025, 0xf5061143f4ad5804, 0xf1abfaf0f18831d0, 0xf061c423efcabeba, 0xeebca375eeb1e58d, 0xecd5f589eb5747ee, 0xeb500247eb3ec402, 0xea903bfee9de99f3, 0xe9996930e8e388fb, 0xe878c4c0e7130124, 0xe4bfa8c4e42de51f, 0xe3204869e2798576, 0xdf4756d3ddd638be, 0xddb7aa39db1baee0, 0xd9ddfa3dd89c6b6e, 0xd6ea2bced41ef715, 0xd3011688d2c60c79, 0xd0e89292cd0f6d15, 0xcc9f755bcbca5aee, 0xca9f24c4c913e11f, 0xc72e1db9c6827b18, 0xc2d2de6dc12b5469, 0xc10fcfb0c0e43bda, 0xc0538e30bb8bc8f2, 0xb7f3f59db7a2b3ac, 0xb786b471b7465922, 0xb5fff6cdb54664fd, 0xb404fe69b391b47e, 0xb28d91d5b0ca6206, 0xb051bf71afb688ff, 0xab53e04eaa1ac70f, 0xaa153b70a755d549], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfdb2db09fd80cf14, 0xfcb821d4fa878b1e]]
def HTl6 : List ℕ := [fw [0x1bb817791b037cb3, 0x1aba0c071a64269e, 0x19fe942b19d9dd79, 0x19d2299019adc4b5, 0x197d8971193c8996, 0x18bdc328180c211d, 0x17b6766716e3d5d5, 0x16a64bea1680b4b8, 0x167fdffc159c6fd7, 0x1489f3841396469c, 0x1379a90c13724c49, 0x131cd7ca12c9f1ea, 0x12497eaf11d21703, 0x11b1293d114dcf93, 0x10eeb80110dc000c, 0x10c1cbc5109a6807, 0xfbba5cf0fba918f, 0xedb1ec40eaa145f, 0xdcf10d20db5463a, 0xd7ce3e30d66788c, 0xd43ec520ca0f4fd, 0xbc5e7c50b55f00b, 0xb0eebf70a36a420, 0x9559f7408b57891, 0x86abbeb07f4780c, 0x6ef9ca406d5dde7, 0x6d5686c06814103, 0x6568cfd05e49869, 0x53e14ff0517b2f8, 0x5050c0504e7e5b9, 0x3c58eea032334f7, 0x24c7e3f0189591d], fw [0x38cd328538a77235, 0x388934e43835ba48, 0x37b910de36cb5dcf, 0x36474d3235bbe9a7, 0x3593d57b352992c2, 0x351dfad5329dc4cd, 0x3263775b325e37ec, 0x323e875032232ddd, 0x30ca026830a9254f, 0x306275a030568b13, 0x30443d9c2ffddf64, 0x2fab448d2f30b30c, 0x2f183ed32d731e25, 0x2d68603d2cda362b, 0x2cb7d8662c9a7fa6, 0x2c14ca1e2bd9c00f, 0x2bcb24502bae563e, 0x2b94d1132b665934, 0x2aa441942a55dc04, 0x2a067cf729f53eb2, 0x2946b6ae28c4fd91, 0x279a03ab2798eb0b, 0x2650c5e125ca4a9c, 0x24b49bd12495074f, 0x241b0b9823e32626, 0x2340a51021c19836, 0x218f78a82174f577, 0x214e4cd721300026, 0x206956291f96634a, 0x1e7d81531e6615a9, 0x1df845e41de56791, 0x1d621cee1c707fea], fw [0x5a54d6b257d3098a, 0x576472cc57281fb9, 0x5708a6e056ed17f8, 0x56a1a01e565c8fea, 0x5622fd5e561d697e, 0x545812b9543d1447, 0x542c8867531e560d, 0x5176aadb510df0b6, 0x50c31dfb4ff6f43b, 0x4f4aabb84f48ed93, 0x4ec1c0454e35be78, 0x4e27aa664deef779, 0x4cce46d04c0e3d45, 0x4bc3dd084bb8911d, 0x4ba8e6ad4b43e0d2, 0x4b03c47f4af39849, 0x4ad89f234951ba5f, 0x493be9d047d84016, 0x46d077d546b06b36, 0x45ec9c354544212c, 0x44ce947d43ab9cd6, 0x43925ed843917d20, 0x4357f58841465508, 0x40d3775740ad0cae, 0x3fc09a093f08ca6d, 0x3eeff02e3dea442b, 0x3d14cb9d3c74e1d6, 0x3c2696593bd3f518, 0x3bb2c8be3b415053, 0x3a5857113a366979, 0x3a351d9a39d5f987, 0x3933bb7b390de493], fw [0x7d65297a7d3af92a, 0x7cd880e77cc8bfda, 0x7b3011657a3e48f6, 0x7a17798f797816e2, 0x78b68bc5787a42b8, 0x774c61b3773bd4be, 0x771b1ee5770710a4, 0x768f1319760d50d6, 0x73f4db2873bdf54b, 0x73803f97737ed12f, 0x7340746771722e99, 0x7146adaf704766a7, 0x6fcab7806e4fb724, 0x6e2a4c036dfbed3b, 0x6cb205a46c6ee5a0, 0x6bbaddd56ad8fcc6, 0x6ac777af68d8e1ea, 0x68809c246828acd6, 0x67807da2676b1714, 0x6683a8bd65568df7, 0x652e977364fec9ac, 0x645b8d6b642cdd37, 0x63d7d7b963b78c20, 0x62fb6948628dc596, 0x627f37dd60f2cf0d, 0x60b106a8607a5c22, 0x5fbe73215fb804b9, 0x5e96bdea5e77eaff, 0x5e2a0c7d5beb7db9, 0x5beadb265be5008b, 0x5b5b48ff5a9b0f53, 0x5a9192db5a667497], fw [0xa26f4adaa22d2e06, 0xa1d103caa1c284db, 0xa0f689caa09d4659, 0xa0823185a07863ee, 0xa06ddd08a05fe928, 0x9e5dd7009e48c455, 0x9de448989cb2ed28, 0x9c4043649a3703e6, 0x99b5e25d99799f2d, 0x98dea628989deb01, 0x989b03d398943b64, 0x97c58e069738d8c6, 0x95810e75952b9518, 0x950bfbef949c0ccf, 0x9482bee5945b41cb, 0x9388f61d9337dd83, 0x915d6dc9910d781a, 0x90fa7f708f5161fe, 0x8f3a943a8e6973cb, 0x8e529f018dfc1060, 0x8d8dc3608d1f3f22, 0x8c279ee68bd7eaa6, 0x8b6ccb6e8b2b4052, 0x8af53e638a4e5fc0, 0x89fb7ec989ea93e1, 0x89a4ae1a8969a40b, 0x86d721e385e4ecd9, 0x84e1d28484c7afd9, 0x8472874b82aee9fd, 0x8280b5c381b70b1e, 0x7eeb1f3d7ec61744, 0x7e453be87df60a63], fw [0xc25fc8cfc22fd64c, 0xc115184cc079e1d4, 0xc06ded82c06861e3, 0xc01e2542bfbc46c6, 0xbe6970d7be48e78e, 0xbd7ccb6fbcfc24d9, 0xbcf1a25fba93ba68, 0xba099ea5b9a0feab, 0xb97e4566b91d9da7, 0xb90e39b3b806bc1d, 0xb7baa57bb6b5f339, 0xb67a3738b5e1b6d0, 0xb5bea94ab5458dc4, 0xb50cc03db4a1b35f, 0xb45aaa3bb4400309, 0xb42fdb98b2d1461f, 0xb1bd4e4fb030322e, 0xb02e868aafe2ac87, 0xaf6b5aaaaf0943c2, 0xadae698ead4526bc, 0xacf96388acb5aeb3, 0xac39b0bfac2131fc, 0xabe31b35aba0c3ac, 0xab47de65ab1ac73b, 0xab0fe616ab06080c, 0xaaad62c0a9ed2d52, 0xa8341b12a7b68c97, 0xa77dc897a7772d0a, 0xa731b1f5a5f78a4f, 0xa4d32fa6a4bc9a3e, 0xa42db666a3d887f6, 0xa3bc9b22a38c6c0b], fw [0xe1bc8fa2e0c43538, 0xe06a8ebee03bd334, 0xdf5463b7df522c5c, 0xdef44bb1dc8ebf09, 0xdc25a979dc22e6ec, 0xdbbbf109daf879b0, 0xdabc51f6d972c6a3, 0xd9065189d8d5e2cb, 0xd8c6ab71d89aa777, 0xd6942fe4d675339a, 0xd4c9654cd41ef715, 0xd3964ca7d388d95b, 0xd36e4ff9d30bf06f, 0xd2de248ed2617681, 0xd1bbb14ad184bf24, 0xd128671dd0f15569, 0xd0e8d800d00af9e8, 0xd00099e6cf6b6702, 0xcda364e8cd1fee76, 0xccb06c03cc82ba73, 0xcbfc04e0cba24192, 0xcb17224fc9fb4bf6, 0xc997af01c97a2640, 0xc932a842c8f0ae57, 0xc896a01fc7f27bd8, 0xc70d5f9ec6b1cfb1, 0xc6811e49c6479cd0, 0xc572cee4c4d8f2a2, 0xc4840a8dc4806a8a, 0xc4163f86c3cc4dbc, 0xc3a664b7c287c372, 0xc27d87dcc271392c], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffc84871ff9ab685, 0xff34cd0cff1619b7, 0xff0e445dff0a08db, 0xfdb2d439fccdda9d, 0xfc969eb7fb9e1ec8, 0xfb8604e8fb742c94, 0xfa62037afa42439d, 0xf9f7e213f9a157ba, 0xf970af74f8fe8cb0, 0xf8efdb77f8ccabe9, 0xf8af9209f8926c49, 0xf71a5854f6592e57, 0xf5fcd3cdf5e11575, 0xf4b0023df4761959, 0xf3fcdfa8f23ff789, 0xf1abfaf0f18a7aac, 0xf1006592ef80dcb1, 0xef508859ef3979df, 0xef34a100ef083a1c, 0xee8d18abee6d03aa, 0xee6661aceddbd898, 0xed63b448ed520079, 0xeca44d0fec93d432, 0xebe282fdead57959, 0xeac70adae9e39a85, 0xe8cbb61be892d090, 0xe6d5df74e69a80ea, 0xe67d4780e3c9fdfa, 0xe3964c92e373ec22, 0xe2ff680de271b680]]
def HTl7 : List ℕ := [fw [0x206d7eb32017b468, 0x1f9890131ef24de4, 0x1e29e3bc1d670109, 0x1d621cee1d5a3241, 0x1cba9fd51c93e8d6, 0x1c64ad341c095fc2, 0x1b9793b51b9688b2, 0x1b913b721b7f87a3, 0x1ad1d4391ac15b5c, 0x19fc292318f49204, 0x18d48a31181121af, 0x180f544016d1d04a, 0x1683514c14ca154a, 0x14c8081414bf420f, 0x13ddea9311c9d3b9, 0x1112659210ff68b1, 0x10eeb80110e10004, 0x10a5f5f5104b5bc0, 0xe695a5e0d6103cd, 0xd58c08f0d1db680, 0xc369a7e0abc4633, 0xa5330a30a506e16, 0xa08ae5e09ce0565, 0x978c13c085b0c12, 0x818264007a04dcd, 0x77c2e6a06f4329b, 0x6c82ea10648d500, 0x61b40a0060dcaf1, 0x52d9878050adf33, 0x4c1b70e024c7e3f, 0x19bd723013cb5d0, 0x1397799002e98b9], fw [0x49c566a24976af98, 0x48e7932c4891adc3, 0x476a10bb44ce947d, 0x44b7526d43bb86b0, 0x433f82b943302444, 0x42b77aa9425715d1, 0x42345c8c41c3cdc1, 0x419fd36e3fdeb062, 0x3f0987313cf81a8e, 0x3bdc58b83baa6b08, 0x3b4d19673b415053, 0x393c731c38e64954, 0x3843ed8037d84192, 0x3783269937435b5a, 0x36f29e1936e2ffb6, 0x36984310368bc1f1, 0x3640376f3621ff31, 0x35ef9587351d23c9, 0x33ca838332f0f14d, 0x329f905231f3160f, 0x310bf822306275a0, 0x2feed9da2fb6e042, 0x2f85f4eb2e8c01da, 0x2e10e67b2d3bcb87, 0x2c8cc7a92c51bd9a, 0x2be05b632bc41483, 0x2b4a4ee22a2dae30, 0x29b38c1227be836f, 0x272c13da266379e1, 0x240e9c9f23d56e29, 0x239a641a235f882e, 0x22a3a083222a66d2], fw [0x6920a5e46886a9e3, 0x6885de366863f09e, 0x66b6bc096683a8bd, 0x66587e6d6625c8f5, 0x6603dbf165d9e564, 0x64f111af64b607a0, 0x6474d457634b81fa, 0x634974c0629685d2, 0x620d4e8060cb4bf2, 0x5f1eb0da5f15dd66, 0x5f005d5c5e71c4c1, 0x5e2b66895dd8cbb2, 0x5c9220655b5b48ff, 0x5b3fd0155a8536c2, 0x5a04f9bf5901c9b4, 0x58d1c8b958d0861a, 0x58c1110e5834041c, 0x57d3098a57743dd3, 0x5756bacf571bb0c0, 0x5607c3f155c310e4, 0x5538d199547e4d06, 0x532153e852d83860, 0x524ddc78520307af, 0x51e8bf6850c31dfb, 0x50777c914fef1f5b, 0x4fbcffcd4fa27c9c, 0x4f927ab74f68cd38, 0x4f50e2b24e28e60a, 0x4e19f2694de6b7f5, 0x4ddee85a4dc3ea6f, 0x4db27d204bfc9af8, 0x4b36f0994a0875ea], fw [0x8eca9c8c8ea7e347, 0x8e4984a58cc4450f, 0x8ca572248c19e6e9, 0x8bdedcda8a1287b0, 0x89ba3f2a8988d024, 0x890e906088825dd7, 0x868ebac18613430c, 0x860090af8559d00f, 0x82b07e7e828599de, 0x82363eba81e0f838, 0x814bdd3280b62c8a, 0x7f3b77db7f283f09, 0x7ef0a5207d474ba0, 0x7d1531027ca2768f, 0x7c83c3b979e61842, 0x792c1bbc79211f6e, 0x78a8c1587818537a, 0x777f4184776970f5, 0x770710a475ff98d9, 0x75c48eca7581d87a, 0x746cd8b37371a851, 0x731ed4e773001267, 0x72fc1ba271d923fb, 0x709f84d2707ac483, 0x6fa7a5606f969572, 0x6f73dc2d6eb45a0f, 0x6e4fb7246dee212e, 0x6d1d77536c23c9fc, 0x6bb5a8886bb57f33, 0x6acb44c96aa268fb, 0x6a903aba6a541d7e, 0x69e04fe369ae086a], fw [0xba0571cbb9eb3dfe, 0xb99a5293b9948fb2, 0xb922c588b87d10a8, 0xb82905eeb7feb64a, 0xb5458dc4b493fb62, 0xb458f153b2ab55d3, 0xb057c74cb023c335, 0xaf6b5aaaaf14fd70, 0xada19b85acd122b9, 0xab68804fab06080c, 0xa9f54c4aa9429988, 0xa6e6facfa548a60a, 0xa53497c9a4bc9a3e, 0xa326858ea2b4b981, 0xa1d103caa1adc6bc, 0xa1ac58549f36cbd9, 0x9e74edcc9e5c4623, 0x9e3f76599df83ea5, 0x9ce087289c7d3e49, 0x9c2974609a9c6cc5, 0x9a8e7dd799e864fa, 0x9919994b98f4fed4, 0x98943b6497fe25d0, 0x96d670fd96d07a9a, 0x96950cb696898435, 0x95fa037395eff38f, 0x95ae04c795a4eca3, 0x9577332c9482bee5, 0x9384151c930e369c, 0x92891490925a645c, 0x91e513459002fc2f, 0x8fc7f0d98edeaacd], fw [0xd81ab477d6da2599, 0xd6c09029d6942fe4, 0xd656b092d5e413bc, 0xd598d4d4d58bd62e, 0xd3f9f7f3d388d95b, 0xd386f89cd300b6cb, 0xd2e7d3eed2ce711d, 0xd22fea2ed1ed73ee, 0xd0cac314d05ab52b, 0xd00af9e8cffe8aef, 0xcf3d2292cecca13f, 0xceafb8aacea7aab9, 0xcea5eb13cd1fee76, 0xcd0919accc8b5e25, 0xcc764b7ac9263949, 0xc797bf2ac72ee692, 0xc70c2d4dc6cb7226, 0xc6c1c289c6987051, 0xc6746f01c5f3152b, 0xc574e97ec5665feb, 0xc48cdc82c3c5f741, 0xc3a664b7c3984d2f, 0xc3398314c1e9d29c, 0xc16564a8c127b6e5, 0xc079e1d4bfe970e3, 0xbfc5ba33bf4a8f13, 0xbf3aff3fbe0f9a16, 0xbddfa9e3bdbe1a15, 0xbd5cc280bd53fcf6, 0xbd3f24fdbc299785, 0xbc0128f9bbd7f464, 0xbbbb4a85ba514a85], fw [0xfa7704c2fa544b7d, 0xfa298c05fa19416e, 0xf9a26b70f944a974, 0xf869ca6ff7a7ad65, 0xf7602f67f5669de8, 0xf4aea56ef47523f5, 0xf312ae1cf30679c7, 0xf2b191b2f2adf1af, 0xf243c6abf1f9d4e1, 0xf1de5e73f1d3ebdc, 0xf1063845f0dd14b5, 0xf0c70753f08d4ff4, 0xeea768f9ee8e4c42, 0xee57bbccede9cdeb, 0xebaa5294eb1f2984, 0xeafb9a36eace72e4, 0xe9eeb5ade9d141e6, 0xe995eb1fe8a4f28c, 0xe83725cae7cf1753, 0xe6344342e5e82ca0, 0xe5d1157fe4e6ef4f, 0xe40f3df5e4066844, 0xe38aff6fe37314e9, 0xe2883160e26d8a2e, 0xe0fecd44e078ff86, 0xdfead574dfde36da, 0xdf0480d1defca2ab, 0xded9e966dd98e1cf, 0xdca8b2dfdc9ac343, 0xdbdbf0b3dba32551, 0xda10a25ad975658a, 0xd8dae9e5d83d6dbc], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff1edc8eff0e445d, 0xfe8300e3fe506179, 0xfe3d60c3fde96563, 0xfdb47656fd98ee27, 0xfc740c6cfbbccbf6, 0xfba81d0afade0eda]]
def HTl8 : List ℕ := [fw [0xc4c293dbc4b70b5a, 0xc13bbdc1be308354, 0xbdf577feb0de05a3, 0xab74d2c5a6d6487d, 0xa53497c99ce1e134, 0x9c7d3e4994860592, 0x943163168d2de481, 0x8988d024896d573a, 0x860090af84354b16, 0x82b07e7e8105bf85, 0x80308ed48016468d, 0x7ef0a5207dc001dc, 0x7be0044577f2edc7, 0x731ed4e772fc1ba2, 0x69ae086a6605c8b7, 0x646dbe94641d1cac, 0x5f397f475db37c10, 0x5b5b48ff5977d607, 0x58c1110e55ec0a94, 0x518d0f534d1fd509, 0x4a9234594829b048, 0x44b0d87142f79c6f, 0x42ecc9343f0e8729, 0x3a6421a338363583, 0x37fb8c8a2d3bcb87, 0x2c7de8a32c6ae7ed, 0x29d5a43428a48bec, 0x27cff29a1f33bf6f, 0x1cbbd36c1b9793b5, 0x10e1000410a5f5f5, 0xd3207fb09d0ac7b, 0x4c1b70e005d7158], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfd6aa9b7fcd531de, 0xf5c5464ff5669de8, 0xf3a270a3f1f37e66, 0xeea768f9ec3d213b, 0xe6aa97cde37314e9, 0xdd98e1cfcffe8aef, 0xc6c1c289c62bacf5]]
def NB : ℕ → ℕ
  | 3 => 1
  | 4 => 1
  | 5 => 4
  | 6 => 8
  | 7 => 8
  | 8 => 2
  | _ => 0
def HB : ℕ → ℕ
  | 3 => 0xdf5eb0e
  | 4 => 0x21cfcac
  | 5 => fw [0xfa878b1ea755d549, 0x4d81cfd1021cfcac]
  | 6 => fw [0xe271b680c271392c, 0xa38c6c0b7df60a63, 0x5a667497390de493, 0x1c707fea0189591d]
  | 7 => fw [0xfade0edad83d6dbc, 0xba514a858edeaacd, 0x69ae086a4a0875ea, 0x222a66d2002e98b9]
  | 8 => 0xc62bacf5005d7158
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
def PTl3 : List ℕ := [fw [0x143, 0x3000042030014320]]
def PTl4 : List ℕ := [fw [0x146, 0x2001b3430029242, 0x6b330000822400, 0x7f2040073204006c, 0x3400012340009e32, 0x5241004b3420, 0x1a313000c304004, 0x6342004b30200001, 0x7e2040068204, 0xa2232001410000, 0x1233000213200014, 0x102000f342000010, 0x1007723200092240, 0x1020000713000, 0x612001630100147, 0x100202410054342, 0x24310000f30200, 0x5924200141030056, 0x2420012320009e33, 0x45324000f3120, 0x1030014000008, 0x8341001410100243, 0x4000007100000000]]
def PTl5 : List ℕ := [fw [0x1aa100000120301, 0xa23300107242008b, 0x21300a374300b735, 0x200c034000003010, 0xa31000103251007, 0x35200e335401dc3, 0x52006833100cb330, 0x6432500cb35000, 0x8920500da354003a, 0x2520038251005535, 0x5231500a31040, 0x3622500a9205001, 0x3252000230400192, 0x520018251007b302, 0xa374200dc25200, 0x4530500b83540110, 0x2030096215013a74, 0xd725200273410, 0xa8354005e21300a, 0x3343009535100a36, 0x3100bb24200b9252, 0x60350000531500, 0x90354005035000a7, 0x24100a6242012235, 0x3622401b03510, 0xad3520126302004, 0x352013633100403, 0x200932520091241], fw [0xc1350017135000, 0x3c301001d20100a3, 0x101007b342009110, 0x10635000553300, 0xe835001b125100f, 0xd104006c350006e3, 0x31001130100a0205, 0x7735000b635200, 0xec25200eb2510091, 0x6020007221001435, 0x13535000513310, 0x4e3500070342013, 0x3330007a35000603, 0x4200a12500154352, 0x7232300e833000, 0xb430200f17010061, 0x3300007350003935, 0x11935000273310, 0x583510061323003, 0x120400fd101013a1, 0x109350009e351, 0x4321300cb34000, 0x68351002035200f6, 0x2050091103004635, 0x100a8350010b3540, 0x7b2510130204010, 0x6325002f20500ef3, 0x200e83400094305], fw [0x77242005035400, 0x21215011c3210005, 0x3120017214005034, 0x4335400662520, 0x5352003e354007, 0x302002225200582, 0x4200353250034354, 0xa3730005524200, 0x31352010433101ab, 0x20300fa302002435, 0x4004824100f83410, 0xf634200a3732003, 0x9242002b35200393, 0x3000063540001354, 0xa3b4300a364100, 0xfd10300152510014, 0x2420113205001125, 0x2016e20300082510, 0x1aaa140000252004, 0x30500e032000ef3, 0x5001dd101006a330, 0x1d231006132000, 0xa3103011a701008b, 0x35200f170400aa35, 0xaa33201403400, 0xf1b200060302007, 0xa35200a374000b43, 0x42011a10300c0350], fw [0xdb33100362, 0x1500673500126342]]
def PTl6 : List ℕ := [fw [0x19f360000410000, 0x4f362007c3650123, 0x1010018352005660, 0x20018302006f2610, 0x7b365001b261016, 0x9204013175100592, 0x1500dc3500120331, 0x51360010860200, 0x75354007236100e6, 0x3310071365012536, 0x10008351006a7400, 0x1203410024361011, 0x4320000d301006f3, 0x5201131020089252, 0x108751011d35000, 0xdf33200fd3500140, 0x3600108100006c35, 0x4001f643010d3420, 0x22305009c30600f, 0xb350006935400343, 0x6200653650062362, 0x61365005e32600, 0x5c362016d7500039, 0x10500db610001f10, 0x4009e36000313520, 0x141204007825200b, 0xa7500058352015a3, 0x5200040000054362], fw [0xad350014f10100, 0xbb365001a316006a, 0x6430029261009220, 0x600ba64100403500, 0x14933100b236500a, 0xb360019f35000872, 0x6007c3500085205, 0x1b9360006a10400, 0x56000003965100aa, 0x365009da5100a835, 0x4006a72000b23500, 0x1371020078361005, 0x66410125331001f1, 0x200192610018261, 0x16b230007b20400, 0x55360013e35000a1, 0x365012b350008b26, 0x10134342003c2600, 0x14f7510166602013, 0x1101003c20500561, 0x4006a1050001221, 0x12e321001f65100, 0x27301008e354008d, 0x325008c354000d35, 0x10065350007ab100, 0x84365012c750011, 0x1360000410200323, 0x50001d3500126751], fw [0xf4362001932300, 0x67362016d6410040, 0x360006a1020056b0, 0x5000410101a93300, 0xd220400ee35400c, 0x3360007830600b53, 0x62000035000e9354, 0xa31200ba10501, 0x9f33000b23600176, 0x752006a651001f75, 0x4002e26101661000, 0x561030176650001, 0x7361000420300d43, 0x61009db2100cbb50, 0x8636100dd32600, 0xdc36200a93500145, 0x34100ba740016d10, 0x94204007a0000, 0xd2365006ab20019, 0x936000f7362007a6, 0x540056305012c100, 0x7aa20008e34200, 0xc9365008d36200a0, 0x205007aa40008730, 0x300ed36100c13650, 0x1f60100bd326007, 0xa10500ba100007b2, 0x1301523310039102], fw [0x9331012d36501, 0x13205011f330011f, 0x360010d205000d34, 0x1004333200093410, 0x6a754003965300f, 0x53610128316004f3, 0x12009d251001f103, 0x97261016d75401, 0x13a05009d1040097, 0x3020039101009423, 0x7f260010f3600, 0x443230004104009, 0x4205012610000901, 0x30091351001f653, 0x9d65300c220500, 0x31362005670500cb, 0xb300003341001130, 0x1006626101667500, 0x1f101010536500d, 0xa362007936100906, 0x520018342007b214, 0x9835100a021300, 0xb6305007a1030069, 0x2610176b2000fc35, 0x4004b261006f3620, 0x8331001f75000f, 0x8365001221200397, 0x540155602006c261], fw [0x9d7200137b5000, 0x9b312012674001c9, 0x260006a32000cb75, 0x112350012c1010, 0x6a103002d26100e, 0x836300e826100f72, 0x5005610500dd350, 0x13035000fb36000, 0x7a102015e3160039, 0x752008732300df25, 0xde36100561010, 0x6a6530113615012, 0xc105002430100047, 0x4200763600151326, 0x1f702010136000, 0x29352006a1010134, 0x302012634000ce26, 0x1011310100483610, 0x8e352001f752004, 0x4330005736001292, 0x5005d3600084340, 0xcb103002035100, 0x4b5400046510004, 0x603013836000b826, 0x1005233000561020, 0x49221003910300b, 0x3620155604000d3, 0x31001f1000006361], fw [0x83261001c35001, 0x3536000a610300ba, 0x6520121262009d75, 0x2007ab5000f72600, 0x9361011e362007, 0xa101009d10100b43, 0x2100db6500074331, 0x73331016434000, 0x90751011360500c5, 0x3300165360006a75, 0x200901040126b400, 0xa6653010c240015, 0xb361008336000db7, 0x5400113500027361, 0x9d651006831200, 0x2d30200a333100a6, 0x10100d236200fa32, 0x10154360009a3420, 0x27302004c350003, 0x7205009d10300983, 0x310090a4000a9360, 0x38350001420100, 0x90654007a10400df, 0x230007ab30000b20, 0x200523620126b500, 0x23050090102003, 0x1210012c754011f3, 0x5000853420155612], fw [0x1136100d035000, 0xbf33100193310098, 0x34100db75101a936, 0x2001636100153540, 0x1436500bf34100a, 0xf3610151360000e3, 0x610054360006a730, 0xc354000b36500, 0x5365000f306019b, 0x340000435400ed26, 0xa610000033650, 0x136500e433000b, 0xa10400a036200046, 0x41003521000db653, 0x12c740009f32000, 0x9d10201c43160176, 0x6010054320010875, 0x9734200907530, 0xba10200db10200a, 0x33610166641014f7, 0x5000913310090101, 0x11f34000b033000, 0x6a100012c1030184, 0x3610186330008833, 0x100b736000913410, 0x17c101010626000c, 0xb100001336001661, 0x400e02040056753], fw [0x60, 0x3500056652016d74, 0x2f214001e3610, 0x56100004d365007, 0x6362001b362006a7, 0x5000193630004754, 0x1f10500cc33001, 0x3d20400ea3510155, 0x1000047365019f34, 0x6524101973500, 0x11351003975000c, 0x5320019935000453, 0x620004a03000a362, 0x40365002d36200, 0x5624101267410054, 0x2510137b2000cbb2, 0x3a35400db1010, 0xc3302003736200d, 0x8362003636500343, 0x2500313650012216, 0x2f365002e35400, 0x4105002d201002c, 0x365002a365016610, 0x300cf351004a3610, 0x2536100cb102003, 0x910000a334100402, 0x4200c63320004752]]
def PTl7 : List ℕ := [fw [0x1101002560100, 0x61000005714004a, 0xb50000b340000435, 0x3935000213700, 0x296600017376004, 0x3300006000002c2, 0x600044a41000f205, 0x41102001c24200, 0x16365002c270003b, 0x3600039370000664, 0x3000a37100153650, 0x143760035b50001, 0x33620025b5000273, 0x600371040006104, 0x1b350000500000, 0x4000004d2500018, 0x2510008372000565, 0x4000464300113620, 0x24b500037102004, 0xc3700005b01000f3, 0x760004b200035105, 0x17207004210000, 0x1b750001c240002f, 0x7600005105001b76, 0x410400061050, 0x61060001000003, 0x53400035103004c3, 0x600001643002c250], fw [0x1de31004310400, 0xe103000b271002c, 0x372001d1050004b5, 0x44760001de500, 0x1df020043102001, 0xb105001b10600072, 0x70004d2700001705, 0x28251000410000, 0x7371002f100000e, 0x714001d601002624, 0x2001b752002a3600, 0x223620043662000, 0x6101003d206002a3, 0x7000437600038260, 0x21362004037000, 0x561300421040006, 0xa31001e370004110, 0x50028205001df420, 0x443600017206004, 0x2604001e37100066, 0x62001df04000e000, 0x5103000410200, 0x41104003f350001c, 0x3650023b05000e65, 0x4001a376004b2700, 0xe7160042102000, 0x566200046610005a, 0x61000e1050044703], fw [0x1b740002510400, 0x4937000241040041, 0x6020004320001df4, 0x3002364300056140, 0x43b050005102000, 0x4101002b20500016, 0x3004ab20002d602, 0x13372003237000, 0x382500023104001d, 0xe410034270002fa6, 0x1004d24000241060, 0x5301002db61004, 0x7104000475000113, 0x6000011020006764, 0x9250002827000, 0x1d64300182700010, 0x3710004765001de5, 0x40004740001b6430, 0x182050023106001, 0xdf410039360001df, 0x54002a362001d104, 0x22260003823000, 0x40340003f3400028, 0x362004a650004410, 0x5001b10400057650, 0x67500004764000, 0x1602001d50100193, 0x7001b1000005703], fw [0x25102002410200, 0x16260003f330001c, 0x2700001b65000166, 0x20041100001df030, 0x3100005100004, 0x8370003636000256, 0x61002f0000016361, 0x10302004773000, 0x1d5000015361000e, 0x1020006103004d20, 0x3002d65400290000, 0x1de42001df50002, 0x3662000410500113, 0x7000057600035b40, 0x1df21002975400, 0xe6020042602001d, 0x1020005104000410, 0x30006663001b1020, 0x2c2030025000001, 0xbb20002400000393, 0x720001105004d260, 0x6102002564300, 0x24643001de53001d, 0x6510024a10003827, 0x2476500273050, 0x1b6610005664002, 0x4a30000466300033, 0x7000011030008302], fw [0x35b60003764000, 0x170400257650020, 0x3700005b61003510, 0x2001de04001d6530, 0x5761000e612001, 0xb663002576400237, 0x65001d1010006602, 0x4a660001b10100, 0x4410000412040037, 0x6500025b20002376, 0x4000a27000311010, 0x2f2610004720000, 0x4752002d3610041a, 0x4002f103002a372, 0x26270002d10300, 0x16250003f3700028, 0x3720009270002c20, 0x400291020006a410, 0x2a350000e106002, 0xf662001d75400056, 0x1200463600001751, 0x1de21001d40300, 0x1b76400067120035, 0xb20002d662004936, 0x635000222700, 0x5712000b370000, 0xe1040029661001df, 0x52002d6140025660], fw [0x24103000473000, 0x2d1020001365004c, 0x3500024b20004a60, 0x1002310500016520, 0x1d1000046370002, 0x91010040360002f7, 0x4000003650006760, 0x231000044b4000, 0x1b3200030302001d, 0xf310023103003574, 0x1de4300403500, 0x443500025663001, 0x6270002f764002d7, 0x61001d5040025101, 0x241010024b6000, 0x370001b720001b, 0xb500038240000561, 0x5002976400333600, 0x2d613001d750002, 0x36630041614001b7, 0x30000e6040015350, 0x1d103002d76500, 0x43b040006765003b, 0x370001de52001b10, 0x3002310200153600, 0x203600004760004, 0x1101002376000133, 0x60001a350001de02], fw [0x5101000510600, 0x110400041060009, 0x3650037101001de0, 0x30047760002a3300, 0x311040002370004, 0x4b50000a26000333, 0x70002a3400001100, 0x3d270003510000, 0x2f104000e7060005, 0x7130048360000560, 0x2002727100311020, 0x73610001106002, 0x4b400037764000b2, 0x41002d7600029104, 0x1de01003637000, 0x3f3600023a410037, 0x660002d104004160, 0x40044b6000236020, 0x17610029103002, 0x3712000726000316, 0x6200273700037763, 0x15370004475000, 0x2f66100046510003, 0x3260025105002410, 0x5003110000256500, 0x2d6640001706000, 0x2321002f1020029a, 0x3000296630025103], fw [0x37, 0x6620005361001df0, 0x1000d365000c3760, 0x1765002f750000, 0xe100000e66200067, 0x51000b365002d100]]
def PTl8 : List ℕ := [fw [0xe10000040200, 0xf500000f610000, 0xe4200004040000e3, 0x10000f1000001010, 0xe620000660000, 0xf320000e520000e, 0x3000000000000f64, 0x6320000e6300, 0x7540000f300000, 0xf630000e40000010, 0x30000f4200005000, 0xe200000105000, 0x10600007510000f, 0x400000f430000e51, 0xf310000e6400, 0x3540000f210000, 0x6400000e600000e6, 0x50000f520000f600, 0x5010000e21000, 0x4060000f4100004, 0x50000e430000f54, 0xf62000076500, 0x40100005060000, 0x5020000505000040, 0xf5100005040, 0x7410000b54000, 0x6500000f530000e, 0x5400007610000403], fw [0xf200000e320000, 0x50300001040000e5, 0x30000e4100001020, 0xe610000f65000, 0x662000010000007, 0x6400007630000e50]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 3 => PTl3.getD b 0
  | 4 => PTl4.getD b 0
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | 7 => PTl7.getD b 0
  | 8 => PTl8.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 4087 (Sgen 4087 9 xsT PT) NN (idxGen NB HB HT) id poolT s
theorem z_0 : span (Z 0) 0 0 = true := rfl
theorem z_1 : span (Z 1) 0 0 = true := rfl
theorem z_2 : span (Z 2) 0 0 = true := rfl
set_option maxRecDepth 1000000 in
theorem h_3_0_3 : span (Z 3) 3 0 = true := by decide +kernel
theorem z_3 : span (Z 3) 3 0 = true := h_3_0_3
set_option maxRecDepth 1000000 in
theorem h_4_0_12 : span (Z 4) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_12_12 : span (Z 4) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_24_12 : span (Z 4) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_36_12 : span (Z 4) 12 36 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_48_3 : span (Z 4) 3 48 = true := by decide +kernel
theorem j_4_0_24 : span (Z 4) 24 0 = true := @span_join (Z 4) 12 0 12 h_4_0_12 h_4_12_12
theorem j_4_24_24 : span (Z 4) 24 24 = true := @span_join (Z 4) 12 24 12 h_4_24_12 h_4_36_12
theorem j_4_0_48 : span (Z 4) 48 0 = true := @span_join (Z 4) 24 0 24 j_4_0_24 j_4_24_24
theorem j_4_0_51 : span (Z 4) 51 0 = true := @span_join (Z 4) 48 0 3 j_4_0_48 h_4_48_3
theorem z_4 : span (Z 4) 51 0 = true := j_4_0_51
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
theorem h_5_192_4 : span (Z 5) 4 192 = true := by decide +kernel
theorem j_5_0_24 : span (Z 5) 24 0 = true := @span_join (Z 5) 12 0 12 h_5_0_12 h_5_12_12
theorem j_5_24_24 : span (Z 5) 24 24 = true := @span_join (Z 5) 12 24 12 h_5_24_12 h_5_36_12
theorem j_5_48_24 : span (Z 5) 24 48 = true := @span_join (Z 5) 12 48 12 h_5_48_12 h_5_60_12
theorem j_5_72_24 : span (Z 5) 24 72 = true := @span_join (Z 5) 12 72 12 h_5_72_12 h_5_84_12
theorem j_5_96_24 : span (Z 5) 24 96 = true := @span_join (Z 5) 12 96 12 h_5_96_12 h_5_108_12
theorem j_5_120_24 : span (Z 5) 24 120 = true := @span_join (Z 5) 12 120 12 h_5_120_12 h_5_132_12
theorem j_5_144_24 : span (Z 5) 24 144 = true := @span_join (Z 5) 12 144 12 h_5_144_12 h_5_156_12
theorem j_5_168_24 : span (Z 5) 24 168 = true := @span_join (Z 5) 12 168 12 h_5_168_12 h_5_180_12
theorem j_5_0_48 : span (Z 5) 48 0 = true := @span_join (Z 5) 24 0 24 j_5_0_24 j_5_24_24
theorem j_5_48_48 : span (Z 5) 48 48 = true := @span_join (Z 5) 24 48 24 j_5_48_24 j_5_72_24
theorem j_5_96_48 : span (Z 5) 48 96 = true := @span_join (Z 5) 24 96 24 j_5_96_24 j_5_120_24
theorem j_5_144_48 : span (Z 5) 48 144 = true := @span_join (Z 5) 24 144 24 j_5_144_24 j_5_168_24
theorem j_5_0_96 : span (Z 5) 96 0 = true := @span_join (Z 5) 48 0 48 j_5_0_48 j_5_48_48
theorem j_5_96_96 : span (Z 5) 96 96 = true := @span_join (Z 5) 48 96 48 j_5_96_48 j_5_144_48
theorem j_5_0_192 : span (Z 5) 192 0 = true := @span_join (Z 5) 96 0 96 j_5_0_96 j_5_96_96
theorem j_5_0_196 : span (Z 5) 196 0 = true := @span_join (Z 5) 192 0 4 j_5_0_192 h_5_192_4
theorem z_5 : span (Z 5) 196 0 = true := j_5_0_196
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
theorem h_6_504_4 : span (Z 6) 4 504 = true := by decide +kernel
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
theorem j_6_480_28 : span (Z 6) 28 480 = true := @span_join (Z 6) 24 480 4 j_6_480_24 h_6_504_4
theorem j_6_0_96 : span (Z 6) 96 0 = true := @span_join (Z 6) 48 0 48 j_6_0_48 j_6_48_48
theorem j_6_96_96 : span (Z 6) 96 96 = true := @span_join (Z 6) 48 96 48 j_6_96_48 j_6_144_48
theorem j_6_192_96 : span (Z 6) 96 192 = true := @span_join (Z 6) 48 192 48 j_6_192_48 j_6_240_48
theorem j_6_288_96 : span (Z 6) 96 288 = true := @span_join (Z 6) 48 288 48 j_6_288_48 j_6_336_48
theorem j_6_384_96 : span (Z 6) 96 384 = true := @span_join (Z 6) 48 384 48 j_6_384_48 j_6_432_48
theorem j_6_0_192 : span (Z 6) 192 0 = true := @span_join (Z 6) 96 0 96 j_6_0_96 j_6_96_96
theorem j_6_192_192 : span (Z 6) 192 192 = true := @span_join (Z 6) 96 192 96 j_6_192_96 j_6_288_96
theorem j_6_384_124 : span (Z 6) 124 384 = true := @span_join (Z 6) 96 384 28 j_6_384_96 j_6_480_28
theorem j_6_0_384 : span (Z 6) 384 0 = true := @span_join (Z 6) 192 0 192 j_6_0_192 j_6_192_192
theorem j_6_0_508 : span (Z 6) 508 0 = true := @span_join (Z 6) 384 0 124 j_6_0_384 j_6_384_124
theorem z_6 : span (Z 6) 508 0 = true := j_6_0_508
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
theorem h_7_456_4 : span (Z 7) 4 456 = true := by decide +kernel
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
theorem j_7_432_28 : span (Z 7) 28 432 = true := @span_join (Z 7) 24 432 4 j_7_432_24 h_7_456_4
theorem j_7_0_96 : span (Z 7) 96 0 = true := @span_join (Z 7) 48 0 48 j_7_0_48 j_7_48_48
theorem j_7_96_96 : span (Z 7) 96 96 = true := @span_join (Z 7) 48 96 48 j_7_96_48 j_7_144_48
theorem j_7_192_96 : span (Z 7) 96 192 = true := @span_join (Z 7) 48 192 48 j_7_192_48 j_7_240_48
theorem j_7_288_96 : span (Z 7) 96 288 = true := @span_join (Z 7) 48 288 48 j_7_288_48 j_7_336_48
theorem j_7_384_76 : span (Z 7) 76 384 = true := @span_join (Z 7) 48 384 28 j_7_384_48 j_7_432_28
theorem j_7_0_192 : span (Z 7) 192 0 = true := @span_join (Z 7) 96 0 96 j_7_0_96 j_7_96_96
theorem j_7_192_192 : span (Z 7) 192 192 = true := @span_join (Z 7) 96 192 96 j_7_192_96 j_7_288_96
theorem j_7_0_384 : span (Z 7) 384 0 = true := @span_join (Z 7) 192 0 192 j_7_0_192 j_7_192_192
theorem j_7_0_460 : span (Z 7) 460 0 = true := @span_join (Z 7) 384 0 76 j_7_0_384 j_7_384_76
theorem z_7 : span (Z 7) 460 0 = true := j_7_0_460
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
theorem h_8_72_6 : span (Z 8) 6 72 = true := by decide +kernel
theorem j_8_0_24 : span (Z 8) 24 0 = true := @span_join (Z 8) 12 0 12 h_8_0_12 h_8_12_12
theorem j_8_24_24 : span (Z 8) 24 24 = true := @span_join (Z 8) 12 24 12 h_8_24_12 h_8_36_12
theorem j_8_48_24 : span (Z 8) 24 48 = true := @span_join (Z 8) 12 48 12 h_8_48_12 h_8_60_12
theorem j_8_0_48 : span (Z 8) 48 0 = true := @span_join (Z 8) 24 0 24 j_8_0_24 j_8_24_24
theorem j_8_48_30 : span (Z 8) 30 48 = true := @span_join (Z 8) 24 48 6 j_8_48_24 h_8_72_6
theorem j_8_0_78 : span (Z 8) 78 0 = true := @span_join (Z 8) 48 0 30 j_8_0_48 j_8_48_30
theorem z_8 : span (Z 8) 78 0 = true := j_8_0_78
set_option maxRecDepth 1000000 in
theorem h_9_0_1 : span (Z 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z 9) 1 0 = true := h_9_0_1

set_option maxRecDepth 1000000 in
theorem lower : ∀ t : ℕ, HasCircuitSize 7 fT t → 10 ≤ t := by
  refine prove_base 7 4087 9 fT rowsT xsT poolT NN NB HB HT PT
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

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [15]⟩], 16⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_94610__k10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_94610__k10 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (28355565816056238198701127438016255863 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (28355565816056238198701127438016255863 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_94610__k10.upper, PEqualNP.Outside.V_meta_94610__k10.lower⟩
