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
namespace PEqualNP.Outside.V_meta_94442__k10
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0x357035f1357135f) 64) 0x357135f1357135f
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
def rowsT : List ℕ := [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 67, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 99, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 67, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 99, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 67, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 99, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 67, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 99, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 67, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 99, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 67, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 99, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 67, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 99, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 67, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 99, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 67, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 99, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 67, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 99, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 67, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 99, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 67, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 99, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 67, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 99, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 67, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 99, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 67, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 99, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 67, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 99, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 67, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 99, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 67, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 99, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 67, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 99, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 67, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 99, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 67, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 99, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 67, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 99, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 67, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 99, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 67, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 99, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 67, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 99, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 67, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 99, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 67, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 99, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 67, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 99, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 67, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 99, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 67, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 99, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 67, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 99, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 67, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 99, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 67, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 99, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 67, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 99, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 67, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 99, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 67, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 99, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 67, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 99, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 67, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 99, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 67, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 99, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 67, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 99, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 67, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 99, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 67, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 99, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 67, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 99, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 67, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 99, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 67, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 99, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 67, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 99, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 67, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 99, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 67, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 99, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 67, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 99, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 67, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 99, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 67, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 99, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 67, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 99, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 67, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 99, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 67, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 99, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 67, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 99, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 67, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 99, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 67, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 99, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 67, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 99, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 67, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 99, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 67, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 99, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 67, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 99, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 67, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 99, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 67, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 99, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0x21452122a1229091, 0x50a2909150914848, 0xa8514848a848a424, 0x5428a42454245212, 0x2a1452122a122909, 0x150a290915091484, 0x8a8514848a848a42, 0x45428a4245424521, 0x22a1452122a12290, 0x9150a29091509148, 0x48a8514848a848a4, 0x245428a424542452, 0x122a1452122a1229, 0x9150a2909150914, 0x848a8514848a848a, 0x4245428a42454245, 0x2122a1452122a122, 0x909150a290915091, 0x4848a8514848a848, 0xa4245428a4245424, 0x52122a1452122a12, 0x2909150a29091509, 0x14848a8514848a84, 0x8a4245428a424542, 0x452122a1452122a1, 0x22909150a2909150, 0x914848a8514848a8, 0x48a4245428a42454, 0x2452122a1452122a, 0x122909150a290915, 0x914848a8514848a, 0x848a4245428a4245, 0x42452122a1452122, 0xa122909150a29091, 0x50914848a8514848, 0xa848a4245428a424, 0x542452122a145212, 0x2a122909150a2909, 0x150914848a851484, 0x8a848a4245428a42, 0x4542452122a14521, 0x22a122909150a290, 0x9150914848a85148, 0x48a848a4245428a4, 0x24542452122a1452, 0x122a122909150a29, 0x9150914848a8514, 0x848a848a4245428a, 0x424542452122a145, 0x2122a122909150a2, 0x909150914848a851, 0x4848a848a4245428, 0xa424542452122a14, 0x52122a122909150a, 0x2909150914848a85, 0x14848a848a424542, 0x8a424542452122a1, 0x452122a122909150, 0xa2909150914848a8, 0x514848a848a42454, 0x28a424542452122a, 0x1452122a12290915, 0xa2909150914848a, 0x8514848a848a4245, 0x7fffffffffffffff, 0xc000000000000000, 0x1fffffffffffffff, 0xf000000000000000, 0x7ffffffffffffff, 0xfc00000000000000, 0x1ffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffe0000000000000, 0xfffffffffffff, 0xfff8000000000000, 0x3ffffffffffff, 0xfffe000000000000, 0xffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffe00000000000, 0xfffffffffff, 0xffffffffffffffff, 0xfffffc0000000000, 0x1ffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffe000000000, 0xfffffffff, 0xffffffffffffffff, 0xfffffffc00000000, 0x1ffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffc0000000, 0x1fffffff, 0xfffffffff0000000, 0x7ffffff, 0xfffffffffc000000, 0x1ffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffe00000, 0xfffff, 0xffffffffffffffff, 0xfffffffffffc0000, 0x1ffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffc000, 0x1fff, 0xffffffffffffffff, 0xfffffffffffff800, 0x3ff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffc0, 0x1f, 0xffffffffffffffff, 0xfffffffffffffff8, 0x3, 0xffffffffffffffff, 0xffffffffffffffff], fw [0xa160a0b0a0b0505, 0x850b050585058282, 0xc2858282c282c141, 0x6142c141614160a0, 0xb0a160a0b0a0b050, 0x5850b05058505828, 0x2c2858282c282c14, 0x16142c141614160a, 0xb0a160a0b0a0b05, 0x5850b0505850582, 0x82c2858282c282c1, 0x416142c141614160, 0xa0b0a160a0b0a0b0, 0x505850b050585058, 0x282c2858282c282c, 0x1416142c14161416, 0xa0b0a160a0b0a0b, 0x505850b05058505, 0x8282c2858282c282, 0xc1416142c1416141, 0x60a0b0a160a0b0a0, 0xb0505850b0505850, 0x58282c2858282c28, 0x2c1416142c141614, 0x160a0b0a160a0b0a, 0xb0505850b050585, 0x58282c2858282c2, 0x82c1416142c14161, 0x4160a0b0a160a0b0, 0xa0b0505850b05058, 0x5058282c2858282c, 0x282c1416142c1416, 0x14160a0b0a160a0b, 0xa0b0505850b0505, 0x85058282c2858282, 0xc282c1416142c141, 0x614160a0b0a160a0, 0xb0a0b0505850b050, 0x585058282c285828, 0x2c282c1416142c14, 0x1614160a0b0a160a, 0xb0a0b0505850b05, 0x585058282c28582, 0x82c282c1416142c1, 0x41614160a0b0a160, 0xa0b0a0b0505850b0, 0x50585058282c2858, 0x282c282c1416142c, 0x141614160a0b0a16, 0xa0b0a0b0505850b, 0x50585058282c285, 0x8282c282c1416142, 0xc141614160a0b0a1, 0x60a0b0a0b0505850, 0xb050585058282c28, 0x58282c282c141614, 0x2c141614160a0b0a, 0x160a0b0a0b050585, 0xb050585058282c2, 0x858282c282c14161, 0x42c141614160a0b0, 0xa160a0b0a0b05058, 0x50b050585058282c, 0x2858282c282c1416, 0x7fffffffffffffff, 0xffffffffffffffff, 0xe000000000000000, 0x0, 0x7ffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff00000000000000, 0x7fffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfff0000000000000, 0x0, 0x3ffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffff800000000000, 0x3fffffffffff, 0xffffffffffffffff, 0xfffff00000000000, 0x7ffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffff0000000000, 0x7fffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffff000000000, 0x7ffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffff00000000, 0x7fffffff, 0xffffffffffffffff, 0xffffffffe0000000, 0x0, 0x7ffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff000000, 0x7fffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffff00000, 0x7ffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffff0000, 0x7fff, 0xffffffffffffffff, 0xffffffffffffe000, 0xfff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffffe00, 0xff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffe0, 0xf, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffffffe, 0x0], fw [0xc184c4c0c4c2626, 0x60c262606261313, 0x306131303130989, 0x81830989818984c4, 0xc0c184c4c0c4c262, 0x6060c26260626131, 0x3030613130313098, 0x981830989818984c, 0x4c0c184c4c0c4c26, 0x26060c2626062613, 0x1303061313031309, 0x8981830989818984, 0xc4c0c184c4c0c4c2, 0x626060c262606261, 0x3130306131303130, 0x9898183098981898, 0x4c4c0c184c4c0c4c, 0x2626060c26260626, 0x1313030613130313, 0x989818309898189, 0x84c4c0c184c4c0c4, 0xc2626060c2626062, 0x6131303061313031, 0x3098981830989818, 0x984c4c0c184c4c0c, 0x4c2626060c262606, 0x2613130306131303, 0x1309898183098981, 0x8984c4c0c184c4c0, 0xc4c2626060c26260, 0x6261313030613130, 0x3130989818309898, 0x18984c4c0c184c4c, 0xc4c2626060c2626, 0x626131303061313, 0x313098981830989, 0x818984c4c0c184c4, 0xc0c4c2626060c262, 0x6062613130306131, 0x3031309898183098, 0x9818984c4c0c184c, 0x4c0c4c2626060c26, 0x2606261313030613, 0x1303130989818309, 0x89818984c4c0c184, 0xc4c0c4c2626060c2, 0x6260626131303061, 0x3130313098981830, 0x989818984c4c0c18, 0x4c4c0c4c2626060c, 0x2626062613130306, 0x1313031309898183, 0x989818984c4c0c1, 0x84c4c0c4c2626060, 0xc262606261313030, 0x6131303130989818, 0x30989818984c4c0c, 0x184c4c0c4c262606, 0xc26260626131303, 0x613130313098981, 0x830989818984c4c0, 0xc184c4c0c4c26260, 0x60c2626062613130, 0x3061313031309898, 0x7fffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xf800000000000000, 0x0, 0x1ffffffffffffff, 0xffffffffffffffff, 0xff80000000000000, 0x3fffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffc000000000000, 0x0, 0xffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffff80000000000, 0x0, 0x1ffffffffff, 0xffffffffffffffff, 0xffffff8000000000, 0x3fffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffff800000000, 0x0, 0x1ffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffff8000000, 0x0, 0x1ffffff, 0xffffffffffffffff, 0xffffffffff800000, 0x3fffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffff80000, 0x0, 0x1ffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffff000, 0x0, 0x3ff, 0xffffffffffffffff, 0xffffffffffffff00, 0x7f, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffffff0, 0x0, 0x3, 0xffffffffffffffff, 0xffffffffffffffff], fw [0x3060707030703838, 0x1830383818381c1c, 0xc181c1c0c1c0e0e, 0x60c0e0e060e0707, 0x306070703070383, 0x81830383818381c1, 0xc0c181c1c0c1c0e0, 0xe060c0e0e060e070, 0x7030607070307038, 0x381830383818381c, 0x1c0c181c1c0c1c0e, 0xe060c0e0e060e07, 0x703060707030703, 0x8381830383818381, 0xc1c0c181c1c0c1c0, 0xe0e060c0e0e060e0, 0x7070306070703070, 0x3838183038381838, 0x1c1c0c181c1c0c1c, 0xe0e060c0e0e060e, 0x707030607070307, 0x383818303838183, 0x81c1c0c181c1c0c1, 0xc0e0e060c0e0e060, 0xe070703060707030, 0x7038381830383818, 0x381c1c0c181c1c0c, 0x1c0e0e060c0e0e06, 0xe07070306070703, 0x703838183038381, 0x8381c1c0c181c1c0, 0xc1c0e0e060c0e0e0, 0x60e0707030607070, 0x3070383818303838, 0x18381c1c0c181c1c, 0xc1c0e0e060c0e0e, 0x60e070703060707, 0x307038381830383, 0x818381c1c0c181c1, 0xc0c1c0e0e060c0e0, 0xe060e07070306070, 0x7030703838183038, 0x3818381c1c0c181c, 0x1c0c1c0e0e060c0e, 0xe060e0707030607, 0x703070383818303, 0x83818381c1c0c181, 0xc1c0c1c0e0e060c0, 0xe0e060e070703060, 0x7070307038381830, 0x383818381c1c0c18, 0x1c1c0c1c0e0e060c, 0xe0e060e07070306, 0x707030703838183, 0x383818381c1c0c1, 0x81c1c0c1c0e0e060, 0xc0e0e060e0707030, 0x6070703070383818, 0x30383818381c1c0c, 0x181c1c0c1c0e0e06, 0xc0e0e060e070703, 0x607070307038381, 0x830383818381c1c0, 0xc181c1c0c1c0e0e0, 0x7fffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfe00000000000000, 0x0, 0x0, 0x3fffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffff000000000000, 0x0, 0x3fffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffe0000000000, 0x0, 0x0, 0x3fffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffe00000000, 0x0, 0x7fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffe000000, 0x0, 0x0, 0x3fffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffe0000, 0x0, 0x7fff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffffc00, 0x0, 0x0, 0x7f, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffffffc, 0x0, 0x0], fw [0x3f807f803f803fc0, 0x1fc03fc01fc01fe0, 0xfe01fe00fe00ff0, 0x7f00ff007f007f8, 0x3f807f803f803fc, 0x1fc03fc01fc01fe, 0xfe01fe00fe00ff, 0x7f00ff007f007f, 0x803f807f803f803f, 0xc01fc03fc01fc01f, 0xe00fe01fe00fe00f, 0xf007f00ff007f007, 0xf803f807f803f803, 0xfc01fc03fc01fc01, 0xfe00fe01fe00fe00, 0xff007f00ff007f00, 0x7f803f807f803f80, 0x3fc01fc03fc01fc0, 0x1fe00fe01fe00fe0, 0xff007f00ff007f0, 0x7f803f807f803f8, 0x3fc01fc03fc01fc, 0x1fe00fe01fe00fe, 0xff007f00ff007f, 0x7f803f807f803f, 0x803fc01fc03fc01f, 0xc01fe00fe01fe00f, 0xe00ff007f00ff007, 0xf007f803f807f803, 0xf803fc01fc03fc01, 0xfc01fe00fe01fe00, 0xfe00ff007f00ff00, 0x7f007f803f807f80, 0x3f803fc01fc03fc0, 0x1fc01fe00fe01fe0, 0xfe00ff007f00ff0, 0x7f007f803f807f8, 0x3f803fc01fc03fc, 0x1fc01fe00fe01fe, 0xfe00ff007f00ff, 0x7f007f803f807f, 0x803f803fc01fc03f, 0xc01fc01fe00fe01f, 0xe00fe00ff007f00f, 0xf007f007f803f807, 0xf803f803fc01fc03, 0xfc01fc01fe00fe01, 0xfe00fe00ff007f00, 0xff007f007f803f80, 0x7f803f803fc01fc0, 0x3fc01fc01fe00fe0, 0x1fe00fe00ff007f0, 0xff007f007f803f8, 0x7f803f803fc01fc, 0x3fc01fc01fe00fe, 0x1fe00fe00ff007f, 0xff007f007f803f, 0x807f803f803fc01f, 0xc03fc01fc01fe00f, 0xe01fe00fe00ff007, 0xf00ff007f007f803, 0xf807f803f803fc01, 0xfc03fc01fc01fe00, 0xfe01fe00fe00ff00, 0x7fffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffc0000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x3fffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffc000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x7fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffc00000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x7fff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffff80, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0], fw [0x3fff80003fffc000, 0x1fffc0001fffe000, 0xfffe0000ffff000, 0x7fff00007fff800, 0x3fff80003fffc00, 0x1fffc0001fffe00, 0xfffe0000ffff00, 0x7fff00007fff80, 0x3fff80003fffc0, 0x1fffc0001fffe0, 0xfffe0000ffff0, 0x7fff00007fff8, 0x3fff80003fffc, 0x1fffc0001fffe, 0xfffe0000ffff, 0x7fff00007fff, 0x80003fff80003fff, 0xc0001fffc0001fff, 0xe0000fffe0000fff, 0xf00007fff00007ff, 0xf80003fff80003ff, 0xfc0001fffc0001ff, 0xfe0000fffe0000ff, 0xff00007fff00007f, 0xff80003fff80003f, 0xffc0001fffc0001f, 0xffe0000fffe0000f, 0xfff00007fff00007, 0xfff80003fff80003, 0xfffc0001fffc0001, 0xfffe0000fffe0000, 0xffff00007fff0000, 0x7fff80003fff8000, 0x3fffc0001fffc000, 0x1fffe0000fffe000, 0xffff00007fff000, 0x7fff80003fff800, 0x3fffc0001fffc00, 0x1fffe0000fffe00, 0xffff00007fff00, 0x7fff80003fff80, 0x3fffc0001fffc0, 0x1fffe0000fffe0, 0xffff00007fff0, 0x7fff80003fff8, 0x3fffc0001fffc, 0x1fffe0000fffe, 0xffff00007fff, 0x7fff80003fff, 0x80003fffc0001fff, 0xc0001fffe0000fff, 0xe0000ffff00007ff, 0xf00007fff80003ff, 0xf80003fffc0001ff, 0xfc0001fffe0000ff, 0xfe0000ffff00007f, 0xff00007fff80003f, 0xff80003fffc0001f, 0xffc0001fffe0000f, 0xffe0000ffff00007, 0xfff00007fff80003, 0xfff80003fffc0001, 0xfffc0001fffe0000, 0xfffe0000ffff0000, 0x7fffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffc00000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x7fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffff8000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0], fw [0x3fffffffc0000000, 0x1fffffffe0000000, 0xffffffff0000000, 0x7fffffff8000000, 0x3fffffffc000000, 0x1fffffffe000000, 0xffffffff000000, 0x7fffffff800000, 0x3fffffffc00000, 0x1fffffffe00000, 0xffffffff00000, 0x7fffffff80000, 0x3fffffffc0000, 0x1fffffffe0000, 0xffffffff0000, 0x7fffffff8000, 0x3fffffffc000, 0x1fffffffe000, 0xffffffff000, 0x7fffffff800, 0x3fffffffc00, 0x1fffffffe00, 0xffffffff00, 0x7fffffff80, 0x3fffffffc0, 0x1fffffffe0, 0xffffffff0, 0x7fffffff8, 0x3fffffffc, 0x1fffffffe, 0xffffffff, 0x7fffffff, 0x800000003fffffff, 0xc00000001fffffff, 0xe00000000fffffff, 0xf000000007ffffff, 0xf800000003ffffff, 0xfc00000001ffffff, 0xfe00000000ffffff, 0xff000000007fffff, 0xff800000003fffff, 0xffc00000001fffff, 0xffe00000000fffff, 0xfff000000007ffff, 0xfff800000003ffff, 0xfffc00000001ffff, 0xfffe00000000ffff, 0xffff000000007fff, 0xffff800000003fff, 0xffffc00000001fff, 0xffffe00000000fff, 0xfffff000000007ff, 0xfffff800000003ff, 0xfffffc00000001ff, 0xfffffe00000000ff, 0xffffff000000007f, 0xffffff800000003f, 0xffffffc00000001f, 0xffffffe00000000f, 0xfffffff000000007, 0xfffffff800000003, 0xfffffffc00000001, 0xfffffffe00000000, 0xffffffff00000000, 0x7fffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffff80000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]]
def NN : ℕ → ℕ
  | 5 => 22
  | 6 => 117
  | 7 => 289
  | 8 => 74
  | 9 => 1
  | _ => 0
def HTl5 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xe81912e5d2274a93, 0xd1d583bcaf3eb1d0, 0xaae82a03a9b45703, 0x9e3f43bc933ec4f6, 0x88af91fe7a2acdef, 0x5facf54853e46d0f, 0x44e52d4342676773, 0x33b6cc882a3b2325, 0x261f46532526bae9, 0x2162a26e19f233df, 0x12b02005058cf7a6]]
def HTl6 : List ℕ := [fw [0x87e60dbd85b32360, 0x8320c27f81c7622e, 0x7d6db7637a000e93, 0x78e6acd978d09d89, 0x73e57e146f62dbd7, 0x6ec173306c4fb9ee, 0x65df2dda63de12db, 0x5c68f25e58e66235, 0x52e0b90f4f554efd, 0x4d4dd7b04bcc4609, 0x4b4af4e94a2dd212, 0x460f6ba845daf4ea, 0x459bea8344248b44, 0x3ecbb67e3d98c43e, 0x3cef44723c94e56c, 0x3ae5e5c439ab0a93, 0x38c128673718efed, 0x3558537831580f1d, 0x2e5089f828afc3ac, 0x271b42a8249cd9da, 0x23acf1e1235a91a2, 0x222b209821d84781, 0x20991e2d1fec4720, 0x1c93ff391a80e3e4, 0x18ac28a017eafd5f, 0x12b31f031183adf9, 0xe52d8b00db04d38, 0xcd4e10a0ccee94c, 0xc80dc2e0bc0009e, 0xb8f096409fb8db5, 0x842db7706598ba7, 0x255cc9d01265b93], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffff9777b78, 0xf968f2c5f81e1e77, 0xf7a76396e6054186, 0xe600e81be47f5674, 0xe38a4534e230b1ec, 0xde9f2b32d76d80dc, 0xd55dcee7d513f9b9, 0xd4afe1eed3e488af, 0xd05afd1ccd7a9ab9, 0xc791b500c6e12898, 0xc60345b7c5007c81, 0xc30b462fc29a7439, 0xc1458069bfce5313, 0xbe98c889bc987b2f, 0xb80973d8b4ca705e, 0xb442c0d3b3988b52, 0xb09e0dcaae8cf425, 0xadd6a115ad27e47a, 0xab9b3bffaa293084, 0xa9301764a7b4615f, 0xa6818aada5facbee, 0xa4731109a232d554, 0xa040bb649fc1c08a, 0x9a25a64496e32722, 0x921b3ee09068d2ba, 0x8ffcb33c8ba499ef, 0x89fb09658975e394]]
def HTl7 : List ℕ := [fw [0x39df392938aa1b5a, 0x370f921e3617428f, 0x359dab36346489bc, 0x31d5b49c2f2b2362, 0x2ef8c92a2d8705b7, 0x2ad7f1992a5d18c0, 0x28877415283e2a6e, 0x277c424226ce1f19, 0x259eae0f247ce638, 0x246d396523e12077, 0x23ce50eb23b30eab, 0x23512a04222b2098, 0x210738101fa1068d, 0x1f85a6691e719583, 0x1e12d53d1dcd54b4, 0x1d78cc981c1fb617, 0x1c18f1111bfe9000, 0x1bd90ff31bca7af8, 0x1aa99ee91788ed05, 0x177efec115fd6d1a, 0x14f29d8b1207433f, 0x120499461183adf9, 0x112aa6f110641edc, 0xfe93a9b0f39b685, 0xe67a8f40de47bce, 0xd8f85e60cb51e9a, 0xcb50ac40c80dc2e, 0xafe7a6909a2eddb, 0x8737cd106dbe58d, 0x4b20a9a01d2cf4c, 0x18c485c01265b93, 0xd24b8b005cd752], fw [0x76eb1c7d7621d94e, 0x75ec35b471d84e8b, 0x702bf2ff6fc34765, 0x6f46a5ea6e91d2bb, 0x6c63fc656c2922a1, 0x6bc39baa6af2d552, 0x6a26204c6966e44e, 0x68962ed968666d08, 0x68514957683ce9f9, 0x682b4bc264df0116, 0x64ce383f63b6139c, 0x636c2d2b635d6f6f, 0x629e19e260cea206, 0x5f8e07675ca5462b, 0x5c3d74245b9f6e1d, 0x5a2dda4d57c80bf1, 0x576065f3546abfab, 0x543be7e2533a7ca2, 0x52c8dc7452a6f469, 0x52981627527d35c4, 0x521734ce4fe3301d, 0x4db96ef34c89fde9, 0x4c7213354c4258f6, 0x4a8170a848d7d83b, 0x4810eb2147d3cd4e, 0x47a805f645dfabb3, 0x455f8adb443135a4, 0x4301c49a410c51b5, 0x40f532f440b2d672, 0x3f30dc563eac6c0e, 0x3ccac3c23c9b717e, 0x3b6c00743b349787], fw [0xb0a70dbaaf314a65, 0xac0bcce7abffdfc5, 0xabd7ff0dabcf6a95, 0xaba29014aba211a0, 0xab99c08fab359ed6, 0xa8a66b82a83a3f89, 0xa81ebbf7a7af04ab, 0xa78ddca2a70b6a96, 0xa691dd63a4b71993, 0xa0c17d429fa46dd4, 0x9f920c389f773723, 0x9e88799e9e855b55, 0x9d8829e49d0c1288, 0x9ce5c6459b62dfe1, 0x98dcb04b987fd78b, 0x981d03b796a1d9d7, 0x96131440919137f9, 0x9061c6ef8f375141, 0x8d8144108adf17e8, 0x899ec233881d308c, 0x86e2cef785663b38, 0x849e4c038436ca2e, 0x81d3670b8180e513, 0x817fc17980e144da, 0x8077288f80517409, 0x804d68917ea7182f, 0x7e0bbd887db3f1c6, 0x7d77a7257b3e92d5, 0x7aea577e7ab7d236, 0x7a0b363879b42c4e, 0x78d09d8978ccd0f6, 0x77590b8b7731c9b6], fw [0xe21c246be1bcff8d, 0xe13244e6e05076e9, 0xdfb0b33fdf83c803, 0xdf7960f9de83bfd7, 0xdd1b8cb4dcf0b6f3, 0xdc8de4cfdb6f254c, 0xda866045da0cf5ce, 0xd9f3d8ded9a77f0a, 0xd8f07a67d8ab37d1, 0xd802df2bd60cad10, 0xd5f127aad469512a, 0xd08f3f88d08f2bb2, 0xcf1a81f0ce5b6384, 0xccbc3a9dcc4d9dbf, 0xcb30d58ac9a8ec2f, 0xc9228a23c8ec2732, 0xc6f4124ac5d6001a, 0xc5c4a140c57280a3, 0xc52c3576c4b90de0, 0xc4430f99c436f840, 0xc4313254c2db5fcc, 0xc19d5c78c15eb0c9, 0xc0fa8677c073a791, 0xbfa095c0be863538, 0xbdbdf316bd8bf554, 0xbc45a948bb1d153f, 0xbaffafdebac417a1, 0xbaac72b6b9c3feba, 0xb7086d4ab6be21eb, 0xb650f916b606ab84, 0xb521880cb3a565cc, 0xb39d2aaeb160f893], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff462162, 0xfef484d4fe79b948, 0xfcd46063fbf3a5e9, 0xfbc674cdfb512a4d, 0xfad4a303f6dddf55, 0xf64e5882f5a75ca7, 0xf3be0516f2eecfa5, 0xf2cd29c1f276d823, 0xf1d23255f16d3dfe, 0xf14c69b4f1476719, 0xf0a9ed15f0058e31, 0xef4b85e7ec989a2a, 0xeba45dbae9b6a58e, 0xe9afae26e978cefd, 0xe8f7e02be7c86f21, 0xe60c8470e44dfc00, 0xe319a232e24bb671]]
def HTl8 : List ℕ := [fw [0xe49852b2e3df10a1, 0xdb14e372d8971a15, 0xd3431e13d2f2847a, 0xd195eb7acf695132, 0xcc6feef2c9d160c0, 0xc6031e3ec5c4a140, 0xc4430f99b8be41b7, 0xb88ff92ab521880c, 0xaa99b88baa1308a7, 0xa2afe3139f920c38, 0x9b61239c9061c6ef, 0x8c9643b48b7f5083, 0x8b65cac58932d32e, 0x88243f2e8546f482, 0x8436ca2e812cd7a9, 0x7d0e63777a51e55c, 0x60c9f7f760051dc5, 0x5f152d2f55044ba0, 0x50efad914ce01abf, 0x4c89fde947e9177c, 0x4301c49a408fe493, 0x3ba198a63b6c0074, 0x3a72279c36577a42, 0x33b15ffa2daddf2b, 0x2d9535b72ccf40f3, 0x259eae0f256ce7b8, 0x25397ccd23eb5611, 0x1e7195831d98ed3f, 0x1aa99ee911988241, 0x10ba3bb20cb50ac4, 0x8737cd103958342, 0xfcb683005cd752], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff3a52abfbe84675, 0xf8c8779df6828718, 0xf276d823f24818ba, 0xf1476719f032abac, 0xefaafc21e7c86f21]]
def NB : ℕ → ℕ
  | 5 => 1
  | 6 => 2
  | 7 => 5
  | 8 => 2
  | _ => 0
def HB : ℕ → ℕ
  | 5 => 0x58cf7a6
  | 6 => 0x8975e39401265b93
  | 7 => fw [0xe24bb671, 0xb160f8937731c9b6, 0x3b349787005cd752]
  | 8 => 0xe7c86f21005cd752
  | _ => 0
def HT (s b : ℕ) : ℕ :=
  match s with
  | 5 => HTl5.getD b 0
  | 6 => HTl6.getD b 0
  | 7 => HTl7.getD b 0
  | 8 => HTl8.getD b 0
  | _ => 0
def PTl5 : List ℕ := [fw [0x24202004, 0xf204000f21000413, 0x300643030024205, 0x45225004135000, 0x635100462050071, 0x2020003303001f20, 0x5000f21300042040, 0x74304006b204000, 0x3350004b350004a3, 0x130011202006c340]]
def PTl6 : List ℕ := [fw [0x1c206008036000, 0x4d20401182200028, 0x105000e214002d30, 0x3000b20400286510, 0xdb2050078360002, 0x8654002810000163, 0x5000021050038214, 0x2654002810100, 0x8375100672620002, 0x6510038261008b21, 0x50014105006e3500, 0x28650004d203002, 0x8753006d206001e2, 0x40013203000a104, 0x8d362000265000, 0x1c220005e3500002, 0x1040014104008375, 0x2002d360000a1010, 0x1d351001b350003, 0xe262001475400b73, 0x5000027530058216, 0x13362008310100, 0x14101001400000e0, 0x3040003216010121, 0x400b236100002060, 0xac2210014100006, 0x43610014650001e2, 0x600021020002000], fw [0xa604004736200b22, 0x400027520028104, 0x1475200ca20400, 0x32350000a613000a, 0x70200e0360001410, 0x3008c35000021000, 0x89350000a105000, 0xa605006026000053, 0x61000d3620002101, 0x78303000926100, 0x2810300147510058, 0x215008030400bb35, 0xa612000a7140, 0x822600014102000, 0x5240003c30300482, 0x15000a1030009350, 0xa71500d026200, 0xe1350003f2140014, 0x653003c225000210, 0x300fe20600112030, 0xa70300b3203008, 0x3100002c205000a1, 0x8365000db206]]
def PTl7 : List ℕ := [fw [0x4103003920600, 0x4627000046630003, 0x1030029270000366, 0x30040a050019b200, 0x1040019a30001, 0x9760003620300346, 0x30004603000d101, 0xd000003c27000, 0xb27000037520033, 0x7020026370002310, 0x3000735000197620, 0x91010012271000, 0x90000019a4000341, 0x11270000d761, 0x3f260000070200, 0x710200007630007, 0x101001776, 0x3000e27200097510, 0x3a2700008360004, 0x203000776200191, 0x400147630007100, 0xb272000410200, 0x3f20400053600002, 0x3600000206002c60, 0x3000310100030000, 0x171040017703001, 0x4604000010200233, 0x50000db500000000], fw [0x33703002310000, 0x7106000db200017, 0x101000d6640019b1, 0x1466000076610, 0x1e207000db10003, 0x13600029260003c2, 0x6000096530042370, 0x35370002a66000, 0xf370002d3710007, 0x6640003105002c10, 0x4002a66500462050, 0x3e360002a650002, 0x3702002923000001, 0x600036530023b50, 0x100002c60400, 0x2a10300337060009, 0x1060000605000365, 0x4000466000006640, 0x3f2700019101001, 0x9000002b36000283, 0x6000006650017b20, 0x5271000710100, 0x47020007b200011, 0x2600017102000e22, 0x410600083400, 0x362600001207002, 0xa761000310600141, 0x2000b2200016370], fw [0x3b360003361600, 0x3b37000006040007, 0xa400004101003075, 0x1004060300346040, 0x77500000612004, 0x7360000071400147, 0x200031020029250, 0x1d270000770300, 0x1537100046640013, 0x3700000103004126, 0x2834000473700, 0x715002c702000, 0x3664004060400362, 0x7000097500029240, 0x2c761002a10100, 0x2a00000362500021, 0x3700017a21003076, 0x20030665002a7510, 0x231020028330001, 0xa270002036000456, 0x500008370000d106, 0x2b350001526000, 0x4235000456600004, 0xa040041270001527, 0xa0600401000, 0x237620014613000, 0x910500042040007b, 0x50000d6630007a60], fw [0x17103000637000, 0x4761002c6060033, 0x7130044207001966, 0x40007104002b3700, 0x37620047350000, 0x36650014103000da, 0x600004a050041203, 0x3b340001410000, 0x2237000006130017, 0x6640004604003075, 0x410400123700, 0x146610009761000, 0x3104003c25000283, 0x70002d2700017660, 0x34102000da3000, 0x237000331020000, 0x703000d102000a22, 0x10500362040, 0x31370003b330002, 0xe270001c370002d2, 0x6000307600046206, 0x3660000910200, 0x3476200041000004, 0x7620033712001710, 0x7103000da400, 0x37610030101003, 0x31000030000002f2, 0x7000112500009663], fw [0x5261, 0x3751001470300, 0x2835000346060005, 0x3700039204001976, 0x1000076200006060, 0x3a2600023750000, 0x9762003727000431, 0x40a030009665, 0x17762000120100, 0x4236000097600021, 0x3600039270001910, 0x20014762003b3500, 0xd1040015361001, 0x3360002c10000237, 0x300406600009103]]
def PTl8 : List ℕ := [fw [0xf430000e6300, 0x4050000f020000, 0xe020000f320000f5, 0xf010000f520, 0xf300000e54000, 0x76100006650000f, 0x6500005020000103, 0xf540000f5300, 0x50100007600000, 0xe2100001010000f2, 0x10000e3100004020, 0xe600000e32000, 0x50600006630000e, 0x500000e010000e62, 0xe640000f6400, 0x5040000e510000, 0x4060000403000010, 0x5000040400006520, 0xe610000500000, 0x653000040000005, 0x50000f310000f41, 0xe420000e5200, 0x1060000f610000, 0xe530000e65000010, 0x20000e4100006620, 0xe430000503000, 0x751000010400004, 0x10000f620000764], fw [0xf6, 0xf400000e300, 0xf510000100000, 0xf6300000000000e, 0x400000f420000750]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | 7 => PTl7.getD b 0
  | 8 => PTl8.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 4095 (Sgen 4095 9 xsT PT) NN (idxGen NB HB HT) id poolT s
theorem z_0 : span (Z 0) 0 0 = true := rfl
theorem z_1 : span (Z 1) 0 0 = true := rfl
theorem z_2 : span (Z 2) 0 0 = true := rfl
theorem z_3 : span (Z 3) 0 0 = true := rfl
theorem z_4 : span (Z 4) 0 0 = true := rfl
set_option maxRecDepth 1000000 in
theorem h_5_0_12 : span (Z 5) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_12_10 : span (Z 5) 10 12 = true := by decide +kernel
theorem j_5_0_22 : span (Z 5) 22 0 = true := @span_join (Z 5) 12 0 10 h_5_0_12 h_5_12_10
theorem z_5 : span (Z 5) 22 0 = true := j_5_0_22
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
theorem h_6_108_9 : span (Z 6) 9 108 = true := by decide +kernel
theorem j_6_0_24 : span (Z 6) 24 0 = true := @span_join (Z 6) 12 0 12 h_6_0_12 h_6_12_12
theorem j_6_24_24 : span (Z 6) 24 24 = true := @span_join (Z 6) 12 24 12 h_6_24_12 h_6_36_12
theorem j_6_48_24 : span (Z 6) 24 48 = true := @span_join (Z 6) 12 48 12 h_6_48_12 h_6_60_12
theorem j_6_72_24 : span (Z 6) 24 72 = true := @span_join (Z 6) 12 72 12 h_6_72_12 h_6_84_12
theorem j_6_96_21 : span (Z 6) 21 96 = true := @span_join (Z 6) 12 96 9 h_6_96_12 h_6_108_9
theorem j_6_0_48 : span (Z 6) 48 0 = true := @span_join (Z 6) 24 0 24 j_6_0_24 j_6_24_24
theorem j_6_48_48 : span (Z 6) 48 48 = true := @span_join (Z 6) 24 48 24 j_6_48_24 j_6_72_24
theorem j_6_0_96 : span (Z 6) 96 0 = true := @span_join (Z 6) 48 0 48 j_6_0_48 j_6_48_48
theorem j_6_0_117 : span (Z 6) 117 0 = true := @span_join (Z 6) 96 0 21 j_6_0_96 j_6_96_21
theorem z_6 : span (Z 6) 117 0 = true := j_6_0_117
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
theorem h_7_288_1 : span (Z 7) 1 288 = true := by decide +kernel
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
theorem j_7_192_97 : span (Z 7) 97 192 = true := @span_join (Z 7) 96 192 1 j_7_192_96 h_7_288_1
theorem j_7_0_289 : span (Z 7) 289 0 = true := @span_join (Z 7) 192 0 97 j_7_0_192 j_7_192_97
theorem z_7 : span (Z 7) 289 0 = true := j_7_0_289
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
theorem h_8_72_2 : span (Z 8) 2 72 = true := by decide +kernel
theorem j_8_0_24 : span (Z 8) 24 0 = true := @span_join (Z 8) 12 0 12 h_8_0_12 h_8_12_12
theorem j_8_24_24 : span (Z 8) 24 24 = true := @span_join (Z 8) 12 24 12 h_8_24_12 h_8_36_12
theorem j_8_48_24 : span (Z 8) 24 48 = true := @span_join (Z 8) 12 48 12 h_8_48_12 h_8_60_12
theorem j_8_0_48 : span (Z 8) 48 0 = true := @span_join (Z 8) 24 0 24 j_8_0_24 j_8_24_24
theorem j_8_48_26 : span (Z 8) 26 48 = true := @span_join (Z 8) 24 48 2 j_8_48_24 h_8_72_2
theorem j_8_0_74 : span (Z 8) 74 0 = true := @span_join (Z 8) 48 0 26 j_8_0_48 j_8_48_26
theorem z_8 : span (Z 8) 74 0 = true := j_8_0_74
set_option maxRecDepth 1000000 in
theorem h_9_0_1 : span (Z 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z 9) 1 0 = true := h_9_0_1

set_option maxRecDepth 1000000 in
theorem lower : ∀ t : ℕ, HasCircuitSize 7 fT t → 10 ≤ t := by
  refine prove_base 7 4095 9 fT rowsT xsT poolT NN NB HB HT PT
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

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [15]⟩], 16⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_94442__k10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_94442__k10 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4439482193937010643073490563703968607 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4439482193937010643073490563703968607 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_94442__k10.upper, PEqualNP.Outside.V_meta_94442__k10.lower⟩
