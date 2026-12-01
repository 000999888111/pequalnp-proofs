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
namespace PEqualNP.Outside.V_meta_101805__k10
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0xfffffffffaf0fa00) 64) 0xfccc0000f0000000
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
def rowsT : List ℕ := [9, 11, 12, 12, 13, 13, 14, 14, 15, 15, 18, 19, 20, 20, 21, 21, 22, 22, 22, 23, 23, 23, 24, 25, 25, 26, 26, 27, 27, 27, 32, 33, 34, 34, 35, 35, 36, 37, 38, 38, 39, 39, 40, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 52, 52, 52, 53, 53, 53, 56, 56, 56, 57, 57, 57, 64, 65, 65, 66, 67, 67, 68, 68, 68, 69, 69, 69, 70, 70, 70, 71, 71, 71, 72, 72, 72, 74, 74, 74, 80, 80, 81, 81, 81, 82, 82, 83, 83, 83, 88, 88, 88, 90, 90, 90, 73, 75, 28, 76, 29, 77, 30, 78, 31, 79, 50, 51, 28, 84, 29, 85, 30, 54, 86, 31, 55, 87, 28, 29, 89, 30, 58, 31, 59, 91, 96, 97, 50, 98, 51, 99, 100, 101, 54, 102, 55, 103, 104, 105, 58, 106, 59, 107, 60, 108, 61, 109, 62, 110, 63, 111, 50, 112, 51, 113, 54, 60, 116, 55, 61, 117, 58, 60, 120, 59, 61, 121, 96, 73, 97, 98, 75, 99, 76, 84, 100, 77, 85, 101, 78, 86, 102, 79, 87, 103, 73, 76, 104, 75, 78, 106, 84, 112, 85, 89, 113, 86, 114, 87, 91, 115, 89, 92, 120, 91, 94, 122]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0x279c278e, 0x36e38ccccb2cb9b8, 0xcb33039c038e36e3, 0x8ccccb2cb9b8cb33], fw [0xe3e0e3f0, 0x382495f0f3cf3e3f, 0xfc2e3e0e3f03800, 0xf0f3cf3e3f0fc2], fw [0x48a54bff, 0xc04bf0ff03f00aff, 0xf3fc000003ffc003, 0xf0ff03f0003ff3fc], fw [0xfd08fc92, 0x52fd20fffc003fc9, 0x53fffc00fc0000fc, 0xfffc003fc003ff], fw [0xffff0124, 0x80ffff5551453fff, 0xfd54ffff000000ff, 0xff0000003ffffc00], fw [0x92529249, 0x2dffffffffffd412, 0xc000000000000ff, 0xffffffffc0000000], fw [0xffffffff, 0xff924aaaaebae124, 0xa2abffffffffff00, 0x0]]
def NN : ℕ → ℕ
  | 2 => 2
  | 3 => 14
  | 4 => 76
  | 5 => 516
  | 6 => 1801
  | 7 => 1254
  | 8 => 71
  | 9 => 1
  | _ => 0
def HTl2 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xa56aa1f088ff3158]]
def HTl3 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xf7560e95d2a22ad2, 0xba7fbb61b86e1546, 0x865c9f2c77e24240, 0x69f12e9466ed65de, 0x3dc1edf0274bea95, 0x1a7a674c16e8a249, 0x9c834f9096997a0]]
def HTl4 : List ℕ := [fw [0xd55edb85d1b1c9c6, 0xce441781cd832eb7, 0xcb883c6ec9bb70a7, 0xc71dba5bc09ab722, 0xb86b58bdb394280e, 0xaf2f33e8ac9dc2f6, 0xa936f542a6244802, 0xa4e1f5df9b71b89d, 0x9960128295065127, 0x90bbc470905bb18d, 0x8dd872b78a662e4a, 0x8971d545894b95f6, 0x87d1da5186e97c47, 0x866e7b4683eeb278, 0x7fb938847b6ca499, 0x7b2b81d174a3d397, 0x72010a6f707378ec, 0x6df40ebb6df34a74, 0x6bd9ff9366ff2710, 0x6026a4d557d18f2d, 0x4af7507a485b9d33, 0x476c9361428f7f11, 0x417cb6f8407d9cf1, 0x3e6202d23e506e02, 0x3c23cb6f3797b1b9, 0x3571c805354729fe, 0x31dd4cbe2aeed8a9, 0x21ddef261f7e8756, 0x19498ab616bcb42d, 0xcf26082083de7d1, 0x62243dc0578243a, 0x55e44bb011d284e], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff157525fe677773, 0xf07663c7ec83eaa3, 0xe83dba83e6e41499, 0xe658ca66e3aad249, 0xe1035757ddc625de, 0xdb064254d8fceba1]]
def HTl5 : List ℕ := [fw [0x1dba5b591d528df2, 0x1c47621b1c093b20, 0x1c0673631b7a03fa, 0x1b57f81f1ae97186, 0x19fc433019d0c35a, 0x19c5c19a196dc901, 0x1934ad4f188b4852, 0x1889709017e5eb28, 0x17d974f5176ba5dd, 0x1751b7f016dd4184, 0x16d76f0216870596, 0x168028b61672a621, 0x161d82b316015a49, 0x142a8e9b13984f3a, 0x12b1f0e112a120c4, 0x122288941193e54b, 0x116848c5115fe5f9, 0x10d18350105016f9, 0xff70a7d0f100afe, 0xe8c06310e6de230, 0xe2fee280ceac742, 0xc7bb7050c5d0ffe, 0xc33c2ae0aa8bd3c, 0x9b06e62095db125, 0x8d9899c0856ce48, 0x7a193bc07576cdd, 0x7421706062d5489, 0x627da2d0352d47d, 0x2b60fd1022aab43, 0x1b0b7090160d11d, 0xc294c700773b0d, 0x2372b300064172], fw [0x3ef73fb73ed1cbf2, 0x3eaac7103e972f2b, 0x3e16b4fc3d9f8987, 0x3d936bf83d4c7eda, 0x3d4c55f53d042983, 0x3c9a6f6f3c93948f, 0x3b1753723ac29ff0, 0x39538d20394f7f92, 0x393d23a038257fc6, 0x376e02fc366b63aa, 0x3620b9b534fa5eb1, 0x32bfb0bf3281faac, 0x315ee6fc31496034, 0x313c4dda3095f28e, 0x304b5a65303a7813, 0x2fc6defc2f8058c2, 0x2e1879bd2d61440c, 0x2d3478f62ceb8f01, 0x2c2a7a052ba56a13, 0x2b3876022aa24e9c, 0x2a9ab64a2a7f7efc, 0x29ee7c6e2996260c, 0x298c1670280e7e05, 0x27ad3f7f26edb43a, 0x25dd44e725d4c58b, 0x254de3b924985851, 0x242dd0b022eaee4d, 0x2247a4cd220fd386, 0x2162560b21554176, 0x1fee50761f44151f, 0x1f0742611edc8594, 0x1e884d0d1dbeabda], fw [0x5bfc1a0f5b938148, 0x5b21740c5b026f29, 0x5afc7bb55ade1938, 0x5a6b85015a2fd192, 0x59116f8858cb09ab, 0x5899c5d5580d7272, 0x57f91bcc5788a60a, 0x56dc379a56731c98, 0x55a2d46454f5e34f, 0x54d307b454afbf7a, 0x54262470541904ac, 0x520d71a651657628, 0x504f9ac9501ef823, 0x4fc9907b4fc6d853, 0x4f55f0084f273ec5, 0x4f12798a4e96c575, 0x4e8eb1cd4e356c9a, 0x4de5411c4dcb0b21, 0x4da2ef934d7e42cb, 0x4cf5c2154cbc7689, 0x4c2be4154af8d259, 0x4a44b6a54928b9bb, 0x486a19d2477c135a, 0x46dcae5c4643ab58, 0x4441126c43d5a246, 0x42faafce42eaef7b, 0x42d5df32429431e1, 0x428d2a7642647001, 0x420c8f1b41fbd0b4, 0x418796e04150c709, 0x411c58b040aaa355, 0x3fd690593fd555ff], fw [0x7db257217d4ef634, 0x7c5fc74a7bcc8384, 0x7b653e697aa2ccc2, 0x78955b6e77d43cf8, 0x7796c03376e172fb, 0x762ca74c7624bf91, 0x755416b574b54ec1, 0x748503237317220e, 0x7291165d71f473ed, 0x71b0a63c715df09d, 0x70e14d4e70a9c0de, 0x6ff1089b6f0bc4c6, 0x6eda50306ec2efbb, 0x6ea3006b6e05d80a, 0x6df34a746dc14c55, 0x6d37f3836cff6c03, 0x6aec53976a300781, 0x69f43f5769a0d520, 0x67888c8f672e7495, 0x6705c8f466a364b2, 0x65f9739d64c44ab0, 0x649d952964263aaf, 0x63e4967863c3387f, 0x63a1a27e62a4f948, 0x61ff47c961604227, 0x612975a3611ba312, 0x60f690816078986b, 0x6014f8d65eba6757, 0x5e1fa2495d86dfca, 0x5d60aa765d2239ae, 0x5c7ae8915c6bba53, 0x5c63a8475c35cd06], fw [0xa2e867d2a270da7a, 0xa1d76cf5a11e086b, 0xa0f91d84a0e21b20, 0xa092f18d9fcceea1, 0x9fa3dae69f77f5d8, 0x9df994ad9cd51986, 0x9ccb96999cb79782, 0x9c75489b9bbea6c4, 0x9aebeff89ae0e2d5, 0x9aa42b1c9a5f3a2f, 0x99d9901299b45a84, 0x99a2a79398e44897, 0x9853b62398375d4f, 0x96a1ec5996962963, 0x958143a2944d255c, 0x9447b456941d4dd8, 0x93f4031993ef1758, 0x92e5e01392490498, 0x91bd392790f5f39b, 0x90bbc470909421b8, 0x8f7e68e18f1f3d0e, 0x8e55ea558c4015b3, 0x8b2d0c7b89e19e65, 0x8971d54587b58f27, 0x86b7b35086b585e7, 0x8662ded58647a52f, 0x857a9cd584c066a1, 0x83e76189839e4923, 0x8367846982b624f2, 0x828ea3e581326465, 0x81005dde80488d9b, 0x7f8d8a707ecb15ba], fw [0xc256221ac2178f36, 0xc13c4a5dbfacbcab, 0xbf659f31be682d49, 0xbde9fbc0bdcb61ee, 0xbd7826d8bd6c8717, 0xbc1eaf1fbba1a9ad, 0xbb2898c6baf3a188, 0xba87c948b81c8592, 0xb7958881b71ad8cb, 0xb6c6f813b6bc0ade, 0xb61433d4b602d930, 0xb4dca168b45bb5bb, 0xb444c513b42361e4, 0xb3f8c16fb2cc8439, 0xb215ed2cb1f7c706, 0xb1f617aab1e70000, 0xb1bd902ab142454b, 0xb03d299cb014dc9f, 0xaffd8de1aeb6ac38, 0xae752bf3acf211bb, 0xacaef021ac03ca3d, 0xab5ae2e2ab1c361b, 0xaa41a7d5aa416f35, 0xa94e332ca90aa680, 0xa8b7a211a89db77d, 0xa86ad24da84a70ba, 0xa82628c1a7e813f4, 0xa76b1104a603bc89, 0xa5923c73a5356021, 0xa5186702a49c567d, 0xa49942e0a44d4918, 0xa3fade61a35f24e3], fw [0xdea06d7cde8bafc4, 0xddf68a70dc03d762, 0xdba3f42bdb9b3918, 0xd9e352c7d9689b50, 0xd700010ed6c13b6b, 0xd69e3809d5fd3efc, 0xd5e7b7e9d58139fc, 0xd539fcd8d4f2d6e9, 0xd4c1c9abd4471e0b, 0xd3c91b1bd3a1df0d, 0xd39e2a78d3787a95, 0xd308546dd2b1ac7c, 0xd279a2b2d1ceb011, 0xd1a86285d0f968a8, 0xd0f78e58d0e396f5, 0xd0b65c7dd09dbae5, 0xcfcfbd4bcebb3145, 0xce26331ace178c15, 0xcd4f34c0cd0fed80, 0xccab1416cc769f22, 0xcc34b227cbf8058e, 0xcbb21c54cae5e13c, 0xcaa3c974c9bd761d, 0xc9667929c95fb781, 0xc9495a4bc7f9ffda, 0xc74810c9c6772fa7, 0xc5e02591c5d5b177, 0xc5c730e6c5be8205, 0xc5bc247bc4e73805, 0xc4ba585ec407021c, 0xc34f4e16c307548e, 0xc2cb686bc2a900a2], fw [0xfe6ce417fe5c3e2b, 0xfe2196b4fdcf064a, 0xfdb911b1fd2285bd, 0xfce62e9efcb447bd, 0xfc922654fbf20662, 0xfb68e636fb412dd9, 0xfb149f27fa6286b9, 0xf9e787eff94d7a09, 0xf87bb7fdf7b71e1e, 0xf6c7d328f6ae459f, 0xf6592f46f640f491, 0xf63accc9f5c5514d, 0xf5b52f6df584238b, 0xf545c1c7f50aa6f6, 0xf506c129f3b9bf8a, 0xf26a7c07f23eb7d3, 0xf0b0d867f09b84c0, 0xef4bd659ef2662e5, 0xeed166c6ee63f03f, 0xee11810bedfc6ace, 0xed81b7c5ecf12332, 0xec7e29aeebc780f6, 0xeae76341ea7b18bf, 0xe7ceb94ae75b8176, 0xe60d41a0e6026b7c, 0xe591c54ae5493d23, 0xe4db101fe3540551, 0xe35321a7e1c48b1d, 0xe13aaf4ce0d24937, 0xe07b927cdfed95d0, 0xdfb55403df9d11e2, 0xdf9cc85cdefe0f4f], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffe0fb59ff9d7ed4, 0xff15157cfefe560f]]
def HTl6 : List ℕ := [fw [0x8a33ce50870dd01, 0x85483690843d3cf, 0x827d2f908029987, 0x7d7556c07d1921d, 0x7b1e0260787a8c9, 0x78506e10731c10a, 0x7118a1c0705e565, 0x6e53b3a06e3ba86, 0x69dccbe06941573, 0x666a38c065b40b4, 0x614a6f406110eaf, 0x5ef3f9705e85681, 0x5923e4f0587843a, 0x5798605051b65ba, 0x5131cc004db6532, 0x4870ad20468221f, 0x45986260455de10, 0x40e3bc103ef72c0, 0x3d33c8603be01bb, 0x3a388e20396cdcd, 0x3936452039223f9, 0x371fe17035868d3, 0x33956f9030805eb, 0x2f36dbf02bbd550, 0x2ac39db0290a862, 0x28c66890245c0e1, 0x22aab4301c2dd4f, 0x195b0be018beff2, 0x16f54520146e69b, 0x136e0c30136ccd2, 0x135b51c01309720, 0x12eefda00723824], fw [0x118b931a11865703, 0x1149442310d89375, 0x105ab98b1032b144, 0x1003e4530ff8c1da, 0xff70a7d0fb1758a, 0xfaa95610f9c9f38, 0xf41faf20eea7dd7, 0xee3b2d70eda2d91, 0xec6355c0de1e6ba, 0xdd7372c0dd5646d, 0xdb472f20d69d920, 0xd15f95b0d05049f, 0xcff282c0cf8aae0, 0xce509710cc34fae, 0xcaf96700cad1a36, 0xca6568f0ca57b74, 0xc81a65b0c78519a, 0xc4ddcb70c162a96, 0xc1479980c025c70, 0xbee997a0be01711, 0xbd30c3e0bc3475f, 0xba519ad0ba3af57, 0xb97ebc70b3f1d92, 0xb32b4eb0b165c17, 0xaebeed50ae0c715, 0xab0d64a0a76575f, 0xa5deeec0997605f, 0x9939228098ba317, 0x9899b3e0986ffae, 0x945ee3b093f5f97, 0x90af94109052051, 0x900e62f08f7ce9f], fw [0x194b7fb7193a182a, 0x1938b77319386240, 0x1934ad4f191320d1, 0x18fd993218ecf0c0, 0x18eaa7c718dfb5d1, 0x18dc3a5118a7be04, 0x185593eb181afc77, 0x18145ee91803a1af, 0x17f765ca17eea9f4, 0x1791c0f8177afb9c, 0x1774befb17012e84, 0x16e2be5e16d51a62, 0x16c23c8e165d828b, 0x15f06c4f15c7669a, 0x154d0b16154656b7, 0x1537dbdb1537bead, 0x15356123150996a5, 0x1480014814799911, 0x14597213144ff6a4, 0x1446d361143fdf19, 0x142eca8d142ea4b8, 0x142da17a13c55e7d, 0x13c4eb3f13a592a4, 0x139e2a581371dc1a, 0x135a29d213579ecb, 0x13501274133c439e, 0x132efa531324cad9, 0x12ed8d8612e5bd0e, 0x12c5bd451297d6fe, 0x12944a621270e8a7, 0x1256f4a012479b1d, 0x12475b2c122cf948], fw [0x227be1452248af0d, 0x222fc76b222c4eab, 0x22214c0d220fd386, 0x220f280022018f9d, 0x220179d621c63b73, 0x21bfc1512186c90b, 0x2150756a2147ecb9, 0x20f01e6e20b37fda, 0x209d4226208c024e, 0x207edfa9202f9925, 0x1feed50e1fdfc872, 0x1fd110831fcf9fe1, 0x1faea28e1f1d0101, 0x1eeb33341eaec6d7, 0x1ea8c8581e9a1043, 0x1e5c80681e447b68, 0x1dc497a01dbf3698, 0x1d9e8b831d1e644f, 0x1d0b440f1d09d351, 0x1d04274a1d0078f9, 0x1cf0a9771ce85a62, 0x1cc871681cbe27c7, 0x1c96655c1c6a90f5, 0x1c0f2a971c093b20, 0x1c0705141b86b0fc, 0x1b5becd41b49d115, 0x1b2a79041b22ee5e, 0x1af55aac1af44292, 0x1a99369b1a6a425d, 0x1a5a73c61a489ed7, 0x1a458a5c1a1f1cb4, 0x19840737195150f6], fw [0x2ca5ed1b2c3282f1, 0x2c090b422b8c93e7, 0x2b64c5592afcfa9b, 0x2ae5e4c72a7f7efc, 0x2a73ec682a05bbc5, 0x29f9d79329e359f4, 0x29e0b4da294268ef, 0x291caa3a28a208d4, 0x289d8e8f285b5d09, 0x281ec78328189738, 0x2813192a28077afc, 0x28028a1227bba030, 0x277d6a6c2754587d, 0x2753da9027503300, 0x27467544272d99de, 0x270cb84f26f85a9d, 0x26d7c03726d3ba29, 0x26b774d126a44a69, 0x2680656725f499f6, 0x25ab830125696a5d, 0x2567c4df2549294b, 0x2516211a251318f3, 0x24d5167224b33980, 0x24aa874f249ca2e3, 0x249c8ef2246c1391, 0x2441965b2409c5c1, 0x23f7893f23d6593a, 0x23cc0ac323ac9eac, 0x23a2eddb2397d26d, 0x23569ddd23529010, 0x231b1bb522fa7dd3, 0x22f1b73d22e408ea], fw [0x36c58d2936bfc9e0, 0x36a76b0136a12460, 0x368a6ac93675787b, 0x3670b12d360fb9de, 0x35a5b80a357ba824, 0x3555693a3527a92d, 0x35152bde34fad804, 0x34ddd89e34c441d4, 0x34b81ecb34887b2f, 0x344c4bbe3422f4bb, 0x33ee3aca33ecdeec, 0x3384b7fc3369a673, 0x336780a7333dcade, 0x333da1f932758191, 0x325637ad324acbe2, 0x323a186932144e46, 0x31bcf455314d1525, 0x31463bea3127d3b6, 0x310a1bb231089f76, 0x3104f1ae30f647a6, 0x30f468b630ea3cf9, 0x30ca155630c4275d, 0x307d998a30659a8b, 0x301b6f932ff7e77d, 0x2f66d2782f65dd77, 0x2f1ba2602efdade7, 0x2ee78dcd2e9aa544, 0x2e81ce132e5b3a6a, 0x2dd7e0ec2dd66e02, 0x2dd1275e2da420dd, 0x2d8e54f62d4c7192, 0x2d2a16752cc9cf47], fw [0x40ea1e5d40e612af, 0x404b6879402cdb94, 0x3f80bda23f6ece49, 0x3f625b253f308f96, 0x3ef4d9d73ec5b249, 0x3e2421133dfef8bb, 0x3df42b953dbe98ed, 0x3d5ddc303d4b4d9e, 0x3d42863f3d2aa8bc, 0x3d2423c23ce486df, 0x3cc7ec653c991396, 0x3c80c6763c6a5fda, 0x3c64d54a3c4577f1, 0x3c41e3683c1f74c3, 0x3c0292263be0568d, 0x3bd6b3f83baa467d, 0x3ba8ab663b6ce80f, 0x3b6144e83b3cc8d8, 0x3b3269103b2fce9a, 0x3b066a223a706aad, 0x3a325e703a03face, 0x3a01168439c971bb, 0x39adc63f396b9a51, 0x395e257a392eb0ac, 0x3900a7f538f8f0aa, 0x38d4717638d0190c, 0x38b1f50b389d80cd, 0x3884a9e7387e767a, 0x384df14138444c0a, 0x3817413f37ed1cb8, 0x37e53e16378b0aa8, 0x37390f6736c73466], fw [0x49442e6c4901dd61, 0x48d48f5548cc5fe8, 0x4882b6d2487d0ab5, 0x4861433a485ac2b3, 0x4850cfc3484b8580, 0x4825e46b4818fba0, 0x48164aa54802beb5, 0x47f4f4a547f4214c, 0x47d1d5b147cb4375, 0x47a843754783cc87, 0x477b855d472b2730, 0x46f694a6469d71fb, 0x4680ddd54657795d, 0x46410fd045e7ad08, 0x45dbd61945cb2c53, 0x4579a61a45459524, 0x45173a7b4503c58e, 0x44b85d43448493f6, 0x4476ae7b44748a6b, 0x445c280a444c3d6e, 0x4441126c4440560b, 0x439d9eb643955b45, 0x4385bb7b435b1754, 0x434d33fb432ab8f6, 0x43289c5b4311ad80, 0x42eccf2442cf5b2d, 0x427c1e6c4279ac0f, 0x426d060f424cc98c, 0x4207ee4b4195cacb, 0x418af6344183ada8, 0x417a5b4f417724ca, 0x4107f2434101f1bb], fw [0x528341ca52616b56, 0x526126965254f44b, 0x5227190a52215c8f, 0x521a4b7c51b6f859, 0x51b3066151a3e7e6, 0x519d2f39512e6e30, 0x50e9245b50df106c, 0x5091f542504faea8, 0x503ec064502bf424, 0x502157c25013a8c3, 0x4ffd55d24ff077b0, 0x4fee28474eb5d745, 0x4e98c7024e8eb1cd, 0x4e8e52244e62bcbb, 0x4e2aff0c4e193d80, 0x4dea67d04dcb0b21, 0x4dc613464d95247d, 0x4d905b094d903e36, 0x4d620e5d4d429b94, 0x4d1a90ae4cec7fd5, 0x4ce1043a4ca8107c, 0x4c9bc2654c9069b7, 0x4c8bb7a84c841b17, 0x4c26e4e54b995451, 0x4b9420684b65f95d, 0x4b5c55644b08f4cf, 0x4b06ab8f4acb040e, 0x4ac89cc54aa10b7e, 0x4a8212d74a786e73, 0x4a6798744a66da03, 0x49e9c97649de9d3e, 0x498827fa496bbbe2], fw [0x5b4d23885b38c7a1, 0x5ae6f72a5ada0569, 0x5ad848ea5aa18233, 0x5a9e6ba05a8ee12d, 0x5a0af1d75a0135a1, 0x59f911a759f8be2b, 0x59f3854a596cec35, 0x593ad2cb5929ab05, 0x590e0e655904f788, 0x58f1b92d58e16a44, 0x58dfb4f85852c63f, 0x585298505806d610, 0x57e4237157dfff8a, 0x57b3948857957087, 0x574e25d6572fa1dc, 0x57237f6656e7dc85, 0x564ef005563a0b52, 0x5623d0a4560876bf, 0x55db526855a5ec0e, 0x55a3455c559a3de0, 0x55755d2555744a4f, 0x5571f9c855573924, 0x554983c2553cab15, 0x54abb35b54aaf6a8, 0x54aab18b54585f9a, 0x54147bf253da38e7, 0x53d28c2553d1aeb0, 0x539cbe2c53650df9, 0x5354c3a053471bf5, 0x5302d02b5302c083, 0x52d85b5852cc9498, 0x52c7fbb6528ad996], fw [0x6451046e6446ee96, 0x6439766663e49678, 0x633845d56323d187, 0x63118bdd6297e59f, 0x628d21586287682f, 0x6282bbc7622b78bd, 0x622b2d8461ff47c9, 0x61f15ce561dfe238, 0x61c7b5f061c1681d, 0x61bf734e61b2d6a9, 0x6190193961169046, 0x60f6908160e59a24, 0x60c1a8346087bb22, 0x60794647604f2801, 0x602da8cb6009a78a, 0x5ff33ef95fdc0526, 0x5fa7a5105f8a3ca5, 0x5f7b031e5f77dd89, 0x5f749f465f704720, 0x5f38d2f75ee239b8, 0x5eaccc855e670163, 0x5e3b0ee45e35d17a, 0x5ddeea275dd42d62, 0x5dbbbd595daf2e2a, 0x5da92acb5d80bb1a, 0x5d5405895d49c3e4, 0x5cf714f85cd95667, 0x5cd9209e5cbd4f5d, 0x5ca7f8125c9946db, 0x5c70daef5c63a847, 0x5c2af1b55bcd4ae4, 0x5b6d8d285b67ecf4], fw [0x6b5ab6c56b45fd44, 0x6b4562b96b0bb8b6, 0x6ae96fec6ad134c2, 0x6ad08faf6a8c016b, 0x6a7ccfcd6a764f27, 0x6a594de56a2d0d78, 0x6a278e846a24755f, 0x6a048fd469d931b8, 0x69b89acb6979ff36, 0x696ff78c694481fd, 0x694115a46930fbc1, 0x6901202868d8eac2, 0x68b719a668b2d52f, 0x689e62ae6896cc90, 0x688c23c9686ba376, 0x683e986a682fce45, 0x680b011f68052a95, 0x6804659c67bfe484, 0x67affe9d67afdb64, 0x67964c7e6764dafa, 0x675f27cb66e63a31, 0x66df703466a30509, 0x6697dbc966827aba, 0x667ac1f0662d6c13, 0x6605758866004239, 0x65cb6dec65ba3778, 0x657d1c9b6571a401, 0x656d050665632b1c, 0x6550db49650c8078, 0x64fc1d5964ce92c4, 0x64b0754a64a802ce, 0x649bc1fe6489a4f3], fw [0x750f5aa17509aa06, 0x7501951974fb1dbd, 0x74f5bc5874ce947b, 0x74c8dead74bc61be, 0x749877f774906c73, 0x745ce09473dfa6d9, 0x73d4e5f573d4cb56, 0x73c80b5673a70d53, 0x73a3a325737c1985, 0x737b437a735de506, 0x735639d0730a9303, 0x72bdb46372642af0, 0x722faea3722e4760, 0x71f4144471d73ce2, 0x71c33ba070f467dd, 0x70b2964270b1e6af, 0x708d56907084f5f7, 0x707f7d0070677924, 0x70523c4170018485, 0x6ff11b206feeec8c, 0x6f6ba1066f04d33e, 0x6efc53e26eee33e6, 0x6ee597d96ebd8ab0, 0x6ebd51c26ea02b78, 0x6e6f5fd16e2ba271, 0x6e0cbdff6e0189b0, 0x6dbfe6a86d880c37, 0x6d5bea7b6d504779, 0x6d2f02566cc69bdb, 0x6cac65a96c679f81, 0x6c24c4f36c22fd66, 0x6b9213df6b6f3324], fw [0x7e664e497e38f9cb, 0x7e35dbec7e14f51e, 0x7ddd390c7dd9a4d7, 0x7db745eb7d91b660, 0x7d6958607d16dc33, 0x7cf9ddc47cf70030, 0x7cda80af7ca86bec, 0x7ca3623d7c8d0231, 0x7c64cba47c5ac197, 0x7c5ab7807bf31a93, 0x7bc30a7f7bb8885f, 0x7baacdf07b263ec2, 0x7b1dc4247ab78e44, 0x7a9b11107a9603c3, 0x7a17d6c37a13f2ed, 0x79bd80e579a8200a, 0x797642f27967b911, 0x78ee6d537892b52b, 0x78446bc1782da271, 0x7822d5e277c255a6, 0x77c18ab7779f8636, 0x778c79df778546ce, 0x777f4982776bd063, 0x7746ea0677420562, 0x77360d9f77267c22, 0x7723b06976c87389, 0x76b035f076a6998d, 0x766ab41076517992, 0x764bef70764a845f, 0x7641bfe276131d58, 0x7604601175eaa926, 0x75de275775bdddb0], fw [0x86ab7622868af194, 0x867cba8286774dfd, 0x8662a497864c8290, 0x86163c9585fa60c3, 0x85c3e91c856c0708, 0x856a081785699a9b, 0x854acb8b84dd225c, 0x84c066a184b7646b, 0x84ac1568849b2eb1, 0x848ad80d8473e46d, 0x841219d38408acfa, 0x83c12ae383655b81, 0x8364c5ac835dc3b4, 0x83565553834ae34f, 0x8348dea083347fea, 0x8326ebd182ddd8b0, 0x82bc16f282a57650, 0x8279a42d8251854d, 0x8248e1da8222831b, 0x821bc15181f73aa5, 0x81e911b981dd3b8d, 0x81ccb8e581aa7f1a, 0x81615d9d815fcdfd, 0x81165d7580f64887, 0x80d8239f80c33a57, 0x80b58a7d80ac7755, 0x808b872a8078c75a, 0x7ffaecff7ff8d34a, 0x7fea49f17fdd89ee, 0x7fc5615b7f73dab0, 0x7f2e8ed47f137313, 0x7e86901f7e6a374b], fw [0x8fc461de8f93f397, 0x8f38b4608f0b9d75, 0x8ef23b218ed5949b, 0x8eb2298e8e6288f3, 0x8e4def3e8e450227, 0x8e28a9538e106bce, 0x8d7bdf9f8d6a51f4, 0x8d0ca89b8d0b111e, 0x8d0a6f3d8d0364b7, 0x8cf4f4eb8cf4bed6, 0x8cde05a78cc5bb7d, 0x8cc592988cbcfb25, 0x8c3c8f0e8c24ec96, 0x8c127dd28bed2a16, 0x8be3830b8bc243ec, 0x8bc209088bbbc038, 0x8b341d728ac4e9eb, 0x8ab325f58a909015, 0x8a7c039b8a78ddd5, 0x8a7855608a722d98, 0x8a7129dc89f6a741, 0x89e19e6589d4466f, 0x89d231ac89bf7cbb, 0x896a417a89660459, 0x89612b598924ef54, 0x891fa00288bd41e6, 0x88bb5a27882db2f6, 0x88128cc187f63966, 0x879dabc487900d43, 0x875b1a4e87455cb1, 0x8740109b873cb54b, 0x871112ca86d204a7], fw [0x984030c898375d4f, 0x98275c1e97e84ede, 0x97e2084b97bbd7d0, 0x97a6b031978c0705, 0x977c065e9776c600, 0x9769f29c97437ede, 0x970ccf7396fe9637, 0x96d1e83f96b7dfe0, 0x96af6e0996a5d122, 0x965b53609640bde0, 0x95fd653e95cc1782, 0x95c9ed1095c74a8d, 0x95be3aa5957e0b45, 0x956941dc95587b25, 0x9511e4d094ef3394, 0x946cbfc6946799bf, 0x941395a893eae0b1, 0x93ba4f0f935d2fef, 0x935cebc49335b6de, 0x92ef362b92cbb5a0, 0x92bce29d92939efa, 0x9285740d9266949f, 0x9228a5d2922313e2, 0x9206671991de615c, 0x91ada6779198faf2, 0x917c6bf691750d57, 0x91674bd0914e8dde, 0x91488881911df98d, 0x90f5f39b90eba88c, 0x90c1281c90a9ebcc, 0x9095b2819028b9ef, 0x90074f219004af1d], fw [0xa1c1542ca1bab016, 0xa1a54714a14cd0c1, 0xa13500c9a1192886, 0xa114fe2ba0b317cf, 0xa0b03461a0ab9b7a, 0xa04042cf9fde6022, 0x9fbf6ba09f972243, 0x9f89df299f831cc9, 0x9f8148549f75b87a, 0x9f28bcef9f0d7b08, 0x9f090b579ef6c966, 0x9e8bb62d9e71fcfe, 0x9e5c1e519e2ae784, 0x9e04c5e29db33b7d, 0x9d7d98e39d79b50d, 0x9d51e08b9d4db2c7, 0x9d4093039d26c0e1, 0x9ccd7b319cbd2053, 0x9c79ca589c75489b, 0x9c67b5339c0a7251, 0x9c09ec739bee389e, 0x9b8a037a9b26ac25, 0x9b0f7b649b09b306, 0x9b0820569ad0e5b0, 0x9a9c38b89a8cda65, 0x9a8388259a7ee8f0, 0x9a75f7f89a720efc, 0x9952218c9912de6b, 0x98ecd68498d9b3d6, 0x98ca3d6298b300a8, 0x98ac401e9865572e, 0x9862267e985272ed], fw [0xaa1b19fea9ea0d73, 0xa9d19d4ba9b3a958, 0xa997cb9ea989c03c, 0xa9724554a939a625, 0xa92b7e79a9235d47, 0xa916292fa8c4894d, 0xa8bdd03da8ae42f2, 0xa8a2051ba89d0ebc, 0xa8803e38a85b363d, 0xa84fd0c7a84fc0b8, 0xa802e18ca7f778c9, 0xa7e763aea7da680e, 0xa7cb7643a7aedc2e, 0xa793090fa772586f, 0xa6c3ca19a6af810c, 0xa6785456a662c391, 0xa650ba76a6251eb3, 0xa610965fa5a95144, 0xa540ec4fa52ffe0c, 0xa526ff71a521f6aa, 0xa5215b80a51c1107, 0xa4da6e62a4c7e039, 0xa484b0b9a465c937, 0xa4602083a45ac588, 0xa4510a4ca43de5bf, 0xa428fc1da41b4c9d, 0xa3805c2ba3711aaf, 0xa3575fe9a34c55ab, 0xa2f3f5e4a2f1c6a9, 0xa2e35dbfa2c5ddf8, 0xa2c366fba2a542fa, 0xa29c6b96a286e07d], fw [0xb31bcdaeb2ebbc7e, 0xb2df1366b2bfadd7, 0xb2ad49a0b286c1e1, 0xb27b9fc9b20ffb23, 0xb1f60ca4b1e7dd04, 0xb1d5aa8bb1be9164, 0xb1b668e1b1762dee, 0xb16a89d0b15ed9fc, 0xb08f1d32b0726abb, 0xb06fcd24b06725d2, 0xb05a80f6b02b7d9d, 0xb017f0d9b0061724, 0xafa79413af960fe8, 0xaf7d1326af710544, 0xaf4a2592af48e035, 0xae33a3faae24c80f, 0xadf65235add7efb8, 0xadd2af21adcb63ed, 0xad911e87ad7f7aa3, 0xad6b277ead5d4a96, 0xad5a7cc4ad46e6cc, 0xad0c24cfad06a538, 0xacc2a91cac9ad138, 0xac9899abac8e467a, 0xac5527edabdce4ea, 0xabcf01f4abaf09a9, 0xabaa060fab8918ba, 0xab4a69c3ab4470b9, 0xab37f8d3ab00e63e, 0xaafb2376aacded6c, 0xaa86f492aa839f08, 0xaa361117aa3250b6], fw [0xbbafce09bb9cc80d, 0xbb950f10bb6ae7b3, 0xbb4b115abb18fbfd, 0xbaf1747dba78c59d, 0xba63e976ba488246, 0xba14a5b1b9dd509d, 0xb9634fe9b9442695, 0xb9374ff8b8ef99a3, 0xb8edb298b8cfb91b, 0xb8c7cab4b8bf6a88, 0xb8b8d8d0b84bda68, 0xb82d3844b82bea8d, 0xb8267e08b7a7a018, 0xb77b9e6ab735ee69, 0xb726ff0db72677e8, 0xb720112fb71ad8cb, 0xb6d4876bb69f3cd7, 0xb69b78feb67f0597, 0xb67bf3afb66e57b4, 0xb66018b8b65f81da, 0xb626fa5ab602d930, 0xb59ea6e2b58ca240, 0xb56c2939b51ad543, 0xb4f893b0b4f7b706, 0xb4e36aadb4dca168, 0xb4dacf77b4d54b0a, 0xb4936d18b4825e84, 0xb47a9219b42c824e, 0xb4214a77b416d1cc, 0xb413e1eeb3e8c2f7, 0xb3cbe709b3a3bc00, 0xb37b75e9b366a5f6], fw [0xc5d5b177c59bd7af, 0xc58e71a8c57d7add, 0xc56f2fa9c56a9b7c, 0xc55d040ec53346f5, 0xc53299cec4f411db, 0xc4cd5358c48cccc0, 0xc46057b1c45f4903, 0xc4384d28c418d9ef, 0xc3fe3fc6c3e80116, 0xc3ca5b19c3c3bc8e, 0xc353f690c34080c4, 0xc32ee925c2cbf1a6, 0xc2b5da78c2b1df1c, 0xc257e160c24e955d, 0xc2156783c1fecb32, 0xc1dfa892c147d523, 0xc1311b6bc1292edb, 0xc122efcbc11df192, 0xc1119030c0ee5652, 0xc0d10058c0691aea, 0xc00b691bbf870b54, 0xbf57c52dbf5427ea, 0xbee29c87bedceb34, 0xbec83709bebe8ea0, 0xbea56581be45637d, 0xbe354993be07099e, 0xbdd7d11cbdcd86d6, 0xbd6c8717bd458b0d, 0xbd3f24f6bd220e65, 0xbcbfd3d2bc8d1773, 0xbc88c26fbc687bab, 0xbc39c4bdbc014c02], fw [0xce915bf3ce44525d, 0xce3bdeefce1e0455, 0xce0dd6b9cdf5d9c5, 0xcd9e0e6bcd5a05c6, 0xcd2b93c4cd0d4695, 0xcd0c69ebcd0bc3df, 0xccfe73a6ccc98d1e, 0xcca6f73ecc8894c1, 0xcc4c728bcbfb5ccc, 0xcb9028cecb7c31b1, 0xcb6b8d59cb621b46, 0xcb53ba76cb52bb24, 0xcb2b48dccae422ed, 0xcad81a8fcad4accb, 0xca386f79ca27ec35, 0xc9d1224ac9c9afe3, 0xc9bb11d1c9b9ee3e, 0xc9932b11c969c699, 0xc95bc3dac8ea159e, 0xc8d587a7c8d03dfa, 0xc8cdfac7c8b518c7, 0xc88e5c20c8848009, 0xc87a8f60c86e1571, 0xc8457b4fc8408de5, 0xc7e9b4d2c7c482e1, 0xc7bffc15c77f8861, 0xc77a3b19c765fe5b, 0xc737c8a5c72e4333, 0xc70ffcd6c6a7a881, 0xc69b5fb4c676e164, 0xc676848bc64ddff3, 0xc64856dfc6273de6], fw [0xda791057da772a9d, 0xda58ef7ada169f4c, 0xd9feb607d9e4c7b7, 0xd9e352c7d9b9ddcf, 0xd95c4119d9325b8c, 0xd9230783d8c39343, 0xd8a6901bd846cb65, 0xd84069c0d7f17630, 0xd7d80cedd7a26686, 0xd797a840d76e6f86, 0xd74e08fad7225045, 0xd71e09b6d6e13809, 0xd617b6b9d6089402, 0xd5eb4cbad5e7b7e9, 0xd5dee1d4d58b61c9, 0xd58139fcd57f4c43, 0xd54c1e07d4eb090f, 0xd4ba3058d47bf3fe, 0xd472f238d44e77a2, 0xd436bbebd41cce42, 0xd3d7db02d3d58f44, 0xd3609e2cd3133a19, 0xd30e0ba8d3020fb5, 0xd2f138ebd2a08c6b, 0xd264c46bd25d352b, 0xd22c26cfd199661a, 0xd183dfa4d0c03ee4, 0xd0bbcf98d0aba108, 0xd079b7afd070b383, 0xd0645667cf4aa14e, 0xcf14cbc9ceef4f05, 0xcee93a50ce93b87c], fw [0xe417032fe408712c, 0xe3df6a63e3b6374e, 0xe3839b76e36d9ea0, 0xe3676e09e3555fb9, 0xe34465e6e2e26f36, 0xe2c97ef8e2c62288, 0xe2a87471e295dffb, 0xe284b0b8e27b2e3c, 0xe22eac6de1b5a395, 0xe12f6218e1159702, 0xe102dbe4e0f938ca, 0xe0f2cd1de0d24937, 0xe05c9721e04bba0c, 0xe008a5f5dfef3bbd, 0xdfd0fb34df503ede, 0xdf4afe8cdf24afbb, 0xded9ae41de6774bf, 0xddb4f581ddaa75e4, 0xdd9d0364dd86771e, 0xdd495c51dce5c2df, 0xdce2063ddc934be6, 0xdc84bc23dc79fbf7, 0xdc7725c7dc5e671b, 0xdc34ea27dc12f2ab, 0xdbf3b780dba7a259, 0xdba3f42bdb865826, 0xdb81b664db802c6f, 0xdb7092efdb6888b5, 0xdb402ed4db2835d2, 0xdb148190db017fa8, 0xdae4c77edaae6f73, 0xda836087da813c77], fw [0xed0de4dfed0942d2, 0xecf551dbecd7ccd3, 0xecd1269fecbf1c9b, 0xecb91f2cec899a6a, 0xec611739ec5ba211, 0xec44d33cec1d652a, 0xec129495ebf5f46b, 0xebee853eebc006d4, 0xeb755111eb6447a1, 0xeb36a00ceaf8d2ee, 0xeacace11ea75bef6, 0xea0d18fcea09a977, 0xe99dcd57e9860460, 0xe9425f1ce91be436, 0xe90f2e73e8d728e5, 0xe8c053ede88de1b0, 0xe86d152ee8691bfe, 0xe85d853ae8506576, 0xe83e5e11e8331578, 0xe80bab1be7ffea53, 0xe7ccf2c6e7cb4a80, 0xe7b099f2e7a63510, 0xe7741290e76401e6, 0xe75a8fbde73cadbb, 0xe701e9ace65a194d, 0xe6590542e6152c7e, 0xe5fa493ae5f1c7b5, 0xe56eb8abe5555f31, 0xe54046a9e50a5d0d, 0xe4ef97bde4d9ce24, 0xe4bbaa23e475c0e9, 0xe439fae8e43496d2], fw [0xf536d266f50c8b01, 0xf5066180f4d61500, 0xf4ae9cc4f4a7fecb, 0xf49ae386f492dd85, 0xf491a3a5f43e22a2, 0xf4116328f40c73cd, 0xf3d4f88df38d6d26, 0xf34b32bbf32f7998, 0xf313d1c1f2cfafad, 0xf2c77170f2be093d, 0xf2af2e95f261a475, 0xf236ec78f208cda3, 0xf1ea171df1aa147d, 0xf16be412f1335e8a, 0xf10fa24bf0c9cfc1, 0xf09155e4f04a0b23, 0xf03fd07ff032b088, 0xf022ce19f0180529, 0xf015556af00c4b5e, 0xf0003756efd92252, 0xefd2f392efcdc869, 0xefbf0a65efb7196b, 0xef8555ddef4b09bb, 0xeefe6b39eef1327b, 0xeed91045eed16ae8, 0xeeb87d44ee88aa1d, 0xee6d0401ee67325c, 0xee5c3ca2ede67c63, 0xeddcbf33edc6cee0, 0xedb59076ed9f7fe3, 0xed963888ed7b64a0, 0xed74d76fed72d150], fw [0xfecad59bfe880537, 0xfe600db5fe48cfa1, 0xfe300609fe147085, 0xfdd08db8fdce07b6, 0xfd55f4f4fd538471, 0xfd4af03bfd49ca1f, 0xfcc5897cfca48dd5, 0xfc8b5f89fc6b4e5e, 0xfc2fd217fc2b0cda, 0xfb4fc5aefb1a4769, 0xfb0cb8d8faf1d607, 0xfadf5d99fa6c7541, 0xfa69d3a2fa186b89, 0xf9d8b35df9ca567a, 0xf9c8c659f98bd31d, 0xf98bb861f964b7f3, 0xf959ed84f94fa484, 0xf93c6af6f9215dc9, 0xf90f7ee6f901133b, 0xf8ad3ec5f8a98461, 0xf8956cc0f8622c8d, 0xf8606cf1f833046c, 0xf82b9c3ff81bf742, 0xf809c360f7e40ef0, 0xf7a30969f7268090, 0xf6fe3393f6c6604c, 0xf6bca3eaf6ba2f05, 0xf6a9d441f668870c, 0xf6104903f5e24e32, 0xf5dc1970f593a2aa, 0xf591dd12f58394c4, 0xf5647486f5527e96], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffe3edff, 0xffe1a5abffd72024, 0xffc61651ffc54cd7, 0xffa1ba61ff4db88a, 0xff23b461ff1bd5c7]]
def HTl7 : List ℕ := [fw [0xe237d430e0ae030, 0xdb1b1800d8878c6, 0xd6c47a00bf3b8c4, 0xb97ebc70b645f8b, 0xb444ff50b2927df, 0xb165c170b0736ee, 0xb05e6c30abdad3f, 0xa58a9c70a4283d8, 0x990a946093a5228, 0x91dc12108e7c8d8, 0x8c8ff8b088d49db, 0x860d1d60838a730, 0x81a7264079fbab0, 0x79403e2077cdf1e, 0x75cd7ef0736ea97, 0x6941573066d1969, 0x5b050cb05413636, 0x51ea08c04eae497, 0x4b259f30459160b, 0x455de1004408a59, 0x43b8406042d8ca6, 0x37219680371fe17, 0x33db9c2031cf8a8, 0x307a62302f4b291, 0x2bb70e90245c0e1, 0x238ea7f022aab43, 0x21a0876020252f6, 0x1cc0ca1016f5452, 0x14187bb0136ccd2, 0xe3c67800dfff76, 0xcfb62000a911d3, 0x857a49007fd83c], fw [0x19d4ba0d19a1460b, 0x198e7fd419891e71, 0x195f1cb5192b1736, 0x18f8795d18ebc9d7, 0x18dfb5d118497aa2, 0x17f42a6417c28e68, 0x17630ea81744c7ff, 0x173583a016f377c1, 0x16d8151f16bdcfb1, 0x16b00744169544d2, 0x167989fc16324539, 0x16149c5c1602079f, 0x15b90e9515a0f4e9, 0x1537bead151c9fb8, 0x14e3d82414b11b6f, 0x1466eae413c4eb3f, 0x13a68e76139fac4b, 0x1373037313388d66, 0x132c192312d9a666, 0x12b7b68d12a18f17, 0x1276a781124fbdfb, 0x118a90d011865703, 0x1132691f110b28d1, 0x1102a46410be32a5, 0x10baf1e0109c2c73, 0x103d2dc91032b144, 0x1003e4530f9c9f38, 0xf2b642e0ed185c5, 0xecd64920e921f85, 0xe84926a0e7d150a, 0xe3fd6170e3e4dce, 0xe3d70990e33060e], fw [0x2682bac826806567, 0x265a74b125f499f6, 0x25c3053a25a7cd21, 0x259eb423259eac9f, 0x259d63912510d54e, 0x24f888eb24cc171a, 0x24b33980246c1391, 0x24498898243c0fec, 0x23bdbcc923ac9eac, 0x238bacf323569ddd, 0x233d5191232e3e72, 0x231b1bb522f1b73d, 0x22de31af22d925db, 0x22bb1b4b228692db, 0x227b2079225736bd, 0x2229245a21eb219f, 0x21c3fd9f218feaf4, 0x20fd1c4c20cd2e6d, 0x20af8ee020ab49f8, 0x20a6bf67207584bb, 0x2073efdd202f9925, 0x20248ae51ff22cc4, 0x1fe3c43d1facea3c, 0x1ea8c8581e8eda93, 0x1e7404d41df3d616, 0x1da3825a1d89ddf6, 0x1d5700d11c9b4ee0, 0x1c6a90f51c234eac, 0x1bf4f6cb1b73fe1b, 0x1b654af71b526ca7, 0x1b31ab8d1b096576, 0x1a5a73c61a4d9d64], fw [0x357ba824352ea282, 0x344f47583401ee93, 0x33b02b5033a2efe9, 0x3399ac85331e185b, 0x331548b332aaf91e, 0x323f5f30323326b2, 0x316d263831333977, 0x30effc1730a30e63, 0x307c188c305e2d87, 0x2f66d2782f289bca, 0x2f082aa62ef50214, 0x2ec43b342e524e9c, 0x2e294f412e0ead26, 0x2da845f82d6f8348, 0x2d06f8bf2cf88b09, 0x2cc22c662cb6d92d, 0x2c6bf4422c647a6a, 0x2c465a322c03e5bb, 0x2bf3389f2bf30bfb, 0x2bae26cf2b8d03af, 0x2b3754212ac8c15c, 0x2aa8f5862a92eadd, 0x2a3e10162a2dbcdf, 0x29fcbbaa29f9d793, 0x298fdbf42971129b, 0x28b0df5828ac5af9, 0x28a4cb272861194e, 0x2844ef4528013c9d, 0x27eaf73127bba030, 0x278ddcff272c9918, 0x2713513a27099c5c, 0x26e21777268828da], fw [0x42fa2da1429d9519, 0x429c91f5425f0f52, 0x423c7337420a0ff0, 0x41ece0cb41d77193, 0x41c5a46441bf22e8, 0x41bd5f5641a64007, 0x41a48ed9413737e4, 0x412946e940d9c963, 0x40d5563b402f084b, 0x3fe5e2a13f7973fe, 0x3f38470d3ebdabec, 0x3ea56e673ea31d45, 0x3e9fe4f53e8ae63c, 0x3e6f27963e40376d, 0x3e068ea73dd4a06a, 0x3da1ab343d5abe16, 0x3d0d3bd03c872187, 0x3c1f74c33c02d712, 0x3c0047343baf3cc2, 0x3b8d54a33b50516e, 0x3a5939e13a325e70, 0x397a5e7c3911cf31, 0x38ff410838c4bbf5, 0x38ae0cfd38a3c7e1, 0x38886b1b3884a9e7, 0x38499a44383f24dd, 0x37f93a4f37dc6816, 0x37b7da8e37794429, 0x3774f9ac375c1c25, 0x3734d77b37044d8f, 0x36d3cc6535f56d08, 0x35b58b7535a7f29e], fw [0x50b9ca13509d1e00, 0x508fb537505f338a, 0x50140f3a4ff077b0, 0x4fe4d14e4fad7d38, 0x4f7c1bb04f58fabf, 0x4f505ccc4f2fe3c5, 0x4f13e8ef4ef6438c, 0x4ee87f4a4e92d90c, 0x4e8e52244dc75814, 0x4d35ca184d3566e5, 0x4cf59e144ce89fec, 0x4c9bc2654c655ee8, 0x4b7583df4b699fa6, 0x4b0711954af792b5, 0x4ac8f6814a2fe753, 0x49c036d149b5e5c1, 0x49877ae9496a7225, 0x48be09804888d8bc, 0x485e4b0b485ac2b3, 0x4808aa7b48000a04, 0x47f88fd347f4f4a5, 0x477db65b4728398d, 0x46d8ee194671587b, 0x45f99c8b45ed17d8, 0x45cb7ec5458985ab, 0x458210194579a61a, 0x45335fd1450b19ba, 0x44748a6b4462de6c, 0x444f51a8444c3d6e, 0x443321184407eb84, 0x43c2d9b443aee075, 0x4341ac0d4335ffe0], fw [0x5b302a555b1f88ba, 0x5b0433b05ab144da, 0x5a8d0e025a5fe1cb, 0x5a398e8559f3854a, 0x599464dd5946689b, 0x5909deea58f1b92d, 0x58e76355587407cb, 0x58710b425852c63f, 0x584f5c0f5838b836, 0x582b038558075b08, 0x580759a8575be376, 0x574cf9f25726671b, 0x5704990a56fa3f4d, 0x56e7dc8556b7d02a, 0x564ef00556170961, 0x55bcf59f55b20a45, 0x55818a4d55687c3a, 0x5533f3a154c1e55a, 0x54a07bb9549bd46c, 0x54564d345444c08f, 0x541789f7541431a6, 0x54061d4853f60da5, 0x53f3a90253df7747, 0x53ad095d5389f98c, 0x5338b99552ca6ca2, 0x52b2939c52b245e0, 0x526caa6252478cf5, 0x522dfb6b5229fd54, 0x52210e4f51ffe6fb, 0x51f1e2b751a3e7e6, 0x517cebdc5113f3ed, 0x50e3cbbb50c0233e], fw [0x66f4383f66ec25f7, 0x66dd6ceb66a4555a, 0x6658e9e066004239, 0x659d42a06580dbb3, 0x656d050664d2dea4, 0x64b47d8864b1187e, 0x64adee94649bd51b, 0x647bcb0f644e5304, 0x6346d74f63138375, 0x63118bdd629e092d, 0x628059b5622950f1, 0x6225278961f00296, 0x61428ace6104cfbd, 0x60f1fdbf6086ff9c, 0x6071d5b86018da88, 0x5fffb3235fece3a7, 0x5fe6f0265fab5c5c, 0x5f85e5565f6d67fa, 0x5f6899325f172d1b, 0x5f04536b5efc31a6, 0x5e5cef7a5e5c88b6, 0x5e2993d85e1373c7, 0x5def7f5d5da14aa1, 0x5da127685d80bb1a, 0x5d6e61b85d1fcc9f, 0x5cd9e3655cd0bc38, 0x5cbe53a45c650328, 0x5c64048d5c440c42, 0x5c1eb8175c1b9bec, 0x5bee2d3b5bb8dcb2, 0x5b8a4ec55b67f34b, 0x5b62f0055b5baa55], fw [0x7376f19d73110f10, 0x7306634073026bcf, 0x72e1ddd072b61eec, 0x7294ae417273ba76, 0x72642af0724d2a4a, 0x711dba1a70daa25d, 0x70d78cfd70ae8696, 0x70a2d6476f678ef6, 0x6f1e51816eeb965a, 0x6ee868ac6eddf4ca, 0x6ecf61c66e90f8b4, 0x6e73165d6e2bbc46, 0x6e099fc86e0189b0, 0x6dc48df86d9b958e, 0x6d9a22ee6d95a973, 0x6d7d2f1f6d234d01, 0x6cfaf4126c619705, 0x6c52c1516c194594, 0x6bf5ac156ba6431d, 0x6b961eb56b960ef4, 0x6b8db6736b65705c, 0x6b48da646b0b9531, 0x6a815d476a09b61b, 0x69db0e3169b89acb, 0x6975a4a8690aa301, 0x68f72e3868ebbc01, 0x68d4d62368b354cd, 0x6870dbda67ff997b, 0x67b513c8679cd6ce, 0x67650fb1675f27cb, 0x670ef01466fc1838, 0x66f9432566f5ff9a], fw [0x82261fcc82207f01, 0x82142002820bc77a, 0x81f6d0048159c1a1, 0x814eae368140a3a1, 0x8127bc72810ccc6d, 0x80d8239f80c807b2, 0x80b58a7d80444b96, 0x7fbb3b757f8ce36a, 0x7f3f960e7ee23fd7, 0x7ece950a7e9d88b0, 0x7e193e3b7ddfad22, 0x7cda80af7cc5cb63, 0x7c430bea7bfbe1e2, 0x7be142147bce9572, 0x7bc13b327ba175bf, 0x7b15a8317a9ed244, 0x7a6dca417a13f2ed, 0x7a04b57b79be7e52, 0x797ccb817967b911, 0x79337793791a933c, 0x790d74f678ea338e, 0x78ce3e5a782f92de, 0x7816cb3277cec318, 0x77a4ff6f777bc6b5, 0x76d47c927687b8fe, 0x75ec390375d26c82, 0x751fdad87512ca88, 0x7509aa06750860f8, 0x74da100e7425e55e, 0x73e877a773dbb483, 0x73a70d53739cce7d, 0x738436d373838d61], fw [0x92066719920099bf, 0x91812aee91750d57, 0x9166c3f590fcea4b, 0x90eba88c90e5f552, 0x908dbbc0907b76c9, 0x9060b632902b7e17, 0x8f9f03458f90799a, 0x8f54d6588f1fc65f, 0x8f13ae3a8e28a953, 0x8e106bce8d1e3105, 0x8d1d78be8d0ca89b, 0x8cf334248cef6cc2, 0x8cc5bb7d8cac4cea, 0x8c4c9f648c356fc0, 0x8c2ae4708c1916ed, 0x8bd821088b6d39b6, 0x8b25c1f58b112105, 0x8aaa68d58a909015, 0x8a8373728a722d98, 0x8a55107089ebb7eb, 0x89a87c0588cc4ef5, 0x8890c13d88731af0, 0x8816da9e88128cb5, 0x873fd9e286ee7f8e, 0x869fd4e28665b8d1, 0x863ec9cc8636c482, 0x85fe5a628573673a, 0x850fa6f784bc8d7a, 0x848a1f618464572f, 0x8453d4f78397f904, 0x83526aa482fb4e05, 0x82ca945d8248e1da], fw [0xa0b317cfa0ade822, 0xa0647b199fb7fd07, 0x9fa8ce0a9f9b408d, 0x9f8a6bcb9f863514, 0x9f19db929edc87da, 0x9e9786199e6ab841, 0x9e537cb19e2b5105, 0x9e21f14a9e0c2b40, 0x9e07d3e99de394f4, 0x9d9d86c39d10d17f, 0x9cafb3489ca0cd10, 0x9c84c82a9c54922a, 0x9b7c8d529ae188d5, 0x9acc73c19ac4bd90, 0x9aa74e1a9a720efc, 0x9a57153b99c22e02, 0x99b0e6cf997585a0, 0x99576f419929aab4, 0x9901649d98967c82, 0x9886862d98459c8b, 0x982d708a98114233, 0x977ee36396f07884, 0x9676d130964cdf8f, 0x95b7f80e959ffc6f, 0x952d82c7952b1ad1, 0x94d014469499221e, 0x9483118b9457becf, 0x93ffa53b93ba4f0f, 0x9379c0ab934f72ed, 0x9335b6de93080069, 0x92dfbff092d68a67, 0x92cbf3239292215e], fw [0xace88560acc2a91c, 0xac881e23ac64409f, 0xac61cd6dac525d41, 0xac214e68abcf01f4, 0xabaf09a9ab8918ba, 0xab6f0b52ab18eb3c, 0xaaf08a30aacded6c, 0xaac9bbf6a9a48bec, 0xa995ddd3a9950804, 0xa98ede81a96e4fe8, 0xa96cc1eda969eb45, 0xa93cc77fa9119d30, 0xa8dab3d9a8cf3367, 0xa8b0f9dba87e342b, 0xa8791189a8768c99, 0xa8210ceaa7a15e43, 0xa772586fa75bd5d4, 0xa7286dc9a6d55609, 0xa6c77fa7a6a8de7f, 0xa6a111fda690fc04, 0xa6862766a602e7ac, 0xa5db4a72a598e017, 0xa58701e6a577fe88, 0xa5439f5da53b7196, 0xa526a63ea51397b1, 0xa4f8e0cba4da169e, 0xa4b2c307a371eac6, 0xa3711aafa323ca56, 0xa2f6a70ea2f3f5e4, 0xa2c366fba2a542fa, 0xa233920aa1ac1d1a, 0xa195d5f8a0c96252], fw [0xb80d2630b80835ef, 0xb7e4e019b7ccafec, 0xb7abcc9fb77411f1, 0xb7293b40b7291807, 0xb726272cb720112f, 0xb7143bcfb709ce58, 0xb67f0597b658acd7, 0xb63952ffb5d3f400, 0xb5ceeecdb5a6a8b6, 0xb5a36d94b58ca240, 0xb566e1d2b54573ee, 0xb5277639b4eae0a4, 0xb4e6ed0eb462ac6b, 0xb44ee6a3b414fea1, 0xb410fe43b40700ab, 0xb3b38fc2b395bc9d, 0xb37b75e9b363b2dd, 0xb35b07f8b337706e, 0xb2e9bdabb2659990, 0xb1fbf86ab1f60ca4, 0xb1f357f3b1d2c6e0, 0xb175585fb14d270c, 0xb1161782b0eb1730, 0xb06fcd24b05a4f70, 0xafc550b4af38150c, 0xaf115b3baf0317f6, 0xaeb006e4ae562cae, 0xae33a3faae301860, 0xae17ca0cad5a7cc4, 0xad34f9fcad2deab6, 0xad0c24cfad02a414, 0xad0050f7ad0029cd], fw [0xc57d9cb4c56e2c10, 0xc549ace1c5371eb8, 0xc515b5e5c515462b, 0xc4e4975fc4d0ed40, 0xc4cd5358c4c048cb, 0xc4721de2c46bfd2b, 0xc4671026c43b7645, 0xc3fe3fc6c3bd921a, 0xc34e2298c2d721a9, 0xc29cb09dc26dab9f, 0xc1ffeaabc1bad8db, 0xc1837beac18174d2, 0xc17f5ab7c122efcb, 0xc0ed69dec0c7b3d8, 0xc092e710c0534930, 0xbf9c8e00bf9904e5, 0xbf229985bf1703f4, 0xbec189febead1e1f, 0xbe9ee400be604979, 0xbe597313be274901, 0xbdcd86d6bdc0b9bb, 0xbd6c8717bd6b871d, 0xbd38729abcc9fb0a, 0xbc8cabb8bc6726bd, 0xbc2cee5bbbd4e57b, 0xbbb47f2dbbab5eab, 0xbb5be780bb053af7, 0xba9c9851ba2d325b, 0xba1fd541ba14a5b1, 0xb9ff4ba4b9c7d6c7, 0xb9a0cb27b9922dde, 0xb84cfdf5b849c108], fw [0xd2472e59d226362b, 0xd20f891ed1b57e0c, 0xd19ef542d186421d, 0xd0d8895ad0c49bb9, 0xd0aba108d09abc1c, 0xd087e0c5d008f6f6, 0xd007eb50cff992fe, 0xcfb81f61cf7429a2, 0xcf5071cfcf3dcaec, 0xcf0bf314cefc28db, 0xced0118ecea7cb77, 0xce951d27ce6d5fbc, 0xce44525dcdbb5b9b, 0xcd39a82acd305174, 0xcd2b93c4cd09454b, 0xccff9389cce07e71, 0xccd2840dcc1c9ee0, 0xcbe3f64bcbe3a549, 0xcbab3e6ccb709847, 0xcb04c9e4cb03c8ba, 0xcafb70c7ca8d8802, 0xca2e5b8aca10ab4f, 0xc9d405acc9a56de6, 0xc974b865c9360f82, 0xc913590ec8ef7f95, 0xc8c69281c8b38fe4, 0xc7a2fea6c795ce49, 0xc779d844c7752ba8, 0xc725fb1bc714795f, 0xc70ffcd6c70615d5, 0xc6f1bf8fc647d13d, 0xc630360ec58c59fb], fw [0xdfc4d6abdf775064, 0xdf067274df007a77, 0xdeb6c73fdea52ec4, 0xde80097cde601cf4, 0xdddbc596ddc5f5db, 0xddbb89c4dd924f99, 0xdd503d1add4bdbc1, 0xdd068d47dc41d219, 0xdc3a3e01dc1636c6, 0xdbe14c8adbc3b85e, 0xdb7626dadb4aa239, 0xdae6e499da8eda27, 0xda5c03b4d9e8b673, 0xd9be6ef7d9a60856, 0xd99f151fd922de24, 0xd90c6ad6d8b76e8c, 0xd850a2c4d8415fe9, 0xd7d1300dd7ba558d, 0xd7b2f213d7aa7f10, 0xd745649cd7225045, 0xd707e2e2d6f427e8, 0xd66a2b3cd5ed49d4, 0xd5c64cadd5641d65, 0xd561ba8ad5483c14, 0xd544f919d53c4a90, 0xd514b86dd504623e, 0xd4fd6952d4a76883, 0xd48b9301d441a140, 0xd3b01e49d3af1271, 0xd3979217d386b9d1, 0xd35d401dd3135174, 0xd293d393d26b47fb], fw [0xec44d33cec23bb6d, 0xec019507ebf845f8, 0xebc3f9edebc006d4, 0xebb1372deb832916, 0xeb752e46eb5a3516, 0xeb3a6140eac76104, 0xea949b54ea7851c5, 0xea017bd8e9d5748d, 0xe9b3a827e985c28a, 0xe91be436e8e35ed4, 0xe8795c6ee86aab8b, 0xe85d853ae82aa230, 0xe8000500e7d1bf4b, 0xe7ccf2c6e7bb0def, 0xe7b4c40ee7b099f2, 0xe791456ae78f7752, 0xe788dc87e74488b2, 0xe706561be6ccd54a, 0xe6bc7e5ce6b192a4, 0xe610aab8e5d49003, 0xe5d0bda6e5b05669, 0xe55d0ed8e48ebe95, 0xe43151c5e3b8c775, 0xe3b468bce2ff30e3, 0xe27ae66ee262ab84, 0xe22a83d9e2110ba2, 0xe1b5a395e1763159, 0xe146d549e13042bb, 0xe126ea63e104327a, 0xe0f0e0b9e0e36627, 0xe0c7ca81e09e5457, 0xdffbd50cdfc7516a], fw [0xf86f1400f81bf742, 0xf81af9eff7fe61a2, 0xf7e40ef0f79a5a21, 0xf738329af717c010, 0xf70147cdf6fa3d78, 0xf6ca70c0f6b7f51b, 0xf69567abf628bdaf, 0xf5f0787bf5c86c28, 0xf5c55511f59d0814, 0xf4bc0615f4ae9cc4, 0xf491a3a5f481a8e7, 0xf476c161f4287495, 0xf4125f93f3e8e13e, 0xf3df05daf3c547f2, 0xf3bfda4af3843a25, 0xf36e09e3f339dab4, 0xf2d9ebc2f28dea73, 0xf261a475f24aeb9e, 0xf20d8d97f1ea3d32, 0xf1774f0ff1380dd0, 0xf110e5bcf0f3049a, 0xf0e961b4f096d442, 0xf07ae535f05ca30f, 0xf03fd07ff0346cac, 0xef826100ef4b6125, 0xef3917aceef1327b, 0xeeb4cd37ee84d8f9, 0xee68c46aee67325c, 0xedfba31cedef6e90, 0xed941daaed7898a3, 0xed72d150ed703f69, 0xecd1269fec5541b5], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffc54cd7ffac94af, 0xffa42a37ff9a7786, 0xff5f64fcff2354b8, 0xff20d0b6fee91a9e, 0xfec36235fec006d9, 0xfea95f5efe85cc39, 0xfe0d4b10fde942e8, 0xfd561291fce0da13, 0xfc8f18bdfc6b4e5e, 0xfc558b6bfc1b67ff, 0xfbe08b96fbb73250, 0xfb20445cfabdca8a, 0xfa63651ef9fb8e5f, 0xf9d65bd5f9cfed5c, 0xf9ab8d59f979ce85, 0xf9521160f93f7f30, 0xf932d1c2f920db76, 0xf8fc8d7ef8e4b9be, 0xf8dc7d66f889f739]]
def HTl8 : List ℕ := [fw [0xe0c7ca81dddbc596, 0xcf7429a2cea7cb77, 0xcc1c9ee0c8ef7f95, 0xc57d9cb4b9a0cb27, 0xb7291807b658acd7, 0xb4eae0a4b1fbf86a, 0xad34f9fcac525d41, 0xa96cc1eda87e342b, 0x98459c8b93ba4f0f, 0x91812aee90fcea4b, 0x863ec9cc7c430bea, 0x7816cb32777bc6b5, 0x7509aa0673110f10, 0x6cfaf41269b89acb, 0x68b354cd64b1187e, 0x5617096155687c3a, 0x526caa6251a3e7e6, 0x50c0233e4f505ccc, 0x444f51a83f38470d, 0x3c8721873c02d712, 0x38ff410838886b1b, 0x36d3cc652ec43b34, 0x2bf3389f2bae26cf, 0x298fdbf4265a74b1, 0x24f888eb20fd1c4c, 0x1d5700d11b096576, 0x18497aa216f377c1, 0x16149c5c14e3d824, 0x109c2c730ecd6492, 0x69415730455de10, 0x31cf8a802f4b291, 0x238ea7f00e3c678], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff20d0b6, 0xfec36235f81bf742, 0xf628bdaff3df05da, 0xe7b099f2e5d49003]]
def NB : ℕ → ℕ
  | 2 => 1
  | 3 => 1
  | 4 => 2
  | 5 => 9
  | 6 => 29
  | 7 => 20
  | 8 => 2
  | _ => 0
def HB : ℕ → ℕ
  | 2 => 0x88ff3158
  | 3 => 0x96997a0
  | 4 => 0xd8fceba1011d284e
  | 5 => fw [0xfefe560f, 0xdefe0f4fc2a900a2, 0xa35f24e37ecb15ba, 0x5c35cd063fd555ff, 0x1dbeabda00064172]
  | 6 => fw [0xff1bd5c7, 0xf5527e96ed72d150, 0xe43496d2da813c77, 0xce93b87cc6273de6, 0xbc014c02b366a5f6, 0xaa3250b6a286e07d, 0x985272ed9004af1d, 0x86d204a77e6a374b, 0x75bdddb06b6f3324, 0x6489a4f35b67ecf4, 0x528ad996496bbbe2, 0x4101f1bb36c73466, 0x2cc9cf4722e408ea, 0x195150f6122cf948, 0x8f7ce9f00723824]
  | 7 => fw [0xf889f739ec5541b5, 0xdfc7516ad26b47fb, 0xc58c59fbb849c108, 0xad0029cda0c96252, 0x9292215e8248e1da, 0x73838d6166f5ff9a, 0x5b5baa5550c0233e, 0x4335ffe035a7f29e, 0x268828da1a4d9d64, 0xe33060e007fd83c]
  | 8 => 0xe5d4900300e3c678
  | _ => 0
def HT (s b : ℕ) : ℕ :=
  match s with
  | 2 => HTl2.getD b 0
  | 3 => HTl3.getD b 0
  | 4 => HTl4.getD b 0
  | 5 => HTl5.getD b 0
  | 6 => HTl6.getD b 0
  | 7 => HTl7.getD b 0
  | 8 => HTl8.getD b 0
  | _ => 0
def PTl2 : List ℕ := [0x92320004321]
def PTl3 : List ℕ := [fw [0x1224000362410030, 0x241002f241002f33, 0x2001122000043200, 0x13200020340000, 0x4241000620300122, 0x30000b231003a310]]
def PTl4 : List ℕ := [fw [0x8341005432000, 0x2e241015925100a9, 0x3340096241009b32, 0x4011164000b13320, 0x15920400cd31201d, 0x1204008d21401d12, 0x500b13120111b03, 0x159203006630200, 0x730200a93300185, 0x351005b312000b30, 0x1017b23100543310, 0xa53140086224009, 0xe240015123000232, 0x4100053210082240, 0x173241007131400, 0x453310054321006b, 0x24001182300119b4, 0x64223007a2500, 0x4a3030118250007, 0xe220006d22500103, 0x24000b314005b302, 0x93324000a35100, 0x3132400592250018, 0x32000a333100d620, 0x5006833100252040, 0x6034100c231400a, 0x82400076350007a2, 0x30007d2240046223], fw [0x25, 0x203018622000e3b0, 0x1007521300e63140, 0x2c314001824100d, 0xe314006831200322, 0x31004b2540094312]]
def PTl5 : List ℕ := [fw [0x3be226034f34002, 0x3e22100a1321060d, 0x72000ad351007d22, 0x600aa34101832140, 0x53d3210066221023, 0x361000e22002ac2, 0x30015e352006d213, 0x13330401bb25102, 0xa524201333210582, 0x214005e216021b36, 0x14d232042a3410, 0x29225000c3304001, 0x3313003f226013b3, 0x51065b20301c9202, 0x52a242023031502, 0x7522000d3312000b, 0x7400261230026524, 0x30264243022f2030, 0x3513210259252000, 0xf3320451320052a2, 0x400ac3310326226, 0x67f30504bf33105, 0x69215060d7500077, 0x714060db0401a523, 0x100bb750018c2310, 0x6201034f350032, 0x432001c9213050ea, 0x4204d02050472320], fw [0x439331003731400, 0xbe330016e206052a, 0x22100bbb51014034, 0x2016620601652260, 0x4324200bba43025, 0x43410125203021f3, 0x5100c3260020a314, 0x16122101b331403, 0xa241012e22100bc, 0x314058620200bb73, 0x43eb2401242260, 0xbb6350122216036, 0x1240066720301a93, 0x1402f82410264250, 0xd6214010420604, 0x2a36102bc6150220, 0xa5102ad212012434, 0x53025000ee2060, 0x13800000ea203032, 0x925305f024100d0a, 0x2006022002ac241, 0x316240031525002, 0x80212030b24100c2, 0x20600b5216030022, 0x1231005166300, 0x2f7242018b313009, 0xf216022c20500c83, 0x41009c21602d6240], fw [0x4fd24002fd21302, 0xa33101162400410, 0x361064c330046120, 0x6048925304682030, 0x45ab41047f253018, 0x3232000622103ab3, 0x401eb3030240340, 0x71230012521301, 0x6d350020822603ab, 0x35001e62130077a2, 0x300c3314060db030, 0xc836100fa624005, 0xb221040774102813, 0x2401de226064d303, 0x111202015e31401, 0x38a2300642100077, 0xa03029f232045622, 0x100ad36100aa3610, 0x1bf226008a32300c, 0xe231028135103693, 0x5051b2100447310, 0xba12024631405, 0xe4a4103e52530667, 0x204013863400a136, 0x3b321601386230, 0x184204001330303d, 0x9241039335201386, 0x24062220401b8205], fw [0x32f216009f23201, 0x8422503fc23004a7, 0x205056d24105c731, 0xff215030a2260, 0x2d233001c036001f, 0xb21202fd21604982, 0x602f622601b1240, 0x5372500226a5306, 0x206003f24006bf, 0x3600407a5000ee20, 0x20170202024b2130, 0x2a974000ef330055, 0x724002bc21500352, 0x34012e203029f251, 0x4dd2060077b1302, 0xb1331004b332043e, 0xb200284a40028b20, 0x6022663200f42140, 0x25733100d621601f, 0xb214009f31200263, 0x12044d361016d340, 0x13b301003c24202, 0x4a2500056205007f, 0x22101a331204ea23, 0x4025121601532130, 0x34634200faa01022, 0x6b03012436000d07, 0x51000bb02023b203], fw [0x1fc32100d621501, 0xa7313016d30302f0, 0x313054322105a222, 0x3042720205f72030, 0x26e205026f20303b, 0x1635002932100082, 0x20000bb0305d0361, 0x13b314053a21401, 0x9d312016c21403da, 0x30302c036102b532, 0x103fa21603f62060, 0xba42062734000c, 0xb25001a7241001b2, 0x600d12030091205, 0x3c6303029424001, 0x94242043a3400543, 0x224006f301013822, 0x3060db4301b72140, 0x4e9340044f31400a, 0xe360066036000373, 0x100773140240360, 0x18b340055223106, 0x67250003525001c1, 0x215000e301010a33, 0xf933201b72150, 0x8b324056c31000b, 0xe30505a225301b72, 0x1602b13410338236], fw [0x5e1b10005225000, 0xbba2100bbb230145, 0x2060454220003324, 0x1006e21406ce2030, 0x1d3010357303022, 0x6a51005223105242, 0x20066e21500faa53, 0x10a305000bb3203, 0xce22102eb25002b2, 0xa1200a3320006022, 0x1024231200eb3200, 0x5c735104be206030, 0xf30300d0a42065b2, 0x5042d20602e5206, 0x492262029f24106, 0x28b5100f931204a3, 0x3120258252045ab0, 0x3040a22103092210, 0x34624000ce302001, 0xf3310077b1403c03, 0x3032631401eb342, 0x4d0206016d36004, 0x67216010a30403b1, 0xa43038c204051e21, 0x5043e71201142260, 0x26231302d5204017, 0x3314006a21606373, 0x4101a332401d7b20], fw [0xf421601d7b2303, 0xf33500883610156, 0x21005c0310013521, 0x3048e360006e3600, 0x11f21401ba221035, 0x7313003a20300e32, 0x42029134000a1350, 0x54360016522100, 0xd7242058b204045a, 0x650052064005c422, 0x493600220b500, 0x58d226022c22100d, 0xb3200c225402612, 0x24058620302aa315, 0x11f330031d32001, 0x4a225033c241056a, 0x22102f4206030f31, 0x3000e22101d13300, 0x285335019b33202b, 0x3240004930503592, 0x4101c4324000f234, 0x8424002b631302, 0xb213004020402bf, 0x31300db202024d25, 0x5920200712500, 0x77b43006e25306c, 0x52150610352055c3, 0x12012e204050e740], fw [0x8b33001ec24101, 0xc121601e92630516, 0x614037120600bbb0, 0x1018321500faa030, 0x2c0351016236102a, 0x9b03018422001742, 0x510133305050d205, 0x371204014523106, 0x792260284b1301bb, 0x24001e6214018321, 0x6015820400912040, 0x2d4312030d350045, 0x6241018422104263, 0x12010a360032e212, 0xc3221012736101, 0x58206018725100d0, 0x7410111205018123, 0x4ba20403243600, 0x62b204017724203a, 0x8350005834102782, 0x210138b52016d321, 0x1de22100a130304, 0x38323043434002c0, 0x34105d3305016821, 0x3019024202dc3150, 0x135242032232100b, 0xe22500db21200d0b, 0x13003725004e4205], fw [0xd0b1206273, 0x50028921401f5250]]
def PTl6 : List ℕ := [fw [0x1a5b30012621301, 0xa9231010831401bf, 0x203007770402dd35, 0x2fc21300817140, 0x56302026c33003c, 0xb205020d34003a32, 0x5021e20701a6243, 0x35f713001820102, 0xf7230002b2210130, 0x26001f6304000ce1, 0x50078360020c3600, 0x89a620404232007, 0x2221004ca5000cb2, 0x7043b34002adb60, 0x221343000a20100, 0x3d23000147300280, 0xb600351b60046721, 0x202c033000b13030, 0x1e6321001400002e, 0xd305011660600672, 0x50238321022d205, 0xc33510275b4000, 0x42214000e000000c, 0x3e33000d523, 0x169b5300080000, 0xcf5203b4304000, 0x6000015e30403d43, 0x21033b35000ee372], fw [0x24227005400001, 0xd230400c6a620132, 0x2050019620004b00, 0x153304000c7400, 0x14f2320255331001, 0x32030025321005c3, 0x401b8b430232250, 0xedb200091a5000, 0x7c2240466321035f, 0xb030149a03006e22, 0x101c425001a36150, 0xcf0200f620604a, 0xc631025d30401512, 0x1403e82040078314, 0x411321008e32403, 0xb5205005f212000c, 0xf50026e30500c935, 0x102ab25002523060, 0x11a3120136212008, 0x9a50002b22001a3b, 0x4301172430035000, 0x240360043533001, 0x1921501432430402, 0x32004093400081a5, 0x10006b030116b620, 0x7930300aca5003d, 0x330038a33001da3, 0x7001a3b6301b8615], fw [0x6642000ce4302, 0xd5324029c65002e2, 0x24003c320301e921, 0x202dd360041e3400, 0x13020049343041, 0x6207026522401e72, 0x230035b500202232, 0x4252040014a4001, 0x55361003b2170039, 0x6200155332020121, 0x200ffa50003c3430, 0x43d250012c220017, 0x3243002d22001702, 0x12000ce100065000, 0x1d7253032237001, 0xc934301d125200fa, 0x32102b020501cf22, 0x30221320022d2040, 0x202210097312036, 0x5304006000001ec2, 0x4301a3b21001f230, 0xb022104a820301, 0xce32001533300081, 0xa03033f232035420, 0x400a231403ad3500, 0x2e264001c930201d, 0xb3103dd20501832, 0x50028217009e204], fw [0x469a04000920403, 0xcf22103955000215, 0x24201b436000ed73, 0x10456202013f3300, 0x149612028060500f, 0xb232025237000ef2, 0x603d02600211250, 0x29ca43025eb1201, 0xea22700152200078, 0x224025ab63001622, 0x100a8a6102b82070, 0x235232014cb60033, 0xb360002162504bba, 0x600208204037e212, 0x1fe24002ce20703, 0x32a02037b332004c, 0xb60005c370047a60, 0x6035332002d12030, 0x5a22700f5204020, 0x20300ac60600196, 0x21004bb030397320, 0x4f330001463603, 0xa6b0301883040204, 0xb400108351015730, 0x4015531404af2040, 0x276203000e621028, 0x2304000cf030243b, 0x63000864501f1304], fw [0x52215015c34103, 0xe434000382320338, 0xb20003030402ce20, 0x5024324201ba3620, 0x25e6200021a42004, 0x3213000ce4002c5a, 0x520332602048cb50, 0xc4010395f3003, 0xd2203027431202bf, 0xa6303f5340000ce1, 0x30019a5200dd3140, 0x8d3210304b61011, 0x6a420302204008e3, 0x13004f31201ea225, 0x14a5301cb30502, 0x3224001cb2320003, 0x30100b1302000ea5, 0x20226a51003e3400, 0x293040085321001, 0xc2320008a24008c3, 0x10007e3030466304, 0x7224000b200003, 0x15203005a2040385, 0x340000ce50010222, 0x1003962100873210, 0x7c2030068301026, 0x9b630070203000c4, 0x21630017d205], fw [0xc102002d24304, 0x8c62101283040208, 0x203039510003b230, 0x404ad20600df3210, 0xff00000f3350031, 0x22104e5b200280b, 0x53023d35001a1341, 0x26a22302adb2303, 0x95e5003c5a41029c, 0xb42014660500a535, 0x2004ba5400d23210, 0x2a7b63047d205018, 0xe221027924301b4b, 0x301bb207006b215, 0x493230030465002, 0x5f213043d20301b7, 0x205029cb6203ba20, 0x30243b6100776310, 0x23922704c833000c, 0x33320338b1203223, 0x400a32300436204, 0xed0000469a0302, 0xa52020039a520369, 0x22400fe23000fd30, 0x4004022102112210, 0x1ba324029830303f, 0x8240031724000656, 0x41006720400a5204], fw [0x116b3203c720400, 0x44205010ea500029, 0x3140149716027620, 0x7009670402bca060, 0x1aa34004a3304007, 0xa20401a432103f7a, 0x410091b0201ef331, 0x29cb1302d620401, 0x5e314031124000b3, 0x625047620400b264, 0x100ef20400edb500, 0x77a530302207006, 0x320402a221300422, 0x3202af2040002330, 0x31220404b620501, 0xeda5000a86120194, 0x35100a9636009164, 0x2028424200902130, 0x29ab03025235004c, 0xe32002c5b63010a3, 0x404bba3004ad205, 0x13c21300a810101, 0x2830500356340304, 0xa430065a64010e00, 0x3637204b62060, 0x9663103c320402b, 0xcb63027626302332, 0x320280b430072230], fw [0x4a0206003036000, 0xcc232000ce4201b4, 0xb6004482300269b4, 0x15a00002933020, 0x2e320402c5b4200b, 0x3a42004ab600358a, 0x2301560000278231, 0xb2a6403c934004, 0xa936004b620400ed, 0x6350036313007e37, 0x9c34000a9a530, 0xa8a43014e204018, 0x9313027620502523, 0x4002923004ad204, 0x20f304047d20600, 0x73370019431401bd, 0x204007a301000ea6, 0x30146000000ca120, 0x1ea226026d205009, 0x6a230008a6300672, 0x120006a6303cf330, 0x8b0300a230403, 0xac21602cd2210397, 0xb2002e2a21045332, 0x30335205010b2070, 0x336a420251231010, 0x720301fc305033b3, 0x3000fb26100ab221], fw [0x5c350017a70401, 0xd0a5000783040337, 0xb620362340004ba6, 0x303b9204004aa630, 0x31002a7b4102c, 0x5a0301a430502582, 0x302f923201b4750, 0xcf10043d20403, 0x86a4204837040086, 0x2400019a40044d35, 0x1a430400b3b500, 0x2bc206016f00000e, 0x530402b8205022b3, 0x21031fb6204ac231, 0x35fb04015832100, 0xff631047aa500084, 0x221023b220025924, 0x49233001d63140, 0x2642320087210022, 0x6b61034022500f62, 0x5028a214036ca42, 0x343a02015535001, 0xf7a5003102300089, 0xb4102e624100c430, 0x40416205044e2030, 0x3fb20403c9321017, 0x6302032020402aaa, 0x60012c22701a0312], fw [0x1a20300bea5000, 0x6d260033324301c8, 0x3300001312025920, 0x3005a20602cd2500, 0x1ec22000a6314039, 0xa304003731201632, 0x50304b4101ff330, 0x483730000cf4300, 0x3023000ffa63013d, 0x350001f22003b520, 0x6038933001e72210, 0x25ea4000d0613009, 0x1b030065a2302ae6, 0x6002d3300024210, 0x14960201eb31202, 0xc7212006d2400060, 0xa6201d9221007e32, 0x100c937100c66140, 0x1362040336a60008, 0x9b0302b233004442, 0x200239225015f330, 0x33872004c420300, 0xfd3500397a5301c1, 0x24300edb52010b21, 0x30073321003e3600, 0x81b14033eb1203d, 0x6203010521200356, 0x14022f33001f7a41], fw [0x2cf20400c933204, 0xd9203034324201c3, 0x33100dc31400bb20, 0x3000ea02046f2040, 0x146725000ce32004, 0x62040351b3003383, 0x20033425200bea02, 0x49520302c5b1204, 0x132000d43130024, 0x32100a236001a521, 0x6026d206018f3040, 0x344240002322103c, 0x5a2104c420501566, 0x36017d20402b8204, 0x32625302e534002, 0x2c204028a313033e, 0xb52023836000a420, 0x403c936001f76060, 0x15230001d221029, 0xcb03036731200dc3, 0x4000c5040085330, 0x2fc204004821001, 0x9633001342120373, 0xb24001a240018e22, 0x700b73120096a500, 0xaeb130081a63000, 0xcb020336741004ca, 0x4103a6b04003c320], fw [0x156a13016fb3003, 0x8b24303022050363, 0x253037930404bd20, 0x3036124300182210, 0x31026001d0b60011, 0xdb6001e220401742, 0x50415204011d621, 0x3a201001321302, 0xda21200883040156, 0xb400373b63016822, 0x13f3120146b510, 0xc82030060b6000b, 0xea62016a21201d72, 0x7000a2210468313, 0xbca610089a4202, 0xb820601b875001b8, 0x614000cf3201d633, 0x2007b321005f2020, 0x358b43000c503016, 0xf61500f337000b2a, 0x2303ad33001c7204, 0x269b50006c30102, 0x2722000623040336, 0xb1201c1204006822, 0x1042420700512400, 0x1c03320386720010, 0x837101696460358b, 0x1301b87130275740], fw [0xc2330000710002, 0xbc6060275b60013d, 0x340045431200aa21, 0x20314205026d2030, 0x862410395e30003, 0xe3500332603044d3, 0x404a02040021a41, 0x21b34302e2b4101, 0x8332003723200c6, 0xa5200cb204007e25, 0x1013530100ef2070, 0x149624016fa4103e, 0x7a03042933201bc3, 0x5003d02400492350, 0x2873300014a5200, 0x73241019a3250028, 0x2320169a14017f34, 0xb2a0300623500, 0x386b32010a314033, 0xb340037f240047d2, 0x7037d24003be350, 0x81a62017a71201, 0xda20401202100020, 0x20402aeb42032125, 0x44f2020418a530, 0x386b620226a3100e, 0x536001f7b3102d12, 0x12023770500fd314], fw [0x14cb01001e30401, 0x1da6301fa6360385, 0x330034023100a9b6, 0x21e2040039a600, 0x4ba51016521202d, 0x232005221001553, 0x70000cf1500c0321, 0x3954040096a6004, 0xc221203a932100b6, 0x23201b0a23017aa6, 0x1ed63104333300, 0x488606010ea23039, 0x5403019632100cf3, 0x21013e3130297250, 0x23022700d121003, 0x6125002dd304041e, 0x350018832100fb20, 0x5005634300aea620, 0x4b021203cb212042, 0xc33003b7b5202403, 0x500395e20012f205, 0xce0301c720300, 0x4932500a9b400355, 0x26002ce20401c120, 0x201e1330031d2050, 0x304b0300af330034, 0x3606000ce5400882, 0x3015c371037c204], fw [0x18c2520149a1301, 0x3a20501eda630146, 0xa6300c2313022663, 0x5016020402de3030, 0xb3b30001c217006, 0x237000fb24100d23, 0x3002753400154304, 0x4420403b520301, 0x5c3320488a5302a7, 0xa6101a3614042420, 0x601a1221038a3200, 0x13a206009f20302a, 0xb22101cb20403632, 0x5033b370002d225, 0x2a7b610395f5003, 0x4c31501ea243006b, 0x21000aca01025f32, 0x1042e304035a3320, 0x226a41034a32402f, 0x533000c925203842, 0x400ce2050356206, 0x3f220001c21402, 0x503210395f310003, 0x2130122204000c40, 0x303e7b0403223060, 0x2543210149a06020, 0x4631024b21701d92, 0x3034c332034a362], fw [0x33f30401b234302, 0xc320400c33140422, 0x330039d362004020, 0x6000c10402073020, 0x43314003f324011, 0x9210001522104ca2, 0x400973200347321, 0x1bc340041d20302, 0xe420304af2070313, 0x2120021a30014e20, 0x5011a32000a8a510, 0x47aa03003130500a, 0x8a31003821603132, 0x503642070091a53, 0x1963140204a6303, 0x8134000293010014, 0x712023763500b023, 0x4001c210015aa230, 0x222030081314002, 0x7305018c31400793, 0x12049e31301faa53, 0x3cc2600014b6003, 0x9510201c237100bc, 0x60500a5343015aa6, 0x264214034b3300, 0x1022500399302005, 0xf240029b34000382, 0x1403b83200395e24], fw [0x387304000ca4200, 0xb3a60025c204029e, 0x3300395504008522, 0x302982400008a130, 0x12031201c2332000, 0x6a5300d0a1304abb, 0x5000263120107343, 0x23f30400f232100, 0xcf540201205003b, 0x37002757600237a4, 0x304e220500673150, 0xaea600172225039, 0x55050273b1202696, 0x35011824200ea321, 0x7f2040332a1200, 0x1e202026f3040373, 0xb0300b5321017d20, 0x6014d30500593140, 0x13a20400e5321007, 0x830501333420395e, 0x32015e32000a2315, 0x1edb510469a0501, 0xa922400197030226, 0xa43000cf12030a23, 0x201da30500ed3200, 0x382100395e3400a, 0xa203010825202743, 0x2003422100a8a42], fw [0xc8205031720301, 0x5c24204123210031, 0x3210089b60007120, 0x401de30103e53050, 0x317270002e204030, 0x6a1201faa4001d0a, 0x61049424000bb204, 0x4b920200f620703, 0x353140337a400081, 0xb610027321014e20, 0x603d7305040e3240, 0x105330026c320017, 0x83120305b02016b3, 0x42004c71303e5360, 0xd061204a420401, 0xec22503dc22100ed, 0xa42000cb03016fb5, 0x4b6400116a060, 0x2a7b5000d730402a, 0xeb6203d737001cc2, 0x2401b4a6301e4204, 0x1496060395e2100, 0xdd33203d22210006, 0xa51001470200f136, 0x9c32100ee2250, 0x12a343007122101e, 0xd630031320401166, 0x5005a2050353312], fw [0x2683720014b1300, 0x60a4203f7a600159, 0x312003a304014023, 0x4033132000cc2160, 0xa86100168312017, 0x8330000eb6202403, 0x70009f34000c7203, 0x19f20500aeb6102, 0xa62120395e3101e7, 0x20302333120008b6, 0x404273120395f340, 0x6b640054a42006, 0x931203c5a60000c5, 0x502d43120174212, 0x417340007120500, 0x4ba23004aa5302bc, 0x6040150321031726, 0xbcb6002aa6320, 0x1d72030091a42039, 0x510300cc21402e12, 0x4017d2070297204, 0x3951010035a6000, 0xef20500a422101e8, 0x37000053210091b6, 0x12530301982100, 0x14232100a7313005, 0xa221011e22400983, 0x10226101015e251], fw [0x266313018c33003, 0x37b30000c40201d5, 0x34002e263600fe22, 0x10039b62012b2040, 0x4a634004ad20700f, 0x334001bd21200a42, 0x5031e207002b230, 0x2a230202aaa5300, 0x28210046f224007a, 0x20700d0a420226a6, 0x10317205000cf130, 0x18c3210356203010, 0x2303031022703b7a, 0x1300cc21002aaa40, 0x125325029aa1400, 0xa8b5100432250322, 0x350005221400ad20, 0x3005a20701d32100, 0x15e2500021b6201b, 0x4a6100d430100a32, 0x2101b0a600049302, 0xeb221023830401, 0x8d24200db202038b, 0x2020082321011f33, 0x10065a5302e63300, 0x2a771503f5360001, 0x9b6202bfa04022e2, 0x5001a5b60015aa01], fw [0x3632501eb24102, 0x5d3700156b6002dd, 0x370001825303dc20, 0x304a42140349b030, 0x1e836000cf231020, 0x332000aca410465a, 0x1203466210373740, 0x435340018320401, 0xde24101a5a16032a, 0x3210395f4000e222, 0x29a61501b86160, 0x15e32101ae332000, 0xeb43041860601eda, 0x210181224000cb32, 0x39a40041622101, 0x5b313004f3020049, 0x3720296232002923, 0x1026f3140006b130, 0x27536002ce20600b, 0xd312017421501a56, 0x150460350000eb13, 0x337720033220300, 0x72305019a31200f1, 0x34000623600237a6, 0x201b8b030008b530, 0x21e20604b6207000, 0x6b2300f1370000c1, 0x1003721002c9330], fw [0x332202005320400, 0xa6204033d340021d, 0x231000cf53004525, 0x1042420404923400, 0x4bb130063221004, 0xab43045e20300c72, 0x50054b620293343, 0x19632000cb20600, 0xb9250014422301c0, 0x314042020402bca0, 0x5013222100853400, 0x342300117221004, 0xab13048e32001a36, 0x60034240035f750, 0x312630146a4000, 0x78220025a6240287, 0x35002f534003f537, 0x2f221006d3030, 0xe73430077b63000, 0xc405010e60601023, 0x1302412040008b62, 0x2b9614003b32000, 0x23253013722102e2, 0xa5301f4242002123, 0x2025102ef3400, 0x119232014cb0300b, 0xea42001f25001a5a, 0x4003db31400bca41], fw [0x3c35200a620202, 0x8214006833204d2, 0x24001d533001b0b5, 0x22f31202993010, 0x4e33500081b23041, 0x5212021820504cd3, 0x4001ce3250040207, 0x187204008630302, 0x38221014033203b5, 0x20403c9350004620, 0x5003030500b3b620, 0x363620115313029, 0xa7100098221007e3, 0x400cb2050165250, 0x160312001c21500, 0xa9b2300a8b6301a1, 0x24004b530400f336, 0xce14000c1000, 0x60b3200eda60035, 0x1616033c34000532, 0x5014e20703fb213, 0x65b1302da20404, 0x162060259206000c, 0xf140358b60002020, 0x50072241003d3010, 0x96b63000ce52006, 0xb520054b3202bca, 0x403496460319204], fw [0xec20400d320501, 0x46a23000c501038e, 0x204011722600d021, 0x30202214007e3600, 0xbeb1201be20400a, 0x241001522400acb, 0x31025d3210298323, 0x3f930401e830500, 0x3d232003c21301aa, 0x3600026302007336, 0x35fa6104e42500, 0xacb61010634002b, 0xc2040049245044b6, 0x30009124203a6a61, 0x203343007a22100, 0xfe226008d22302fd, 0x3300081b1301aa20, 0x302bfa2302242120, 0x351a51003037001f, 0xaa5104aca6000402, 0x4011824001b4b04, 0x2bca03025d36001, 0x1da430349a14000c, 0x4040346a52045e25, 0x120302007e2630, 0x1ad3300376720008, 0x1b43017622403a67, 0x5000aea4000eb226], fw [0x214340001820400, 0xe3252036536002de, 0x3500395f0100a230, 0x5016971000df2530, 0x416204031b313007, 0x8321008721403ac2, 0x3201862310041320, 0x77a6001dd30103, 0x4f24002ff76101b8, 0x715027e340027573, 0xd0242000ce020, 0x2926000f620404a, 0xc63001b0a40000cf, 0x40035f61403c5635, 0xc8263015aa5302, 0x9b36003ec2500445, 0x340042420500b922, 0x1006a21200e22430, 0x46034002e120203a, 0x610100a8b31014d3, 0x13000cf42006f260, 0x3632400b924001, 0x49206014ca430302, 0x206040930300beb3, 0x2023d360022d2060, 0x27c22100b0250026, 0x8330001f22401b47, 0x6004972040035b62], fw [0xce530226b0102, 0xd433000d22230042, 0x21000a6221047d20, 0x403a6b6100a32310, 0x1a3a53005930102e, 0x3203003d221020c2, 0x3002383050076304, 0xa237000ad21200, 0xd235000b13120169, 0xa030035b40012420, 0x3001f221000c5000, 0xc105016b20201f, 0xe301000c103020e2, 0x20027432502e2a40, 0xbb22300aa26000, 0x76360027d2140065, 0xb03010d21300f225, 0x300c936100432100, 0x2d9203000020203a, 0x1302020f32100a12, 0x30000c50203c6232, 0x1c216000664000, 0x71206029a6400045, 0x20500b4304037c22, 0x3000920303e36350, 0x333210045221026, 0xc2450304a6301943, 0x32009e221035d320], fw [0x2ada40030a25101, 0x6fb61000ce120118, 0x30104e334001e830, 0x4015f34001ab2010, 0x1b8b0402a2325027, 0x9225024034001642, 0x40005c3600188330, 0x169b2403c120300, 0xf1350042c35000ad, 0x20600d9212020c34, 0x2ec204021e2050, 0xa42060237b1204a, 0x9340011db1300fb2, 0x7002e2210040205, 0x12b212040822100, 0xee3200395f20049e, 0x305001461601b8a5, 0x3013320200872040, 0xd425003a6b51025, 0xd30501ff37002f02, 0x4003562500f7202, 0x130221011db5300, 0xe530501372040156, 0xb23007c220035d33, 0x395e4000a8a410, 0xc323402cc22101c, 0xe343029533000382, 0x1500df3400019a60], fw [0x1b0b6301e530403, 0x1124103c3250030e, 0x252000e724006b23, 0x2010224002632320, 0xec206007e350015, 0x2253015022303c93, 0x70021633000a7301, 0x96630021a23200, 0x60605000ea030073, 0x340000f360031320, 0x60488a03014cb130, 0x2192030243a42003, 0xa22100f7212034f2, 0x302c621500d0b60, 0x1fb240004ca6100, 0x8d340025ab4000c9, 0x3140271321031c30, 0x4033520401b52250, 0x522320098260022, 0xd207014cb2300243, 0x1002757500034220, 0x20934300c6b6000, 0x8535000e537002cf, 0x3130304a62023d34, 0x17ab6301b87160, 0x23d37000ec21403f, 0x5350035fa2302343, 0x2000dd37000ce204], fw [0x31b24300eb2430, 0x35fb6102da206011, 0x4224003b3300169b, 0x63013a2070353330]]
def PTl7 : List ℕ := [fw [0x29a520043a6000, 0x41f300028a530044, 0x5000024f13000c30, 0x3003ba040031a070, 0x22b240027a42002, 0x1b31002ee4200456, 0x30005e64000ca60, 0x5f300027f1400, 0x26a6300197030021, 0xb610010a70000c70, 0x40031a030004e650, 0x31606002ee54004, 0x4e020005f2500191, 0x50000005f40, 0x1db41001da7000, 0x4f21003ba07000d, 0x1040028100000400, 0x5f42000d1020, 0x27f62001db61000, 0x5a60000cb6000030, 0x25a410000b20, 0xb604000c35000, 0xb1000442060032, 0xa500004f520015b5, 0x4020500271040, 0x422600000000003, 0x9705001373000351, 0x35a50003f605], fw [0x33b500005e6500, 0x275010026b240041, 0xe500027f60000062, 0x60044e06002c3030, 0xb0000026603000, 0xda500004e610027f, 0x530024f63000a000, 0xc724002ef2000, 0x11b4000287030040, 0xa040015a400001a5, 0x1b730000fb700, 0x241000022305003, 0xcb300006704000b6, 0x5003a1000043330, 0x1bb70003a70300, 0x25b620019a70001f, 0x1000044f030020b2, 0x10021606002b1030, 0x2aa53002e403002, 0xd32100087050040a, 0x30043b60002e502, 0x23a71000700000, 0x10a5000046200023, 0x36000182040023b7, 0x40035a3000060000, 0xfb600005f60001, 0x2b50000aa210026a, 0x40024505002ef15], fw [0x3a52001333000, 0x2a50001d2030004, 0xf61002f1000005f2, 0x1a5200157030, 0x1da030006606002, 0x6605003332000223, 0x600000a520019713, 0x301000024b0200, 0x42b71001b330002e, 0xf400042b41000a20, 0x30005630001bb210, 0xb705002ab74002, 0x7f63001a7150024e, 0x5000107140005105, 0xf1000004f6000, 0xa601002ee50002d, 0x704001f703003cb2, 0x24f030037a600, 0xf3030037a30002, 0xe104001610400041, 0x100056250029b03, 0x31060028b2400, 0x5e310012100000d, 0x5100000462, 0x10013b70003b6060, 0x11b700004e43002, 0x4f50000362600026, 0x600247400001626], fw [0x22303000a71700, 0xa6050007a630042, 0xb030027e40004060, 0x4000c6200034b400, 0x8b70001fb70000, 0x6a03000b6030005e, 0x51001ba700000b60, 0xa704000b64700, 0x232230020706000a, 0x6470004e13000260, 0x3002f61000096360, 0x2ee200027e05004, 0x603000540600086, 0x460021a40002bb61, 0x5e61001c60500, 0xf640003b6050007, 0x1000027e600001b4, 0x371000456060, 0x44060011b20001, 0x472100087060004e, 0x63001a6030005a42, 0x3500001c70500, 0x7630003ba05001d, 0xb700009a600022b0, 0x50005f65002ef540, 0x4a52002da53000, 0xfa600023760002ca, 0x2300066360041e20], fw [0xa71000862100, 0xc6040032a23003b, 0x6040035704002070, 0x500257200004f400, 0x19b500023b21002, 0xfb700011637002ef, 0x130012a50002ef23, 0x2cb60001260300, 0x2b7050031a530007, 0xb50002fb73004660, 0x3000ca50001f6030, 0x30a23000ca62003, 0xcb700015b40002ab, 0x70002ab300037a40, 0xf641000660400, 0x820400067060000, 0xa30000ba640046a0, 0x30041f50000aa640, 0x2eb120009a23000, 0xe636001700000001, 0xd1050046604, 0x16000002834000, 0x8a24002e505002d, 0xb210018605000310, 0x10022760002cb740, 0x181000015a70000, 0x5e400001100002ef, 0x63000da400041f20], fw [0x4e60001662500, 0xa707000fb210004, 0x1000004a400031b0, 0x1002fa6100101000, 0x13a630002b50002, 0x2b700012a530030b, 0x7400156260009b50, 0x32203003060400, 0x2fb410000b700011, 0xa630009b70003b20, 0x60036a42002cb400, 0xa50001bb40002, 0xfb61003970600107, 0x600106100032a70, 0x33a70003b60700, 0x3a7040022b03000f, 0xa240022340002fa4, 0x10041e4000466070, 0x3b203000ba03001, 0xa605000c6240005e, 0x6200086050005e35, 0x30a03001cb7000, 0x40a7000422400011, 0x2120002a720027b6, 0xea530001a700, 0x233400004e62001, 0x363100126360004e, 0x410033a120019b03], fw [0x4f430014b4000, 0x2fb500024e030044, 0xf02000ba230015a5, 0x20044a060037b700, 0x36a02000aa23000, 0xf24000216030034b, 0x7300316050019303, 0x38100002cb0300, 0x9a7100097210034, 0x1000036a70001a64, 0x10038b400021a500, 0x8a730044a02002, 0x4e4000446050001b, 0x20002ef600012606, 0xa7030006a7000, 0xb300000b210012, 0x7040019646001710, 0x5003262100186410, 0x106240000721000, 0xcb040011b3000161, 0x50033b730011a10, 0xa6070031b5100, 0x7a72000f6250002, 0x7060008603000f72, 0x100106140028b500, 0x11720000d101000, 0x310000870300176, 0x250006a720001b50], fw [0x311000034b2100, 0x10721000ba600033, 0xb600028303002ba3, 0x3da42002e7200, 0x8606003ca42000, 0x7a700034b610009b, 0x21001c6060011a20, 0x1a604000ea7200, 0x2eb60001aa64003f, 0x607003ba63000550, 0x3000ca700005f320, 0x316030019b61003, 0x8b6000426030038b, 0x73000b6150019a24, 0x4504002272100, 0x2a721000da610018, 0xa24001aa700004f4, 0x2003aa230005f620, 0x287400043a20001, 0x4b2100356210044e, 0x30037b730035230, 0x5f31000ca7300, 0xcb210036b730030, 0xa700027101001b63, 0x700136020004f620, 0xa6060016a42001, 0x9b600039a1300227, 0x400035b730023740], fw [0x12a700007b7000, 0x2ee6000211000027, 0x5000010b21003bb2, 0x4003160700233210, 0x32a210045650001, 0x4a73001260400217, 0x3000fb400031a51, 0xca710028b7000, 0x1870600267030027, 0xe020037a61003970, 0x4000c7230013a720, 0x372400012a71002, 0xdb6000171010027f, 0x500206470016101, 0x1e105003170400, 0x35a2100054000039, 0xb740011a12002c10, 0x2660700036200, 0x11a300005501004, 0x3a50000c7210015b, 0x700035b410007230, 0x32604000450300, 0x5e600042100001d, 0x636000e6040010a7, 0x30036b50001ba630, 0x4400000cb62002, 0x6203000fa73001aa, 0x30023b500043b70], fw [0x4403000550000, 0x37a50002d7070008, 0xa210004502001aa7, 0x300237030045a500, 0x5f64000b203002, 0x3646002832100337, 0x200004e500036a30, 0x406050008a7000, 0x4f650019a730018, 0xa730005e32004020, 0x3002264100076040, 0x43b400040a13000, 0xaa050046a050004e, 0x420017a610016a61, 0x5e43001132000, 0x24e60001bb600010, 0x713001a203002310, 0x33b70000fa710, 0x15a710020a14000, 0x4e54000a602000b6, 0x7002fb40001ee62, 0x2fb71003670200, 0x3db7300107160031, 0x1010041100000620, 0x3002b70200266060, 0x1da230033212003, 0xcb600005a41003ca, 0x400014b70002ee40], fw [0x22370001163000, 0x2a700004703001c, 0xa730007a50003b20, 0x4002670500041040, 0xa400025a52002, 0x44060009b400024e, 0x630003104002ab60, 0x127060041b6200, 0x462030023b61002e, 0xf30002a3300014b5, 0xdb600005a300, 0x34b700040b74004, 0x15040043a300023a, 0x540028b030039703, 0x24f610033a3000, 0x13702000c3040041, 0xe30003b2070039b2, 0x10041f5300307040, 0x26a030033a40002, 0x7040022a740033b, 0x40003fb23001a625, 0x2ba60001b61000, 0x1e100002c7050013, 0xa020045a40001323, 0x10000b5000461000, 0x5401003eb62000, 0x5502002c603001f6, 0x400186030040204], fw [0x22321002ab2100, 0x3ca30000cb700027, 0xe53002fb30001aa0, 0x40030603001b1000, 0x156060026100002, 0x703002410200271, 0x266040004f50, 0x35a70001fa6000, 0x46605000b7040008, 0x7040043b73003972, 0x1002d70300274060, 0x27e63000f605000, 0x5f430011b50002eb, 0x300042b74001d606, 0x34721003660600, 0x19a500003a410002, 0xa420039b700004f5, 0x40001a40001bb310, 0x34b500020a23000, 0xa410026a740015a, 0x200037b710040a05, 0x41f63000a70600, 0x41f23003a706001f, 0xa730024e130011a5, 0x1b2100035b710, 0x30a50000f321002, 0x2705002cb70001bb, 0x6100051030032100], fw [0x1c604001432100, 0x13a600013a50003b, 0x1000002b400009a5, 0x10024a6200132020, 0xc321000b707000, 0x55040008a530004b, 0x620023a730027102, 0xca72001131300, 0xd10300207210002, 0xb700004e030032a0, 0x30024e4100045050, 0x5f510001b72000, 0xe7040014703000fa, 0x700032714003ab70, 0x93210000b7200, 0x28b2100406060022, 0xa230007a52002ab5, 0x4f1300221000, 0x1aa60002a100004, 0x4f13000bb600023b, 0x70002fb600031714, 0x36602002277000, 0x3f6030006a520015, 0xa500042660000032, 0x1003b71600126210, 0x322210019224002, 0x4b030038b30001a7, 0x50025101002d100], fw [0x3b31003ab5000, 0x2b320024f60002a, 0x7300043b20003160, 0x40001b30000a6210, 0x27a620007b73000, 0xea02000a20500165, 0x107030000b31, 0x3b610002b6200, 0x441000010321001f, 0xa500006b730026a2, 0x30001b600010a710, 0x27e450014a40002, 0x1b700005f610037a, 0x700005f210000b61, 0x31207000da3100, 0x45000004e40001d, 0x604000bb040001a3, 0x1a2040009a500, 0x4f630004f23002, 0xdb50000ca53003e7, 0x1000312030024e42, 0x36706001a62100, 0x25a61000b7600011, 0xa70000ba13003b20, 0x50033a200044e050, 0x35221000e100002, 0x1000005b62003f1, 0x1b721000aa13], fw [0x6605004510000, 0x2450400171040043, 0xb300036b30000a70, 0x50014a4300082210, 0x161030013b60001, 0x604000cb520014a, 0x7000452500005404, 0x4401002d72100, 0xa100003ba030013, 0xa520012a210004e2, 0xcb7200044050, 0x446060018604003, 0x56300024f430036a, 0x500011a52001aa21, 0x187040009b3000, 0xbb24001d6050015, 0x6030042a60002aa7, 0x3001c60300222410, 0x2ab400005230000, 0xab240036a40000ba, 0x610009b730010a53, 0xc703002ef5000, 0x415000027e420008, 0xb74000fa63001d10, 0x29a020014b600, 0x11230001a100001, 0xa7040001a600028a, 0x23001ba400043730], fw [0x51020012b7300, 0x18a630024e12000c, 0xb50001c7030042a5, 0xf70300233030, 0x275040022605000, 0x41020011b130005e, 0x250010b510008601, 0x3ca200024f3200, 0x17a410023b600003, 0x10200021000016a3, 0x1002450300462050, 0x4e210005e63003, 0x710000393210035a, 0x600024f120015a41, 0x10b710006b7000, 0x27f430005f63000c, 0x750000fb740009b4, 0x10045a700004e640, 0x1a7240010704002, 0x4e320005f410004f, 0x64002c703000b100, 0x3ca600002a4000, 0x9b61001f7040028, 0xb600004f530041e6, 0xeb730022b210, 0x3ba060041b30002, 0x5a01000c10000091, 0x36b700005405], fw [0xb400017b6200, 0x245000016b620009, 0xa700004501000550, 0x60012b61001e1030, 0x11b600043a40002, 0x4e540033a500015b, 0x720027e520004506, 0x9a40003060600, 0x1c1000033a600016, 0xa010005e420020b0, 0x40027f32001ba510, 0x5e450027503001, 0x8b700027f020011a, 0x600004e520044f06, 0x27f520023a6000, 0x13b3000186060041, 0xf600004e51001d60, 0x300203040013a700, 0x44f040010b50000, 0x54030019a510005e, 0x500027e320033b20, 0x1aa230014b7200, 0x5e200014b03000c, 0xb03001bb30001360, 0x40024f02000a6030, 0x4404002da23003, 0x76400004f20002ca, 0x730019a530013b73], fw [0x203210021a4100, 0x44f050000a700015, 0xb31000b304000410, 0x5002ef120020a630, 0x187030004103001, 0xbb23002ef4300031, 0x500031030028b40, 0x24f400015b6100, 0x343210027e14001f, 0xa53000aa03000b36, 0x21a700038b700, 0x27e03000a221002, 0x3b030042640000e2, 0x2003cb500000a60, 0x24403001370400, 0x3ca50001da51000c, 0x102000b703002270, 0x30006705003f6040, 0x1ab74001ca53001, 0x9a710024f65001aa, 0x620005e210019b74, 0x18b740036b4000, 0x42a700038b50002a, 0x3210004e23003f60, 0x6002e500001bb500, 0xca520043a70000, 0x55050001b700012b, 0x4100236230013a30], fw [0x2e503001eb6100, 0x141000011b100014, 0x303001ca70001db7, 0x30019b40001bb710, 0x5f500042a40003, 0x5604003910000061, 0x24104001cb71, 0x10b700023b4000, 0x4f030041b500036, 0x202003ca70002360, 0x30005f35001ba410, 0x81000007704002, 0x2b600032606000fb, 0x3002aa300019b70, 0x274030018a7000, 0x122210005e300010, 0x1010004f410005e4, 0x10033b300041f400, 0x5f450043b50000, 0x9b60001570600401, 0x1a2210023721, 0x27f61002e50400, 0x4e5300302030004, 0xf51002e100002ef4, 0x20024b6000127030, 0x51040027f03000, 0x51010004a6000086, 0x400262040010a51], fw [0x24a42000, 0xf7050024e0200207, 0x70008a040032603, 0x1ef620044e0400, 0x27030023a230034, 0xb300028721003cb4, 0x24f54000a6040, 0x15b200021b72001, 0xb321001fa700034b, 0x600020b24001ba71, 0x177200022a6300, 0x2ee300018a040019, 0xb720027f400022b4, 0x11a400018b720, 0x1bb410025104001, 0x3b500046606001fb, 0x720024f62003b603]]
def PTl8 : List ℕ := [fw [0xf60000010300, 0x40200005010000, 0xf640000e310000e4, 0x30000e500000f200, 0x5020000f50000, 0xe2000005030000f, 0x310000f610000f32, 0xe300000a6000, 0xe610000e350000, 0x1000000e52000040, 0x60000e620000a410, 0xf650000105000, 0x6150000e320000e, 0x650000f100000e64, 0xf15000000000, 0xf400000f410000, 0xe600000f350000e4, 0x20000f4500001040, 0x1020000500000, 0xe1200005050000f, 0x3000005060000e41, 0xe45000040300, 0x1010000e150000, 0xe630000f630000e4, 0xf4200004050, 0x4040000b20000, 0xb50000010600004, 0x100004000000e10], fw [0xf620000f12000, 0xb6100005040000f, 0x520000a300000f43]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 2 => PTl2.getD b 0
  | 3 => PTl3.getD b 0
  | 4 => PTl4.getD b 0
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | 7 => PTl7.getD b 0
  | 8 => PTl8.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 112 (Sgen 112 9 xsT PT) NN (idxGen NB HB HT) id poolT s
theorem z_0 : span (Z 0) 0 0 = true := rfl
theorem z_1 : span (Z 1) 0 0 = true := rfl
set_option maxRecDepth 1000000 in
theorem h_2_0_2 : span (Z 2) 2 0 = true := by decide +kernel
theorem z_2 : span (Z 2) 2 0 = true := h_2_0_2
set_option maxRecDepth 1000000 in
theorem h_3_0_12 : span (Z 3) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_12_2 : span (Z 3) 2 12 = true := by decide +kernel
theorem j_3_0_14 : span (Z 3) 14 0 = true := @span_join (Z 3) 12 0 2 h_3_0_12 h_3_12_2
theorem z_3 : span (Z 3) 14 0 = true := j_3_0_14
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
theorem h_4_72_4 : span (Z 4) 4 72 = true := by decide +kernel
theorem j_4_0_24 : span (Z 4) 24 0 = true := @span_join (Z 4) 12 0 12 h_4_0_12 h_4_12_12
theorem j_4_24_24 : span (Z 4) 24 24 = true := @span_join (Z 4) 12 24 12 h_4_24_12 h_4_36_12
theorem j_4_48_24 : span (Z 4) 24 48 = true := @span_join (Z 4) 12 48 12 h_4_48_12 h_4_60_12
theorem j_4_0_48 : span (Z 4) 48 0 = true := @span_join (Z 4) 24 0 24 j_4_0_24 j_4_24_24
theorem j_4_48_28 : span (Z 4) 28 48 = true := @span_join (Z 4) 24 48 4 j_4_48_24 h_4_72_4
theorem j_4_0_76 : span (Z 4) 76 0 = true := @span_join (Z 4) 48 0 28 j_4_0_48 j_4_48_28
theorem z_4 : span (Z 4) 76 0 = true := j_4_0_76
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
theorem j_5_480_36 : span (Z 5) 36 480 = true := @span_join (Z 5) 24 480 12 j_5_480_24 h_5_504_12
theorem j_5_0_96 : span (Z 5) 96 0 = true := @span_join (Z 5) 48 0 48 j_5_0_48 j_5_48_48
theorem j_5_96_96 : span (Z 5) 96 96 = true := @span_join (Z 5) 48 96 48 j_5_96_48 j_5_144_48
theorem j_5_192_96 : span (Z 5) 96 192 = true := @span_join (Z 5) 48 192 48 j_5_192_48 j_5_240_48
theorem j_5_288_96 : span (Z 5) 96 288 = true := @span_join (Z 5) 48 288 48 j_5_288_48 j_5_336_48
theorem j_5_384_96 : span (Z 5) 96 384 = true := @span_join (Z 5) 48 384 48 j_5_384_48 j_5_432_48
theorem j_5_0_192 : span (Z 5) 192 0 = true := @span_join (Z 5) 96 0 96 j_5_0_96 j_5_96_96
theorem j_5_192_192 : span (Z 5) 192 192 = true := @span_join (Z 5) 96 192 96 j_5_192_96 j_5_288_96
theorem j_5_384_132 : span (Z 5) 132 384 = true := @span_join (Z 5) 96 384 36 j_5_384_96 j_5_480_36
theorem j_5_0_384 : span (Z 5) 384 0 = true := @span_join (Z 5) 192 0 192 j_5_0_192 j_5_192_192
theorem j_5_0_516 : span (Z 5) 516 0 = true := @span_join (Z 5) 384 0 132 j_5_0_384 j_5_384_132
theorem z_5 : span (Z 5) 516 0 = true := j_5_0_516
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
theorem h_6_1224_12 : span (Z 6) 12 1224 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1236_12 : span (Z 6) 12 1236 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1248_12 : span (Z 6) 12 1248 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1260_12 : span (Z 6) 12 1260 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1272_12 : span (Z 6) 12 1272 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1284_12 : span (Z 6) 12 1284 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1296_12 : span (Z 6) 12 1296 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1308_12 : span (Z 6) 12 1308 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1320_12 : span (Z 6) 12 1320 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1332_12 : span (Z 6) 12 1332 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1344_12 : span (Z 6) 12 1344 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1356_12 : span (Z 6) 12 1356 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1368_12 : span (Z 6) 12 1368 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1380_12 : span (Z 6) 12 1380 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1392_12 : span (Z 6) 12 1392 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1404_12 : span (Z 6) 12 1404 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1416_12 : span (Z 6) 12 1416 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1428_12 : span (Z 6) 12 1428 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1440_12 : span (Z 6) 12 1440 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1452_12 : span (Z 6) 12 1452 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1464_12 : span (Z 6) 12 1464 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1476_12 : span (Z 6) 12 1476 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1488_12 : span (Z 6) 12 1488 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1500_12 : span (Z 6) 12 1500 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1512_12 : span (Z 6) 12 1512 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1524_12 : span (Z 6) 12 1524 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1536_12 : span (Z 6) 12 1536 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1548_12 : span (Z 6) 12 1548 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1560_12 : span (Z 6) 12 1560 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1572_12 : span (Z 6) 12 1572 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1584_12 : span (Z 6) 12 1584 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1596_12 : span (Z 6) 12 1596 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1608_12 : span (Z 6) 12 1608 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1620_12 : span (Z 6) 12 1620 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1632_12 : span (Z 6) 12 1632 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1644_12 : span (Z 6) 12 1644 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1656_12 : span (Z 6) 12 1656 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1668_12 : span (Z 6) 12 1668 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1680_12 : span (Z 6) 12 1680 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1692_12 : span (Z 6) 12 1692 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1704_12 : span (Z 6) 12 1704 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1716_12 : span (Z 6) 12 1716 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1728_12 : span (Z 6) 12 1728 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1740_12 : span (Z 6) 12 1740 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1752_12 : span (Z 6) 12 1752 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1764_12 : span (Z 6) 12 1764 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1776_12 : span (Z 6) 12 1776 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1788_12 : span (Z 6) 12 1788 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1800_1 : span (Z 6) 1 1800 = true := by decide +kernel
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
theorem j_6_1224_24 : span (Z 6) 24 1224 = true := @span_join (Z 6) 12 1224 12 h_6_1224_12 h_6_1236_12
theorem j_6_1248_24 : span (Z 6) 24 1248 = true := @span_join (Z 6) 12 1248 12 h_6_1248_12 h_6_1260_12
theorem j_6_1272_24 : span (Z 6) 24 1272 = true := @span_join (Z 6) 12 1272 12 h_6_1272_12 h_6_1284_12
theorem j_6_1296_24 : span (Z 6) 24 1296 = true := @span_join (Z 6) 12 1296 12 h_6_1296_12 h_6_1308_12
theorem j_6_1320_24 : span (Z 6) 24 1320 = true := @span_join (Z 6) 12 1320 12 h_6_1320_12 h_6_1332_12
theorem j_6_1344_24 : span (Z 6) 24 1344 = true := @span_join (Z 6) 12 1344 12 h_6_1344_12 h_6_1356_12
theorem j_6_1368_24 : span (Z 6) 24 1368 = true := @span_join (Z 6) 12 1368 12 h_6_1368_12 h_6_1380_12
theorem j_6_1392_24 : span (Z 6) 24 1392 = true := @span_join (Z 6) 12 1392 12 h_6_1392_12 h_6_1404_12
theorem j_6_1416_24 : span (Z 6) 24 1416 = true := @span_join (Z 6) 12 1416 12 h_6_1416_12 h_6_1428_12
theorem j_6_1440_24 : span (Z 6) 24 1440 = true := @span_join (Z 6) 12 1440 12 h_6_1440_12 h_6_1452_12
theorem j_6_1464_24 : span (Z 6) 24 1464 = true := @span_join (Z 6) 12 1464 12 h_6_1464_12 h_6_1476_12
theorem j_6_1488_24 : span (Z 6) 24 1488 = true := @span_join (Z 6) 12 1488 12 h_6_1488_12 h_6_1500_12
theorem j_6_1512_24 : span (Z 6) 24 1512 = true := @span_join (Z 6) 12 1512 12 h_6_1512_12 h_6_1524_12
theorem j_6_1536_24 : span (Z 6) 24 1536 = true := @span_join (Z 6) 12 1536 12 h_6_1536_12 h_6_1548_12
theorem j_6_1560_24 : span (Z 6) 24 1560 = true := @span_join (Z 6) 12 1560 12 h_6_1560_12 h_6_1572_12
theorem j_6_1584_24 : span (Z 6) 24 1584 = true := @span_join (Z 6) 12 1584 12 h_6_1584_12 h_6_1596_12
theorem j_6_1608_24 : span (Z 6) 24 1608 = true := @span_join (Z 6) 12 1608 12 h_6_1608_12 h_6_1620_12
theorem j_6_1632_24 : span (Z 6) 24 1632 = true := @span_join (Z 6) 12 1632 12 h_6_1632_12 h_6_1644_12
theorem j_6_1656_24 : span (Z 6) 24 1656 = true := @span_join (Z 6) 12 1656 12 h_6_1656_12 h_6_1668_12
theorem j_6_1680_24 : span (Z 6) 24 1680 = true := @span_join (Z 6) 12 1680 12 h_6_1680_12 h_6_1692_12
theorem j_6_1704_24 : span (Z 6) 24 1704 = true := @span_join (Z 6) 12 1704 12 h_6_1704_12 h_6_1716_12
theorem j_6_1728_24 : span (Z 6) 24 1728 = true := @span_join (Z 6) 12 1728 12 h_6_1728_12 h_6_1740_12
theorem j_6_1752_24 : span (Z 6) 24 1752 = true := @span_join (Z 6) 12 1752 12 h_6_1752_12 h_6_1764_12
theorem j_6_1776_24 : span (Z 6) 24 1776 = true := @span_join (Z 6) 12 1776 12 h_6_1776_12 h_6_1788_12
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
theorem j_6_1200_48 : span (Z 6) 48 1200 = true := @span_join (Z 6) 24 1200 24 j_6_1200_24 j_6_1224_24
theorem j_6_1248_48 : span (Z 6) 48 1248 = true := @span_join (Z 6) 24 1248 24 j_6_1248_24 j_6_1272_24
theorem j_6_1296_48 : span (Z 6) 48 1296 = true := @span_join (Z 6) 24 1296 24 j_6_1296_24 j_6_1320_24
theorem j_6_1344_48 : span (Z 6) 48 1344 = true := @span_join (Z 6) 24 1344 24 j_6_1344_24 j_6_1368_24
theorem j_6_1392_48 : span (Z 6) 48 1392 = true := @span_join (Z 6) 24 1392 24 j_6_1392_24 j_6_1416_24
theorem j_6_1440_48 : span (Z 6) 48 1440 = true := @span_join (Z 6) 24 1440 24 j_6_1440_24 j_6_1464_24
theorem j_6_1488_48 : span (Z 6) 48 1488 = true := @span_join (Z 6) 24 1488 24 j_6_1488_24 j_6_1512_24
theorem j_6_1536_48 : span (Z 6) 48 1536 = true := @span_join (Z 6) 24 1536 24 j_6_1536_24 j_6_1560_24
theorem j_6_1584_48 : span (Z 6) 48 1584 = true := @span_join (Z 6) 24 1584 24 j_6_1584_24 j_6_1608_24
theorem j_6_1632_48 : span (Z 6) 48 1632 = true := @span_join (Z 6) 24 1632 24 j_6_1632_24 j_6_1656_24
theorem j_6_1680_48 : span (Z 6) 48 1680 = true := @span_join (Z 6) 24 1680 24 j_6_1680_24 j_6_1704_24
theorem j_6_1728_48 : span (Z 6) 48 1728 = true := @span_join (Z 6) 24 1728 24 j_6_1728_24 j_6_1752_24
theorem j_6_1776_25 : span (Z 6) 25 1776 = true := @span_join (Z 6) 24 1776 1 j_6_1776_24 h_6_1800_1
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
theorem j_6_1152_96 : span (Z 6) 96 1152 = true := @span_join (Z 6) 48 1152 48 j_6_1152_48 j_6_1200_48
theorem j_6_1248_96 : span (Z 6) 96 1248 = true := @span_join (Z 6) 48 1248 48 j_6_1248_48 j_6_1296_48
theorem j_6_1344_96 : span (Z 6) 96 1344 = true := @span_join (Z 6) 48 1344 48 j_6_1344_48 j_6_1392_48
theorem j_6_1440_96 : span (Z 6) 96 1440 = true := @span_join (Z 6) 48 1440 48 j_6_1440_48 j_6_1488_48
theorem j_6_1536_96 : span (Z 6) 96 1536 = true := @span_join (Z 6) 48 1536 48 j_6_1536_48 j_6_1584_48
theorem j_6_1632_96 : span (Z 6) 96 1632 = true := @span_join (Z 6) 48 1632 48 j_6_1632_48 j_6_1680_48
theorem j_6_1728_73 : span (Z 6) 73 1728 = true := @span_join (Z 6) 48 1728 25 j_6_1728_48 j_6_1776_25
theorem j_6_0_192 : span (Z 6) 192 0 = true := @span_join (Z 6) 96 0 96 j_6_0_96 j_6_96_96
theorem j_6_192_192 : span (Z 6) 192 192 = true := @span_join (Z 6) 96 192 96 j_6_192_96 j_6_288_96
theorem j_6_384_192 : span (Z 6) 192 384 = true := @span_join (Z 6) 96 384 96 j_6_384_96 j_6_480_96
theorem j_6_576_192 : span (Z 6) 192 576 = true := @span_join (Z 6) 96 576 96 j_6_576_96 j_6_672_96
theorem j_6_768_192 : span (Z 6) 192 768 = true := @span_join (Z 6) 96 768 96 j_6_768_96 j_6_864_96
theorem j_6_960_192 : span (Z 6) 192 960 = true := @span_join (Z 6) 96 960 96 j_6_960_96 j_6_1056_96
theorem j_6_1152_192 : span (Z 6) 192 1152 = true := @span_join (Z 6) 96 1152 96 j_6_1152_96 j_6_1248_96
theorem j_6_1344_192 : span (Z 6) 192 1344 = true := @span_join (Z 6) 96 1344 96 j_6_1344_96 j_6_1440_96
theorem j_6_1536_192 : span (Z 6) 192 1536 = true := @span_join (Z 6) 96 1536 96 j_6_1536_96 j_6_1632_96
theorem j_6_0_384 : span (Z 6) 384 0 = true := @span_join (Z 6) 192 0 192 j_6_0_192 j_6_192_192
theorem j_6_384_384 : span (Z 6) 384 384 = true := @span_join (Z 6) 192 384 192 j_6_384_192 j_6_576_192
theorem j_6_768_384 : span (Z 6) 384 768 = true := @span_join (Z 6) 192 768 192 j_6_768_192 j_6_960_192
theorem j_6_1152_384 : span (Z 6) 384 1152 = true := @span_join (Z 6) 192 1152 192 j_6_1152_192 j_6_1344_192
theorem j_6_1536_265 : span (Z 6) 265 1536 = true := @span_join (Z 6) 192 1536 73 j_6_1536_192 j_6_1728_73
theorem j_6_0_768 : span (Z 6) 768 0 = true := @span_join (Z 6) 384 0 384 j_6_0_384 j_6_384_384
theorem j_6_768_768 : span (Z 6) 768 768 = true := @span_join (Z 6) 384 768 384 j_6_768_384 j_6_1152_384
theorem j_6_0_1536 : span (Z 6) 1536 0 = true := @span_join (Z 6) 768 0 768 j_6_0_768 j_6_768_768
theorem j_6_0_1801 : span (Z 6) 1801 0 = true := @span_join (Z 6) 1536 0 265 j_6_0_1536 j_6_1536_265
theorem z_6 : span (Z 6) 1801 0 = true := j_6_0_1801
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
theorem h_7_984_12 : span (Z 7) 12 984 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_996_12 : span (Z 7) 12 996 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1008_12 : span (Z 7) 12 1008 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1020_12 : span (Z 7) 12 1020 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1032_12 : span (Z 7) 12 1032 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1044_12 : span (Z 7) 12 1044 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1056_12 : span (Z 7) 12 1056 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1068_12 : span (Z 7) 12 1068 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1080_12 : span (Z 7) 12 1080 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1092_12 : span (Z 7) 12 1092 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1104_12 : span (Z 7) 12 1104 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1116_12 : span (Z 7) 12 1116 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1128_12 : span (Z 7) 12 1128 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1140_12 : span (Z 7) 12 1140 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1152_12 : span (Z 7) 12 1152 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1164_12 : span (Z 7) 12 1164 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1176_12 : span (Z 7) 12 1176 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1188_12 : span (Z 7) 12 1188 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1200_12 : span (Z 7) 12 1200 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1212_12 : span (Z 7) 12 1212 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1224_12 : span (Z 7) 12 1224 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1236_12 : span (Z 7) 12 1236 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1248_6 : span (Z 7) 6 1248 = true := by decide +kernel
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
theorem j_7_984_24 : span (Z 7) 24 984 = true := @span_join (Z 7) 12 984 12 h_7_984_12 h_7_996_12
theorem j_7_1008_24 : span (Z 7) 24 1008 = true := @span_join (Z 7) 12 1008 12 h_7_1008_12 h_7_1020_12
theorem j_7_1032_24 : span (Z 7) 24 1032 = true := @span_join (Z 7) 12 1032 12 h_7_1032_12 h_7_1044_12
theorem j_7_1056_24 : span (Z 7) 24 1056 = true := @span_join (Z 7) 12 1056 12 h_7_1056_12 h_7_1068_12
theorem j_7_1080_24 : span (Z 7) 24 1080 = true := @span_join (Z 7) 12 1080 12 h_7_1080_12 h_7_1092_12
theorem j_7_1104_24 : span (Z 7) 24 1104 = true := @span_join (Z 7) 12 1104 12 h_7_1104_12 h_7_1116_12
theorem j_7_1128_24 : span (Z 7) 24 1128 = true := @span_join (Z 7) 12 1128 12 h_7_1128_12 h_7_1140_12
theorem j_7_1152_24 : span (Z 7) 24 1152 = true := @span_join (Z 7) 12 1152 12 h_7_1152_12 h_7_1164_12
theorem j_7_1176_24 : span (Z 7) 24 1176 = true := @span_join (Z 7) 12 1176 12 h_7_1176_12 h_7_1188_12
theorem j_7_1200_24 : span (Z 7) 24 1200 = true := @span_join (Z 7) 12 1200 12 h_7_1200_12 h_7_1212_12
theorem j_7_1224_24 : span (Z 7) 24 1224 = true := @span_join (Z 7) 12 1224 12 h_7_1224_12 h_7_1236_12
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
theorem j_7_960_48 : span (Z 7) 48 960 = true := @span_join (Z 7) 24 960 24 j_7_960_24 j_7_984_24
theorem j_7_1008_48 : span (Z 7) 48 1008 = true := @span_join (Z 7) 24 1008 24 j_7_1008_24 j_7_1032_24
theorem j_7_1056_48 : span (Z 7) 48 1056 = true := @span_join (Z 7) 24 1056 24 j_7_1056_24 j_7_1080_24
theorem j_7_1104_48 : span (Z 7) 48 1104 = true := @span_join (Z 7) 24 1104 24 j_7_1104_24 j_7_1128_24
theorem j_7_1152_48 : span (Z 7) 48 1152 = true := @span_join (Z 7) 24 1152 24 j_7_1152_24 j_7_1176_24
theorem j_7_1200_48 : span (Z 7) 48 1200 = true := @span_join (Z 7) 24 1200 24 j_7_1200_24 j_7_1224_24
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
theorem j_7_960_96 : span (Z 7) 96 960 = true := @span_join (Z 7) 48 960 48 j_7_960_48 j_7_1008_48
theorem j_7_1056_96 : span (Z 7) 96 1056 = true := @span_join (Z 7) 48 1056 48 j_7_1056_48 j_7_1104_48
theorem j_7_1152_96 : span (Z 7) 96 1152 = true := @span_join (Z 7) 48 1152 48 j_7_1152_48 j_7_1200_48
theorem j_7_0_192 : span (Z 7) 192 0 = true := @span_join (Z 7) 96 0 96 j_7_0_96 j_7_96_96
theorem j_7_192_192 : span (Z 7) 192 192 = true := @span_join (Z 7) 96 192 96 j_7_192_96 j_7_288_96
theorem j_7_384_192 : span (Z 7) 192 384 = true := @span_join (Z 7) 96 384 96 j_7_384_96 j_7_480_96
theorem j_7_576_192 : span (Z 7) 192 576 = true := @span_join (Z 7) 96 576 96 j_7_576_96 j_7_672_96
theorem j_7_768_192 : span (Z 7) 192 768 = true := @span_join (Z 7) 96 768 96 j_7_768_96 j_7_864_96
theorem j_7_960_192 : span (Z 7) 192 960 = true := @span_join (Z 7) 96 960 96 j_7_960_96 j_7_1056_96
theorem j_7_1152_102 : span (Z 7) 102 1152 = true := @span_join (Z 7) 96 1152 6 j_7_1152_96 h_7_1248_6
theorem j_7_0_384 : span (Z 7) 384 0 = true := @span_join (Z 7) 192 0 192 j_7_0_192 j_7_192_192
theorem j_7_384_384 : span (Z 7) 384 384 = true := @span_join (Z 7) 192 384 192 j_7_384_192 j_7_576_192
theorem j_7_768_384 : span (Z 7) 384 768 = true := @span_join (Z 7) 192 768 192 j_7_768_192 j_7_960_192
theorem j_7_0_768 : span (Z 7) 768 0 = true := @span_join (Z 7) 384 0 384 j_7_0_384 j_7_384_384
theorem j_7_768_486 : span (Z 7) 486 768 = true := @span_join (Z 7) 384 768 102 j_7_768_384 j_7_1152_102
theorem j_7_0_1254 : span (Z 7) 1254 0 = true := @span_join (Z 7) 768 0 486 j_7_0_768 j_7_768_486
theorem z_7 : span (Z 7) 1254 0 = true := j_7_0_1254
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
theorem h_8_60_11 : span (Z 8) 11 60 = true := by decide +kernel
theorem j_8_0_24 : span (Z 8) 24 0 = true := @span_join (Z 8) 12 0 12 h_8_0_12 h_8_12_12
theorem j_8_24_24 : span (Z 8) 24 24 = true := @span_join (Z 8) 12 24 12 h_8_24_12 h_8_36_12
theorem j_8_48_23 : span (Z 8) 23 48 = true := @span_join (Z 8) 12 48 11 h_8_48_12 h_8_60_11
theorem j_8_0_48 : span (Z 8) 48 0 = true := @span_join (Z 8) 24 0 24 j_8_0_24 j_8_24_24
theorem j_8_0_71 : span (Z 8) 71 0 = true := @span_join (Z 8) 48 0 23 j_8_0_48 j_8_48_23
theorem z_8 : span (Z 8) 71 0 = true := j_8_0_71
set_option maxRecDepth 1000000 in
theorem h_9_0_1 : span (Z 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z 9) 1 0 = true := h_9_0_1

set_option maxRecDepth 1000000 in
theorem lower : ∀ t : ℕ, HasCircuitSize 7 fT t → 10 ≤ t := by
  refine prove_base 7 112 9 fT rowsT xsT poolT NN NB HB HT PT
    ⟨fun i => (9 : ℕ).testBit i.val, fun i => (73 : ℕ).testBit i.val, by decide +kernel⟩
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

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 15]⟩], 16⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_101805__k10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_101805__k10 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919372876210990700029485776896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919372876210990700029485776896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_101805__k10.upper, PEqualNP.Outside.V_meta_101805__k10.lower⟩
