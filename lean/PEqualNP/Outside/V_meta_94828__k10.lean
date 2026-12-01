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
namespace PEqualNP.Outside.V_meta_94828__k10
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0x1155135715551757) 64) 0x1155135f1555175f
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
def rowsT : List ℕ := [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 35, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0x1080108045002, 0x2804200420114008, 0xa010801080450022, 0x804200420114008a, 0x108010804500228, 0x4200420114008a0, 0x1080108045002280, 0x4200420114008a01, 0x801080450022804, 0x200420114008a010, 0x8010804500228042, 0x420114008a0108, 0x108045002280420, 0x420114008a01080, 0x1080450022804200, 0x420114008a010801, 0x804500228042004, 0x20114008a0108010, 0x8045002280420042, 0x114008a01080108, 0x450022804200420, 0x114008a010801080, 0x4500228042004201, 0x14008a0108010804, 0x5002280420042011, 0x4008a01080108045, 0x22804200420114, 0x8a010801080450, 0x228042004201140, 0x8a0108010804500, 0x2280420042011400, 0x8a01080108045002, 0x2804200420114008, 0xa010801080450022, 0x804200420114008a, 0x108010804500228, 0x4200420114008a0, 0x1080108045002280, 0x4200420114008a01, 0x801080450022804, 0x200420114008a010, 0x8010804500228042, 0x420114008a0108, 0x108045002280420, 0x420114008a01080, 0x1080450022804200, 0x420114008a010801, 0x804500228042004, 0x20114008a0108010, 0x8045002280420042, 0x114008a01080108, 0x450022804200420, 0x114008a010801080, 0x4500228042004201, 0x14008a0108010804, 0x5002280420042011, 0x4008a01080108045, 0x22804200420114, 0x8a010801080450, 0x228042004201140, 0x8a0108010804500, 0x2280420042011400, 0x8a01080108045002, 0x2804200420114008, 0xafffffffffffffff, 0xc000000000000000, 0xffffffffffffffff, 0xfffffffffffffff0, 0x3f, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffc0000, 0xfffff, 0xffffffffffffffff, 0xffffffffff000000, 0x3ffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffc00000000, 0xfffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfff0000000000000, 0x3fffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffffffc, 0xf, 0xffffffffffffffff, 0xffffffffffffff00, 0x3ff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffc00000, 0xffffff, 0xffffffffffffffff, 0xfffffffff0000000, 0x3fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffff000000000, 0x3fffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffc0000000000000, 0xffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff], fw [0x28515250a162a4, 0xb0a1454942858a92, 0xc28515250a162a4b, 0xa1454942858a92c, 0x28515250a162a4b0, 0xa1454942858a92c2, 0x8515250a162a4b0a, 0x1454942858a92c28, 0x515250a162a4b0a1, 0x454942858a92c285, 0x15250a162a4b0a14, 0x54942858a92c2851, 0x5250a162a4b0a145, 0x4942858a92c28515, 0x250a162a4b0a1454, 0x942858a92c285152, 0x50a162a4b0a14549, 0x42858a92c2851525, 0xa162a4b0a145494, 0x2858a92c28515250, 0xa162a4b0a1454942, 0x858a92c28515250a, 0x162a4b0a14549428, 0x58a92c28515250a1, 0x62a4b0a145494285, 0x8a92c28515250a16, 0x2a4b0a1454942858, 0xa92c28515250a162, 0xa4b0a1454942858a, 0x92c28515250a162a, 0x4b0a1454942858a9, 0x2c28515250a162a4, 0xb0a1454942858a92, 0xc28515250a162a4b, 0xa1454942858a92c, 0x28515250a162a4b0, 0xa1454942858a92c2, 0x8515250a162a4b0a, 0x1454942858a92c28, 0x515250a162a4b0a1, 0x454942858a92c285, 0x15250a162a4b0a14, 0x54942858a92c2851, 0x5250a162a4b0a145, 0x4942858a92c28515, 0x250a162a4b0a1454, 0x942858a92c285152, 0x50a162a4b0a14549, 0x42858a92c2851525, 0xa162a4b0a145494, 0x2858a92c28515250, 0xa162a4b0a1454942, 0x858a92c28515250a, 0x162a4b0a14549428, 0x58a92c28515250a1, 0x62a4b0a145494285, 0x8a92c28515250a16, 0x2a4b0a1454942858, 0xa92c28515250a162, 0xa4b0a1454942858a, 0x92c28515250a162a, 0x4b0a1454942858a9, 0x2c28515250a162a4, 0xb0a1454942858a92, 0xcfffffffffffffff, 0xffffffffffffffff, 0x3, 0xffffffffffffffff, 0xffffffffffffffc0, 0xff, 0xfffffffffffffc00, 0xfff, 0xffffffffffffc000, 0xffff, 0xffffffffffffffff, 0xfffffffffff00000, 0x3fffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffff0000000, 0x3fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffff000000000, 0x3fffffffff, 0xffffff0000000000, 0x3ffffffffff, 0xfffff00000000000, 0x3fffffffffff, 0xffff000000000000, 0x3ffffffffffff, 0xffffffffffffffff, 0xffc0000000000000, 0xffffffffffffff, 0xffffffffffffffff, 0xf000000000000000, 0x3fffffffffffffff, 0xffffffffffffffff, 0xfffffffffffffff0, 0x3f, 0xffffffffffffffff, 0xfffffffffffffc00, 0xfff, 0xffffffffffffc000, 0xffff, 0xfffffffffffc0000, 0xfffff, 0xffffffffffffffff, 0xffffffffff000000, 0x3ffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffff00000000, 0x3ffffffff, 0xffffffffffffffff, 0xffffffc000000000, 0xffffffffff, 0xfffffc0000000000, 0xfffffffffff, 0xffffc00000000000, 0xffffffffffff, 0xfffc000000000000, 0xfffffffffffff, 0xffffffffffffffff, 0xff00000000000000, 0x3ffffffffffffff, 0xffffffffffffffff, 0xc000000000000000], fw [0xb2626462c984c8, 0xc2c989918b261323, 0xb2626462c984c8c, 0x2c989918b2613230, 0xb2626462c984c8c2, 0xc989918b2613230b, 0x2626462c984c8c2c, 0x989918b2613230b2, 0x626462c984c8c2c9, 0x89918b2613230b26, 0x26462c984c8c2c98, 0x9918b2613230b262, 0x6462c984c8c2c989, 0x918b2613230b2626, 0x462c984c8c2c9899, 0x18b2613230b26264, 0x62c984c8c2c98991, 0x8b2613230b262646, 0x2c984c8c2c989918, 0xb2613230b2626462, 0xc984c8c2c989918b, 0x2613230b2626462c, 0x984c8c2c989918b2, 0x613230b2626462c9, 0x84c8c2c989918b26, 0x13230b2626462c98, 0x4c8c2c989918b261, 0x3230b2626462c984, 0xc8c2c989918b2613, 0x230b2626462c984c, 0x8c2c989918b26132, 0x30b2626462c984c8, 0xc2c989918b261323, 0xb2626462c984c8c, 0x2c989918b2613230, 0xb2626462c984c8c2, 0xc989918b2613230b, 0x2626462c984c8c2c, 0x989918b2613230b2, 0x626462c984c8c2c9, 0x89918b2613230b26, 0x26462c984c8c2c98, 0x9918b2613230b262, 0x6462c984c8c2c989, 0x918b2613230b2626, 0x462c984c8c2c9899, 0x18b2613230b26264, 0x62c984c8c2c98991, 0x8b2613230b262646, 0x2c984c8c2c989918, 0xb2613230b2626462, 0xc984c8c2c989918b, 0x2613230b2626462c, 0x984c8c2c989918b2, 0x613230b2626462c9, 0x84c8c2c989918b26, 0x13230b2626462c98, 0x4c8c2c989918b261, 0x3230b2626462c984, 0xc8c2c989918b2613, 0x230b2626462c984c, 0x8c2c989918b26132, 0x30b2626462c984c8, 0xc2c989918b261323, 0xfffffffffffffff, 0xffffffffffffffff, 0xfffffffffffffffc, 0x0, 0x0, 0xff, 0xffffffffffffffff, 0xfffffffffffff000, 0x0, 0xffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffc00000, 0x0, 0x3ffffff, 0xffffffffffffffff, 0xffffffffc0000000, 0xffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffc000000000, 0x0, 0x3ffffffffff, 0xffffffffffffffff, 0xffffc00000000000, 0x0, 0x3ffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff00000000000000, 0x3ffffffffffffff, 0xffffffffffffffff, 0xc000000000000000, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffc0, 0x0, 0x0, 0xfff, 0xffffffffffffffff, 0xffffffffffff0000, 0x0, 0xfffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffc000000, 0x0, 0x3fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffff0000000000, 0x0, 0xfffffffffff, 0xffffffffffffffff, 0xffff000000000000, 0x0, 0xfffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfc00000000000000, 0xfffffffffffffff, 0xffffffffffffffff], fw [0xc38387830e070f, 0x30e0e1e0c381c3c, 0xc38387830e070f0, 0x30e0e1e0c381c3c0, 0xc38387830e070f03, 0xe0e1e0c381c3c0c, 0x38387830e070f030, 0xe0e1e0c381c3c0c3, 0x8387830e070f030e, 0xe1e0c381c3c0c38, 0x387830e070f030e0, 0xe1e0c381c3c0c383, 0x87830e070f030e0e, 0x1e0c381c3c0c3838, 0x7830e070f030e0e1, 0xe0c381c3c0c38387, 0x830e070f030e0e1e, 0xc381c3c0c383878, 0x30e070f030e0e1e0, 0xc381c3c0c3838783, 0xe070f030e0e1e0c, 0x381c3c0c38387830, 0xe070f030e0e1e0c3, 0x81c3c0c38387830e, 0x70f030e0e1e0c38, 0x1c3c0c38387830e0, 0x70f030e0e1e0c381, 0xc3c0c38387830e07, 0xf030e0e1e0c381c, 0x3c0c38387830e070, 0xf030e0e1e0c381c3, 0xc0c38387830e070f, 0x30e0e1e0c381c3c, 0xc38387830e070f0, 0x30e0e1e0c381c3c0, 0xc38387830e070f03, 0xe0e1e0c381c3c0c, 0x38387830e070f030, 0xe0e1e0c381c3c0c3, 0x8387830e070f030e, 0xe1e0c381c3c0c38, 0x387830e070f030e0, 0xe1e0c381c3c0c383, 0x87830e070f030e0e, 0x1e0c381c3c0c3838, 0x7830e070f030e0e1, 0xe0c381c3c0c38387, 0x830e070f030e0e1e, 0xc381c3c0c383878, 0x30e070f030e0e1e0, 0xc381c3c0c3838783, 0xe070f030e0e1e0c, 0x381c3c0c38387830, 0xe070f030e0e1e0c3, 0x81c3c0c38387830e, 0x70f030e0e1e0c38, 0x1c3c0c38387830e0, 0x70f030e0e1e0c381, 0xc3c0c38387830e07, 0xf030e0e1e0c381c, 0x3c0c38387830e070, 0xf030e0e1e0c381c3, 0xc0c38387830e070f, 0x30e0e1e0c381c3c, 0xfffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffff00, 0x0, 0x0, 0x0, 0xffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffc000000, 0x0, 0x0, 0xffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffc0000000000, 0x0, 0x0, 0x0, 0x3ffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfc00000000000000, 0x0, 0x0, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffff000, 0x0, 0x0, 0x0, 0xfffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffc0000000, 0x0, 0x3ffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffff00000000000, 0x0, 0x0, 0x0, 0xfffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xf000000000000000, 0x0], fw [0xfc03f803f007f0, 0x3f00fe00fc01fc0, 0xfc03f803f007f00, 0x3f00fe00fc01fc00, 0xfc03f803f007f003, 0xf00fe00fc01fc00f, 0xc03f803f007f003f, 0xfe00fc01fc00fc, 0x3f803f007f003f0, 0xfe00fc01fc00fc0, 0x3f803f007f003f00, 0xfe00fc01fc00fc03, 0xf803f007f003f00f, 0xe00fc01fc00fc03f, 0x803f007f003f00fe, 0xfc01fc00fc03f8, 0x3f007f003f00fe0, 0xfc01fc00fc03f80, 0x3f007f003f00fe00, 0xfc01fc00fc03f803, 0xf007f003f00fe00f, 0xc01fc00fc03f803f, 0x7f003f00fe00fc, 0x1fc00fc03f803f0, 0x7f003f00fe00fc0, 0x1fc00fc03f803f00, 0x7f003f00fe00fc01, 0xfc00fc03f803f007, 0xf003f00fe00fc01f, 0xc00fc03f803f007f, 0x3f00fe00fc01fc, 0xfc03f803f007f0, 0x3f00fe00fc01fc0, 0xfc03f803f007f00, 0x3f00fe00fc01fc00, 0xfc03f803f007f003, 0xf00fe00fc01fc00f, 0xc03f803f007f003f, 0xfe00fc01fc00fc, 0x3f803f007f003f0, 0xfe00fc01fc00fc0, 0x3f803f007f003f00, 0xfe00fc01fc00fc03, 0xf803f007f003f00f, 0xe00fc01fc00fc03f, 0x803f007f003f00fe, 0xfc01fc00fc03f8, 0x3f007f003f00fe0, 0xfc01fc00fc03f80, 0x3f007f003f00fe00, 0xfc01fc00fc03f803, 0xf007f003f00fe00f, 0xc01fc00fc03f803f, 0x7f003f00fe00fc, 0x1fc00fc03f803f0, 0x7f003f00fe00fc0, 0x1fc00fc03f803f00, 0x7f003f00fe00fc01, 0xfc00fc03f803f007, 0xf003f00fe00fc01f, 0xc00fc03f803f007f, 0x3f00fe00fc01fc, 0xfc03f803f007f0, 0x3f00fe00fc01fc0, 0xfffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffff0000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffc000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffff00000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x3ffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfff0000000000000, 0x0, 0x0, 0x0, 0x0, 0x0], fw [0xfffc0003fff800, 0x3fff0000fffe000, 0xfffc0003fff8000, 0x3fff0000fffe0000, 0xfffc0003fff80003, 0xfff0000fffe0000f, 0xffc0003fff80003f, 0xff0000fffe0000ff, 0xfc0003fff80003ff, 0xf0000fffe0000fff, 0xc0003fff80003fff, 0xfffe0000fffc, 0x3fff80003fff0, 0xfffe0000fffc0, 0x3fff80003fff00, 0xfffe0000fffc00, 0x3fff80003fff000, 0xfffe0000fffc000, 0x3fff80003fff0000, 0xfffe0000fffc0003, 0xfff80003fff0000f, 0xffe0000fffc0003f, 0xff80003fff0000ff, 0xfe0000fffc0003ff, 0xf80003fff0000fff, 0xe0000fffc0003fff, 0x80003fff0000fffe, 0xfffc0003fff8, 0x3fff0000fffe0, 0xfffc0003fff80, 0x3fff0000fffe00, 0xfffc0003fff800, 0x3fff0000fffe000, 0xfffc0003fff8000, 0x3fff0000fffe0000, 0xfffc0003fff80003, 0xfff0000fffe0000f, 0xffc0003fff80003f, 0xff0000fffe0000ff, 0xfc0003fff80003ff, 0xf0000fffe0000fff, 0xc0003fff80003fff, 0xfffe0000fffc, 0x3fff80003fff0, 0xfffe0000fffc0, 0x3fff80003fff00, 0xfffe0000fffc00, 0x3fff80003fff000, 0xfffe0000fffc000, 0x3fff80003fff0000, 0xfffe0000fffc0003, 0xfff80003fff0000f, 0xffe0000fffc0003f, 0xff80003fff0000ff, 0xfe0000fffc0003ff, 0xf80003fff0000fff, 0xe0000fffc0003fff, 0x80003fff0000fffe, 0xfffc0003fff8, 0x3fff0000fffe0, 0xfffc0003fff80, 0x3fff0000fffe00, 0xfffc0003fff800, 0x3fff0000fffe000, 0xfffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffff00000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffc00000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0], fw [0xfffffffc000000, 0x3fffffff0000000, 0xfffffffc0000000, 0x3fffffff00000000, 0xfffffffc00000003, 0xfffffff00000000f, 0xffffffc00000003f, 0xffffff00000000ff, 0xfffffc00000003ff, 0xfffff00000000fff, 0xffffc00000003fff, 0xffff00000000ffff, 0xfffc00000003ffff, 0xfff00000000fffff, 0xffc00000003fffff, 0xff00000000ffffff, 0xfc00000003ffffff, 0xf00000000fffffff, 0xc00000003fffffff, 0xfffffffc, 0x3fffffff0, 0xfffffffc0, 0x3fffffff00, 0xfffffffc00, 0x3fffffff000, 0xfffffffc000, 0x3fffffff0000, 0xfffffffc0000, 0x3fffffff00000, 0xfffffffc00000, 0x3fffffff000000, 0xfffffffc000000, 0x3fffffff0000000, 0xfffffffc0000000, 0x3fffffff00000000, 0xfffffffc00000003, 0xfffffff00000000f, 0xffffffc00000003f, 0xffffff00000000ff, 0xfffffc00000003ff, 0xfffff00000000fff, 0xffffc00000003fff, 0xffff00000000ffff, 0xfffc00000003ffff, 0xfff00000000fffff, 0xffc00000003fffff, 0xff00000000ffffff, 0xfc00000003ffffff, 0xf00000000fffffff, 0xc00000003fffffff, 0xfffffffc, 0x3fffffff0, 0xfffffffc0, 0x3fffffff00, 0xfffffffc00, 0x3fffffff000, 0xfffffffc000, 0x3fffffff0000, 0xfffffffc0000, 0x3fffffff00000, 0xfffffffc00000, 0x3fffffff000000, 0xfffffffc000000, 0x3fffffff0000000, 0xfffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]]
def NN : ℕ → ℕ
  | 4 => 10
  | 5 => 55
  | 6 => 160
  | 7 => 341
  | 8 => 76
  | 9 => 1
  | _ => 0
def HTl4 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xeea97dceb6273408, 0xb4e3632b9825a5eb, 0x745a928361e7ede3, 0x59c220a24acf16f6, 0x3d25d55727633c95]]
def HTl5 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffc0d93e7, 0xf4f0dd74f413ce6b, 0xf36a3f50f05490c8, 0xed81eba5ebae970f, 0xe7ce4147e644101c, 0xe184d337df1ecee6, 0xd41ec13dc4076d7b, 0xbb73938cae1818e7, 0xa9220361a04c0ad5, 0x98558025951edeaf, 0x93b85df47ea3f76c, 0x77f9281a74007213, 0x6f5bfbd56e9d5213, 0x6d2e890363f8e5b0, 0x6308ff0b62f04975, 0x616026f860de5960, 0x5f4dfa69576bf041, 0x50965a6b49a784cd, 0x3a60c3573a2aee98, 0x3905260938f9458c, 0x3792c4d130cd8223, 0x274e2b2f24f5ec69, 0x24dbfeaa246855d6, 0x2379dd1b1b742d7c, 0x1805b22b17dad8f0, 0x15adf7b20aceaaae, 0x947f3f507d34c8d, 0x6bd1f92053a8dd5]]
def HTl6 : List ℕ := [fw [0x65fe76d662aede9b, 0x5f5305d55e742f3a, 0x5db6042e5c5313aa, 0x5b76dad658c084dc, 0x583301ac52a75238, 0x5208c02c5149bfaf, 0x508a75b0503bde14, 0x500e93804e720e0c, 0x4e50782549a784cd, 0x47f36b6c47e38c9c, 0x44a9b9f5412b8af3, 0x3e8f2fbe3dadf3e1, 0x38cb0f113855f155, 0x37dc003937c5001f, 0x3765dc9836d9fba6, 0x363efe9235fe5ecd, 0x354341813497de12, 0x33a63fda28d95b20, 0x24e225802327e154, 0x2202675d20e7f749, 0x1d8a9f561bed9daf, 0x1bd43a8e1bd155bf, 0x1ac7d52019b0fe16, 0x16da47e416703be7, 0x15fc97b714dff231, 0x138a6b321316c25e, 0x122849a31227bd93, 0x11a5209d1044bd9b, 0x1039dd1a0d654892, 0x9eff9ed062b04ed, 0x60ebcfd04d865ce, 0x4332088023fa716], fw [0xce8c15cfcdb34b8a, 0xcd714626c8b938ea, 0xc2cd2dc5bfc6de17, 0xbc53ad95bab4aebc, 0xb7f0b2c8b7a07a40, 0xb2df04dab25c7f8a, 0xb17444e5b0afc900, 0xaeacab18acc2ef42, 0xabf59cb5ab5306e7, 0xaa220014a9eb891c, 0xa8850861a85c52ac, 0xa801dbc6a6bf4a75, 0xa664da1fa245e4a2, 0xa1dde17e9ea605bf, 0x9d4b65179d309e8b, 0x9c077b1d9a40c38e, 0x99fc55cd99d38d04, 0x99635408983d0383, 0x97d06fe98f56ae15, 0x8e44b4518db9ac6e, 0x88cd1c8087a5eb69, 0x8788cc55869134eb, 0x8400021583cd4b37, 0x83cad6c88266ca7c, 0x7c9747027ba910ad, 0x7a1e57d478c5901d, 0x77141f55762cd165, 0x74fe415b70018b9e, 0x6d548a866cffd77c, 0x6ba26b546af8d070, 0x6a6977036901f938, 0x679b787d6764f791], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfd317f54fc0ef5e0, 0xfa71f439fa33bbb7, 0xf97d1731f94c2baa, 0xf7f66078f6665cb1, 0xf18c491af11487c4, 0xf00bee75ef963afc, 0xed81eba5ea8704e6, 0xea1b9f30e8eb6baa, 0xe60a9fb9e5c46261, 0xe4af5b77e39f49fc, 0xe218abd8e0e6fc66, 0xe0c97f10df8f95a3, 0xdf02fd50da4f1b36, 0xd960d072d8159aec, 0xd570de57d2c9cbe6, 0xd0403df9d0333fbf]]
def HTl7 : List ℕ := [fw [0x2e132f542dcc7a36, 0x2c2bd1f92be970fa, 0x2bae46b629e97cf1, 0x2904827928ab8676, 0x28637b642755789a, 0x26a3bfa426144920, 0x25cabcac2594cc38, 0x25561e9e24e0f8b0, 0x24accb5523464a9a, 0x232ef885218930b9, 0x213561df2062cf54, 0x1efb51891d94d0ce, 0x1d8a9f561c9a1950, 0x1c173de41bed9daf, 0x1afdd7f219c23e73, 0x19bf110e19288baf, 0x190f288e190c43bf, 0x18a24f55180fe667, 0x17c10de417a4c5f4, 0x165a8d29163e4539, 0x154c5e2613ab29e7, 0x12e919bf127a03b8, 0x10f4022b105cc9a1, 0xf7e5ab60f316da4, 0xf043ecf0e5b4373, 0xe491fd50e121a81, 0xdf5d2910d67c16f, 0xd18f40b0b330723, 0x88f17ff08869e52, 0x62b04ed038e5eb9, 0x272775501a2e991, 0x1729099000bb895], fw [0x59ed253159897463, 0x58d6ce6c5833e3ae, 0x5822f3a857fe308e, 0x56c0f07256a4a882, 0x56461af7556defac, 0x549f5e10536be13b, 0x53439dc851e8079b, 0x50d3ded14eb60067, 0x4da77b6a4d651a6b, 0x4d48d27b4cd45956, 0x4c6cd19c4c639170, 0x4c567f514b018032, 0x4a53140749029bc0, 0x4680e72245500666, 0x438178f5422234a4, 0x4219fb2a412e7adb, 0x40b72cb440b37a6f, 0x40a1d9ff40838235, 0x406199af3f38e238, 0x3f3259933e15c2c1, 0x3df97ad13d207a94, 0x3d0e33903ce15ea7, 0x3c26e76c3bf01653, 0x3ab30d2238f23ce5, 0x386b07c73855f155, 0x375b24fb36a08b43, 0x365a4deb35454701, 0x34ffee1f33987054, 0x3379ec923231ef99, 0x31d9661c30e2e266, 0x30e12dda30abee0c, 0x2f1d1c1c2e215f09], fw [0x824df1768122c831, 0x8119ddb87fde2940, 0x7fb532be7f080601, 0x7e0f61dd7df319ed, 0x7d9c47507cf120f1, 0x7caab95d7c9ab33b, 0x7adc28d07997d592, 0x79432234780068b0, 0x77be07b177bd20a7, 0x752461ef7354c151, 0x72ae6e9d729bfc6d, 0x729852e270f7617c, 0x70393b1170328307, 0x6f724a406db6a78d, 0x6c8f11546c1c3afe, 0x6a577d35693c7cdb, 0x68e7eb25689205bb, 0x6877e01d686eb007, 0x67fc909367f8dc4d, 0x67b67b4e667fd4b2, 0x65601d95654fdc6b, 0x651dbc9664a60369, 0x649fe59163acade3, 0x634c6233633964d6, 0x6248e635623b0c22, 0x61d1e70b61c84d64, 0x613de8cf5eaff826, 0x5e742f3a5dfb3417, 0x5d6bbfc45d5a75da, 0x5d4f77d45c93b86c, 0x5c5d2a0e5b53462b, 0x5af0f22e5a50d7dc], fw [0xbf738a29bf31292a, 0xbe3a7389bd798639, 0xb8a64984b7b9c7fd, 0xb5de724bb4db6840, 0xb47b0f94b373ea75, 0xb20d69bab2084e31, 0xb09aa879aea03771, 0xacc01156aace0a8c, 0xaab1c29ca9c4f712, 0xa9412c7ca8e319a6, 0xa8684f23a77c98eb, 0xa3ef78eea39fc81f, 0xa324f2a4a18d7162, 0xa0d1c999a060e49a, 0x9fe1a2629f342643, 0x9e165cac9b9d0a89, 0x9b715bca9a865317, 0x99e6c44d9942691d, 0x991ed54c98dc744d, 0x988956f19883d52d, 0x9860c2c098449aec, 0x97b854919775f392, 0x9745dccf9697bbc5, 0x95c80408956db6fd, 0x93fba1ba92557dd9, 0x9160d8789154fbaa, 0x8f6fe1e98f2d80ea, 0x8afb1f4e8af49a6e, 0x88aac2558881f98c, 0x88269be888185bcb, 0x87c4ad0a8549a582, 0x8485a1c682f6e15a], fw [0xedc68a10ed9eef9d, 0xeb5fdac6eb3c99cd, 0xeb00d490eabd6268, 0xea8704e6e917f6fc, 0xe8bdc61ce821166d, 0xe7e2fc34e78a23b8, 0xe69b14e0e67eccf0, 0xe58d1216e4025628, 0xe3e60e38e2557413, 0xe138e80bdf771901, 0xdeda9fd6ded3fcda, 0xdec9872cde5af62d, 0xdc94a9f9daca3054, 0xd9c89f52d9430584, 0xd935716ed81eb7da, 0xd7dc56dbd6a492d5, 0xd6898817d526f7d2, 0xd4c28e3dd383f7a2, 0xd309f78ed21651ea, 0xd1624718cfae37e2, 0xcf37ce83cec2e1d3, 0xcdff0d3bcd884d1e, 0xcceed2f6cc49b3fd, 0xcc386a13cc3050dc, 0xcc2d6c0dcbc0e691, 0xcb2b7311caee398a, 0xc986bbbfc8203b04, 0xc706e62bc6cc5235, 0xc6a56cfcc696099f, 0xc5f5f7cfc51f6b6f, 0xc2e33642c286acb7, 0xbfd7c85cbfa6ba9d], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffd9b898, 0xff6d2945ff2ac846, 0xfddce4e8fa580fd0, 0xf91e9c55f89e6670, 0xf7ace239f6cc7642, 0xf6a2a143f6865953, 0xf645646ef5f549bb, 0xf4dee3b3f386d251, 0xf2e18d0bf273cd03, 0xf0ee1399efdb709c, 0xef146ef5edd55885]]
def HTl8 : List ℕ := [fw [0xcc49b3fdcc2d6c0d, 0xc853f336bad0f265, 0xb82898cab3f78d4b, 0xaace0a8ca8941c13, 0xa401ccc0a1ef372c, 0x9dfb05f09de99631, 0x9dd383a19bd4e17c, 0x9b50d779997c7714, 0x97c43d0c972a19bb, 0x93afe1828e8e04cd, 0x87bd97b38398354e, 0x7e0f61dd79088be6, 0x76c6c8536bc2aa2b, 0x67fc909366900f8e, 0x641e54c55d6bbfc4, 0x5cc85837578ce275, 0x56c0f0725666a950, 0x552e4d68538108f7, 0x4da77b6a4d651a6b, 0x4b4224f4450ea7af, 0x43d8a2f43e15c2c1, 0x384d1ea935a1db1e, 0x31f8b3a430da7de9, 0x2bbca018296179aa, 0x23afffde213a15ff, 0x1c75bc391c597449, 0x19288baf17c10de4, 0x1675b628165a8d29, 0x12fafc140e121a81, 0xe0f71c30ccb100a, 0xb1d744106db21e9, 0x6a2314a01978647], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfd55fcdbf72f4f66, 0xf6a2a143f564440d, 0xe821166de69b14e0, 0xe4025628e2a9e3df, 0xd935716ed383f7a2, 0xcf0f8f30cef05ac7]]
def NB : ℕ → ℕ
  | 4 => 1
  | 5 => 1
  | 6 => 3
  | 7 => 6
  | 8 => 2
  | _ => 0
def HB : ℕ → ℕ
  | 4 => 0x27633c95
  | 5 => 0x53a8dd5
  | 6 => fw [0xd0333fbf, 0x6764f791023fa716]
  | 7 => fw [0xedd55885bfa6ba9d, 0x82f6e15a5a50d7dc, 0x2e215f09000bb895]
  | 8 => 0xcef05ac701978647
  | _ => 0
def HT (s b : ℕ) : ℕ :=
  match s with
  | 4 => HTl4.getD b 0
  | 5 => HTl5.getD b 0
  | 6 => HTl6.getD b 0
  | 7 => HTl7.getD b 0
  | 8 => HTl8.getD b 0
  | _ => 0
def PTl4 : List ℕ := [fw [0x2c32, 0x1342002c3300, 0x8340001b232000, 0x4342001330100083, 0x300013331001e342]]
def PTl5 : List ℕ := [fw [0x46213002e612002, 0xb3420048341002e1, 0x10008202006f252, 0x38213000935100, 0x753400093640002e, 0x7430082203003a35, 0x6e340002e7130, 0x2a3400065350001, 0x1251001e34100931, 0x30090224000e342, 0x43320008822400, 0x433400002350008c, 0x3300039203000035, 0x7334200602510, 0x55205000c330000, 0x5202006e223001c2, 0x410079341006c221, 0x6b212002330200, 0xf2410093730000d, 0x232000c251000134, 0x2e64000123400, 0x572130093100003, 0x5352002e710004c2, 0x230022204004a213]]
def PTl6 : List ℕ := [fw [0x24101000435100, 0x2710100083010024, 0x1030026261013734, 0x6736100763310, 0x4e752005f242000, 0x5101005a24100051, 0x2004e1050056241, 0x76361004e24100, 0x510400271030062, 0x2030001261001236, 0x100f2203009f2140, 0x4e0000027752002, 0x41050034251008e3, 0x610024741002f251, 0x27105002e24100, 0x2410400246520005, 0x751002a341000510, 0x50118303000a2020, 0x11320001f341001, 0xe31200e134000276, 0x50004e6410016341, 0x34302000424200, 0xe633000056530145, 0x35000b3204000560, 0x4002771200223410, 0x5c3610055362000, 0x5000006d36101042, 0x6300c42610102262], fw [0x24750002410200, 0xe13300016331004e, 0x753001235100b426, 0x2008960200051030, 0x246510015261002, 0x4100006220401253, 0x2000271040055261, 0xb4330008964100, 0x4e65400896520089, 0x1010089100002775, 0x300d025200e83120, 0xe63400005652002, 0x7743002475300051, 0xdc3410008203, 0xc7251005135100, 0x27740010e351004e, 0x703002765100f135, 0x2464300891030, 0x593040005754006, 0x532000ab252002f3, 0x60009a220002e350, 0x89a02005226100, 0x233500089751004d, 0x2620089105004a26, 0x1008a24100303040, 0x89650003c261002, 0x1303002764200db2, 0x300271020024642], fw [0x24740002761000, 0x246320032362005f, 0x36100b4340013a35, 0x4ea4100057020, 0x14d302005d351008, 0x9104008920200512, 0x21004e1010089753, 0x4c352000560300, 0x5643004e602008a, 0x35000e4204002710, 0x89743004e1000, 0x56120067203003, 0x8351000736200fb3, 0x50000826100e6350]]
def PTl7 : List ℕ := [fw [0x8105000437000, 0x1b613001a6430007, 0x3700006106001936, 0x1670400067510, 0x66600007340000, 0xb662000610500262, 0x300262700034206, 0xa661000866100, 0x16702001a6020042, 0x100001c372000a76, 0x50008764001b2030, 0x166130037370000, 0xb330000666200251, 0x200086500003250, 0xb750000b76300, 0x23050008b04000a, 0xa763000800, 0x876200067640, 0xb7400000242004, 0x71030046103000ab, 0x3000382500022102, 0x22601004510300, 0x47b5000060000006, 0x7630043b400029b0, 0x30025b40001c3300, 0x1f103001a351004, 0x3103004610600362, 0x6000391000044260], fw [0x16106000665200, 0x2035000272400006, 0x101001a712000530, 0x2001f761001c3400, 0xb720002b372001, 0xa613004666000362, 0x40002e2050007360, 0x1b000001a00000, 0x1a7610045a200047, 0xa10001c370004027, 0x1666300257400, 0x73300025642001, 0x6765000b103001f7, 0x2000a103003c360, 0x43b30000810200, 0x25b30001fb51001b, 0x71200466020046a0, 0x5001600000167640, 0x431000011251004, 0x7b30003d25000226, 0x4200102510034270, 0x6103004335000, 0x397400037360001f, 0x603001f643000b10, 0x6000a106000b7510, 0x8106004b350001, 0xb100000b105001d3, 0x6100066020026204], fw [0x25761002625000, 0x1f10100161010025, 0x1060016100002900, 0x29762003a2600, 0x297600012270003, 0x9650001b70500461, 0x22106001b104, 0x1a101002275100, 0x221050047a200043, 0xb500011205001f10, 0x60045a400045b300, 0xa1000018370003, 0x32040002370001a7, 0x600022662001a106, 0x1ba060025b5000, 0x36000161040003, 0x270001b762001a75, 0x20049640001b1060, 0x27260001a105002, 0xf371000a652001f6, 0x630040260000b101, 0x25760001f60400, 0x8651000a7020048, 0x370003e603002534, 0x1f76500220000, 0x226600022763001, 0x9241002137000193, 0x40006641001a663], fw [0x16761001675400, 0x1437000053610042, 0x6020039661000436, 0xb661003d2700, 0xa662001d271003, 0x97640039760003b3, 0x50001aa410020220, 0x39763000666100, 0x18360000a1050029, 0x1020008104003627, 0xb753000b7300, 0x2700008752001, 0xb7040022b3000061, 0x4000aa40003d260, 0x11270000b76400, 0x29106000b760000a, 0x764000a753000675, 0x3001a10000297510, 0x1d3700008763000, 0x8742002027100362, 0x5000291050043750, 0x36230002510300, 0x122050046604001b, 0x1010006743001927, 0x1000b65400426030, 0x103600008653002, 0x7241002210300297, 0x6400112600006750], fw [0x1f100000bb3000, 0x1b6020042106002b, 0x370001b603003926, 0x1001a662003e6020, 0x3f106001f105003, 0x32070003360003e7, 0x62003c270003f105, 0x3e106000876000, 0x3e1000007350004b, 0x3600049660001b10, 0x5002e20700173700, 0x297500016662000, 0xb1000010220001b7, 0x64001a751004b370, 0x9370003910300, 0x3735000013700016, 0x7600020370001436, 0x1d26000161050, 0x1a764001d305002, 0x6260004a20600003, 0x10002f270001c360, 0xc302000736200, 0x19370000b102000a, 0x10100081010045b1, 0x1c35000391060, 0x3b3700049650003, 0x97520047b4000391, 0x500061020025100], fw [0x4, 0x5106001b103001a1, 0x300421040009360, 0x22661001137200, 0xb6420038270003f, 0x102003d371000a64, 0x1003227000086310, 0x437620027270001, 0xf662004310600161, 0x3001ba030042762]]
def PTl8 : List ℕ := [fw [0x76200, 0x50200005030000, 0xe600000f43000063, 0x10000f200000e210, 0xf100000402000, 0xf500000f630000f, 0x4000005050000401, 0x5040000f6100, 0xe650000e640000, 0xf420000405000010, 0x100004030000f210, 0xf300000660000, 0xf530000e6300001, 0x40000e410000e31, 0x7520000f6500, 0x5000000e400000, 0x7630000742000050, 0x10000e520000e430, 0x6530000506000, 0xe420000f540000f, 0x510000f410000e61, 0xf640000e5000, 0x4060000f620000, 0x64000006510000e6, 0x200001000000e200, 0x1030000f52000, 0xe3000004000000e, 0x5400004040000e10], fw [0xe320000f60000010, 0x20000e5300001060, 0x7500000105000, 0xf32000066100007, 0x640000e510000f31]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 4 => PTl4.getD b 0
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | 7 => PTl7.getD b 0
  | 8 => PTl8.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 4092 (Sgen 4092 9 xsT PT) NN (idxGen NB HB HT) id poolT s
theorem z_0 : span (Z 0) 0 0 = true := rfl
theorem z_1 : span (Z 1) 0 0 = true := rfl
theorem z_2 : span (Z 2) 0 0 = true := rfl
theorem z_3 : span (Z 3) 0 0 = true := rfl
set_option maxRecDepth 1000000 in
theorem h_4_0_10 : span (Z 4) 10 0 = true := by decide +kernel
theorem z_4 : span (Z 4) 10 0 = true := h_4_0_10
set_option maxRecDepth 1000000 in
theorem h_5_0_12 : span (Z 5) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_12_12 : span (Z 5) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_24_12 : span (Z 5) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_36_12 : span (Z 5) 12 36 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_48_7 : span (Z 5) 7 48 = true := by decide +kernel
theorem j_5_0_24 : span (Z 5) 24 0 = true := @span_join (Z 5) 12 0 12 h_5_0_12 h_5_12_12
theorem j_5_24_24 : span (Z 5) 24 24 = true := @span_join (Z 5) 12 24 12 h_5_24_12 h_5_36_12
theorem j_5_0_48 : span (Z 5) 48 0 = true := @span_join (Z 5) 24 0 24 j_5_0_24 j_5_24_24
theorem j_5_0_55 : span (Z 5) 55 0 = true := @span_join (Z 5) 48 0 7 j_5_0_48 h_5_48_7
theorem z_5 : span (Z 5) 55 0 = true := j_5_0_55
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
theorem h_6_156_4 : span (Z 6) 4 156 = true := by decide +kernel
theorem j_6_0_24 : span (Z 6) 24 0 = true := @span_join (Z 6) 12 0 12 h_6_0_12 h_6_12_12
theorem j_6_24_24 : span (Z 6) 24 24 = true := @span_join (Z 6) 12 24 12 h_6_24_12 h_6_36_12
theorem j_6_48_24 : span (Z 6) 24 48 = true := @span_join (Z 6) 12 48 12 h_6_48_12 h_6_60_12
theorem j_6_72_24 : span (Z 6) 24 72 = true := @span_join (Z 6) 12 72 12 h_6_72_12 h_6_84_12
theorem j_6_96_24 : span (Z 6) 24 96 = true := @span_join (Z 6) 12 96 12 h_6_96_12 h_6_108_12
theorem j_6_120_24 : span (Z 6) 24 120 = true := @span_join (Z 6) 12 120 12 h_6_120_12 h_6_132_12
theorem j_6_144_16 : span (Z 6) 16 144 = true := @span_join (Z 6) 12 144 4 h_6_144_12 h_6_156_4
theorem j_6_0_48 : span (Z 6) 48 0 = true := @span_join (Z 6) 24 0 24 j_6_0_24 j_6_24_24
theorem j_6_48_48 : span (Z 6) 48 48 = true := @span_join (Z 6) 24 48 24 j_6_48_24 j_6_72_24
theorem j_6_96_48 : span (Z 6) 48 96 = true := @span_join (Z 6) 24 96 24 j_6_96_24 j_6_120_24
theorem j_6_0_96 : span (Z 6) 96 0 = true := @span_join (Z 6) 48 0 48 j_6_0_48 j_6_48_48
theorem j_6_96_64 : span (Z 6) 64 96 = true := @span_join (Z 6) 48 96 16 j_6_96_48 j_6_144_16
theorem j_6_0_160 : span (Z 6) 160 0 = true := @span_join (Z 6) 96 0 64 j_6_0_96 j_6_96_64
theorem z_6 : span (Z 6) 160 0 = true := j_6_0_160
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
theorem h_7_336_5 : span (Z 7) 5 336 = true := by decide +kernel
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
theorem j_7_0_48 : span (Z 7) 48 0 = true := @span_join (Z 7) 24 0 24 j_7_0_24 j_7_24_24
theorem j_7_48_48 : span (Z 7) 48 48 = true := @span_join (Z 7) 24 48 24 j_7_48_24 j_7_72_24
theorem j_7_96_48 : span (Z 7) 48 96 = true := @span_join (Z 7) 24 96 24 j_7_96_24 j_7_120_24
theorem j_7_144_48 : span (Z 7) 48 144 = true := @span_join (Z 7) 24 144 24 j_7_144_24 j_7_168_24
theorem j_7_192_48 : span (Z 7) 48 192 = true := @span_join (Z 7) 24 192 24 j_7_192_24 j_7_216_24
theorem j_7_240_48 : span (Z 7) 48 240 = true := @span_join (Z 7) 24 240 24 j_7_240_24 j_7_264_24
theorem j_7_288_48 : span (Z 7) 48 288 = true := @span_join (Z 7) 24 288 24 j_7_288_24 j_7_312_24
theorem j_7_0_96 : span (Z 7) 96 0 = true := @span_join (Z 7) 48 0 48 j_7_0_48 j_7_48_48
theorem j_7_96_96 : span (Z 7) 96 96 = true := @span_join (Z 7) 48 96 48 j_7_96_48 j_7_144_48
theorem j_7_192_96 : span (Z 7) 96 192 = true := @span_join (Z 7) 48 192 48 j_7_192_48 j_7_240_48
theorem j_7_288_53 : span (Z 7) 53 288 = true := @span_join (Z 7) 48 288 5 j_7_288_48 h_7_336_5
theorem j_7_0_192 : span (Z 7) 192 0 = true := @span_join (Z 7) 96 0 96 j_7_0_96 j_7_96_96
theorem j_7_192_149 : span (Z 7) 149 192 = true := @span_join (Z 7) 96 192 53 j_7_192_96 j_7_288_53
theorem j_7_0_341 : span (Z 7) 341 0 = true := @span_join (Z 7) 192 0 149 j_7_0_192 j_7_192_149
theorem z_7 : span (Z 7) 341 0 = true := j_7_0_341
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
theorem h_8_72_4 : span (Z 8) 4 72 = true := by decide +kernel
theorem j_8_0_24 : span (Z 8) 24 0 = true := @span_join (Z 8) 12 0 12 h_8_0_12 h_8_12_12
theorem j_8_24_24 : span (Z 8) 24 24 = true := @span_join (Z 8) 12 24 12 h_8_24_12 h_8_36_12
theorem j_8_48_24 : span (Z 8) 24 48 = true := @span_join (Z 8) 12 48 12 h_8_48_12 h_8_60_12
theorem j_8_0_48 : span (Z 8) 48 0 = true := @span_join (Z 8) 24 0 24 j_8_0_24 j_8_24_24
theorem j_8_48_28 : span (Z 8) 28 48 = true := @span_join (Z 8) 24 48 4 j_8_48_24 h_8_72_4
theorem j_8_0_76 : span (Z 8) 76 0 = true := @span_join (Z 8) 48 0 28 j_8_0_48 j_8_48_28
theorem z_8 : span (Z 8) 76 0 = true := j_8_0_76
set_option maxRecDepth 1000000 in
theorem h_9_0_1 : span (Z 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z 9) 1 0 = true := h_9_0_1

set_option maxRecDepth 1000000 in
theorem lower : ∀ t : ℕ, HasCircuitSize 7 fT t → 10 ≤ t := by
  refine prove_base 7 4092 9 fT rowsT xsT poolT NN NB HB HT PT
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

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [15]⟩], 16⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_94828__k10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_94828__k10 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (23038613426553692431985493957254911839 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (23038613426553692431985493957254911839 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_94828__k10.upper, PEqualNP.Outside.V_meta_94828__k10.lower⟩
