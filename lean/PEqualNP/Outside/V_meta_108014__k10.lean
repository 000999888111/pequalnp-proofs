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
namespace PEqualNP.Outside.V_meta_108014__k10
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0xfffffefefffffefc) 64) 0xfffcfefcff000000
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
def rowsT : List ℕ := [40, 32, 32, 16, 8, 2, 2, 72, 33, 33, 17, 9, 3, 3, 96, 40, 40, 18, 10, 4, 4, 104, 48, 48, 19, 11, 5, 5, 49, 49, 20, 12, 6, 6, 64, 64, 21, 13, 7, 7, 65, 65, 22, 14, 9, 9, 72, 72, 23, 15, 10, 10, 96, 96, 33, 40, 11, 11, 104, 104, 48, 64, 12, 12, 49, 65, 13, 13, 65, 72, 14, 14, 96, 15, 15, 104, 18, 16, 19, 17, 20, 18, 21, 19, 22, 20, 23, 21, 65, 22, 23, 33, 48, 49, 41, 34, 36, 24, 24, 34, 66, 73, 35, 37, 25, 25, 35, 67, 97, 42, 44, 26, 26, 36, 68, 105, 50, 52, 27, 27, 37, 69, 51, 53, 28, 28, 38, 70, 66, 68, 29, 29, 39, 71, 67, 69, 30, 30, 41, 73, 74, 76, 31, 31, 42, 74, 98, 100, 41, 56, 43, 75, 106, 108, 56, 80, 44, 76, 57, 81, 45, 77, 73, 88, 46, 78, 112, 47, 79, 120, 50, 80, 51, 81, 52, 82, 53, 83, 54, 84, 55, 85, 97, 86, 87, 97, 112, 113]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0xb733187c0d0ccfc, 0xfc81fe06dccc61f, 0x34333f03f003f00], fw [0x19695b001c7d371, 0xc4d1ac58865a56c0, 0x30f0cc303063060], fw [0x1bd41b33208e3be, 0xfb26408106f506cc, 0xc0030cf3cc180000], fw [0x3bf77f3ff0c, 0x30c9e32640000eec, 0xcf8ef82082258891], fw [0xdbffe48cc20c30c, 0x3cf1830636fff001, 0x1001041071c20408], fw [0xe5556d1577d0410, 0x4d3a74c9f8000901, 0x1cf0000030e1c307], fw [0xfeaab6eab8e38e3, 0x820c183001000932, 0x2c30c30c00204080]]
def NN : ℕ → ℕ
  | 3 => 4
  | 4 => 117
  | 5 => 1207
  | 6 => 2449
  | 7 => 1180
  | 8 => 70
  | 9 => 1
  | _ => 0
def HTl3 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xc8f62e26a156aeb6, 0x4ecc60680e79d7fd]]
def HTl4 : List ℕ := [fw [0x8482421a82b3f643, 0x814e08b880febe7b, 0x80eeae4c77cde493, 0x728056096fd29c78, 0x6a4765d069483ded, 0x6943e03b67bc20a7, 0x6456aa00640a03b2, 0x6352ebd6630adbcf, 0x602714d55d1797e8, 0x57fdaba257e4e166, 0x552c18c05525c0da, 0x551237075333d9d0, 0x5245eaa9516a6b7f, 0x4d71d9b446b2ba4c, 0x42398a6a418ff4a5, 0x3d9190723c8ee99f, 0x3a39ac053454e82b, 0x31730ee53111b23f, 0x2fac50f02e00fab0, 0x2d825370294608cf, 0x2814569f253280be, 0x21aa030f20ad1b15, 0x1e5018121dbf521a, 0x1d931e5d1c1c036f, 0x1a4f655f19a18619, 0x19879c6119503d7c, 0x184d6f9f17f95479, 0x166b4ce10fe70599, 0xeb477f20d643a45, 0xc05ae020b95498b, 0x90ce277056afae3, 0x2734fba000be88a], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffee42ec8, 0xfedb649ffec7f2ba, 0xfb2f5347f9dfe6d1, 0xf7f332a9f72a31fb, 0xf5c401a2f15ed635, 0xefd71f85ec74de26, 0xe642b4d2dae86944, 0xd92bfd56d8889ed4, 0xd73be52fd69738a4, 0xd04f4b91ccef2105, 0xc71e71a9c5cdebe6, 0xc5b869a7c2690d8d, 0xc257e02bc0638b2d, 0xb99c4848b945c62b, 0xb83414d6b493e16f, 0xb470b574b27b08c3, 0xb02b2138af0eff5b, 0xab533747a7c95a04, 0xa4badcb0a43e8ec8, 0xa3d1bc16a27ffb8a, 0xa213e74da021123a, 0xa0186a479f2acf3a, 0x9f04b23f9bad38f6, 0x988ee6ea97cf962f, 0x96f227bc95e24e71, 0x8fcfb7d1870e8ceb, 0x86122b51852d8d80]]
def HTl5 : List ℕ := [fw [0xcb70fca0c7c6f22, 0xc6cf5370bf2abbe, 0xbddd6270bc6f646, 0xb8fa7360b479462, 0xb339e3d0b1c9270, 0xb18f4ee0ab17b49, 0xaaa5e6c0a83cf12, 0xa42fc470a2e03ce, 0xa2675c609e75d3b, 0x972d5fc094e3325, 0x91e4d7608a82f85, 0x811dce9080d2e31, 0x7ec6b6c07b60672, 0x7a9402c0799d717, 0x70a192c0706479b, 0x6a3f99e067b6289, 0x61aa89e0611086c, 0x5e5e9b3059b2806, 0x51bc98f0509bcc3, 0x4e0c69b04ca52b6, 0x4b604ab049f8cc5, 0x3da8dd303b41994, 0x39c53610379c339, 0x36d4fe2031ae0ca, 0x2dda99402d9a20b, 0x23c978702147d5e, 0x20a62a201fc3d3c, 0x1d3451c01857303, 0x125e5060108a7c6, 0xc962a500b20d4b, 0x94ab5f006933e5, 0x4d3d950020e5e4], fw [0x1955460a1925aba1, 0x18d38e711893fa80, 0x18873fcc18735b81, 0x182b0db717fdfd64, 0x17f5ea3f17809331, 0x177556da175192fe, 0x1727882216fd4dfe, 0x168814a01664fe33, 0x1657a60815ef5d9d, 0x15dd3e6115db4b0e, 0x15c3001515734c43, 0x156b4fd3155ee426, 0x15335c1e13fbd9b2, 0x13ae6ac61395219b, 0x136fdd00134e8e7e, 0x13329ab312f4e0e7, 0x12df44df12d05672, 0x12aa3cd1128d8c49, 0x12740596126ef9cc, 0x1269733d122e3432, 0x121a16a5120b0da0, 0x11edab9911b796a2, 0x11a37a9b1175a101, 0x116463ff115a62cc, 0x1149966110c859bc, 0x107eec820f2d6424, 0xf09fe0d0eed6f95, 0xee650230e6dd552, 0xdcfc84b0dc21729, 0xdbaa2470d643a45, 0xd398c240d0f065a, 0xcf01dfd0ccaa901], fw [0x2608445025d6ec4d, 0x259ebbc62535b489, 0x252c655e2521bfe5, 0x24ef7488244dcef9, 0x2422976f241a739b, 0x2337980522f3b5fb, 0x22e7cd0022b69d10, 0x2292cb2d225d3113, 0x21e24a30217cd895, 0x21531ab7211bbeda, 0x20fefd2a20de7960, 0x20cb8db720ad1b15, 0x2097d335208506ef, 0x20622b9820263ce6, 0x1ffa83bf1f8eaab0, 0x1f6e05fe1f3a0fb5, 0x1e6b49681e6a44c6, 0x1e6257711e528f03, 0x1dec312c1dbae13c, 0x1dba62b41db6afef, 0x1da6e0df1d632e66, 0x1d380d6b1cce8ee3, 0x1c9be57b1c93dbd5, 0x1c3815ca1c02b46e, 0x1be47b1f1ba63712, 0x1b7475751b650636, 0x1b4976001b370085, 0x1b323b631b219878, 0x1b0ff2bf1aaa0b63, 0x1a8b0cf01a43a969, 0x1a3ea02d19f5fd98, 0x19b3c703195d3573], fw [0x33d73aac33c738fb, 0x3377a837332018ec, 0x32a5efb532a470a5, 0x327bb37e32606ec9, 0x324543703204bf9e, 0x31d79eff31d3046d, 0x31d00a3031c1a7a9, 0x31a1efda30d6e591, 0x30d1114030cf63bb, 0x30965026308d0c84, 0x304e32772fc48403, 0x2fc281dd2fa86531, 0x2f31f5402f1e29b8, 0x2eeda1f02e96e064, 0x2e3cb86d2e1775c0, 0x2de236962d58af09, 0x2d02fc7b2cd8f191, 0x2cbd13312c98079d, 0x2c1ce0972ba93820, 0x2ba202592aeec71c, 0x2add55072ab28c35, 0x2aa648852a9900ea, 0x2a90ee5c2a7dbbec, 0x29b196d52927776a, 0x291f5af528db7f44, 0x28c3831b28c2bf1b, 0x28bc2d132895ff8d, 0x27fd418e27bfa4b1, 0x27440cb3272732ac, 0x270f399027045f72, 0x26fa2eca26c6081a, 0x26baef312666cbc7], fw [0x3fdffe103fc96021, 0x3fab78213f8ebc38, 0x3f5947cf3f3597f1, 0x3f21e83c3ef218f0, 0x3ec99b8a3ec4601f, 0x3e74df753e741b71, 0x3e6640b83de3171f, 0x3dc6783a3db7fc95, 0x3daf7c8b3d8cdafb, 0x3d7b6a7f3cca3ca8, 0x3c68af383c4e0280, 0x3c4d30ea3c09a038, 0x3bef11f73bec5c52, 0x3be3b4d63b74bf6a, 0x3b2b083c3b1bde3f, 0x3b0249123ae95b29, 0x3ac7b8ad3aaec5c1, 0x3a42e184399cafc6, 0x396449e33933e9c7, 0x38f9596238ea2dfe, 0x3869393838531ced, 0x3841ca1b37b99cc4, 0x36f373ff36d40dc5, 0x364825b9361b23d7, 0x360b82063602faaf, 0x35f11f0335811168, 0x351bfbf435077a2b, 0x34c9654634c75c67, 0x34bd203a34ae99fc, 0x34a0cd0d34942b3b, 0x348d52413460b0d6, 0x33f15e5d33da61a1], fw [0x4e7b61a04e6b08b9, 0x4e4848444e063394, 0x4dc449db4d9b934e, 0x4d3c892b4c1d58db, 0x4bea06ad4b99d690, 0x4b266b984ac0518a, 0x4aaf7a0c4aa563be, 0x4a279a8749f47918, 0x49eb520949a31ed1, 0x497491e049196834, 0x48bcc5b648ad39e2, 0x486dd086485c1c89, 0x484e4066480ec3d0, 0x47f5757247d760af, 0x4780fa61474c4507, 0x473dc23e46d095a6, 0x46a78b97468dfae2, 0x45d61c2145cc3c12, 0x455824f04530bb98, 0x450f446c44f574d6, 0x44b7296c44830882, 0x447cc8eb4479dd95, 0x446c22c6442a3519, 0x43f92f1b43f70504, 0x4370dec943614584, 0x434970be43423af7, 0x4309500f42bc0264, 0x41eae47b41cdb8d5, 0x41a3615c41805c02, 0x417a8004415ab30a, 0x411a4bf941114fff, 0x40a93ed54012ef8d], fw [0x5859b6685855de11, 0x57ea8e5457a3be3e, 0x577f3f52575187ce, 0x573fe5d4572db9a4, 0x56bf9dd25692518e, 0x567c8c7455c4f1b6, 0x55c368cb55b3f88a, 0x557db4785531ebb9, 0x54ee37a7549ab9e7, 0x5473ffc2545871f3, 0x542730e353dd9d96, 0x53d69ac853a48893, 0x537854d6536c1211, 0x5362f2495325bf78, 0x52d772e552a281b0, 0x528cb484523d9283, 0x521a40c551fa4798, 0x51ef62d851ed5090, 0x51e3b82f51dc059b, 0x51b595bb51aa483d, 0x515f60b3515f3d73, 0x51434fce5138d159, 0x5100dd6550fe40f4, 0x50d4226550c8f092, 0x5040f2485032bafd, 0x500c1e314fe06868, 0x4fe035a24fafb9f1, 0x4f941d0d4f86bc92, 0x4f79c3774f6cd2da, 0x4f59d5624f3a4f7c, 0x4f038ea74ef47ec4, 0x4ec342cc4e9671e8], fw [0x672c39f9672594eb, 0x66f6e8b866d33f5e, 0x66b7a46566a22014, 0x668709876638cb8d, 0x660b4157654e1407, 0x65480637652120ea, 0x650939cd646f64fb, 0x644b4b9c64145577, 0x6392a4446354ff01, 0x62ac8b156243a2b5, 0x622763ec6149f498, 0x60f58e4360f112f6, 0x60dd675c609a9d82, 0x60471d745f2b3f48, 0x5f2409815ee96c4f, 0x5ed957605e6657de, 0x5e590b3d5e553105, 0x5e2a3faf5dfc2340, 0x5de436f65db25045, 0x5db068515d63ef6f, 0x5d41380c5d37be82, 0x5c91dd635c78025c, 0x5bbfb3d35bb5cb6d, 0x5ba732435b530b94, 0x5b4574de5b1b9108, 0x5a963d4a5a64d99f, 0x5a5787e25a4d3cb2, 0x5a480f425a24df47, 0x596df173595f241b, 0x59498ddc594317fd, 0x58df360758da747c, 0x58869f95586670b0], fw [0x746423a474183afa, 0x7358b6cc728e89b2, 0x72868a5372742018, 0x722f48ad71c517e5, 0x71a0dd82713dea06, 0x7132be337103f3db, 0x70b221cf7080008b, 0x702a6394701ee27e, 0x6ff8b5806fcb9d64, 0x6fa7614a6fa06933, 0x6f0d6ab66eb243d5, 0x6e84503a6e473314, 0x6e2969e36e1a04a8, 0x6ded15bb6dc131b4, 0x6d9b6d416d94083c, 0x6d37b1ce6d287286, 0x6cf19b466cbb7262, 0x6cb5f0ef6c3889eb, 0x6b8ff01b6b88a2e0, 0x6b4cf9016b3ba3ec, 0x6b0c4aaf6aa6681e, 0x6a9524e36a7faa2e, 0x6a6ee7ef6a6e3653, 0x6a1bc1c96a086a80, 0x69a8b84269468809, 0x691863296910a348, 0x68ff995168d909f7, 0x687a38b4686a5030, 0x6831dadc6807615d, 0x680574776803675e, 0x67ee95fd67608cd0, 0x6758455e674e4563], fw [0x82e2f1c782c8354d, 0x824e51c781ed0fe1, 0x81e00a83819a61ae, 0x818a2a9f817e59c7, 0x8148f0e0812ae997, 0x80d31e8980b072bf, 0x80998a6f804ed6ac, 0x8021cced7fd5c22a, 0x7fd2137a7fcd88f3, 0x7fbbb7547fb1f4e1, 0x7fb1bda57f756a45, 0x7f00b4ed7ed69a47, 0x7e9d86987e87bbab, 0x7e3185457db7397d, 0x7d4bbffb7cb7f12d, 0x7ca98ea67c97f0c5, 0x7c97417f7c2a6631, 0x7c0f9d997c04636c, 0x7c00b62a7bf2d34d, 0x7bd9ee6f7b803694, 0x7b3a875d7af58e5c, 0x7a94477a7a3d5be4, 0x7a35ff9d79407e91, 0x786ddf3478399434, 0x782dbc59781ec0e3, 0x77e157bf77d83fd2, 0x778baeff7743cbce, 0x77391d8b7683f74c, 0x763f47f77584cf69, 0x755288e3754fbffd, 0x74f78fab74f1bab4, 0x7486388e74693b92], fw [0x921c73e091dfeeea, 0x914292e69134576d, 0x9065e7fe9041d9d8, 0x9040ee85902b4238, 0x8ffa09848fb2c740, 0x8f41ab968f356e5f, 0x8eb57b768e684997, 0x8e62854a8da99b18, 0x8da6e66f8cad0796, 0x8c9486ca8c91f352, 0x8c88766e8c33d46f, 0x8c27f1668bc028a3, 0x8bbb88258ba146ba, 0x8b652b418b467a3f, 0x8b114f398b0af753, 0x8af76d808adf3760, 0x8a810dbd8a7a873e, 0x8a2388a989ec3574, 0x899a6ceb8935e438, 0x890e651688fa7ea9, 0x88d2f6d1889cb465, 0x886d4303885f6dcd, 0x88473daa87faba51, 0x8769558086ee1939, 0x86ab5db786527c73, 0x86228a75861006b4, 0x85a44f57856e183b, 0x85507aa984e167db, 0x84bad8818493a1f9, 0x84601f5a840dba02, 0x840802188402b77a, 0x83ccb64583294995], fw [0xa15c31faa0c98b1d, 0xa09df8e8a076aaa9, 0x9fe67b1a9f834813, 0x9f43a77b9f2c9356, 0x9eedd48e9ebece67, 0x9e937f999e7baa12, 0x9e415d259e01f7c9, 0x9daa24259d457853, 0x9d318ebb9d2abf6a, 0x9d1a898a9ca3884e, 0x9c1a83299bb3e204, 0x9bad82919ba07054, 0x9b86878d9b5987c0, 0x9a74f2839a16462a, 0x99e3be5999846421, 0x998043219960ebdc, 0x99502e4f9938224f, 0x98da144f98d6a786, 0x98bd14359898ba76, 0x988ee6ea9805443f, 0x97f16c2397ba6b1a, 0x979ed9aa976dc191, 0x974b984a971ea0da, 0x96db58bd9653f42f, 0x963d878d960c4b4e, 0x95f128fc956077c3, 0x9535759e9521c050, 0x9515e40d94d87ae6, 0x94cf1a3b936a9bcb, 0x93415b4f933fe871, 0x931c89e7930282b0, 0x92fcce6192206559], fw [0xadd47fdeadaa194e, 0xad889b3dad6fcb4a, 0xad556b4cad058615, 0xac872f5babda0c48, 0xabd13adcab419569, 0xab2b5482ab004de3, 0xaaeeb7adaad9c6b8, 0xaac5bd7eaa6077b4, 0xaa529087aa1b3dc6, 0xa9f2c025a9cebc6a, 0xa99253d5a93aa58f, 0xa923a6a0a912fb2e, 0xa8f9513ba8f39842, 0xa8ba9bcca873c1dc, 0xa86966f4a8658c82, 0xa832605ba826279f, 0xa7d631fea76d9394, 0xa7638d85a72a8199, 0xa71805aaa6b94c85, 0xa662e0e2a660c9c1, 0xa6336332a5466646, 0xa5416d7da4edd1ea, 0xa4df41f6a4b4c55b, 0xa47b3566a440542a, 0xa417cef2a408838a, 0xa3fcbfe4a3c6551a, 0xa3b527b8a37b8e85, 0xa2cf187aa27f6ffe, 0xa267a5b5a25cd261, 0xa2389847a1cbaafa, 0xa1be9a2ea1a58d41, 0xa19e24a0a17d1831], fw [0xbbf761cabbee937c, 0xbbcfcffebb12c3f9, 0xbad070b7ba677893, 0xb9fc268ab9bab8c4, 0xb99aafc3b94b4215, 0xb93b8c9ab932e9da, 0xb8992cbcb8303ebf, 0xb7e4d9cbb7d1a3af, 0xb7b1589db76d7c6c, 0xb7536046b73eaea5, 0xb7101551b6d3e4c5, 0xb6ca3496b6687bb6, 0xb625d7f9b5f750e1, 0xb5d69667b5c553d7, 0xb567ca8cb56211ab, 0xb55f68fdb4f5454a, 0xb4f477e4b4d1c759, 0xb418a3b0b4145062, 0xb4074248b3cb58fc, 0xb382cd0bb3603125, 0xb3227e79b312fcc1, 0xb2597cdbb2506607, 0xb1cf03ccb198a01b, 0xb19088a1b16fceb7, 0xb15515e1b1441e44, 0xb1305c7ab0a84b4b, 0xb07f079bb056f79c, 0xb038f314afeb2a98, 0xaf86b696af5e22f3, 0xaf480444aeb869a5, 0xae93dd10ae4c6892, 0xae3b6118adda9732], fw [0xcb78342ecb51e9f1, 0xcb0784ccca9a32b0, 0xca04bbfec9ffab51, 0xc9bd9490c975fca6, 0xc903540ec8e2a93a, 0xc869d6f2c8330d41, 0xc7777373c7636d62, 0xc7378785c6f53f3f, 0xc6f11640c68ac471, 0xc67c507cc658a243, 0xc64e8bd3c5cd5c85, 0xc5b4ee4ac594d825, 0xc58b9c8ec57acfd0, 0xc4a0c68ac4929216, 0xc48de6e3c43d9043, 0xc3e8f566c3d926b1, 0xc3d355e2c33d522e, 0xc3111461c2a08681, 0xc28f16e9c27de216, 0xc22513e6c1848b34, 0xc0e4d4cbc083cf1f, 0xc067f356bfd983a4, 0xbf7d75bebf65a652, 0xbf58103bbf29ad08, 0xbf22c558bf1bfcd2, 0xbee1f829be613e88, 0xbe4bba02be004a73, 0xbdde5282bdcd399a, 0xbd975dd2bd79f6f9, 0xbd1f80abbd064dea, 0xbcf3c364bc7f7a94, 0xbc50c3b5bc0930f2], fw [0xd7b4a8c6d7a59938, 0xd77c4d63d77ac4b3, 0xd771336dd75768f3, 0xd646a8e0d6124d8c, 0xd5fc9b5ed5ee38d7, 0xd5ecd422d590f899, 0xd58b2d63d540d1ce, 0xd51d22a6d50bf9a0, 0xd4fc6cb8d4eb9f71, 0xd4903d65d487ba77, 0xd47c35e5d446bc47, 0xd3e70aead3ad6c1a, 0xd3597425d2f15e85, 0xd2cec328d243259a, 0xd236a3f4d1fd5888, 0xd1d5a820d1b3c910, 0xd13c75edd1351b50, 0xd0dbc538d0b395e3, 0xd08c2a43d07dc7bc, 0xd04d3407d006f0ba, 0xcf563e94cf45ab59, 0xcf21b1a9cf1ecd48, 0xcf1b1be5ceefdca7, 0xceeeb5b1ced31753, 0xce90ccbace741d63, 0xce64ddc1cddc62cf, 0xcdd225b3cd2bcf16, 0xcd28fbdfcd246e60, 0xccf580becc998c32, 0xcc93a9f4cc79d05c, 0xcc75ac33cc1ac19e, 0xcbe8a8f5cbe3687b], fw [0xe81b66fce7835202, 0xe75aa717e722eda4, 0xe6ba0982e68eb713, 0xe5f7f5d2e5f2da55, 0xe5ca317ee5908784, 0xe50dd102e4f435d4, 0xe4ed6eb2e4ed000d, 0xe4be3d32e494cc71, 0xe478be06e46add22, 0xe400ea42e3cf8bd1, 0xe3ae2794e375f7df, 0xe2c67a7ee23d5ed9, 0xe23a70cde20492e3, 0xe199aa5ee1693012, 0xe15c9e5ae141c9b6, 0xe1307c00e0a38cac, 0xe098320de0288631, 0xe01105cedfde5a62, 0xdfa87664df314bdb, 0xdefffca0de918b21, 0xde82550bde2afd0f, 0xde1c7f9fdd95ed5a, 0xdd3a509fdd2bd52c, 0xdcf2d23adc7fc8b8, 0xdc0ae987dbf4a7b9, 0xdb36cad6daa01329, 0xd9b784f7d997f7b0, 0xd972f600d95b2c8b, 0xd8fe560fd8653203, 0xd861491ed83debf3, 0xd7f91dc6d7e4964d, 0xd7ba6ecfd7b6471c], fw [0xf3443b91f3433675, 0xf2863d23f27ee77b, 0xf24bacbef1ee2829, 0xf1c0c2e4f1bccc60, 0xf1a4168ef15f187f, 0xf157bd95f1049a78, 0xf1009efcf0ee5fe2, 0xf0c02ca8f03e2f1d, 0xefc94069efc737bf, 0xef6ef4b2ef3d793d, 0xef2afca4eedb29e6, 0xeeaf9011ee827893, 0xee5fb01fee5a8e3e, 0xee30047cee194b4f, 0xedee6983ed66841e, 0xed2a32eaed1601b3, 0xed15cc08ed133731, 0xecbd93c2ecaaf3d0, 0xec6b16a0ec21a5dc, 0xec0284adebbd329d, 0xebb9739cebb716ff, 0xeb52e300eb4674c7, 0xeb168c22eb13ad42, 0xeb035ccaeb01d2c6, 0xead54f48ea6a29ff, 0xea55ebedea3648ce, 0xe9f7818ee9e1a811, 0xe982a44de948da82, 0xe911d4a8e901a27e, 0xe8e792ffe8a9bc28, 0xe89fbcb2e880ad41, 0xe87f1193e86d0e14], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffa4ffde, 0xfed7efb2fe8b1077, 0xfe44f5a8fdbdd522, 0xfd586e5bfd5279c2, 0xfc855b36fc8495e0, 0xfc410260fbb3225f, 0xfb9da020fb9ab905, 0xfb6fc46ffb560fb1, 0xfb3646e7fb18b689, 0xfafd90defae4e3e9, 0xfad4f076fa9f390a, 0xfa9ac4eefa0ccb99, 0xf9ff0f0ef9e78faf, 0xf9a31d9df97bf537, 0xf97593d1f964e3e6, 0xf9569c01f93102f0, 0xf90da3b6f8ff87ae, 0xf8edb3bcf8ba8a97, 0xf8ba4b0ef8a61bc2, 0xf8743b98f84e4406, 0xf84c7094f83d16a4, 0xf7381c29f70d3a3a, 0xf6b68a2df68e2ba8, 0xf61e3985f566ed43, 0xf4da0980f4d5362b, 0xf48c4a76f469c807, 0xf44d46c6f43d9d84, 0xf3bd730df3b5b2a8]]
def HTl6 : List ℕ := [fw [0x641fb2c063bacce, 0x6326a8505ec2738, 0x5db7b87059b2806, 0x56079f8053bec7a, 0x53b751205300451, 0x50403c605005263, 0x4fd20f904dd9325, 0x4d5132504bdec95, 0x4b84dd104b604ab, 0x4760338044f8cb3, 0x44a143f044664aa, 0x415d9b403d7853f, 0x3d74a4503c1994d, 0x3bb931a03add6a5, 0x383ce49037ed672, 0x34aa505031ae0ca, 0x311059402dda994, 0x2dab73c02c690ef, 0x2c1c0c4029d49de, 0x2921d11027ec2b0, 0x25ae2b1021564d2, 0x20a62a201fff81c, 0x1ea4d6601e860b9, 0x1dbcbb301c89ef9, 0x1ba42af0195a9bd, 0x15ee22a015d6aac, 0x13d00ab0137206f, 0x1283b1800f0c08c, 0xecbb4a00e97eaf, 0xc962a500b20d4b, 0x6356f90043f1bf, 0x20e5e40011c612], fw [0xc83764b0c81039b, 0xc7e07e80c60c820, 0xc5a5eec0c3ae055, 0xc0c876c0bddd627, 0xbd36f550bd20aa0, 0xbbbee240bb620ea, 0xb8df9210b29f2c8, 0xb26084c0b0f00a9, 0xb0259240aecbb92, 0xade763b0ac221dd, 0xa7573e30a616c63, 0xa5393220a3befd6, 0xa2675c60a21ec70, 0xa1974a00a05c028, 0xa021fe109ec3ee9, 0x994f4f509580e27, 0x93eaaa308e760af, 0x8dd8c2808d874a3, 0x8d8539d08d69503, 0x8c11f4908b3f9a6, 0x85fb449082ff7e2, 0x81bda7207f581a2, 0x7f399a907d57a60, 0x7d2ded507d12651, 0x7bade9e0798ff8e, 0x7853219077a6fee, 0x76e8ffc071d2945, 0x71b788607109280, 0x6cf9e1e06a3f99e, 0x698cc61067b6289, 0x66da32e066a6c08, 0x662fe3a06566153], fw [0x12e31c0a12d808b8, 0x123587c4120a73c3, 0x11ffc47111f95c7f, 0x11f0200511e476bd, 0x11e00aa711df6099, 0x11d9de3711cb4f0c, 0x11bddf2611a6a974, 0x11a1fe28119b73be, 0x117fa78411722abb, 0x111c015410d85ab0, 0x10aaf5fc10a9d69c, 0x1050b077104e2c1c, 0x102d01fa101ec05b, 0x1000c8610fd3aa84, 0xfd1a7ba0f9cbb75, 0xf532cbd0f431629, 0xf2780ef0efca839, 0xeb30b9c0ead34c7, 0xea088010e8ac9ed, 0xe8a74870e73f199, 0xe467f9c0e232271, 0xdfc52880de79d85, 0xde35be70db73199, 0xdb1fef90daa3a04, 0xd9b7d9a0d99df44, 0xd7f97810d69a059, 0xd5ffb310d5669eb, 0xd42e68a0d3c9f71, 0xd3c8b250d0e5c66, 0xd046ab30cff9423, 0xce7e1b00cd13ed1, 0xcc516a90c8f6622], fw [0x1a3ab1a31a055d97, 0x19b4c24f19935e12, 0x198ce56a198a8604, 0x19679c40195b2e5d, 0x193de98b192afded, 0x1925aba1191ded38, 0x1916e4511911e841, 0x18c873b618c6c037, 0x18bb7efa18bb3dd2, 0x18abb0fc18961cc8, 0x18873fcc187d69a7, 0x181fa74b180cfc33, 0x17fdfd6417bcf7fc, 0x1793fd3c177ee0dc, 0x1772f5bd1768f1e1, 0x174e669017365770, 0x172afcd117270034, 0x16f0bb8a16ec9776, 0x168f35c516840362, 0x167d688b16416ce0, 0x162c18ac15f63c4c, 0x15e4bde615e1a17f, 0x15db252515c4169f, 0x1551ed19152c6667, 0x152455e515168259, 0x14bdc7d31476c19f, 0x14761b671449c677, 0x1410338d13ece825, 0x13e76d5a13be9ff0, 0x137b23d813540b3c, 0x13508ad513110baa, 0x12f7b01612f17e91], fw [0x226fb8162251c2e6, 0x22504d1e2237164a, 0x21e251e521c36d73, 0x21c1a89c21a4d565, 0x21a2691b219eaa1a, 0x2134bd9f20fbc2a0, 0x20f8e3c020d2e100, 0x209651ca204f607d, 0x2023ce13202007d8, 0x201b7f4c200d0f62, 0x1fffece71ff81723, 0x1fdcb80c1fc75ab4, 0x1f3a0fb51f2e1100, 0x1effffa61ef70b26, 0x1eec01641ee7964e, 0x1eb838ec1e8ef2a6, 0x1e84f3301e644811, 0x1e5244921e0aa4a6, 0x1e0855ff1dbae13c, 0x1d7c76031d5b6181, 0x1d4ec2921d1be8fd, 0x1cef2cc61cb83ef2, 0x1c9f40001c9d5997, 0x1c9ce4be1c7dcbc3, 0x1c79fb9b1c295154, 0x1bfa41161befc551, 0x1bdd2c501bd810d3, 0x1baf67fc1b70be5b, 0x1b3043ce1b1b59b5, 0x1b1af7551af30780, 0x1a8adebf1a5df484, 0x1a5013a01a4cdca9], fw [0x28de7782289b09cb, 0x286b73a12869e31e, 0x28627a57284a0f3a, 0x284296aa2830e33c, 0x27ea885927d35ea7, 0x27ca327b27a9bf25, 0x27a5f96227a202de, 0x276d25d0275bace7, 0x274921b3273cf413, 0x27394ab9272c9690, 0x270feddc26e9d0f6, 0x26d3966026c044c5, 0x26b9f0bc26a56326, 0x26862bc4268219e0, 0x2677878026084450, 0x26001d7925e9bfa9, 0x25cd924825c9f33a, 0x25ac6e3d258a1422, 0x257dcb6b2563c8aa, 0x25542b3025362d5b, 0x2534ec292522afbb, 0x2521bfe524dc12a5, 0x24c92f3924c49ef7, 0x24c0606424a82bd0, 0x2467af112444e69d, 0x2428c28724153afa, 0x24074e2b240624be, 0x23fa978a234bba9c, 0x232f701a2319b11b, 0x2317d3a322fb0286, 0x22f86daf22e7cd00, 0x22e6634522d9ff78], fw [0x2fb091232f751af0, 0x2f612bb52f5d309a, 0x2f5aca4f2f2d47ab, 0x2f132e5b2ee4be2c, 0x2ed34d1b2ed2ea3a, 0x2ec4ea942ea2f8b9, 0x2e9fc1152e8b5240, 0x2e7c7b092e31a712, 0x2e17564e2e0f97b6, 0x2df8c6522dd9fa1b, 0x2dd891152dc12f23, 0x2db96a112d804fbb, 0x2d6fa47e2d63d9df, 0x2d30d1e32d20c875, 0x2cf270b82cf0b24c, 0x2ce8b4c32cb16174, 0x2cb104492c947dc8, 0x2c88d73f2c0ed084, 0x2c0370032be296eb, 0x2bb376442b87ab58, 0x2b4539132b1a5044, 0x2af6defe2aeec71c, 0x2add55072abf3ffe, 0x2abc47762aaa86b1, 0x2a97e8b42a97b2f3, 0x2a7dbbec2a7180f4, 0x2a6f7d632a604a82, 0x2a4efe852a22d402, 0x2a1c7b1e29c52a71, 0x29abdae9293db926, 0x2929720f29286cf3, 0x291907e728e6393d], fw [0x36e97b6c36e7fb68, 0x36e5ea7536cf24d9, 0x36c1f94536b3b0a3, 0x36ae991e369b05e3, 0x369743c436671a4d, 0x364e6a5e364b7f34, 0x3632740e362b3e7c, 0x360b820635df9062, 0x358a365c3589c5f1, 0x356c548e35655549, 0x352e211434d43745, 0x34aa42403485d023, 0x343e98f2338d80e8, 0x3337b0403313a80b, 0x33108f3532fdd91a, 0x32ec6705328ccdea, 0x32740bf93269cc5e, 0x325e24f2324bdd3e, 0x322638de32028f33, 0x320163d531c37009, 0x31c1a7a931bd44fd, 0x315d327a3154faed, 0x312e7ef430fded07, 0x30e9b28130e2c75c, 0x30dceb9e30cb368b, 0x30ca1a6730b71cef, 0x30b5250530846f88, 0x307ffb6c307663e8, 0x3066f8d53048586e, 0x3039da06300ac4e0, 0x2fe4458c2fccc62d, 0x2fc281dd2fc0c2a1], fw [0x3bcb202c3bb2acd8, 0x3baaf9dc3ba6f6c3, 0x3b805e7f3b7ff3aa, 0x3b48cf6a3b316da0, 0x3b0100083aeef33c, 0x3aebafbb3abdc087, 0x3abd367f3ab4079b, 0x3aafe5f13aaf892f, 0x3a9b3b243a8d4284, 0x3a7a38163a6ff69a, 0x3a44623b3a43fb26, 0x3a34f8803a277129, 0x3a0b3a1839fd11d7, 0x39f3cd8c39ec7330, 0x39d0b9a739ca496e, 0x39bfc44c39adab89, 0x39a15196398189da, 0x397074533965b3f2, 0x3941bdfc393af881, 0x39290c4939001743, 0x38fe834038fb6b3c, 0x38c2e00d389d2d61, 0x387e7ac4385f9a4d, 0x38248da13821ce00, 0x381b500c38152798, 0x37f9b3d737ef991b, 0x37e173b537d54c81, 0x37d193db37d13f37, 0x3778476d376a6689, 0x37679352375c2d64, 0x3744d80a373211df, 0x371d8408370b1b7f], fw [0x42509b4d4222186e, 0x4220a9f341f29f48, 0x41d3296541c30ca0, 0x41ac2cbf41ab3631, 0x419d2962419910b2, 0x4174ddaf41736ebf, 0x414fd63f4137eff8, 0x4130378b412ccadb, 0x4123140b411d1c89, 0x4118d4b6410db985, 0x4104f1c540fe2b67, 0x40eea99040b94085, 0x408f94e54050acff, 0x400bac3f3fdc6614, 0x3fb682fd3fb0c61d, 0x3fa579e33f580c75, 0x3f1d2f8f3eb3982b, 0x3e93a6ae3e6640b8, 0x3e5a295a3e341b26, 0x3e1a94043e09490f, 0x3df713623df264aa, 0x3dd78c553dd1a1e5, 0x3dbbdec33daace59, 0x3da377263d9b3ceb, 0x3d7f0d903d750096, 0x3d7109373d36c45d, 0x3d0e2d483ceb7e14, 0x3ca641103c901b6f, 0x3c8930173c85be02, 0x3c660b743c609902, 0x3c2df2c53bfb45e6, 0x3bf63ee53be1bb71], fw [0x499d43ca497a5814, 0x495513794933c4f7, 0x4917d12c48defcf6, 0x48da176048b58ceb, 0x488f734a48543045, 0x4840d8e4482cfe7b, 0x4828bef348136aab, 0x47f0441947dd3d5f, 0x4788b114476fa775, 0x472eccda471c44f6, 0x46c8575c468dfae2, 0x4679b73e467552b6, 0x466e5a19465a63d4, 0x4652089d46464f4f, 0x461cb3a745d2dbf7, 0x45cf87d545b1f73b, 0x456e95594550f1a4, 0x45129a9d44d2a60e, 0x44c6a4e044a73dbc, 0x4498217e448ddacb, 0x4488ed61442bddc4, 0x442afe7e43e8eb70, 0x43d6c92f43b4fec4, 0x439fd8c0435fbdd9, 0x43552e17434970be, 0x43423af7431ec29d, 0x42f43cd342f3d438, 0x42e571b142c58232, 0x42c2838742afdf7a, 0x42ad50e6429c4643, 0x427d7f9d4270a0e6, 0x4265969442522bb0], fw [0x5028dfe25023d6a6, 0x4fb876604f8dd205, 0x4f748b0d4f59d562, 0x4f1a0a8b4f01dd31, 0x4ec4c64e4e9d0ce0, 0x4e90c8234e7930f9, 0x4e6c76454e6af991, 0x4e699c9d4e47887c, 0x4e1ac04b4dec2b5b, 0x4de333dd4ddb20b8, 0x4dc63da94dbd3cea, 0x4d8f6ae74d8c81c7, 0x4d5a8d534d36c977, 0x4d00ddac4ce28477, 0x4cdbbf744cce59b2, 0x4cb104734cad0515, 0x4c98eb794c8cb611, 0x4c4a34ac4c48c75f, 0x4c3cdc814c39b440, 0x4c2884b54c18223f, 0x4c157c3f4bfee13b, 0x4bc274da4ba8368e, 0x4b88c3fb4b514cf5, 0x4b441a9f4b403d28, 0x4b3eff244b189297, 0x4b03ea814afe9279, 0x4af4fce54af3e56c, 0x4ad10f784ac2a39d, 0x4ac0518a4aaf7a0c, 0x4a9f8c854a709561, 0x4a6c12da4a3604fc, 0x49fbe4c449ae29bc], fw [0x567d09ae566a3d68, 0x565d77eb565c06a0, 0x564a29385630ec34, 0x560b735f55ed3186, 0x55d4ae9255ccda74, 0x55bef37655553c4a, 0x554b06f7551f462e, 0x54fd220954dc1e3f, 0x54d8bd2854bbf587, 0x5473ffc2545419b4, 0x54507fe1544dabfb, 0x5430540d542953f5, 0x5408312853fb99b5, 0x53d167a553ce7758, 0x539f992d539ca538, 0x539c9da7538c1758, 0x538a041b534b327a, 0x534961dc53492800, 0x534864df53330a2f, 0x530b036352cf6388, 0x52be8c0a52bd0300, 0x52b3c55c52a281b0, 0x5279124e521d4c43, 0x5206d22b51c9b198, 0x51b58b2b51acd791, 0x5194062a51875705, 0x5159abee515648b4, 0x514a3caf511c36fe, 0x50eb76d750d42265, 0x50c5fae6509f17db, 0x508f41dc508540d0, 0x50794c0450704369], fw [0x5cdf65435cab3e93, 0x5ca971965ca025aa, 0x5c9b0f0f5c8311c0, 0x5c7d86805c4c0240, 0x5c4565395c2ddea2, 0x5bed7ac95bb48aa4, 0x5b6a3bf75b5f27f4, 0x5b5b98db5b477231, 0x5b42896c5b06f65e, 0x5aeb08ac5ad4ab01, 0x5ad17e3c5ab193ae, 0x5a86f0335a7b9d57, 0x5a50fb915a3bf7e4, 0x5a3305725a090d83, 0x5a05cf3259ffaa14, 0x59c5de6759c2510c, 0x599f17485996dbc1, 0x597a97bf59777306, 0x596df1735964a18d, 0x5943e57d59320a79, 0x58e3346358cd0379, 0x58a1135b5842678c, 0x583d6ecd583a051a, 0x58076aa958002b43, 0x57f346c757e19b11, 0x57d6680c57c780a9, 0x57a7c14f578ca279, 0x5768e7605753d81d, 0x574f456a5745b281, 0x5731098856de223d, 0x56db32e256b49a4e, 0x56a9ae135692518e], fw [0x64ed61ef64d2d869, 0x649aa447648e8f4b, 0x647c16dd6421eee6, 0x641907e963b5b4dd, 0x638d3c4e6357f67c, 0x634c0f866315725f, 0x62e832f462de539b, 0x62be280a62986759, 0x625768ea6210cdff, 0x6202171061fe8231, 0x61f24a7c61e1f3a1, 0x61e16e236190fa49, 0x618191db617d0371, 0x61701fc6611086ab, 0x60d3fd9560c28b80, 0x607e3763607acb5f, 0x607624d56074c5c1, 0x606abbeb6062f265, 0x6043491f603a6e8f, 0x6037e13e60132c44, 0x5fc53c7b5f96cd4e, 0x5f7d75fd5f42e598, 0x5f1404615f0cade3, 0x5f04916e5ee96c4f, 0x5ec7403b5ea7f594, 0x5e7b36065de27807, 0x5dc31de25db1e8ed, 0x5da5bdd15da4db2a, 0x5d9ebe885d7cd923, 0x5d30a6065d3077de, 0x5d2d8d305d232eaa, 0x5d0c69255cf47009], fw [0x6a93d0756a7288ba, 0x6a5ef2ed6a206800, 0x6a14611d69deecb4, 0x69d694d669bf981a, 0x694ac6b669313a73, 0x69305d2e692d205f, 0x6924ba5d6907921b, 0x69054f6568ff9951, 0x68ebf98c68e20fa3, 0x68d909f768d201b1, 0x68c337ee68b0283c, 0x6889a71e688414cc, 0x6879c32c685e067c, 0x685afb0d68547268, 0x684a8d8f6845a542, 0x682c08f4681b82ca, 0x67f63acf67e9f617, 0x67be083f67a6de22, 0x67a2cd0767872653, 0x67497c1367389f64, 0x6720344c6706b597, 0x6701810566f87e4d, 0x66c33f0b66bc1c0a, 0x66b49a34669bcd84, 0x668f451d667b869f, 0x667242fd66554c9c, 0x663368f0660b4157, 0x65ba06f165a9ba7c, 0x658fb0ec6529fdd2, 0x65291d2c652120ea, 0x6517a0cb65172bb9, 0x6514bc7864eebd4a], fw [0x71eed6b171d192cb, 0x71c517e571a94621, 0x71a0dd82718f2743, 0x7131157a711c4419, 0x71103eb5710eab4f, 0x710114b870e81bf5, 0x70e241c370ce91a2, 0x708602ce706f0698, 0x7035458c7031374a, 0x702817fd70122297, 0x7012199f6fd4e269, 0x6fbfa0946fb4b7a3, 0x6f9d124e6f81d3af, 0x6f49805c6f0e287f, 0x6e4e6fb16e270094, 0x6e1a53556e0474c1, 0x6dee4d006debe7c3, 0x6dc09b7a6d9ed33d, 0x6d9df0dc6d56bc82, 0x6d371c276d3032e8, 0x6cf19b466cf008cf, 0x6cca4ee16cae0f01, 0x6c9e4cc56c852761, 0x6c32ea0b6c2ecbe9, 0x6bf5cc136bf0b87f, 0x6bba275d6ba75e44, 0x6b96f4e46b912bbc, 0x6b79a13e6b6cd43a, 0x6b6647e16b143a6f, 0x6b11d31f6b0c58ee, 0x6b0c4aaf6ae1a554, 0x6ad342cd6aa256b3], fw [0x773fe983773de3e9, 0x77356329772d7808, 0x771ddba7771dae9b, 0x76f6867876f00b2f, 0x76c91d87768e754e, 0x7672d8c475f82606, 0x75e79dbc75e76ff5, 0x75cbbeea75ae969a, 0x75a41f967590ae9a, 0x758551ae756f4814, 0x755288e37545f66f, 0x751ace6a75174cdb, 0x7500ad4474f90b77, 0x74e96c3b74d109c1, 0x74b8957374aed203, 0x749ea2dc74815391, 0x7470f6ee746e6c58, 0x745a15ee745951ea, 0x744b773174444786, 0x74306a907424a6c5, 0x74183afa73e1f9cd, 0x73c84d9873abaeb3, 0x739d330e739b3273, 0x737190b27369ffc6, 0x7367dfc07366f1b9, 0x736663bb7327810b, 0x731b5cad73076da5, 0x7301622d72f1ed71, 0x72e3057672cf109a, 0x72a89b23729260db, 0x723338f972326763, 0x72196ddd720e41a9], fw [0x7ef0798f7eed9286, 0x7eea0ffb7e92705b, 0x7e8a4ec87e415302, 0x7e3376df7dfe7dcc, 0x7df3fa497df29c89, 0x7deb75537db406bc, 0x7d9a42857d77cab6, 0x7d619ae17d317b80, 0x7d22f8b77d20c5a1, 0x7d03eb557cfdb7e1, 0x7cb5cc1f7cb07de0, 0x7ca98ea67c8cc210, 0x7c73315b7c3eb634, 0x7c35ec9a7c274cf8, 0x7c23d0267c0f9d99, 0x7bf903a97b81f833, 0x7b81578e7b5f4487, 0x7b5481e07b3d5b69, 0x7b15f2117af47ae5, 0x7adaab4f7aa8a68e, 0x7a7e8c397a683efb, 0x7a61ff647a51593f, 0x7a1c5a3479fa7973, 0x79ef703779d505b6, 0x79d429e379c8aa52, 0x79c5917c79afef80, 0x795e5453791b160c, 0x78b20ad57882dac4, 0x7802762777dbc08c, 0x77b2ef4e7796db36, 0x7791ed20778897d5, 0x7775fa2777508a80], fw [0x859611288594f06a, 0x858e859e857e78a1, 0x855ef9f0853f0bdb, 0x84f5363984efc347, 0x84d754c584b8a0a4, 0x847ba861846e6320, 0x8460981984503f32, 0x841eaf9783e037ca, 0x83ccfa8b83c76e22, 0x83c4ed4283ba5475, 0x838486e483819f88, 0x8380c9c7835b4357, 0x8321bfa48319d9dc, 0x82fecfc882c72e98, 0x829caab48252c7ff, 0x82028f5481dc80a6, 0x81cf3d268172c222, 0x81531c498148f0e0, 0x814244cb810f05db, 0x810e24a4810ba211, 0x810302a480d8f312, 0x80d31e8980cca990, 0x80c6ac0e80c4f2fb, 0x80b7700f80a60247, 0x80a58803805c478e, 0x805b8f20805653dd, 0x8015604d7ff1ac8d, 0x7feffac87fd2137a, 0x7fd088827fca3aab, 0x7fa9e7417fa5467b, 0x7f9783677f88554a, 0x7f6ec69f7f5f3f56], fw [0x8b5954978b4b8c96, 0x8b06ca818b069c59, 0x8afbcba48af50c35, 0x8aedf89a8a929c7b, 0x8a86e3218a81981c, 0x8a4f038c8a3da86c, 0x89c2d40f89c07bdc, 0x89a07bcb8962532d, 0x895802de8951488a, 0x894cc4d5894828c2, 0x89354c6f89187cee, 0x890af5f188e23087, 0x88d2f6d188c12d27, 0x88956e8988836e80, 0x8863add5885b139d, 0x88522ba98833d39f, 0x8822c8fc88088281, 0x8804d88687e12578, 0x87df7e1187d28709, 0x87c8eea887c38a7c, 0x878f7eb68766ed24, 0x87614c0d87603a38, 0x8744972c874473ec, 0x8728864786ee2778, 0x86e613de86d3c37a, 0x86cb4df186b958de, 0x86b5115786ae270b, 0x869d0dcb864748ce, 0x862628c18617f176, 0x85f1771685f154aa, 0x85eca02185d87cf3, 0x85c83e3485c59ee1], fw [0x92b0d83c9289dd8e, 0x927e7b71927b40df, 0x927761ab927713dc, 0x92623e76925d38d5, 0x9218f8ba9201b94e, 0x91e2f62a9168e2f0, 0x9165ca1a9156efad, 0x912aab579127c4f9, 0x90e208cf908ca7c4, 0x907ea107907b73c3, 0x905246119040ee85, 0x903cbe5b902d45bb, 0x902106c0900a15c0, 0x9004e6629000bc32, 0x8fee351f8fcb166d, 0x8f8acefc8f5327ec, 0x8f2ec4558f25bd01, 0x8f23c6838f0f23f3, 0x8eee9b598e9a2e45, 0x8e925e978e62854a, 0x8e4ba7298d8b14ab, 0x8d6835768d6475cb, 0x8d36be478d22d085, 0x8d12f01d8d070ae4, 0x8cfc9cea8ce42147, 0x8c9894aa8c91f352, 0x8c61c2ed8c3b7acb, 0x8c2f32aa8c0ea4f6, 0x8bf12ff88bc4df63, 0x8bbe1a848bbdbf41, 0x8bb6b0f38baa282f, 0x8ba89f448b62eaf1], fw [0x9977dabd9942f8b5, 0x993a357a98ff6669, 0x98e27d6998bbd472, 0x9891c18e98500aac, 0x985000839828d92e, 0x97f68c7b97e16091, 0x97d48ddc97b7b5ce, 0x97903366978b7322, 0x9774f4c1976af4b4, 0x97646a4a974da460, 0x9733ddf49723a4cb, 0x971ea0da970d06ca, 0x970113b796dac4bc, 0x96d6496f967fd3fb, 0x9673ec8896719748, 0x96605ac3965f03a7, 0x964bc9e4964221bb, 0x962c53ed962bc40b, 0x962a876695b917b7, 0x957c370e9576d466, 0x955587e5954a659c, 0x951ffbd894d899b7, 0x94cea2c894be8dd9, 0x94a7f39f94a10550, 0x948e0f65948c8318, 0x94789a40944b8e57, 0x943a677e940f7628, 0x93e159b993b5dff3, 0x93993c47939786be, 0x93959eca937a5630, 0x934925e893266e85, 0x931cf4fb92ff7d25], fw [0x9f671c6c9f55dbf6, 0x9f43a77b9f410b22, 0x9f30c5469f3092cc, 0x9f2db2d89f2bbe82, 0x9efd99a29efba866, 0x9ee4cfca9ee2ec75, 0x9ebe40709eb8e07e, 0x9ea5ac509ea4b632, 0x9e494c1e9e2e5b52, 0x9e1fa17a9e0cda6a, 0x9e0bbde29df3420e, 0x9dec97d69de89dd7, 0x9dd3cc769d5eb05a, 0x9d5c5a489d45c349, 0x9d1170729cb9bab2, 0x9cb875d79cb58e02, 0x9ca6c1859c9e0c16, 0x9c9cdade9c96e861, 0x9c89b0d99c87568d, 0x9c6c40009c2cc73a, 0x9c049e3c9bf077d0, 0x9bc87ad79bc7b692, 0x9bb3eba99b596e17, 0x9b334a809b06b444, 0x9b0657639aff3fbe, 0x9afb7bf59adb36d8, 0x9ad70ccb9a83799f, 0x9a6f9deb9a549b74, 0x9a1a279e99fb048d, 0x99f98bf099e62c94, 0x99d6ab2399b063e6, 0x9982789a99804321], fw [0xa685ef77a66fa9d1, 0xa6653704a63bc631, 0xa60f9a0da5ddebf9, 0xa58c97c3a5859fac, 0xa5758c13a4f2a12f, 0xa4a74382a49de22a, 0xa4977a4ea46bfd4a, 0xa4432891a3ff3b21, 0xa3e4ece7a3d24c34, 0xa3d24401a3bd6691, 0xa3a6682da3846605, 0xa380a3baa3793eb5, 0xa36210eca35e5322, 0xa33288c7a30da8ff, 0xa2ea2964a2d6d1bf, 0xa2bdd0e8a2b59204, 0xa2a0a8dba293a66f, 0xa27f6ffea251ac7a, 0xa240a29ba21f7422, 0xa210e57fa19f156e, 0xa18f551fa18a1af4, 0xa1705428a16dd959, 0xa14ec5caa120da65, 0xa1028bcba0fd5011, 0xa0f18128a0b9234f, 0xa09d4ae7a064f6c7, 0xa064e0a7a0541e68, 0xa0536ccca019a3d4, 0xa000f8429ff26447, 0x9feda0f99fe8df39, 0x9fa511249f926410, 0x9f8c460f9f6bd4b6], fw [0xadd75270add2eebd, 0xadc68e38ad4dda32, 0xad4ab17aad4798a4, 0xad290247acde6003, 0xacc03476ac6fc5fa, 0xac4d233eac247e70, 0xac20f33aac1aaf67, 0xabe553a2abd13adc, 0xaba77d3daba50b62, 0xab8a807dab586f31, 0xab563c2aab561891, 0xab4bf977ab429763, 0xab3c1642ab37bf5c, 0xab34f676aaee40d1, 0xaad6f12daab82a7c, 0xaaab05b9aaa1e655, 0xaa9f3638aa9225c5, 0xaa8e81fcaa6b6f07, 0xaa4e720baa495a1d, 0xaa2445c0aa22779b, 0xa9fd7173a9ce2e93, 0xa99d8701a9232b7d, 0xa9098089a9012985, 0xa8be7a9ea857e2a4, 0xa833a841a81ed9a5, 0xa81a3828a8147f26, 0xa806a7c1a80059d4, 0xa7f27eafa7f07380, 0xa7aa4e5ea7a6aded, 0xa78c42b7a78613fb, 0xa752b979a717f4ac, 0xa6e92a54a6e86ae3], fw [0xb416bbbeb3e04cda, 0xb3d85b05b3bd79c6, 0xb3a50b16b38a25af, 0xb389f533b38533b7, 0xb37201f0b369c2d0, 0xb35ff1cab33c5965, 0xb2e96069b2e3ce30, 0xb2a26858b28ec51f, 0xb27c77f8b27b6f76, 0xb2781198b26c447d, 0xb223b23db20c55f0, 0xb1f4d412b1f019d8, 0xb1ebd1b1b1d809c6, 0xb1d7c710b1b4dd1a, 0xb1ab8d77b17c6cd0, 0xb175ae44b10b2754, 0xb1094b5bb10069a9, 0xb0f2c29eb0dac4d5, 0xb09d212bb09cea51, 0xb06835f9b05c0d10, 0xb05789b8b0448ab8, 0xb038f314b0367c77, 0xb0211214b01b3616, 0xaff0422eafd59140, 0xafd141f4af9711ea, 0xaf944427af8e20fd, 0xaf25b50aaefee61c, 0xaee14bafaedd8568, 0xaed442acaece86e9, 0xaeaf2fc9ae8d71fa, 0xae562f81ae5315ad, 0xae0b8d36adeda1ab], fw [0xbaf82ac5bad2c165, 0xbac69e54baa6fb35, 0xba90b381ba76b926, 0xba7338ccba391185, 0xb9f1e518b9e7edf3, 0xb9da2e54b9d79310, 0xb9d65317b9bcac0d, 0xb926b921b91f495f, 0xb8c82840b8b02256, 0xb88ca645b8809936, 0xb858852ab8480512, 0xb7e4d9cbb7dbbb9f, 0xb7d2465ab7c540fc, 0xb7bef525b7b9dc72, 0xb7afbc46b7a6b2e1, 0xb797440ab78c6695, 0xb77f9827b76f6118, 0xb765e948b735d5b7, 0xb7353d52b7101551, 0xb6fb798db6dd4a7f, 0xb6b85502b6b64959, 0xb69d7966b695a938, 0xb664de39b6381b04, 0xb5dfd233b5b749f3, 0xb5b50502b5b2bf6c, 0xb596f41eb5688a91, 0xb4fee8f8b4d88def, 0xb4d1c759b4c44bf3, 0xb4bd3179b49c43a7, 0xb48de120b46cfbd1, 0xb46cf224b46894b0, 0xb429e977b429bfe7], fw [0xc1aab1fdc1a55f1c, 0xc19a9298c187f2af, 0xc1756563c16b3897, 0xc14d4e36c14a61ba, 0xc14041c5c1028c89, 0xc0c36230c090ea83, 0xc089120cc083fccc, 0xc0664436c04a2cd7, 0xc0486bf3c01e2cc3, 0xc01bcfcec008bf22, 0xbff3ebc9bfb569bc, 0xbf65c190bf1f274f, 0xbedfb522beb82d4a, 0xbeb7786ebeab3475, 0xbe81eadebe630408, 0xbe52797cbe2890d9, 0xbdf72b3bbddff0ca, 0xbd9a8a67bd953a5a, 0xbd9052eabd21a015, 0xbd17ab14bce45a55, 0xbce0d957bcd34fb2, 0xbccdd637bc909430, 0xbc7f7a94bc3a3354, 0xbc37b2ecbc244a5b, 0xbc11c0e6bbf53d2d, 0xbbe6a683bbdfe982, 0xbbd432d1bbcef62c, 0xbba5bf0bbb8b1479, 0xbb86dfaebb73eda8, 0xbb699237bb40da49, 0xbb35b122bb354b1a, 0xbb16d08dbb05f98b], fw [0xc92691c8c907ca46, 0xc901c060c8e7b929, 0xc8c74ad7c8c545ab, 0xc8a20300c83aa64d, 0xc82281b5c81ecb7f, 0xc7e4decec7e380b4, 0xc785c1f0c737e71b, 0xc7374a88c7198de6, 0xc6db3edec6d3b944, 0xc6d28bfdc6b6003f, 0xc658a243c642b363, 0xc632696dc62ab375, 0xc6271051c62624fe, 0xc61078b1c5f85297, 0xc5df3ffdc5affd1d, 0xc5a6018ac5a55ca0, 0xc597fdb9c58dda49, 0xc57acfd0c52ce5b8, 0xc526e20fc4f55009, 0xc4c689dec4b38013, 0xc49ab1efc48e8c92, 0xc486f15dc471f259, 0xc447bbc3c3d7d235, 0xc3d44d39c3cd61e1, 0xc38c1ce8c37b0275, 0xc324be11c2ba1f83, 0xc2b263a3c2a08681, 0xc28ef86ac27de216, 0xc279bd43c27729cb, 0xc26097f6c24f74d0, 0xc24c751fc2190ae8, 0xc20d27dfc1cfcae6], fw [0xcfe46228cf92a901, 0xcf699a9acf65799a, 0xcf462255cf417966, 0xcf377ca8cf2b14d1, 0xcf1015e4cf0944b2, 0xcf011a8ccebf4ac8, 0xcebbddffcea24aae, 0xce7df0efce741d63, 0xce688303ce67b441, 0xce377614ce0580c7, 0xcdd6a29ccdbab584, 0xcdb16b99cd9fa193, 0xcd89e1cecd841023, 0xcd626a8acd52f80a, 0xcd30cec3cd06fa04, 0xcd03d753ccb756f9, 0xcc42adcacc3ddb9a, 0xcc392aa8cc30c63e, 0xcbe38ad2cbe0a524, 0xcbdecf1acbadbeae, 0xcb8103afcb4543b4, 0xcb1aac17cb1608c8, 0xcaf44431cacfdd76, 0xcabdb15fcab450b4, 0xcaaf987fca8cf414, 0xca8695dfca8406ce, 0xca6f56bcca68a40f, 0xca08ecf8c9f4d450, 0xc9d3fd87c9ccd8a5, 0xc97d599cc972d9f1, 0xc9708b57c94fd244, 0xc94d90c7c9369730], fw [0xd6b48fefd6aec196, 0xd6a15a73d68018b4, 0xd65be122d657b10c, 0xd60b92d3d5fc9b5e, 0xd5ee38d7d5d6723a, 0xd5ce8789d5cbb193, 0xd5c73a4ed5687e8c, 0xd54c1269d5454614, 0xd52fa344d528ddf4, 0xd511c9cfd5111697, 0xd4e29dcdd4d30b07, 0xd47c35e5d460e08b, 0xd45e1197d426939e, 0xd4210bc2d41fd4c7, 0xd3e72e42d3c482f9, 0xd39baafcd39b5f02, 0xd38f5a9ed3597425, 0xd34d96f1d340cbda, 0xd32aaeccd316c534, 0xd2ffc003d290a3cb, 0xd275fba1d261e205, 0xd24967ded21859bf, 0xd211bdebd1ffb9a2, 0xd1aa50b7d19c6dd4, 0xd185a6cdd17d4b1a, 0xd16bbe06d14a4efb, 0xd13ebe39d13be568, 0xd107f5b0d0e0b782, 0xd0dbc538d0bdf371, 0xd07dc7bcd07687a3, 0xd0557e12d0130de0, 0xd00bb801d001c71c], fw [0xdc9383badc8b47e3, 0xdc53b8b1dc38c8fa, 0xdc371e3ddc31cc9f, 0xdc24fd2cdbff32a3, 0xdbfc7144dbf4c50b, 0xdbcbc2cddbc92898, 0xdbc88b72db996acb, 0xdb688623db5de94f, 0xdb4e1848db3c56eb, 0xdb31bce9db20d5f5, 0xdb03fa5edae03cbd, 0xdad82e97dad30863, 0xdac4786fda99fbd4, 0xda844d59da70cf7d, 0xda606bdfda4edc3e, 0xda258aa3da03cac7, 0xd9fa33f5d9edba03, 0xd9e8d41bd9e1f65d, 0xd9ab8b93d9ab1ef8, 0xd9a4edbdd99a5e31, 0xd9986b7cd977ae10, 0xd965da83d960c4fe, 0xd93bb6e0d9125868, 0xd9123abdd8ead736, 0xd88cd9bad8847890, 0xd877e7dcd84cdc2e, 0xd84208dad80bf1f4, 0xd7a3d0a7d78ac3ba, 0xd7624eaad748e091, 0xd7416873d722a8d3, 0xd7092df9d6f90159, 0xd6d60d3fd6b9e8a9], fw [0xe1ca9ff0e1bf42c1, 0xe1b67155e1b168f3, 0xe16fa8d3e16a57df, 0xe126cbe2e1108afb, 0xe0e3f538e0d3ee26, 0xe0befd31e0a802e4, 0xe0a38cace098320d, 0xe0907db8e08cb564, 0xe07fea6fe065662d, 0xe053c0e3e049c49b, 0xe045ae2de03e6bc4, 0xe0380519e004ee70, 0xe000743fdfe5f0ef, 0xdfc67b1bdfb3f2e3, 0xdfa377fadf778a4e, 0xdf77872cdf3ab1c9, 0xdf314bdbdf18e6d5, 0xdede87b4deb941a2, 0xdeaadf1bde98a38f, 0xde981657de918b21, 0xde8a3cf6de8218cc, 0xde65403dde58f855, 0xde4e9d6dde2e43a9, 0xde2afd0fde1ff6fb, 0xde196c91de0bad5c, 0xde0b5e18ddfd4ad5, 0xddbb6877ddb532c6, 0xdda723aadd7a10a0, 0xdd565baddd52ca0d, 0xdd48c3fedd2bd52c, 0xdd2ab8c0dd28eecf, 0xdd014cf7dc9e82fe], fw [0xe8a7440be864ee7e, 0xe8458ed4e83eb354, 0xe8359c80e7ff9bde, 0xe7f5b6b0e7c778bd, 0xe7a1ffbae78bf2cf, 0xe77dd694e76a9aab, 0xe7571196e7550530, 0xe74e8c4be7405dd9, 0xe727123ee700a85b, 0xe6dcff2ce6cbbdd3, 0xe6b04e82e6a09d1f, 0xe68d81c4e665d558, 0xe6643e14e63a0f0d, 0xe633b277e621f124, 0xe61e298de60ade3d, 0xe5e59513e5e4ff5c, 0xe5e4ba3fe5d06111, 0xe5ad7a93e59f0966, 0xe597eebce55d49f7, 0xe53ae72ae52589a9, 0xe511611ce4fe5058, 0xe4e0e32ae4d9ab52, 0xe4d5ea13e4b53be1, 0xe49da01ee49036c7, 0xe4791389e42c9bfe, 0xe4209791e3fecbb9, 0xe38f4fc7e36dd1b6, 0xe36a9049e35501c3, 0xe3191912e28d686f, 0xe270e2a9e26c65d4, 0xe26775dae264059b, 0xe220b530e20f8f5a], fw [0xef182053ee791ec8, 0xee77a48aee5a2147, 0xee503957ee419311, 0xee205152ee1aae29, 0xee08946aedca575e, 0xedca1044edc8fb07, 0xedb6da28eda2e010, 0xed968f16ed739f34, 0xed700687ed52b2e5, 0xed23e51eed08ed5a, 0xed08adebecf54bca, 0xecd6911eecd33ce4, 0xec62e436ec60753e, 0xec4c24ccec112e0e, 0xec0b0e72ebf10618, 0xebdc875aebc7aff8, 0xebbbcce0ebb46184, 0xebad582eeb649218, 0xeb6399c8eb4d0105, 0xeb474824eb360536, 0xeb281dc4eb194b32, 0xeaedcf8feada7bc3, 0xead9ae5deac99105, 0xeab87bfbeab6fdd2, 0xeab6b82fea9b301c, 0xea753e15e9fdda29, 0xe9f986dbe9ec78c1, 0xe9a0c77be95d0429, 0xe945679ee93eb3ea, 0xe920546ee907b4f2, 0xe8f8333ae8dc1e06, 0xe8b54894e8b29eaa], fw [0xf6177f60f614a0aa, 0xf5db1923f5ce9220, 0xf5c02f99f5b9a52f, 0xf5643210f53d46b4, 0xf51420faf507fbd1, 0xf501334bf4eab32f, 0xf4c9276df4c72ea2, 0xf4c08f7df4b5c879, 0xf45e226ef430f07b, 0xf411d24bf3e580ec, 0xf3c388fbf3b27013, 0xf37c944bf32dd49c, 0xf3124553f2f448d1, 0xf2d1a466f2ae1ace, 0xf2a8780ef29fcf59, 0xf2863d23f271662f, 0xf26c8311f264b10d, 0xf25a7a0ef24bacbe, 0xf2397f96f235fa2e, 0xf2309961f1ee676b, 0xf1eb509af1d3c9f5, 0xf1c55b42f157bd95, 0xf147280cf14435bc, 0xf142c2eef139f762, 0xf10ec535f1061321, 0xf0f0715bf0e8e11e, 0xf0af1312f09b660b, 0xf01ee36df018a87e, 0xefe15d03efac2a92, 0xefa65183efa0c32d, 0xef9fef3def7fe63c, 0xef607b3fef30788e], fw [0xfceb6d02fce7575c, 0xfcda75b8fcd64cb9, 0xfc92f99cfc91dd37, 0xfc89d16efc7ee000, 0xfc70f391fc3dd8bc, 0xfc33c24cfc2ebbe6, 0xfc0d9a8ffbe56556, 0xfbb09448fbac9597, 0xfb7ee5b1fb7a0e9e, 0xfb6fc46ffb6d1622, 0xfb59be1ffb5145ee, 0xfb42e367fb1c8053, 0xfb0ac8e7faa3b1a8, 0xfa9cf440fa954f21, 0xfa77c88ffa5abebc, 0xfa54dd56fa3f27f6, 0xf9ce2bdff9bb76d7, 0xf966cf93f9608f10, 0xf95e60bcf933ec1b, 0xf9335140f92f3f67, 0xf92288a7f910acd5, 0xf90a907df908708a, 0xf8fc2e72f8f64ada, 0xf8f07797f88cc957, 0xf885f7f8f885bcfa, 0xf8744d62f863188f, 0xf8608fbef835873b, 0xf8316f17f8059ecb, 0xf7d9afcef7aea0c4, 0xf6ca0b44f6703fb6, 0xf6690598f65fabc5, 0xf6432344f61e3985], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffa2cb09, 0xff6c5d29ff5b331f, 0xff4e753fff2a1ec9, 0xff15fa68fec7dfb3, 0xfe796e62fe4f0d6b, 0xfe4168dcfe2d4b83, 0xfdf15de4fdab16db, 0xfd85cdb1fd5ca9ec, 0xfd38275afd037e9a]]
def HTl7 : List ℕ := [fw [0xd07df510d046ab3, 0xcee64770cea7bd0, 0xcde37d70cbb43bd, 0xca77b060c8690f1, 0xc81039b0c60c820, 0xc3ce78a0bd36f55, 0xbb2f1590bac70cc, 0xb3148e70b2a7c92, 0xb14d9c20af64d15, 0xac7d44b0a616c63, 0xa574dbd0a2675c6, 0xa050b4509a9b977, 0x980e17a09809580, 0x93eaaa309260258, 0x8e760af085b321f, 0x847188307fd903d, 0x7f6f4690781a452, 0x72f857906c5ee00, 0x65bbe21063ab490, 0x5f0ee7f05e6fd9a, 0x5ca476c05c998a6, 0x5ba28de0594dfb4, 0x577df7f051cb326, 0x5104b4f04f54c62, 0x3eab7450319daea, 0x2ec30820227e448, 0x22312180215fcbc, 0x1d80e7801c5dba2, 0x192f52c01663a2d, 0x12a7a320116d192, 0xb513f400693d4c, 0x548d3a0014b0ce], fw [0x1a4499c21a11d27c, 0x19ee7297198a8604, 0x194fc6c718c873b6, 0x18a25a1e187d69a7, 0x18493c19183c13f8, 0x180fda5f17f4c5d8, 0x17e0b9b817afd66e, 0x174f8e5d173acda8, 0x16c92bb6168d3962, 0x167d688b1675b436, 0x1671ebe2166520ed, 0x164a9cab1638f761, 0x1623a24215f26de5, 0x15ea24ee15e1a17f, 0x14fd36be14901599, 0x147dda0d147d4cd5, 0x1476c19f146f7374, 0x14137a27139a6944, 0x12f17e9112e68375, 0x12e31c0a1278ba38, 0x123587c41217031d, 0x120a33aa11e46921, 0x11e1a7c211df6099, 0x11b0f94b11ae5f16, 0x11334ec61116f367, 0x10e930dc10c5733b, 0x105605fb102d01fa, 0x1000c8610fd1a7ba, 0xfce0a990f5ce48e, 0xf4b11010f20ed5e, 0xdf128720de35be7, 0xd2e170f0d2c7189], fw [0x284a0f3a283fb08c, 0x281eb614280efee5, 0x27aa91c02798dde5, 0x273cf4132727f96c, 0x271f2de026eb499f, 0x26d5a7d926ce179c, 0x263ef55626084450, 0x25916110258b8801, 0x248cddc1245e5546, 0x2426c98f23fa978a, 0x23af8ddc23ae3185, 0x2358d5b223553d05, 0x22ee23d822bbc79c, 0x22b873622245abbc, 0x22315b4a21d63c96, 0x2199980221928eac, 0x211b3bb4210d5442, 0x20fe81b020d785b4, 0x209beead2080669a, 0x1fffece71f23ea68, 0x1e9a7f121e888174, 0x1e34ca7e1e0aa4a6, 0x1ddaed2e1d873638, 0x1d7c76031d5a8f10, 0x1d4319461d3c4814, 0x1d0c48bc1cc235aa, 0x1c9585001c7dcbc3, 0x1c4b0bd61c18e8f5, 0x1c0727a21bf014bb, 0x1befc5511b7d253a, 0x1b0ac0271b00908f, 0x1af22e081ac619a8], fw [0x36ae991e369743c4, 0x36488d7236292838, 0x35f6fc8b355193a7, 0x3533abbd34fb30e6, 0x343de19f34189875, 0x33d6946233904d59, 0x336b042f331d5dd8, 0x32cc8dda32a6fab2, 0x327713b5326f07ec, 0x3256cb3632562a0f, 0x319d93ab3195cac6, 0x3154faed31524ca0, 0x313ef49d312819e5, 0x30efff6530cb368b, 0x30b71cef307a859f, 0x3066f8d530592138, 0x30245e742fa0ad55, 0x2f5d309a2f1475e5, 0x2f132e5b2eefc6fb, 0x2eeda7082e98698f, 0x2e71ffd52e45c63c, 0x2e17564e2e16a595, 0x2dead5492dbee64c, 0x2cde2dd42c52fa5d, 0x2c2859c22c037003, 0x2bfcb5de2bc04fa1, 0x2ba566172b5bf231, 0x2acfe9ad2a9afef7, 0x2a97e8b42a4358ec, 0x291907e728b6dae4, 0x2893514c288505d7, 0x286b73a128569cad], fw [0x45b6de3345386336, 0x4524db8b44e1deb2, 0x4488ed614485be7a, 0x447626a644592812, 0x43e1890143c89260, 0x4397357243281d03, 0x4321c19e42f392df, 0x42e571b142cd1829, 0x42b6754a42894a14, 0x422016ce41f1bde5, 0x41c30ca041732f9a, 0x40b9408540a75856, 0x4038c99b400bac3f, 0x3feaf6a13f7a2b6e, 0x3f3d44a03ece94b9, 0x3e5a295a3e44eac2, 0x3d6a68923d025fbe, 0x3c8930173c609902, 0x3c52d9a73c3b97cc, 0x3bc0b2003b805e7f, 0x3ac2c99e3a7a3816, 0x3a2b9b2339fb102d, 0x39bcbbb839b7960b, 0x396904c239001743, 0x38da488938c62eed, 0x38c2e00d38abc768, 0x388280573877538a, 0x38760ad338618920, 0x382a2f9e37ef991b, 0x37cd973237679352, 0x374418a3370d7191, 0x36d5f70536ceb528], fw [0x549d6f655430540d, 0x53ed8c785333f90b, 0x5320e31253109682, 0x52d1b59b52829010, 0x5263023c525482d1, 0x520e87cd5155f4d4, 0x51157a4750321322, 0x501fe81c4f721be3, 0x4f5b3e754f232004, 0x4f1034664efc1aca, 0x4eadaa2f4eabf6b0, 0x4ea0b5734e6c7645, 0x4e2bc5a54df232ac, 0x4cd5f2034cd1cdef, 0x4cce59b24c97ff5f, 0x4c746c3e4c6939db, 0x4c26a3594bc9f45f, 0x4bc05b9e4af483af, 0x4ac2a39d4a2efcf0, 0x49cca3d349844950, 0x4975e6c9493941b5, 0x4935c14e48dce68f, 0x48d6b50a48c85283, 0x48722b58481abe3d, 0x47e4faea47c49712, 0x47b08585478bdfed, 0x4764ddfd46bfccb9, 0x46939320468f0d15, 0x46693b5846647279, 0x46336295461cb3a7, 0x461238734603f6d4, 0x45e5feda45b8e0fd], fw [0x6279b4416214e130, 0x6210cdff61f406fd, 0x61d1630a61c7cd64, 0x6198acbd612ab373, 0x612a6f8c60d3fd95, 0x60c28b8060b28892, 0x607d1f2d607ce96c, 0x6062f2656054b3dc, 0x604580fb6001b197, 0x5faa60ea5f7d75fd, 0x5f22ef9f5efe3e60, 0x5edcd9f95e804044, 0x5e4f19975e2f45b3, 0x5d8ef59e5d40e360, 0x5d1e81325c9f2735, 0x5c9b0f0f5c6b623d, 0x5c6750595c3f660b, 0x5bed7ac95b6301e4, 0x5b48ff235b1b63d4, 0x5b1a22a25b06f65e, 0x5a8d62495a05cf32, 0x59ec84a459eb5b37, 0x59c2510c58fee794, 0x58fd0a1c58cd0379, 0x58cb99be58bf35f1, 0x5854ee8f5836f95f, 0x581c4cc357a8a3ec, 0x57a6df155745b281, 0x5692b7a656543d03, 0x560d503d55e52360, 0x551f462e54e5361f, 0x54dd6bb054d137dd], fw [0x71a9462171903055, 0x718c2d3c710d02d5, 0x70951c6a705f6e8f, 0x70552d13702998b4, 0x7029319f701b725f, 0x6fe248506fd90405, 0x6faf7fe76f26f475, 0x6f202efa6e44d0c6, 0x6e09c41a6e008685, 0x6dfa5e116db675b0, 0x6d5d7de66d4f9d02, 0x6d02ba816cceb1e5, 0x6cb45b526ca72fbe, 0x6c4c50c66bf0b87f, 0x6bc4c6db6b6efc6a, 0x6b13578d6ad342cd, 0x6ab96dbe6a8f78b9, 0x6a85d9ec6a1fdffd, 0x68f5c5ae68435b6b, 0x678c87fb675e014a, 0x6749e7ae674268f3, 0x66f9c39466cee8fa, 0x66b06d04669c5368, 0x664c2f4e662d8ee7, 0x65effb5965ab349c, 0x65a5f91a6595c79c, 0x655a516965577da6, 0x64aa210d63fc8cc7, 0x63ddfccb63bf3094, 0x63b5b4dd63a6659c, 0x636586346354daf7, 0x6349105862cdeb3c], fw [0x7f9360357f2cc099, 0x7ec4336f7eaf09a1, 0x7e260f5d7dc273d8, 0x7d55086d7d54ddee, 0x7caf7e667cad8dd5, 0x7c73315b7c5eedb7, 0x7c5390927c3f9a4d, 0x7c373f167c01ea20, 0x7bb812707b972db4, 0x7b53cbd27b1bb820, 0x7a7e8c397a6e23da, 0x7a11143d79b8581f, 0x79783c7078caa82a, 0x78aab8ab7892875f, 0x7862b616784acd0d, 0x78074ee777d7d5c1, 0x77b85fde777e472b, 0x7758a538774c0b44, 0x77350cb8771dae9b, 0x771d267177156e04, 0x77084a8476ea283e, 0x769e76fe768724de, 0x7635e3787545f66f, 0x7502660874ecf419, 0x7498cea47483780c, 0x7480653c7478dd27, 0x744b7731743f5fd3, 0x73d9e63e73bcc2ce, 0x73a1153c739004d2, 0x7388ad9f72e254cb, 0x728b7789727551e8, 0x724b41ed71c6f1ea], fw [0x8c1622ad8c0ea4f6, 0x8bd267ff8bc4df63, 0x8bb9e50b8b3a72c3, 0x8b303d708b069c59, 0x8ae258828ac31ecc, 0x8abdf3a18aa12c00, 0x8a73aed88a39502d, 0x8a158a8689e0d02e, 0x89b3add18981dbb1, 0x893068f388f039dc, 0x88d404f988a23979, 0x87ec08a487e7da43, 0x879ac1a487920e0a, 0x87793ca3876c8d7e, 0x866a7749865e827d, 0x861db9ab86139348, 0x858e859e8574a27c, 0x8573087e8559c186, 0x853f0bdb84d754c5, 0x83d161d483ab7422, 0x8374a16083612471, 0x8319d9dc82e61425, 0x82c0f5ed82b3902b, 0x82963aec82923b8e, 0x828d9e37827e21f2, 0x822dfdd8821eeab9, 0x81fd58b8816dfa74, 0x81556e5c812573a1, 0x80e920fa80e3c8f2, 0x80d91be580c4f2fb, 0x80b645f180a7da16, 0x80a588038084c2fe], fw [0x9974dc18997272c7, 0x98faa8d898e27d69, 0x98c38a1498a398be, 0x983c9f6397f68c7b, 0x97f6047897c72a1a, 0x9790336696fbd2c8, 0x966001d8964ff264, 0x962a8766961d17b7, 0x961040bc95aa72f4, 0x9562ac7694cea2c8, 0x94ac76b4941db6f4, 0x93d3f161938af44a, 0x9383f5019315ae57, 0x9308652392ff7d25, 0x92804588922a9bb2, 0x9213151b9168e2f0, 0x9165ca1a914f7270, 0x9140cf549127bfe5, 0x90b6b4b5909899f1, 0x906c26ac90551bcb, 0x9029033990212e5d, 0x8fee43fc8feb05ab, 0x8fab14e08fa78785, 0x8f844dc18f5327ec, 0x8f49d8068f291bf6, 0x8e8649d48e22a546, 0x8de561bc8dd87d40, 0x8dc6d18a8d9d979c, 0x8d390e968d164001, 0x8ce666c38cc358b6, 0x8c99d0c78c8ee48c, 0x8c671e838c413d19], fw [0xa7017a92a6c7783c, 0xa5f75910a5f75018, 0xa5ba18e2a5a4d70d, 0xa599ee1ca58248c7, 0xa5670a28a4f35ef8, 0xa4a74382a3e9ab3a, 0xa3d38379a3a5d1f3, 0xa31c52a0a30a8df3, 0xa2d6d1bfa2d53f48, 0xa25a711da2140262, 0xa17c2b5da1766235, 0xa1660d8ca1028bcb, 0xa0f970e8a0f70998, 0xa0f18f67a0f18128, 0xa0b87946a0442966, 0xa0059e799ff26447, 0x9fa511249f9f4564, 0x9f2ffd2f9f1670ec, 0x9f1593a79f09f0d6, 0x9ee4cfca9e955eb5, 0x9e694b459e5ef9a5, 0x9e4031869e399964, 0x9e2fc4089e00b943, 0x9ddb71489da33eb8, 0x9d2eb28c9d056ac5, 0x9c8103fd9c747b96, 0x9bf077d09b9f3d6a, 0x9b74e7659b0e8f23, 0x9b0657639afb7bf5, 0x9ad3f3c39ac62d4a, 0x9a73c5c499fe3e62, 0x99d5e5599977f4ee], fw [0xb3e04cdab37f78fe, 0xb3652a8fb35d012f, 0xb2e921ceb2e2ee5a, 0xb295b459b223b23d, 0xb21b2313b1f4d412, 0xb1de3a22b1761df7, 0xb1447b00b11156f8, 0xb08ddd07b063c2b2, 0xb05c0d10b00190ad, 0xafdfafecafaac7f5, 0xaf438accae97414e, 0xade7aca0adb0795a, 0xad7c11afad35c0f9, 0xad1a99a2ad02e514, 0xacd541a8acc03476, 0xacb65580ac580f3d, 0xabd8c12eabd13adc, 0xabccd435ab89560f, 0xab561891ab547e8d, 0xab37bf5cab2b2ce8, 0xaafc8354aacea2b4, 0xaa83d955aa562d67, 0xaa09dd3ea9fd7173, 0xa9c73046a98068ec, 0xa956c72ba94f363f, 0xa9119dc9a8eca41e, 0xa8c83befa8779754, 0xa83c10e0a8017645, 0xa7f37822a7f27eaf, 0xa7b42322a7aa4e5e, 0xa78e7c9aa78613fb, 0xa7745dbca7164bf3], fw [0xc2a16fb5c27729cb, 0xc257aa22c1f3db6f, 0xc1d66671c1aa15dc, 0xc1a350fdc1a2f5ba, 0xc19be76cc13e8b10, 0xc0e1021dc0d32f13, 0xc0343a05bfc8ee70, 0xbf85b244bf4789a6, 0xbf31fb4ebeb82d4a, 0xbea6e7a6be7aa502, 0xbe404a16be2c6f16, 0xbe190a18bdea0eff, 0xbd0dfaf6bcb8f9f3, 0xbcb0846abc38fb75, 0xbc2c7f47bc21505d, 0xbc0fa741bbbdb36c, 0xbb7b47a1bb73bc17, 0xbb6a1f84bb63af1a, 0xbb5a5ea9bad4f9c0, 0xbad2c165babc8b3e, 0xba32c43bb9c56e43, 0xb9aca49bb9aa23bb, 0xb99f8aeeb969bd5d, 0xb94079d0b86b1f0e, 0xb837fe78b7b9dc72, 0xb757bdbab7393b52, 0xb6f43c54b6f35b1d, 0xb6e8391db6b85502, 0xb6aa2974b5fa96c6, 0xb5d53141b5af7124, 0xb54475cfb4fee8f8, 0xb4cf4674b429e977], fw [0xd18e46b4d13ea490, 0xd0e0b26ed0c06d51, 0xd0bc4344d068b018, 0xcfff5e17cfe03b06, 0xcfbbe19ccf959a5f, 0xcf65799acf377ca8, 0xcee49ce2cea10aeb, 0xce354125ce22fe25, 0xcdc6970acdb9c455, 0xcd9cec47cd7569df, 0xcd5a2b3acd57ec81, 0xcd19146dcd08db44, 0xcd03d753ccbd5225, 0xcc45913ccc443a20, 0xcc275834cc0fbddf, 0xcb9e4e30cb5c0adf, 0xcb4543b4ca8406ce, 0xca7345deca71b991, 0xc99b166cc99247e4, 0xc97e72c0c95f8ca9, 0xc94ac06ac8e4b39e, 0xc8960eb5c86f1407, 0xc7fe2f33c7fbadaf, 0xc7f894d9c7e6efc7, 0xc74e1969c74b0093, 0xc73c2626c7374a88, 0xc70cfb72c671de3d, 0xc6433ae0c62624fe, 0xc58dda49c50af37a, 0xc447bbc3c3704b24, 0xc34d6befc30806fe, 0xc2ec415dc2e1d363], fw [0xe0a802e4e09d60f5, 0xe0871ccedfb3650c, 0xdeeeb702dee65ffe, 0xdedf6fd6dea11d00, 0xde66c30addfd4ad5, 0xddebde3add8be466, 0xdd717930dd0a537a, 0xdc54e04adc53b8b1, 0xdc20fcaadbd394f7, 0xdb5ac28cdb3a0e41, 0xda8c79fbda5133c3, 0xda2115f6d9ca2360, 0xd9b77a7ad9474765, 0xd943899bd935a5f9, 0xd8cf5fddd8a30761, 0xd89ac87dd795568a, 0xd76f516dd7558aa1, 0xd7468ea6d733fc43, 0xd6e7c244d69e59c8, 0xd6852f06d657b10c, 0xd637dbe3d5feda4d, 0xd5ee38d7d5d79ac0, 0xd58a479dd54c52e5, 0xd53b126fd528ddf4, 0xd526419bd5202695, 0xd4c822eed42e8297, 0xd41391cbd404d7f3, 0xd3c482f9d35455b2, 0xd343e6d3d34190c1, 0xd29ac47bd29318cc, 0xd28bf7fed26ee752, 0xd211fdb3d1adb150], fw [0xeabdc468eabcb436, 0xeab6fdd2eaa267f2, 0xea731799ea5ed5cc, 0xea52324aea1ea158, 0xea0f1ff0e9ffbb55, 0xe9c58353e98a418f, 0xe96f5c28e96a6a30, 0xe95d0429e9573869, 0xe8dc1e06e8c904a9, 0xe8b714e2e8b67cfc, 0xe860a5efe8517af6, 0xe808e8b6e7f5b6b0, 0xe7bcfd89e7a1ffba, 0xe79a1393e790c3f0, 0xe761a349e6f05dcd, 0xe6eed7cfe6ee81d4, 0xe6b04e82e68257a4, 0xe68220cae6414389, 0xe63cc031e629c131, 0xe61e298de61bb2f0, 0xe5d578a7e58dd284, 0xe5797aa0e5735776, 0xe55d49f7e5196578, 0xe4c68228e4c2bbe1, 0xe4b97925e4b3bd62, 0xe32ccf1de2c3967c, 0xe264059be20f8f5a, 0xe1e8e350e1b67155, 0xe1a95f80e18cb3b6, 0xe18a41dbe17b2f91, 0xe16fb6f6e13b4f0a, 0xe0d3774ae0d07a43], fw [0xf96038eef91b682f, 0xf915251ff8742ee3, 0xf863188ff845ce6f, 0xf834ab49f831ab98, 0xf8059ecbf7bb3c90, 0xf78fe876f725783e, 0xf66e4885f6693345, 0xf62f6350f62da26c, 0xf6010647f5c02f99, 0xf5b9a52ff4c9276d, 0xf49caee7f40dc752, 0xf37a70d3f3758963, 0xf35d2b73f306d68e, 0xf2fce18df2c990ce, 0xf2863d23f264b10d, 0xf2124bcef20980d4, 0xf1f6f75ff1b42ca5, 0xf16c1627f12610c2, 0xf1061321f0eb3004, 0xf08c31aef05bef9f, 0xf0586f45f01e47fe, 0xf004c8aeefb111b8, 0xefac2a92efa1e286, 0xef0bef9aeebf6080, 0xee5a2147ee4ca731, 0xee3dbba3ee205152, 0xed9f12ebed7c7a83, 0xecf54bcaece0b006, 0xecc280f8ec9b7fd2, 0xec82afdfebc508ac, 0xeb9a3b7beb91b3b7, 0xeaedcf8feae41f71], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffee2371ffda0ac9, 0xff55c1d0feed00bf, 0xfdcf4197fdca1547, 0xfdc8b72dfdab16db, 0xfd863378fd85cdb1, 0xfd6af869fd1d1d94, 0xfcd8396bfcc07557, 0xfc9b36b8fc5c0fbc, 0xfc3dd8bcfc27e9dc, 0xfc0fe9eefbdd8910, 0xfb953396fb121c31, 0xfb0ac8e7fa954f21, 0xfa6c27d6fa5728d2, 0xf9bd08aef9b85711]]
def HTl8 : List ℕ := [fw [0xe1b67155e13b4f0a, 0xda8c79fbd6e7c244, 0xd58a479dd0e0b26e, 0xcd7569dfc8e4b39e, 0xc74b0093c1aa15dc, 0xbb73bc17babc8b3e, 0xb6aa2974b1761df7, 0xb063c2b2ad02e514, 0xab2b2ce8a78e7c9a, 0x9562ac768feb05ab, 0x8fa787858a158a86, 0x82b3902b80a7da16, 0x7a6e23da769e76fe, 0x743f5fd3705f6e8f, 0x66b06d04669c5368, 0x664c2f4e607d1f2d, 0x5e2f45b35bed7ac9, 0x55e523605263023c, 0x4eadaa2f48c85283, 0x481abe3d47c49712, 0x4612387345e5feda, 0x45b6de3343c89260, 0x40b94085400bac3f, 0x33904d5930efff65, 0x2dead549286b73a1, 0x26eb499f25916110, 0x1ddaed2e1d873638, 0x1c95850017f4c5d8, 0x168d3962123587c4, 0xc3ce78a0a2675c6, 0x9a9b977051cb326, 0x12a7a3200693d4c], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xf91b682fed9f12eb, 0xeae41f71ea0f1ff0, 0xe808e8b6e6414389]]
def NB : ℕ → ℕ
  | 3 => 1
  | 4 => 2
  | 5 => 19
  | 6 => 39
  | 7 => 19
  | 8 => 2
  | _ => 0
def HB : ℕ → ℕ
  | 3 => 0xe79d7fd
  | 4 => 0x852d8d80000be88a
  | 5 => fw [0xf3b5b2a8, 0xe86d0e14d7b6471c, 0xcbe3687bbc0930f2, 0xadda9732a17d1831, 0x9220655983294995, 0x74693b92674e4563, 0x586670b04e9671e8, 0x4012ef8d33da61a1, 0x2666cbc7195d3573, 0xccaa9010020e5e4]
  | 6 => fw [0xfd037e9a, 0xf61e3985ef30788e, 0xe8b29eaae20f8f5a, 0xdc9e82fed6b9e8a9, 0xd001c71cc9369730, 0xc1cfcae6bb05f98b, 0xb429bfe7adeda1ab, 0xa6e86ae39f6bd4b6, 0x9980432192ff7d25, 0x8b62eaf185c59ee1, 0x7f5f3f5677508a80, 0x720e41a96aa256b3, 0x64eebd4a5cf47009, 0x5692518e50704369, 0x49ae29bc42522bb0, 0x3be1bb71370b1b7f, 0x2fc0c2a128e6393d, 0x22d9ff781a4cdca9, 0x12f17e910c8f6622, 0x65661530011c612]
  | 7 => fw [0xf9b85711, 0xeae41f71e0d07a43, 0xd1adb150c2e1d363, 0xb429e977a7164bf3, 0x9977f4ee8c413d19, 0x8084c2fe71c6f1ea, 0x62cdeb3c54d137dd, 0x45b8e0fd36ceb528, 0x28569cad1ac619a8, 0xd2c71890014b0ce]
  | 8 => 0xe641438900693d4c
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
def PTl3 : List ℕ := [fw [0x29343003e3, 0x320067220001c313]]
def PTl4 : List ℕ := [fw [0x2d5315030b20202, 0x49215034e3310197, 0x332009132101aa32, 0x4027634000793520, 0x793240073350016, 0xc313010834300553, 0x5002de3420055304, 0x203202013532302, 0xca315029a351021a, 0x341018a35000f035, 0x1010232400b23120, 0x2ca3310264332018, 0xc314005d331011f3, 0x520016214009b343, 0x33354006931400, 0x5e332005a33200a8, 0xa02013b342021631, 0x4006a34201bf3130, 0x9e350019d331000, 0xb32100e833001a83, 0x4201a734300e0350, 0x11033100a8a0301, 0x86342010b3310006, 0x324008833101ae24, 0x15c34300162150, 0x440000067325014, 0x5343011432402cc2, 0x240248332010d343], fw [0x2, 0x933402a133200ab3, 0x510328351002c332, 0x85304001931400, 0x24351008f351005a, 0x3040088334004e35, 0x201f520100447310, 0x483140373332003, 0xe343000333101fd3, 0x14005233201b3214, 0x300350030730400, 0xa8b43022835202ab, 0x21302c7350003734, 0x3008e30402883210, 0xac3400249214004, 0x4b43026433104313, 0x410044a03005f350, 0xfe22401f922003, 0x3631401fd31302df, 0x35101f8214020320, 0x400ac303004c3320, 0xa1341004e34200c, 0x63130044a2401bb3, 0x3200583230045351]]
def PTl5 : List ℕ := [fw [0xd5324011d36202, 0x8034300f23500078, 0x1ff32500d334, 0x1027033202073250, 0x103332026a354013, 0x5323026736500253, 0x620912303025c730, 0x301012233102, 0x60334010335106ee, 0x2500233330025735, 0x4025631401d52040, 0x2503530669340024, 0xf3420904340024a3, 0x310046000003b302, 0xe3330024134100, 0x9030200092210237, 0x341023634301e632, 0x50008351002e0000, 0x4a9a040221313061, 0x230201a6205006b3, 0x32070f2040020000, 0x1e000043b70201, 0x1b323020d3230015, 0x341012a35, 0x2fd34100693230, 0x1163620005000000, 0x4000019636000613, 0x501f33520001000], fw [0x28a21200f500000, 0x51350013932300eb, 0x2f1361000f33, 0x200e700000123420, 0x2432102e7354002, 0x2351007863001e33, 0x63026c3620187314, 0x2db32402ac35002, 0xd5331063434002d4, 0x354016f362001633, 0x102d133202063610, 0x86335002b433002b, 0xe34302bd35302bc3, 0x4102bb32102b9342, 0xf561302b832502, 0x8360002e720013b, 0x3310015a04012e31, 0x502b2335082b2200, 0x2b1331004662304f, 0x923102af34300503, 0x5100ae340007f350, 0x2ad365026c31307, 0xc5740029d35401f8, 0x231029c341011131, 0x5012d36002923240, 0xcd3230291354012, 0x7351028c313028b3, 0x43011536001c4330], fw [0x1930201e630401, 0xd341035b7300094, 0x314001a302036c34, 0x2020631504603040, 0x33a23102c7b3104d, 0xcb53000330207403, 0x6008c92040099341, 0x34c343019031401, 0x3361011aa420016, 0x30504b430501c531, 0x2001532100813230, 0x78b3206ee23001b, 0xf360010f30400753, 0x3102ef3250127000, 0x24835000b823108, 0x5fb3003703210065, 0x351006d320032333, 0x5011530400ca3050, 0x31b3430135313021, 0x231001ab35200593, 0x4301947420030304, 0x310343083022103, 0xb31302073620038, 0x3310308331074920, 0x302fa73200843040, 0x30334201dd20500f, 0x23100eb74200e22, 0x310194710034a212], fw [0x1ba340053e20505, 0xa4332038936104d6, 0x33103e9354026c30, 0x2030235101702100, 0x3de324098933003c, 0xa73001d772101183, 0x103da33203d2354, 0x16c341022631203, 0xce32402523320008, 0x36103c8314010c32, 0x1056933103c23140, 0xba34001a720302c, 0xc330020632502c67, 0x100ff3400132212, 0x3b3341009b20407, 0x3b20301cb321032e, 0x315024f360031a23, 0x20194000000d2210, 0x8e34001b433203a, 0x1342009a312018d0, 0x3963340392321, 0x391354029a31303, 0x1c36001e13210065, 0x34302d8340038c34, 0x100c833103103600, 0x30e3120380352008, 0xc3040195331037e3, 0x4102b53250378331], fw [0xa9343014120401, 0x2321303fb36103fa, 0x360036b3320306b0, 0x3013034300233600, 0x34b340045d325044, 0xa330025c00000033, 0x42001ea0302fc361, 0x279332012a36000, 0x1b0308c52030414, 0x3120443323044235, 0x403cf36101023250, 0x43e315031f340017, 0x234202e536300832, 0x2101b123201f0321, 0x2c233201c536001, 0xad330015e3310425, 0x34302c435102c235, 0x1091920604233150, 0xb20302b536200f, 0x3332012e34104037, 0x3008633600851b51, 0x4d331035236100, 0xe131300a13040844, 0xb41013534300d632, 0x500a936204003120, 0x3ff32101ab36201a, 0x433103fe32501163, 0x14017c20603f8354], fw [0x4f334304f234109, 0x1920407ce3400020, 0x71004e936504e735, 0x2000923104df3410, 0x34d352032c313020, 0x6341025a30204713, 0x60049d35004b4340, 0x45f36200a135001, 0xf2305035e30500b2, 0x22104ad340040f20, 0x5018a20502faa030, 0x170216060422104a, 0x2730005d30404162, 0x13017e33201e2341, 0x4a8342014530202, 0xf8315014f330034f, 0x3300344304042a20, 0x400d2302002e7400, 0x4292140495332018, 0xd701039933201a93, 0x430491351028e743, 0x31f305022734000, 0x8a32102383210498, 0x203040220302ce31, 0x4048533202c93150, 0x14f3500692360047, 0xf3240383362040b3, 0x60001c3300474325], fw [0x54c74005c930303, 0x1f36003db36203f0, 0xa040553331021434, 0x3028833000423610, 0x20c3210487335045, 0x12250046a02004c2, 0x500540341028db50, 0x1f4332052771302, 0x892210534323009f, 0x2060533365000f36, 0x1014c31200e43030, 0x52e3410492360052, 0x9343000f31502a32, 0x21039b3040012362, 0x34a203036934006, 0x76203025934301e3, 0x3350171331036820, 0x303f633001a13610, 0x359341051133202c, 0x436101dd33202c23, 0x6101c5330050a313, 0x6134003cf35103, 0xaa3610127b41026f, 0x20102ba214040c36, 0x10340a0204fb3210, 0x1cd33101cc32100a, 0x9312024e23202e83, 0x3001d336203e0321], fw [0x53f33005ae32102, 0xb633200bb33100c3, 0x2140318354004672, 0x404a9a0500273020, 0x91330047b362022, 0x6302054cb0205c83, 0x31002532505c5314, 0x5bf3420015b2104, 0x5632105b63130372, 0x36003e2332009534, 0x1054320400b73210, 0x22313022c360028, 0xe72402d2332032c3, 0x3005923240158304, 0x2faa02023d23205, 0x2d30500d531406cc, 0x205048d361001eb4, 0x1006423205823250, 0x220302057a33201a, 0x133203bf31303863, 0x30013b34002ac321, 0x64215029330405, 0x6c35403213600087, 0x321053831202a834, 0x10248360002a3120, 0x44f304055f31300e, 0x7b40043136108362, 0x3011aa31003b340], fw [0x439314029732108, 0x56204047135000dd, 0x3030325343000336, 0x2006133001c72300, 0x488204000922404d, 0x735201ed362030e3, 0x300a13600267343, 0x25d34001dc33104, 0x8936002513210121, 0x3600633343036a33, 0x2034d33103123410, 0x30236101a722101e, 0xa36004f133102012, 0x1601063600078b53, 0x29f32105cb36003, 0x573430106305001f, 0x3040194752032730, 0x502df32100123020, 0xf5730066332303d, 0x93130417b4006093, 0x54038934102c7a41, 0x6e8341030234105, 0xf733104d13610297, 0x360000b20204d132, 0x103db324045e3510, 0x2b53420919205043, 0x93240046b5202083, 0x3102b8331047b312], fw [0x6ef352015d33105, 0x6530504213410588, 0x361007232100af22, 0x402b6304005e3400, 0x87e34100a522103e, 0x8314061a32404e53, 0x40045920401a9362, 0xf30104a135105, 0x1534000f73040194, 0x732059c340004936, 0x1a932503813150, 0x382312058f330070, 0xd25207de71004023, 0x4001e7020058332, 0x6af341067634102, 0xb5302029a3040383, 0x32504ec203044934, 0x40221204882050, 0x2ca21404a6330001, 0x134001ad312068b3, 0x4302ca213000b221, 0x5ec22102b733104, 0x5222100f571004d1, 0x315035532106cc25, 0x1039833203f63400, 0x3933320399331002, 0x335001c530506633, 0x52062d212001a352], fw [0x8c9205007435207, 0x3c32104b1354060c, 0x3520450203000932, 0x1056e350039d3210, 0x9b2050429216046, 0xd305037724001ab3, 0x2400f1221000f341, 0x42c36104dc73000, 0xef34002062210715, 0x341010e2250193b5, 0x3073e32401b33120, 0x70d33100ef30504e, 0x5350061433100de3, 0x3103d2360045e332, 0x660260010232400, 0x361023e2500300, 0x30400d1312040936, 0x102cc30400f12040, 0x37621305b8360029, 0x20606b630405b83, 0x5003db332044b341, 0x26f202071134101, 0x3b36002252320068, 0x30504882030046a0, 0x4039d36004343430, 0x4ef341004c221030, 0x6b21042f32100a63, 0x4303c6321032d702], fw [0x4ee36104d734204, 0x36321002234107f4, 0x34206d1351007a31, 0x207ed33200003510, 0x2323400206310018, 0xe31202ee362027c2, 0x2304cb361020e314, 0x725324015331200, 0xdd353026c31204b2, 0x321051c34305fa22, 0x4ac31203d73500, 0x2a63400459203069, 0x203072422001652, 0x400a6312025cb23, 0x314740015931203, 0xf731204cb3410043, 0x204048d31503f032, 0x1011131604f13410, 0x158360054c751058, 0x7350001572100292, 0x2102fd33101f1b03, 0x98934005e720209, 0x80305053e20603b9, 0x34100f575004a9a0, 0x30087330000d2430, 0x146331039720301a, 0xe314027c21402853, 0x63045d313061a352], fw [0x5a734100ef36000, 0x46a0106d5315039a, 0x321008e330027b24, 0xa82350005b210, 0x2c7b21001931202c, 0x43140344360013c3, 0x4101033410438221, 0x14d352039931503, 0x4d362025f205025c, 0x7520165203027f33, 0x50132106fc3600, 0x34d3240463304008, 0x3205018433105333, 0x1300f57150044b43, 0x83a34102aab3103, 0x4435006a83050234, 0x203054cb14080d33, 0x1002eb4202073200, 0x53e221008436004f, 0x820507c032401e92, 0x140502342077e220, 0x1dc361079721300, 0x2a31404ed3050015, 0xb540141205011434, 0xf430100b22300, 0x66d31400e5304000, 0x1b1300b42320127a, 0x24054e20400a6215], fw [0x2b231201ea35000, 0x8301029136000f5, 0xb5307a6314034931, 0x3081522103e52050, 0x737330004b34300c, 0x42230818210002ea, 0x5201543010371204, 0x19e213043a33200, 0xb036203b93610040, 0x3210513321011a72, 0x10300305044a3500, 0x62f341027c324028, 0xdb12050232306173, 0x54044f360019c202, 0x83203033a22104, 0x52203017021507be, 0x31404e5360047134, 0x616230004d3140, 0x22c3500201215057, 0xe342097420200ca3, 0x601c5304050d202, 0x314750019635003, 0x93361032e36100db, 0x33105c4332020631, 0x3031834106513610, 0x7b6221040f203072, 0x5352012775102b63, 0x5019a2200850332], fw [0xc341000a35400, 0x7353079430407d1, 0x3510306a51022221, 0x2066020400e03410, 0x3f07210911341010, 0x6331056e34002f83, 0x41026c35205b8340, 0x1232500cd34302, 0xef340013c32104eb, 0x34000d7304028ea1, 0x5015830500c63430, 0xc0221000e321014, 0x2b5307af340053e2, 0x401bf305041b313, 0x14f34007cc35100, 0xf736000d13020193, 0xb4100a7221024235, 0x108e02210127b430, 0x18d6250001614028, 0xa20306cc206011ab, 0x320078a520538340, 0x831321035f21304, 0x3b13064832104e2, 0x230032422103d430, 0x403d7360048b3400, 0x503320415360060, 0x5350055433200953, 0x1207523300613340], fw [0x8e343007872000, 0x46703001a324008a, 0x3540088314003834, 0x103c3303003f3120, 0x57100076331035, 0x1340054e20300033, 0x250004b030523340, 0x147321032830400, 0x6b342034b330006a, 0x32100a830102ea35, 0x44f350005f3430, 0x5a3540058354004, 0x4730005532400533, 0x600032314004e354, 0x1d7b30008734000, 0x36302004532407c5, 0x723002e721003d35, 0x4003c31300373410, 0x383610602321003, 0x5313003433200313, 0x4104c8b03002f354, 0x2d321005a30100, 0x2b32100263130015, 0x743001f354038131, 0x404b4360001d3340, 0x18343068a361000, 0x4732001731300143, 0x45005d3410010343], fw [0x1f5341090b31600, 0x2e623022732100af, 0x2140600323010b32, 0x1008920400f73050, 0xca3040104325028, 0xeb52013b341007d2, 0x13013b305044e204, 0x102354010135400, 0xd136000fd35100fc, 0x31400f834300ed35, 0x2056736000e93240, 0x82e31200e435400e, 0x135400b132100de3, 0x6500743620043201, 0xd9321067f20300, 0xd63430016361002c, 0x32100ce321033d35, 0xcc34304b63040, 0xc9332005130300c, 0x534301c5313008d3, 0x100be3240351350, 0xb936500b531300, 0xad354028ea0200a2, 0x34106ed21400fd31, 0x3035136000533400, 0x5d92200023304009, 0x6353001836205013, 0x600894350008f342], fw [0x183324018235400, 0x92230025312000e, 0x3200061360017335, 0x1017232500743140, 0x6f02120061320016, 0xa354028d72001693, 0x2401663130173331, 0x1b21010036101, 0x5935301563230790, 0x3600151341014273, 0x78624014e3210, 0x6cc204014c353010, 0x2323040f2060020b, 0x5100f57200118332, 0x144313014335400, 0x47304048820600dd, 0x3630138304039834, 0x10137343004d3230, 0x4f82030873730008, 0x43500134314009e3, 0x1403933410127730, 0x17533100f331506, 0xfd321012d3140129, 0x3120715203011a72, 0x12634100323320, 0x1bf3040431341012, 0x321011f34301283, 0x14011e342011d343], fw [0x10834203b5225023, 0xa3210193710017c2, 0x4066736201e5325, 0x6830401de32501, 0xdb35400e43130807, 0x360040f204002230, 0x1018d720021c2610, 0x2a324010831501c, 0xd352019633101ca3, 0x1401c93510648360, 0x1c3324011b31401, 0x4d36201bd3230006, 0x213004930401f434, 0x107c773006483040, 0x1b835401b635401b, 0x331404a034001b23, 0x540025302080c305, 0xff350016a33600, 0x9f22101a33540194, 0x7300863340019a21, 0x75923001923310, 0x414340018c341018, 0x9353002534301883, 0x4100f5b0408c9206]]
def PTl6 : List ℕ := [fw [0x116732014470500, 0xa437102c32030070, 0x221004233001c5b4, 0x2009476001e92050, 0x4433500232330002, 0xcb400463e1001173, 0x540025703040d304, 0x1a7204013125001, 0x9733000713030246, 0x3700115325011432, 0x300d5a4100f13510, 0x2fa20301bdb5301c, 0x634000d5a5100e9b, 0x5402182030110343, 0x241a0200b2b3002, 0x1340006621203cc, 0x203010b324010a31, 0x40032313041a2030, 0x37eb0500e3305040, 0xd306001834301053, 0x52004d214002e332, 0x27e750004960301, 0x3354004e34002e0, 0xb62028e360010234, 0x1010135402993600, 0x10034200ff313004, 0x822100fd32500fc3, 0x15010430400fb325], fw [0x1a4205003471201, 0xe0b2300360000197, 0x331012d334001420, 0x2012b34300340000, 0x1e92030056304018, 0x533200b21020110b, 0x4300fd316002c721, 0xb433200d5b4002, 0x4c34001283510448, 0x371002c000012734, 0x300f5221002a0000, 0x1217320106b54012, 0x535402fd34000257, 0x4300792210042730, 0x25000002300002, 0x9f70300ffb130105, 0x3510312760007322, 0x1005331401203430, 0x104704019a313038, 0xa350043921200367, 0x21049260400ed371, 0x5f70301e220401, 0x1f35203d5f02031f, 0x330011e3250190a0, 0x10037650038b3400, 0x4831400bd325011, 0xc3410079321017f3, 0x310034650011a341], fw [0x2a400021e30400, 0x31002c2350014f, 0x312032a340017137, 0x14473102083040, 0x2a5050302703014, 0xd325004f20400793, 0x3100b2e1200bd331, 0x14b31401f934003, 0x12b6002a120400b2, 0x10100e6221013b74, 0x30145354002af120, 0x142365002af51014, 0x332002af4300b97, 0x3100f02040090230, 0x3d5f50013c35100, 0x733150037b0200ba, 0x321044c730011cb4, 0x1013833501113250, 0x32d3600137315042, 0xfb03004200003d23, 0x4003c3210066342, 0x6f314019b22102, 0x7e704008a703010b, 0x31502be331012170, 0x6047234000c76140, 0x1323410035304022, 0xb60300b2f5200bfb, 0x50015c2600037713], fw [0x8a605010736100, 0xe9734041a2070015, 0x331007c000001433, 0x201ae37000c7a500, 0xc5713040a203027, 0xeb21016c35401311, 0x2af31016a343, 0x42a50019133203, 0xbb30601637320168, 0x332007800000bd36, 0x20166354027e3300, 0x1a321045f20501b, 0x16150078a2000487, 0x301b5b61044f704, 0x6d721005137001, 0x65354000e3320064, 0x7100042a30006d00, 0x15f354029b3500, 0x98313015e352006, 0x4000015d35400f62, 0x3005ba600180204, 0x5f74300f320303, 0x7f3700016302021e, 0x312008aa60037c37, 0x12bb4300003420, 0x37f30502aca01015, 0x63540155315037c3, 0x50154341002af02], fw [0x18d354009970601, 0x65372018b315040a, 0x6030099606018932, 0x400b8350047a3300, 0x11f313043820300f, 0x522000d4313027eb, 0x600168b320106734, 0x278721044fb0502, 0x2f23002aa340002a, 0x5020037a52032e34, 0x1ed34101833430, 0x48e350018235400d, 0x42210180324002f3, 0x310004231030c305, 0x32d34001df30501, 0x83a120002221017d, 0x32500db330002832, 0x1046e730017c3130, 0x1f633202c9212036, 0xe730014b205002b3, 0x12044f760002ae43, 0x331205007aa5100, 0xed3410028330000f, 0x2020134204016e30, 0x6017436501733310, 0x486230304b6103d, 0xc37001bdb0401eb3, 0x3201ea3310172335], fw [0x2ba34000e3b0500, 0x122300487060108, 0x36200bf000001922, 0x102b734000b97410, 0x124370004a60301a, 0x534300e9b41027f2, 0x26005c31301a4365, 0x183b4300b900000, 0xe1313038c7300104, 0xb210021343027434, 0x2d234001a23140, 0x21923000e1b50019, 0xf3350193b3000573, 0x2100403410056331, 0x19673200dbb3001, 0x723700131623019c, 0x341019b35401b237, 0x196a6000bc3030, 0xec303019831302b, 0x1b30002373400cc3, 0x43011c7310009221, 0x12b615043422000, 0x4b34102dd3700195, 0x3420193b60000520, 0x30110b60011a3400, 0x192312019134301b, 0x726001ea31201903, 0x140121704018e343], fw [0xc7a60004aa2102, 0x4d22000403010100, 0x203045f20400db00, 0x33120700823430, 0x46207008133200f, 0xd35100ee22004062, 0x402373430171340, 0x577210104b0400, 0xc7a6101c631401bd, 0x731007d343027eb5, 0x3004ab40007ab510, 0x487050198b13022, 0xd321035a27002a0b, 0x6001c0354021b243, 0x3c34201bf34200, 0xa034000763240035, 0x3300075314007335, 0x4018537101ac7120, 0x1e06240190b1401b, 0x634301b5343026e2, 0x3001b4360027eb50, 0x2ae5100e4a6001, 0xb1343009f207008a, 0x60400e3100029937, 0x12b71301ae3430, 0x66341046633001a, 0xb3210290b0303433, 0x1200c1721003e731], fw [0x1e8325032a35002, 0x7f221017e70401e6, 0x32301ed305006130, 0x101e073100fe0000, 0x1e5321012430600e, 0x37030491370001d3, 0x60017e35001c5710, 0x17433101e236500, 0xa1331015b10101e1, 0x343017ea30009c31, 0x4007c721020d3320, 0x25ba1403dc306007, 0xa61301db35401b6b, 0x4301b5b4301b1b43, 0xdba5202c236000, 0xe3705007c7610323, 0x20600e975400dd73, 0x64731046e3300, 0x1b434000e1b6000e, 0x9000010733201153, 0x14008ab600174304, 0x10b34100e400003, 0x15306002ae5403d5, 0xe30041a20600e972, 0x40119350002a5030, 0x15b10201e0a60009, 0x632102a1205017d3, 0x4008532101cd341], fw [0x118703004a70301, 0xfe343015b1040102, 0x220007a603022726, 0x19661200803400, 0x40e3120299350046, 0xe100010222102d12, 0x1201fb3650101360, 0x22626002bcb4200, 0x2a40200c760401f8, 0x342017a30401ca32, 0x6003321300486030, 0x4960501f4343008, 0x9243049734000e4b, 0x4004153400079225, 0x2b8b4301c120401, 0xd72303d5e5001f2, 0x324007aa21003eb2, 0x1004d210034c3420, 0x2b8730001c302010, 0x6754012432100af3, 0x5401ef324017d313, 0x1ee35401ed35102, 0x36203010600000fb, 0x34002b1b23008572, 0x1004860501eb3650, 0x1ea3650104000009, 0x634200fe74302fa2, 0x401e93410067320], fw [0x47c20301ac61301, 0x71360022036500e1, 0x704001630301e831, 0x6020f33002e0b530, 0x121605015d33000b, 0xfb20021b34501093, 0x302183310018372, 0xbf100041a20400, 0xa4316021274300e3, 0x704032a36000a335, 0x422100883720, 0x2133540002201008, 0xd223029b34001853, 0x4100693400223304, 0x49704020f31300, 0x7a100020b3430057, 0xb610281332019e36, 0x5c34000983260, 0x41a205020831401d, 0x6203020734202063, 0x4300b2e300224326, 0x45243013165001, 0xff732011d743011c, 0x741009f203020335, 0x400c5a51011d0000, 0x2013050201335003, 0xb220011873100ed3, 0x5001b570300b2502], fw [0x224352033120300, 0xcc37201b67230246, 0x360023d36500f134, 0x1028d30601ec3700, 0x106a03023b325025, 0xe212024520404183, 0x70037533000c5b21, 0x67350023832503, 0xb737003d5e400236, 0x324023533200f031, 0x4020bb4302333410, 0x1092030231354013, 0x1a52002af50022f3, 0x1500c43400015212, 0x22d34101c034000, 0x9b37001b171302b1, 0x70401e0a50019a31, 0x20209230002ae420, 0xe0331046eb6002b, 0x173000a4315045c3, 0x6002642300049703, 0xdb730018336001, 0xe022100b97340385, 0xa14005bb32002af1, 0x15123000da3310, 0x1a3020224353015, 0xe3140223335012b7, 0x4302223140388a04], fw [0x16a220016875100, 0x79220025d35401ff, 0x60400e3321016873, 0x2002373002a0b400, 0x235b32037f340018, 0x9313016800000e83, 0x50043a3520101350, 0x25ba13025934203, 0x7c34001053410258, 0x342005ba41025733, 0x201ffa200025b500, 0xe9735025436501d, 0xb3720253354002a4, 0x50251343010f343, 0xb2e54024473201, 0xae30500b250300cd, 0x340024c324049260, 0x20052a5001c57210, 0x1e0621027d340008, 0x8343008a70402042, 0x2102892210248324, 0xdd73101ea37000, 0x4aa60009521200db, 0x723024532400e370, 0x6002a10102123600, 0x2bc321024034302b, 0xa34300c770301bd7, 0x3000fc3410196b61], fw [0x2ab260012bb2101, 0xa720500b2402005b, 0xa30027f31501cc37, 0x27d331027b3410, 0xba243010737100b, 0x210001aca4000b62, 0x2100496040122341, 0x275325027432501, 0x31221004aa4001e4, 0x73101cd340010730, 0x202e060500ef3160, 0x2703420106735026, 0xf341032937201d53, 0x30121612015a304, 0x1bda5000e4b3001, 0x47340078a4102ce, 0x34002e9343016f20, 0x4023937002e53320, 0x196b03005f704014, 0x422100fe72401b67, 0x510269351037b212, 0xe36050212a6201, 0x4930402643650056, 0x330025f72100ef31, 0x700d720301073410, 0x1bd35003b1350025, 0xa7320443340017eb, 0x4026235401da204], fw [0xa1372020b72301, 0x53343023b3160152, 0x332015c22100ea21, 0x300be230008a1000, 0x2a1324000a302009, 0x5342029e32401446, 0x210070321034e702, 0x212721009233002, 0xdfa2103bb340029b, 0x3540167221004260, 0x401e0b6201e06030, 0xd5b6101ea304029, 0x53430057b41027f2, 0x300293343002ae12, 0x29132402e060600, 0x9537203ca2030290, 0x314007a101028e35, 0x4040035001dc3600, 0x262200121606011, 0xc734028c323037eb, 0x4013ba30028b324, 0xd0330028934302, 0x7e731042720300e1, 0x6020131b52010e32, 0x1008a70502f83410, 0xcb32001ffb3001b, 0x8204026c34000c71, 0x2823430106321], fw [0x131a4001c220302, 0x3234002c33140246, 0x34001ea31402c232, 0x5003321002be3650, 0x131a42014535002b, 0xd324009f20601aca, 0x51013a204035b332, 0x1bb240002ae5002, 0x7430600b2f5102b1, 0x73102b635402b334, 0x44cb5101b67430, 0x290b14007022501b, 0x17430032301006e2, 0x3000620500e4a30, 0x2ef703033b35000, 0xb2e4201b10000336, 0xa01013335002b036, 0x5027e76000793410, 0x3f3600129b2101b, 0xdb30027eb04030c3, 0x7003312060212340, 0xb2f0101b570402, 0x4b33003cd205044c, 0xb210064b5102a835, 0x4012b714022c3400, 0x52a200131621000, 0x321029f7430193a, 0x5202663120491306], fw [0x420203038a37000, 0x52b5002b8b0202eb, 0x31300dba4101a720, 0x7039520200e4a500, 0x1d520302db341029, 0x120402da343029a2, 0x120241734013b360, 0x16e305016534201, 0xbd360007c7510144, 0x10000b2405037eb0, 0x102d735200e16040, 0x3dc350004970500d, 0x340004270402633, 0x61003e73000b2e02, 0x2d135203fb36000, 0xbf70300cb340023b, 0x332031321202cf34, 0x20387b23017e6040, 0x273020209221023, 0x935002c674303b5a, 0x301f53120196603, 0x212750048bb0300, 0x842210091b210101, 0x37002cb34102ca33, 0x502fa20602c93250, 0x16c30401e8351029, 0xf304047b73002c77, 0x401ffb2002c5354], fw [0x2cc371047230601, 0x7e360002a50400e1, 0x2300301354030032, 0x50048b6202543720, 0x162370013024301d, 0xc37002fe34301e33, 0x30002372002f5743, 0x3c1304025f10101, 0xc7330019e34302fc, 0x354009c30402fa31, 0x4004872502f83510, 0x1acb50005fb21012, 0x16040472370023b3, 0x7102cbb410052b10, 0x2f3332021e30502, 0xf232400012430131, 0xa60019373002f131, 0x402bf305017e3300, 0x2ee3340037a62045, 0xb60301e474100393, 0x32049130502ec353, 0x1bd100006f30102, 0xe0731020bb1300e4, 0xa410052a60020232, 0x102df732013e3050, 0x25f10302e6353001, 0x531202e4341005bb, 0x42002af30006d702], fw [0x3fb370009970202, 0x4930200ddb21031b, 0x743002a4010241b4, 0x1031ef04034e6020, 0x10c340025f104003, 0xa37000d5b41015a3, 0x60212a30018f204, 0x1bb324018020301, 0xa4206009c214029f, 0x360002ae32001122, 0x100bfb60019e3400, 0x20b743031634300b, 0x8340047a35001113, 0x7203153520451350, 0x314351037f34303, 0x3a306030c3400098, 0x30103fb340049270, 0x301acb51013b3210, 0xb2e5000fd341010, 0xda04025d37000487, 0x14030f3650042100, 0xc7603005bb5000, 0x69321015934202e4, 0xb41003c22101e060, 0x4004e35001ffa600, 0x193a30003a350004, 0x2b3003a7b40000c2, 0x2600ed3510212b50], fw [0x94750023b31501, 0xbb340033b34003a6, 0x34301af206004d23, 0x2002224301a42070, 0xb2e510037102008, 0xa603033e34301d73, 0x402bf37002ee202, 0x1a8332008f34201, 0x46204025a60601b6, 0x72402b5b6001e030, 0x30097304008b3300, 0xd7221022b750016, 0x23210037b5203363, 0x140335343035a204, 0x13c22101d931301, 0x31a5000693300284, 0x30502fb20503a770, 0x20212100002ae410, 0x2fa20500ad31302b, 0x321012160202e86, 0x40094b0402e9221, 0x19e37001ac61203, 0x2c354010924000e4, 0xa4001d92120193a4, 0x27e10003293350, 0x32b3130018362032, 0x734201c632100213, 0x210492a600048a21], fw [0xc7b50005133100, 0x2a103022b7210401, 0x3400074221027eb3, 0x29f1000057b510, 0x20430402d2321032, 0xd350035a23002cb7, 0x310336b14025a100, 0x441b04027632103, 0x2fa60031ef5402f0, 0x2040131102001d37, 0x35135400f13710, 0x25500001bd604022, 0xd34002a0a40031ef, 0x4301022300091713, 0xa3340021021202, 0x4175400233400086, 0x3320048604029fb2, 0x1027231303493250, 0x48e340004922102c, 0x32040342732002a4, 0x40023740046eb50, 0x5133003e830501, 0xcc3040010342017e, 0x7500037b4201aca4, 0x1027e35002417240, 0x9960501ea306023, 0x6204000f203013e3, 0x600255b140343365], fw [0x350203031ef0202, 0x2722100d33210309, 0x203046eb4002c660, 0x403ff60301db3250, 0x47a3040052a30003, 0xf3210378307005bb, 0x40033fa1300c5a61, 0x23b4002e473103, 0x3fa53032d3700237, 0x2210090221009e26, 0x75221007a2040, 0xcb3310338a02006, 0x4b21035a205036b3, 0x5403d934302e8760, 0x105371003934203, 0x6832402aa3600299, 0x34001e473401db32, 0x6030673002dc3300, 0x2ba36000c321201f, 0x630501c0370028e3, 0x30004f20300b2e01, 0x1da332025a70300, 0x1430202b736000b2, 0xf3100b5330012433, 0x1036336501243400, 0x2cc341009473002b, 0x6370007924303603, 0x65022b6230053332], fw [0x31ef53039432503, 0x22b030036b020188, 0x730000d20300a431, 0x401c032103933240, 0xe3b210036731002, 0xae10002ae53031e1, 0x3012520600b2e32, 0x9c205010e20400, 0x78a2100302060306, 0x7310340303013332, 0x1020b724025a6120, 0x2023700353226009, 0x53620492a5000cc3, 0x5200ee3130092360, 0x3f4230022bb2101, 0x22371027c60301eb, 0x316038c74001e620, 0x3007a22101193400, 0xb25040212b6002d, 0x9a03048e33003823, 0x3402253300381354, 0x1be221049270401, 0x65352037e3540329, 0x3260100204013bb3, 0x2ae400193b400, 0x2af410379332004, 0x860600b2f30030f2, 0x14011da02009f205], fw [0x491304003471301, 0x6b2103b334200f4, 0x33000c5b51006822, 0x1017ea6003643040, 0x3d2330008b34000e, 0x163003ae35400663, 0x12002ae310492603, 0x7aa04031ee2300, 0x6524302b934003a9, 0x36502f5606039f21, 0x2039f720044fb040, 0x1373400377205004, 0xb362031e102009c2, 0x21024f31402e8704, 0x37b62015133001, 0xf937001a0205002a, 0xe30012110002ac74, 0x3027c10003406120, 0x144a21022134201b, 0x1740000830103fb3, 0x50364212037eb54, 0x193a41014a20401, 0xc5720019a30401fe, 0x221036f326015e30, 0x4039b35401aca500, 0x319734010db51005, 0x27040125221003a3, 0x6001107030057b21], fw [0x228230016f21403, 0xd032303c9b610352, 0x305031e50203a7b1, 0x2026334103027020, 0xb221022a37003c, 0xd34102b7370046eb, 0x30044173002b5703, 0x338702033230403, 0xc91010144b510451, 0x3400101340023b34, 0x10300314011db620, 0x3c7343015bb3001e, 0xc33103763400085b, 0x21014f340031e104, 0xb240402cb74101, 0x55204013735000c5, 0xb410241735011d72, 0x5009c204019a3050, 0x8030201ffa30023, 0xc34102c7743010e3, 0x400ce703016e304, 0x2030103b472000, 0x2af3203bc3430042, 0xa6000c5101047c20, 0x4033673401b83040, 0x3b832500fa340027, 0xe73002c6a60033f6, 0x3403d5f40031b360], fw [0x22b70303c9b4100, 0x6b2210099704013e, 0x370020c350032a37, 0x20532103ed3420, 0xb9721002af5302f, 0x56030084205013b7, 0x21031bb300263371, 0x3e8315001631203, 0x40b610052b2001df, 0x3700276340033672, 0x101e9207013b7600, 0x1ac100001a343005, 0x370039fa5100473, 0x100bfb4000b2f40, 0x3bb37000ef31502, 0x7e32103bc340013d, 0x33203d8730000620, 0x402e4741033d3700, 0x19610000b210301b, 0x676100af20400f52, 0x4301223020137312, 0xa332000d5b5101, 0x90b61034933202cf, 0x303006f30400f820, 0x701ac10102a83300, 0x2af400241a31013, 0x3130057713022c3, 0x70015c22302ba370], fw [0x3d5f5402dc34003, 0x10221004b33102a4, 0x61200b2e53002620, 0x3004ab50005c3300, 0x3d5f42014460402d, 0xc350008035003d51, 0x319754002ab31, 0x13bb600042b6000, 0x4862103e9203009f, 0x204002ae5201a020, 0x402e0100027e7210, 0xa23010111362021, 0x203004522601873, 0x300702430052b30, 0x13e3400023b6302, 0xaa32103e7230010b, 0x36100ceb50004033, 0x20036b61006e2210, 0x76304000d204026, 0x6306024f20403fa3, 0x5301bd7500276370, 0x1d5240025e20302, 0xb1b6000fd37100c7, 0x70402a0b50012230, 0x100b2e4101243300, 0x2a4b510075204001, 0xf202000034001022, 0x2503493610159313], fw [0x82120057b4201, 0xa31203f6a420009, 0x3310052b53026a23, 0x2041fb3102a4a410, 0x3f6a520007332003, 0x7b40011b20500043, 0x41003c3720019303, 0x122001ac60300, 0x3762300996030033, 0x32000b2e31003537, 0x1a720603943320, 0x353220004ab42004, 0x2b500049b510048b, 0x140061332039e613, 0x9321042fb0402, 0x8c2130245205024f, 0x3040162340015a30, 0x50129b5101793020, 0x41a314029f30502d, 0xfa6002a535200a92, 0x1200481000492b50, 0x11cb5102a834000, 0xbf6030042b1300c0, 0x303025575100b240, 0x39fa6100496060, 0x7a606003eb53012, 0x20302d730502452, 0x3027b22100cf340], fw [0x350212009332102, 0xb237002dfa500134, 0x2050121705007ab0, 0x10456354042b3400, 0x14233203b410000b, 0x5340005b1000428b, 0x50007a604005bb51, 0x8e22600e170203, 0x8930500ed36100e1, 0xa5002bf30602b133, 0x12435002cb7340, 0x39b37003bb350002, 0xa501034931501763, 0x3200173310064b53, 0x110704014b22501, 0x4922103892150144, 0x60302e8330017e73, 0xb2f3200ab2100, 0x22bb50013bb5002d, 0x7304037f36000223, 0x40212760037c360, 0x340604033536001, 0xb672103d5f30002a, 0x403007331403d831, 0x4017031203b41030, 0x5bb430059b42017, 0xeb6000bb21302e4a, 0x610129b4102a0100], fw [0x99b43003a34002, 0x7430503d5e120492, 0xb600131a21038773, 0x169306029a2030, 0x12334101bd76003d, 0x510100b2f5304382, 0x403fd270019e330, 0x33860502a070303, 0xb410500fb37002d4, 0x3400094b52016f20, 0x5030d34002463050, 0x8202003c341003, 0xb34102a120301b17, 0x3003b1370008ab14, 0x35d21203b136000, 0x85b42041fb51004a, 0x100044e203023934, 0x1a1a6203f73250, 0x2e473403d5f52021, 0x7203042630400647, 0x3000f2205002b331, 0x49706003832103, 0xd5e02016935000b2, 0xf41017e760032f61, 0x2044f73000d57130, 0x3d51020306a6102a, 0x4a50011da05007cb, 0x5200fa30502bf304], fw [0x2ae221007035102, 0x2020300b9b63039c, 0x340001533002d233, 0x3b835100c43300, 0x30e204031f340014, 0x72210340a6000b2e, 0x5200ed3010319735, 0x18720300c5b4203, 0xd5104022833003d8, 0x35101ffb50009032, 0x4015b103030e2030, 0x77302038a36000e, 0x372100ee24300b2f, 0x2004871300acb42, 0x13a206013634000, 0x5b221031bb4002fa, 0x207016f22101e010, 0x1031302a22300, 0x4543050099703007, 0x530400e7210010f2, 0x30032e34103f6623, 0x2fd3700049a2100, 0xba226014b22103e4, 0x33201bd304019310, 0x4a22101693400, 0x6b22001ffa5003d, 0x873102a410001752, 0x2601b5b62005ba50], fw [0x16354001332501, 0xa0203014230100a4, 0x3320375340001233, 0x2001135400103410, 0x45313032b350003, 0xb2300346341011b2, 0x4032c30602d9321, 0x5ba4003f736200, 0x5ba21000f33100bd, 0x3720131b50000922, 0x3019a37000822210, 0x37e760002b330039, 0x93600106721000d3, 0x4200052020171350, 0xc354000b34101, 0xe4b03000a314007c, 0xb140008354007e32, 0x1000734200063420, 0x531302c2340014, 0x4605009472000033, 0x5401333300103232, 0x1dc305007622101, 0x4b0300023410001, 0x3510173321021274, 0xbfb42046ca010, 0x1cc305005bb61022, 0x7223022bb6001923, 0x4003d55010394315], fw [0x113331034934100, 0x38343020234000e9, 0x7250035314028434, 0x5b332002a7100, 0xd834201ea305004, 0xf205003235404443, 0x4100313420030354, 0x2f314002f33000, 0x6db40002e354002d, 0x35200fb360002c32, 0x1008e23001913410, 0x25937101a5340002, 0x9354022021200283, 0x1300273230026315, 0x346371002534302, 0xa8350002436501ed, 0x304043d73400e9b2, 0x30492a0200223540, 0x2136500fa321002, 0x354001f343025b7, 0x30407372001e332, 0x8720302c660302, 0xce360001d3650232, 0x350032c30500ddb2, 0x3001c33402123300, 0xdbb4203d5640001, 0xb354001a33103b57, 0x5400193410018331], fw [0x49100002cb2100, 0x3930101e92040185, 0x3610056314005535, 0x4005435200533650, 0x4a7230051365005, 0x354004971300487, 0x430025b430144726, 0x4f34201bda6100, 0x4e351038f313004d, 0x354004c354001d35, 0x35a20600183250, 0x1de2250080312004, 0xb315036033104531, 0x104982200064a61, 0x11e332000620300, 0x4734201153040354, 0x3060037a4202e060, 0x300213270212b300, 0x463540045351018, 0xf20600443240104b, 0x13037f3210239330, 0x3f6650034a32500, 0xc8321014c2300403, 0x3130043331004b33, 0x183a1501422040, 0x413540304721003, 0xf334003d354003b3, 0x51003a3250001225], fw [0x72315014522600, 0xc310046d72101ad, 0x3120071313003237, 0x2010a302006f3520, 0x284370018b340002, 0xaf42044f304006d3, 0x21006c343006b365, 0x6a315006932400, 0x6833402ce35002ff, 0x203006734301f631, 0x5006533502b03040, 0x2622102ba323021, 0x120600e360300ef3, 0x3201bdb600186221, 0x49220202b731204, 0x59370005b7320037, 0xb120061324006034, 0x3005f343005e3140, 0x14470601df340013, 0x22601ab340005d3, 0x23027e36000d0343, 0x1a2221008234200, 0xcc3260034b120056, 0x350005c334005273, 0x201eb31501e0b030, 0x235b400284360027, 0xe304031ee0200ca3, 0x21005a341037eb03], fw [0x6db2100ac72000, 0x8a74301e92060394, 0x34100ed332004030, 0x20144b530057a510, 0x322a41015a307023, 0xc332008e35103652, 0x3004d2150014203, 0x8d31300f933100, 0x8c3430391306008b, 0x342005fb43027437, 0x8931300183020, 0x2aa3700088365008, 0x7315006b30100863, 0x3100f63320255721, 0x1de221004b37204, 0x6c10400dbb610084, 0x343008630102aa30, 0x50083325024e3040, 0x18b305008035103d, 0x550000cd35001887, 0x21046b362007a713, 0x183760007e33101, 0xba23001e0a510169, 0x370011da01007b33, 0x20088312038b3500, 0xdba62003ea61021, 0xf23001f935000773, 0x420225340002af54], fw [0x15621200ae35403, 0xa63400074205015b, 0x70100ad342010730, 0x101e0a2100d62210, 0x4962103a234000a, 0xa354029d20403e03, 0x4001bf20300a9354, 0x99705030132102, 0xc237000a733200fb, 0x35000ad30300a634, 0x100a5325013d3410, 0xa435400a335100d, 0x331030c36000a23, 0x6503e83400099732, 0x22031300a131400, 0xa0324003c32500cb, 0x321036031203b573, 0x5009f341009e3430, 0x9d313009022001b, 0xc203013022000a33, 0x2102557610035305, 0x9b354009a32401, 0x7315001631301a4, 0x2040013304007a70, 0x3018632303df2300, 0x9835402b1100011, 0xf30401f9360019a3, 0x200973520472305], fw [0xcd325002f34000, 0xcc353005b621002a, 0xe020035321013534, 0x1012ba61018b3210, 0x25704029120300c, 0x9343002a10002e4b, 0x300cf32100c8341, 0xc6343034f20200, 0x62232026f22002ac, 0x70402ce370032b34, 0x36e74000953250, 0x1bd704004a62100c, 0x3325007132100bf7, 0x2000c13210099604, 0x87221009230500, 0xbe34101bd33000bd, 0x3140481340005bb6, 0x3dc34004927020, 0x1df36000bb35400b, 0x9341000122101ba2, 0x2100b835400b7314, 0x40aa03002af5200, 0x7d230008ab040023, 0x76001bf204013160, 0x30023710025b7040, 0x2a10200b0313033, 0x1204004522002d52, 0x6007c7310474340], fw [0x3c36200f135203, 0xb134000f13610037, 0x72300ef36500b2f4, 0x200e374300ec3240, 0x35360035234000e, 0x173200d032100347, 0x2300ea33401bdb50, 0x3b221019a30600, 0xe9354007a614007a, 0x621015834300c5b0, 0x102d2331000e3120, 0x78b30016034000c, 0x1b210190b6301dc3, 0x4002b234000df343, 0x1cc30600de35200, 0xb9b41009172102b1, 0xb5002e060402ba30, 0x500dc343001d3400, 0x14a22100da31200d, 0x934203e4341016e3, 0x700188b4300d7341, 0xc834002b730501, 0xb5b5000c421000d6, 0x341010a34300d435, 0x4000022000d23540, 0x1046150183b5203f, 0x330401b161600c77, 0x1300c5a4100ce313], fw [0x1b6703, 0x7320403fd20500, 0xf93210023b0500f8, 0x35402d9721009960, 0x200b833000183120, 0xceb1300b2f54001, 0x53010014312038a3, 0x4000f23410144606]]
def PTl7 : List ℕ := [fw [0x1ee50000530400, 0x2eb7000057140007, 0xb41000a605000972, 0x1000ee6000137200, 0x143210005000000, 0xe7020041a03002fb, 0x2100231000015703, 0x176040039b6000, 0x40605001f3300003, 0x7130004000001860, 0x5000300000381020, 0x8725000d203003, 0xaa6000082040023b, 0x530022b730037703, 0x21b12003f10000, 0x2fa70001e4040017, 0xa60000b734001ef4, 0x2000a73400027320, 0x1b6060011b31000, 0x6500003460600020, 0x3ff040009732, 0x1e502000610500, 0x41b70001ba71001e, 0xf520020704000171, 0x3002fb3000117040, 0x417040001000000, 0x7410036a7000000, 0x87340006e13], fw [0x6401004470200, 0x6506000a321000e, 0x1050004f31000875, 0x4000e7130026b520, 0x6f230006f62000, 0x80000006f54001c7, 0x5000ee020007754, 0x2ab60000700000, 0x41202000c1050037, 0x7060015705000ee2, 0x3001ef60003f5000, 0x14b410025b63000, 0xa3400001321001a7, 0x30000b7300021a20, 0x1c3030018b4000, 0x1e500003ba300004, 0xf020009b21000440, 0x1610000060000, 0x1d6040024b52000, 0x706003eb6000045, 0x5003d6060008613, 0x41705003a60400, 0x8a030018b70002f, 0xb510004f120004f5, 0x10004f43002ab300, 0x27100000d734003, 0x4603000c7120013a, 0x410021a70000bb04], fw [0x1a221004210000, 0x57310006503002b, 0xb60000d754003c37, 0x810000397040, 0xd0000018a40001, 0xcb03000c73200063, 0x21000c0000003721, 0x6e540029b6200, 0x2da7000012030016, 0x62100397050020b7, 0x1d70600356100, 0x39703000a705003, 0x7b03003d6040037b, 0x70000a7210003a50, 0x2a100003110000, 0x27130006f420007, 0xa210025603000450, 0x2003772100406060, 0xb714000a714000, 0x221000b000000a0, 0x3321002c715, 0x9742000db4100, 0x172100446040009, 0x4e43000073, 0x40027b6300087150, 0x117210003330000, 0xef4000057050006f, 0x30006400000d604], fw [0xb330001522100, 0xa770003eb50000b, 0x6050015605003860, 0x3003e10000117310, 0x135000008735001, 0x1000001a100001b7, 0x3003cb050006e62, 0x37770000773500, 0x2f74000016050010, 0x732002cb23002f36, 0x1b615001b6210, 0xef210010000001, 0x37130004e54000e4, 0x20004503001aa21, 0xe506000060500, 0xb3040044704002b, 0x330002d6030041a7, 0xf72400177230, 0x167130006721000, 0xef54000f0000027b, 0x3000321040013e03, 0xee41000533000, 0x2c605002ab63001a, 0x60400131000044b6, 0x3fe020004e510, 0x21b20000e721001, 0x76210005b70001f7, 0x30000e000001d605], fw [0x12f540003a7000, 0xf74000157140004, 0xe4200007050013e4, 0x1000fb7000076050, 0x12e410005704000, 0x8705002061500147, 0x210004f10000d735, 0x1fb60000640300, 0xfb3000016010031, 0x360000c713001272, 0x100157040044b500, 0x201003ff06000, 0x86040014730003c7, 0x400006b61000e503, 0x42a60000bb7000, 0x15313002a3050000, 0x7070016603000760, 0x40014330000ee540, 0x4402000ab60000, 0x1602000b73100281, 0x2000a7310008203, 0x1a7140006e6500, 0x1eb40000b604000a, 0x7300009734000650, 0x40005b21002a7400, 0x22306003c760003, 0x73040007a03001b7, 0x130027a300009100], fw [0x6210013a5100, 0x2ca6000447030032, 0xb410013e54000610, 0x20003b300012e540, 0x11b21001ba61000, 0x7606001ee02002c6, 0x25001c6060011723, 0x13f420020a6000, 0xef13000ee650012, 0xf40000e5040014a6, 0x313210006f600, 0x2e705002fb23001, 0x71300044050006e, 0x53000ab400011a50, 0x3d100003cb6000, 0x71000006f200004, 0x101001ca70000f73, 0x20013f0300134000, 0x2eb620007705002, 0x713001a7040012f, 0x2100135060001100, 0x604000250000, 0x2c7050008714003f, 0xf030013f230013f6, 0x2000ee210006f610, 0x13f54000da31000, 0x4f500012f03003eb, 0x700012f600002101], fw [0x417060006f4100, 0x4e5000177240006, 0xe230016714001573, 0x50013e62000ef020, 0x2f3210007203000, 0xa210012e600023a, 0x70003fa04001c603, 0x221000044a7000, 0x147340013b210034, 0x604000e401001a62, 0x10022b0600087070, 0x12e210009a30000, 0x7b700021312000ef, 0x62001a3320021b60, 0x34b63001aa6100, 0x12702002e7030031, 0x705002ca70001d70, 0x4000a33000016030, 0x6b41003cb30002, 0xbb700004e1200426, 0x40009730000a370, 0xd705000e40300, 0x33b62001d707003d, 0x605001d6070038a5, 0xf34000135030, 0x38714002f750000, 0xc500000d22100366, 0x500064060001b70], fw [0x4504000ef0300, 0x101010013403003e, 0x7700007601002060, 0x50042b03001c7040, 0x37b050016606000, 0xef600023b500003b, 0x60001ba21001c735, 0x3704003660600, 0x3770400156060037, 0xb06000d606003c10, 0xa760002a7050, 0x1702000e100002, 0xa3600041603000d7, 0x6000e4060004f30, 0x11a60001b71400, 0x321020006e600037, 0xb130022706001ab3, 0x10013f130013e650, 0x21b700013504001, 0xcb700012f130012e, 0x650012504000c101, 0xb704000bb2100, 0x2bb300020a700017, 0xa21000ab61001a73, 0x200197200020a710, 0x366040041203001, 0x87240017b50001bb, 0x610007706000ee53], fw [0x2cb72000640200, 0xd726002b7300005, 0x770000e4000006e4, 0x300346050013f600, 0xf1000009330002, 0x714004010000216, 0x4003db130000704, 0x7b510003a3000, 0x366030013e530004, 0xe410012e53001ee1, 0x200065050013f200, 0x1ab300018a30003, 0xcb63000fb50000ef, 0x42002b7230007b72, 0x21705002560600, 0x1fb300013401003b, 0xb530004401002170, 0x40011100001f1000, 0x227030000601000, 0x2102000d6030004e, 0x32000d703001ab72, 0x44603003510300, 0x9740001b1000037, 0x3210012f620000b6, 0x1003fe0300416040, 0xee40001ee40000, 0x6f40003ab23000ee, 0x51003ba50001d724], fw [0xdb510004e4000, 0x3b6040004f41003f, 0xf12001e100002da5, 0xf32100166050, 0x13e51000b705000, 0x5a600003b210017a, 0x500012e510042603, 0x3f502002170300, 0x17703001b6030006, 0x405002cb03003ff5, 0x20032a0100226060, 0x2fa720000703000, 0xdb61002ab05003fe, 0x600327020045a01, 0x41030023b3200, 0xd621002e6050008, 0x2210006b51003c73, 0x11b7000416020, 0x13406002a321003, 0xeb63003d60300006, 0x20044a60001ef23, 0x6e52001ee6500, 0x1e50400386040018, 0xa60001c703001310, 0x2003b1000017a700, 0xaa400001705000, 0x4404002270700121, 0x2f3700002105], fw [0x6e64000860600, 0x5b300011330002d, 0xa620013e60000360, 0x40009340001aa700, 0xda210004e31000, 0xc1020023a30001ee, 0x530004e300008607, 0x13f21000072700, 0x12f01002f330001e, 0xf020006e500006f5, 0x2000ee430027b400, 0xfb21002ba62000, 0x6b21001e402001c1, 0x17040004e10, 0x4e53000160400, 0x7704002f721003f, 0xe04001ab520009a5, 0x13e23000ab210, 0x1ef61000e505001, 0x2f4200391000012e, 0x30001b60000a360, 0x1b101000d10000, 0x256070001a020038, 0xa70000fb40000ef5, 0x6104001c7060, 0x2eb200006f51001, 0x1a700020100003f4, 0x10011730001e403], fw [0x87170002b5100, 0x1ee520008603001b, 0x7040005100000772, 0x6003eb40002db600, 0x256050004f53000, 0x1701000e104000bb, 0x30000ef520006f43, 0x2a3300001b5200, 0x101020000b630023, 0xa510018a700013f4, 0x13a61000c1040, 0x9b700011b30003, 0xc360001ab500018b, 0x600009b400004f40, 0x67130006e4200, 0x23a6000216030000, 0x100000e405002737, 0x1e40600006060, 0x216050016706000, 0x6e400014705001ee, 0x3003cb70001f704, 0x416050009a6000, 0x2c603002f760003c, 0x305000fb60000ab7, 0x6f2100373030, 0x4f32003a100003, 0xf103000b10000056, 0x5000e1010006e20], fw [0x6b420044b7000, 0x6e6300227040015, 0x60400346070039b7, 0x1310100317600, 0x5370000ee50001, 0x2101002d7230013e, 0x52002f1000012e50, 0x13b51003cb4000, 0x9a70000ee640023, 0xa50002ba500005b6, 0x3001340200406030, 0x15a210028701000, 0x3b20003ff05002b3, 0x400006f640010105, 0x13e430004b3100, 0x1ef41002b7240004, 0xe520003b52003737, 0x12e43001fb700, 0x44a500000607002, 0xf724002db6200072, 0x21001ee600015713, 0xda06001410000, 0x1aa710005604002e, 0xa700014b30001350, 0x50006f50002fb600, 0x3c3400006f13002, 0xa370001050000212, 0x20003fe050005b60], fw [0x13e50000d20600, 0x13f52001aa60002b, 0xb500012f50000e50, 0x15607001ef400, 0x40604002e603003, 0xa6030018a2000065, 0x2000bb23000ee61, 0xab63001b20500, 0x37b040041a020009, 0xb530002103003c77, 0xef2300064040, 0x347030041703001, 0xab51000872600131, 0x40025b61000d607, 0x20b60001210400, 0x1ab620031721000f, 0x7210037100000b32, 0x10012f52001a1010, 0x34100002a721004, 0xa700008b73003a6, 0x5000ef43001ab61, 0x7b63000450100, 0x134050014b210015, 0x6030037b210005b0, 0x5001622100076020, 0x2a760002da52001, 0xd6060007a7000044, 0x3002bb400013b41], fw [0x13f43002270500, 0x12f43000ee030014, 0xa70000e501002070, 0x3000ab05003aa700, 0xfb53003e370000, 0x23320011b60000ef, 0x5100226040013e42, 0x21620000760300, 0x14b400012e40001b, 0xa05001e1020007b7, 0x1003d60700012020, 0x13e400031714003, 0xc7050018b30001aa, 0x5000251000036100, 0x1313000034100, 0x2ba510017603000e, 0xe63001ab32002da6, 0x1870500147400, 0x12f02000db63000, 0x5760000ab300013e, 0x200013e640008a21, 0x1aa300012e6400, 0xcb41002f340001e, 0xe430005a700008a0, 0x5000eb4000143400, 0x31b21001b221001, 0xe505002fb70000f7, 0x30000ef64000b721], fw [0x4f42001d70300, 0x18b2000177040003, 0xa600009b50004570, 0x2000c1030005b140, 0x67200020705003, 0x671400166040045a, 0x20003b500009321, 0x1d7050003b1300, 0x11b500013f640012, 0xf6400076210023b5, 0x2000d605003d7140, 0x27770002d100000, 0x5b040001a60001fb, 0x50001ef500013e61, 0x2c100001e10400, 0x2b32000aa600012, 0xe61001ef510013f5, 0x5314001a7240, 0x2d1020004710001, 0xab600012f23002ea, 0x400011b52000f330, 0x3b700032a0200, 0x3ff0200417020031, 0x7030003100000331, 0x30001b13000e4040, 0x28b400010b51000, 0xb41001e405000ef, 0x41001b604002ea20], fw [0x157150013f4100, 0x53050002104001a, 0xb53002aa71002ab7, 0x6f650012f410, 0x101030019b52000, 0x17230018b620009b, 0x30001e7130038a52, 0x37305000073100, 0x6f530013501002d, 0x604001d602001250, 0x10006a410017b520, 0x6a510014b60001, 0x6b610015b1300006, 0x30013f510001703, 0x9342003170400, 0x27b500012f510028, 0x702000a100003730, 0x6003ba7000151000, 0x37300009a40001, 0x4b2300113210001a, 0x3001e4000001a70, 0x16607001b60700, 0x1ee6400077030013, 0xb420004f540013e6, 0x30012b400005a710, 0x27b700014b70000, 0xe10200156210012e, 0x6300256040008a04], fw [0x16a21001210200, 0x6f63002b1000017, 0x221002ea60000573, 0x3810000066130, 0x6103001db52002, 0xc604001ef6400086, 0x5002ab400041606, 0x21060004e0200, 0x532100041000005, 0x734001cb130009b6, 0x17100000a7400, 0x44602002fb50001, 0xee62000e321000a3, 0x500281010003723, 0x8703002a77000, 0x1ef130038a600004, 0xf520037705003ba6, 0x25706001bb010, 0xda030006e41000, 0x6e510004102000bb, 0x60001b6050009b42, 0x8205001350200, 0x21a60002a3400012, 0x5000002712003c33, 0x2a730001ef430, 0x31b600027b60002, 0xf770004260500134, 0x4002f350000bb20], fw [0x2f, 0x730001fb530031b7, 0x77340006e030, 0x2fb400005721001, 0x1331002ab6100045, 0x42a70001ee63, 0x6100001d60300, 0x2eb40002b7400005, 0x360002eb60002810, 0x40008621001ef030, 0x3eb300004104000, 0xeb21001d70200167, 0x40023a40002ab21]]
def PTl8 : List ℕ := [fw [0xb400000e6300, 0xf640000e610000, 0xf230000f430000e4, 0xf020000e640, 0xf500000104000, 0xf52000040500001, 0x10000e500000400, 0xe43000050500, 0xf010000f420000, 0xe030000e51000040, 0x600001000000e530, 0x4010000f62000, 0x4030000f130000e, 0x6500005040000e60, 0xe21000070200, 0x5030000e540000, 0xf400000f21000040, 0x200005060000f030, 0xf600000f54000, 0xe41000072100000, 0xe010000105, 0xe23000070100, 0xf6300001030000, 0xe420000e520000e1, 0x30000f650000f530, 0xb210000e62000, 0x3210000e0200001, 0x600005020000f61], fw [0x102000, 0x50000004040000f, 0x4100005010000f51]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 3 => PTl3.getD b 0
  | 4 => PTl4.getD b 0
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | 7 => PTl7.getD b 0
  | 8 => PTl8.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 94 (Sgen 94 9 xsT PT) NN (idxGen NB HB HT) id poolT s
theorem z_0 : span (Z 0) 0 0 = true := rfl
theorem z_1 : span (Z 1) 0 0 = true := rfl
theorem z_2 : span (Z 2) 0 0 = true := rfl
set_option maxRecDepth 1000000 in
theorem h_3_0_4 : span (Z 3) 4 0 = true := by decide +kernel
theorem z_3 : span (Z 3) 4 0 = true := h_3_0_4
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
theorem h_4_108_9 : span (Z 4) 9 108 = true := by decide +kernel
theorem j_4_0_24 : span (Z 4) 24 0 = true := @span_join (Z 4) 12 0 12 h_4_0_12 h_4_12_12
theorem j_4_24_24 : span (Z 4) 24 24 = true := @span_join (Z 4) 12 24 12 h_4_24_12 h_4_36_12
theorem j_4_48_24 : span (Z 4) 24 48 = true := @span_join (Z 4) 12 48 12 h_4_48_12 h_4_60_12
theorem j_4_72_24 : span (Z 4) 24 72 = true := @span_join (Z 4) 12 72 12 h_4_72_12 h_4_84_12
theorem j_4_96_21 : span (Z 4) 21 96 = true := @span_join (Z 4) 12 96 9 h_4_96_12 h_4_108_9
theorem j_4_0_48 : span (Z 4) 48 0 = true := @span_join (Z 4) 24 0 24 j_4_0_24 j_4_24_24
theorem j_4_48_48 : span (Z 4) 48 48 = true := @span_join (Z 4) 24 48 24 j_4_48_24 j_4_72_24
theorem j_4_0_96 : span (Z 4) 96 0 = true := @span_join (Z 4) 48 0 48 j_4_0_48 j_4_48_48
theorem j_4_0_117 : span (Z 4) 117 0 = true := @span_join (Z 4) 96 0 21 j_4_0_96 j_4_96_21
theorem z_4 : span (Z 4) 117 0 = true := j_4_0_117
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
theorem h_5_1200_7 : span (Z 5) 7 1200 = true := by decide +kernel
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
theorem j_5_1152_55 : span (Z 5) 55 1152 = true := @span_join (Z 5) 48 1152 7 j_5_1152_48 h_5_1200_7
theorem j_5_0_192 : span (Z 5) 192 0 = true := @span_join (Z 5) 96 0 96 j_5_0_96 j_5_96_96
theorem j_5_192_192 : span (Z 5) 192 192 = true := @span_join (Z 5) 96 192 96 j_5_192_96 j_5_288_96
theorem j_5_384_192 : span (Z 5) 192 384 = true := @span_join (Z 5) 96 384 96 j_5_384_96 j_5_480_96
theorem j_5_576_192 : span (Z 5) 192 576 = true := @span_join (Z 5) 96 576 96 j_5_576_96 j_5_672_96
theorem j_5_768_192 : span (Z 5) 192 768 = true := @span_join (Z 5) 96 768 96 j_5_768_96 j_5_864_96
theorem j_5_960_192 : span (Z 5) 192 960 = true := @span_join (Z 5) 96 960 96 j_5_960_96 j_5_1056_96
theorem j_5_0_384 : span (Z 5) 384 0 = true := @span_join (Z 5) 192 0 192 j_5_0_192 j_5_192_192
theorem j_5_384_384 : span (Z 5) 384 384 = true := @span_join (Z 5) 192 384 192 j_5_384_192 j_5_576_192
theorem j_5_768_384 : span (Z 5) 384 768 = true := @span_join (Z 5) 192 768 192 j_5_768_192 j_5_960_192
theorem j_5_0_768 : span (Z 5) 768 0 = true := @span_join (Z 5) 384 0 384 j_5_0_384 j_5_384_384
theorem j_5_768_439 : span (Z 5) 439 768 = true := @span_join (Z 5) 384 768 55 j_5_768_384 j_5_1152_55
theorem j_5_0_1207 : span (Z 5) 1207 0 = true := @span_join (Z 5) 768 0 439 j_5_0_768 j_5_768_439
theorem z_5 : span (Z 5) 1207 0 = true := j_5_0_1207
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
theorem h_6_1800_12 : span (Z 6) 12 1800 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1812_12 : span (Z 6) 12 1812 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1824_12 : span (Z 6) 12 1824 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1836_12 : span (Z 6) 12 1836 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1848_12 : span (Z 6) 12 1848 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1860_12 : span (Z 6) 12 1860 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1872_12 : span (Z 6) 12 1872 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1884_12 : span (Z 6) 12 1884 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1896_12 : span (Z 6) 12 1896 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1908_12 : span (Z 6) 12 1908 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1920_12 : span (Z 6) 12 1920 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1932_12 : span (Z 6) 12 1932 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1944_12 : span (Z 6) 12 1944 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1956_12 : span (Z 6) 12 1956 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1968_12 : span (Z 6) 12 1968 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1980_12 : span (Z 6) 12 1980 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1992_12 : span (Z 6) 12 1992 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2004_12 : span (Z 6) 12 2004 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2016_12 : span (Z 6) 12 2016 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2028_12 : span (Z 6) 12 2028 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2040_12 : span (Z 6) 12 2040 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2052_12 : span (Z 6) 12 2052 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2064_12 : span (Z 6) 12 2064 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2076_12 : span (Z 6) 12 2076 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2088_12 : span (Z 6) 12 2088 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2100_12 : span (Z 6) 12 2100 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2112_12 : span (Z 6) 12 2112 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2124_12 : span (Z 6) 12 2124 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2136_12 : span (Z 6) 12 2136 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2148_12 : span (Z 6) 12 2148 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2160_12 : span (Z 6) 12 2160 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2172_12 : span (Z 6) 12 2172 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2184_12 : span (Z 6) 12 2184 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2196_12 : span (Z 6) 12 2196 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2208_12 : span (Z 6) 12 2208 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2220_12 : span (Z 6) 12 2220 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2232_12 : span (Z 6) 12 2232 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2244_12 : span (Z 6) 12 2244 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2256_12 : span (Z 6) 12 2256 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2268_12 : span (Z 6) 12 2268 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2280_12 : span (Z 6) 12 2280 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2292_12 : span (Z 6) 12 2292 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2304_12 : span (Z 6) 12 2304 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2316_12 : span (Z 6) 12 2316 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2328_12 : span (Z 6) 12 2328 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2340_12 : span (Z 6) 12 2340 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2352_12 : span (Z 6) 12 2352 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2364_12 : span (Z 6) 12 2364 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2376_12 : span (Z 6) 12 2376 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2388_12 : span (Z 6) 12 2388 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2400_12 : span (Z 6) 12 2400 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2412_12 : span (Z 6) 12 2412 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2424_12 : span (Z 6) 12 2424 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2436_12 : span (Z 6) 12 2436 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2448_1 : span (Z 6) 1 2448 = true := by decide +kernel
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
theorem j_6_1800_24 : span (Z 6) 24 1800 = true := @span_join (Z 6) 12 1800 12 h_6_1800_12 h_6_1812_12
theorem j_6_1824_24 : span (Z 6) 24 1824 = true := @span_join (Z 6) 12 1824 12 h_6_1824_12 h_6_1836_12
theorem j_6_1848_24 : span (Z 6) 24 1848 = true := @span_join (Z 6) 12 1848 12 h_6_1848_12 h_6_1860_12
theorem j_6_1872_24 : span (Z 6) 24 1872 = true := @span_join (Z 6) 12 1872 12 h_6_1872_12 h_6_1884_12
theorem j_6_1896_24 : span (Z 6) 24 1896 = true := @span_join (Z 6) 12 1896 12 h_6_1896_12 h_6_1908_12
theorem j_6_1920_24 : span (Z 6) 24 1920 = true := @span_join (Z 6) 12 1920 12 h_6_1920_12 h_6_1932_12
theorem j_6_1944_24 : span (Z 6) 24 1944 = true := @span_join (Z 6) 12 1944 12 h_6_1944_12 h_6_1956_12
theorem j_6_1968_24 : span (Z 6) 24 1968 = true := @span_join (Z 6) 12 1968 12 h_6_1968_12 h_6_1980_12
theorem j_6_1992_24 : span (Z 6) 24 1992 = true := @span_join (Z 6) 12 1992 12 h_6_1992_12 h_6_2004_12
theorem j_6_2016_24 : span (Z 6) 24 2016 = true := @span_join (Z 6) 12 2016 12 h_6_2016_12 h_6_2028_12
theorem j_6_2040_24 : span (Z 6) 24 2040 = true := @span_join (Z 6) 12 2040 12 h_6_2040_12 h_6_2052_12
theorem j_6_2064_24 : span (Z 6) 24 2064 = true := @span_join (Z 6) 12 2064 12 h_6_2064_12 h_6_2076_12
theorem j_6_2088_24 : span (Z 6) 24 2088 = true := @span_join (Z 6) 12 2088 12 h_6_2088_12 h_6_2100_12
theorem j_6_2112_24 : span (Z 6) 24 2112 = true := @span_join (Z 6) 12 2112 12 h_6_2112_12 h_6_2124_12
theorem j_6_2136_24 : span (Z 6) 24 2136 = true := @span_join (Z 6) 12 2136 12 h_6_2136_12 h_6_2148_12
theorem j_6_2160_24 : span (Z 6) 24 2160 = true := @span_join (Z 6) 12 2160 12 h_6_2160_12 h_6_2172_12
theorem j_6_2184_24 : span (Z 6) 24 2184 = true := @span_join (Z 6) 12 2184 12 h_6_2184_12 h_6_2196_12
theorem j_6_2208_24 : span (Z 6) 24 2208 = true := @span_join (Z 6) 12 2208 12 h_6_2208_12 h_6_2220_12
theorem j_6_2232_24 : span (Z 6) 24 2232 = true := @span_join (Z 6) 12 2232 12 h_6_2232_12 h_6_2244_12
theorem j_6_2256_24 : span (Z 6) 24 2256 = true := @span_join (Z 6) 12 2256 12 h_6_2256_12 h_6_2268_12
theorem j_6_2280_24 : span (Z 6) 24 2280 = true := @span_join (Z 6) 12 2280 12 h_6_2280_12 h_6_2292_12
theorem j_6_2304_24 : span (Z 6) 24 2304 = true := @span_join (Z 6) 12 2304 12 h_6_2304_12 h_6_2316_12
theorem j_6_2328_24 : span (Z 6) 24 2328 = true := @span_join (Z 6) 12 2328 12 h_6_2328_12 h_6_2340_12
theorem j_6_2352_24 : span (Z 6) 24 2352 = true := @span_join (Z 6) 12 2352 12 h_6_2352_12 h_6_2364_12
theorem j_6_2376_24 : span (Z 6) 24 2376 = true := @span_join (Z 6) 12 2376 12 h_6_2376_12 h_6_2388_12
theorem j_6_2400_24 : span (Z 6) 24 2400 = true := @span_join (Z 6) 12 2400 12 h_6_2400_12 h_6_2412_12
theorem j_6_2424_24 : span (Z 6) 24 2424 = true := @span_join (Z 6) 12 2424 12 h_6_2424_12 h_6_2436_12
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
theorem j_6_1776_48 : span (Z 6) 48 1776 = true := @span_join (Z 6) 24 1776 24 j_6_1776_24 j_6_1800_24
theorem j_6_1824_48 : span (Z 6) 48 1824 = true := @span_join (Z 6) 24 1824 24 j_6_1824_24 j_6_1848_24
theorem j_6_1872_48 : span (Z 6) 48 1872 = true := @span_join (Z 6) 24 1872 24 j_6_1872_24 j_6_1896_24
theorem j_6_1920_48 : span (Z 6) 48 1920 = true := @span_join (Z 6) 24 1920 24 j_6_1920_24 j_6_1944_24
theorem j_6_1968_48 : span (Z 6) 48 1968 = true := @span_join (Z 6) 24 1968 24 j_6_1968_24 j_6_1992_24
theorem j_6_2016_48 : span (Z 6) 48 2016 = true := @span_join (Z 6) 24 2016 24 j_6_2016_24 j_6_2040_24
theorem j_6_2064_48 : span (Z 6) 48 2064 = true := @span_join (Z 6) 24 2064 24 j_6_2064_24 j_6_2088_24
theorem j_6_2112_48 : span (Z 6) 48 2112 = true := @span_join (Z 6) 24 2112 24 j_6_2112_24 j_6_2136_24
theorem j_6_2160_48 : span (Z 6) 48 2160 = true := @span_join (Z 6) 24 2160 24 j_6_2160_24 j_6_2184_24
theorem j_6_2208_48 : span (Z 6) 48 2208 = true := @span_join (Z 6) 24 2208 24 j_6_2208_24 j_6_2232_24
theorem j_6_2256_48 : span (Z 6) 48 2256 = true := @span_join (Z 6) 24 2256 24 j_6_2256_24 j_6_2280_24
theorem j_6_2304_48 : span (Z 6) 48 2304 = true := @span_join (Z 6) 24 2304 24 j_6_2304_24 j_6_2328_24
theorem j_6_2352_48 : span (Z 6) 48 2352 = true := @span_join (Z 6) 24 2352 24 j_6_2352_24 j_6_2376_24
theorem j_6_2400_48 : span (Z 6) 48 2400 = true := @span_join (Z 6) 24 2400 24 j_6_2400_24 j_6_2424_24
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
theorem j_6_1728_96 : span (Z 6) 96 1728 = true := @span_join (Z 6) 48 1728 48 j_6_1728_48 j_6_1776_48
theorem j_6_1824_96 : span (Z 6) 96 1824 = true := @span_join (Z 6) 48 1824 48 j_6_1824_48 j_6_1872_48
theorem j_6_1920_96 : span (Z 6) 96 1920 = true := @span_join (Z 6) 48 1920 48 j_6_1920_48 j_6_1968_48
theorem j_6_2016_96 : span (Z 6) 96 2016 = true := @span_join (Z 6) 48 2016 48 j_6_2016_48 j_6_2064_48
theorem j_6_2112_96 : span (Z 6) 96 2112 = true := @span_join (Z 6) 48 2112 48 j_6_2112_48 j_6_2160_48
theorem j_6_2208_96 : span (Z 6) 96 2208 = true := @span_join (Z 6) 48 2208 48 j_6_2208_48 j_6_2256_48
theorem j_6_2304_96 : span (Z 6) 96 2304 = true := @span_join (Z 6) 48 2304 48 j_6_2304_48 j_6_2352_48
theorem j_6_2400_49 : span (Z 6) 49 2400 = true := @span_join (Z 6) 48 2400 1 j_6_2400_48 h_6_2448_1
theorem j_6_0_192 : span (Z 6) 192 0 = true := @span_join (Z 6) 96 0 96 j_6_0_96 j_6_96_96
theorem j_6_192_192 : span (Z 6) 192 192 = true := @span_join (Z 6) 96 192 96 j_6_192_96 j_6_288_96
theorem j_6_384_192 : span (Z 6) 192 384 = true := @span_join (Z 6) 96 384 96 j_6_384_96 j_6_480_96
theorem j_6_576_192 : span (Z 6) 192 576 = true := @span_join (Z 6) 96 576 96 j_6_576_96 j_6_672_96
theorem j_6_768_192 : span (Z 6) 192 768 = true := @span_join (Z 6) 96 768 96 j_6_768_96 j_6_864_96
theorem j_6_960_192 : span (Z 6) 192 960 = true := @span_join (Z 6) 96 960 96 j_6_960_96 j_6_1056_96
theorem j_6_1152_192 : span (Z 6) 192 1152 = true := @span_join (Z 6) 96 1152 96 j_6_1152_96 j_6_1248_96
theorem j_6_1344_192 : span (Z 6) 192 1344 = true := @span_join (Z 6) 96 1344 96 j_6_1344_96 j_6_1440_96
theorem j_6_1536_192 : span (Z 6) 192 1536 = true := @span_join (Z 6) 96 1536 96 j_6_1536_96 j_6_1632_96
theorem j_6_1728_192 : span (Z 6) 192 1728 = true := @span_join (Z 6) 96 1728 96 j_6_1728_96 j_6_1824_96
theorem j_6_1920_192 : span (Z 6) 192 1920 = true := @span_join (Z 6) 96 1920 96 j_6_1920_96 j_6_2016_96
theorem j_6_2112_192 : span (Z 6) 192 2112 = true := @span_join (Z 6) 96 2112 96 j_6_2112_96 j_6_2208_96
theorem j_6_2304_145 : span (Z 6) 145 2304 = true := @span_join (Z 6) 96 2304 49 j_6_2304_96 j_6_2400_49
theorem j_6_0_384 : span (Z 6) 384 0 = true := @span_join (Z 6) 192 0 192 j_6_0_192 j_6_192_192
theorem j_6_384_384 : span (Z 6) 384 384 = true := @span_join (Z 6) 192 384 192 j_6_384_192 j_6_576_192
theorem j_6_768_384 : span (Z 6) 384 768 = true := @span_join (Z 6) 192 768 192 j_6_768_192 j_6_960_192
theorem j_6_1152_384 : span (Z 6) 384 1152 = true := @span_join (Z 6) 192 1152 192 j_6_1152_192 j_6_1344_192
theorem j_6_1536_384 : span (Z 6) 384 1536 = true := @span_join (Z 6) 192 1536 192 j_6_1536_192 j_6_1728_192
theorem j_6_1920_384 : span (Z 6) 384 1920 = true := @span_join (Z 6) 192 1920 192 j_6_1920_192 j_6_2112_192
theorem j_6_0_768 : span (Z 6) 768 0 = true := @span_join (Z 6) 384 0 384 j_6_0_384 j_6_384_384
theorem j_6_768_768 : span (Z 6) 768 768 = true := @span_join (Z 6) 384 768 384 j_6_768_384 j_6_1152_384
theorem j_6_1536_768 : span (Z 6) 768 1536 = true := @span_join (Z 6) 384 1536 384 j_6_1536_384 j_6_1920_384
theorem j_6_0_1536 : span (Z 6) 1536 0 = true := @span_join (Z 6) 768 0 768 j_6_0_768 j_6_768_768
theorem j_6_1536_913 : span (Z 6) 913 1536 = true := @span_join (Z 6) 768 1536 145 j_6_1536_768 j_6_2304_145
theorem j_6_0_2449 : span (Z 6) 2449 0 = true := @span_join (Z 6) 1536 0 913 j_6_0_1536 j_6_1536_913
theorem z_6 : span (Z 6) 2449 0 = true := j_6_0_2449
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
theorem h_7_1176_4 : span (Z 7) 4 1176 = true := by decide +kernel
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
theorem j_7_1152_28 : span (Z 7) 28 1152 = true := @span_join (Z 7) 24 1152 4 j_7_1152_24 h_7_1176_4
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
theorem j_7_0_192 : span (Z 7) 192 0 = true := @span_join (Z 7) 96 0 96 j_7_0_96 j_7_96_96
theorem j_7_192_192 : span (Z 7) 192 192 = true := @span_join (Z 7) 96 192 96 j_7_192_96 j_7_288_96
theorem j_7_384_192 : span (Z 7) 192 384 = true := @span_join (Z 7) 96 384 96 j_7_384_96 j_7_480_96
theorem j_7_576_192 : span (Z 7) 192 576 = true := @span_join (Z 7) 96 576 96 j_7_576_96 j_7_672_96
theorem j_7_768_192 : span (Z 7) 192 768 = true := @span_join (Z 7) 96 768 96 j_7_768_96 j_7_864_96
theorem j_7_960_192 : span (Z 7) 192 960 = true := @span_join (Z 7) 96 960 96 j_7_960_96 j_7_1056_96
theorem j_7_0_384 : span (Z 7) 384 0 = true := @span_join (Z 7) 192 0 192 j_7_0_192 j_7_192_192
theorem j_7_384_384 : span (Z 7) 384 384 = true := @span_join (Z 7) 192 384 192 j_7_384_192 j_7_576_192
theorem j_7_768_384 : span (Z 7) 384 768 = true := @span_join (Z 7) 192 768 192 j_7_768_192 j_7_960_192
theorem j_7_0_768 : span (Z 7) 768 0 = true := @span_join (Z 7) 384 0 384 j_7_0_384 j_7_384_384
theorem j_7_768_412 : span (Z 7) 412 768 = true := @span_join (Z 7) 384 768 28 j_7_768_384 j_7_1152_28
theorem j_7_0_1180 : span (Z 7) 1180 0 = true := @span_join (Z 7) 768 0 412 j_7_0_768 j_7_768_412
theorem z_7 : span (Z 7) 1180 0 = true := j_7_0_1180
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
theorem h_8_60_10 : span (Z 8) 10 60 = true := by decide +kernel
theorem j_8_0_24 : span (Z 8) 24 0 = true := @span_join (Z 8) 12 0 12 h_8_0_12 h_8_12_12
theorem j_8_24_24 : span (Z 8) 24 24 = true := @span_join (Z 8) 12 24 12 h_8_24_12 h_8_36_12
theorem j_8_48_22 : span (Z 8) 22 48 = true := @span_join (Z 8) 12 48 10 h_8_48_12 h_8_60_10
theorem j_8_0_48 : span (Z 8) 48 0 = true := @span_join (Z 8) 24 0 24 j_8_0_24 j_8_24_24
theorem j_8_0_70 : span (Z 8) 70 0 = true := @span_join (Z 8) 48 0 22 j_8_0_48 j_8_48_22
theorem z_8 : span (Z 8) 70 0 = true := j_8_0_70
set_option maxRecDepth 1000000 in
theorem h_9_0_1 : span (Z 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z 9) 1 0 = true := h_9_0_1

set_option maxRecDepth 1000000 in
theorem lower : ∀ t : ℕ, HasCircuitSize 7 fT t → 10 ≤ t := by
  refine prove_base 7 94 9 fT rowsT xsT poolT NN NB HB HT PT
    ⟨fun i => (40 : ℕ).testBit i.val, fun i => (41 : ℕ).testBit i.val, by decide +kernel⟩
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

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 15]⟩], 16⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_108014__k10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_108014__k10 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282346559300692519732285262855667712 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282346559300692519732285262855667712 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_108014__k10.upper, PEqualNP.Outside.V_meta_108014__k10.lower⟩
