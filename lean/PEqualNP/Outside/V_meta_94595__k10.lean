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
namespace PEqualNP.Outside.V_meta_94595__k10
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0x1515151715151537) 64) 0x1515151755555577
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
def rowsT : List ℕ := [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 104, 106, 108, 112, 114, 116, 120, 122, 124]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0x100240020004, 0x8004009000800120, 0x100240020004800, 0x4009000800120010, 0x240020004800400, 0x9000800120010024, 0x20004800400900, 0x800120010024002, 0x4800400900080, 0x120010024002000, 0x4800400900080012, 0x10024002000480, 0x400900080012001, 0x24002000480040, 0x900080012001002, 0x4002000480040090, 0x80012001002400, 0x2000480040090008, 0x12001002400200, 0x480040090008001, 0x2001002400200048, 0x40090008001200, 0x1002400200048004, 0x90008001200100, 0x2400200048004009, 0x8001200100240, 0x200048004009000, 0x8001200100240020, 0x48004009000800, 0x1200100240020004, 0x8004009000800120, 0x100240020004800, 0x4009000800120010, 0x240020004800400, 0x9000800120010024, 0x20004800400900, 0x800120010024002, 0x4800400900080, 0x120010024002000, 0x4800400900080012, 0x10024002000480, 0x400900080012001, 0x24002000480040, 0x900080012001002, 0x4002000480040090, 0x80012001002400, 0x2000480040090008, 0x12001002400200, 0x480040090008001, 0x2001002400200048, 0x40090008001200, 0x1002400200048004, 0x90008001200100, 0x2400200048004009, 0x8001200100240, 0x200048004009000, 0x8001200100240020, 0x48004009000800, 0x1200100240020004, 0x8004009000800120, 0x100240020004800, 0x4009000800120010, 0x240020004800400, 0x900080012fffffff, 0xfffffffc00000000, 0xffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0x3f, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffc0000000, 0xfffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xf000000000000003, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffff00000, 0x3ffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffc000000000000, 0xffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffff0000, 0x3fffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffc00000000000, 0xfffffffffffff, 0xffffffffffffffff, 0x3f, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffc0000000, 0xfffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xf000000000000003, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffc000000, 0xffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff], fw [0x4922488924aaa9, 0x12489222492aaa44, 0x922488924aaa9124, 0x89222492aaa44922, 0x488924aaa9124892, 0x22492aaa44922488, 0x924aaa9124892224, 0x92aaa44922488924, 0xaaa912489222492a, 0xaa44922488924aaa, 0x912489222492aaa4, 0x4922488924aaa912, 0x489222492aaa4492, 0x2488924aaa912489, 0x222492aaa4492248, 0x8924aaa912489222, 0x492aaa4492248892, 0x4aaa912489222492, 0xaaa44922488924aa, 0xa912489222492aaa, 0x44922488924aaa91, 0x2489222492aaa449, 0x22488924aaa91248, 0x9222492aaa449224, 0x88924aaa91248922, 0x2492aaa449224889, 0x24aaa91248922249, 0x2aaa44922488924a, 0xaa912489222492aa, 0xa44922488924aaa9, 0x12489222492aaa44, 0x922488924aaa9124, 0x89222492aaa44922, 0x488924aaa9124892, 0x22492aaa44922488, 0x924aaa9124892224, 0x92aaa44922488924, 0xaaa912489222492a, 0xaa44922488924aaa, 0x912489222492aaa4, 0x4922488924aaa912, 0x489222492aaa4492, 0x2488924aaa912489, 0x222492aaa4492248, 0x8924aaa912489222, 0x492aaa4492248892, 0x4aaa912489222492, 0xaaa44922488924aa, 0xa912489222492aaa, 0x44922488924aaa91, 0x2489222492aaa449, 0x22488924aaa91248, 0x9222492aaa449224, 0x88924aaa91248922, 0x2492aaa449224889, 0x24aaa91248922249, 0x2aaa44922488924a, 0xaa912489222492aa, 0xa44922488924aaa9, 0x12489222492aaa44, 0x922488924aaa9124, 0x89222492aaa44922, 0x488924aaa9124892, 0x22492aaa4fffffff, 0xffffffffffffffff, 0xffffff0000000000, 0x3fffffffffff, 0xfff0000000000000, 0x3ffffffffffffff, 0xffffffffffffffc0, 0xfff, 0xfffffffffffc0000, 0xffffff, 0xffffffffffffffff, 0xfffffff000000000, 0x3ffffffffff, 0xffff000000000000, 0x3fffffffffffff, 0xfffffffffffffffc, 0xff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffc000000, 0xffffffff, 0xffffffc000000000, 0xfffffffffff, 0xffffffffffffffff, 0xff00000000000000, 0x3ffffffffffffff0, 0x3ff, 0xffffffffffffffff, 0xffffffffffc00000, 0xfffffff, 0xfffffffc00000000, 0xffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffc0, 0xfff, 0xfffffffffffc0000, 0xffffff, 0xffffffffffffffff, 0xfffffff000000000, 0x3ffffffffff, 0xffff000000000000, 0x3fffffffffffff, 0xfffffffffffffffc, 0xff, 0xffffffffffffc000, 0xfffff, 0xffffffffffffffff, 0xffffffff00000000, 0x3fffffffff, 0xffffffffffffffff, 0xfffc000000000000, 0xffffffffffffff, 0xc00000000000000f, 0xfffffffffffffc00, 0xffff, 0xffffffffffc00000, 0xfffffff, 0xfffffffc00000000, 0xffffffffff, 0xffffc00000000000, 0xfffffffffffff, 0xffffffffffffffff], fw [0x9244931248ccce, 0x249124c492333389, 0x244931248ccce249, 0x124c492333389244, 0x931248ccce249124, 0xc492333389244931, 0x248ccce249124c49, 0x2333389244931248, 0xccce249124c49233, 0x3389244931248ccc, 0xe249124c49233338, 0x9244931248ccce24, 0x9124c49233338924, 0x4931248ccce24912, 0x4c49233338924493, 0x1248ccce249124c4, 0x9233338924493124, 0x8ccce249124c4923, 0x33389244931248cc, 0xce249124c4923333, 0x89244931248ccce2, 0x49124c4923333892, 0x44931248ccce2491, 0x24c4923333892449, 0x31248ccce249124c, 0x4923333892449312, 0x48ccce249124c492, 0x333389244931248c, 0xcce249124c492333, 0x389244931248ccce, 0x249124c492333389, 0x244931248ccce249, 0x124c492333389244, 0x931248ccce249124, 0xc492333389244931, 0x248ccce249124c49, 0x2333389244931248, 0xccce249124c49233, 0x3389244931248ccc, 0xe249124c49233338, 0x9244931248ccce24, 0x9124c49233338924, 0x4931248ccce24912, 0x4c49233338924493, 0x1248ccce249124c4, 0x9233338924493124, 0x8ccce249124c4923, 0x33389244931248cc, 0xce249124c4923333, 0x89244931248ccce2, 0x49124c4923333892, 0x44931248ccce2491, 0x24c4923333892449, 0x31248ccce249124c, 0x4923333892449312, 0x48ccce249124c492, 0x333389244931248c, 0xcce249124c492333, 0x389244931248ccce, 0x249124c492333389, 0x244931248ccce249, 0x124c492333389244, 0x931248ccce249124, 0xc49233338fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffc00000000000, 0x0, 0x3ffffffffffffff, 0xffffffffffffffff, 0xfffffffffffff000, 0x0, 0xffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffc0000000000, 0x0, 0x3fffffffffffff, 0xffffffffffffffff, 0xffffffffffffff00, 0x3fff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffff00000000, 0x0, 0xfffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xc000000000000000, 0x3ff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffff0000000, 0x0, 0xffffffffff, 0xffffffffffffffff, 0xfff0000000000000, 0x3ffffffffffffff, 0xffffffffffffffff, 0xfffffffffffff000, 0x0, 0xffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffc0000000000, 0x0, 0x3fffffffffffff, 0xffffffffffffffff, 0xffffffffffffff00, 0x0, 0xfffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffc000000000, 0xfffffffffff, 0xffffffffffffffff, 0xff00000000000000, 0xf, 0xffffffffffffffff, 0xffffffffffff0000, 0x0, 0xfffffff, 0xffffffffffffffff, 0xffffff0000000000, 0x0, 0xfffffffffffff, 0xfc00000000000000], fw [0xe3871c1c70f0f0, 0x38e1c7071c3c3c0e, 0x3871c1c70f0f038e, 0x1c7071c3c3c0e387, 0x1c1c70f0f038e1c7, 0x71c3c3c0e3871c1, 0xc70f0f038e1c7071, 0xc3c3c0e3871c1c70, 0xf0f038e1c7071c3c, 0x3c0e3871c1c70f0f, 0x38e1c7071c3c3c0, 0xe3871c1c70f0f038, 0xe1c7071c3c3c0e38, 0x71c1c70f0f038e1c, 0x7071c3c3c0e3871c, 0x1c70f0f038e1c707, 0x1c3c3c0e3871c1c7, 0xf0f038e1c7071c3, 0xc3c0e3871c1c70f0, 0xf038e1c7071c3c3c, 0xe3871c1c70f0f03, 0x8e1c7071c3c3c0e3, 0x871c1c70f0f038e1, 0xc7071c3c3c0e3871, 0xc1c70f0f038e1c70, 0x71c3c3c0e3871c1c, 0x70f0f038e1c7071c, 0x3c3c0e3871c1c70f, 0xf038e1c7071c3c3, 0xc0e3871c1c70f0f0, 0x38e1c7071c3c3c0e, 0x3871c1c70f0f038e, 0x1c7071c3c3c0e387, 0x1c1c70f0f038e1c7, 0x71c3c3c0e3871c1, 0xc70f0f038e1c7071, 0xc3c3c0e3871c1c70, 0xf0f038e1c7071c3c, 0x3c0e3871c1c70f0f, 0x38e1c7071c3c3c0, 0xe3871c1c70f0f038, 0xe1c7071c3c3c0e38, 0x71c1c70f0f038e1c, 0x7071c3c3c0e3871c, 0x1c70f0f038e1c707, 0x1c3c3c0e3871c1c7, 0xf0f038e1c7071c3, 0xc3c0e3871c1c70f0, 0xf038e1c7071c3c3c, 0xe3871c1c70f0f03, 0x8e1c7071c3c3c0e3, 0x871c1c70f0f038e1, 0xc7071c3c3c0e3871, 0xc1c70f0f038e1c70, 0x71c3c3c0e3871c1c, 0x70f0f038e1c7071c, 0x3c3c0e3871c1c70f, 0xf038e1c7071c3c3, 0xc0e3871c1c70f0f0, 0x38e1c7071c3c3c0e, 0x3871c1c70f0f038e, 0x1c7071c3c3c0e387, 0x1c1c70f0f038e1c7, 0x71c3c3c0fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfc00000000000000, 0x0, 0x0, 0x0, 0xffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffc0000000000000, 0x0, 0x0, 0x3fff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffff00000000000, 0x0, 0x0, 0x0, 0x3ff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffff0000000000, 0x0, 0x0, 0x3ffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff000000, 0x0, 0x0, 0x0, 0x0, 0x3fffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffff00000, 0x0, 0x0, 0x0, 0xfffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffffff0, 0x0, 0x0, 0x0, 0xfffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfff0000000000000, 0x0], fw [0xfc07e01f80ff00, 0x3f01f807e03fc00f, 0xc07e01f80ff003f0, 0x1f807e03fc00fc07, 0xe01f80ff003f01f8, 0x7e03fc00fc07e01, 0xf80ff003f01f807e, 0x3fc00fc07e01f80, 0xff003f01f807e03f, 0xc00fc07e01f80ff0, 0x3f01f807e03fc00, 0xfc07e01f80ff003f, 0x1f807e03fc00fc0, 0x7e01f80ff003f01f, 0x807e03fc00fc07e0, 0x1f80ff003f01f807, 0xe03fc00fc07e01f8, 0xff003f01f807e03, 0xfc00fc07e01f80ff, 0x3f01f807e03fc0, 0xfc07e01f80ff003, 0xf01f807e03fc00fc, 0x7e01f80ff003f01, 0xf807e03fc00fc07e, 0x1f80ff003f01f80, 0x7e03fc00fc07e01f, 0x80ff003f01f807e0, 0x3fc00fc07e01f80f, 0xf003f01f807e03fc, 0xfc07e01f80ff00, 0x3f01f807e03fc00f, 0xc07e01f80ff003f0, 0x1f807e03fc00fc07, 0xe01f80ff003f01f8, 0x7e03fc00fc07e01, 0xf80ff003f01f807e, 0x3fc00fc07e01f80, 0xff003f01f807e03f, 0xc00fc07e01f80ff0, 0x3f01f807e03fc00, 0xfc07e01f80ff003f, 0x1f807e03fc00fc0, 0x7e01f80ff003f01f, 0x807e03fc00fc07e0, 0x1f80ff003f01f807, 0xe03fc00fc07e01f8, 0xff003f01f807e03, 0xfc00fc07e01f80ff, 0x3f01f807e03fc0, 0xfc07e01f80ff003, 0xf01f807e03fc00fc, 0x7e01f80ff003f01, 0xf807e03fc00fc07e, 0x1f80ff003f01f80, 0x7e03fc00fc07e01f, 0x80ff003f01f807e0, 0x3fc00fc07e01f80f, 0xf003f01f807e03fc, 0xfc07e01f80ff00, 0x3f01f807e03fc00f, 0xc07e01f80ff003f0, 0x1f807e03fc00fc07, 0xe01f80ff003f01f8, 0x7e03fc00fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x3fff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffffc00, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x3ffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffc0000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffff0000000, 0x0, 0x0, 0x0, 0x0, 0x0], fw [0xfff8001fff0000, 0x3ffe0007ffc0000f, 0xff8001fff00003ff, 0xe0007ffc0000fff8, 0x1fff00003ffe00, 0x7ffc0000fff8001, 0xfff00003ffe0007f, 0xfc0000fff8001fff, 0x3ffe0007ffc0, 0xfff8001fff000, 0x3ffe0007ffc0000, 0xfff8001fff00003f, 0xfe0007ffc0000fff, 0x8001fff00003ffe0, 0x7ffc0000fff800, 0x1fff00003ffe0007, 0xffc0000fff8001ff, 0xf00003ffe0007ffc, 0xfff8001fff00, 0x3ffe0007ffc000, 0xfff8001fff00003, 0xffe0007ffc0000ff, 0xf8001fff00003ffe, 0x7ffc0000fff80, 0x1fff00003ffe000, 0x7ffc0000fff8001f, 0xff00003ffe0007ff, 0xc0000fff8001fff0, 0x3ffe0007ffc00, 0xfff8001fff0000, 0x3ffe0007ffc0000f, 0xff8001fff00003ff, 0xe0007ffc0000fff8, 0x1fff00003ffe00, 0x7ffc0000fff8001, 0xfff00003ffe0007f, 0xfc0000fff8001fff, 0x3ffe0007ffc0, 0xfff8001fff000, 0x3ffe0007ffc0000, 0xfff8001fff00003f, 0xfe0007ffc0000fff, 0x8001fff00003ffe0, 0x7ffc0000fff800, 0x1fff00003ffe0007, 0xffc0000fff8001ff, 0xf00003ffe0007ffc, 0xfff8001fff00, 0x3ffe0007ffc000, 0xfff8001fff00003, 0xffe0007ffc0000ff, 0xf8001fff00003ffe, 0x7ffc0000fff80, 0x1fff00003ffe000, 0x7ffc0000fff8001f, 0xff00003ffe0007ff, 0xc0000fff8001fff0, 0x3ffe0007ffc00, 0xfff8001fff0000, 0x3ffe0007ffc0000f, 0xff8001fff00003ff, 0xe0007ffc0000fff8, 0x1fff00003ffe00, 0x7ffc0000fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffc000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x3ffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffff00000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0], fw [0xffffffe0000000, 0x3ffffff80000000f, 0xfffffe00000003ff, 0xffff80000000ffff, 0xffe00000003fffff, 0xf80000000ffffffe, 0x3ffffff80, 0xffffffe000, 0x3ffffff80000, 0xffffffe000000, 0x3ffffff80000000, 0xffffffe00000003f, 0xfffff80000000fff, 0xfffe00000003ffff, 0xff80000000ffffff, 0xe00000003ffffff8, 0xffffffe00, 0x3ffffff8000, 0xffffffe00000, 0x3ffffff8000000, 0xffffffe00000003, 0xffffff80000000ff, 0xffffe00000003fff, 0xfff80000000fffff, 0xfe00000003ffffff, 0x80000000ffffffe0, 0x3ffffff800, 0xffffffe0000, 0x3ffffff800000, 0xffffffe0000000, 0x3ffffff80000000f, 0xfffffe00000003ff, 0xffff80000000ffff, 0xffe00000003fffff, 0xf80000000ffffffe, 0x3ffffff80, 0xffffffe000, 0x3ffffff80000, 0xffffffe000000, 0x3ffffff80000000, 0xffffffe00000003f, 0xfffff80000000fff, 0xfffe00000003ffff, 0xff80000000ffffff, 0xe00000003ffffff8, 0xffffffe00, 0x3ffffff8000, 0xffffffe00000, 0x3ffffff8000000, 0xffffffe00000003, 0xffffff80000000ff, 0xffffe00000003fff, 0xfff80000000fffff, 0xfe00000003ffffff, 0x80000000ffffffe0, 0x3ffffff800, 0xffffffe0000, 0x3ffffff800000, 0xffffffe0000000, 0x3ffffff80000000f, 0xfffffe00000003ff, 0xffff80000000ffff, 0xffe00000003fffff, 0xf80000000fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfc00000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]]
def NN : ℕ → ℕ
  | 3 => 3
  | 4 => 33
  | 5 => 124
  | 6 => 383
  | 7 => 396
  | 8 => 76
  | 9 => 1
  | _ => 0
def HTl3 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffbe9778c4, 0x91cdcd08683d8fe5]]
def HTl4 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff8d8ea4, 0xf5d57de5e705c1af, 0xe42694a8e0db9f6a, 0xde40a700db9574aa, 0xcfd97b3dcb80cd6d, 0xb7f85001b5e806d4, 0xb11203bfaeeb7f60, 0xae8c9399a44c5db9, 0x97cc153c8b22be1e, 0x88aea016811cb1f7, 0x79ec106e72bbe9e3, 0x6ffb3419660490b4, 0x5f0fd8f559542a59, 0x4fc9d0a94773d2f7, 0x27b9061521711228, 0x190c848f1722658e, 0xfa0c82700242a84]]
def HTl5 : List ℕ := [fw [0x8b93ac988917e000, 0x87c130117fac5f95, 0x7d9565597d80fa31, 0x78b17f3b7820a0d2, 0x77b428947746932d, 0x759d6aaa738fc6fe, 0x71b1d2e170f03a96, 0x6ee3cf9a6e114d16, 0x69e3f19066edf24f, 0x64575a9663ef10ae, 0x63e11e006339ec7d, 0x604f3ab55f2703cb, 0x5d551ec45cd74fab, 0x5bb3362d59411d25, 0x587e245056d3b92e, 0x55f9ab8952c7f23e, 0x517416ee5135d448, 0x4f03d2054bb975a9, 0x4aa75f8549a830f5, 0x492fd09145599d6b, 0x3e096e7f3bfb8108, 0x3503ce8134b011b9, 0x3288c6d130209d1c, 0x2bd8fbe62a551d10, 0x25f43e2925ccd276, 0x230002e51a17e74a, 0x180d0cb117684c09, 0x176762111691af74, 0x13eec0010fd748f6, 0xae71dd008cfbd07, 0x654b8ca047fead2, 0xeda28d00c14249], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xfff4cebeff70f28c, 0xfe0c646cfbe2e2b9, 0xfb896cbef397d0f1, 0xf11c8d62efbb3b97, 0xeb5045d0ea2c1489, 0xe8d5649ae66887f4, 0xdb6a7a99daaf76e6, 0xd83dcfe4d7a7fe0f, 0xd781bf6ed759c84b, 0xd6a152dfd47a9b44, 0xd3194d96d06e7443, 0xd060ca4ccf261e00, 0xcd337755c9162698, 0xc5b96585c0be488e, 0xc06692d4c03a5e27, 0xc031905fc02d81d9, 0xbeb1e10fbe560163, 0xbd5b3120bce654f6, 0xba9343c4b70de012, 0xb6d7ab22b620c111, 0xae8c9399add95ba6, 0xa90e17b5a63c0d70, 0xa5064307a40e8fd6, 0x9ff9669e9fb56b6c, 0x9ee09a359d0fb591, 0x9af7d2db99fe66df, 0x94a0645592839c68, 0x91138a1d8f1ca34c, 0x8e72d99f8e680bae, 0x8d9fac438c6806fc]]
def HTl6 : List ℕ := [fw [0x2454d1a2241ea30b, 0x238901c123158e36, 0x2253f5eb21ed574c, 0x21c92aa321a4d80c, 0x2171d837212bbf01, 0x2074a3b81fb514cb, 0x1f4289611e26932b, 0x1d0a829a1c924d8e, 0x1b47ace51a1f75fb, 0x1a11bf80199b97e9, 0x1923464a173e0af7, 0x16a6134c1686cd6f, 0x1650e78a15a30537, 0x1432d35313e4b9e0, 0x12aff22210c3099c, 0xf8f1ae80f80e1d3, 0xd301d270d1dcdda, 0xc6e84760bacec2b, 0xb2e089d0aca652d, 0x9a50d6d09553994, 0x9331f8a08cfbd07, 0x891e50d07c602b7, 0x7a69d6f06ffc477, 0x6ba3d010664484d, 0x6129bda04e9a0aa, 0x4a0a3250444679b, 0x42bad930426f94d, 0x418609703c53ae1, 0x3204e1d030376a9, 0x284d0ad01b04c4d, 0x7f8a900036554e, 0x204b17001646ff], fw [0x55f9ab8955cc962c, 0x55724b2b55467396, 0x544a1441533ccba2, 0x523f74fb5239aaad, 0x506dc5ad4fabc08f, 0x4f98d6854ed20722, 0x4d6659cd4d2b5647, 0x4c073cc94a18804e, 0x491b8c8d48733f25, 0x48186c1247667e8e, 0x43441d6542bd0d13, 0x41e0fe6941793eb6, 0x40c98b603fc2e030, 0x3ecb416b3e3d183b, 0x3e3309453caa2b7b, 0x3c408a563b9885c6, 0x3b5fb5b739b25032, 0x387cd73337ed0c99, 0x37629c12363e8294, 0x362bf51b360bec23, 0x35ba4c26354eb840, 0x342bfb1b33ac1313, 0x3237b3e931b5fcb7, 0x31584fe63152c4ec, 0x313e05f23084f7f0, 0x307f685e2e5ed8eb, 0x2e5d751b2d21f78f, 0x2c5286ad2bff6355, 0x2bc120af2b0e8260, 0x2abbb5092a093d36, 0x298f1e6c28b14d72, 0x27aaa242274ca41c], fw [0x7c1a42c27b5e324c, 0x7b363b297b25f409, 0x7b194c217a79e1ed, 0x796be69c792e0316, 0x78570e227846a7a7, 0x77febc0977fe4748, 0x779b01f8773d5b0f, 0x76dd414c73811295, 0x7264afa471f14a53, 0x71e877fe71d73e25, 0x715e04746ffc91d8, 0x6ea7dca86de8b516, 0x6dc7e6566c767ba4, 0x6c67ec176b9ed684, 0x6b1027346ae8b94f, 0x690260f16886680d, 0x6840c8a66818e16b, 0x66d448bb661ef8ff, 0x65f171466409f4b7, 0x63d2d82d63b4b3f9, 0x62dbebb8624c7c78, 0x61d5408861a6edb6, 0x61347fa060e5556b, 0x5fa4745f5f37d636, 0x5e6fb6a25e6b88ca, 0x5d8d71fa5ca3d833, 0x5c7afec35af64a03, 0x59d90c6558e0fc0d, 0x58af671a587dfd16, 0x5820b1c05766b7d6, 0x57054a2456a51f8b, 0x569b9fe455ff8198], fw [0xa5540733a40ae658, 0xa3d1419ca3af92b0, 0xa38c6e97a3720683, 0xa2f684aea1774f05, 0xa0526de9a044b1ec, 0x9eee01fd9ee09a35, 0x9e30ce1a9e2d6242, 0x9d6f35cf9c2de20f, 0x9b5f1de69af1df3b, 0x9a201bcc99c12012, 0x99a269b1995e8381, 0x9942b3549889a552, 0x97e67d879740eec5, 0x97238b7e96910054, 0x967f567a9662ecc9, 0x962cb7d9957f05d8, 0x951e902b9403aaab, 0x92523a7b91992c79, 0x904d6d3a9011f941, 0x8f730d748e97382f, 0x8dae295c8c9dc9ba, 0x8c943dfd8ab4a975, 0x8a4a8b5e89d52a43, 0x89c374cb89585e31, 0x8917e000890bb964, 0x88050e3487e3827a, 0x87db543287c13011, 0x870df81e86dcd74a, 0x846d0a52842a0612, 0x82f3d55a82323d0f, 0x7f918f6e7f46ed77, 0x7df871f37dd5971e], fw [0xd3057edcd08d8b0f, 0xd051433cd018b6f2, 0xcef88c1fcdf1e0ef, 0xcc7cd8c1cc70728f, 0xcc1051d9cb90c1de, 0xca5129daca4687fe, 0xc99dabbac926f903, 0xc89657bcc79d18e4, 0xc6966db4c5bdd62e, 0xc431393ec360b101, 0xc316c792c2cc1671, 0xc2bb223fc210d919, 0xc1f989f4c1b708c4, 0xc16d310fc1533a1f, 0xc0f3d45bc066b4a8, 0xbf2c2688bd6e7d05, 0xbd5ce304bd39f5f6, 0xbc5637d4bbe97f8a, 0xbb5bd7ecba6df535, 0xba337857b9c40721, 0xb9a8ad0fb90b416d, 0xb8f3bac9b87f573b, 0xb80f11bcb6026876, 0xb5f5c700b550924f, 0xb3b3bbcfb20d0bd5, 0xb0e62a3eb07a7da9, 0xaf4477f8af05e7ab, 0xaecb0b8dae7b2ab7, 0xae4b1c38ada913c4, 0xac28705eab167a59, 0xab0b05ebaaf9c0aa, 0xa7bec3bca78b4b62], fw [0xffffffffff824f83, 0xff0f9bcafdce924b, 0xfd8b4f47fd3719f3, 0xfce5c085fc306ec3, 0xfc24283af8c4d7d7, 0xf7b9d192f73638b1, 0xf72232aaf707321e, 0xf6bd58bbf6b802a0, 0xf517df34f4b90d9b, 0xf4a333acf3960316, 0xf1f2ae73f1846f83, 0xf009b3c3efcd7966, 0xeea5427cee84a1f7, 0xee83d25eee7a0c63, 0xee017f41edfb21ab, 0xed84a3ceed235c74, 0xebdd735ae8ea0088, 0xe7e35558e5b2dcce, 0xe576866ae3c14961, 0xe397c985e2ac72ef, 0xe17093fee0b07b68, 0xe0164efbdf82f49e, 0xdf71748cdf0b3734, 0xddfbdfe2dad3602d, 0xda801b25da740121, 0xda582911da40a26d, 0xda11c7e2d846c309, 0xd797fb41d78db507, 0xd7742a2dd6fe743d, 0xd66e2f20d55b025c, 0xd4be0936d47de02b, 0xd47c7683d3cbe5ca]]
def HTl7 : List ℕ := [fw [0x2cc4f7142b8da09b, 0x2af912142aba69ff, 0x28c9c41428b7c4c7, 0x27f62c7c27da5c4f, 0x27b6a2ae279a5a2a, 0x26bb8b4526928930, 0x26345c5923a6d8f4, 0x238085912212ee6c, 0x21fe29b7214d6abb, 0x213c916c2120c13f, 0x20e9e37620a664da, 0x1fcbabf01e6d6dd5, 0x1d48597a1aef634a, 0x1ad6ce151a304866, 0x1a11bf8016cbd6bd, 0x15eb021e1597b42e, 0x1499f20e139346de, 0x128414ca12785900, 0x10b741821097388a, 0xff1a9c80fda04a7, 0xf30117d0ef32687, 0xe375f7a0d08219a, 0xcab28e90ba79364, 0xb16c79e0a2d12b2, 0x9edc98f09cde424, 0x926678208ea2552, 0x7305181063f6870, 0x6081a9705470170, 0x494899d03516167, 0x33c99d903144914, 0x235eea9020eb2bb, 0x48044100204b17], fw [0x528a087052522870, 0x5236584351c8a776, 0x51939b6351688db3, 0x50b45cad4fa367dc, 0x4e1530704d1d243c, 0x4cda883f4c73c465, 0x4b45df6a4adb6914, 0x4a87de3f49312267, 0x48881c534874017d, 0x482a773745c1b101, 0x457405b643eaf916, 0x4311b47442bd0d13, 0x4209d520412a4d3f, 0x40ff42c440ba0660, 0x4067c07f3e400060, 0x3d6978303d67381f, 0x3cdbcf633c608cef, 0x3c323a1d3b817b21, 0x3b70a1d23b54d1a5, 0x3a9f4af03a50a038, 0x39d3196038fb0309, 0x38f6d53137064b2a, 0x35acbf4d354eb840, 0x349b804d346458cc, 0x343b91cb3429e018, 0x332c6d9632c6b9b2, 0x3248865432473bab, 0x3190968b313e05f2, 0x3084f7f02f97022f, 0x2f4a6fd92ed560a8, 0x2ecd2b622e5ed8eb, 0x2dbd918a2daba0f8], fw [0x79d9adce79794e64, 0x796be69c79627d6e, 0x78bc1a8177fa8236, 0x77deb20975e7d4f6, 0x74e129c671ffb6a7, 0x71f14a5371cc3b2c, 0x71aed7e5711c4cbb, 0x710aa2e170eed2b4, 0x70ee3930701f11b3, 0x700a523f6e8ef712, 0x6e56d78569fe59db, 0x683975c3670e98a5, 0x66de6c046684a3b8, 0x653ff5dc646076aa, 0x63e3aa98626ecee1, 0x624c7c7862030e54, 0x61a6edb6616823b1, 0x615161a560f3b5c3, 0x60e5556b607a87c3, 0x60321d786024d0f4, 0x5f9591d85e27043f, 0x5cd261af5ca3379f, 0x5bed4d755b1481bc, 0x59d90c6559d239de, 0x5925d4725860e385, 0x57c8abf0578814fc, 0x5719f3ca5613489a, 0x55e97eb355a49888, 0x55333f2254c0b62e, 0x545ae6ac53bb7b80, 0x5394234f5313c0bb, 0x52e25a8952d1f40e], fw [0xa5eb7a6ba468e756, 0xa436e77fa428f821, 0xa3e0b602a38c6e97, 0xa3754f34a228654b, 0xa213774da1cfcd36, 0xa17bf508a121ba1b, 0xa0fb8293a0b51b59, 0x9d466ea69c9c2580, 0x9c84d65b9c69062e, 0x9bde86869ab0e4a3, 0x9a4d33b697c5425d, 0x978439ee96c82978, 0x95e724539407734a, 0x9403aaab93968dd4, 0x935072b8931ce9d7, 0x930aa3a2929a5e23, 0x918b8d15913a67f8, 0x908db4dd8fb9e638, 0x8eadeff58eacfa0a, 0x8da744c58b7176a5, 0x89cfc45f895bb8f2, 0x885f8ccf8841b2bd, 0x87f454e586eda9b5, 0x85d42d6c85a1c6c0, 0x85707db0854d06dc, 0x83979b3e824b9165, 0x801c187e7fdf539a, 0x7f38fb0d7e5c8e03, 0x7e3adf177dfd52ea, 0x7d9066427b5bb210, 0x7b0fd8457a8ab458, 0x7a58e15a7a41cf98], fw [0xd2451df9d239e7f4, 0xd1c18518d1ad7f11, 0xd15504e7cfa32b9b, 0xcf1db2fbce046d3c, 0xcd74506ccbe857fa, 0xc9e4a3d3c93af8bf, 0xc9308ee3c8866e12, 0xc7aea8dbc79d18e4, 0xc7258e24c6e9e0f1, 0xc6966db4c5e335c1, 0xc4cb9321c4511691, 0xc2d66cd8c197a9ee, 0xc0778713c03e2935, 0xbfd5aee8beee2378, 0xbdf115e7bddbb3cc, 0xbb3bc7cfba337857, 0xba0e4105b9fcc0f3, 0xb99235acb96d3b15, 0xb91c13d8b90b416d, 0xb909ebe9b8872c49, 0xb858097ab80340b9, 0xb7af5072b6e2c1be, 0xb62e0071b5b2f103, 0xb27dc094b189c0a4, 0xaff2e269af2964f9, 0xaedbddf8aea3c6db, 0xade22e90ad7b0f42, 0xad032e63ab18d776, 0xaadc8fa3aaa40359, 0xaa781472aa7392ad, 0xa9740deea70f93e9, 0xa6fbbef6a6d5e58a], fw [0xf8b1df8df835bad1, 0xf8119fe4f71d99f0, 0xf6269af7f5a5f43c, 0xf56faff7f4aac25d, 0xf426e44bf3ae92ac, 0xf3318edaf2012e95, 0xf1bc70b3f123c897, 0xf107c920f0800a5e, 0xf062304cf046601f, 0xf02e5199eebe1fb5, 0xeeb614e7ee84a1f7, 0xee700642ee2c1f19, 0xecfc4116eb4cf212, 0xea31aadce955e746, 0xe5b954ffe555b18f, 0xe5556236e4ffa4db, 0xe4972a8ee33af734, 0xe30c0dbde2eff570, 0xe2795ee9e2471141, 0xe231e9d1e10083d0, 0xdecfb3fddeb245af, 0xdea3acf9de654c1f, 0xde508743dddd8f7e, 0xddab9a7fdd8ec30b, 0xdc3b98afdbc22a15, 0xdb6d15e3da68fb7c, 0xda203436da0d9bea, 0xd7d7f081d7c2665a, 0xd7710cecd6bbbb2a, 0xd6af74a1d693a474, 0xd5d5e879d40e1a52, 0xd350243ed324e5ce], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff2a7722fee01e04, 0xfd4b19bdfce16aaa, 0xfc78a3aefc5f8f4c, 0xfbfd2499fbb70b63, 0xfb9b3b36fab33f7b, 0xf8eb6146f8c4d7d7]]
def HTl8 : List ℕ := [fw [0xcb931587c5d83e79, 0xbfd5aee8bd975a24, 0xbd7b41d7b91c13d8, 0xb868dbe5b64d767c, 0xadb03235a228654b, 0xa121ba1b9d61b93f, 0x987c624e93a7603f, 0x93968dd4903e3d6a, 0x8841b2bd819ae050, 0x8076c6d27e6c0269, 0x7c9ec3b47a58e15a, 0x753c310a715375df, 0x6e8ef7126da8363e, 0x69384671605f79d3, 0x5e22e7a559c44774, 0x5464fa355073215d, 0x4f6c762d4aaa5e1a, 0x48e223ec45c1b101, 0x410ff01f3c323a1d, 0x3bdcae0c3b70a1d2, 0x3b54d1a53ab01d5b, 0x38b250a6375dae16, 0x372e8406346458cc, 0x3253f8572e46c7e7, 0x2c1ee7ca204cfd68, 0x1e76457d1d48597a, 0x1bb599a61b8a8f2b, 0x17671bca14dbec9f, 0x10380bb40fda04a7, 0xcd288120a224e96, 0x8ea25520618ed02, 0x355107b00bfa8c0], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfbac0da1f8f8ba37, 0xf8c4d7d7f8119fe4, 0xea7cf62aea31aadc, 0xe9bb5ddfe736754b, 0xd76cb711d53e8be2, 0xd350243ecc47bd1a]]
def NB : ℕ → ℕ
  | 3 => 1
  | 4 => 1
  | 5 => 2
  | 6 => 6
  | 7 => 7
  | 8 => 2
  | _ => 0
def HB : ℕ → ℕ
  | 3 => 0x683d8fe5
  | 4 => 0x242a84
  | 5 => 0x8c6806fc00c14249
  | 6 => fw [0xd3cbe5caa78b4b62, 0x7dd5971e55ff8198, 0x274ca41c001646ff]
  | 7 => fw [0xf8c4d7d7, 0xd324e5cea6d5e58a, 0x7a41cf9852d1f40e, 0x2daba0f800204b17]
  | 8 => 0xcc47bd1a00bfa8c0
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
def PTl3 : List ℕ := [fw [0x112, 0x300092030012301]]
def PTl4 : List ℕ := [fw [0x38204, 0x2204001733100, 0x5310200342030022, 0x2040053100003531, 0x4004020300162140, 0x173410053710002, 0x2040015212003a2, 0x40033342002d204, 0x2a343007532000, 0x1c33100173010019, 0x2040018241005d34, 0x1320300103430, 0x63140001224004, 0x8204004a204000e2, 0x400531030039214]]
def PTl5 : List ℕ := [fw [0x7f104002120100, 0x1330300882040037, 0x2050084352007a35, 0x2014c35000793540, 0x313050074204004, 0xa350008433000167, 0x41006d2050073252, 0x16101001a20500, 0x6435100493150019, 0x3140079203000b21, 0x5000620500622510, 0x58205005a354004, 0x6320005133101153, 0x5000072100016743, 0x48354004735400, 0x9204004625300f4, 0x7210157340003c35, 0x10016632002a2240, 0x283540021354002, 0x3330001d35000182, 0x1400103540048330, 0x3343008d35100, 0xca1040078251011c, 0x205007f10000ca10, 0x1610001602050, 0x493020063341001, 0x600000c420200613, 0x51013535000ab252], fw [0xf4, 0x10300b4204005134, 0x100f410000cfb430, 0xb320300cf63200f, 0x3330001135200cf1, 0x200ca103007f101, 0x54213007a20400, 0x4d21200161040090, 0x332004b340001664, 0x200b720500cf7300, 0x1023540152204006, 0x6252000920500161, 0x300f520500cf740, 0xee343002a33000, 0x16640009a22500cf, 0x101005135100ca10, 0x20136204008f2250, 0x4125200e125200c, 0xf10000ca20400c92, 0x40074315004b350, 0x26251001610200, 0xb8204004d350006a, 0x215002b350008432, 0x12351005d2250, 0x282030004253002, 0xa35000a725100443, 0x2009d20400f8350]]
def PTl6 : List ℕ := [fw [0x6a251004260201, 0x72320009f100009b, 0x100009f105017035, 0x11c331005f3630, 0x9b10500bd10400f, 0xd30200236020130b, 0x2100477530123261, 0x91100009110400, 0x230000130a310091, 0x65100a165200c920, 0x100e036000477540, 0x9b61400cd360006, 0xa261010733200633, 0x4003d36200fa100, 0xb5103003c30400, 0x9a26100f93320052, 0x101003336300c025, 0x200a110400f33310, 0x16a320004d351012, 0x9201005f26101603, 0x5100e93500047101, 0x48100004d33100, 0xee3210052a520068, 0x1000052105006871, 0x300e574100526520, 0x2836100eb331012, 0xd713003f20301383, 0x4000000000048105], fw [0x47354005c33000, 0xe510000477430044, 0x3540126360011e36, 0x3f354003d3540, 0x2310100f7202003, 0xa362012b32000373, 0x6500343650000754, 0x32354002e34000, 0x2f36200352620012, 0x3050004301005123, 0x100bd61200103510, 0xd35200fa102004, 0xc350016a73000006, 0x430022325002e330, 0x2136500bd10100, 0x68603001c365001a, 0x20400a1603001b36, 0x5001936100001020, 0x183540007361001, 0x536500b510400992, 0x20016a7200093351, 0x48000001826100, 0x15351000c34300bd, 0x6520048650001226, 0x2004760300a1a030, 0x526030008343000, 0x7365015520300053, 0x540003354009ba10], fw [0x90350000433100, 0x4875400231020028, 0x260011a100002720, 0x4008236100427540, 0x80325007f352016, 0x3600176360007c3, 0x54002c3500048730, 0x10331005a34000, 0x743540091b10000d, 0x3420071354012060, 0x1006e36500486420, 0x363600007351004, 0x7702000236100426, 0x4300006520066351, 0x751001236100, 0x643610047103000e, 0x225000e30600fa10, 0x4006232500603540, 0x7320005e354001, 0x9231000010100173, 0x13001d3400004226, 0x56316002c34000, 0x631500fa7300054, 0x35400b6305002430, 0x1004c36100303510, 0xfa63100bd713009, 0xf6030049354009b6, 0x200236430109312], fw [0x9f713016a75000, 0x6810300c7324001d, 0x32000c6316001e26, 0x100fa65000b51000, 0xbe204009f751006, 0x8215005265400672, 0x250052753004d361, 0x10300f033001, 0x68261017e305007b, 0x2100048751004863, 0x1000d26100a11010, 0x9f1020068a1500b, 0x2343004275200521, 0x300b93200053216, 0x56225008530100, 0x481010003261004e, 0x2150038312004210, 0x2016620100681010, 0x61350002a36000a, 0x5354003033100a43, 0x5400e5602002c330, 0xa1203012010501, 0x2065300a23650072, 0x340009f351009c36, 0x2009e36500001000, 0x1613400023651002, 0x375200ba20300686, 0x2501893400046361], fw [0xb5101005210200, 0xc924101063250000, 0x1050000653003133, 0x10132400383020, 0x636000a164200b, 0xb3200042103010d3, 0x300000702001f312, 0x1e323016ab2000, 0x4260100a1102014b, 0x3050086350009165, 0x2009fa41009b1020, 0x125000df340001, 0x3351004710000001, 0x400172100001260, 0x13060200ea32501, 0x2d60300b575400e7, 0x365007d33100de21, 0x2634000d53500, 0x93120075260001, 0x336100e035400dd3, 0x6100152020023103, 0x90360008922500, 0xd8354001134000c9, 0x2510081204011a60, 0x200b5643002e3600, 0x23100001330100d, 0x354000233100f03, 0x60015520400b0340], fw [0x5262400, 0x48652016a10000a1, 0x1030042105009f10, 0x40042653009b1040, 0x120100e5751013, 0xd36500ec361012f3, 0x40005210000f3351, 0x91103004774100, 0x3f260017434000a1, 0x100004810400eb35, 0x1004210000421040, 0x601000f362013, 0x1204002e35001323, 0x5200ce340009fb51, 0xbdb54002310500, 0x2365301263520047, 0x652016a740002371, 0x20120b2000bd6420, 0x4275100b9340002, 0xc360009b61300223, 0x60006810500b5652, 0xbd10200d623100, 0x23104002365000b5, 0x751004533000eb34, 0x1004710400023510, 0x9d36100bd100001, 0x930100a1b540023a, 0x3100392200002341]]
def PTl7 : List ℕ := [fw [0x6712000232100, 0x9204001e3500001, 0x316001a751001875, 0x20017742003f2050, 0x49e500006105000, 0xc604000036500342, 0x6000276410017760, 0x1a7540049e0100, 0x18754003a6120012, 0x7410049e40000310, 0x40049504000c0000, 0x36300025306001, 0x2743003d30400052, 0x7000316600027103, 0x1c106001c66400, 0x222400036b600000, 0x3700047370004736, 0x5000600000453650, 0x467420006760004, 0x6640004435400067, 0x5000342500017106, 0x49f40000c76300, 0x176630003000001c, 0x1000011250001c10, 0x50044330000c6030, 0x3d6600012106000, 0xc7650012662002f7, 0x400049f03002f340], fw [0x40260001810500, 0x171040018100000f, 0x365004b360002ab2, 0x14205002b3040, 0x423500049f02003, 0x1a300012104003d6, 0x2001a100002a106, 0x2f1050035b6000, 0x2a66300023010003, 0x652000d354000b36, 0xc365000c7530, 0xb354000a354001, 0xa750002b30500423, 0x70000f2050027106, 0x9365000b27100, 0x1a000001c602000a, 0x370000a240002a10, 0x500083520049f500, 0xc716004b340000, 0xb370000736500063, 0x5400067430012000, 0x44340000c10600, 0x2f720001a740004b, 0x3500005325003510, 0x2f32000062610, 0x4354002a641002, 0x7105001625000033, 0x430037350003e341], fw [0x1cb51001a76000, 0xc20400317540006, 0x6630006762000664, 0x20020365001f3650, 0x452060017340001, 0xa101000ca0400342, 0x300037610003631, 0x6102001e35400, 0x72070027000001c, 0x6130003101000c10, 0x5305002a7420, 0x1b3610034270002, 0x2270004b33000311, 0x6001a3600023306, 0x1a354003166300, 0x19361001a7410018, 0x3540017b20001874, 0x20016351002f7500, 0x153650014325001, 0x3315002f73000277, 0x420012343000c614, 0x12731000437000, 0x113520024350002f, 0x106002f663000c71, 0x5004a27000383600, 0x383500027743001, 0x376003db04001a1, 0x50003765002c260], fw [0x2d354003c36000, 0x176620003102001c, 0x7140017320001776, 0x10036000002b3540, 0x2ab400012b04001, 0xf220001773000171, 0x12661001aa30, 0x18101001710100, 0x4436000293650017, 0x740002c270002935, 0x2836100292710, 0x443500027343003, 0x1000002773200263, 0x650044370002b270, 0x3e250002a10400, 0x3c370000cb650036, 0x752001ca51003575, 0x30036a3000222600, 0x223520045205000, 0xa250003675400357, 0x54001c614003e370, 0x27104000c65200, 0x1ca610006b540031, 0x752001a702002235, 0x4000c10200423300, 0x25370003d100000, 0x3b43002f100003a1, 0x2a000001e351], fw [0x27760000c66200, 0x3837000293700049, 0xf010012102002936, 0x486020049e030, 0x177200047350001, 0xd350000310500402, 0x70001ab600036354, 0x3640003674200, 0x3535400357430006, 0x652000c105003435, 0x40022342002fb400, 0x392700005302001, 0x7b40003336500036, 0x4100037600049100, 0x4b370001860200, 0x46b4000177500002, 0x3020031354003610, 0x5000c10400317420, 0x351050046601000, 0x6104001936000303, 0x54001e3410019370, 0x31030012b0300, 0x3a602001ab540018, 0xb540008350002f74, 0x2000610100222300, 0x423600031105001, 0xe3400049e02002e3, 0x6500423400012b43], fw [0x36b10000f20600, 0x3034000332700013, 0x2500006754003d10, 0x100121050036a200, 0x12660002f760002, 0x2250003a714001a6, 0x52003f3760018a04, 0x18651001764100, 0x1860300233700003, 0x7430049601000d27, 0x2fb2000495000, 0x3e3540041104002, 0xb251000610000003, 0x72003e2400048660, 0x3d741001a10400, 0x3aa61003b3650018, 0x1040046b20000927, 0x1c1040006a610, 0x6106000c702002, 0xa601002775000393, 0x520006661000c101, 0x35702003836500, 0x1210300393500018, 0xa050006613004736, 0x3106001a1030, 0x36620018103001, 0x7103002a64000067, 0x4000003100037352], fw [0x48, 0x740000d260003424, 0x2221001a1060, 0x67530009372001, 0x81060017105001c6, 0x120048100001c301]]
def PTl8 : List ℕ := [fw [0xf65000050100, 0x7410000e630000, 0xe6000007430000f3, 0x10000e510000e320, 0x1060000662000, 0xf200000f5200004, 0x300001050000401, 0x640000040600, 0x4020000f420000, 0x50000001030000e5, 0x20000f5300001020, 0xf610000e54000, 0xe420000e640000f, 0x100000f540000506, 0xe620000e2100, 0xe410000b430000, 0xf6300006610000e5, 0x3000076000006300, 0x5030000405000, 0xf40000050400001, 0xf300000e65, 0xf50000040400, 0xf2100007650000, 0x50200004000000f5, 0x10000e310000f620, 0x6520000f41000, 0xe2000001010000f, 0x430000f640000e50], fw [0xe300000505000034, 0x300007310000e610, 0x1040000f60000, 0xe100000e430000e, 0x4000000000000f32]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 3 => PTl3.getD b 0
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
set_option maxRecDepth 1000000 in
theorem h_3_0_3 : span (Z 3) 3 0 = true := by decide +kernel
theorem z_3 : span (Z 3) 3 0 = true := h_3_0_3
set_option maxRecDepth 1000000 in
theorem h_4_0_12 : span (Z 4) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_12_12 : span (Z 4) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_24_9 : span (Z 4) 9 24 = true := by decide +kernel
theorem j_4_0_24 : span (Z 4) 24 0 = true := @span_join (Z 4) 12 0 12 h_4_0_12 h_4_12_12
theorem j_4_0_33 : span (Z 4) 33 0 = true := @span_join (Z 4) 24 0 9 j_4_0_24 h_4_24_9
theorem z_4 : span (Z 4) 33 0 = true := j_4_0_33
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
theorem h_5_120_4 : span (Z 5) 4 120 = true := by decide +kernel
theorem j_5_0_24 : span (Z 5) 24 0 = true := @span_join (Z 5) 12 0 12 h_5_0_12 h_5_12_12
theorem j_5_24_24 : span (Z 5) 24 24 = true := @span_join (Z 5) 12 24 12 h_5_24_12 h_5_36_12
theorem j_5_48_24 : span (Z 5) 24 48 = true := @span_join (Z 5) 12 48 12 h_5_48_12 h_5_60_12
theorem j_5_72_24 : span (Z 5) 24 72 = true := @span_join (Z 5) 12 72 12 h_5_72_12 h_5_84_12
theorem j_5_96_24 : span (Z 5) 24 96 = true := @span_join (Z 5) 12 96 12 h_5_96_12 h_5_108_12
theorem j_5_0_48 : span (Z 5) 48 0 = true := @span_join (Z 5) 24 0 24 j_5_0_24 j_5_24_24
theorem j_5_48_48 : span (Z 5) 48 48 = true := @span_join (Z 5) 24 48 24 j_5_48_24 j_5_72_24
theorem j_5_96_28 : span (Z 5) 28 96 = true := @span_join (Z 5) 24 96 4 j_5_96_24 h_5_120_4
theorem j_5_0_96 : span (Z 5) 96 0 = true := @span_join (Z 5) 48 0 48 j_5_0_48 j_5_48_48
theorem j_5_0_124 : span (Z 5) 124 0 = true := @span_join (Z 5) 96 0 28 j_5_0_96 j_5_96_28
theorem z_5 : span (Z 5) 124 0 = true := j_5_0_124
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
theorem h_6_372_11 : span (Z 6) 11 372 = true := by decide +kernel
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
theorem j_6_360_23 : span (Z 6) 23 360 = true := @span_join (Z 6) 12 360 11 h_6_360_12 h_6_372_11
theorem j_6_0_48 : span (Z 6) 48 0 = true := @span_join (Z 6) 24 0 24 j_6_0_24 j_6_24_24
theorem j_6_48_48 : span (Z 6) 48 48 = true := @span_join (Z 6) 24 48 24 j_6_48_24 j_6_72_24
theorem j_6_96_48 : span (Z 6) 48 96 = true := @span_join (Z 6) 24 96 24 j_6_96_24 j_6_120_24
theorem j_6_144_48 : span (Z 6) 48 144 = true := @span_join (Z 6) 24 144 24 j_6_144_24 j_6_168_24
theorem j_6_192_48 : span (Z 6) 48 192 = true := @span_join (Z 6) 24 192 24 j_6_192_24 j_6_216_24
theorem j_6_240_48 : span (Z 6) 48 240 = true := @span_join (Z 6) 24 240 24 j_6_240_24 j_6_264_24
theorem j_6_288_48 : span (Z 6) 48 288 = true := @span_join (Z 6) 24 288 24 j_6_288_24 j_6_312_24
theorem j_6_336_47 : span (Z 6) 47 336 = true := @span_join (Z 6) 24 336 23 j_6_336_24 j_6_360_23
theorem j_6_0_96 : span (Z 6) 96 0 = true := @span_join (Z 6) 48 0 48 j_6_0_48 j_6_48_48
theorem j_6_96_96 : span (Z 6) 96 96 = true := @span_join (Z 6) 48 96 48 j_6_96_48 j_6_144_48
theorem j_6_192_96 : span (Z 6) 96 192 = true := @span_join (Z 6) 48 192 48 j_6_192_48 j_6_240_48
theorem j_6_288_95 : span (Z 6) 95 288 = true := @span_join (Z 6) 48 288 47 j_6_288_48 j_6_336_47
theorem j_6_0_192 : span (Z 6) 192 0 = true := @span_join (Z 6) 96 0 96 j_6_0_96 j_6_96_96
theorem j_6_192_191 : span (Z 6) 191 192 = true := @span_join (Z 6) 96 192 95 j_6_192_96 j_6_288_95
theorem j_6_0_383 : span (Z 6) 383 0 = true := @span_join (Z 6) 192 0 191 j_6_0_192 j_6_192_191
theorem z_6 : span (Z 6) 383 0 = true := j_6_0_383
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
theorem j_7_0_48 : span (Z 7) 48 0 = true := @span_join (Z 7) 24 0 24 j_7_0_24 j_7_24_24
theorem j_7_48_48 : span (Z 7) 48 48 = true := @span_join (Z 7) 24 48 24 j_7_48_24 j_7_72_24
theorem j_7_96_48 : span (Z 7) 48 96 = true := @span_join (Z 7) 24 96 24 j_7_96_24 j_7_120_24
theorem j_7_144_48 : span (Z 7) 48 144 = true := @span_join (Z 7) 24 144 24 j_7_144_24 j_7_168_24
theorem j_7_192_48 : span (Z 7) 48 192 = true := @span_join (Z 7) 24 192 24 j_7_192_24 j_7_216_24
theorem j_7_240_48 : span (Z 7) 48 240 = true := @span_join (Z 7) 24 240 24 j_7_240_24 j_7_264_24
theorem j_7_288_48 : span (Z 7) 48 288 = true := @span_join (Z 7) 24 288 24 j_7_288_24 j_7_312_24
theorem j_7_336_48 : span (Z 7) 48 336 = true := @span_join (Z 7) 24 336 24 j_7_336_24 j_7_360_24
theorem j_7_0_96 : span (Z 7) 96 0 = true := @span_join (Z 7) 48 0 48 j_7_0_48 j_7_48_48
theorem j_7_96_96 : span (Z 7) 96 96 = true := @span_join (Z 7) 48 96 48 j_7_96_48 j_7_144_48
theorem j_7_192_96 : span (Z 7) 96 192 = true := @span_join (Z 7) 48 192 48 j_7_192_48 j_7_240_48
theorem j_7_288_96 : span (Z 7) 96 288 = true := @span_join (Z 7) 48 288 48 j_7_288_48 j_7_336_48
theorem j_7_0_192 : span (Z 7) 192 0 = true := @span_join (Z 7) 96 0 96 j_7_0_96 j_7_96_96
theorem j_7_192_192 : span (Z 7) 192 192 = true := @span_join (Z 7) 96 192 96 j_7_192_96 j_7_288_96
theorem j_7_0_384 : span (Z 7) 384 0 = true := @span_join (Z 7) 192 0 192 j_7_0_192 j_7_192_192
theorem j_7_0_396 : span (Z 7) 396 0 = true := @span_join (Z 7) 384 0 12 j_7_0_384 h_7_384_12
theorem z_7 : span (Z 7) 396 0 = true := j_7_0_396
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

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [15]⟩], 16⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_94595__k10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_94595__k10 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (28023253904886552058584117844320277879 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (28023253904886552058584117844320277879 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_94595__k10.upper, PEqualNP.Outside.V_meta_94595__k10.lower⟩
