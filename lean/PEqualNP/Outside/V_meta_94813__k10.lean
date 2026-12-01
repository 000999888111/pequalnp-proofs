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
namespace PEqualNP.Outside.V_meta_94813__k10
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0x1115111515151537) 64) 0x1515153715151537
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
def rowsT : List ℕ := [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 100, 104, 108, 112, 114, 116, 120, 124]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0x1200, 0x4801200001200480, 0x1200001200480120, 0x1200480120000, 0x1200480120000120, 0x480120000120048, 0x120000120048012, 0x120048012000, 0x120048012000012, 0x48012000012004, 0x8012000012004801, 0x2000012004801200, 0x12004801200001, 0x2004801200001200, 0x4801200001200480, 0x1200001200480120, 0x1200480120000, 0x1200480120000120, 0x480120000120048, 0x120000120048012, 0x120048012000, 0x120048012000012, 0x48012000012004, 0x8012000012004801, 0x2000012004801200, 0x12004801200001, 0x2004801200001200, 0x4801200001200480, 0x1200001200480120, 0x1200480120000, 0x1200480120000120, 0x480120000120048, 0x120000120048012, 0x120048012000, 0x120048012000012, 0x48012000012004, 0x8012000012004801, 0x2000012004801200, 0x12004801200001, 0x2004801200001200, 0x4801200001200480, 0x1200001200480120, 0x1200480120000, 0x1200480120000120, 0x480120000120048, 0x120000120048012, 0x120048012000, 0x120048012000012, 0x48012000012004, 0x8012000012004801, 0x2000012004801200, 0x12004801200001, 0x2004801200001200, 0x4801200001200480, 0x1200001200480120, 0x1200480120000, 0x1200480120000120, 0x480120000120048, 0x120000120048012, 0x120048012000, 0x120048012000012, 0x48012000012004, 0x8012ffffffffffff, 0xf0000000000000ff, 0xffffffffffffffff, 0xffffffff00000000, 0xfffffffffff, 0xfffffffffffffff0, 0xffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfff, 0xffffffffffffffff, 0xfffffff000000000, 0xffffffffffff, 0xffffffffffffff00, 0xfffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffffff0, 0xffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xf0000000000000ff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff0000000000000f, 0xffffffffffffffff, 0xfffffffff0000000, 0xffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff000000, 0xfffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffff00000, 0xffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffff0000, 0xfffffff, 0xffffffffffffffff, 0xfff0000000000000, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffff000000000000, 0xfffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffff00000000000, 0xffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffff0000000000, 0xfffffffffffff], fw [0x10924449, 0x1124410924449112, 0x4410924449112441, 0x924449112441092, 0x4449112441092444, 0x9112441092444911, 0x2441092444911244, 0x1092444911244109, 0x2444911244109244, 0x4911244109244491, 0x1244109244491124, 0x4109244491124410, 0x9244491124410924, 0x4491124410924449, 0x1124410924449112, 0x4410924449112441, 0x924449112441092, 0x4449112441092444, 0x9112441092444911, 0x2441092444911244, 0x1092444911244109, 0x2444911244109244, 0x4911244109244491, 0x1244109244491124, 0x4109244491124410, 0x9244491124410924, 0x4491124410924449, 0x1124410924449112, 0x4410924449112441, 0x924449112441092, 0x4449112441092444, 0x9112441092444911, 0x2441092444911244, 0x1092444911244109, 0x2444911244109244, 0x4911244109244491, 0x1244109244491124, 0x4109244491124410, 0x9244491124410924, 0x4491124410924449, 0x1124410924449112, 0x4410924449112441, 0x924449112441092, 0x4449112441092444, 0x9112441092444911, 0x2441092444911244, 0x1092444911244109, 0x2444911244109244, 0x4911244109244491, 0x1244109244491124, 0x4109244491124410, 0x9244491124410924, 0x4491124410924449, 0x1124410924449112, 0x4410924449112441, 0x924449112441092, 0x4449112441092444, 0x9112441092444911, 0x2441092444911244, 0x1092444911244109, 0x2444911244109244, 0x4911244109244491, 0x1244ffffffffffff, 0xffffffffffffff00, 0xfffff, 0xffffffffffffffff, 0xfffff00000000000, 0xffffffffffffff, 0xffffffffffff0000, 0xfffffff, 0xffffff0000000000, 0xfffffffffffff, 0xfffffffffffff000, 0xffffff, 0xffffffffffffffff, 0xffff000000000000, 0xfffffffffffffff, 0xfffffffffff00000, 0xffffffff, 0xfffff00000000000, 0xffffffffffffff, 0xffffffffffff0000, 0xfffffff, 0xffffff0000000000, 0xfffffffffffff, 0xfffffffffffff000, 0xffffff, 0xfffffff000000000, 0xffffffffffff, 0xffffffffffffff00, 0xfffff, 0xffffffff00000000, 0xfffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffff0000000000, 0xfffffffffffff, 0xfff, 0xffffffffffffffff, 0xfffffff000000000, 0xffffffffffff, 0xf0000000000000ff, 0xffffffffffffffff, 0xffffffff00000000, 0xfffffffffff, 0xff0000000000000f, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfff, 0xffffffffff000000, 0xfffffffff, 0xffffffffffffffff, 0xf0000000000000ff, 0xfffffffffff00000, 0xffffffff, 0xffffffffffffffff, 0xff0000000000000f, 0xffffffffffff0000, 0xfffffff, 0xffffffffffffffff, 0xffffffffffffffff], fw [0xa5249892, 0x62498a5249892624, 0x98a524989262498a, 0x524989262498a524, 0x989262498a524989, 0x262498a524989262, 0x498a524989262498, 0xa524989262498a52, 0x4989262498a52498, 0x9262498a52498926, 0x2498a52498926249, 0x8a524989262498a5, 0x24989262498a5249, 0x89262498a5249892, 0x62498a5249892624, 0x98a524989262498a, 0x524989262498a524, 0x989262498a524989, 0x262498a524989262, 0x498a524989262498, 0xa524989262498a52, 0x4989262498a52498, 0x9262498a52498926, 0x2498a52498926249, 0x8a524989262498a5, 0x24989262498a5249, 0x89262498a5249892, 0x62498a5249892624, 0x98a524989262498a, 0x524989262498a524, 0x989262498a524989, 0x262498a524989262, 0x498a524989262498, 0xa524989262498a52, 0x4989262498a52498, 0x9262498a52498926, 0x2498a52498926249, 0x8a524989262498a5, 0x24989262498a5249, 0x89262498a5249892, 0x62498a5249892624, 0x98a524989262498a, 0x524989262498a524, 0x989262498a524989, 0x262498a524989262, 0x498a524989262498, 0xa524989262498a52, 0x4989262498a52498, 0x9262498a52498926, 0x2498a52498926249, 0x8a524989262498a5, 0x24989262498a5249, 0x89262498a5249892, 0x62498a5249892624, 0x98a524989262498a, 0x524989262498a524, 0x989262498a524989, 0x262498a524989262, 0x498a524989262498, 0xa524989262498a52, 0x4989262498a52498, 0x9262498a52498926, 0x2498ffffffffffff, 0xffffffffffffffff, 0xfffffffffff00000, 0x0, 0x0, 0xffffffffffffff, 0xffffffffffffffff, 0xfffffffff0000000, 0x0, 0xfffffffffffff, 0xffffffffffffffff, 0xffffffffff000000, 0x0, 0x0, 0xfffffffffffffff, 0xffffffffffffffff, 0xffffffff00000000, 0x0, 0xffffffffffffff, 0xffffffffffffffff, 0xfffffffff0000000, 0x0, 0xfffffffffffff, 0xffffffffffffffff, 0xffffffffff000000, 0x0, 0xffffffffffff, 0xffffffffffffffff, 0xfffffffffff00000, 0x0, 0xfffffffffff, 0xfffffffffffffff0, 0xffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfff0000000000000, 0xfff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffff000000000000, 0xff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffff00000000000, 0xf, 0xffffffffffffffff, 0xfffffffff0000000, 0xffffffffff, 0xffffffffffffffff, 0xfffffffffffff000, 0x0, 0xfffffffff, 0xffffffffffffffff, 0xffffffffffffff00, 0x0, 0xffffffff, 0xffffffffffffffff, 0xfffffffffffffff0, 0x0, 0xfffffff, 0xffffffffffffffff, 0xfff0000000000000], fw [0xc638e0e3, 0x838e0c638e0e3838, 0xe0c638e0e3838e0c, 0x638e0e3838e0c638, 0xe0e3838e0c638e0e, 0x3838e0c638e0e383, 0x8e0c638e0e3838e0, 0xc638e0e3838e0c63, 0x8e0e3838e0c638e0, 0xe3838e0c638e0e38, 0x38e0c638e0e3838e, 0xc638e0e3838e0c6, 0x38e0e3838e0c638e, 0xe3838e0c638e0e3, 0x838e0c638e0e3838, 0xe0c638e0e3838e0c, 0x638e0e3838e0c638, 0xe0e3838e0c638e0e, 0x3838e0c638e0e383, 0x8e0c638e0e3838e0, 0xc638e0e3838e0c63, 0x8e0e3838e0c638e0, 0xe3838e0c638e0e38, 0x38e0c638e0e3838e, 0xc638e0e3838e0c6, 0x38e0e3838e0c638e, 0xe3838e0c638e0e3, 0x838e0c638e0e3838, 0xe0c638e0e3838e0c, 0x638e0e3838e0c638, 0xe0e3838e0c638e0e, 0x3838e0c638e0e383, 0x8e0c638e0e3838e0, 0xc638e0e3838e0c63, 0x8e0e3838e0c638e0, 0xe3838e0c638e0e38, 0x38e0c638e0e3838e, 0xc638e0e3838e0c6, 0x38e0e3838e0c638e, 0xe3838e0c638e0e3, 0x838e0c638e0e3838, 0xe0c638e0e3838e0c, 0x638e0e3838e0c638, 0xe0e3838e0c638e0e, 0x3838e0c638e0e383, 0x8e0c638e0e3838e0, 0xc638e0e3838e0c63, 0x8e0e3838e0c638e0, 0xe3838e0c638e0e38, 0x38e0c638e0e3838e, 0xc638e0e3838e0c6, 0x38e0e3838e0c638e, 0xe3838e0c638e0e3, 0x838e0c638e0e3838, 0xe0c638e0e3838e0c, 0x638e0e3838e0c638, 0xe0e3838e0c638e0e, 0x3838e0c638e0e383, 0x8e0c638e0e3838e0, 0xc638e0e3838e0c63, 0x8e0e3838e0c638e0, 0xe3838e0c638e0e38, 0x38e0ffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff00000000000000, 0x0, 0x0, 0x0, 0xfffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xf000000000000000, 0x0, 0x0, 0x0, 0xffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfff0000000000000, 0x0, 0x0, 0x0, 0xffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffff00000000000, 0x0, 0xffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffff000, 0x0, 0x0, 0x0, 0xff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffffff0, 0x0, 0x0, 0xffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffff000000000, 0x0, 0x0, 0x0, 0xffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffff0000000, 0x0, 0x0], fw [0xf83f00fc, 0x3f00f83f00fc03f, 0xf83f00fc03f00f, 0x83f00fc03f00f83f, 0xfc03f00f83f00f, 0xc03f00f83f00fc03, 0xf00f83f00fc03f00, 0xf83f00fc03f00f83, 0xf00fc03f00f83f00, 0xfc03f00f83f00fc0, 0x3f00f83f00fc03f0, 0xf83f00fc03f00f8, 0x3f00fc03f00f83f0, 0xfc03f00f83f00fc, 0x3f00f83f00fc03f, 0xf83f00fc03f00f, 0x83f00fc03f00f83f, 0xfc03f00f83f00f, 0xc03f00f83f00fc03, 0xf00f83f00fc03f00, 0xf83f00fc03f00f83, 0xf00fc03f00f83f00, 0xfc03f00f83f00fc0, 0x3f00f83f00fc03f0, 0xf83f00fc03f00f8, 0x3f00fc03f00f83f0, 0xfc03f00f83f00fc, 0x3f00f83f00fc03f, 0xf83f00fc03f00f, 0x83f00fc03f00f83f, 0xfc03f00f83f00f, 0xc03f00f83f00fc03, 0xf00f83f00fc03f00, 0xf83f00fc03f00f83, 0xf00fc03f00f83f00, 0xfc03f00f83f00fc0, 0x3f00f83f00fc03f0, 0xf83f00fc03f00f8, 0x3f00fc03f00f83f0, 0xfc03f00f83f00fc, 0x3f00f83f00fc03f, 0xf83f00fc03f00f, 0x83f00fc03f00f83f, 0xfc03f00f83f00f, 0xc03f00f83f00fc03, 0xf00f83f00fc03f00, 0xf83f00fc03f00f83, 0xf00fc03f00f83f00, 0xfc03f00f83f00fc0, 0x3f00f83f00fc03f0, 0xf83f00fc03f00f8, 0x3f00fc03f00f83f0, 0xfc03f00f83f00fc, 0x3f00f83f00fc03f, 0xf83f00fc03f00f, 0x83f00fc03f00f83f, 0xfc03f00f83f00f, 0xc03f00f83f00fc03, 0xf00f83f00fc03f00, 0xf83f00fc03f00f83, 0xf00fc03f00f83f00, 0xfc03f00f83f00fc0, 0x3f00ffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfff0000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffff000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffff00, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffff00000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0], fw [0xffc000ff, 0xfc000ffc000fffc0, 0xffc000fffc000f, 0xfc000fffc000ffc0, 0xfffc000ffc000f, 0xffc000ffc000fffc, 0xffc000fffc000, 0xffc000fffc000ffc, 0xfffc000ffc000, 0xfffc000ffc000fff, 0xc000ffc000fffc00, 0xffc000fffc000ff, 0xc000fffc000ffc00, 0xfffc000ffc000ff, 0xfc000ffc000fffc0, 0xffc000fffc000f, 0xfc000fffc000ffc0, 0xfffc000ffc000f, 0xffc000ffc000fffc, 0xffc000fffc000, 0xffc000fffc000ffc, 0xfffc000ffc000, 0xfffc000ffc000fff, 0xc000ffc000fffc00, 0xffc000fffc000ff, 0xc000fffc000ffc00, 0xfffc000ffc000ff, 0xfc000ffc000fffc0, 0xffc000fffc000f, 0xfc000fffc000ffc0, 0xfffc000ffc000f, 0xffc000ffc000fffc, 0xffc000fffc000, 0xffc000fffc000ffc, 0xfffc000ffc000, 0xfffc000ffc000fff, 0xc000ffc000fffc00, 0xffc000fffc000ff, 0xc000fffc000ffc00, 0xfffc000ffc000ff, 0xfc000ffc000fffc0, 0xffc000fffc000f, 0xfc000fffc000ffc0, 0xfffc000ffc000f, 0xffc000ffc000fffc, 0xffc000fffc000, 0xffc000fffc000ffc, 0xfffc000ffc000, 0xfffc000ffc000fff, 0xc000ffc000fffc00, 0xffc000fffc000ff, 0xc000fffc000ffc00, 0xfffc000ffc000ff, 0xfc000ffc000fffc0, 0xffc000fffc000f, 0xfc000fffc000ffc0, 0xfffc000ffc000f, 0xffc000ffc000fffc, 0xffc000fffc000, 0xffc000fffc000ffc, 0xfffc000ffc000, 0xfffc000ffc000fff, 0xc000ffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff00000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffff0000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0], fw [0xffffff00, 0xffffff00000, 0xffffff0000000f, 0xfffff0000000ffff, 0xff0000000ffffff0, 0xffffff0000, 0xffffff0000000, 0xffffff0000000fff, 0xfff0000000ffffff, 0xffffff000, 0xffffff000000, 0xffffff0000000ff, 0xffff0000000fffff, 0xf0000000ffffff00, 0xffffff00000, 0xffffff0000000f, 0xfffff0000000ffff, 0xff0000000ffffff0, 0xffffff0000, 0xffffff0000000, 0xffffff0000000fff, 0xfff0000000ffffff, 0xffffff000, 0xffffff000000, 0xffffff0000000ff, 0xffff0000000fffff, 0xf0000000ffffff00, 0xffffff00000, 0xffffff0000000f, 0xfffff0000000ffff, 0xff0000000ffffff0, 0xffffff0000, 0xffffff0000000, 0xffffff0000000fff, 0xfff0000000ffffff, 0xffffff000, 0xffffff000000, 0xffffff0000000ff, 0xffff0000000fffff, 0xf0000000ffffff00, 0xffffff00000, 0xffffff0000000f, 0xfffff0000000ffff, 0xff0000000ffffff0, 0xffffff0000, 0xffffff0000000, 0xffffff0000000fff, 0xfff0000000ffffff, 0xffffff000, 0xffffff000000, 0xffffff0000000ff, 0xffff0000000fffff, 0xf0000000ffffff00, 0xffffff00000, 0xffffff0000000f, 0xfffff0000000ffff, 0xff0000000ffffff0, 0xffffff0000, 0xffffff0000000, 0xffffff0000000fff, 0xfff0000000ffffff, 0xffffff000, 0xffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffff0000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]]
def NN : ℕ → ℕ
  | 4 => 6
  | 5 => 82
  | 6 => 259
  | 7 => 290
  | 8 => 72
  | 9 => 1
  | _ => 0
def HTl4 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xe374535be26317b0, 0xc8c43d9ac34e1c49, 0x8260dd9071725cfe]]
def HTl5 : List ℕ := [fw [0xc568dcc8b20527cd, 0xace29898ac696db4, 0xaae4cd02a8e5a0df, 0xa519f3f7a3f3b204, 0xa15f185fa1124f9c, 0x9f68dae297df60c2, 0x97cbbe6d94f483e0, 0x9232f36d905a5313, 0x8ae7c5d887aae8cc, 0x8750c8c4857b608a, 0x8413eed182446067, 0x7db522a97da293d7, 0x7a446e1f7782ddac, 0x7718023573fb7e63, 0x7155dfd5707d8b66, 0x6e33ef986acb4ac9, 0x6963d9106713d3b3, 0x66363cb463844519, 0x5ab34731594b68a2, 0x55cd75a55032863e, 0x4cc9fe494a0d37c3, 0x47462b5d39bd104e, 0x396d22a4349e90c9, 0x2c574dea269cb623, 0x210eb48a2030fd10, 0x1f6307bd1e6b6416, 0x1db661281db2d24c, 0x17bf380d13796a2d, 0x1365c7d81211f874, 0x107bcdf30fc1b17a, 0x9e1572403bb4e55, 0x2b99d8501f98806], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffd6d153fc6bd493, 0xf5df5055f29c3e1e, 0xf1f86198ef31415e, 0xec46647ce6d05cc4, 0xe035e5f5d90e2c56, 0xd5338526d241237e, 0xd201135cd12ff4de, 0xcd469d05cc125cf2, 0xc8a7c071c77ab57c]]
def HTl6 : List ℕ := [fw [0x3e444e5e39737071, 0x396ccbe738f9e864, 0x3869838c36e8d1b7, 0x35eed8ea348213a0, 0x347add0c33fdf4d5, 0x337183f833704184, 0x311924d030fcea0f, 0x2ceed3072cd0b416, 0x2c05fa6b2bb9ea32, 0x2b87614e28cd6103, 0x28800b13270518ef, 0x24ec5b2922186802, 0x21c76d7f20147fe7, 0x1f468a941d6d3ff6, 0x1c9d02611b6ef0e0, 0x1b3590a81a77f3c2, 0x1a10aae1194ddf14, 0x191f0f6417f0fde3, 0x17b79dab16fb51d8, 0x1619d84815616858, 0x1508665b135ced04, 0x135b01b613494aaf, 0x133681e011f57b4b, 0x10fa457b107bcdf3, 0x105f50ca102a95e1, 0x1002bdcd0d3d608d, 0x9e1572409639db0, 0x8db1c24079f2d3d, 0x6d5d82a05541738, 0x39ed12c034e2fe3, 0x29d205c01dd0add, 0x1b2b6c301a51c61], fw [0x77666083775787cc, 0x773a925576fb850c, 0x769f8a0275d3209c, 0x75644dea74cd12a4, 0x73f9c68073d994cf, 0x73b4ad2071716fa2, 0x6e17726f6db32f21, 0x6cb1f8686aaecda0, 0x6aad232269f3ce06, 0x69475be7681a50f2, 0x67f8ddc266e59648, 0x6619bf8b65bab02e, 0x65838e6f623cbd31, 0x5d7bd5965d374b17, 0x5b7d5a3c59cbd06a, 0x59b7b7d559986557, 0x592eeb795904975f, 0x58ad71de57dd41c5, 0x55b0f87c5300806b, 0x5130a50f511df8a1, 0x508753b150160915, 0x4f6e62ba4ea23333, 0x4cf418d84b72dea9, 0x4aecae0e49853c55, 0x484fa57f478d1d37, 0x4729ae3446002579, 0x45fabf3344b648aa, 0x44934d7a442364ec, 0x43233fe74280c605, 0x426abb4041b1eb12, 0x4107af0b3f9d9ba9, 0x3f2e0dc03f08aca0], fw [0xc3329b6cc1fbfe73, 0xc0489827bfbd6e52, 0xbf6eba91bf3a6e00, 0xbe8f5cd1be55fc99, 0xbdab56d9b98ae5c3, 0xb64a87ddb58d05e8, 0xb540ccd6b38006e2, 0xb2e60f7cb282db1d, 0xb20f12ebb154c99c, 0xb11b6964afb156e3, 0xaf9996edaf2f2261, 0xae3d8c2bac4cf08b, 0xaabf992ea94834ff, 0xa8c923b6a88285ab, 0xa5e01e0ca5a73379, 0xa50b8f0ca3d734db, 0xa13af46fa102f8f6, 0xa0b5449e9d8505f9, 0x999e93a597df60c2, 0x97c2e39997af4144, 0x9547ad21938ad0ff, 0x92f7dff9903dd5ea, 0x8f2eff998f1c3f55, 0x8ca340788b2996f4, 0x8a35557a88d769f3, 0x886b2959886b056c, 0x87a95872876ff83a, 0x87344b9b84419f10, 0x842a401f83da1d37, 0x830bbc507d98a580, 0x7caf5ed97a27f0f6, 0x784da45d783ef27e], fw [0xfc92b218fba088ea, 0xf9bcb821f88139a0, 0xf643956df5c2d32c, 0xf5596392f4d90337, 0xf40176fef372811f, 0xf27f60b6f2399368, 0xf1dbe46ff16d634a, 0xf0d221aff0025769, 0xef31415eef14c435, 0xee4686dbede7b940, 0xeca4eec0ea49c095, 0xe916a8b3e7e5c6ce, 0xe6bf3481e6b3df9b, 0xe3dcb195e25beacc, 0xe21bed36e0b9b141, 0xdeeac2badd3bbe44, 0xdd29f8e7dc8d37d8, 0xdc76bbffdbd62f0c, 0xdb937facdaa0b4ed, 0xd9ba87dfd984a14c, 0xd9426925d915defc, 0xd8f1af2dd846a072, 0xd79b48fdd51707fd, 0xd2dd6591d1f517c0, 0xd1e49633d19bed31, 0xd079aef1cfb3384e, 0xcf52a4a3ced13bce, 0xce3875b8cdd098a6, 0xcd2a1fdccbb8d3b0, 0xca60b5c8c9cd123b, 0xc77f5360c5ded68e, 0xc597817bc54c5f9f], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffbd8717, 0xfef1264bfcde0c3c]]
def HTl7 : List ℕ := [fw [0x369d6b05366fc191, 0x35d25bc1345e5fe3, 0x343115ef3374607b, 0x3353c45b320150ee, 0x313b084030e06ce6, 0x3085a33a2ff0ce4f, 0x2ed7076f2cb436ed, 0x2b9d6d092b0ce33b, 0x28638dea270e0b1b, 0x25bd26a024e700c2, 0x23e78832235e85de, 0x234b100521fbead9, 0x21aaf056214fd5af, 0x1efc283d1c808538, 0x1ba7917d1b56c180, 0x1b19137f19df84e8, 0x193161eb1902923b, 0x1807bf57179b2082, 0x171e89a0166f5b32, 0x15fd5b1f14ebe932, 0x1444e91b133e848d, 0x115dc28210ddc852, 0x105f50ca100e18b8, 0xfe640a40fd94e10, 0xd3d608d0d20e364, 0xb70bfac0b5a8ff3, 0xb1ba94909472087, 0x7cc61ca078531be, 0x782b01407267c34, 0x6b95b0105379a0f, 0x4c422f602348d59, 0x196399a01889f38], fw [0x6bd41f6a6b794aa3, 0x6aa60de96a6cadb1, 0x69d750dd68e7ee43, 0x67dc60996761dac3, 0x659e330565671146, 0x6301c85062204008, 0x61056f686100d9f9, 0x6026eba35ebe184f, 0x5d86f61d5d82e6fc, 0x5d5f586d5d1acdee, 0x5b60dd135b3b64ba, 0x5a543d4359af5341, 0x597be82e58e81a36, 0x56d64a465472160f, 0x5397e632506ad688, 0x505063034f63104b, 0x4f51e5914e85b60a, 0x4db32bce4cd79baf, 0x4bf1aa3c4b72dea9, 0x4b5661804af9ce83, 0x4ad030e54968bf2c, 0x45de420a45113819, 0x4499cb814476d051, 0x442364ec44150001, 0x411678fc40eb31e2, 0x408835a33f811e80, 0x3f1190973eec2f77, 0x3e27d1353df5ad38, 0x3d6af2403cfae7b8, 0x39504ebe38dd6b3b, 0x37d51cf7371f1077, 0x36e8d1b736cc548e], fw [0xa102f8f6a0e67bcd, 0xa0c855c4a0bc27b3, 0xa098c7759f5dce5a, 0x9ee5196b9ea4b1fd, 0x9e813ca99db707ea, 0x9d8505f99d7da7b2, 0x9d6888d09bd9466e, 0x99f36b8797c2e399, 0x94121c95936e53d6, 0x8f5085a68f128270, 0x8effc22c8d653744, 0x8d529a0c8c86c34f, 0x8b0d19cb8a5e96cb, 0x8a18d85189e74447, 0x88e08a7c88baecca, 0x88b7684088a3e8f0, 0x87ffed3087537b11, 0x85781c11840dc2f6, 0x83b1fa158346b635, 0x82ef3f27814658ac, 0x808982717e25f909, 0x7d5094147c92e1b0, 0x7c4eb1617a8ce6e5, 0x7a16729178312734, 0x778ea54e773b0aa3, 0x771e152c769f8a02, 0x76830cd975b6a373, 0x74dfd42174b0957b, 0x73bd17a67280bc20, 0x71b809397154f279, 0x71194a676ebca943, 0x6dcec31a6d96b1f8], fw [0xe09d3418dece4591, 0xdd1f411bdd0d7bbe, 0xdcb8d176db71674d, 0xdad334a5d99e0ab6, 0xd925ebfcd8f961d3, 0xd8d6d082d6c03ac3, 0xd558dd85d2c0e868, 0xd25eed9fd1f9a670, 0xd1d89a97d17f7008, 0xd02295c0cf52a4a3, 0xcf36277aceb4bea5, 0xcdb23557cd3b418b, 0xcb9c5687caa986ce, 0xca60b5c8ca44389f, 0xc68ea4d5c57b0452, 0xc1df814ac02c1afe, 0xbf523d68bf1df0d7, 0xbe239eb1bbb4e2f1, 0xbb9e69edb96e689a, 0xb6c2f416b62e0ab4, 0xb57088bfb5244fad, 0xb4f1cd37b36389b9, 0xb282db1db2665df4, 0xb209caf7b1f295c2, 0xb1ab5e5ab154c99c, 0xb1384c73b11b6964, 0xb0feec3bb0a2593e, 0xb054742baf7d19c4, 0xae73618eae616e89, 0xaab13443a92bb7d6, 0xa5c3a0e3a58ab650, 0xa4ef11e3a14d7243], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfed4a922fe38c419, 0xfd74a934fc3353a1, 0xfba088eafb840bc1, 0xf99f9ed6f96f4254, 0xf864bc77f82f2a5d, 0xf6e6b2b5f5ac4d53, 0xf586ac38f53ce669, 0xf47d5379f21d163f, 0xf0b5a486f03a15ff, 0xefe5da40ef14c435, 0xee2a09b2ed56220c, 0xed014dd7ec887197, 0xea56b2a9e9f364ab, 0xe932f65fe8ef40f0, 0xe8d2c319e889bfbb, 0xe802c738e7c949a5, 0xe3c0346ce1ff700d]]
def HTl8 : List ℕ := [fw [0xed39a4e3dc9c544d, 0xdab6b77cd1dd2947, 0xcf36277acd95b82e, 0xca8d09a5ca44389f, 0xbe072188b2665df4, 0xb1ed4dceb18ee131, 0xb0feec3bb085dc15, 0xb037f702ae44f160, 0xaa94b71aa130f51a, 0xa0e67bcda09faa8a, 0x9d6888d09bbcc945, 0x99d6ee5e88c40d53, 0x87e37007855b9ee8, 0x8129db83806d0548, 0x7e097be07c323438, 0x79f9f56876830cd9, 0x74c356f86ebca943, 0x67455d9a60e8f23f, 0x5ea19b265d6a78f4, 0x5b1ee7914bd52d13, 0x4b5661804add515a, 0x43f882d840f9fbd3, 0x3cde6a8f36e8d1b7, 0x36cc548e36534468, 0x341498c6311e8b17, 0x2af0661226f18df2, 0x25a0a97724ca8399, 0x23cb0b09234b1005, 0x232e92dc1edfab14, 0x1b3a445717020c77, 0x1652de0911414559, 0xd20e36407afe4a1], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfb840bc1f952c52b, 0xf812ad34f6e6b2b5, 0xf56a2f0ff460d650, 0xf03a15fff01d98d6]]
def NB : ℕ → ℕ
  | 4 => 1
  | 5 => 2
  | 6 => 5
  | 7 => 5
  | 8 => 2
  | _ => 0
def HB : ℕ → ℕ
  | 4 => 0x71725cfe
  | 5 => 0xc77ab57c01f98806
  | 6 => fw [0xfcde0c3c, 0xc54c5f9f783ef27e, 0x3f08aca001a51c61]
  | 7 => fw [0xe1ff700d, 0xa14d72436d96b1f8, 0x36cc548e01889f38]
  | 8 => 0xf01d98d607afe4a1
  | _ => 0
def HT (s b : ℕ) : ℕ :=
  match s with
  | 4 => HTl4.getD b 0
  | 5 => HTl5.getD b 0
  | 6 => HTl6.getD b 0
  | 7 => HTl7.getD b 0
  | 8 => HTl8.getD b 0
  | _ => 0
def PTl4 : List ℕ := [fw [0x18301001, 0x13040018331003f3, 0x20002a2430006341]]
def PTl5 : List ℕ := [fw [0x10641003e33100, 0x793150090350002f, 0x3200010743008635, 0x10742002c3310, 0x4433100c9330000, 0x1312006535100013, 0x20075341004b213, 0x10b04009230100, 0x10101000b731000b, 0x63200c0330008425, 0x4000b10000013420, 0x5e3420010103000, 0xb1010012330000b1, 0x400533500070254, 0x6d254000620200, 0x7342002f3150033, 0x250005f254005b25, 0x4005625400d63300, 0x2c351004d254007, 0x8301008130100382, 0x5400d432100ce330, 0x2b301000135200, 0x25254000b1030010, 0x1000007302002921, 0x5001625400142540, 0x12254000f254005, 0x4320000b00000052, 0x5400032540002254], fw [0xe73500086330, 0x4b32400d835000, 0xef630004a320005e, 0x3020010102000b10, 0x2005430500101040, 0xc935000cf254006, 0x530100c725400713, 0x310056320006a215]]
def PTl6 : List ℕ := [fw [0x49265001026000, 0x452650044262006f, 0x3300009210003d26, 0x50088340003c2650, 0xbc330000b206003, 0x9265000135100362, 0x6500ce7420032265, 0xbd361003126500, 0xccb250085206002f, 0x26500c7330006132, 0x60028226000f1030, 0x134100ee33000a, 0x3330002426500bfb, 0x150021265000f100, 0xce100001f26500, 0x1e26500b5b15001c, 0x26500bd360001926, 0x5001d26000182650, 0xb0731001626500f, 0x6340002a26000b06, 0x3200142650013254, 0x13000001226500, 0x11265000e265008c, 0x320000a262005110, 0x5000726500052650, 0x426500a7330010, 0x4204009030400b01, 0x100012650000226], fw [0x66331000f10200, 0x8d2650013102001a, 0x261008a26500bd32, 0x6008826500ba3260, 0xf104008c720008, 0x4262005c34000802, 0x6500af260010e721, 0x5d360007b26500, 0x7b23100082060079, 0x2650008331000533, 0x10077265000fb130, 0x74265006d265006, 0xc265006b265004f3, 0x6200172600067265, 0xff321006626500, 0x51103003f35100fd, 0x331011e350003436, 0x2011e33000622650, 0x10f241005f265000, 0xf651000f65200032, 0x1000572650056265, 0x1310400ce70300, 0xa534100b23300055, 0x265004f260005226, 0x5003331000612050, 0x4f230008132600c, 0xc720004e265004c2, 0x65004b265004a265], fw [0x3430200bc36000, 0xe02650051731003b, 0x36200bc35000ce10, 0x1005163201052060, 0x703610030363005, 0xa10200d626500912, 0x600061206001a341, 0x5a1040041b0500, 0x41632008cb2000c8, 0x265003f331005110, 0x100a734000511040, 0xbfb050013732003, 0x4342004f240000f7, 0x54008cb500013731, 0x10361004110100, 0x9f36100411040120, 0x206008c350000130, 0x1006d340005d3500, 0xae2650001361005, 0x5202009f30400ab2, 0x6500a8265005a652, 0xa5265000f73200, 0xf93300010331000f, 0xb05009e265001310, 0x75360009c2620, 0x51651001521500b, 0x100004f25000013, 0x3100902650004251], fw [0x81360004110500, 0xed26000f93400075, 0x320005531300dd34, 0x4822100483060, 0xa53510020260008, 0xc741010e620007e2, 0x6008c64300ccb30, 0x8c330005332000, 0x3720400a920600e9, 0x3600066361003820, 0x600cc75000516500, 0x13101005a754011, 0xe36000d3100008c1, 0x1005a753008c105, 0x4f341005175401, 0x1db1000602600075, 0x3400004261005a70, 0x20108260005a6030, 0xd3650005e30400b, 0xd305005175200131, 0x30015216000f105, 0x11130200ec60300, 0x1310500b01040041, 0x754008c10000ce60, 0x200f4260010e1000, 0xb12140041752001, 0x3a5400ca330005ab, 0x1500bfa030013630], fw [0x11e3, 0x40008c7400013654]]
def PTl7 : List ℕ := [fw [0x20106001027600, 0x2f351002d741000f, 0x227001e105001a33, 0x2c37000087130, 0x2b7420008100002, 0xa65001e10600422, 0x4001f350000d276, 0x2f250000c27600, 0xb27600087160009, 0x276002a360000727, 0xf36000011020, 0x432070006276002, 0x4331001937000052, 0x72002d6210032360, 0x2c330002b73100, 0x3d360002b6320004, 0x2270003276003d35, 0x1a340001a3600, 0x3c3500002227003, 0x6602003332000171, 0x400323300020750, 0x1265000100000, 0x17106003f207003d, 0x3700023361000027, 0x20033760002b1010, 0x1e7540033730002, 0x13520017a65001e7, 0x520020740001d340], fw [0x36a65002a37000, 0x41b060033a650020, 0xb20000a270002a35, 0x1d227002d1040, 0x1b020008662002, 0xb1040012405002d1, 0x60014270001b227, 0x12e41002b10600, 0x35250003b6130024, 0x2030008101002da6, 0x5001435200476010, 0x20720002ba65001, 0x4260001e7600047b, 0x200012f010021270, 0x28350000164000, 0x12e0300016410018, 0x2210012103001110, 0x2001250300367430, 0x337430036742000, 0x1105001425000337, 0x4100121000012404, 0x12f21001f20400, 0x29207001a3500024, 0x3050038100003310, 0x12f0400447600, 0x13227002d743003, 0x920500081040012e, 0x500082100000201], fw [0x12101001110000, 0x12e040012e510027, 0x3510012f03000874, 0x2001320700392700, 0x8b060012104000, 0x864300111030012e, 0x4300292270020340, 0x337500047b4000, 0x3b1060027303002b, 0x6400008102003237, 0x3234000176410, 0x381060033720000, 0x81050012e5300017, 0x210002207003ba65, 0x12502002723100, 0x12f5100392060038, 0xa650017105000220, 0x5000861400125010, 0x86150031370001, 0x42400012f32000e2, 0x700012f410027250, 0x44a60000110100, 0x3610400126510003, 0x25000331040012f4, 0x2003860200011030, 0x361060020760002, 0x3360003310600111, 0x50012e020032350], fw [0x20101001774200, 0x2010400143310008, 0x6100012f050012e2, 0x1001770100176020, 0x36640001e101002, 0x8360001e10400022, 0x600002700012e42, 0x1104003b60200, 0x2c36000127540011, 0x7430020100000861, 0x3000110600292040, 0x87120012752001, 0x17410001a65002da, 0x2002c3500038a03, 0xf361002c34000, 0x861200087650044, 0x105001b360000876, 0x3000d35200171010, 0x3d3400041106002, 0x1250001273100033, 0x300012f310017103, 0x124020012b0500, 0x3e30700126320011, 0x6210012e32003121, 0x7003b100001e6510, 0x302270012504002, 0xdb04001423000017, 0x430020b400012e54], fw [0x207300028370, 0x411000012e0100, 0x1210500111040001, 0x6650012f54003d33, 0x861600111060, 0x1ea600041716003, 0x73400012f5200207, 0x3100206320011a65, 0x33b20002032000, 0xe204003f2270021, 0x260003a360001e73, 0x1001250000052700, 0x1e632001a370001, 0x2f02000810600337, 0x4000177430036100]]
def PTl8 : List ℕ := [fw [0xf630000e6500, 0xe100000e310000, 0x7430000e510000f5, 0x7410000e500, 0x7200000f20000, 0x40100006210000e, 0x2100005060000e64, 0x5030000e4300, 0x1000000e400000, 0x1030000e320000f6, 0x10000e4200005010, 0xf400000e52000, 0x5000000e530000f, 0x210000f300000640, 0xf31000010500, 0xe6000004040000, 0xe610000e30000050, 0x50000f6500001020, 0x5020000403000, 0xf100000f6200002, 0x6500000000000402, 0xe630000f5100, 0xf320000f420000, 0x5040000f540000e4, 0x1000066500004050, 0xe200000f52000, 0xe6200004000000f, 0x6000001010000f53], fw [0x1040, 0xf430000e54000, 0x1060000f640000f, 0x410000a650000406]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 4 => PTl4.getD b 0
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | 7 => PTl7.getD b 0
  | 8 => PTl8.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 3952 (Sgen 3952 9 xsT PT) NN (idxGen NB HB HT) id poolT s
theorem z_0 : span (Z 0) 0 0 = true := rfl
theorem z_1 : span (Z 1) 0 0 = true := rfl
theorem z_2 : span (Z 2) 0 0 = true := rfl
theorem z_3 : span (Z 3) 0 0 = true := rfl
set_option maxRecDepth 1000000 in
theorem h_4_0_6 : span (Z 4) 6 0 = true := by decide +kernel
theorem z_4 : span (Z 4) 6 0 = true := h_4_0_6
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
theorem h_5_72_10 : span (Z 5) 10 72 = true := by decide +kernel
theorem j_5_0_24 : span (Z 5) 24 0 = true := @span_join (Z 5) 12 0 12 h_5_0_12 h_5_12_12
theorem j_5_24_24 : span (Z 5) 24 24 = true := @span_join (Z 5) 12 24 12 h_5_24_12 h_5_36_12
theorem j_5_48_24 : span (Z 5) 24 48 = true := @span_join (Z 5) 12 48 12 h_5_48_12 h_5_60_12
theorem j_5_0_48 : span (Z 5) 48 0 = true := @span_join (Z 5) 24 0 24 j_5_0_24 j_5_24_24
theorem j_5_48_34 : span (Z 5) 34 48 = true := @span_join (Z 5) 24 48 10 j_5_48_24 h_5_72_10
theorem j_5_0_82 : span (Z 5) 82 0 = true := @span_join (Z 5) 48 0 34 j_5_0_48 j_5_48_34
theorem z_5 : span (Z 5) 82 0 = true := j_5_0_82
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
theorem h_6_252_7 : span (Z 6) 7 252 = true := by decide +kernel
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
theorem j_6_240_19 : span (Z 6) 19 240 = true := @span_join (Z 6) 12 240 7 h_6_240_12 h_6_252_7
theorem j_6_0_48 : span (Z 6) 48 0 = true := @span_join (Z 6) 24 0 24 j_6_0_24 j_6_24_24
theorem j_6_48_48 : span (Z 6) 48 48 = true := @span_join (Z 6) 24 48 24 j_6_48_24 j_6_72_24
theorem j_6_96_48 : span (Z 6) 48 96 = true := @span_join (Z 6) 24 96 24 j_6_96_24 j_6_120_24
theorem j_6_144_48 : span (Z 6) 48 144 = true := @span_join (Z 6) 24 144 24 j_6_144_24 j_6_168_24
theorem j_6_192_48 : span (Z 6) 48 192 = true := @span_join (Z 6) 24 192 24 j_6_192_24 j_6_216_24
theorem j_6_0_96 : span (Z 6) 96 0 = true := @span_join (Z 6) 48 0 48 j_6_0_48 j_6_48_48
theorem j_6_96_96 : span (Z 6) 96 96 = true := @span_join (Z 6) 48 96 48 j_6_96_48 j_6_144_48
theorem j_6_192_67 : span (Z 6) 67 192 = true := @span_join (Z 6) 48 192 19 j_6_192_48 j_6_240_19
theorem j_6_0_192 : span (Z 6) 192 0 = true := @span_join (Z 6) 96 0 96 j_6_0_96 j_6_96_96
theorem j_6_0_259 : span (Z 6) 259 0 = true := @span_join (Z 6) 192 0 67 j_6_0_192 j_6_192_67
theorem z_6 : span (Z 6) 259 0 = true := j_6_0_259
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
theorem h_7_288_2 : span (Z 7) 2 288 = true := by decide +kernel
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
theorem j_7_192_98 : span (Z 7) 98 192 = true := @span_join (Z 7) 96 192 2 j_7_192_96 h_7_288_2
theorem j_7_0_290 : span (Z 7) 290 0 = true := @span_join (Z 7) 192 0 98 j_7_0_192 j_7_192_98
theorem z_7 : span (Z 7) 290 0 = true := j_7_0_290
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
theorem j_8_0_24 : span (Z 8) 24 0 = true := @span_join (Z 8) 12 0 12 h_8_0_12 h_8_12_12
theorem j_8_24_24 : span (Z 8) 24 24 = true := @span_join (Z 8) 12 24 12 h_8_24_12 h_8_36_12
theorem j_8_48_24 : span (Z 8) 24 48 = true := @span_join (Z 8) 12 48 12 h_8_48_12 h_8_60_12
theorem j_8_0_48 : span (Z 8) 48 0 = true := @span_join (Z 8) 24 0 24 j_8_0_24 j_8_24_24
theorem j_8_0_72 : span (Z 8) 72 0 = true := @span_join (Z 8) 48 0 24 j_8_0_48 j_8_48_24
theorem z_8 : span (Z 8) 72 0 = true := j_8_0_72
set_option maxRecDepth 1000000 in
theorem h_9_0_1 : span (Z 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z 9) 1 0 = true := h_9_0_1

set_option maxRecDepth 1000000 in
theorem lower : ∀ t : ℕ, HasCircuitSize 7 fT t → 10 ≤ t := by
  refine prove_base 7 3952 9 fT rowsT xsT poolT NN NB HB HT PT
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

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [15]⟩], 16⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_94813__k10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_94813__k10 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22706260633652148931758518763466855735 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22706260633652148931758518763466855735 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_94813__k10.upper, PEqualNP.Outside.V_meta_94813__k10.lower⟩
