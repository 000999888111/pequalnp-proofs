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
namespace PEqualNP.Outside.V_meta_107813__k10
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0xfffffa88ffcc0000) 64) 0xf000f00000000000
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
def rowsT : List ℕ := [98, 80, 40, 36, 66, 12, 18, 102, 81, 41, 37, 67, 13, 19, 104, 84, 42, 38, 70, 14, 22, 106, 85, 43, 39, 71, 15, 23, 97, 56, 52, 72, 28, 24, 101, 57, 53, 73, 29, 25, 58, 54, 74, 30, 26, 59, 55, 75, 31, 27, 104, 80, 76, 67, 28, 106, 81, 77, 71, 29, 84, 78, 73, 30, 85, 79, 75, 31, 97, 96, 76, 35, 100, 97, 77, 39, 101, 98, 78, 41, 102, 100, 79, 43, 101, 80, 48, 102, 81, 49, 104, 84, 50, 106, 85, 51, 52, 53, 54, 55, 99, 82, 44, 44, 82, 44, 82, 103, 83, 45, 45, 83, 45, 83, 105, 86, 46, 46, 86, 46, 86, 107, 87, 47, 47, 87, 47, 87, 99, 60, 60, 88, 60, 88, 103, 61, 61, 89, 61, 89, 62, 62, 90, 62, 90, 63, 63, 91, 63, 91, 108, 88, 92, 99, 92, 110, 89, 93, 103, 93, 92, 94, 105, 94, 93, 95, 107, 95, 105, 112, 108, 99, 108, 113, 109, 103, 109, 114, 110, 105, 110, 116, 111, 107, 117, 112, 112, 118, 113, 113, 120, 116, 114, 122, 117, 115, 116, 117, 118, 119]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0xac, 0x31c9e9f4f23e0fc1, 0xfe07f81ac31c9e9f, 0x4f23e0fc1fc03f00], fw [0xcb, 0x8d688ea4a3ff041, 0xfffa9d3cb08d688e, 0xa4a3ff000fbf28d1], fw [0xf4, 0x8975d4bbed56b5d6, 0xfdf96acf48975d4b, 0xbe514a554f5e94a8], fw [0x2, 0x40dd55ffbdffffbe, 0x5ab562c0240cc44e, 0xead7bdeba4a95224], fw [0xff, 0xff2222bbb5bfffbe, 0xa54a952fdb600009, 0x994b7bdb6850a142], fw [0xff, 0xffffff444a56b5d7, 0x5ab56adfb6dbbbb0, 0x84631c71a3468d], fw [0xff, 0xffffffffffe94a69, 0xa74e9d306db77777, 0x77bc84249264c993]]
def NN : ℕ → ℕ
  | 2 => 5
  | 3 => 38
  | 4 => 194
  | 5 => 760
  | 6 => 2130
  | 7 => 1342
  | 8 => 72
  | 9 => 1
  | _ => 0
def HTl2 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffd83e98bc, 0xb2957565ad18e604, 0x9db6261a423ccca8]]
def HTl3 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfb33e728fac71fd8, 0xf59cb5c1ee33804e, 0xebd6f8cae93f5674, 0xe45e3469e134ed40, 0xd58ac3d1cf2f010d, 0xce77f911c0ab7486, 0xb2471759a71be344, 0xa2ae3e7e92b1cb19, 0x8784bd5486c677f8, 0x86334eb481d8c4e3, 0x80c603357f5ea82d, 0x7cd4df937abfad47, 0x7736b95970b624e4, 0x608a2b5d57413675, 0x4fef82554c1106a1, 0x4baadc1241d2f24e, 0x2e6d39b224f42e23, 0x1e21c79a1d4aef67, 0x18d601270a406c7c]]
def HTl4 : List ℕ := [fw [0x4c7196314bf7d91d, 0x4b5d981a4b4986b4, 0x477879614745c73a, 0x45c7216c43e88823, 0x41d2f24e4190ddc7, 0x413eb6f440a68111, 0x3bc2eb133b779fb1, 0x3a2fc77f397ad7b5, 0x37d33ffb3579734c, 0x34bb2df034123644, 0x31fb6c8f311ee97b, 0x30c0d343302bfa86, 0x300c27cd2fcd7adb, 0x2ecff34e2ebab92d, 0x2e0fce922d5500c9, 0x2ac9958b2a5037dd, 0x28b4633f2854b67a, 0x267cddf12565fe93, 0x252b6f51250d4067, 0x2193d497216555cc, 0x1f3620e61f0ddd5e, 0x1eaadadc1cd66e6e, 0x1cc505a21c7cd3f5, 0x189204321282a5da, 0x126e7b2210fa9e6e, 0x100b5d0a0ef4df79, 0x93c20da091e0256, 0x91b0a3e08a7689a, 0x6875b0d061c9f49, 0x5564e6904811d47, 0x30d73d2028bf106, 0x1ff230e01ae63ce], fw [0xab38af37aa7a0bc0, 0xaa0d4470a9bbc664, 0xa8d3e6c6a8711c99, 0xa64be6a9a40fe96d, 0xa3916bb9a278fa20, 0x9fdea1b49c283646, 0x9a2c07c599c3dbcd, 0x98857b0c93db7056, 0x93ab735092f6fb40, 0x9252ea6192055e39, 0x91d706e29170a5f9, 0x8ea181148d6c65de, 0x8b3bf588846ab2d9, 0x81416bb07f3c14bf, 0x7e7525a57d2ba448, 0x7d23b7057c80d9c1, 0x7c73f713747f0927, 0x739983b97207e5e9, 0x71809ef26ee624b8, 0x6c4fa06166f1024b, 0x665cf9f264de94c4, 0x627515415e8cd8ca, 0x5d3805715c94ce8a, 0x5bd29b205ac7738e, 0x59c676c259b8a41a, 0x57f50dfb5669829a, 0x566207dc5652066c, 0x5582d87755637ca2, 0x544d2360537e87b2, 0x525ea6f751784c03, 0x50a2f4764e907ce5, 0x4d1074514cf57089], fw [0xfb8cda34fabff438, 0xfa805016f87b1838, 0xf78d6631f60c3718, 0xf4f69248f46266e4, 0xf33e1eb3f27b7bec, 0xf1b7c96cf11916e1, 0xf0c93fa2efc7a841, 0xed215507eb92737e, 0xe9793062e8ccbffa, 0xe4b5a9f2e16422f7, 0xe14b52c8e1096e37, 0xdff803e2ddb35e45, 0xdc61efa5d933b43d, 0xd92c9dc3d7d6b6d6, 0xd714441ed6d69e2b, 0xd4cb4ed9d3441275, 0xd2fa7089d0af12a1, 0xcf2bd097cdd50c0f, 0xcdcd531ccd67ec2d, 0xcc92319ecc06c1d6, 0xcb3fa55acaadb249, 0xca1d987bc8c5e450, 0xc760ddb3c73dc550, 0xc6d20ee6c6770738, 0xc6620dadc5a38cea, 0xc31d38e7c05e308e, 0xbd7f28e4b9ef75f5, 0xb83c316eb835226f, 0xb49446d3b3de407a, 0xb015fd50ad4002dd, 0xac96a34dac289bbe, 0xabdf6a0cab72e11c], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfd3844bffbf589d0]]
def HTl5 : List ℕ := [fw [0x18c1d0ea1839a721, 0x17cda58a17901e11, 0x170b02c316bfd52b, 0x168f2d86163726e3, 0x159731b91558c679, 0x1546bd1a14a594b2, 0x1451afea1424b95c, 0x1410dc721389ab15, 0x136b7f39132252a8, 0x12de7950121b24cf, 0x11aaca47112d1d05, 0x110e50f9107be3fa, 0x104b7d681021fa55, 0xff738df0f18df45, 0xd5fdab50d15e784, 0xc67a28f0bc893d7, 0xb93c8550a95e1de, 0xa75a7aa0a4db7af, 0x9656562094530c9, 0x8a1b89c0879d567, 0x7d4fe2e07c7827c, 0x7bb2cba073b3293, 0x713baf806852f64, 0x61a819505e9c3f3, 0x5b5196e0579fb7b, 0x50ac039045e3892, 0x3c5bad203c17a84, 0x3809a6102874811, 0x2653321025ecafc, 0x249cc1901733daa, 0x12dd77500f38faf, 0x86fc8b00583615], fw [0x2ed7734a2daa9110, 0x2d5790cf2d378002, 0x2d22ec6a2cee28c8, 0x2cade39f2c91145d, 0x2c8058702c7939fe, 0x2c71c8e02c6fa729, 0x2c69db9d2c390a50, 0x2b741d3f2b273652, 0x2a0f61b629e5d53b, 0x2965344428bf953a, 0x28090cd1279cfaa4, 0x278bf02c27856a39, 0x27751251273d7155, 0x25b7116524dfa705, 0x24a0c1282487f18f, 0x24802faf237a14a4, 0x22b1323a21c7cb96, 0x21a1a343218c8d23, 0x20c6c38a20339f5c, 0x201c610b1ffc9be1, 0x1fef0ddc1f4f7b0f, 0x1f0fd6ed1e390a2a, 0x1e2509f51e240461, 0x1de0312d1d682030, 0x1cd66e6e1ccd541b, 0x1cb42bb81c8d5831, 0x1c78a2431c641246, 0x1c2a79411c12b6a0, 0x1c10be931bfa5f62, 0x1b637e911b36affb, 0x1b0ac62f1a445659, 0x19b05ab41986191f], fw [0x42cc94ec429ad5ca, 0x4277499a419e3a11, 0x4191b791417b378a, 0x4165f540414b82d1, 0x412ec6d040ebb138, 0x40b6ca9140772eb9, 0x3fe80a8e3fb05b8a, 0x3f835c453f655bf1, 0x3ee1d0f53eb47c98, 0x3ea36ad13e76d227, 0x3e5bfa633de22b72, 0x3dc0380d3d5d753e, 0x3c96370c3c4f631a, 0x3be7843e3bdc435a, 0x3b611bd63b0b82b6, 0x3a88f2a93a00ae27, 0x39964cb1397ad7b5, 0x385f5c023858e8f5, 0x384b540f37c7183d, 0x370f266037029c10, 0x36e4dd5e369ffd9f, 0x368d23f335f8096d, 0x35f5a57335ea0d86, 0x35608a11350d37cc, 0x34f5dd1534c9cd1b, 0x34705ca93454c4b2, 0x33aa9f363385776b, 0x32b7e20c329eefa2, 0x325f68d131c3b7d1, 0x31139b8130a607f4, 0x305619183038043b, 0x2fa730c52f0cd252], fw [0x57b74131578c5d13, 0x56e1b42156c89cbe, 0x56ba6770568af361, 0x56850a365665d291, 0x56426bfa55f52e64, 0x55e66f2d557caf77, 0x55355b2a54f1207a, 0x54d8d45e54bb8158, 0x5494f12f530b5104, 0x523c1389521471f4, 0x52049f6551e4879b, 0x518d708f51473ac8, 0x5120d7be510f2caa, 0x510884444f95dce8, 0x4f81366a4f51fbfb, 0x4f4f82404f24c64c, 0x4f12c9b74e243fed, 0x4df168d54d9a4552, 0x4d32a2e64d05d1aa, 0x4c9deaa64bedf24d, 0x4aef3cec4ab8db42, 0x4a87d79c4a83b504, 0x4a715e094a3451f1, 0x4a057228499cc739, 0x4980f13f49722c5d, 0x490a006548931e6c, 0x480b927347e87c6d, 0x47bc46a8475e1c71, 0x46ef734146998283, 0x45e4e92945c77aea, 0x447889f944197b98, 0x439d64304365ee57], fw [0x719ffb237155746c, 0x70d8624370c0d0a2, 0x6f710aa46ec781f1, 0x6ea412166e68d61e, 0x6e24546b6db0fdb8, 0x6d9295a56d5d0af7, 0x6c0800336bdaebc8, 0x6b9aab036b7b5029, 0x6b6cf6736b532720, 0x6b45c3226accd574, 0x6aaf531d6aac68b5, 0x69f87cf169d18c62, 0x69a4fd34679ce168, 0x6782560666ace1fe, 0x6620649965ce3dc6, 0x65c11eee65a8da01, 0x650d66a464efb53d, 0x64b5c440644c6ca2, 0x64012b736293b1de, 0x61f6cd8261e1320c, 0x61d2f6726174fae8, 0x617368f861596282, 0x61322988605271e5, 0x5fe26f875e7eed06, 0x5e6739cc5d9a64de, 0x5cca3c235cc9c642, 0x5c8627755bd3eab6, 0x5b4ffafd5b32c67f, 0x5ac22c9b5a7852a0, 0x5a73bdc0597a5c80, 0x58f9bb0c58d9747b, 0x5862af9257f50dfb], fw [0x872153bb8712b4c2, 0x85d77acf852ebd5d, 0x84d6354e83b4aa11, 0x831c5f9c82d20286, 0x82ca8af182c004d1, 0x827a1d1d819e64a0, 0x8160855e8124555c, 0x808d1424806221f2, 0x7f56fa607f328365, 0x7e6a4a7b7e3a8b98, 0x7d9f4e427d72a9aa, 0x7d24279a7d20868f, 0x7d1b30a77cbbc52e, 0x7c8494cd7c57e206, 0x7c2acfb67be3d5cd, 0x7bd856367bc9c207, 0x7baaa2047af9096c, 0x7a5721ae7a460b31, 0x7a12784a79f30374, 0x78eec4d178b53e8e, 0x78649a11782cdf4b, 0x7760b8f076c30c5f, 0x76a7024b769bd3ee, 0x7607d2d57588101e, 0x75650236755f4ee6, 0x75327b48750423d5, 0x74fb467b74ce1d77, 0x7484a9bf7456c3a5, 0x741c862a73ff4eb7, 0x737060237324e70c, 0x732003b77243353f, 0x71fe9a8671c66dca], fw [0xa030d4c6a00f643a, 0x9fc91d2c9f3f604f, 0x9f0dccd99ebdf59a, 0x9e4e2d229dd714d2, 0x9da498b19d6cdd1e, 0x9cbbb9719c6e5f84, 0x9b52a6299b205070, 0x9b160aff9a8cce86, 0x9a7ee92199d20db0, 0x9988c57199872976, 0x9914bac798290a8b, 0x9812e492976de65a, 0x9749bf83971acc1f, 0x97195bd196c175f2, 0x96867f50963f2ce0, 0x963cc8e6961025c4, 0x95954965956ece0f, 0x9508ba439419f71c, 0x9375ab8a92e61315, 0x92a1c0ca920e91f4, 0x90917760907f27ae, 0x904f92cf8fb4074e, 0x8f5af6fb8f4008c0, 0x8eeadfdd8dffc05f, 0x8d97c5cc8d3711a7, 0x8c28cb968bbc9059, 0x8ba8143d8aec80c4, 0x8ab566068a9caf54, 0x8a9123708a53e940, 0x88cd93f988a6b819, 0x8872c25b87df0a2f, 0x87c6963787b5f0bd], fw [0xb43019e3b3c741da, 0xb36109b7b35b85d9, 0xb2e3b937b2ddd045, 0xb275d33ab25b9567, 0xb2316e65b1d21599, 0xb19d38e5b167fb31, 0xb0aa1d16b080a6f9, 0xaff3d901afede8d1, 0xafe15b35afb01567, 0xaf875916af795d45, 0xada58813ad0a0a3d, 0xac914ecdab6f8836, 0xab4205c8aacad877, 0xaa8dce9caa7b7564, 0xaa537bfeaa4e6a8f, 0xaa0618d0a9d5b23e, 0xa9c814b2a97689dc, 0xa8da41dfa8b4aa30, 0xa875060ea83d5c61, 0xa82f9fe0a81f894b, 0xa7c13cd0a7642746, 0xa73696b4a6ff7570, 0xa6e0bc2da6d5ecc5, 0xa66fce30a615771d, 0xa60e9e5da59e9b6b, 0xa51c6303a4c39cc1, 0xa41607d3a400ed10, 0xa37a570ca333a62c, 0xa30dfefba201f110, 0xa1ab9456a19ce65c, 0xa0fdee04a0e5e68c, 0xa0b04488a04b57f8], fw [0xccc2377ecc0b2a35, 0xcb8ce695cb650ff9, 0xcadf361ecab9bb95, 0xca7a3c86ca7189e8, 0xca4ce643c981c248, 0xc97e027fc90c35e2, 0xc90855c0c8bcb531, 0xc89f703fc87d20ed, 0xc8212207c7858d8b, 0xc777f7acc754b546, 0xc700d5d2c6cd79ae, 0xc60f37e3c5087d98, 0xc4ad3fa6c39cf1fb, 0xc2dad551c2019b6e, 0xc1e7d2cbc1c8ca6d, 0xc1b49fb5c15959a5, 0xc0f90674c0f8fecf, 0xc0775bcdc0693daa, 0xbfed42ccbf3e3271, 0xbf37b3f6bf32eab6, 0xbeae5d3fbe9b03a2, 0xbd7f28e4bbf71344, 0xbb06b82bbabae133, 0xb9cf9825b98e1b6c, 0xb933d1bab8a9ca10, 0xb86426e9b83c316e, 0xb7868212b69c1e8d, 0xb6668db4b600bd61, 0xb5d54384b5ad94c3, 0xb562c3dcb4ff99a2, 0xb4a51eb5b49c72fc, 0xb49446d3b4649852], fw [0xddb9cd1ddd84bebf, 0xdd6b4b0ddd3b8f2f, 0xdccbb840dcc4a941, 0xdc8cd816dbb6da41, 0xdb4bf97fdaddf5c0, 0xda95446fda09838b, 0xd9f5963ad9e25e01, 0xd9ca747ad97c3787, 0xd8a18449d88e68c3, 0xd86dc74cd85adeb7, 0xd8043097d79adb0d, 0xd790c98cd709bd9b, 0xd6ed59d4d674016c, 0xd631a6e5d5f24594, 0xd5b2279ed5a67259, 0xd5a2ea0ed51540ea, 0xd4c61454d4ac2326, 0xd4a58422d47193e4, 0xd45364fad411299a, 0xd2e6f94dd245bdf9, 0xd1f57741d1962180, 0xd151db19d129a196, 0xd127f832d1262a1f, 0xd0d4832ad0b82290, 0xd07528c3d0399102, 0xd0251dc7cf2bd097, 0xcec9d71aceaff991, 0xce5401f1ce4067a7, 0xce225799cdf8212b, 0xcded1f4acdeb7972, 0xcdb93bdacd636d98, 0xcd2ad6d9cd029351], fw [0xefc7a841ef5c801e, 0xef4eb970ef085ec8, 0xeead1f4dee65aedf, 0xee09d236ed556b22, 0xed4789eded44818e, 0xed08efe3ecb36e9f, 0xecb32cacecab2559, 0xec76ab7ceb5029d7, 0xeb1b7189eb1202b3, 0xeae3d2c7ea7b4a8a, 0xea40b424ea3313bc, 0xea242401ea1679f1, 0xe9f50965e9ed5e9c, 0xe964e427e9575c19, 0xe9393609e8f4f543, 0xe8eddb8ce82d0d95, 0xe8247d72e80db9aa, 0xe8066b79e7d505f9, 0xe7acbfb9e6767cdf, 0xe61e9e42e59c6ab6, 0xe577ba27e4e41b6d, 0xe439856be40fb645, 0xe2f815dbe2a61d92, 0xe258d345e20a65f7, 0xe206ec37e2039810, 0xe1d0c6abe09db80f, 0xe034c2b1e0300b41, 0xe006f7d6dfd8804d, 0xdfd83be5df8fb483, 0xdf139f6edeb58936, 0xde00ddc0ddf451c1, 0xdde671b5ddcc461a], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffcbdabcff9b4c0f, 0xff486907ff32018f, 0xfe93cc00fe821827, 0xfdd6a178fdb40091, 0xfd5036a2fd3ea3fd, 0xfd0e74d1fd0e3d6b, 0xfc8532d8fc663da8, 0xfc60f042fc393d90, 0xfbd196f3fbb7bac4, 0xfb4554dbfb3dfdb0, 0xfafbb2effad3f1f9, 0xfa9e62e1fa664c24, 0xf95ad5abf93c4a09, 0xf91eeaccf84f09a2, 0xf8053152f7805010, 0xf745399bf728e845, 0xf6fa634ff6ce93ba, 0xf6cda2c3f65d533f, 0xf5587735f4de43e1, 0xf4c1efb5f4aecf3f, 0xf4611a8ff40c7f5c, 0xf3ebbdfbf3be7a57, 0xf3bb5769f35503db, 0xf347ef67f2d3b46a, 0xf2a4f08df25cd9ee, 0xf255b567f21629be, 0xf1dd3e16f1a6e1fb, 0xf11916e1f0087be0]]
def HTl6 : List ℕ := [fw [0x64515ff06330563, 0x61dfee6060e3099, 0x5e9c3f305df02fd, 0x5b25e6505b0f9b1, 0x5abf72905a6ab6e, 0x599abbc05876608, 0x58160650563dc55, 0x561969e05544a40, 0x50aa93204e50c16, 0x4d66a1904c44988, 0x4bace5604af1d68, 0x4ae35ec049d068c, 0x49baf410481cf7e, 0x47b7fc2046eada5, 0x439e34704374512, 0x42069ed041f3b5a, 0x41213f803c06319, 0x37c89c10360bc96, 0x315c11a0312425e, 0x30ab3150306c9d3, 0x305bfae02e0d02e, 0x26225a1025bccf1, 0x24faa030228d004, 0x21cb7ee02129707, 0x20e93410206142f, 0x1cd825f01526b61, 0x14d16eb01417861, 0x10006fc00f4bf97, 0xf34c3f00dac211, 0x8d5f60004ea8dc, 0x3f84bb0018657c, 0x12e023000927ec], fw [0xdc988a50dc5119e, 0xd8342f50d80a5a2, 0xd76c43f0d6b15b9, 0xd4d18060d4ce158, 0xd41b6a10d3ce5cd, 0xcea57d60cbdf4e1, 0xcbc946c0c95f250, 0xc88c9180c83e8f1, 0xc7ea8310c73a2fe, 0xc6b2d540c5befc4, 0xc4e1c6b0c0a4313, 0xbfc51d70b60d0c1, 0xb5a66e60b46ee92, 0xb2068610ad6940a, 0xa9d3b980a6a71a1, 0xa66ccb00a6550cd, 0xa58e6c80a3cb53a, 0x9d20916099d7869, 0x9926abd09535e69, 0x94cb73609409c17, 0x9277c7709201944, 0x917441508f4a39c, 0x8c2959708bca89c, 0x8b6e2930877b148, 0x86e473d086873b8, 0x85a19fa081f9913, 0x7fbb47f07985a48, 0x7879cb207503a00, 0x74d5d4f073b3293, 0x73464b60722daba, 0x71e769f06f3a9dd, 0x6d281ab06502068], fw [0x15361c6b15338d99, 0x151a5b9a14c62b3b, 0x14b0edd714aec86d, 0x14a3b6a114a197f6, 0x1499d494146a980f, 0x14368ff21426ffb9, 0x1410dc72140b9069, 0x13fbe8d813f7e42e, 0x13de404713cf02b7, 0x13bc7caf13b9b2b2, 0x139d8ff9138ff43f, 0x137a13991359f9c4, 0x132ea6c1132cf72a, 0x132b9d8a132252a8, 0x130a93fb12dd4171, 0x12dc640f12b2ae22, 0x124fb1f21236386f, 0x11ed9aad11d9d676, 0x1191daea1170ba31, 0x1142f5761133b7e6, 0x112b415f1116996f, 0x1106325310e66cd4, 0x10bec1e510bb1f80, 0x10a9f424109ff6d8, 0x108867d61055d627, 0x103c650a101d0adb, 0x10064af20fdb1e16, 0xfd5e8040f73aa9c, 0xf4e187a0f0ad161, 0xf04385f0f03f4f7, 0xeebf35d0e95a135, 0xe2c74430e172f8a], fw [0x1befa25e1bbb88b6, 0x1bb4f1401bb3b1c1, 0x1ba5b3b01b89ea26, 0x1b874b9d1b4080af, 0x1b32c4ed1b16054e, 0x1b100acf1aff3744, 0x1aecda161ab31b0b, 0x1ab2c7391a5107a2, 0x1a4e46af1a3654f1, 0x1a12fa0c19cbbc58, 0x19b7234619947e79, 0x196e9a1c1950a521, 0x193e5616193a791a, 0x1926b5c9191b9b7c, 0x190c5dec18f97806, 0x18ad241c18ab637f, 0x189c0633188cc8a3, 0x1888261d1857ca15, 0x1839a721182f8efc, 0x18268936180dacd0, 0x17adc7cb179046af, 0x17878e2d178572e3, 0x174c517e17347764, 0x16e3b29916c40f80, 0x16ba2d9516a5b095, 0x1686f7601666e6ee, 0x165e402715f91dde, 0x15e514ea15ad7940, 0x15a1026d159ab208, 0x159731b9158df898, 0x158d1e80155d2915, 0x15487219154220e8], fw [0x22fb457222cc8341, 0x22c2d36f227bbeb9, 0x22799bcb2251e73d, 0x21d3651421b862a8, 0x217d5b7d216685cf, 0x21441865211d4783, 0x2114b9af210c9262, 0x20f077192072675a, 0x2069159720504c0d, 0x2035d59c200d1397, 0x1ff3507e1fc3ecbb, 0x1f8db4831f856b86, 0x1f7c32791f6378d0, 0x1f39052d1f1cff01, 0x1ef1a9071ecd183b, 0x1ec6340b1eaf8055, 0x1e9310e31e8ef3a0, 0x1e6c469b1e5da859, 0x1e390a2a1e315613, 0x1e01ae6f1de5c84e, 0x1dcf073e1dc0f68b, 0x1dae71a31dabf972, 0x1daa07ac1da5bf81, 0x1da5b8951da36310, 0x1d84e6d81d6a7903, 0x1d51087d1d41024e, 0x1d2d04ff1d24122f, 0x1ce4f5371cd8ba3d, 0x1cd7242f1cafcb08, 0x1c77699f1c6cc9a6, 0x1c5d8c161c59abd7, 0x1c52ed711bfd961d], fw [0x2b675fa22b18dd92, 0x2b0fe69f2ad7c2c8, 0x2aa49b892a895e64, 0x2a794ac52a725459, 0x2a6cf93129fbdda2, 0x29d1d1b729a89cd1, 0x299a470b29961acb, 0x297c3e96295636f6, 0x2917f08f28edbf64, 0x28de426528d857c5, 0x28b5ad9628b33b4b, 0x285541a4284850ec, 0x28401d9128373874, 0x2827348828072e42, 0x2802665727df6d82, 0x27d8d32827d31b16, 0x27c2f01627927412, 0x277d7f652763d33a, 0x26fedf7426e37ac9, 0x26d7ccda26835a92, 0x2675846026595009, 0x2644eca1262c0b6c, 0x26219543261a8d85, 0x25fa1a2125d9ad62, 0x25ac91d925a4c2ee, 0x256528242525c19e, 0x24e94b8724e7bce7, 0x24612a3624416b13, 0x242b549f24008fa3, 0x23dcd87023cf60eb, 0x238444dd2362aac2, 0x235404de2328ff42], fw [0x3297ee17328e7321, 0x326de55532504be0, 0x323d7241319b907b, 0x3113e74d30f72961, 0x30f2e20030c6b87e, 0x30bf40e930b0fdcb, 0x30af7ec6308c9393, 0x307d833e30392fb3, 0x303168823027399e, 0x3021f7002fffcae9, 0x2ffb62242fe95aab, 0x2fd640942fb8edb6, 0x2f887fe62f714ff9, 0x2f3c3e322f2c9364, 0x2f283b6c2f2357bf, 0x2f15aafc2ef42cc3, 0x2ef0f15d2ed8bd3f, 0x2e7dc0a72e3e0ad4, 0x2e2d53de2e21a6d8, 0x2e19c83e2d78516a, 0x2d313f6e2d2bdf33, 0x2d27395d2d20dab9, 0x2d0af8bb2d03517c, 0x2ceef4df2c7dd4d7, 0x2c5f00732c4a63a3, 0x2c48a8fa2c2f4190, 0x2bdfc7672bcab965, 0x2bba0bc72ba341ca, 0x2b94f4592b94043a, 0x2b87d8c62b792ba4, 0x2b769d322b741d3f, 0x2b73a2962b70f44e], fw [0x38aa1bfe38a0f3da, 0x38a0a2dc389fee57, 0x38924d863891654c, 0x3885d96838516c47, 0x384b540f3838b7b5, 0x3813b89137efca22, 0x37ec75f337e22748, 0x37e1680337e0465b, 0x37cec44637bc0181, 0x37b45a9037b1d97a, 0x37a29bea379fd01b, 0x37748cda376e0022, 0x373ff10a37252ec7, 0x371833c536aaaba1, 0x369b6e1136805740, 0x36677853363a5119, 0x3612c12236110c63, 0x35f5a57335d708c7, 0x35bca3d735bb4c2f, 0x35586bf83548e12f, 0x3543d3f234fe442b, 0x34b7905e347f3b88, 0x3474e1f5345e7f1e, 0x343d6f5e342fb45f, 0x3414494734022bf5, 0x33e84fc033d20b85, 0x33cc30c733c4129c, 0x33c1251a33b4bc6c, 0x336b4a5233595cc9, 0x334a538f332c77ea, 0x3324b7b9331f4c75, 0x33179ba932bb6bda], fw [0x422c68c3420ead14, 0x41f3b6a741de68ea, 0x41d717e641c50373, 0x4195b8f741913ff1, 0x419043f7417d01ab, 0x4165f540414d3cb0, 0x4143b28a412fa95a, 0x4104bf7c40f581ec, 0x40f2b61d40dddf3f, 0x409449564089e634, 0x405e764b400347ec, 0x3fdfcdb93fc636cd, 0x3fa2841a3f611d10, 0x3f5a1c363ebb41d6, 0x3e862d583e6f6a26, 0x3e4c61413db68c1d, 0x3d5157bc3d4f13fc, 0x3d480f1f3d3f4e5d, 0x3d16f89e3cfe3856, 0x3c91b81a3c7f5dec, 0x3c1f696e3bf47657, 0x3bdd50dc3bd56b85, 0x3ba331e23ba2783e, 0x3b9058433b8aed7b, 0x3b64107c3af3b02e, 0x3ae416f13ada3f54, 0x3aa4b16b3a9dc26d, 0x3a5a90933a26b88b, 0x39e868be39a178a4, 0x3978d4c3396164da, 0x390bd3b838e136bc, 0x38cc92ef38af2608], fw [0x4b72a5e74b619316, 0x4b1fb64d4ace7bf5, 0x4ab1ccd24ab06f69, 0x4a90f7304a79cffe, 0x4a6675084a3f421a, 0x4a18248a49f99b58, 0x49c8e24249c4f3e2, 0x499ae463496f2dd7, 0x4939b1ad490fb681, 0x48d2aba448c1a6ab, 0x4890c20e4881847e, 0x487dc5be486e2a2d, 0x485bdb344844b6be, 0x4800b8d047f70bda, 0x47e4b08e47cc428f, 0x47bc46a847bc3cde, 0x47a9c9c04777f3dd, 0x471d329847114ff4, 0x4709721f46f56ae5, 0x46e9d50646d308bf, 0x46938ea0468cae17, 0x46319b6d46168448, 0x46079a8a45e49e1c, 0x45d327a545c9f401, 0x45bdfe6345a7537b, 0x4597291044c6a1bd, 0x44975147447b3548, 0x43d3fcc643ad7695, 0x4380353a43799e8d, 0x4338a419430bff81, 0x42f3dae442d4a1da, 0x42d14d6242b490c7], fw [0x540a3ab253e6218a, 0x5307d46152c79049, 0x52b852b952aa6a70, 0x5246a07e52148cad, 0x52053e3e51f76d66, 0x51e717a151e0c539, 0x51df102a51d4af68, 0x51d0abc051c706d4, 0x51c35b5f51b3c3fd, 0x517e4a9451727a77, 0x516f0d04513d6a71, 0x512e2ce1512aa01d, 0x5120d7be5108c0d0, 0x50cb925b50b72ea3, 0x509da68e5070189a, 0x5036052b5003a411, 0x4ff669204f95b2b3, 0x4f919c544f8744eb, 0x4f84816f4f7d1160, 0x4f51fbfb4f473bc9, 0x4f367a354f0f41c4, 0x4f0362714ed24cff, 0x4ec988ea4e6ece41, 0x4e62ee1b4e6124ed, 0x4e53a1004e400df0, 0x4e22e1774e041a32, 0x4df4bb164dc9c6b8, 0x4dc0baf24d5069a9, 0x4d3bd6a14d341647, 0x4d2348204cb18e1b, 0x4c9893a34c704f71, 0x4bb8abbe4ba907f7], fw [0x5b5824405b305b3b, 0x5b1caac55b0d6d35, 0x5afec0355aeab985, 0x5aa467105a73bdc0, 0x5a5a90d259f09fde, 0x59e9826b59d3f334, 0x59d2329a59c2fba1, 0x598563e759762657, 0x596ba73459568a13, 0x592bae4a58b226bf, 0x589a21cb586339b7, 0x584320875814fe3d, 0x5806067d57facec8, 0x57ca683657b40aef, 0x57ae96b657aab6c9, 0x57664acd5732fae5, 0x571f9b5e570b9ffd, 0x56eab68d56b16013, 0x56aa4bde56a89cfd, 0x5698e07a567fc6f0, 0x5675bf3b563907a6, 0x5626e0c55611f50c, 0x5603b23755bc3c04, 0x55ba133355b5f2c8, 0x55a32253556a6826, 0x554ef72855358ec6, 0x55265136551c80d2, 0x54ee674554e6ba0b, 0x54cb4fdc54caa2bd, 0x5471cb4154656283, 0x5441ff745436b797, 0x5432c1e4541d88c1], fw [0x6265c07f625edfeb, 0x622fd90c6229ddcf, 0x621b069361c757b3, 0x61bbf7d2618eddf4, 0x61654bb76142bbca, 0x613e88146126e98b, 0x60df6b3860b930cf, 0x60a518d06043e552, 0x6037e7466026245d, 0x5ff0e16e5fdbc5a8, 0x5fc6cb915faaee6e, 0x5fa9eb5d5fa643f6, 0x5f9e64165f85109d, 0x5f7d0aa15f636c58, 0x5f29bd075f18797b, 0x5f1068c65f0e00fd, 0x5ec7a6135ebf81dd, 0x5ebcb07e5ea79bb9, 0x5e9034f95e884c55, 0x5e3b43a85e2e1033, 0x5dfaa42c5de29ec9, 0x5de18e035db408ef, 0x5da4cb5f5d5dc358, 0x5d5cfd9d5d05c90f, 0x5cdd5fcf5cc79f24, 0x5c95ccb35c94c5e2, 0x5c82947a5c5aee07, 0x5c437e0e5c08f995, 0x5bc3dfa95bbf7ba1, 0x5bb94d565ba876d1, 0x5ba38a155ba33079, 0x5b980b505b81bdb7], fw [0x6ab195146aac68b5, 0x6a84b4906a7ec882, 0x6a6cb8216a5cf298, 0x69f9e6e269d62c3b, 0x6996cb54698474fd, 0x697d8637697c79f0, 0x6913ace368fcd15f, 0x68d2ccc068ccb416, 0x68c8d69568b7133c, 0x6892a04368899f5d, 0x686fbffc6812ad42, 0x680efdcc67f57529, 0x67a737326782d164, 0x67825606675c1bbe, 0x673acd5067347405, 0x672887b266ee477d, 0x66be5f68669c33df, 0x6674807b665df1ab, 0x662fc9ef66078dfa, 0x65be4da265b817d3, 0x65a78733657b380a, 0x6546e1f9651261a3, 0x64ba969b64aa9c70, 0x649a36ce6412e317, 0x63f74d1263b47552, 0x63985416636b25ec, 0x6345e19e6318179f, 0x630e7070630658f9, 0x62f44f9a62eb8135, 0x62d041ba62a72e4f, 0x629e5ccc6287ea7b, 0x62820b946278b6c6], fw [0x72a1f59e7296b215, 0x7280efa7728068df, 0x727ebada7240bf26, 0x7220f9e97205e2f7, 0x71eeefe971c66dca, 0x71a8954171a212f5, 0x7195587c7159d813, 0x7147c006712e020e, 0x711ac63670f98bcd, 0x703e993270314058, 0x702cde4f7011456a, 0x6fe2d6c76fd26362, 0x6fbd80656fbd2d59, 0x6fbaea506f6b78dc, 0x6f3ec3826eedb4c7, 0x6ea016226e9e9153, 0x6e94f8fa6e7dd88e, 0x6e10b77a6e003836, 0x6df060506de1f8c4, 0x6de1283a6dd8ffc5, 0x6db0fdb86dacb0d7, 0x6d484fed6d2fb0d1, 0x6d21a5006cf49104, 0x6ce0ea9d6cd6d67b, 0x6ccbf1636ccaf115, 0x6cca7d926cc6e040, 0x6c9841466c5dddaa, 0x6beda3436bd761c3, 0x6bb9861e6b81eebb, 0x6b7efa136af2378d, 0x6ae412bf6add5a14, 0x6abfdc776ab535be], fw [0x7a9bbb487a8eb1fb, 0x7a80c4db7a6b771e, 0x7a5c9fe379ffe02d, 0x79e5701479c4e1fc, 0x79b748f479a0ce57, 0x792478017908fcea, 0x78c7e6e0789db135, 0x784fa19b7842ac05, 0x7824b44e77d76a22, 0x779374f1778e6e2b, 0x7772b8777762262e, 0x77481383772ad60c, 0x7700ebda76ce1ad3, 0x76be1c44769b35ef, 0x7694263776455687, 0x763b9d777633d09f, 0x7625974875a7880b, 0x7573eae375496b3e, 0x7520e610751ec64e, 0x750f9f9074fd4b77, 0x74f58bca74cf97aa, 0x748a40b47464084e, 0x74451d8f74431bda, 0x74316a1c742563ba, 0x741798757416262a, 0x73ff200273e182cd, 0x73c613ff73b3d92b, 0x73b035bc73950ddd, 0x736400bc733bdc21, 0x731481cd730c5779, 0x72e7ce2f72e7cddb, 0x72b3c6bf72b20d14], fw [0x834e856283488c40, 0x8338561682d3e056, 0x82ca07dc82baca4c, 0x82acdf85823b8288, 0x82126d048205df92, 0x8204345181e132d7, 0x81779a508172edc3, 0x8159c2f581586626, 0x814eb4df814e3ace, 0x814dafb581297e17, 0x810ad3f280ea1915, 0x80a30db68098424c, 0x8097ffb180803de1, 0x806e1cca806375a4, 0x8036d7f48031ff11, 0x8011e31b7fbf3387, 0x7fb7498f7fb427a1, 0x7faa40cc7f8ad778, 0x7f84ee567f8028a0, 0x7f1497bb7f0ffd6d, 0x7eb7f4047dc6519a, 0x7dae6e047d868c3f, 0x7d68fb4d7d53aff1, 0x7d3e995a7d20868f, 0x7d1517787c8494cd, 0x7c6511ad7c5039d8, 0x7c48b7e97c44b990, 0x7c351d9f7c2530f5, 0x7c0959187bf5bdd5, 0x7bd36f817b79e860, 0x7b5823907b30915d, 0x7afb7b437af0a49d], fw [0x8cb0e4818c95eadb, 0x8c8c70888c1bb928, 0x8c11dcd88c038128, 0x8bdc9f4d8bbac609, 0x8b76e51c8b4c29e0, 0x8b4569758af96f06, 0x8adbd0a08acbe082, 0x8a924c728a6c1e5e, 0x8a2930b38a233eec, 0x8a198eb98a1651f6, 0x8a0f0cc889efc044, 0x89e8425889db6907, 0x89b18b3c89ad6ecd, 0x896d8c2b896bad87, 0x89454b128940af77, 0x892abacb890cd5cf, 0x88f9603e88f55b07, 0x88e778ca88dd07a1, 0x88d9a53188bab809, 0x8890b2458854c90b, 0x881a31ef87fe3983, 0x87f37bbc87ea4c32, 0x87db00ca87bf2a72, 0x86ee332186c38f8f, 0x86c316f886627d44, 0x864fe23385f8e68f, 0x8525fbcf8519e2d5, 0x8516562485056995, 0x84efa16484af06f5, 0x84776b6c84265cdd, 0x83ce0de983a6dd96, 0x8397a0068392af53], fw [0x940154d994009176, 0x93d37d0b93af70e9, 0x93ae876d939120ae, 0x9377ae2e9375ca0b, 0x9354698693317544, 0x931b2d0693164336, 0x92d6ad9b92a7e460, 0x928fd200927b35a8, 0x924cea66923e3a73, 0x922e3b639227e771, 0x92221c77921d73ca, 0x9212dee792046c3d, 0x91e9bc86919ef7dd, 0x915a444b9125ab18, 0x911a610390d02ebb, 0x908c13c6907f27ae, 0x90691a739068168e, 0x90323b9e8fff1bef, 0x8ff359018fe708e6, 0x8fb61df88f9ee041, 0x8f9572ab8f7ae749, 0x8f3e6e478f2104b1, 0x8edf3a538ed31c57, 0x8ed25ff28e9a97d2, 0x8e86eb5a8e8147e4, 0x8e6a3edb8e611334, 0x8e3484068e33fec9, 0x8e24c1398dfbadce, 0x8dcd36458d9b8a1b, 0x8d7c58b78d79f4bd, 0x8d6867178d5ca8c5, 0x8d20f3eb8cc8fead], fw [0x9c9f1e329c9ed0e3, 0x9c94501e9c8aa626, 0x9c7e06a89c504a40, 0x9c208ac19bf99337, 0x9bf03fc29bab12c0, 0x9ba547c99b5d4fee, 0x9b4e43279b3c3fe5, 0x9b2dbad39b20f5c3, 0x9acfa8819a9b4d35, 0x9a686bba9a645d70, 0x9a5f6a2b9a1796f0, 0x99fb9db699dc0e4b, 0x994e05af991c1f60, 0x9910278198f4e6ef, 0x98db856b98d970f9, 0x98d0f38698ae954c, 0x98ac0cfc989ccf6c, 0x9868d3dc983b19db, 0x98387b3a98356a1c, 0x9819fb5297e9bf5d, 0x974c901196f250bb, 0x96efd39296eb5052, 0x96b23c6496a256b6, 0x966e9c379655f49c, 0x961e2c3a95dcc273, 0x95dbc3a195954965, 0x958b972b95559c3a, 0x950fa2ae94fe5d9c, 0x94d82f8894cad390, 0x949668c8943be03e, 0x943aa37694309849, 0x942747379419f71c], fw [0xa441d9b7a3df7aaa, 0xa3d2393da3b9985f, 0xa3a33347a37f45c1, 0xa352a3f4a32ef44d, 0xa32dc4a0a2e35c2e, 0xa2942a46a26f0562, 0xa247ccf1a23eb326, 0xa23e9c74a208044e, 0xa1e073f3a1dcdc6a, 0xa1b8a13ba1b00d61, 0xa149b9d3a13ca55f, 0xa1054089a104b360, 0xa0daad61a0c0be2f, 0xa0b31d27a0a599be, 0xa08ff109a0735c9f, 0xa05b4344a0581f4a, 0xa033ed48a02e118b, 0xa01f2ae8a0176db6, 0xa00c85f09fbac62e, 0x9fa8da9e9f9b97f3, 0x9f6ccbb79f0dccd9, 0x9ebb9da29eb0f507, 0x9ea63e719ea1962f, 0x9e94de089e946531, 0x9e85640a9e73c28b, 0x9e72be109e03b505, 0x9def66849dd70ec3, 0x9da498b19da1a9d7, 0x9d4ff6ce9d4bca34, 0x9d436f689d0c5250, 0x9d016d6f9cfd14c0, 0x9cb79eb69cb2c460], fw [0xab02f363aab92bcf, 0xaaa7b867aa72ae60, 0xaa4e6a8faa35a375, 0xa9e48779a9e2d70b, 0xa9cc2e16a9c64ceb, 0xa9bfca1ba9b77ec6, 0xa9ac70bca998c13e, 0xa97b44bca965bc20, 0xa95916a1a9336b2a, 0xa8f9789fa8d7797e, 0xa8ad71dea8a52708, 0xa89318d9a8826ea1, 0xa8650f64a8433c94, 0xa82fb447a82723c5, 0xa803db09a78259c0, 0xa74f8ba3a7436883, 0xa73c8e58a720fbd3, 0xa71e870ca7098b32, 0xa70934c9a7091688, 0xa6f918b1a6e2991e, 0xa68b5e33a67d6e84, 0xa6424029a64087e7, 0xa638b4d9a622bd56, 0xa6078fcea5c96118, 0xa5c7f60ea5c750f2, 0xa5bf806ca59184c9, 0xa578870da57202ce, 0xa571d624a56df8d1, 0xa539ef93a520a5e9, 0xa5112070a4d3301e, 0xa4c349b2a4a7319e, 0xa48f524ba4507349], fw [0xb4ed0e72b4a1b49f, 0xb463ee45b3f18066, 0xb3b64f8bb3678bd4, 0xb35e2a4cb3553f27, 0xb31d0982b2ed5d6d, 0xb2ebb725b2dbf625, 0xb2d83aafb2a4a120, 0xb2727e48b26f4488, 0xb2274c9eb1f80d0a, 0xb1d91fe9b1c69879, 0xb1c2730ab167fb31, 0xb0e97faeb073fc08, 0xb05f692eb059e914, 0xb05380efb04bfeb3, 0xb0416f4bb039b442, 0xb01eabfbb00b888e, 0xb008bd52afef3462, 0xaf935296af795d45, 0xaf5b2907af2c8724, 0xaf228d68af11ff54, 0xaecaad13aea5f77f, 0xae782627ae360a23, 0xae260faaae19e02f, 0xae00f917adeb56eb, 0xadc359fdad900207, 0xad0c7e61acb44336, 0xaca3345eac7e3df9, 0xac65fa4dac5e45d3, 0xac45778fabcb5770, 0xaba714daab5beb0c, 0xab557dcbab413ede, 0xab3359f5ab032ac9], fw [0xbb3bcb63bb3233e1, 0xbb2d6531bb19db07, 0xbb0a9d77bb03c0d9, 0xbb029d50baff9276, 0xbadea458bac890bc, 0xbac35138babae133, 0xba8ddee8ba356c2a, 0xba180128b9fe54e1, 0xb9d2a9b7b9a2d284, 0xb9a23bc6b9984115, 0xb99663b1b995076d, 0xb9887e48b98373a4, 0xb973df20b94cdf05, 0xb927aed6b9248ed8, 0xb8dd7bf4b8c21fd4, 0xb8b71928b8983fe1, 0xb895dbe7b883e76b, 0xb87f6d26b877b8f1, 0xb864c8a5b8637db9, 0xb83826e4b7ed5a11, 0xb7e7dd2fb7c6cd65, 0xb7b549b4b70e3cd3, 0xb70da70fb6b42054, 0xb66e8b5ab659df8b, 0xb65667b3b626a617, 0xb61e2f4fb5eb8916, 0xb5deb8e3b5b2c4fc, 0xb59b3c47b5961a9b, 0xb592b59fb55ca127, 0xb546d520b53f2616, 0xb52fe886b51dffd8, 0xb4fb3e01b4fafd70], fw [0xc5354d02c4f608e2, 0xc4709edfc458a3fe, 0xc449666ec3ebb945, 0xc3695991c359136d, 0xc3570105c34f9828, 0xc34d7c6cc34b376c, 0xc33d2165c31f51ae, 0xc2f5b886c2cc6cb3, 0xc2ad8c0bc29cb674, 0xc29bf73ec2884102, 0xc268773bc2349b41, 0xc2249de3c21c61f5, 0xc206ba37c1efc336, 0xc1b663bbc17b383f, 0xc17486fec1614962, 0xc147c63dc117089b, 0xc0cb715ec0a74023, 0xc0a3c16fc0812780, 0xc07b3b62bffdabb2, 0xbfbf80b0bf568aa0, 0xbf4b7578bf4250c6, 0xbf1c5558bf135d62, 0xbf0306ecbecffb2e, 0xbe94fc90be7533a6, 0xbe47d028be4637ca, 0xbe37be23be355a29, 0xbe2530febe16b048, 0xbde330b2bdabb92a, 0xbd705bf1bd5e9c09, 0xbc5b1c1dbc47fad1, 0xbc069f14bbb71a86, 0xbbb44133bb546d30], fw [0xcb8d8b6ccb82e7f7, 0xcb58db33cb5107c3, 0xcb47fbfacb365171, 0xcb3354e0cb2c376f, 0xcb0a25a8caf21b38, 0xcac9233dcac6161e, 0xcac448dfca88b2e1, 0xca7da4dcca643eda, 0xca53c1f5ca50eac2, 0xca491acfca057486, 0xc9f6a771c9ef1555, 0xc9e62ef7c9d2e2fc, 0xc9c4a9aac98fa9b5, 0xc982e9d0c9677214, 0xc9583484c9532393, 0xc9201cacc913d789, 0xc8f67f47c8b8181b, 0xc8aaa886c867b15e, 0xc8432c2cc8247abc, 0xc823b8a9c807f57d, 0xc7d26140c76c316a, 0xc745e1a8c7387186, 0xc732f8aac705d6b2, 0xc6fe9f2cc6c10cfd, 0xc6a8c690c69177e2, 0xc62e5d14c60afb7c, 0xc5ed2568c5dc02fa, 0xc5cfa615c5ccffb4, 0xc5c7d146c5c2bc08, 0xc59d29f4c58cb92d, 0xc584d404c5735d73, 0xc5598516c53fcb5a], fw [0xd158982bd120d59f, 0xd0d2d322d0c0c4c7, 0xd0bf176cd081ccc4, 0xd076cd91d069d796, 0xd036ed2dd035875e, 0xd0283123d027af9d, 0xd00fc9b6cfa4ff84, 0xcf9878b5cf965936, 0xcf85e6f5cf817eb1, 0xcf814316cf411099, 0xcf3068d3cf2f27f7, 0xcf1d556ecf0f2e19, 0xcf0e17decf0c061d, 0xcee302d0cebf9aee, 0xce9199c7ce9181af, 0xce42c4b5ce28554f, 0xce0b0cf8ce072fa0, 0xcdf7e755cde3c3cf, 0xcdc3820dcd972cae, 0xcd4f50e8cd443102, 0xcd2655c0cd23ed40, 0xcd23eb78cd14f446, 0xcd1314d6cd0bafac, 0xcd048ce0cce55fea, 0xcce39e30ccd48865, 0xcc526cc1cc3b95a1, 0xcc2127b3cc18ba54, 0xcc1378aecc0ed0ee, 0xcc00720dcbf3ae18, 0xcbc61d86cbc0fcb4, 0xcbbcad1ecbaa36d9, 0xcb912be4cb8efc42], fw [0xd9fc256fd9ac8078, 0xd9886d60d9608c74, 0xd91cff3dd8e89717, 0xd8bfa0b5d8bb7e46, 0xd8834ed5d879b6ee, 0xd84c8744d82ccc9d, 0xd81ce5ebd7eb0cab, 0xd7d9ec78d77791fe, 0xd76d5717d73e033b, 0xd721e63ed6f80fdd, 0xd6cb8eccd6c0f537, 0xd6bdab53d6b44b2d, 0xd690c339d5f17323, 0xd5cc504ed5ab8778, 0xd586bce4d5740db5, 0xd5447dc6d5239d8c, 0xd4fd35f8d4f6f8f4, 0xd4dde6f5d4c9db25, 0xd4c38aecd4b4a868, 0xd4ace6b4d4a876e4, 0xd4863ae2d408e417, 0xd3e890e7d3dbbaf2, 0xd3db98e3d3d08ade, 0xd3c65442d3c10e32, 0xd3a6a7f7d39f41a8, 0xd345ca8bd338b014, 0xd2ff225ad2c369ba, 0xd2af3d56d295771b, 0xd27406a7d2691c7f, 0xd25f3f09d25955eb, 0xd23a6e36d1d6e2ba, 0xd1cd9130d1c0a5f5], fw [0xe25e8194e220fe9e, 0xe1fe069fe1d30c54, 0xe158d758e132353c, 0xe1077040e101b2fe, 0xe0fcd463e0e885e2, 0xe0c05e36e0bc009c, 0xe0aef243e093a595, 0xe034c2b1e02b0763, 0xdfedcd5ddfec2c87, 0xdfe3b5a8df4ae581, 0xdf39f68cdf15f21d, 0xdec363d9de5f1ef7, 0xde39c5aade094497, 0xddf9e927ddf59177, 0xdd5bca19dd4db674, 0xdd13f434dcfa1f79, 0xdcd52da9dccbb840, 0xdc9db562dc9bcf0c, 0xdc5d2995dc23df9e, 0xdbff6522dbf40832, 0xdbee064ddbc507f0, 0xdb99f180db8d5438, 0xdb8d18c2db72d0bc, 0xdb670c7cdb292ed0, 0xdb02e606dae7d215, 0xdae2debbdaad55f2, 0xda9cf379da95446f, 0xda921207da904433, 0xda85ca50da806808, 0xda6d8227da64ca56, 0xda5426aada3d1b95, 0xda2dc043da13f7b9], fw [0xead36694eaba47af, 0xeaab0a1fea851b3e, 0xe9f50965e992e13e, 0xe946d2bae9457426, 0xe90038a9e8f04d44, 0xe8b7a5e2e89e0ffc, 0xe87a8333e86aa6b0, 0xe857cd11e845f6b0, 0xe83595f1e82c78cd, 0xe7cc4f7ce7b99558, 0xe79f0d88e79cebd1, 0xe7851f17e7619099, 0xe7359bf9e70d3cd0, 0xe7095752e6ec0333, 0xe6ca2c7ce6b2b7bd, 0xe6aba770e6a6ee82, 0xe6380366e5fdbb2b, 0xe5df3862e5d34886, 0xe5791e31e576c5a0, 0xe542963ce533e852, 0xe524ea04e50cacc2, 0xe505f8d5e503dc53, 0xe4f8c47ce4f75203, 0xe4d99351e494b392, 0xe49317b3e43c01a8, 0xe4202775e3fc5764, 0xe3fbfcf0e3f998f6, 0xe3ecbf60e3ea5b66, 0xe3c73ac8e3bf386c, 0xe3891067e3554004, 0xe3070a9be2b37276, 0xe2943a77e265129c], fw [0xf1921a23f189a8ce, 0xf183bca2f17c37e7, 0xf151be50f13cebd2, 0xf129a728f1254e15, 0xf122ea1bf11d2be3, 0xf1090c92f0f08bed, 0xf0ef305df0a94d91, 0xf08881fbf074eb63, 0xf05988acf0538b03, 0xf051342cf041135b, 0xf02e42e2f0274ec4, 0xf0262d12ef866d84, 0xef826c96ef321e64, 0xeec155c7eebabe14, 0xeeb59e48eeb3b44b, 0xeeab8084ee86ce54, 0xee1a0175ee11491a, 0xee0ace9aedfaa12b, 0xede9af5bede5f996, 0xeddcc081edda9902, 0xedcc344aedbcf6ba, 0xedba2aebedb7de68, 0xed97f556ed6d0be8, 0xed4c3c03ed38491f, 0xed2c00c5ed010edb, 0xecf0fc79ece0f696, 0xecace3ebec98b365, 0xec4e5764ec341bd4, 0xec245851ec1df9a7, 0xebd6e165ebb4ee00, 0xeb9e4666eb9587ad, 0xeb7eb6a4eb0a83ec], fw [0xf6a88ad4f69711ef, 0xf68b2f21f687d45f, 0xf678d579f6680868, 0xf663e324f6405e14, 0xf638c75ef5fd6a25, 0xf5f4ee06f5f0b26e, 0xf5e161ebf5dd3260, 0xf5b77f04f5b0fc9b, 0xf5af68d8f5a6be97, 0xf59ecb70f58cba05, 0xf578a592f552d264, 0xf4f366c4f4f12c68, 0xf4e627e2f4e42934, 0xf4d21c52f4b4a499, 0xf49ed0faf49e9fb1, 0xf4611a8ff4320816, 0xf3ebbdfbf3d99f1c, 0xf3cb6e6df3bc30dd, 0xf3bb5769f3b7abf4, 0xf3b4305df39fc73c, 0xf38ca0aaf3850d14, 0xf36f8146f3575caa, 0xf31d0328f3174ef6, 0xf2f1f2e8f2d7c761, 0xf2cfee79f2c2591b, 0xf2c0b0e9f2ac12ea, 0xf26d3fecf26813cc, 0xf25dd4f3f25a025a, 0xf24ab48ff24120c7, 0xf22fe0b8f225a682, 0xf217d3dbf2111dd0, 0xf1cd6935f1a95071], fw [0xfe3689f7fdf1b6fc, 0xfdead6d7fde15dde, 0xfdc25b36fdb54e32, 0xfd9f039cfd9e2b45, 0xfd8eedb5fd378d68, 0xfd1e3acdfd11c7c4, 0xfd0dd22dfcfec229, 0xfc78c779fc4bf63d, 0xfc47ec0bfc20505e, 0xfc036166fbe40f39, 0xfbbaf9cefb9d9a91, 0xfb99446dfb95b852, 0xfb915f3ffb8efb45, 0xfb5c9d17fb3a9a3f, 0xfb24bf74fafea656, 0xfabdc633faaf8f2d, 0xfa7ed01afa7aa2ff, 0xfa42c129fa42165f, 0xfa3e4f3cfa1f3516, 0xfa016b10f9d8ca0b, 0xf9bf6caaf9791314, 0xf9760525f8ec7348, 0xf8b4df44f8b33033, 0xf887a887f8786af7, 0xf86050a2f855c085, 0xf84ce0f0f84b5895, 0xf83ad368f82907e4, 0xf8143bc9f7ff855a, 0xf7e398d4f775a732, 0xf76e53ebf73ec77b, 0xf70ac46af7098802, 0xf6f83a0ff6dc6afb], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffc45e0effb6c926, 0xff24cb41ff21a4b0, 0xff167630ff158db1, 0xff03e29dfefdf1cc, 0xfefd3a37fee0e32c, 0xfedfa007fedc017b, 0xfebb6b48feb5ea88, 0xfe98208efe821827, 0xfe407506fe3e4c47]]
def HTl7 : List ℕ := [fw [0xc22c62b0c0a4313, 0xba30f200b46ee92, 0xad810f30ac2f760, 0xab184060a8d4202, 0xa7a47f50a7150aa, 0xa66ccb00a383406, 0xa17736a09c36f29, 0x9b4319909a18a7f, 0x9957fac099032c8, 0x936c47608c0e5ba, 0x877b148086873b8, 0x7f84b5707c2df5f, 0x79dd790074c2b15, 0x72f0ece07206442, 0x6b0d67306a96beb, 0x671614f06709d34, 0x61bdf5e05f7cc22, 0x5ee22bf05df0512, 0x59f6cc1054b8773, 0x5495a1404c44988, 0x3ec66fa03cee0f6, 0x354e54e0352eab0, 0x343ad200343156b, 0x329539c02dedf89, 0x2d6f26e024be307, 0x222af92020db4e1, 0x20cf7d30204083d, 0x1cd825f01c547ca, 0x10829ea007dc7ee, 0x70c4b5004ea47d, 0x4adb570048e02d, 0x3f84bb0012e023], fw [0x18066f9c17db89b0, 0x179dfd66178805b4, 0x178179bf17723c2f, 0x175741ac17552264, 0x1745a32616f3b0c1, 0x16ed5bca16ecc04e, 0x16d0a79e16c16a0e, 0x16ba2d9516a0a4a7, 0x1659ed0b1610befa, 0x15db94cb15d5e20b, 0x15cc1f7715b679af, 0x15a1026d1575ee87, 0x15506a6715340aa0, 0x151b6c2115197d2d, 0x14e2fd7514e2eb58, 0x14b3156014aec86d, 0x147ea75c1398af35, 0x135784c7132c7bf3, 0x1316552b1307179b, 0x12a097c811ed9aad, 0x11da5cff117a4575, 0x11554bf71147d51a, 0x113a9796107c3bd5, 0x105395e31020e614, 0xf92a7300f79d77c, 0xee0a1e00e6cb78d, 0xe4b17640de26f50, 0xd3ce5cd0cfa2d87, 0xcd57d870ccb246f, 0xca322350c9294ff, 0xc8ec0bc0c7f4cbf, 0xc4e1c6b0c3203bb], fw [0x231df76f22aa2554, 0x22a820752244d509, 0x223b52712224efae, 0x2216e71321b8d9bd, 0x216be7542158d178, 0x2135148120d772e2, 0x208f9cfd207426a6, 0x203fb065203fa650, 0x2035751e200d1397, 0x1f84bdca1f63a4fc, 0x1f57d52f1eb19d74, 0x1e6e52231e6850e2, 0x1e3bd73e1e30cbe7, 0x1e05fb621de63aba, 0x1dabf9721d84e6d8, 0x1d42b70a1d33797a, 0x1d2d04ff1d23d7ff, 0x1d08a2331c9bd42f, 0x1c59abd71bb8695c, 0x1bb03d3c1af78f3f, 0x1ae84cff1acfe4eb, 0x1ac170b41ac0a75b, 0x1abaea631a5293a2, 0x1a42cc971a3b45aa, 0x19e2593b19b8ea90, 0x19b5910219a31730, 0x1982ed9b1973b00b, 0x195b54e0192e2688, 0x1926b5c918efb67e, 0x18a9ebb618830a7b, 0x18796a881870424b, 0x183884d2181f6aca], fw [0x2de175572dafa016, 0x2dabff872d436dfb, 0x2d22cd2a2cebda4b, 0x2ca4560e2c84bdf2, 0x2bb2618c2ba323fc, 0x2ba0d8f62b99af18, 0x2b7b42372b77aff7, 0x2b6ce0362ac75a3e, 0x2aabb77a2a794ac5, 0x2a6c082f2a36c935, 0x2a2e0de82a216147, 0x29e282ff29d1d1b7, 0x29a94d0129a90ca4, 0x297b5f77292b94ac, 0x28de426528c2f3cf, 0x28aabb31282d10c7, 0x27f9361027cba8e2, 0x2795844f2763d33a, 0x26d492c326af5a43, 0x26ac3ec026835a92, 0x267cf6b9265b8835, 0x262f1b3f261a8d85, 0x2615e91626035dd7, 0x25eeba3125d9ad62, 0x25c540d32577e0d5, 0x24f7537124ca7a1e, 0x24aacae42481e305, 0x241d937a2413824a, 0x23f9f8c323daecf7, 0x23d0654c23c7660a, 0x23a71def2351700c, 0x233ff1ef2321b6a6], fw [0x39a9e26c393a1f6d, 0x3925801438dbb2b1, 0x38b3b0c338b1d21f, 0x387b4386386cd531, 0x37f3e30937e99c83, 0x37e70b9937b1d97a, 0x37a29bea379fd01b, 0x379b33e9378ab74c, 0x376c3bdf376b701c, 0x3713949236b68576, 0x3608a7eb358ea9cd, 0x34ec951a34e2e919, 0x34d81959343fac88, 0x341a404033f52b8d, 0x337ce648332c77ea, 0x33143281330b2ac8, 0x32fc3303327e7aae, 0x326c21643268a851, 0x3265473a32636a81, 0x32504be0322142c8, 0x32102c743202771d, 0x31eb48c631ccbd9d, 0x314a58e931392d5a, 0x3135b9c531184fea, 0x30b9316830b5ae56, 0x30a1957d3066d880, 0x30461da12fb8edb6, 0x2fa025412f8476a6, 0x2f541ddf2f48cb43, 0x2f436ad72f16dc0e, 0x2ecb12ee2e6609ed, 0x2e21a6d82dea4c97], fw [0x4900873648c1a6ab, 0x4891f80b487dc5be, 0x486c5f42485d21b2, 0x47f053ae47ee66ea, 0x475c0a13471d3298, 0x46d45086468784e3, 0x4686329e467e62d8, 0x463c34c946319b6d, 0x462ea71445dd57de, 0x459e50c444f614b2, 0x44d4d1ba44ce1425, 0x445ddc20443ce2b6, 0x441ff8ea43fa45b8, 0x43804d234347c3db, 0x433271ef4296b206, 0x4251d10a420ead14, 0x41bc8bd141aa696b, 0x4195f0a841747c09, 0x416d5fc541653e79, 0x4139f19b40ee19eb, 0x40e806a140b306a1, 0x407f2930406feba0, 0x4026f1f54016d26f, 0x400794df3ffed282, 0x3fae3b263f3de4a7, 0x3f096e663ecf7e70, 0x3e8bbbf63e4e7bcb, 0x3e18848a3d8689db, 0x3d5623bf3d3ab22b, 0x3c91b81a3c671883, 0x3b1fa39f3ad85d5d, 0x3a5a90933a26b88b], fw [0x56d14e825688c760, 0x562b174d561bd9bd, 0x5595b0675546400e, 0x5528e263550d0a10, 0x54fdcc8054b82766, 0x548f51bb5480142b, 0x53ed563653b6212a, 0x52c06a0f52bee98e, 0x52053e3e5192d84e, 0x5131d0405120d7be, 0x5116a94b50e2fb2e, 0x504ad7f85006e2c7, 0x5003a4114fbd2933, 0x4fa167dc4f9e43e2, 0x4f9592c94f473bc9, 0x4f303de04f28c483, 0x4f1725884efc8003, 0x4e6124ed4e4387e3, 0x4e3ee4014e27b7bc, 0x4da87a554d882f3d, 0x4d4023944d0a23a4, 0x4cc6bf464cb64ca1, 0x4c92ecd94c899400, 0x4c5276e84bff8106, 0x4bf35a0c4be41c7c, 0x4bc42b404b7cd620, 0x4b5eabcd4b43f88a, 0x4b0f71d34abb923e, 0x4aad0eea4aac54ae, 0x4a9467bf4a744ffc, 0x4a4500384a3aeca3, 0x4a3449c04951b884], fw [0x62d041ba62c84c3d, 0x62632e1a6250f48d, 0x623d443a62365b35, 0x61e2dcff61d75056, 0x61c5c96961b8a2e0, 0x61ad6d6f617d5733, 0x61500203613ac78f, 0x604b7d3c6043e552, 0x6001c1915fdbad62, 0x5f5b93b25eeb84f2, 0x5ebf81dd5ea145fc, 0x5e9f9b9b5e77f927, 0x5e77ef905e68b200, 0x5e10a0db5de18e03, 0x5d88088e5d848f7b, 0x5d3d29f25d3487ca, 0x5d307aac5d213d1c, 0x5cf238d15c850a57, 0x5c6620c25c2845a2, 0x5bd00cde5b340bee, 0x5af558e35aa46710, 0x5a8969d55a84b642, 0x5a13eda55a073785, 0x596512bb594acbba, 0x5935f4d6591cab31, 0x5909de5858c26ab7, 0x58bedde758432087, 0x58148b7f57f39676, 0x57e4e36357d93d71, 0x57b5629357ac34be, 0x57664acd57355b76, 0x56fd6c2756ee2e97], fw [0x6e919a106e6801e3, 0x6dc0799c6da4a442, 0x6d6ee59d6d667d25, 0x6d484fed6d29554a, 0x6d272d466d2048e0, 0x6d110b506ce0ea9d, 0x6cdba25d6ca26c5f, 0x6c68cc276c4bc3b0, 0x6c3c86206c24b40a, 0x6bf8fdc46ba140b5, 0x6b628f916b535201, 0x6b1ab9ac6af2378d, 0x6af0297b6a59cbd1, 0x6a53759e6a4a6267, 0x6a332fc56a255590, 0x696a62f5695e25c0, 0x693f9c9769283a9d, 0x68dc884968ae79b4, 0x68720ae967cbdfe5, 0x678f32d8676428ac, 0x67155c0966be5f68, 0x66900ff4662cdcdc, 0x65f5448f65c4ffb7, 0x659d957b6549242c, 0x64fb11f464e963cb, 0x649fa92064854aae, 0x6426bd4c6404be2b, 0x6388bc5b6366d3a7, 0x63546872634ac8a8, 0x633b8b1863001e5d, 0x62fef0f862efb368, 0x62e1c46a62dca834], fw [0x7ce69c907c958d4f, 0x7c864fbf7b7462e4, 0x7b4406e07b05460d, 0x7b0065a47ae02af7, 0x7a9453477a504a40, 0x7a499a057a0d1df0, 0x79e5701479bbeca2, 0x797514d579190794, 0x79015213788be0b6, 0x7879da137846f510, 0x78419bae7757171b, 0x7747d98b76e1931b, 0x76bd5477766c0d98, 0x7659b630760d51df, 0x75bd39a1758636c3, 0x7560e76274c5dcfb, 0x746d9fae741c6e60, 0x73acb1d37381e567, 0x737d8b1873783b92, 0x7361d3d172bd48f7, 0x72b71437728412f9, 0x71e5432871a89541, 0x7162e32f714cdecf, 0x714114ed7131d75d, 0x70baae9170ba37ee, 0x70b70eae707419cd, 0x705d2d3370388ec9, 0x702951397028421d, 0x7017d17c6ff94a13, 0x6fc4d3d26f94eb2d, 0x6f1495f96f09e137, 0x6ed0a0c86e92ce76], fw [0x8b0b2c888abf50c1, 0x8ab0133189f37a8a, 0x89db690789bede74, 0x89afa9f589a46009, 0x8993e05189831a94, 0x8970096288dc880d, 0x88d6773c88a0e701, 0x8891a9718848dbd7, 0x87ff73b987fe29b5, 0x87cdf11887bb28a3, 0x87a6464a87a0f181, 0x877fd88c872db6ba, 0x86f5475186e9f1cb, 0x865623d0864a8b04, 0x85752acd8571768d, 0x84b5ab2f84806840, 0x846e5ee1840fffbd, 0x83e55cc883e125ff, 0x83ce0de9837a4efa, 0x835359f1834f08af, 0x8321df8a83201153, 0x82f7f1e082edfc07, 0x825be588823b8288, 0x81ec846f81dd46df, 0x81d45afd81baadf4, 0x817eb09d812d660c, 0x812cec1b803e2f27, 0x7feee0bb7faffc2e, 0x7ede9d4d7eb3cd64, 0x7eaa9b367e6a6612, 0x7ddad0b87d6f5462, 0x7d61dfee7d00bc15], fw [0x97995f23972ca9cf, 0x9702d88696b90188, 0x967e76bb967568c8, 0x966f392b96608fd5, 0x9655f49c95f1cc08, 0x95ca382695bd88e0, 0x95ae4b5095a9d06b, 0x9589129f9579d50f, 0x95374945950b622a, 0x94f0f85594d3679e, 0x94ce200494bee274, 0x947a0cea944b2da0, 0x942cb95e942aef9e, 0x93dc1a8c93d041a0, 0x93ae876d92e6c653, 0x92c11edd92314333, 0x921f109b91f6b1bd, 0x91cc196f915259bb, 0x91510fb790169cd0, 0x8fb61df88f7ae749, 0x8f5b3d198f335e93, 0x8f26eb348f15d594, 0x8eec796a8edd3bda, 0x8ec027dd8ea9b25d, 0x8e96d8ae8e33fec9, 0x8e1ade7c8e098871, 0x8dc49d1c8d5b5811, 0x8d469a0e8d0aa815, 0x8ce6657f8cda266b, 0x8c40e2098c2d563e, 0x8bf394dd8bc3e699, 0x8b35ff2d8b1ef668], fw [0xa1e073f3a1d93ba1, 0xa1b00d61a1ab4475, 0xa191df7ba187455f, 0xa164373ea111b920, 0xa0c4a471a0b566e1, 0xa08ff109a0537054, 0xa05059aba0364950, 0x9fcffb659fc21f2d, 0x9fbc2de89f8cdab5, 0x9f8c06349f88b77c, 0x9f8789c99f802b6f, 0x9f7ff05e9f71b403, 0x9f70eddf9f23674f, 0x9f1e5d209f11b615, 0x9eb0f5079e9dcc91, 0x9e79ba2f9e5bbf2a, 0x9e03b5059dd2fb61, 0x9dccf2ec9d057162, 0x9cd232d79cb33080, 0x9c22473f9c1df4fd, 0x9c15ca8f9c0eb76d, 0x9b867a6c9b241759, 0x9ae952ac9a54c1db, 0x9a307d239a198b2c, 0x99ec87f299dc0e4b, 0x9983e90d9981e6be, 0x995e24e2994b824f, 0x99272dd4991c1f60, 0x991a084198f4e6ef, 0x98d2a2ac98663ff9, 0x98485ccf97e9bf5d, 0x97e8a1e697e2c595], fw [0xacd6951eacd34672, 0xaca97c94ac638253, 0xac48d345ac33023f, 0xaba2133dab61379d, 0xab529dcaab2c21a3, 0xaa8a7249aa6ae40c, 0xa9d3c2e3a9c4b177, 0xa9c0c797a9bc19c2, 0xa9474622a93e8dc7, 0xa92f5037a8a52708, 0xa8a258e8a8426397, 0xa83659aaa8223625, 0xa7f954cba7f0b293, 0xa7e28329a778b9e3, 0xa772f5d6a725e163, 0xa6ef23c0a681dbb9, 0xa617efeaa608645d, 0xa5dd3687a5d84ecc, 0xa587f68fa58682ac, 0xa53a8f3ea4f21db1, 0xa4d3301ea43d4ad3, 0xa4398b5ca40d4083, 0xa3b9985fa3a7c7e0, 0xa38b4f8ea38728c8, 0xa3836325a37279a3, 0xa363ee88a33f6df4, 0xa31077f4a2e6da05, 0xa2d6cf0fa2b263c4, 0xa2a70e7fa2829708, 0xa254b310a23ae2a3, 0xa2381780a21947e0, 0xa1f77129a1f69656], fw [0xb9a2d284b96db9b3, 0xb8a66050b89cae35, 0xb8983fe1b895dbe7, 0xb8773f3bb8637db9, 0xb861abb6b85f2794, 0xb85a06c0b8316b2d, 0xb7bdd5dbb7158dbe, 0xb6d9e9cbb668ff4d, 0xb667deecb5b25f7d, 0xb59bb947b55ca127, 0xb543d27cb53f2616, 0xb52fe886b505a4e7, 0xb4f79d60b4e85fd0, 0xb4de924db4368948, 0xb40a6e1bb3b3574c, 0xb3ab2eb8b3805808, 0xb363c2dfb361e6c4, 0xb343caebb32568bc, 0xb2c22d74b284252f, 0xb1f80d0ab1e85187, 0xb18b9a88b167fb31, 0xb13c140fb0d40344, 0xb0b88be4b0074cfa, 0xaf71d401af49c833, 0xaf2c8724af2847a3, 0xaf1f9dafaedadc91, 0xae6aefd9ae570705, 0xae4a47d5ae435ecf, 0xae13d90aadedf596, 0xad52eb2fad29afbf, 0xad1e74eead127418, 0xacf2a7c4ace44fdd], fw [0xc6c312ccc6b3feda, 0xc665ce74c62e5d14, 0xc6025f91c5afdda6, 0xc59a3b1ac5943a32, 0xc584fca2c5504501, 0xc5410771c4e7a61c, 0xc4d8688cc4ca0ece, 0xc48569fcc480a311, 0xc4778968c45040ad, 0xc435ef6bc39dd90c, 0xc395b860c3570105, 0xc3525749c33a5596, 0xc336e3c4c3347fca, 0xc303495dc2feacbf, 0xc2ad8c0bc268773b, 0xc2669595c220ee85, 0xc1d2f63ac1ca253d, 0xc1c3b8aac1bd5ca4, 0xc1057817c101d581, 0xc0d416aec0d3f016, 0xc0d2023cc08b37e9, 0xc0510360bffb450a, 0xbffabcd8bfef4ec8, 0xbfe250a0bfddc9f9, 0xbfce8c69bf568aa0, 0xbe16bd7dbdfe5aca, 0xbddd0607bdabb92a, 0xbcd798dbbc96b0ed, 0xbc151376bbb9c791, 0xbbb833c5bb34986c, 0xbb3283faba42d25e, 0xb9fb0f18b9af7963], fw [0xd210f741d1b43c08, 0xd14bd3d1d109c968, 0xd0d8efadd0a5da06, 0xd09c9cafd0945575, 0xd0469d30d03a9ce4, 0xd035875ed029a786, 0xd008f393d002a704, 0xcff36fe3cf351f9b, 0xcf0a114ecefc475f, 0xce0acb8ecdf5a4e8, 0xcd9e7e32cd88d56d, 0xcd3cf8b0cd2dbb20, 0xcd23eb78cd071b1e, 0xcce65efaccd48865, 0xcc8cffafcc60fc8e, 0xcc5192c1cc2b19ca, 0xcc2127b3cbf5ef9b, 0xcb991204cb53ff53, 0xcb35c6f1cb3354e0, 0xcaf74913cacd7030, 0xca88b2e1ca86235f, 0xca7da4dcca56c16d, 0xca53c1f5ca4f073e, 0xca4dda78ca0189a0, 0xc9f52e83c9f24c10, 0xc9d56dadc9b03ea9, 0xc995a159c98fa9b5, 0xc94234cac936b870, 0xc9277ae0c8caf88a, 0xc8a9efbdc89e2b01, 0xc867b15ec861c00f, 0xc76c316ac763500f], fw [0xdc7d086bdc23df9e, 0xdc0556c9dbd4730e, 0xdbb4bd64dba5f206, 0xdb965a3fdb82f107, 0xdb601d17db028d8f, 0xdab79243daa14ae7, 0xda95446fda6649d5, 0xda22707dd9eac01c, 0xd9e83f1fd9ceace8, 0xd9bf6f58d9685889, 0xd9608c74d952fd9e, 0xd8810738d7ef2d9c, 0xd7ed69ecd7c28f5b, 0xd7ac9054d79d52c4, 0xd796c159d7864224, 0xd7732c48d7488aea, 0xd72adac5d7102aa4, 0xd6a9f7cdd6a7d77d, 0xd6600995d651f9dc, 0xd5c6bb39d5c09ed5, 0xd5a71fd8d5722fff, 0xd5649fd4d54d0593, 0xd5403eb4d532bd4e, 0xd4d70cd6d4b4a868, 0xd4a6b450d46342b4, 0xd439a294d42e4d98, 0xd408e417d3fa915e, 0xd3eb638fd3c10e32, 0xd322fd03d3065541, 0xd2e8875bd2bd8b57, 0xd2b62effd2799626, 0xd252e0cfd23a6e36], fw [0xe7eb3d0fe7e7186d, 0xe7b29817e7aed880, 0xe784c2d6e6f7fe0d, 0xe6964109e6870379, 0xe66dc4e9e5eaae26, 0xe5df3862e5bad062, 0xe5a68f6de59e5cc2, 0xe59751dde533e852, 0xe4d5e179e4d25aff, 0xe463cf19e450ad33, 0xe425d796e3ff3057, 0xe3ea5b66e3dafc4a, 0xe3ceb3a0e3cbbeba, 0xe3248362e2b37276, 0xe2263a47e1b409e8, 0xe196ebefe1457048, 0xe142139ee132353c, 0xe1077040e0e1b50e, 0xe0ce46a7e0cc1abf, 0xe07d1633dfd77133, 0xdfcb5235dfc3a7d1, 0xdfa80e37df63cb9f, 0xdf534c4bdf45ef7c, 0xdf2f12c7df19a13b, 0xdf096d39de78aa28, 0xde76de0dde5fb215, 0xde31c298de25ea83, 0xde16acf3ddf4ae20, 0xdde6687fddbfb89b, 0xdd8eabdedd8b46e2, 0xdd839814dd299c81, 0xdd13f434dce5a750], fw [0xf43bee00f3bf922e, 0xf3beaec9f358632a, 0xf30493cef2e07345, 0xf2cfe092f24ab48f, 0xf1ecbb04f1def9f6, 0xf1bd3aedf19489ce, 0xf17fed00f1640f37, 0xf14500c1f10c68cc, 0xf1090c92f1057e19, 0xf1044d6ff0ef305d, 0xf0641ff9f051342c, 0xf0262d12ef99ac7a, 0xef8a6eeaef6c27d7, 0xef41f2a3eefe67f5, 0xee88ff49ee7e9c27, 0xee6269ceee532c3e, 0xee1f3087ee016669, 0xedc90189edb7de68, 0xedb58eb9ed521659, 0xed38491fed24eb04, 0xecb70d88ecb4018e, 0xeca92487ec1dbcab, 0xeba61423eb9e4666, 0xeb859fd0eb7f83cd, 0xeb6cea8aeb4f3ba8, 0xeb3b82f5eb141584, 0xeaf4d7cbe9ff84f2, 0xe9f4a870e9d78505, 0xe9972e31e95ee9b3, 0xe92e8d51e8d7af6d, 0xe8cef547e87a8333, 0xe83a9406e801a3cf], fw [0xffffffffffffffff, 0xffc45e0effab730f, 0xff414236ff24cb41, 0xff158db1fec6745d, 0xfe98208efe8d65d2, 0xfe3c074afe2ba358, 0xfe0fad7dfdd4db6d, 0xfdcb260ffd3bf1bc, 0xfcc2fd9ffbf7b2ae, 0xfbd5927cfba7b075, 0xfb8bbaf3fb705e99, 0xfb4ffbfafb31dff8, 0xfb0860fffaefd80f, 0xfaef2c8afad797b9, 0xfab32e7cfa14a088, 0xf9cb168df969b218, 0xf95ebdc6f8bf0dd9, 0xf8b07b69f87c58a4, 0xf7ff855af7e9ff21, 0xf7d6e6a1f79d90c7, 0xf77e7838f7721689, 0xf76e53ebf747d476, 0xf727cec6f7026171, 0xf7009655f6e117f5, 0xf663e324f6192d52, 0xf6039e3bf5bb4cd2, 0xf5b0fc9bf58cba05, 0xf588796df573b5ce, 0xf570a2adf53b3978, 0xf50ba619f4f95e68, 0xf4ea20d8f4bfd08c, 0xf49edbc4f49ed0fa]]
def HTl8 : List ℕ := [fw [0xe0ce46a7de5fb215, 0xdd13f434d9608c74, 0xd7ef2d9cd3c10e32, 0xc995a159c435ef6b, 0xc2feacbfbb3283fa, 0xba42d25eb8773f3b, 0xb2c22d74ae6aefd9, 0xac48d345a8a52708, 0xa1d93ba19e9dcc91, 0x9dd2fb619a307d23, 0x99ec87f29983e90d, 0x966f392b947a0cea, 0x89db69078993e051, 0x87fe29b57ddad0b8, 0x7560e762741c6e60, 0x70ba37ee6b1ab9ac, 0x6a59cbd16a255590, 0x696a62f56388bc5b, 0x5f5b93b25d3d29f2, 0x5688c7605131d040, 0x4bf35a0c45dd57de, 0x44d4d1ba41bc8bd1, 0x40e806a13ffed282, 0x37e70b99379b33e9, 0x3314328131ccbd9d, 0x2b99af182ac75a3e, 0x29a94d01292b94ac, 0x208f9cfd1f57d52f, 0x1d08a2331c9bd42f, 0x16ba2d951610befa, 0x151b6c2114b31560, 0xc4e1c6b004ea47d], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff24cb41ff158db1, 0xf1def9f6ef6c27d7, 0xee1f3087ec1dbcab, 0xeb6cea8ae7b29817]]
def NB : ℕ → ℕ
  | 2 => 1
  | 3 => 1
  | 4 => 4
  | 5 => 12
  | 6 => 34
  | 7 => 21
  | 8 => 2
  | _ => 0
def HB : ℕ → ℕ
  | 2 => 0x423ccca8
  | 3 => 0xa406c7c
  | 4 => fw [0xfbf589d0ab72e11c, 0x4cf5708901ae63ce]
  | 5 => fw [0xf0087be0ddcc461a, 0xcd029351b4649852, 0xa04b57f887b5f0bd, 0x71c66dca57f50dfb, 0x4365ee572f0cd252, 0x1986191f00583615]
  | 6 => fw [0xfe3e4c47f6dc6afb, 0xf1a95071eb0a83ec, 0xe265129cda13f7b9, 0xd1c0a5f5cb8efc42, 0xc53fcb5abb546d30, 0xb4fafd70ab032ac9, 0xa45073499cb2c460, 0x9419f71c8cc8fead, 0x8392af537af0a49d, 0x72b20d146ab535be, 0x6278b6c65b81bdb7, 0x541d88c14ba907f7, 0x42b490c738af2608, 0x32bb6bda2b70f44e, 0x2328ff421bfd961d, 0x154220e80e172f8a, 0x6502068000927ec]
  | 7 => fw [0xf49ed0fa, 0xe801a3cfdce5a750, 0xd23a6e36c763500f, 0xb9af7963ace44fdd, 0xa1f6965697e2c595, 0x8b1ef6687d00bc15, 0x6e92ce7662dca834, 0x56ee2e974951b884, 0x3a26b88b2dea4c97, 0x2321b6a6181f6aca, 0xc3203bb0012e023]
  | 8 => 0xe7b29817004ea47d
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
def PTl2 : List ℕ := [fw [0xd213000b21200082, 0x1300072230013221]]
def PTl3 : List ℕ := [fw [0x73214007, 0xd342001121300102, 0x3200262320062321, 0x1e223001b22100, 0x1130200612240008, 0x331006f324002b24, 0x1000f23100432130, 0x2c321001d204002, 0xd223001b20400102, 0x3400163100045313, 0x21223001f22300, 0x1b2230015223001b, 0x2010007342000322, 0x3007322000153140, 0x23010037a30004, 0x2420072321004c3, 0x2100232140025232]]
def PTl4 : List ℕ := [fw [0x11a341006835101, 0x1521400b22320076, 0x3400083215007f21, 0x5018224201003310, 0x123242012224100f, 0xc302008520300622, 0x501102210032210, 0x160231025c20500, 0x1531400d230100fa, 0x2430167342028423, 0x4002a22402493020, 0x1603420143212024, 0x3020163220006b2, 0x15008733200f1232, 0x11730200ac34200, 0xb8303000235101ba, 0x31400d024102d830, 0x5001d20501383120, 0xc12530015205002, 0xb213011432400883, 0x32009ea130110343, 0xd933000f223000, 0xc630301e821300db, 0x23200ae204007e24, 0x200d924200b53400, 0xae205006e252010, 0xb31002b25101007, 0x3100c33140220203], fw [0x23322000ce20501, 0xc3310016632400d2, 0x33200f8224001d20, 0x400eb24500152040, 0x23925200e0341021, 0xd22100ce34300cd3, 0x4200753200083213, 0x16620500b621401, 0xdb33200b834200f3, 0x230000325000a721, 0x4007821301932050, 0x87214025c21300e, 0xd314007322500753, 0x410073341021d231, 0x58224006a21200, 0xc63040058223005b, 0x34100d1224004223, 0x2003834100332340, 0x323410193221002, 0xb223008230401503, 0x40000b224016f242, 0x15223005f23000, 0x10234000c2340197, 0x3300041232021563, 0x3f24300a82050, 0x4224008233100b, 0xf214004fa4101432, 0x43007d221001b213], fw [0x59242005624300, 0x55242011022401b1, 0x22401ca223004024, 0x20027221003d2430, 0x2a2320041253001, 0x4320003624300103, 0x2001b12230026242, 0x1a8224011421400, 0x1a242001b25200d9, 0x24100f8323020173, 0x4018b225018b3430, 0xa8204017f234002, 0x1232004323100fa2, 0x50003f2230017223, 0x30331003423100, 0x2e231011022500dd, 0x22100cd310004121, 0x30220205000c3100, 0x7f21402ba302016, 0x22320153341001a2, 0x3001ae32501ed205, 0x11f231020ca1000, 0xb22500622040106, 0x221009e730000d33, 0x4027a24200e92210, 0xc8204010d224010, 0xb343018022400192, 0x21004f7100070250], 0x5e24300ce213]
def PTl5 : List ℕ := [fw [0x21f25300d120201, 0x2634203ba21301db, 0x22101f622606ca23, 0x1018020600c50000, 0x21f214014333203b, 0x321020224305096, 0x400502210210260, 0x20f26000a400001, 0xe825101e423101e0, 0x24301db253025a34, 0x1074c20302c32400, 0x60a23201f424003f, 0xc2320034203038f3, 0x5201b825101c9230, 0x40e64101be26101, 0x1bb03072230505d5, 0x3030359202019725, 0x104ed32101a92620, 0x4fb21303e7314004, 0x60000188251019d2, 0x3202f8b02003b000, 0x16734100cd21301, 0x73253016e2430169, 0x2410189240018421, 0x201e523205a62360, 0x2d421201f0205025, 0x3321040ea5200b37, 0x3000ed221014a253], fw [0x509a0302cf24202, 0xb525102b02510119, 0x21402c821202aa25, 0x1006234100652120, 0x252310397614036, 0xa21607a1320013a3, 0x21003d21004f1350, 0x50a31002b526202, 0x8b2510261a500283, 0x25101e0260011ba5, 0x300b37400235a310, 0x67423203a4241027, 0x251011d20601f7b, 0x13026e243027f262, 0xaa214035924201, 0xdda5000dba14037e, 0x6340375321035022, 0x1044420504cb2230, 0x6982430348212002, 0xb2210240251022b3, 0x202ad221004d302, 0x235231027c34002, 0x33243036c33101be, 0x214068235101fd22, 0x36933205c52040, 0x22c25101fb21500c, 0x5b43006e21506e82, 0x1500802030228202], fw [0x364242056620404, 0x9723101f7a5307a8, 0x2130374212002c22, 0x46b3000a4b240, 0xc5a230046a50017, 0x3252013a34004422, 0x120350253003ba50, 0x72d226010631400, 0xce221003ba3400cb, 0x23100fe321025a30, 0x101ddb2002bb3020, 0x4132130034205012, 0xf20500e634101252, 0x403222320260224, 0x1d0312050920405, 0x6c35002c32210122, 0x2210299a4000dbb2, 0x6a320400602030, 0x41d23002e722601a, 0xd20600ae34003162, 0x410459221019e226, 0x2f123100dbb2400, 0x4220304322210012, 0x21402e825100b375, 0x46741026a3020, 0x5522050182b4302c, 0xc2610509a04058b2, 0x30284312016c205], fw [0x37215004134300, 0x2d2160182a23002a, 0x213064e35003ca21, 0x4003734302383310, 0x57bb2100cc202009, 0x1234002535100223, 0x51016130501db214, 0x3f5243000923604, 0xa0730000022603e3, 0x2540283206020a20, 0x6000534100192200, 0x261a53000435103d, 0x251037e73001762, 0x3100923430355301, 0xc5a5100c5a2403, 0xbd242018134000a4, 0xb2003b324100a4a5, 0x1d620603c32610, 0x80242013c340003, 0x8234003420400312, 0x35036e232011b724, 0x292150365b0200, 0x22234001e214023b, 0x226001b214006230, 0x100a463100112340, 0x365a040380203000, 0x8224013a34105662, 0x500722500368231], fw [0x2b522004e726001, 0x22223072232102c5, 0x341032821304fb21, 0x10322401062320, 0x2f21000a463504c, 0xa26002a634004bd2, 0x6303e92010084232, 0xf234104b726000, 0x6220300ed34104b2, 0x260000e210014c22, 0x3029434001922030, 0x92312002523200b, 0x822500e722100992, 0x103e621300ab213, 0x137215004033100, 0xb13410261b130031, 0x321008f245010a22, 0x30089232003ba120, 0x923530645205008, 0x7245002b22302cf2, 0x200365742006e235, 0x6c22300b221604, 0x31242035e26001f5, 0x361061a205004f21, 0x2005722600512120, 0x198305004e216043, 0x226100b4234004c3, 0x5100aa234003b234], fw [0x1e1343018020401, 0xcb2360002203007c, 0x35002f720501e021, 0x2013723001b52250, 0x410b43052e221078, 0xd232006322004ea3, 0x4002e02150169225, 0x561213019523601, 0x8f232018c2350186, 0x216017f215017e22, 0x300c5a20007e2160, 0x4a0b1300af21000c, 0x4224018034105222, 0x53004c230006e216, 0x4e2205016e22505, 0x960500122160164, 0x213021f242010522, 0x400eb22601562160, 0x15321204f7251005, 0x82130180205011e2, 0x2103642050365a03, 0xcc206014122502, 0x35a5000de223006d, 0x202013d22500c931, 0x201b622501423530, 0x1a4243027f221072, 0x2340013324100ee2, 0x26012b2250056221], fw [0x1827300046b3202, 0x60225020c2030037, 0x302028c354059b21, 0x304e220300753040, 0x230215027a23600c, 0xc203041a22402773, 0x410444206026a215, 0x22733004a0a5302, 0xf7204040922002c3, 0x24504a070401dd60, 0x4032b341019e2240, 0x4e33300291215008, 0x7203024a216049f2, 0x603ce34002aa243, 0x1a9212044f21505, 0xec2420181210039f, 0x205036574301ce31, 0x3022a21300042600, 0x75203003731205d, 0x526205f4b2000b3a, 0x5200bc2130216226, 0x36e215008e22100, 0xb221502592230516, 0xa500202225019c21, 0x301fa21501992210, 0xc573101f5343017, 0x420601e122500a47, 0x4000d6221036e224], fw [0x3ec2200046b2003, 0x443410182a13006e, 0x23205b7210003bb2, 0x3ee22500312310, 0x46720038d234000, 0xd22002c1214003b7, 0x200487341004d314, 0x55f321017420501, 0x2231402582320036, 0x225022c20402e722, 0x509a0500b3a130, 0x3632430284352028, 0xc21500a4a14004d2, 0x1002e624302e5235, 0x3b935202b032104, 0x1a22602e6352003b, 0xa3100aa231046a20, 0x4044c340007e2140, 0x14532403b9343059, 0x230202d534300382, 0x30006e2140336234, 0x11e22504e332005, 0xfe2130046b4102fa, 0x26003e730502ab21, 0x605e6204005a2210, 0x3b6a410244303029, 0xd215009226200342, 0x6029f3140234206], fw [0x5633201dd71400, 0x89231006f2320128, 0x2300087313005d23, 0x51673201212020, 0x3f334200db74003e, 0x7223050973404462, 0x200072252006e230, 0x19325100b922103, 0xe5343023420502e2, 0x21600f23210235a4, 0x105ba20303bf2310, 0x17733003b9353017, 0xb33002c4232007e3, 0x42082c3300842b04, 0x80214001023200, 0x6e3420571214039a, 0x21303fc234039e34, 0x20566206041a2250, 0x39934304a0304044, 0x7221015621300652, 0x4207282420366226, 0x36021306a422107, 0x9c20503653430356, 0x21500b3a5103f821, 0x2003b63400c5a030, 0xa4a31079c206034, 0x721503a8212071d2, 0x6205092050508204], fw [0x3926001d230200, 0x3223104b4314002c, 0x2620133202064520, 0x6025b22302ae2120, 0x832600044332038, 0xf312045423504b43, 0x1501162420190321, 0x34221014f21203, 0x892140248243044c, 0x2130516a1400f924, 0x10284342061a2060, 0x20a2050444223001, 0x2215023121503002, 0x302302140262243, 0x43a21605a236100, 0xdf212028c303011b, 0x6340436232022724, 0x11e224021d2320, 0x23420402e7225022, 0x7320025834305872, 0x1501d62050197220, 0x4bd231077421407, 0x3434100a423101dd, 0xb2107ce2250046a5, 0x203b034300f82120, 0x11c230008222600f, 0xc351020323104032, 0x350103301003ba52], fw [0x3b3200299a2000, 0xa463401ad22100ce, 0x2620025235050735, 0x300f320502eb2130, 0x4fc321054e305009, 0x9252013523200b92, 0x6100933020556234, 0x1021400a326200, 0xa1260008625304da, 0x215071ea01063f22, 0x1df34000752020, 0x70926004a0b04054, 0xe22507dfb0100b3a, 0x2300942400073243, 0x6e210008b26000, 0x7226300b22140169, 0x22602d2321008026, 0x4015521605dc3050, 0x38c21504ad21500d, 0x6203004923204ea3, 0x5003a12320123240, 0x516a13015123200, 0x5d2620444224002c, 0x2410489215048823, 0x5013a30505b33050, 0x20243017d341048, 0x8341040b30301802, 0x21003a2400014223], fw [0xfd2020, 0x4674001f0206059, 0x534201c321300a52, 0x300261634014f252, 0x11ba02058124301, 0xdda510231212003b, 0xb4201b8232013124, 0x3006426005762160, 0x9c33001a921306e, 0xb361021033101262, 0x53040eb32008f330, 0x21f212056835301, 0x15242012e2600509, 0xa020235631054722, 0x50842a0300fa2520, 0x16a212009235200f, 0x3242002b22005a02, 0x1204b431600e7253, 0x10223000df25301, 0x31005b632101ec, 0x230011d20500f824, 0x2055220400d22210, 0x3bd21000ef26000c, 0xb3210299a5202e22, 0x14004632001b4216]]
def PTl6 : List ℕ := [fw [0x175340024736001, 0xa7641018a30400ee, 0x2410001b630000b4, 0x200b03210537a600, 0x36d213007c330039, 0x6f5004bf34002792, 0x2401a2645028a207, 0xe362302fa20400, 0x3ca2100180000105, 0x23201e4a60041fa6, 0x400d32270415b600, 0x176620019d645006, 0x3205006720504532, 0x602f834002c9204, 0x228720041aa6103, 0xa214048f2400417, 0xa2501fe34102ba20, 0x401a03120101a630, 0x26e32104c1204002, 0xf204009732100ea2, 0x7200d92210392217, 0x34b21700d062100, 0x900002a82250463, 0x204028a206021420, 0x5027120602f22030, 0xff350013a250021, 0x6616000100003f82, 0x5000000003f7225], fw [0x48f23003c622600, 0x30303002622102e6, 0x20403d320504d733, 0x29532104442060, 0x49000012822104a, 0x20703772040134a, 0x6401102210095342, 0x39221503c635304, 0x292260428226000d, 0x310003e000012d21, 0x5029c2050035a030, 0x3c0000009a64022, 0x8b400353b02038f7, 0x2000350000385321, 0x1f920700ed24000, 0xd871500382210182, 0x22101acf12022734, 0x1122700160a600, 0xfe2430286226027, 0x3630028433000be3, 0x51003ea60002b000, 0x10c270002a00001, 0xca62601af6450147, 0x360006c34103a722, 0x50106260010ab030, 0x1ac6340119a6300f, 0x7241047a20701acf, 0x53010327000ae605], fw [0x1a03004332101, 0x3f25103e3a1503e0, 0x205001730104a020, 0x601c6221003ca010, 0x19213001b20602b, 0x5350002b22100ea2, 0x2401e464102c4312, 0x134634013361002, 0xc221701ee3130335, 0xa6000e3a60003a20, 0x303c437002b33300, 0x4ad330014e320013, 0x425103f9205029b6, 0x400049b420057204, 0x8436002aa21200, 0x5800001ace34042f, 0x221004d305015234, 0x3015131304d52040, 0x273a0201d6704003, 0xcb6300db225013b2, 0x7002b53060330302, 0xeea41011974000, 0xe533000ef3210035, 0xb52039f232050ba0, 0x3012f27000ee7420, 0x70352047a206039, 0xf21404f8b5001f72, 0x32041aa640018a54], fw [0x15525101ace3002, 0xf4326041a65002f3, 0x32504e1325015226, 0x10058a6404072360, 0x2e53060321330029, 0xba0300bc32103ba6, 0x40361240010c204, 0x60b13023a23201, 0xacf1400812040022, 0x2320472206020724, 0x38d214042d2070, 0x3b62040087000023, 0x231022f21303d93, 0x70001b2130495206, 0x3f620603f522603, 0xc9340019b35001ac, 0xa5003c52320119b5, 0x102853600450a610, 0x1acf520167305010, 0x207013371304177, 0x401ac405016f206, 0x1e31001f070404, 0x3e231017cb6201f0, 0x634016634001c921, 0x203243300041a640, 0x12d217009f341014, 0x8270009f740003ea, 0x2402af2210146270], fw [0x234631009fb5302, 0xf0243017e6150087, 0xa2401ace2003ea74, 0x2d23130141a600, 0x145710030a21701f, 0x721700eeb52000c2, 0x2403f6204002f221, 0x249312000634000, 0xde3520071a63022f, 0x22400dc720019820, 0x404d9b0302593210, 0x177240038fb62042, 0x320501ac50001282, 0x140087b53005b221, 0x2e5350017424001, 0x9732102a63140170, 0x261038c2200060a2, 0x4003b23201b23410, 0x134a51048a22400a, 0x30000303305016d2, 0x70021f2040483340, 0xa2000041e22101, 0x70a6000a6232009f, 0x123221015c24, 0x1021665601782150, 0x41e3530133740015, 0x522501542260071b, 0x5200a12310173231], fw [0xa62033622403, 0xc620704ce20500dc, 0x620048620500ee00, 0x87a03018d2020, 0x3aa7320051210013, 0x371401ae27001992, 0x2600ed22103c6205, 0x3b215033da0300, 0x41b0401c431300f2, 0x37004e9a61023023, 0x32b20404623530, 0x195231006423200a, 0x3a60002ba2103312, 0x20017ea03012a214, 0x19125100b820400, 0xb9312000c21000a3, 0xa53016073000a2a5, 0x2002332001782170, 0x29ba600271221018, 0x8241028c23000d40, 0x134b2100d0000, 0x9ba64018123102, 0xcea1303942500022, 0x21501a7a63028e20, 0x401c820301a2a630, 0x49da64017b231053, 0x8204018c23001c82, 0x21036d223045e340], fw [0x2dc22104a461200, 0xdcb42001b202042c, 0x35001bd241001731, 0x40429220017ca500, 0x92220008f251029, 0xc221047536003af2, 0x401b8241049f312, 0x480206047534001, 0xacf54000c2310348, 0x221045c20500d8a2, 0x400af202016d2040, 0xe8b13029732100d, 0xa6401f23400292a, 0x6001a13120167303, 0x31732101bf24000, 0x58b1402f3330043a, 0x3400022210044220, 0x4019da0300097350, 0x27120500a5214005, 0x720601c374000dcb, 0x43027421203da303, 0x28622100d322604, 0xc120601cf3500119, 0xa2101ac40400d4b6, 0x3000174100f82210, 0x1a230315305029, 0xa203000073101a72, 0x4101a26130396f04], fw [0x160b5001df25100, 0x497310000a6404b8, 0x2370049a62048020, 0x30386204019d2130, 0x351232029e341011, 0x9b53013d20300192, 0x504c9350006d304, 0x44f30501cc33000, 0xb425200417350041, 0xa1200843100101a6, 0x1003e73504833500, 0x3e2740038d217003, 0xc745003ca23007b2, 0x24019230302f7b40, 0x1a7a41052d20301, 0xac73001ace3202c9, 0x2070035a6201bf22, 0x1018222004f8a630, 0x17eb040011303012, 0x2b50011325001842, 0x400f235001da270, 0x16133101c922601, 0x2722102cf204002a, 0x74501d320602c431, 0x402fd33002853300, 0x64214038530500f, 0x820200e8a25001e3, 0x5021b3600159320], fw [0x1202130071a1200, 0x6a30400e22070384, 0x232008e340038f72, 0x404247400335a500, 0x104312001822001a, 0x271400bc214021e2, 0x40002ba65002aa16, 0x132a63002d34101, 0xacf3002a0240038f, 0xa620060a6304c020, 0x60140b5303965000, 0x53820600a0352020, 0x624101ca60500dc6, 0x23002d33201d3207, 0x18a6304e721201, 0x2d2160132b520208, 0x2060171221006421, 0x122a6404952120, 0x2a720032f206008, 0x43300119a610216a, 0x130460350009a321, 0x2e431201ab20402, 0x26004016060008, 0x303019db040009a2, 0x1007532001e72510, 0x33832100e2204005, 0x5330010aa15008f2, 0x140001a260289207], fw [0x3f9206002aa1401, 0x473400473e310101, 0xb010024225003824, 0x3dc34002d96040, 0x16c3300342216014, 0x2212028835000e8a, 0x405382050469350, 0x3a4340007b30400, 0xb820701052100236, 0x251009fa23002d30, 0x100c120602773030, 0x4d12050246230004, 0xc206017422002452, 0x70038f3200230251, 0x1e930402e3a6001, 0x7600002422700208, 0x207000d234019c32, 0x1022b251032f2050, 0x293130170000044, 0x124004a96040145a, 0x6103d32060049a64, 0x389321000220303, 0x5e2040009a23003e, 0xa610087a63003ca2, 0x60069b2404f73200, 0x140a640001a24000, 0xa630035a6502182, 0x2102a822103ca705], fw [0x1f72140009a0102, 0x79230000c33100dc, 0xa63011c250002e20, 0x6017ea6400d8a200, 0xce20300d8735035, 0x20301aa30401002, 0x6017ca5202f4240, 0x2722700087a6500, 0xd4745004a21500d4, 0xa2300d073500d0a2, 0x1000535100412120, 0x19d61501c3650015, 0xd21200c32040176a, 0x130049a630071704, 0x1a9205003a21301, 0x7ca60041a7400170, 0xa53037f204047372, 0x10041a1303086340, 0x306651003ea6300d, 0xb22100b424301db2, 0x4002e2120128220, 0xa50003ca2401, 0x7821602d8a6003bf, 0x70500f6330051030, 0x400423300060a610, 0x1832200334232025, 0x1251006070502f76, 0x32049eb20024a241], fw [0x1afa1401ff72001, 0xa746010aa230228, 0xa60030eb50001130, 0x2002a21601af7120, 0x2d342011d350035, 0x3645000d32102643, 0x3001017450101a23, 0x35423000ae72500, 0x2423700293430069, 0xa35003a204006121, 0x5035d35000263610, 0xf3225033d642019, 0xda64003c713001b2, 0x1600c12020239a13, 0x1eb742032373000, 0xe3b1302633500335, 0x614009fa60001c32, 0x10254a04027a2210, 0xa3a6201eb70200a, 0x2a6400ca2040396e, 0x3009fa2503c6204, 0x9b725005721600, 0x1321600e87460051, 0x21402fd340007e20, 0x40058a2303236310, 0x53232026f251004, 0xf21400e374501327, 0x400e3a230368332], fw [0x9fb41005121200, 0x320403c62210471, 0x2170001a0503a9b0, 0x201da31200aa3400, 0x20a37000be332047, 0x533000dca5001c3a, 0x1500a3a6101d6b21, 0x42312009fa2400, 0xdca64006a30503a9, 0x702023a21401d320, 0x50049a50007c3500, 0x29734003fa340002, 0x720301bf22003e13, 0x3000d8a610090212, 0xe8a0301a420402, 0xc020500d4a260122, 0x731008d21202b532, 0x1003f21502ed3400, 0x9223601b2301004, 0x83510119a2304623, 0x50004533101bf227, 0x50120501cc36000, 0xff340008e321006a, 0x30601b2332003421, 0x500c320702fa2030, 0x312160403a21031, 0xb204026c23000ea2, 0x403502040105312], fw [0x396f0100d022100, 0x83236004333003b0, 0x330008c331005f20, 0x4003b21701f0a530, 0x451232007a21400d, 0x8a6300d4a2402082, 0x500d0a230072216, 0x2c020602c925302, 0xe3a53009f72001ae, 0x25200c1214007834, 0x3014573400753210, 0x21422102d8260008, 0xf32102d627001e4a, 0x5400632040063231, 0x41616047eb5004, 0x91330030b3040068, 0x341002e2130134b2, 0x4052135000222170, 0x140a2300b2245005, 0xa2170239a15033b2, 0x4002d9a120377207, 0x1d6a5300c320604, 0xd735002383500053, 0x21702cea5300eb20, 0x400eea350132a120, 0x1f0614004723000f, 0x825002a520404bb3, 0x7002c82120358305], fw [0x3fcb6004f420400, 0x96342018434200fd, 0x21200af212031027, 0x1f320400b53410, 0x2f72320121321035, 0x7b12017072402cf2, 0x5047034000b2361, 0x101a2400b133100, 0xad331027f3300132, 0xa15006963100eb20, 0x501e520603c63410, 0x26226038a30400a, 0xa34100a023602546, 0x600a43530309221, 0xa832100ec24200, 0xca207000624301aa, 0x370028020400a420, 0x4006b22700e32230, 0x2ed360012021000c, 0x933001d321202383, 0x40000e3300202330, 0x94217005121502, 0xa35000ea2210050, 0x2120058626008f22, 0x600e3a240122a250, 0x17d360008a216000, 0xe210004c2130119a, 0x2502e1270000d330], fw [0x133a130239a1401, 0x9c30401f320702e1, 0x20401c635200e432, 0x1001866203072210, 0xdd21700bc304041, 0xfa60012424300953, 0x720123234008c321, 0x4b305033127003, 0x271300db35103fc, 0x740006a307013b34, 0x303262700302a030, 0x9620029e340012, 0x215033da63014e2, 0x40021b340019a352, 0x122a2303ef30400, 0xe22050119a2402c4, 0x3040145a25034720, 0x60125203001b2070, 0x72000c5332015, 0x620601ba22502cea, 0x20329330017e735, 0x64217010521202, 0xa7204017c73101c8, 0x20603d721200ea20, 0x7004622400be3520, 0x1b2050108215010, 0xc203036423102da2, 0x40140a25010aa24], fw [0xe3626010c21201, 0x1e343031b2500117, 0x35101c3a23010d21, 0x6018534003512170, 0x3383500113321028, 0x205007d30504a02, 0x503f6212043a350, 0x105213001e30301, 0xc8204007d321017c, 0xa6400c936001fd20, 0x5028a20400262250, 0x3e13400252221018, 0xd20402fe304011c2, 0x210137304005c330, 0xfd21300c120500, 0xdf3400145a230103, 0x3430364270017d33, 0x2cf20301197130, 0x1e225000f621600b, 0x23430018a520141a, 0x2300f8341033d242, 0x4f23200ee23502, 0xf7a32024d22101eb, 0xa60017ea2100f336, 0x1028537002043500, 0x37a207047a205017, 0xeb31016072400812, 0x5012e21500ec351], fw [0x22216050120404, 0xd734004d03400396, 0x40400812070306b0, 0x30105214017ca630, 0xc1204013e232015, 0x620400a2a6101982, 0x50058a6002b5304, 0x10a62101eb74303, 0x19203011b3400488, 0x332030271404bb33, 0x60101002040, 0x239b020018a51009, 0x631201e47310087a, 0x600170a620521330, 0x4493210145a6000, 0xf234000fb2030535, 0x250025d32001a270, 0x5028832103092040, 0x94302021f30501c, 0xf3400292b43033da, 0x42005862001f9206, 0x377253008f20404, 0x3563401d6a610030, 0x312019d613020234, 0x1e3350028e2070, 0x124351011d227030, 0x2b0400a8203002ba, 0x63002aa13009f741], fw [0x38f740026f34000, 0x18640009530201a5, 0x3200001a21012733, 0x10198206025c3120, 0x1d6a620372240019, 0xc234052c30404cc3, 0x1302672240154214, 0x11312014f22402, 0x34a6002b63320134, 0x636050ab50013361, 0x6030ea60009f7300, 0xa4221009b630048, 0xd23002853500069a, 0x3100122120396a02, 0x396f54014f35102, 0x54a02042524001c3, 0xa2600d633002d900, 0x347205013b3120, 0xdb323038935003f, 0xd33003542500060a, 0x6001493310289206, 0xd322401cc35000, 0x49a03025934001ae, 0x20201ff72101ffa6, 0x301c625004373050, 0x1f21602ab205022, 0xa3500463206034e2, 0x21002ba3101db207], fw [0xca20603bd20302, 0x4f3400371240018d, 0x342014e34300dc73, 0x26243053d7050, 0xfb205019d61401f, 0xfa64018534200aea, 0x3100b4220003b214, 0x1f1214008825001, 0x7a21400eb21201c3, 0xa240396e04017921, 0x5004230202e3b230, 0xf42120392204000, 0xd320019d101017eb, 0x610058a030522350, 0x2397350239a6201, 0x9c30500292520467, 0x2040234a62024734, 0x9a2001eba650, 0x222140373304020, 0xd204024733004362, 0x6000d34000fe210, 0x396e32018b20403, 0xcb27001af2140165, 0x23202d9b52019c30, 0x6009ba6002e53040, 0x14162602a3232010, 0x205028b22103942, 0x3004a02210133213], fw [0x3baa6001c123004, 0x22510008301031f, 0xb510228a6401a820, 0x6030ea2301f92050, 0xf631201ba202012, 0x9243018222704247, 0x2000ea20601e8213, 0xfd2020396f1301, 0xeba64008f21000d4, 0xa210302a64022035, 0x200dcb5200433500, 0xdcb6204d1203039, 0x6e51009d303042d2, 0x601a532101a4353, 0x1af614006c33102, 0x8920502672260220, 0x30200b9330002ba0, 0x4001b204028b2050, 0x3a93020112213000, 0xf21000af20504972, 0x401922260174221, 0x1d7213022034302, 0xf83500030302018e, 0x21603e12420396b0, 0x3019d715029e3600, 0x6b2260192354019, 0x134102e3a5401e63, 0x43018621604f1250], fw [0x2ba60050064103, 0x1521400103130069, 0x231022c32101acf0, 0x400d6324044f2040, 0x37a2030351216019, 0x722503cf30202432, 0x24042d2530117350, 0x8313021123001, 0xc021401ace1401c8, 0x364000320200eeb2, 0x1029e370021d2040, 0x396f03020132101b, 0xc2160159225027b3, 0x320018a6000b7350, 0x396e14038832103, 0x213210367221032c, 0x20401ac105004b30, 0x403f821201ace240, 0x2b53700076221027, 0x305008623101acf, 0x51023720401ffa62, 0x38fb200396e5002, 0xcc3030239a1203cb, 0x20401b635404bf30, 0x50234a6401b43430, 0x19b3120467206001, 0x30104e9a6000dc7, 0x2300a3a010148224], fw [0xb02420254a6300, 0xe220600f32210036, 0x2300128321038421, 0x701e4a5001fd3530, 0x393360001f232023, 0x7205010520402432, 0x1401f6321001b212, 0x2c9206018023202, 0x13250004835000de, 0x312000922002e537, 0x1ace54012d2140, 0x2b435000a2a60007, 0xd304001e32103ea7, 0x3004efb03037f207, 0x1cc340019c30701, 0xe323701eb3430141, 0x620017321000eea6, 0x104ea60504003130, 0x32c206035a320001, 0x733201cc37001242, 0x2501f32050228a62, 0x4412430292a6301, 0xa137203b722001ac, 0xf10008c343023b31, 0x3047537002c92140, 0x3a9b5001a8205021, 0xa21302cb30401ace, 0x4028622502b4351], fw [0x424b21017066100, 0xc534000963520094, 0x35200e8a21042d20, 0x500f236000186410, 0x292a6400d3231039, 0x6a5302c020701092, 0x3202203530377206, 0x1f215002121000, 0xb13210018620021d, 0x351034720400ee64, 0x2e720303c43300, 0x19db6102ed330032, 0xc20501db212011d3, 0x2104bb3400218202, 0x27b30100f932100, 0x2a616009ba020067, 0x206002821001acf5, 0xc121300096450, 0x21a20400d8a21025, 0x4731018d20301a7b, 0x51017a3200001651, 0x1e52040009a0303, 0x4b232026722500f3, 0x226003d221000730, 0x40302614017e6210, 0x432101ac504000, 0xc323019221002c22, 0x1604623400202216], fw [0x14e326039824300, 0x7a3430230226022f, 0x22600b232004d736, 0x239a1600be2100, 0x4833300018a62036, 0x42240133101040aa, 0x6001d42250307240, 0x1d2210010820400, 0x6b24303583400041, 0x6450249216003e64, 0x5024122702523540, 0x2c63320282242039, 0x8220020a340003c6, 0x150069b20024b353, 0x2fa205043e20404, 0x2c3400035634003c, 0xa030105305003931, 0x3035c21001162130, 0x1bf225013361503d, 0x933002e3a630140a, 0x6100dca130396103, 0x133715005431203, 0xb72260316350004c, 0x2040337220023835, 0x1003721000e22310, 0x22a2170134a61043, 0x834003964030292a, 0x51020a32102c0204], fw [0xa3a50037720500, 0x78321032f2040138, 0x34302ab225005720, 0x204a020402763530, 0x2c22150060645032, 0xd220022e30300122, 0x2014220202dd330, 0x15032103c620602, 0xf220402052240460, 0x34000dca6100d631, 0x202703640396e120, 0x2e9321006b225031, 0xf734031fa6101acf, 0x2404eb2700396503, 0x13b262029d23202, 0x99204001b20300df, 0x36000ad221043833, 0x586450435a600, 0xce30103d3207043, 0xa3700463207019da, 0x6103762250134650, 0x51130400a820400, 0x24210028a20504ca, 0x226008020600a731, 0x2049725002043300, 0x5382070128305047, 0xa20400af204001f2, 0x170396e53030e714], fw [0xb8206027e22003, 0x642260057212025d, 0x3430035a020058a2, 0x288351017b3430, 0xc93100398225017, 0xa34300c121204b42, 0x140273a5104a9a60, 0x17e7150101b0300, 0x2aa30008764101d3, 0x2040310343025136, 0x2009820602503620, 0x1bb3120134a04050, 0xd270013371602c92, 0x501ace12007a320, 0x19d713017422600, 0x2b620016521404d7, 0x37000cd312027b23, 0x6033722500262200, 0x2c522102b7221017, 0xa12039650500ce3, 0x1300eea3003f9207, 0x1b0204007163401, 0x4d243000d350001c, 0x32004e0320052234, 0x3fa33002a82430, 0x17b3250396f34012, 0xd23202a6234031a2, 0x60033250051b704], fw [0x145b50052e31201, 0xa1342000970101bb, 0x32401f0a51031822, 0x1f920402082040, 0x30a2160024332000, 0xf31401aa30601a7a, 0x30093213037a204, 0x465220024c20502, 0xff214048b20403ea, 0x75001a261503d320, 0x4050ba60031fa650, 0x1b13500198207014, 0x220502de232031d3, 0x52019da13006b221, 0xaa2500000a5201, 0x8205029e3530436, 0x20401d720301a7a6, 0x1018322503762260, 0xb432401ace5201b, 0xd22103ad22501d42, 0x2400a36340003201, 0x18031300a262304, 0x67205028c21202d6, 0x22002d6243011b35, 0x1c3a21009b6450, 0x30ea650067204032, 0xc207006522101dc2, 0x2100a92200310352], fw [0x12a232004632503, 0xea76003033040289, 0x2040041a6200d630, 0x20088204031fa630, 0x13361300f7343001, 0xa251013f25000ee6, 0x410018241028b204, 0x38232100e865602, 0xdf23000f13130080, 0x2030173330001423, 0x10018a2002ad3300, 0x47c3600173321001, 0xd270002ba340396e, 0x2000a202032f207, 0x30ea61001826200, 0xd8645017823203f9, 0x204015d20201ace1, 0x300d0645029c2060, 0x2bf33101aa35000a, 0x924301bb30303002, 0x250285340009a340, 0x4eaa6001ace5000, 0x9ba30007332101ac, 0x10400dc3120176b5, 0xee63503b63510, 0x4a204033fa21014, 0xa0303312250134a, 0x300083221027c321], fw [0x18a41001434300, 0x133130069a140058, 0x2200060a23012264, 0x1012a21503caa630, 0x9a60006b22000d, 0x8660004161200482, 0x21029e3500047231, 0xe331019e34000, 0x25221013361200e3, 0x60500c120701acf3, 0x20458204042c3600, 0x537a50000a203034, 0x223201ac50202b33, 0x6002f63430364225, 0x1c7330003824100, 0x6132100262270081, 0x20602e2223007834, 0x3222100b82050, 0x213204002f22300d, 0x8a60042d204027d2, 0x24033fa230176a60, 0x228b52010161503, 0x9610002a633203bb, 0x74103ba73403bba6, 0x3027b221032a2420, 0x535001ef30501a, 0x7a21012b33201433, 0x2401663500053204], fw [0xeea62034622101, 0xa3204032721300fe, 0x321018b20600cb33, 0x3bba6503baa250, 0x3cb610065205037, 0xd230016b32104dd3, 0x4004603600141645, 0x16c36002f833002, 0x26305014064102e7, 0x206047920400a730, 0x20325204011a2320, 0xa533101d3213002, 0xb62104ac2040141a, 0x3002a625005b231, 0x173331036e24300, 0x2934202d8702013c, 0x34302c8204043734, 0x34720701346510, 0x1336450132634015, 0x7221026f32102f43, 0x21036e22000cb320, 0x396f02047720401, 0xf3206025c3300495, 0x204026c250005430, 0x4007734004613300, 0x237221040c321050, 0x33020071a62013b2, 0x4000923430463205], fw [0x93225035d35103, 0x4c227041aa63006d, 0x2130098261016330, 0x1009625103caa610, 0x1f323202c2214024, 0x6325027e2250417a, 0x23022b34301de320, 0x15620501ac50101, 0x8b203002e2020304, 0x332008f253008b23, 0x100aea14012a2170, 0x8a24301d7204001, 0xa340004c20300453, 0x21009b23000e2212, 0x33f221008520402, 0x30225022f2250134, 0x2300099260005120, 0x50085205020a3600, 0x2172200339232017, 0x424301ace1004753, 0x50007b253018a314, 0x2f4343009327002, 0xf331301456140437, 0x341042c370007525, 0x1009224000192030, 0x7323102ba205016, 0x615046720700702, 0x630069634022a312], fw [0xd5270018222600, 0xea20501aa31200e3, 0xa6300bc253029a20, 0x4015523101542430, 0x176634035020600c, 0x3205024524300cd2, 0x7003e2b2000db243, 0xb4253015224002, 0x1e34300696060460, 0x37003c7224025134, 0x2010433003bba640, 0x3baa2303b2240036, 0xd216037433100d32, 0x2500d0a6100bd270, 0xfd20402eb30200, 0xbb260019a3430174, 0x2250130204047621, 0x400a825300672070, 0x42132400cb321031, 0x9204024f33000a12, 0x41005b343005a343, 0x1f214016434301, 0x5620700ca20500d8, 0xa03016063401ca72, 0x2e20300523210, 0x3cf352000b210008, 0x7640018224304792, 0x6029273103cea16], fw [0x1043200233343, 0x1433202cd23001, 0xa76400013312002a, 0xb600381217015223, 0x100b7340034c2250, 0xdb2720133a6000e, 0x8a23002d23100d82, 0x60015421200df330]]
def PTl7 : List ℕ := [fw [0x3fa61002f20300, 0x5f0200312070031, 0xa050022b700045a4, 0x10704002f6040, 0x22a600019321004, 0x6100000fb30003e7, 0x34003ea720000a62, 0x47f300010b7000, 0x287300010100003d, 0x734003da62000fa2, 0x3002e1000041b300, 0x186560005f53000, 0x2a03000ea620031a, 0x600186040022a30, 0x13a060005e6500, 0xb51001e6040028, 0xb7000246050015b6, 0x3c7240037b040, 0x436030019703003, 0xb745003ba23001cb, 0x400010a520007b21, 0x11a03001760300, 0x1f6160017641001e, 0xa210041b60001f30, 0x30016b60001ea500, 0xda630026605000, 0x8b6000151, 0x132070045240], fw [0x44b30001170400, 0x3de5000331000017, 0xa520042a73003160, 0x40027e2000116020, 0x5f50002b605000, 0x140400417340041a, 0x7200050000014a73, 0x43100000400000, 0x28b5000167600013, 0xa7300026070001a6, 0x4001b63400187050, 0xa500003000003, 0x1a03000270700126, 0x1000020000037304, 0xdb70001b10100, 0x112410044a400040, 0x7450040a730008b3, 0x1f3130039b600, 0x1a1010010614002, 0xc6060026a700001e, 0x14002f607001da70, 0xda70002eb3000, 0x11a60000ab700007, 0xa60002b607001130, 0x4003160500347040, 0x11a620019645001, 0xa500005e540010a, 0x610001000003f723], fw [0x4103000f65000, 0x7b230047e400006, 0xb410043a600019a6, 0x100187030014a500, 0x54030020634001, 0x7a630009000001f6, 0x56001e6240001e64, 0x37b700005a6300, 0x1d6340004a530008, 0x366050003a6, 0x50047e5000366060, 0x456400002a15002, 0x7f50004230300103, 0x2100457310029715, 0x142510008b1000, 0x700000060000005, 0xb520030e50002231, 0x200377060005e130, 0x447350016a72004, 0x4a720003b230002b, 0x73000ab300001100, 0x47e60001261500, 0x8a70001c6450043, 0x7410043a73000110, 0x40019705000f3400, 0x28b400039b70002, 0xb1000046f200042b, 0x400003b60001db70], fw [0x14a300047e0200, 0x2eb7000341000022, 0xb600000a30003de6, 0x2970500007340, 0xa710033604000, 0x9b5000236560014a, 0x600019a23000c000, 0x5e63004672400, 0x1f250022645001c, 0xb70003cf030009a6, 0x3002f207000b0000, 0x61020008604000, 0x96040001b04001fb, 0x700008a63001aa02, 0x15060014a5100, 0x36a7000172410021, 0x64500077040001f4, 0x50030b50000a1000, 0x7a610009b52001, 0x82050018a130008b, 0x500006a520024206, 0xaa30001f72100, 0x8b510010b50001f, 0x614000cb50002410, 0x15b4000015040, 0x3c100000aa40000, 0x5103001eb7000026, 0x5000fb700004a60], fw [0x42705002360300, 0x22b300000a75000f, 0xb630044b50000aa7, 0x1ca730043a500, 0x77030011000000, 0x17350001a1200163, 0x300009602001eb60, 0xeb02000fb2100, 0x18a04000b1030042, 0xb030013a05000da6, 0x4003ce600005f240, 0x1ba61000ca62002, 0x46450001f0400132, 0x3000f000002fa21, 0x3d101000aa6400, 0x30e600030f040005, 0x5060003a05003120, 0x5001aa5100186060, 0x17a410023605000, 0x3602002c605000db, 0x23002c6030005f34, 0x18605001170300, 0x2da70000cb510003, 0xa210018207000ca6, 0x42b60001b7500, 0xbb510021a70001, 0xca61000ab5300055, 0x300312060013705], fw [0x22a62002127000, 0x16a3000283300007, 0x7450007a730006a6, 0x10018a030014b630, 0x443200012a60001, 0x3b63001f623002eb, 0x400005f300021221, 0x24703001600000, 0x12b610016a200015, 0x24603003f60, 0x3001e6210011a500, 0x76050023a03000, 0xa73001c72100386, 0x400167200005a12, 0x14000001160400, 0xb6000047240013, 0x6040004a610011a6, 0x40010a6300130000, 0xcb700003741000, 0x3a73001c10000027, 0x460002a230012000, 0x26615001fa7300, 0x1ea6300347030024, 0x604001da62002562, 0x30011b520030e040, 0x10b510031203000, 0xfa25000ea640029b, 0x700001b020014340], fw [0x18b730009a6000, 0xc734000ca710007, 0xa720017a64000110, 0x3000b724000ba610, 0x27e42000a721000, 0xaa730027f3200397, 0x3000026060012b71, 0x3ca500017b5300, 0x1800000012120010, 0xb60001ca600027f5, 0x30027f6300057040, 0x22a20000d605002, 0x740500267050001a, 0x130016a74000da60, 0x26604004160400, 0x3c6600001e60000f, 0xa610015a640003a7, 0x20003b700001e160, 0x25a500000704000, 0x72100236040027e, 0x62000f721001db50, 0x97040009a7200, 0x275000016b620041, 0xb70002b6060014a7, 0x5000872400366030, 0x8a710027400001, 0x5b520023a730013a, 0x7500471000012a24], fw [0x17240004472000, 0x28b7200055020041, 0xa2000011060017b6, 0x186030013a040, 0x1e350012721003, 0x77040001f6000006, 0x4002ca03003ca02, 0x5e530019a2400, 0x1b00000041020027, 0xa520015b500007a7, 0x26a23000f7410, 0xfa730000b70003, 0x9330000260300127, 0x5001a0000000b30, 0xe735000ea7200, 0x67030030f300019, 0xb700019b63001b71, 0x34b500034b600, 0x21203002b604001, 0x8a150040b7000246, 0x210008a30000d603, 0x46e04000140300, 0x4a6200311000022, 0x62000022150003a7, 0x40027f5400015020, 0x46f040041a70000, 0x2a24001820600197, 0x21000d715000da73], fw [0x28624002aa0200, 0x5f320045a600017, 0xa400013a07002f22, 0x100386050005f600, 0x147410014a23001, 0x5330001ca7400051, 0x6001b1030013741, 0x13a23000aa7200, 0x41050001e650012, 0x7350012a710000b1, 0x1720300451000, 0xea700010b21001, 0xa1030008b200009b, 0x3000065000028a63, 0x11a70001cb6300, 0x27f51001ba63000f, 0xa300028b600016b2, 0x4070500305000, 0x1616001aa53004, 0x6f60000fb400000b, 0x5000071000043604, 0x1bb51001ca4000, 0x27050027401000d, 0xa720001e050009a7, 0x3df600001f420, 0x117310011a72004, 0x4a6000107240010a, 0x710002615001ab41], fw [0x1da50001874600, 0x18a230005e040029, 0x74000077050023b1, 0x300055040010a720, 0x28b520001e15002, 0x1a64000a3210022b, 0x120001f150027e54, 0x3ce040001e6200, 0xf740001f100002d, 0xa3000177210017a7, 0x3001da20002fa230, 0x44b600021b01000, 0x5e64001f603001da, 0x60000eb700005405, 0x20a63000450000, 0x1fa750012a610026, 0x603001ea62002160, 0x5001da630012b310, 0x6105001ea60000, 0xf3210011b040027f, 0x5200167350016a12, 0x23100000e70200, 0x3df0400015050027, 0x40600157310015a7, 0x20001e320016a400, 0x1fb13001eb53000, 0xab40002ca23001db, 0x52002ba73000da71], fw [0x27100001b72400, 0x1621200417040027, 0x1f16003bb6, 0x3360300260000, 0x397400001e03004, 0x6e60000550100113, 0x31001aa610015b21, 0x40704002500000, 0x5e240039b500030, 0xf140012b40003770, 0x30024a740014b400, 0x1fb050007b60003, 0xb1000036a040022b, 0x200005e140001f35, 0x16b300027e5000, 0x246060005f14000f, 0x3410021b710011b5, 0x30404000c6040, 0x55000005e62004, 0x7030025a6000277, 0x300017a620019a73, 0x377050030f6000, 0x8a200022a700030, 0xf630026706001370, 0x40027e41000aa600, 0x23a75002f100000, 0x15010020b700022a, 0x640001e250007b70], fw [0x33a050001e0400, 0x17100001ab030020, 0x724001db600020a7, 0x44a500047a020, 0x27f200001105001, 0xf746001fa2300281, 0x17b42001ea73, 0xc703002510200, 0x16a500030e300017, 0x102001da72002800, 0x36030008b700, 0x5f160005e50002, 0xda5000393400026a, 0x210030f500012100, 0x31b610026a0300, 0x41a50003df030025, 0xa520012b21004434, 0x27b42000fb500, 0x26b630030406000, 0x1e630017a72001ca, 0x230022a400025b40, 0x11b60004763000, 0x421000028a720018, 0x6070030e320047f5, 0x29b60002b6030, 0x28740003df02003, 0x1606001f704002fa, 0x40010b300013707], fw [0x23203000eb6000, 0x47a6000041060029, 0x10000281020023a0, 0x40046e5000237460, 0x23a230007303001, 0x3a03000360400051, 0x4002cb630029a74, 0x13703000410400, 0x2bb630023705002c, 0x7030022735000210, 0xd7040022a720, 0x2ab620042b70002, 0x61000011203000e6, 0x20030e540000a70, 0x36204000970200, 0x28a62000b710001c, 0x705001f706003910, 0x217350001e130, 0x21a710003a60002, 0xca04003d1000044b, 0x400009b600028b53, 0x9b70002c20300, 0x2b100019a710019, 0xa60002fa06001f70, 0x3000d2210030f530, 0x132060047e30001, 0xfb030033606003ca, 0x6000011010030e15], fw [0x12b700030e6300, 0x1f101001c1010031, 0x44b70000272, 0x100447400047f600, 0x2fa25002d100002, 0xd604002660600087, 0x4001d7040016730, 0x1f713002473500, 0x24a2100122100036, 0x6040002604000610, 0x600147400027f210, 0x2ea640005e30002, 0xfb130021603002da, 0x6300177030005400, 0x6103001410000, 0x2f6060031a210040, 0x1000027505000db6, 0x10010a7000073210, 0x21a210028721002, 0x2b50001636000014, 0x20018a050011b70, 0x2ca240021b3100, 0x2f603002ba740031, 0xa040001400002aa0, 0x40001f4300037040, 0x30f200005101000, 0xc7040027e430024a, 0x300015030008a50], fw [0x182040003a7000, 0x11702003df500033, 0x20500293400009a3, 0x222200033b630, 0x46f500005f15004, 0x5a700032a6400055, 0x5000ab500000624, 0x1f12003010300, 0x31a710000321000b, 0x10600277310027a6, 0x2004270300267450, 0x26a730010721004, 0x4a200032b520005f, 0x520038a60002da60, 0x2ba06002571300, 0x30403000b104002a, 0x7050019b400030a1, 0x30031b63000c7140, 0x3c2600010b62000, 0x15000030e2000336, 0x700077210040b60, 0x1f223003860300, 0x2fa05003d5000003, 0x60100076040001e0, 0x2000261600054020, 0x1fb210005e15001, 0x8a07001cb41003ce, 0x2002ca700003621], fw [0x12715000ab2100, 0xfa7100022030013, 0x607002c100003cf0, 0x40017b62002ca730, 0x17b72002ba23002, 0xa735002aa7200026, 0x270036a240001f03, 0x41a30003050100, 0xe704003ce030035, 0xa74000f2500006a6, 0x1b72000336050, 0x29b400030f34000, 0xea60002422100016, 0x4500475000001f64, 0x297350034a6200, 0x296100015a50000d, 0x1000030e52003c50, 0x5f120021b610, 0x11020030503000, 0xb2100037030000a, 0x600035b620028741, 0x28a73003122100, 0x34b5300216040012, 0xb60002f204003610, 0x30e130033a250, 0x27f60002ba03002, 0x11000020b600002b, 0x200019b600015b30], fw [0x14060001f0200, 0x33a0300316070006, 0x101000fa60000fb4, 0x10016a600046e200, 0x14b700016320001, 0x9b210016b40003fa, 0x500024a060039b23, 0x27f300001e1200, 0x47f40000fa500012, 0xb300038a61002f74, 0x6002fa7300262210, 0x1e450046500000, 0x56340005f630002b, 0x210037a250004634, 0x283400027f4000, 0x15721002f6210003, 0x651002f206000510, 0x2000265600312040, 0x136030018203001, 0xe1000012321003b7, 0x50004101002e735, 0x316210029a6100, 0x38b230046e30000e, 0x6050028321003de0, 0x200177230029b310, 0x1e603001c703003, 0x7b13001320500136, 0x21001f321000ca70], fw [0x5406002620300, 0xd6040010a60000c, 0xa500021b600015b7, 0xcb60003cf600, 0x176400018100004, 0x1a600027331001fb, 0x71002fa030027e30, 0x45a30003273000, 0x32a720005e12000e, 0x3020014b30002360, 0x6003560400187070, 0x266210031745003, 0x1a2300187040027e, 0x600005e34003de04, 0x1f613000aa5000, 0x963400337030001, 0xf320014b500019a4, 0x21b700008a100, 0x86340038100000, 0xc1000001f050000a, 0x610018a06002c204, 0xf1000041b2000, 0x13a210028b210030, 0x724001cb60003160, 0x3000031000076150, 0x136050039a65000, 0x1f6300066230001f, 0x130047f020003221], fw [0x5e02000e64500, 0x2a6040043a700016, 0xa700001405003673, 0x50029b71003c1030, 0xd6210002321002, 0x16700035735000b7, 0x300035a020028341, 0x1f140005f6500, 0x8a6000027040003, 0x705003c403004673, 0x17a420031a070, 0x34a730017a03003, 0xca53003b704000d6, 0x450005e52003cf50, 0x3ba710001a6200, 0x2f205000c624003a, 0x102001c7130039b4, 0x28b300005f040, 0xb6340034b70003, 0x7b03002c604000a6, 0x41001da30003de03, 0x371000041b5000, 0x44b200000b200017, 0xb4000337410033a7, 0x30015730000b1010, 0x2eb60003bb63002, 0x16210044a30001cb, 0x71002a204001cb21], fw [0x8a610001f6200, 0x3cf3400051000017, 0xa600000100000140, 0x100332030007a630, 0x20704003ce12001, 0xdb300006a5100054, 0x4002e705003c503, 0x3205003d40000, 0x1e430015321000d, 0x703001f305003730, 0x300387450038a730, 0xb5000005f13003, 0xce500046f300017a, 0x7000377460037a73, 0x32b40001164100, 0x22a5000132210010, 0x634003ce53002b20, 0x60029b3000131000, 0x1d604003bb70000, 0x9a50002f6050005a, 0x620016b700011603, 0x3a5020001f6500, 0x5e600045a500004, 0xa510003a63000310, 0x7b030002a130, 0x21a60000f651001, 0xa106002360700016, 0x120002706000fb60], fw [0x23204000ca610024, 0x6070017302002921, 0xdb6000277200, 0x301010016b50000, 0x5f62000aa630014b, 0x60001db200005401, 0x1f715001664500, 0x22b400003605001f, 0xa71001ca41003b70, 0x3003df2400027030, 0x1f7050015641003, 0x10000046100027e, 0x400044a70001ea70, 0x19100003d50100, 0xcb720038a700024, 0x203002fa07001465, 0x10021a0300217150, 0x40715001e221000, 0xca31000da2100136, 0x5100136060017a50, 0x1c321001264500, 0x3cf020005f640046, 0xb50002b203000c60, 0x30009a62003de530, 0x39b30003c505003, 0x97410039a7300401, 0x1000ab600013204]]
def PTl8 : List ℕ := [fw [0x102000040200, 0xa520000b400000, 0xe6200000000000e4, 0x30000f420000e540, 0xf500000406000, 0xe210000f5300004, 0x30000f620000a50, 0xf540000e4000, 0xf100000f510000, 0xf6100004050000e6, 0xe2300006230, 0xf520000100000, 0xf600000f6400005, 0x40000f400000400, 0xe640000f2100, 0x5010000e610000, 0x10600001030000e5, 0x10000f650000f130, 0x5060000e03000, 0xe630000f630000e, 0x5000005030000e10, 0xe53000040400, 0xf410000f200000, 0x1050000e13000040, 0x100005000000e420, 0x1010000a61000, 0x1040000f430000e, 0x650000a640000e20], fw [0x7130, 0xa600000f03000, 0x5050000f230000e, 0x4100005020000e52]]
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
def Z (s : ℕ) := bar 100 (Sgen 100 9 xsT PT) NN (idxGen NB HB HT) id poolT s
theorem z_0 : span (Z 0) 0 0 = true := rfl
theorem z_1 : span (Z 1) 0 0 = true := rfl
set_option maxRecDepth 1000000 in
theorem h_2_0_5 : span (Z 2) 5 0 = true := by decide +kernel
theorem z_2 : span (Z 2) 5 0 = true := h_2_0_5
set_option maxRecDepth 1000000 in
theorem h_3_0_12 : span (Z 3) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_12_12 : span (Z 3) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_24_12 : span (Z 3) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_36_2 : span (Z 3) 2 36 = true := by decide +kernel
theorem j_3_0_24 : span (Z 3) 24 0 = true := @span_join (Z 3) 12 0 12 h_3_0_12 h_3_12_12
theorem j_3_24_14 : span (Z 3) 14 24 = true := @span_join (Z 3) 12 24 2 h_3_24_12 h_3_36_2
theorem j_3_0_38 : span (Z 3) 38 0 = true := @span_join (Z 3) 24 0 14 j_3_0_24 j_3_24_14
theorem z_3 : span (Z 3) 38 0 = true := j_3_0_38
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
theorem h_4_108_12 : span (Z 4) 12 108 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_120_12 : span (Z 4) 12 120 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_132_12 : span (Z 4) 12 132 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_144_12 : span (Z 4) 12 144 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_156_12 : span (Z 4) 12 156 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_168_12 : span (Z 4) 12 168 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_180_12 : span (Z 4) 12 180 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_192_2 : span (Z 4) 2 192 = true := by decide +kernel
theorem j_4_0_24 : span (Z 4) 24 0 = true := @span_join (Z 4) 12 0 12 h_4_0_12 h_4_12_12
theorem j_4_24_24 : span (Z 4) 24 24 = true := @span_join (Z 4) 12 24 12 h_4_24_12 h_4_36_12
theorem j_4_48_24 : span (Z 4) 24 48 = true := @span_join (Z 4) 12 48 12 h_4_48_12 h_4_60_12
theorem j_4_72_24 : span (Z 4) 24 72 = true := @span_join (Z 4) 12 72 12 h_4_72_12 h_4_84_12
theorem j_4_96_24 : span (Z 4) 24 96 = true := @span_join (Z 4) 12 96 12 h_4_96_12 h_4_108_12
theorem j_4_120_24 : span (Z 4) 24 120 = true := @span_join (Z 4) 12 120 12 h_4_120_12 h_4_132_12
theorem j_4_144_24 : span (Z 4) 24 144 = true := @span_join (Z 4) 12 144 12 h_4_144_12 h_4_156_12
theorem j_4_168_24 : span (Z 4) 24 168 = true := @span_join (Z 4) 12 168 12 h_4_168_12 h_4_180_12
theorem j_4_0_48 : span (Z 4) 48 0 = true := @span_join (Z 4) 24 0 24 j_4_0_24 j_4_24_24
theorem j_4_48_48 : span (Z 4) 48 48 = true := @span_join (Z 4) 24 48 24 j_4_48_24 j_4_72_24
theorem j_4_96_48 : span (Z 4) 48 96 = true := @span_join (Z 4) 24 96 24 j_4_96_24 j_4_120_24
theorem j_4_144_48 : span (Z 4) 48 144 = true := @span_join (Z 4) 24 144 24 j_4_144_24 j_4_168_24
theorem j_4_0_96 : span (Z 4) 96 0 = true := @span_join (Z 4) 48 0 48 j_4_0_48 j_4_48_48
theorem j_4_96_96 : span (Z 4) 96 96 = true := @span_join (Z 4) 48 96 48 j_4_96_48 j_4_144_48
theorem j_4_0_192 : span (Z 4) 192 0 = true := @span_join (Z 4) 96 0 96 j_4_0_96 j_4_96_96
theorem j_4_0_194 : span (Z 4) 194 0 = true := @span_join (Z 4) 192 0 2 j_4_0_192 h_4_192_2
theorem z_4 : span (Z 4) 194 0 = true := j_4_0_194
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
theorem h_5_756_4 : span (Z 5) 4 756 = true := by decide +kernel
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
theorem j_5_744_16 : span (Z 5) 16 744 = true := @span_join (Z 5) 12 744 4 h_5_744_12 h_5_756_4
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
theorem j_5_720_40 : span (Z 5) 40 720 = true := @span_join (Z 5) 24 720 16 j_5_720_24 j_5_744_16
theorem j_5_0_96 : span (Z 5) 96 0 = true := @span_join (Z 5) 48 0 48 j_5_0_48 j_5_48_48
theorem j_5_96_96 : span (Z 5) 96 96 = true := @span_join (Z 5) 48 96 48 j_5_96_48 j_5_144_48
theorem j_5_192_96 : span (Z 5) 96 192 = true := @span_join (Z 5) 48 192 48 j_5_192_48 j_5_240_48
theorem j_5_288_96 : span (Z 5) 96 288 = true := @span_join (Z 5) 48 288 48 j_5_288_48 j_5_336_48
theorem j_5_384_96 : span (Z 5) 96 384 = true := @span_join (Z 5) 48 384 48 j_5_384_48 j_5_432_48
theorem j_5_480_96 : span (Z 5) 96 480 = true := @span_join (Z 5) 48 480 48 j_5_480_48 j_5_528_48
theorem j_5_576_96 : span (Z 5) 96 576 = true := @span_join (Z 5) 48 576 48 j_5_576_48 j_5_624_48
theorem j_5_672_88 : span (Z 5) 88 672 = true := @span_join (Z 5) 48 672 40 j_5_672_48 j_5_720_40
theorem j_5_0_192 : span (Z 5) 192 0 = true := @span_join (Z 5) 96 0 96 j_5_0_96 j_5_96_96
theorem j_5_192_192 : span (Z 5) 192 192 = true := @span_join (Z 5) 96 192 96 j_5_192_96 j_5_288_96
theorem j_5_384_192 : span (Z 5) 192 384 = true := @span_join (Z 5) 96 384 96 j_5_384_96 j_5_480_96
theorem j_5_576_184 : span (Z 5) 184 576 = true := @span_join (Z 5) 96 576 88 j_5_576_96 j_5_672_88
theorem j_5_0_384 : span (Z 5) 384 0 = true := @span_join (Z 5) 192 0 192 j_5_0_192 j_5_192_192
theorem j_5_384_376 : span (Z 5) 376 384 = true := @span_join (Z 5) 192 384 184 j_5_384_192 j_5_576_184
theorem j_5_0_760 : span (Z 5) 760 0 = true := @span_join (Z 5) 384 0 376 j_5_0_384 j_5_384_376
theorem z_5 : span (Z 5) 760 0 = true := j_5_0_760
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
theorem h_6_2124_6 : span (Z 6) 6 2124 = true := by decide +kernel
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
theorem j_6_2112_18 : span (Z 6) 18 2112 = true := @span_join (Z 6) 12 2112 6 h_6_2112_12 h_6_2124_6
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
theorem j_6_0_384 : span (Z 6) 384 0 = true := @span_join (Z 6) 192 0 192 j_6_0_192 j_6_192_192
theorem j_6_384_384 : span (Z 6) 384 384 = true := @span_join (Z 6) 192 384 192 j_6_384_192 j_6_576_192
theorem j_6_768_384 : span (Z 6) 384 768 = true := @span_join (Z 6) 192 768 192 j_6_768_192 j_6_960_192
theorem j_6_1152_384 : span (Z 6) 384 1152 = true := @span_join (Z 6) 192 1152 192 j_6_1152_192 j_6_1344_192
theorem j_6_1536_384 : span (Z 6) 384 1536 = true := @span_join (Z 6) 192 1536 192 j_6_1536_192 j_6_1728_192
theorem j_6_1920_210 : span (Z 6) 210 1920 = true := @span_join (Z 6) 192 1920 18 j_6_1920_192 j_6_2112_18
theorem j_6_0_768 : span (Z 6) 768 0 = true := @span_join (Z 6) 384 0 384 j_6_0_384 j_6_384_384
theorem j_6_768_768 : span (Z 6) 768 768 = true := @span_join (Z 6) 384 768 384 j_6_768_384 j_6_1152_384
theorem j_6_1536_594 : span (Z 6) 594 1536 = true := @span_join (Z 6) 384 1536 210 j_6_1536_384 j_6_1920_210
theorem j_6_0_1536 : span (Z 6) 1536 0 = true := @span_join (Z 6) 768 0 768 j_6_0_768 j_6_768_768
theorem j_6_0_2130 : span (Z 6) 2130 0 = true := @span_join (Z 6) 1536 0 594 j_6_0_1536 j_6_1536_594
theorem z_6 : span (Z 6) 2130 0 = true := j_6_0_2130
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
theorem h_7_1248_12 : span (Z 7) 12 1248 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1260_12 : span (Z 7) 12 1260 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1272_12 : span (Z 7) 12 1272 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1284_12 : span (Z 7) 12 1284 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1296_12 : span (Z 7) 12 1296 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1308_12 : span (Z 7) 12 1308 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1320_12 : span (Z 7) 12 1320 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1332_10 : span (Z 7) 10 1332 = true := by decide +kernel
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
theorem j_7_1248_24 : span (Z 7) 24 1248 = true := @span_join (Z 7) 12 1248 12 h_7_1248_12 h_7_1260_12
theorem j_7_1272_24 : span (Z 7) 24 1272 = true := @span_join (Z 7) 12 1272 12 h_7_1272_12 h_7_1284_12
theorem j_7_1296_24 : span (Z 7) 24 1296 = true := @span_join (Z 7) 12 1296 12 h_7_1296_12 h_7_1308_12
theorem j_7_1320_22 : span (Z 7) 22 1320 = true := @span_join (Z 7) 12 1320 10 h_7_1320_12 h_7_1332_10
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
theorem j_7_1248_48 : span (Z 7) 48 1248 = true := @span_join (Z 7) 24 1248 24 j_7_1248_24 j_7_1272_24
theorem j_7_1296_46 : span (Z 7) 46 1296 = true := @span_join (Z 7) 24 1296 22 j_7_1296_24 j_7_1320_22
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
theorem j_7_1248_94 : span (Z 7) 94 1248 = true := @span_join (Z 7) 48 1248 46 j_7_1248_48 j_7_1296_46
theorem j_7_0_192 : span (Z 7) 192 0 = true := @span_join (Z 7) 96 0 96 j_7_0_96 j_7_96_96
theorem j_7_192_192 : span (Z 7) 192 192 = true := @span_join (Z 7) 96 192 96 j_7_192_96 j_7_288_96
theorem j_7_384_192 : span (Z 7) 192 384 = true := @span_join (Z 7) 96 384 96 j_7_384_96 j_7_480_96
theorem j_7_576_192 : span (Z 7) 192 576 = true := @span_join (Z 7) 96 576 96 j_7_576_96 j_7_672_96
theorem j_7_768_192 : span (Z 7) 192 768 = true := @span_join (Z 7) 96 768 96 j_7_768_96 j_7_864_96
theorem j_7_960_192 : span (Z 7) 192 960 = true := @span_join (Z 7) 96 960 96 j_7_960_96 j_7_1056_96
theorem j_7_1152_190 : span (Z 7) 190 1152 = true := @span_join (Z 7) 96 1152 94 j_7_1152_96 j_7_1248_94
theorem j_7_0_384 : span (Z 7) 384 0 = true := @span_join (Z 7) 192 0 192 j_7_0_192 j_7_192_192
theorem j_7_384_384 : span (Z 7) 384 384 = true := @span_join (Z 7) 192 384 192 j_7_384_192 j_7_576_192
theorem j_7_768_384 : span (Z 7) 384 768 = true := @span_join (Z 7) 192 768 192 j_7_768_192 j_7_960_192
theorem j_7_0_768 : span (Z 7) 768 0 = true := @span_join (Z 7) 384 0 384 j_7_0_384 j_7_384_384
theorem j_7_768_574 : span (Z 7) 574 768 = true := @span_join (Z 7) 384 768 190 j_7_768_384 j_7_1152_190
theorem j_7_0_1342 : span (Z 7) 1342 0 = true := @span_join (Z 7) 768 0 574 j_7_0_768 j_7_768_574
theorem z_7 : span (Z 7) 1342 0 = true := j_7_0_1342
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
  refine prove_base 7 100 9 fT rowsT xsT poolT NN NB HB HT PT
    ⟨fun i => (98 : ℕ).testBit i.val, fun i => (99 : ℕ).testBit i.val, by decide +kernel⟩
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

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 15]⟩], 16⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_107813__k10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_107813__k10 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282256080676241882240439798590341120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282256080676241882240439798590341120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_107813__k10.upper, PEqualNP.Outside.V_meta_107813__k10.lower⟩
