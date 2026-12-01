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
namespace PEqualNP.Outside.V_meta_94956__k10
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0x10501051115111f) 64) 0x1115111f1115111f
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
def rowsT : List ℕ := [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120, 0, 1, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 35, 36, 40, 44, 48, 50, 52, 56, 60, 64, 65, 66, 67, 68, 72, 76, 80, 82, 84, 88, 92, 96, 98, 104, 112, 114, 120]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0x28028028000, 0xa00a00a000280280, 0x28000a00a00a0002, 0x8028028000a00a00, 0xa00028028028000a, 0xa00a0002802802, 0x8000a00a00a00028, 0x28028000a00a00a, 0x28028028000a0, 0xa00a00028028028, 0xa00a00a000280, 0x28028000a00a00a0, 0x28028028000a00, 0xa00a000280280280, 0xa00a00a0002802, 0x8028000a00a00a00, 0x28028028000a00a, 0xa0002802802800, 0xa00a00a00028028, 0x28000a00a00a000, 0x28028028000a00a0, 0xa00028028028000, 0xa00a00a000280280, 0x28000a00a00a0002, 0x8028028000a00a00, 0xa00028028028000a, 0xa00a0002802802, 0x8000a00a00a00028, 0x28028000a00a00a, 0x28028028000a0, 0xa00a00028028028, 0xa00a00a000280, 0x28028000a00a00a0, 0x28028028000a00, 0xa00a000280280280, 0xa00a00a0002802, 0x8028000a00a00a00, 0x28028028000a00a, 0xa0002802802800, 0xa00a00a00028028, 0x28000a00a00a000, 0x28028028000a00a0, 0xa00028028028000, 0xa00a00a000280280, 0x28000a00a00a0002, 0x8028028000a00a00, 0xa00028028028000a, 0xa00a0002802802, 0x8000a00a00a00028, 0x28028000a00a00a, 0x28028028000a0, 0xa00a00028028028, 0xa00a00a000280, 0x28028000a00a00a0, 0x28028028000a00, 0xa00a000280280280, 0xa00a00afffffff, 0xfffc0000000000ff, 0xffffffffc0000000, 0xffffffffffc00, 0xffffffff, 0xfffffffffffff000, 0x3ffffffff, 0xff00000000003fff, 0xffffffffffffffff, 0xffffffffffff0000, 0x3fffffffff, 0xf00000000003ffff, 0xffffff0000000000, 0x3fffffffffffffff, 0xfffffc0000000000, 0xffffffffffc00000, 0xfffffffffff, 0xffffffffffffffff, 0xffffc0000000000f, 0xffffffffffffffff, 0xffff00000000003f, 0xffffffffffffffff, 0xfffc0000000000ff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffff00000000, 0x3fffffffffffff, 0xfffffffc00000000, 0xffffffffffffff, 0xfffffff000000000, 0x3ffffffffffffff, 0xffffffc000000000, 0xfffffffffffffff, 0xffffff0000000000, 0x3fffffffffffffff, 0xfffffc0000000000, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff000000, 0x3fffffffffff, 0xfffffffffc000000, 0xffffffffffff, 0xfffffffff0000000, 0x3ffffffffffff, 0xffffffffc0000000, 0xfffffffffffff, 0xffffffff00000000, 0x3fffffffffffff, 0xfffffffc00000000, 0xffffffffffffff, 0xffffffffffffffff, 0xffffffffffff0000, 0x3fffffffff, 0xfffffffffffc0000, 0xffffffffff, 0xfffffffffff00000, 0x3ffffffffff], fw [0x48430430431210, 0xc10c10c484304304, 0x31210c10c10c4843, 0x430431210c10c10, 0xc48430430431210c, 0x10c10c4843043043, 0x1210c10c10c48430, 0x430431210c10c10c, 0x48430430431210c1, 0xc10c48430430431, 0x210c10c10c484304, 0x30431210c10c10c4, 0x8430430431210c10, 0xc10c484304304312, 0x10c10c10c4843043, 0x431210c10c10c48, 0x430430431210c10c, 0x10c4843043043121, 0xc10c10c48430430, 0x431210c10c10c484, 0x30430431210c10c1, 0xc48430430431210, 0xc10c10c484304304, 0x31210c10c10c4843, 0x430431210c10c10, 0xc48430430431210c, 0x10c10c4843043043, 0x1210c10c10c48430, 0x430431210c10c10c, 0x48430430431210c1, 0xc10c48430430431, 0x210c10c10c484304, 0x30431210c10c10c4, 0x8430430431210c10, 0xc10c484304304312, 0x10c10c10c4843043, 0x431210c10c10c48, 0x430430431210c10c, 0x10c4843043043121, 0xc10c10c48430430, 0x431210c10c10c484, 0x30430431210c10c1, 0xc48430430431210, 0xc10c10c484304304, 0x31210c10c10c4843, 0x430431210c10c10, 0xc48430430431210c, 0x10c10c4843043043, 0x1210c10c10c48430, 0x430431210c10c10c, 0x48430430431210c1, 0xc10c48430430431, 0x210c10c10c484304, 0x30431210c10c10c4, 0x8430430431210c10, 0xc10c484304304312, 0x10c10c10cfffffff, 0xffffffffffffff00, 0x0, 0xfffffffffffff, 0xffffffff00000000, 0x3fffffffffffff, 0xfffffffc00000000, 0x3fff, 0xfffffff000000000, 0x3ffffffffffffff, 0xffffffc000000000, 0x3ffff, 0xffffffffffffffff, 0xc0000000000fffff, 0xffffffffffffffff, 0x0, 0xffffffffffc, 0xffffff, 0xfffffffffffffff0, 0x3ffffff, 0xffffffffffffffc0, 0xfffffff, 0xffffffffffffff00, 0x3fffffff, 0xfff00000000003ff, 0xffffffffffffffff, 0xffc0000000000fff, 0xffffffffffffffff, 0xff00000000003fff, 0xffffffffffffffff, 0xfc0000000000ffff, 0xffffffffffffffff, 0xf00000000003ffff, 0xffffffffffffffff, 0xc0000000000fffff, 0xffffffffffffffff, 0x3fffff, 0xfffff00000000003, 0xffffffffffffffff, 0xffffc0000000000f, 0xffffffffffffffff, 0xffff00000000003f, 0xffffffffffffffff, 0xfffc0000000000ff, 0xffffffffffffffff, 0xfff00000000003ff, 0xffffffffffffffff, 0xffc0000000000fff, 0xffffffffffffffff, 0xff00000000003fff, 0xfffffff000000000, 0x3ffffffffffffff, 0xffffffc000000000, 0xfffffffffffffff, 0xffffff0000000000, 0x3fffffffffffffff, 0xfffffc0000000000], fw [0x29429429400a5, 0xa50a50029429429, 0x400a50a50a500294, 0x29429400a50a50a5, 0x29429429400a50, 0xa50a500294294294, 0xa50a50a5002942, 0x9429400a50a50a50, 0x29429429400a50a, 0x50a5002942942940, 0xa50a50a50029429, 0x429400a50a50a500, 0x29429429400a50a5, 0xa50029429429400, 0xa50a50a500294294, 0x29400a50a50a5002, 0x9429429400a50a50, 0xa50029429429400a, 0x50a50a5002942942, 0x9400a50a50a50029, 0x429429400a50a50a, 0x50029429429400a5, 0xa50a50029429429, 0x400a50a50a500294, 0x29429400a50a50a5, 0x29429429400a50, 0xa50a500294294294, 0xa50a50a5002942, 0x9429400a50a50a50, 0x29429429400a50a, 0x50a5002942942940, 0xa50a50a50029429, 0x429400a50a50a500, 0x29429429400a50a5, 0xa50029429429400, 0xa50a50a500294294, 0x29400a50a50a5002, 0x9429429400a50a50, 0xa50029429429400a, 0x50a50a5002942942, 0x9400a50a50a50029, 0x429429400a50a50a, 0x50029429429400a5, 0xa50a50029429429, 0x400a50a50a500294, 0x29429400a50a50a5, 0x29429429400a50, 0xa50a500294294294, 0xa50a50a5002942, 0x9429400a50a50a50, 0x29429429400a50a, 0x50a5002942942940, 0xa50a50a50029429, 0x429400a50a50a500, 0x29429429400a50a5, 0xa50029429429400, 0xa50a50a50fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfff0000000000000, 0x0, 0x3fffffffffffff, 0xffffffffffffffff, 0xffffffffffffc000, 0x0, 0x3ffffffffffffff, 0xffffffffffffffff, 0xfffffffffffc0000, 0x0, 0xfffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffff00000000000, 0xffffff, 0xffffffffffffffff, 0xfffffffffc000000, 0x0, 0xfffffff, 0xffffffffffffffff, 0xffffffffc0000000, 0x3ff, 0xffffffffffffffff, 0xfffffffffffff000, 0x0, 0x3fff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffc0000, 0x0, 0xfffff, 0xffffffffffffffff, 0xffffffffffc00000, 0x3, 0xffffffffffffffff, 0xfffffffffffffff0, 0x0, 0x3f, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffffc00, 0x0, 0xfff, 0xffffffffffffffff, 0xffffffffffffc000, 0x0, 0x3ffffffffffffff, 0xffffffffffffffff, 0xf000000000000000, 0x0, 0x3fffffffffffffff, 0xffffffffffffffff], fw [0x931831831824c6, 0xc60c60931831831, 0x824c60c60c609318, 0x31831824c60c60c6, 0x931831831824c60, 0xc60c609318318318, 0x24c60c60c6093183, 0x1831824c60c60c60, 0x931831831824c60c, 0x60c6093183183182, 0x4c60c60c60931831, 0x831824c60c60c609, 0x31831831824c60c6, 0xc60931831831824, 0xc60c60c609318318, 0x31824c60c60c6093, 0x1831831824c60c60, 0xc60931831831824c, 0x60c60c6093183183, 0x1824c60c60c60931, 0x831831824c60c60c, 0x60931831831824c6, 0xc60c60931831831, 0x824c60c60c609318, 0x31831824c60c60c6, 0x931831831824c60, 0xc60c609318318318, 0x24c60c60c6093183, 0x1831824c60c60c60, 0x931831831824c60c, 0x60c6093183183182, 0x4c60c60c60931831, 0x831824c60c60c609, 0x31831831824c60c6, 0xc60931831831824, 0xc60c60c609318318, 0x31824c60c60c6093, 0x1831831824c60c60, 0xc60931831831824c, 0x60c60c6093183183, 0x1824c60c60c60931, 0x831831824c60c60c, 0x60931831831824c6, 0xc60c60931831831, 0x824c60c60c609318, 0x31831824c60c60c6, 0x931831831824c60, 0xc60c609318318318, 0x24c60c60c6093183, 0x1831824c60c60c60, 0x931831831824c60c, 0x60c6093183183182, 0x4c60c60c60931831, 0x831824c60c60c609, 0x31831831824c60c6, 0xc60931831831824, 0xc60c60c60fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffc0000000000000, 0x0, 0x0, 0x0, 0x3ffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffff00000, 0x0, 0x0, 0x0, 0xffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffff0000000, 0x0, 0x0, 0x3ff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffc000, 0x0, 0xffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffff00000, 0x0, 0x0, 0x3, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffc0, 0x0, 0xff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffff000, 0x0, 0x0, 0x0, 0x3ffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xc000000000000000, 0x0], fw [0xe3e03e03e038f8, 0xf80f80e3e03e03e, 0x38f80f80f80e3e0, 0x3e03e038f80f80f8, 0xe3e03e03e038f80, 0xf80f80e3e03e03e0, 0x38f80f80f80e3e03, 0xe03e038f80f80f80, 0xe3e03e03e038f80f, 0x80f80e3e03e03e03, 0x8f80f80f80e3e03e, 0x3e038f80f80f80e, 0x3e03e03e038f80f8, 0xf80e3e03e03e038, 0xf80f80f80e3e03e0, 0x3e038f80f80f80e3, 0xe03e03e038f80f80, 0xf80e3e03e03e038f, 0x80f80f80e3e03e03, 0xe038f80f80f80e3e, 0x3e03e038f80f80f, 0x80e3e03e03e038f8, 0xf80f80e3e03e03e, 0x38f80f80f80e3e0, 0x3e03e038f80f80f8, 0xe3e03e03e038f80, 0xf80f80e3e03e03e0, 0x38f80f80f80e3e03, 0xe03e038f80f80f80, 0xe3e03e03e038f80f, 0x80f80e3e03e03e03, 0x8f80f80f80e3e03e, 0x3e038f80f80f80e, 0x3e03e03e038f80f8, 0xf80e3e03e03e038, 0xf80f80f80e3e03e0, 0x3e038f80f80f80e3, 0xe03e03e038f80f80, 0xf80e3e03e03e038f, 0x80f80f80e3e03e03, 0xe038f80f80f80e3e, 0x3e03e038f80f80f, 0x80e3e03e03e038f8, 0xf80f80e3e03e03e, 0x38f80f80f80e3e0, 0x3e03e038f80f80f8, 0xe3e03e03e038f80, 0xf80f80e3e03e03e0, 0x38f80f80f80e3e03, 0xe03e038f80f80f80, 0xe3e03e03e038f80f, 0x80f80e3e03e03e03, 0x8f80f80f80e3e03e, 0x3e038f80f80f80e, 0x3e03e03e038f80f8, 0xf80e3e03e03e038, 0xf80f80f80fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfc00000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffffc00, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffffffc, 0x0, 0x0, 0x0, 0x0, 0x0, 0xff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfc00000000000000, 0x0, 0x0, 0x0, 0x0, 0x0], fw [0xfc003ffc003f00, 0xfff000fc003ffc0, 0x3f000fff000fc00, 0x3ffc003f000fff00, 0xfc003ffc003f000, 0xfff000fc003ffc00, 0x3f000fff000fc003, 0xffc003f000fff000, 0xfc003ffc003f000f, 0xff000fc003ffc003, 0xf000fff000fc003f, 0xfc003f000fff000f, 0xc003ffc003f000ff, 0xf000fc003ffc003f, 0xfff000fc003ff, 0xc003f000fff000fc, 0x3ffc003f000fff, 0xfc003ffc003f0, 0xfff000fc003ffc, 0x3f000fff000fc0, 0x3ffc003f000fff0, 0xfc003ffc003f00, 0xfff000fc003ffc0, 0x3f000fff000fc00, 0x3ffc003f000fff00, 0xfc003ffc003f000, 0xfff000fc003ffc00, 0x3f000fff000fc003, 0xffc003f000fff000, 0xfc003ffc003f000f, 0xff000fc003ffc003, 0xf000fff000fc003f, 0xfc003f000fff000f, 0xc003ffc003f000ff, 0xf000fc003ffc003f, 0xfff000fc003ff, 0xc003f000fff000fc, 0x3ffc003f000fff, 0xfc003ffc003f0, 0xfff000fc003ffc, 0x3f000fff000fc0, 0x3ffc003f000fff0, 0xfc003ffc003f00, 0xfff000fc003ffc0, 0x3f000fff000fc00, 0x3ffc003f000fff00, 0xfc003ffc003f000, 0xfff000fc003ffc00, 0x3f000fff000fc003, 0xffc003f000fff000, 0xfc003ffc003f000f, 0xff000fc003ffc003, 0xf000fff000fc003f, 0xfc003f000fff000f, 0xc003ffc003f000ff, 0xf000fc003ffc003f, 0xfff000fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffff00, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0], fw [0xffffc000003fff, 0xf000000ffffc0000, 0x3ffff000000ffff, 0xc000003ffff00000, 0xffffc000003ffff, 0xffffc00000, 0x3ffff000000ffffc, 0x3ffff000000, 0xffffc000003ffff0, 0xffffc000003, 0xffff000000ffffc0, 0x3ffff000000f, 0xfffc000003ffff00, 0xffffc000003f, 0xfff000000ffffc00, 0x3ffff000000ff, 0xffc000003ffff000, 0xffffc000003ff, 0xff000000ffffc000, 0x3ffff000000fff, 0xfc000003ffff0000, 0xffffc000003fff, 0xf000000ffffc0000, 0x3ffff000000ffff, 0xc000003ffff00000, 0xffffc000003ffff, 0xffffc00000, 0x3ffff000000ffffc, 0x3ffff000000, 0xffffc000003ffff0, 0xffffc000003, 0xffff000000ffffc0, 0x3ffff000000f, 0xfffc000003ffff00, 0xffffc000003f, 0xfff000000ffffc00, 0x3ffff000000ff, 0xffc000003ffff000, 0xffffc000003ff, 0xff000000ffffc000, 0x3ffff000000fff, 0xfc000003ffff0000, 0xffffc000003fff, 0xf000000ffffc0000, 0x3ffff000000ffff, 0xc000003ffff00000, 0xffffc000003ffff, 0xffffc00000, 0x3ffff000000ffffc, 0x3ffff000000, 0xffffc000003ffff0, 0xffffc000003, 0xffff000000ffffc0, 0x3ffff000000f, 0xfffc000003ffff00, 0xffffc000003f, 0xfff000000fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffff0000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]]
def NN : ℕ → ℕ
  | 4 => 6
  | 5 => 67
  | 6 => 238
  | 7 => 283
  | 8 => 72
  | 9 => 1
  | _ => 0
def HTl4 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xeaf2d72a7ca95def, 0x70030a9f459d5b6d, 0x3afbddda0d8ce111]]
def HTl5 : List ℕ := [fw [0xfcc7cd1ef942b5e7, 0xed198c99ec23eac2, 0xeb39a722e5953e2d, 0xe31d988ededb863b, 0xd0de374fd0b90343, 0xc9be4ae4c70b1a24, 0xc5814658c4cfa6a3, 0xc44d0b8ac03c7480, 0xb89b99e3b1eddecd, 0xb1a0e184af2fd033, 0xad26f4baaa766aad, 0xa40115fba37e5e8c, 0xa0b0f79a9fbc8e0f, 0x9e9c20f89cea8c2f, 0x99d0756d971266d3, 0x96d17e7c94d7f2fe, 0x9301cfc98f30b73a, 0x8e0675918b93bc43, 0x88428471838ca965, 0x76c671447617798e, 0x737652e37320fd92, 0x72fa91f16a45aa94, 0x6505bc055e03c23b, 0x5b6410cd5add2891, 0x56b47e495584ab5c, 0x45e658db40677005, 0x3fdfe2e2347deb3b, 0x2c7cc7b02aaff3ae, 0x27c27982252a06fa, 0x1f552e7e19e82673, 0x1139e1f80a56a9a6, 0x8f64221003076dd], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff4222f4, 0xfe8b21e6fddb9dab]]
def HTl6 : List ℕ := [fw [0x49b4a8a348b35ea0, 0x467be13f461aa0b5, 0x45e658db44b180bf, 0x443cac854429f39c, 0x418d4e3a410e3061, 0x4105c1174058c427, 0x4034ab47401f1464, 0x3f6e80873eedb8fc, 0x3d8e41dc3d4142ba, 0x3d37ac8d3b761163, 0x39ca179237eb9165, 0x36785e9335e64dfa, 0x355ec0d734bdd8ed, 0x348f6ddc347b6150, 0x33105fa02fb53847, 0x2e6a2c222e611111, 0x2dbb76b02c18566d, 0x2bd3f12a2b347897, 0x2a392a0d28a497cf, 0x2824076327d7ebe7, 0x26a05a4f2618cd2c, 0x21ac31ca1b3ff389, 0x1acb381519048008, 0x1881e4ef172186b7, 0x1699f99415438552, 0x14c2fc90140a96c8, 0x134dda06133dd1cb, 0x10069e030cf99032, 0xcd0f0d50cd07348, 0xa3c9f3b07a02a15, 0x5d5bae9041ee2ea, 0x15bce1f0080d1f9], fw [0x86b4be5d85e9e6e5, 0x82ecea0d82dc0f60, 0x8254823d81d94fdb, 0x81129a387ee4cd0e, 0x7e494f317dc1c20e, 0x7bf752e27b6582e1, 0x7b634afd7b217716, 0x7a63c2397a38753e, 0x78f236db78e09383, 0x77caddd17744a2ab, 0x767b2aef751cc4ee, 0x750d6ff0743b434c, 0x742070267320fd92, 0x71cca68d6fab03b0, 0x6d5a34726aba4bc5, 0x6a32bea269259996, 0x68796fe6684d94af, 0x67c6078c659df156, 0x656ebb58643cfda5, 0x63b57082627e56f7, 0x624dd2f55f29a070, 0x5e9b63d15e8b8306, 0x5e03c23b5b81a31d, 0x5ace57825ab433fa, 0x59d6949259337c3b, 0x57bf89e85465503d, 0x5450d2785382a030, 0x5364dbc152de9ae0, 0x521077104fd18678, 0x4f2d01984dca8e62, 0x4d778f4c4d291d82, 0x49e1f48649d47fe5], fw [0xc755d6f2bf3d28d9, 0xbed33551be72fe75, 0xbb6aed67b93a9565, 0xb861e056b6f1ed8d, 0xb5e69803b5cdf03b, 0xb56f314cb485b020, 0xb379e0edb34a3114, 0xb2f4c5a5b2db5df0, 0xb1f07519b0dc711d, 0xb055ae68aff7352e, 0xaf98ea2daf6949e3, 0xaf1201f1aef24c42, 0xac45175eac144728, 0xabd99d0dabc350ff, 0xab02fb7aaae957a9, 0xa9b984bca8a02798, 0xa77319f5a6ace8f2, 0xa4aeae28a45c5230, 0xa2ec141ba1d4b236, 0xa0d72085a09e171e, 0xa07861969d4d6db1, 0x9ca68a6d9be5a167, 0x9b0d81809ae0b69b, 0x9a1b323b9826c917, 0x96d01f91967be5f1, 0x95d3077a9568ba7d, 0x941ae4809255de9e, 0x915823738d66a944, 0x8cb99a788c282eec, 0x89b748d6898ab0ff, 0x88b2c49b88a7f57f, 0x88569dfb8711ae35], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfee1da06feab440d, 0xfd98769efd36077e, 0xfd2be049fca93000, 0xfab372acf993e762, 0xf9750558f8fda759, 0xf8ba9eabf4e5d0fa, 0xf436132ef41126a4, 0xf2d0fa58f11f658f, 0xf0c65658ee2200f4, 0xee1c0be4ee19a306, 0xee054ecded93d884, 0xed11af5feb474033, 0xe9011855e8f8d1d2, 0xe5963755e084d5cb, 0xe0417b89dc775dd1, 0xdc36d343daec52d4, 0xdabc74f4d9a44130, 0xd982abf3d9073f9d, 0xd57214e9d3339c14, 0xd3055dd3cf6f630a, 0xce085b9ecd78cdf5, 0xcd027559cae42919, 0xc9759b6fc7ab2c43]]
def HTl7 : List ℕ := [fw [0x3c009d9434bdd8ed, 0x347654ee325fcd6e, 0x323bb9cf30c207e2, 0x30bbc1e1306baca8, 0x2fecc2df2dd91a95, 0x2d3c19022c6e181d, 0x2ad45bc72a6baa06, 0x2949e59828400a2d, 0x280ad6b5245e3973, 0x23781686223d3503, 0x21374ebe1f19027e, 0x1daa74d41da33abf, 0x1da2e5581d964b00, 0x1ce84c1319c4198e, 0x172186b71699f994, 0x13d4edcb1372023e, 0x12a7d7da1243aee3, 0x1166edd5113cab2d, 0x1086ef7d0fe9131a, 0xf9fc6cc0f6769bd, 0xed2d99e0e5cf1ad, 0xe1d194e0ddc39d4, 0xd7c5c040c96b9bb, 0xb26c6f20a02c9a0, 0x9a40ab1096bc4fa, 0x94979a5088750e4, 0x7d6879c07aeba52, 0x7299f0a06254e7e, 0x5619f1305114a82, 0x48a87cd044f21c1, 0x42c0e93032725a7, 0x49208d000e7672], fw [0x7e1b7d257cd9712f, 0x7ad533af7a4da68c, 0x79bbd68b797b547e, 0x78a94e9c788ec8e8, 0x726caf8c6f6b3c59, 0x6f2fcca56e9c719e, 0x6b5660176b2a00e1, 0x6aced2f46a98a6be, 0x6a3d02f369785eb2, 0x690ff55068f7d5f0, 0x683f702867dc9998, 0x67b813956782b366, 0x6772ab2b6605e68f, 0x6543bdce647f4c31, 0x624dd2f56105ca35, 0x601fb0955f29a070, 0x5e71789b5bd50375, 0x5b12dab456801a85, 0x54ed87a2549a1b7d, 0x5382a030535a0430, 0x5276e323516ae0e3, 0x5160b9ae50de0965, 0x500a2c0d4d3280be, 0x4cef78104bf99503, 0x4b7f712c4a7b3d90, 0x4a1bc15f49b4a8a3, 0x482f58e744fb2fbd, 0x448fdb41443cac85, 0x435d91884256da59, 0x4250e549414688c4, 0x408460033fbadc0e, 0x3f107a253cac0b5f], fw [0xb2d03d31b1a084be, 0xaf0330e2aee90d5a, 0xae0b6df2ad95072b, 0xad68559bacf6f10f, 0xabb9adddaa2b99de, 0xa8a3638ba885abd8, 0xa7b77990a799b521, 0xa7137440a4065fd8, 0xa3790336a361daf8, 0xa28f060fa221b126, 0xa1ff67c2a0786196, 0x9eb3fbd19e2c6eae, 0x9e0959459de98203, 0x9ce838009be5a167, 0x9a4f7a159a1b323b, 0x98e65a1f987185e5, 0x985eccfc95ce48c3, 0x95c2279a953a9a77, 0x946984a79453edc4, 0x939f037c937bbcd3, 0x9322925c91c31b3c, 0x8ee647368aad37f3, 0x8a1b275a89939a37, 0x8962385088f2b24d, 0x88b03ab088569dfb, 0x87d4bc9386084cdd, 0x85e9e6e585ab1d2b, 0x84855ef083fdd1cd, 0x829f058281d94fdb, 0x804d2fcd80050d23, 0x7f73eb557f6951f7, 0x7f5730bd7e6e036d], fw [0xe9e0480fe99d93dd, 0xe6bc158ae22e4a94, 0xe19b82a4e141cbda, 0xe0ee73d8e0ba3eb7, 0xe05d084cdec0b4e2, 0xdea7f56addec2236, 0xdcdccedfdc8b775b, 0xdb15154adacaa234, 0xda1ec045d721c36d, 0xd710e8c0d6895b9d, 0xd5b60869d57f4ce0, 0xd5477398d27e2891, 0xd1f69b6ed1bbffd0, 0xd1471dbdd13472ad, 0xd037bdcacfb1ab2e, 0xcf98245dce6d4e9e, 0xcd27103bcd156ce3, 0xcc8d78a9cbffb731, 0xcbcf219fcb797c0b, 0xc9424950c8701cac, 0xc8554986c755d6f2, 0xc7038ef7c6017fed, 0xc5a3833dc4b053e4, 0xc3dfdd10c292fae5, 0xc26e2ffcc18f0dd2, 0xc0e67869be6b32ff, 0xbcae4946bca8ba5e, 0xbc826e0fbc504e07, 0xbbfae0ecba102363, 0xb9735458b71880dc, 0xb682e385b682ac55, 0xb3f2eaaab35e79d0], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffff82a5f, 0xff37d4dafede1e10, 0xfed7259efc178d6d, 0xfba7f355fa5122c8, 0xf8e38788f8912b90, 0xf50bf9e5f4ad3af6, 0xf4a6f89ff34dbf1e, 0xf3355356f1438a5f, 0xf1370706f049b814, 0xf01a7ac7ef585206, 0xef158ffbee14f7f1, 0xecef0c0aecd6fef9, 0xec5ba277eaf34c30, 0xea5ca0ceea07e0da]]
def HTl8 : List ℕ := [fw [0xe7b09633e31b2096, 0xdd9711b0dc0995f3, 0xda3d263dda1ec045, 0xd9dff68bd439e683, 0xd3a8c4b5ccc3a248, 0xc6a188ecc364a605, 0xbd44ceb0bc504e07, 0xbc1172f8bbececf5, 0xb978972eb682ac55, 0xb35e79d0a8cef4dd, 0xa7b77990a78edd90, 0xa221b1269eb016f0, 0x9e509abf9de98203, 0x9c64324798c4b4a1, 0x987185e588f2b24d, 0x8670932f84f6e142, 0x84219c3f7f093527, 0x7c74e38d789312d3, 0x71d8141f71cb2460, 0x6b5660176aced2f4, 0x659bc735639c431d, 0x6307b2fe59967873, 0x5312f7754e85fc2d, 0x476a2cbb457863c4, 0x4123e56f410bd85e, 0x3e917a33366323f9, 0x34bdd8ed32f58e47, 0x32dccecf2eff7b99, 0x29eae1ce29b42645, 0x246c972f1b38685c, 0x16c7d44a1085276c, 0xab7bcea01c9e090], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffee873dfede1e10, 0xfe60733ef6c3df6f, 0xf4ad3af6f01a7ac7, 0xef585206ea032223]]
def NB : ℕ → ℕ
  | 4 => 1
  | 5 => 2
  | 6 => 4
  | 7 => 5
  | 8 => 2
  | _ => 0
def HB : ℕ → ℕ
  | 4 => 0xd8ce111
  | 5 => 0xfddb9dab003076dd
  | 6 => fw [0xc7ab2c438711ae35, 0x49d47fe50080d1f9]
  | 7 => fw [0xea07e0da, 0xb35e79d07e6e036d, 0x3cac0b5f000e7672]
  | 8 => 0xea03222301c9e090
  | _ => 0
def HT (s b : ℕ) : ℕ :=
  match s with
  | 4 => HTl4.getD b 0
  | 5 => HTl5.getD b 0
  | 6 => HTl6.getD b 0
  | 7 => HTl7.getD b 0
  | 8 => HTl8.getD b 0
  | _ => 0
def PTl4 : List ℕ := [fw [0x1341000, 0x342000432400053, 0x30001e2430005340]]
def PTl5 : List ℕ := [fw [0x13351004325400, 0xed35000342540031, 0x254002134000a332, 0x2325400343300, 0x9a3510053721001, 0x4254008832000122, 0x5400112540066102, 0x6254009033100, 0x325400531020001, 0x2540050352006a35, 0x1008533100653510, 0xc3301003234000d, 0x13510085341003b1, 0x30053100009e330, 0x3b102003133200, 0x13340005310100b5, 0x23100d1301004221, 0x50005231003b1010, 0x2e221004e342004, 0xf330000e35300362, 0x2000ab254004e312, 0x3b740001735000, 0x922100173300016, 0x330000c34200a025, 0x534200163500, 0xed34000e0221002, 0xa341004e30200542, 0x540013330004c254], fw [0x742, 0x5100db3010047254]]
def PTl6 : List ℕ := [fw [0x21210003034100, 0x5f25100a32620048, 0x3400023102001621, 0x2210200237540, 0x8e7120060101001, 0x214009b262004e2, 0x5000bc3300097265, 0x83360001636200, 0xf030100d33500087, 0x33100d2340002836, 0x1004d36100227540, 0x7210008e100008, 0xf262000334200473, 0x6006061400d3340, 0xd6104004c10100, 0xd333000601000063, 0xa020059100001630, 0x2008665000236520, 0x226520042260001, 0x1331008e614002a3, 0x3100d61020023000, 0x22000006e26500, 0x6c26500303620068, 0x2650007216001635, 0x2008333000333510, 0x113410030352005, 0xe265000333200d33, 0x6000a210000a2104], fw [0x60b20001322100, 0x1736000237320022, 0x732000c301005910, 0x3000f33100231050, 0x22105007c340007, 0xb34100a460200c62, 0x600113610078350, 0xdf2650048b4000, 0x21213004c1030099, 0x206004f206005a34, 0x1004c100002e3620, 0x483500048101004, 0xca0400ce2650023b, 0x150022b150074260, 0x4c751002310300, 0x22103003f20600b9, 0x3020023101002210, 0x1001b20600342100, 0x1836000a4b50000, 0x33000483200048b, 0x200022650002e205, 0xaa650004875401, 0x220600d133000b4, 0x265002721000b226, 0x5008b702002b3400, 0xb022600ae265004, 0x8b5000d6100004f3, 0x4100d23500083350], fw [0x11301002026500, 0xb26000173500019, 0x265006e342001226, 0x500112650063b150, 0x10265000f265007, 0xa360000a26500a21, 0x5000926500d2330, 0x8262000626500, 0x526500032650009, 0x340006310100b931, 0x2000222600601020, 0x12650000265007, 0x7360004d20600a27, 0x30007d3400011351, 0x78360004ca2100, 0x59104005a36200a4, 0xb100048720002e36, 0x59102002f2320, 0x4cb2500d2360002, 0xd22100b5360004c1, 0x400093200048730, 0x4c102001733000, 0xf534100481030030, 0x2300078330004810, 0x20023a0500601030, 0xb63510048740010, 0xd330002033100783, 0x40001a22100c1260], fw [0x8e60200bc342007b, 0x2600056265001734, 0x5426500d6a540, 0x8e713010f260002, 0x2104004810000d43, 0x400041206008e732, 0x9a330003d34000, 0x4a22600462260045, 0x265006f26000f433, 0x1008672100442650, 0xa21020086105004, 0xf36100db30200be3, 0x51003d265000f220, 0x2270400f530100, 0x812600036265008b, 0xb150035265008131, 0x6005f26100861020, 0x3c206002c26500a, 0x2a54002b265002a2, 0x65002926500a2101]]
def PTl7 : List ℕ := [fw [0x36370000b00000, 0x2d6020009370000b, 0x4000020227002020, 0x70018703000b5020, 0x2eb040027204002, 0xe665000bf2300297, 0x60002d665000bf31, 0x32732000bf4300, 0x321060000321002b, 0x602002d732002e10, 0x4001b272002b6650, 0x1a227002e105002, 0xd105000b103000b1, 0x40026665002b732, 0x15340002f37000, 0x1722700063700015, 0x3700032b060019a0, 0x3000b404000be310, 0x23665002b105002, 0x97210032103002c2, 0x5000237400026740, 0x26732003210000, 0x2910500291060009, 0x360002e101001d25, 0x4036000142270, 0x26104002d103002, 0x61050023721000d3, 0x6000003050043630], fw [0x3d270002b10000, 0x1964100186410023, 0x750000be02004176, 0xbe51000be530, 0x29a600032613000, 0x83600019000000bf, 0x400180000043665, 0x36360000934000, 0xb4050042703001d, 0x352000be21000b40, 0x3003733000142060, 0x42665002f271001, 0xd260000b101001e3, 0x410004207000b754, 0x1d342004272100, 0x4172100411050012, 0x270000bf41000b75, 0x3000bf510046b060, 0x83400015330000, 0x202003a66500181, 0x300231000046100, 0x23760000bf2100, 0xb503000b743000b, 0xf52003b330002427, 0x2000b651000bf030, 0x453600028250003, 0xa104003a10500373, 0x600008370000be05], fw [0x42b40002310600, 0x18640001c2040043, 0x6400000276002374, 0x3000120700466160, 0x32614000be04000, 0x83500022742000e3, 0x50003a7010045350, 0xbf02000935000, 0x4427200221060023, 0xb40000b7210019a6, 0x50018a6500373400, 0x1c302001d331000, 0xb105000c20600233, 0x3000191010022640, 0x18101004027200, 0x1974300103510040, 0x3500028240003737, 0xbf5400431000, 0x37350003e272001, 0xb360002735100187, 0x43003d2720001201, 0x44330000bb0500, 0xbf530032612000b, 0x102000be54001910, 0x6001810600093520, 0xb1000026101000, 0xb401000be23002d1, 0xb500002ea01], fw [0x2ea65002310200, 0x2da65000c2720019, 0xa040019665002d10, 0x200186650026a610, 0xa2760009276002, 0x3730003633000213, 0x7002ba650008276, 0x22101001535000, 0x1972100187210007, 0x2720006217002b10, 0x2001910400181040, 0x191050026a65001, 0x8105000527600291, 0x100426010036340, 0x102500023b3000, 0x297540026a510023, 0xa650026102002c33, 0x10026100001c3520, 0x233400004227000, 0x251000be01000be, 0x30026a030003221, 0x41a60000833000, 0x2975300242700026, 0x741000bf05001910, 0x2000220700181020, 0x11370003e270002, 0x6106000122700221, 0x153600016350], fw [0x35350002720, 0x5001327000231050, 0x1a2070036350001, 0x2272002b103002c3, 0x52001c3500022710, 0x11360002910200, 0xbe52000b504001d, 0x270000c270002210, 0x4002210500261030, 0x14207000bf42000, 0xbe430023720000bf, 0x1000d2270009330]]
def PTl8 : List ℕ := [fw [0xf430000f5200, 0xf540000f420000, 0xe6000001010000e4, 0x300004000000e120, 0xe400000e42000, 0xe6100004040000a, 0x650000e100000402, 0x505000010000, 0x7430000f300000, 0x7420000f40000010, 0x60000f1000005020, 0x7320000f41000, 0xf53000064000000, 0xe650000f62, 0x5010000f1200, 0xf200000f320000, 0xe530000f63000010, 0x200001030000e640, 0x4030000e20000, 0xf6000004050000f, 0x510000e410000503, 0xf310000e3200, 0xe630000f500000, 0x26500004010000e3, 0x10000e300000e510, 0x5060000504000, 0xf610000f6500004, 0x60000f640000500], fw [0xe540, 0x6650000e62000, 0xe50000071000001, 0x400001050000e52]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 4 => PTl4.getD b 0
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | 7 => PTl7.getD b 0
  | 8 => PTl8.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 3612 (Sgen 3612 9 xsT PT) NN (idxGen NB HB HT) id poolT s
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
theorem h_5_60_7 : span (Z 5) 7 60 = true := by decide +kernel
theorem j_5_0_24 : span (Z 5) 24 0 = true := @span_join (Z 5) 12 0 12 h_5_0_12 h_5_12_12
theorem j_5_24_24 : span (Z 5) 24 24 = true := @span_join (Z 5) 12 24 12 h_5_24_12 h_5_36_12
theorem j_5_48_19 : span (Z 5) 19 48 = true := @span_join (Z 5) 12 48 7 h_5_48_12 h_5_60_7
theorem j_5_0_48 : span (Z 5) 48 0 = true := @span_join (Z 5) 24 0 24 j_5_0_24 j_5_24_24
theorem j_5_0_67 : span (Z 5) 67 0 = true := @span_join (Z 5) 48 0 19 j_5_0_48 j_5_48_19
theorem z_5 : span (Z 5) 67 0 = true := j_5_0_67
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
theorem h_6_228_10 : span (Z 6) 10 228 = true := by decide +kernel
theorem j_6_0_24 : span (Z 6) 24 0 = true := @span_join (Z 6) 12 0 12 h_6_0_12 h_6_12_12
theorem j_6_24_24 : span (Z 6) 24 24 = true := @span_join (Z 6) 12 24 12 h_6_24_12 h_6_36_12
theorem j_6_48_24 : span (Z 6) 24 48 = true := @span_join (Z 6) 12 48 12 h_6_48_12 h_6_60_12
theorem j_6_72_24 : span (Z 6) 24 72 = true := @span_join (Z 6) 12 72 12 h_6_72_12 h_6_84_12
theorem j_6_96_24 : span (Z 6) 24 96 = true := @span_join (Z 6) 12 96 12 h_6_96_12 h_6_108_12
theorem j_6_120_24 : span (Z 6) 24 120 = true := @span_join (Z 6) 12 120 12 h_6_120_12 h_6_132_12
theorem j_6_144_24 : span (Z 6) 24 144 = true := @span_join (Z 6) 12 144 12 h_6_144_12 h_6_156_12
theorem j_6_168_24 : span (Z 6) 24 168 = true := @span_join (Z 6) 12 168 12 h_6_168_12 h_6_180_12
theorem j_6_192_24 : span (Z 6) 24 192 = true := @span_join (Z 6) 12 192 12 h_6_192_12 h_6_204_12
theorem j_6_216_22 : span (Z 6) 22 216 = true := @span_join (Z 6) 12 216 10 h_6_216_12 h_6_228_10
theorem j_6_0_48 : span (Z 6) 48 0 = true := @span_join (Z 6) 24 0 24 j_6_0_24 j_6_24_24
theorem j_6_48_48 : span (Z 6) 48 48 = true := @span_join (Z 6) 24 48 24 j_6_48_24 j_6_72_24
theorem j_6_96_48 : span (Z 6) 48 96 = true := @span_join (Z 6) 24 96 24 j_6_96_24 j_6_120_24
theorem j_6_144_48 : span (Z 6) 48 144 = true := @span_join (Z 6) 24 144 24 j_6_144_24 j_6_168_24
theorem j_6_192_46 : span (Z 6) 46 192 = true := @span_join (Z 6) 24 192 22 j_6_192_24 j_6_216_22
theorem j_6_0_96 : span (Z 6) 96 0 = true := @span_join (Z 6) 48 0 48 j_6_0_48 j_6_48_48
theorem j_6_96_96 : span (Z 6) 96 96 = true := @span_join (Z 6) 48 96 48 j_6_96_48 j_6_144_48
theorem j_6_0_192 : span (Z 6) 192 0 = true := @span_join (Z 6) 96 0 96 j_6_0_96 j_6_96_96
theorem j_6_0_238 : span (Z 6) 238 0 = true := @span_join (Z 6) 192 0 46 j_6_0_192 j_6_192_46
theorem z_6 : span (Z 6) 238 0 = true := j_6_0_238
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
theorem h_7_276_7 : span (Z 7) 7 276 = true := by decide +kernel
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
theorem j_7_264_19 : span (Z 7) 19 264 = true := @span_join (Z 7) 12 264 7 h_7_264_12 h_7_276_7
theorem j_7_0_48 : span (Z 7) 48 0 = true := @span_join (Z 7) 24 0 24 j_7_0_24 j_7_24_24
theorem j_7_48_48 : span (Z 7) 48 48 = true := @span_join (Z 7) 24 48 24 j_7_48_24 j_7_72_24
theorem j_7_96_48 : span (Z 7) 48 96 = true := @span_join (Z 7) 24 96 24 j_7_96_24 j_7_120_24
theorem j_7_144_48 : span (Z 7) 48 144 = true := @span_join (Z 7) 24 144 24 j_7_144_24 j_7_168_24
theorem j_7_192_48 : span (Z 7) 48 192 = true := @span_join (Z 7) 24 192 24 j_7_192_24 j_7_216_24
theorem j_7_240_43 : span (Z 7) 43 240 = true := @span_join (Z 7) 24 240 19 j_7_240_24 j_7_264_19
theorem j_7_0_96 : span (Z 7) 96 0 = true := @span_join (Z 7) 48 0 48 j_7_0_48 j_7_48_48
theorem j_7_96_96 : span (Z 7) 96 96 = true := @span_join (Z 7) 48 96 48 j_7_96_48 j_7_144_48
theorem j_7_192_91 : span (Z 7) 91 192 = true := @span_join (Z 7) 48 192 43 j_7_192_48 j_7_240_43
theorem j_7_0_192 : span (Z 7) 192 0 = true := @span_join (Z 7) 96 0 96 j_7_0_96 j_7_96_96
theorem j_7_0_283 : span (Z 7) 283 0 = true := @span_join (Z 7) 192 0 91 j_7_0_192 j_7_192_91
theorem z_7 : span (Z 7) 283 0 = true := j_7_0_283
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
  refine prove_base 7 3612 9 fT rowsT xsT poolT NN NB HB HT PT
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

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [15]⟩], 16⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_94956__k10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_94956__k10 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (1355210163914719696523528805136273695 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (1355210163914719696523528805136273695 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_94956__k10.upper, PEqualNP.Outside.V_meta_94956__k10.lower⟩
