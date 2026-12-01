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
namespace PEqualNP.Outside.V_meta_94557__k10
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0x1115151511151537) 64) 0x1115153711151537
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
def rowsT : List ℕ := [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114, 116, 120, 124]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0x1200900480, 0x4802401200001, 0x2009004800004802, 0x4012000012009004, 0x8000048024012000, 0x120090048000048, 0x240120000120090, 0x480000480240120, 0x1200900480000, 0x4802401200001200, 0x9004800004802401, 0x2000012009004800, 0x48024012000012, 0x90048000048024, 0x120000120090048, 0x480240120000, 0x1200900480000480, 0x2401200001200900, 0x4800004802401200, 0x12009004800004, 0x8024012000012009, 0x48000048024012, 0x120090048000, 0x480240120000120, 0x900480000480240, 0x1200001200900480, 0x4802401200001, 0x2009004800004802, 0x4012000012009004, 0x8000048024012000, 0x120090048000048, 0x240120000120090, 0x480000480240120, 0x1200900480000, 0x4802401200001200, 0x9004800004802401, 0x2000012009004800, 0x48024012000012, 0x90048000048024, 0x120000120090048, 0x480240120000, 0x1200900480000480, 0x2401200001200900, 0x4800004802401200, 0x12009004800004, 0x8024012000012009, 0x48000048024012, 0x120090048000, 0x480240120000120, 0x900480000480240, 0x1200001200900480, 0x4802401200001, 0x2009004800004802, 0x4012000012009004, 0x8000048024012000, 0x120090048000048, 0x240120000120090, 0x480000480240120, 0x1200900480000, 0x4802401200001200, 0x9004800004802401, 0x2ffffffffffffc00, 0xffffff, 0xffffffffffffffff, 0xfff0000000000003, 0xffffffffffffffff, 0xffffffffc0000000, 0xfffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffff000000000, 0x3ffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffc0000000000, 0xffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffff000000000000, 0x3fffffffffffffff, 0xfffffffffc000000, 0xffffffffff, 0xfffffffffffffff0, 0x3ffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffffc00, 0xffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffff0000, 0x3fffffff, 0xffffffffffffffff, 0xfc000000000000ff, 0xffffffffffffffff, 0xfffffff000000000, 0x3ffffffffffff, 0xffffffffffffc000, 0xfffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffff00000, 0x3ffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffc000000, 0xffffffffff, 0xfffffffffffffff0, 0x3ffff, 0xffffffffffffffff, 0xffffc00000000000, 0xfffffffffffffff, 0xffffffffff000000, 0x3fffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffc0000000, 0xfffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffff000000000, 0x3ffffffffffff], fw [0x12424412209104, 0x9091048824412424, 0x4122091049091048, 0x8244124244122091, 0x490910488244124, 0x2441220910490910, 0x4882441242441220, 0x9104909104882441, 0x2424412209104909, 0x1048824412424412, 0x2091049091048824, 0x4124244122091049, 0x910488244124244, 0x1220910490910488, 0x2441242441220910, 0x4909104882441242, 0x4412209104909104, 0x8824412424412209, 0x1049091048824412, 0x4244122091049091, 0x488244124244122, 0x910490910488244, 0x1242441220910490, 0x9104882441242441, 0x2209104909104882, 0x4412424412209104, 0x9091048824412424, 0x4122091049091048, 0x8244124244122091, 0x490910488244124, 0x2441220910490910, 0x4882441242441220, 0x9104909104882441, 0x2424412209104909, 0x1048824412424412, 0x2091049091048824, 0x4124244122091049, 0x910488244124244, 0x1220910490910488, 0x2441242441220910, 0x4909104882441242, 0x4412209104909104, 0x8824412424412209, 0x1049091048824412, 0x4244122091049091, 0x488244124244122, 0x910490910488244, 0x1242441220910490, 0x9104882441242441, 0x2209104909104882, 0x4412424412209104, 0x9091048824412424, 0x4122091049091048, 0x8244124244122091, 0x490910488244124, 0x2441220910490910, 0x4882441242441220, 0x9104909104882441, 0x2424412209104909, 0x1048824412424412, 0x2091049091048824, 0x4fffffffffffffff, 0xffffffffff000000, 0x3fffffffff, 0xfffffffffffffffc, 0xffff, 0xffffffffffffffff, 0xfffff00000000000, 0x3ffffffffffff00, 0x3fffff, 0xffffffffffffffff, 0xfffc000000000000, 0xffffffffffffc000, 0xfffffff, 0xffffffffffffffff, 0xff0000000000003f, 0xfffffffffff00000, 0x3ffffffff, 0xffffffffffffffff, 0xc000000000000fff, 0xffffffffffffffff, 0xffffff0000000000, 0x3fffffffffffff, 0xfffffffffffc0000, 0xffffffff, 0xffffc00000000000, 0xfffffffffffffff, 0xffffffffff000000, 0x3fffffffff, 0xfff0000000000003, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffff00, 0x3fffff, 0xffffffffffffffff, 0xfffc000000000000, 0xffffffffffffffff, 0xfffffffff0000000, 0x3ffffffffff, 0xff0000000000003f, 0xffffffffffffffff, 0xfffffffc00000000, 0xffffffffffff, 0xc000000000000fff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffc0000, 0xffffffff, 0xffffffffffffffff, 0xf0000000000003ff, 0xffffffffffffffff, 0xffffffc000000000, 0xffffffffffffc, 0xffff, 0xffffffffffffffff, 0xfffff00000000000, 0x3ffffffffffff00, 0x3fffff, 0xffffffffffffffff, 0xffffffffffffffff], fw [0xa49498a4c52629, 0x25262931498a4949, 0x8a4c526292526293, 0x1498a49498a4c526, 0x2925262931498a49, 0x498a4c5262925262, 0x931498a49498a4c5, 0x262925262931498a, 0x49498a4c52629252, 0x62931498a49498a4, 0xc526292526293149, 0x8a49498a4c526292, 0x5262931498a49498, 0xa4c5262925262931, 0x498a49498a4c5262, 0x925262931498a494, 0x98a4c52629252629, 0x31498a49498a4c52, 0x62925262931498a4, 0x9498a4c526292526, 0x2931498a49498a4c, 0x5262925262931498, 0xa49498a4c5262925, 0x262931498a49498a, 0x4c52629252629314, 0x98a49498a4c52629, 0x25262931498a4949, 0x8a4c526292526293, 0x1498a49498a4c526, 0x2925262931498a49, 0x498a4c5262925262, 0x931498a49498a4c5, 0x262925262931498a, 0x49498a4c52629252, 0x62931498a49498a4, 0xc526292526293149, 0x8a49498a4c526292, 0x5262931498a49498, 0xa4c5262925262931, 0x498a49498a4c5262, 0x925262931498a494, 0x98a4c52629252629, 0x31498a49498a4c52, 0x62925262931498a4, 0x9498a4c526292526, 0x2931498a49498a4c, 0x5262925262931498, 0xa49498a4c5262925, 0x262931498a49498a, 0x4c52629252629314, 0x98a49498a4c52629, 0x25262931498a4949, 0x8a4c526292526293, 0x1498a49498a4c526, 0x2925262931498a49, 0x498a4c5262925262, 0x931498a49498a4c5, 0x262925262931498a, 0x49498a4c52629252, 0x62931498a49498a4, 0xc526292526293149, 0x8fffffffffffffff, 0xffffffffffffffff, 0xffffffc000000000, 0x0, 0xffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfc00000000000000, 0x3fffff, 0xffffffffffffffff, 0xffffffffffffffff, 0x0, 0xfffffff, 0xffffffffffffffff, 0xffffffffffffffc0, 0x0, 0x3ffffffff, 0xffffffffffffffff, 0xfffffffffffff000, 0x0, 0x0, 0x3fffffffffffff, 0xffffffffffffffff, 0xffffffff00000000, 0x0, 0xfffffffffffffff, 0xffffffffffffffff, 0xffffffc000000000, 0x3, 0xffffffffffffffff, 0xffffffffc0000000, 0xfffffffffff, 0xffffffffffffffff, 0xffffffffffc00000, 0x0, 0x0, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffc0000000000, 0x3f, 0xffffffffffffffff, 0xffffffffffffffff, 0xffff000000000000, 0xfff, 0xffffffffffffffff, 0xffffff0000000000, 0x3fffffffffffff, 0xffffffffffffffff, 0xffffffff00000000, 0x0, 0x3ff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfff0000000000000, 0xffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfc00000000000000, 0x3fffff, 0xffffffffffffffff, 0xfffc000000000000], fw [0xc718e0c7063831, 0xc63831c18e0c718e, 0xc7063831c63831c, 0x18e0c718e0c70638, 0x31c63831c18e0c71, 0x8e0c7063831c6383, 0x1c18e0c718e0c706, 0x3831c63831c18e0c, 0x718e0c7063831c63, 0x831c18e0c718e0c7, 0x63831c63831c18e, 0xc718e0c7063831c, 0x63831c18e0c718e0, 0xc7063831c63831c1, 0x8e0c718e0c706383, 0x1c63831c18e0c718, 0xe0c7063831c63831, 0xc18e0c718e0c7063, 0x831c63831c18e0c7, 0x18e0c7063831c638, 0x31c18e0c718e0c70, 0x63831c63831c18e0, 0xc718e0c7063831c6, 0x3831c18e0c718e0c, 0x7063831c63831c18, 0xe0c718e0c7063831, 0xc63831c18e0c718e, 0xc7063831c63831c, 0x18e0c718e0c70638, 0x31c63831c18e0c71, 0x8e0c7063831c6383, 0x1c18e0c718e0c706, 0x3831c63831c18e0c, 0x718e0c7063831c63, 0x831c18e0c718e0c7, 0x63831c63831c18e, 0xc718e0c7063831c, 0x63831c18e0c718e0, 0xc7063831c63831c1, 0x8e0c718e0c706383, 0x1c63831c18e0c718, 0xe0c7063831c63831, 0xc18e0c718e0c7063, 0x831c63831c18e0c7, 0x18e0c7063831c638, 0x31c18e0c718e0c70, 0x63831c63831c18e0, 0xc718e0c7063831c6, 0x3831c18e0c718e0c, 0x7063831c63831c18, 0xe0c718e0c7063831, 0xc63831c18e0c718e, 0xc7063831c63831c, 0x18e0c718e0c70638, 0x31c63831c18e0c71, 0x8e0c7063831c6383, 0x1c18e0c718e0c706, 0x3831c63831c18e0c, 0x718e0c7063831c63, 0x831c18e0c718e0c7, 0x63831c63831c18e, 0xfffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffff0000, 0x0, 0x0, 0x0, 0x3fffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffff0000000, 0x0, 0x0, 0x0, 0x3ffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffc0000000000000, 0x0, 0x0, 0x0, 0xfffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffffffc, 0x0, 0x0, 0xfffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0x0, 0x0, 0x0, 0x3f, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffff000, 0x0, 0x0, 0x3fffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffffc00, 0x0, 0x0, 0x0, 0xffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffc00000, 0x0, 0x0], fw [0xf81f00f807c03e, 0x7c03e01f00f81f0, 0xf807c03e07c03e0, 0x1f00f81f00f807c0, 0x3e07c03e01f00f81, 0xf00f807c03e07c03, 0xe01f00f81f00f807, 0xc03e07c03e01f00f, 0x81f00f807c03e07c, 0x3e01f00f81f00f8, 0x7c03e07c03e01f0, 0xf81f00f807c03e0, 0x7c03e01f00f81f00, 0xf807c03e07c03e01, 0xf00f81f00f807c03, 0xe07c03e01f00f81f, 0xf807c03e07c03e, 0x1f00f81f00f807c, 0x3e07c03e01f00f8, 0x1f00f807c03e07c0, 0x3e01f00f81f00f80, 0x7c03e07c03e01f00, 0xf81f00f807c03e07, 0xc03e01f00f81f00f, 0x807c03e07c03e01f, 0xf81f00f807c03e, 0x7c03e01f00f81f0, 0xf807c03e07c03e0, 0x1f00f81f00f807c0, 0x3e07c03e01f00f81, 0xf00f807c03e07c03, 0xe01f00f81f00f807, 0xc03e07c03e01f00f, 0x81f00f807c03e07c, 0x3e01f00f81f00f8, 0x7c03e07c03e01f0, 0xf81f00f807c03e0, 0x7c03e01f00f81f00, 0xf807c03e07c03e01, 0xf00f81f00f807c03, 0xe07c03e01f00f81f, 0xf807c03e07c03e, 0x1f00f81f00f807c, 0x3e07c03e01f00f8, 0x1f00f807c03e07c0, 0x3e01f00f81f00f80, 0x7c03e07c03e01f00, 0xf81f00f807c03e07, 0xc03e01f00f81f00f, 0x807c03e07c03e01f, 0xf81f00f807c03e, 0x7c03e01f00f81f0, 0xf807c03e07c03e0, 0x1f00f81f00f807c0, 0x3e07c03e01f00f81, 0xf00f807c03e07c03, 0xe01f00f81f00f807, 0xc03e07c03e01f00f, 0x81f00f807c03e07c, 0x3e01f00f81f00f8, 0x7c03e07c03e01f0, 0xfffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffc00000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x3ffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xf000000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffc0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x3fffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffff0000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0], fw [0xffe000fff8003f, 0xf8003ffe000ffe00, 0xfff8003ff8003ff, 0xe000ffe000fff800, 0x3ff8003ffe000ffe, 0xfff8003ff8003, 0xffe000ffe000fff8, 0x3ff8003ffe000f, 0xfe000fff8003ff80, 0x3ffe000ffe000ff, 0xf8003ff8003ffe00, 0xffe000fff8003ff, 0x8003ffe000ffe000, 0xfff8003ff8003ffe, 0xffe000fff8003, 0xff8003ffe000ffe0, 0xfff8003ff8003f, 0xfe000ffe000fff80, 0x3ff8003ffe000ff, 0xe000fff8003ff800, 0x3ffe000ffe000fff, 0x8003ff8003ffe000, 0xffe000fff8003ff8, 0x3ffe000ffe000f, 0xff8003ff8003ffe0, 0xffe000fff8003f, 0xf8003ffe000ffe00, 0xfff8003ff8003ff, 0xe000ffe000fff800, 0x3ff8003ffe000ffe, 0xfff8003ff8003, 0xffe000ffe000fff8, 0x3ff8003ffe000f, 0xfe000fff8003ff80, 0x3ffe000ffe000ff, 0xf8003ff8003ffe00, 0xffe000fff8003ff, 0x8003ffe000ffe000, 0xfff8003ff8003ffe, 0xffe000fff8003, 0xff8003ffe000ffe0, 0xfff8003ff8003f, 0xfe000ffe000fff80, 0x3ff8003ffe000ff, 0xe000fff8003ff800, 0x3ffe000ffe000fff, 0x8003ff8003ffe000, 0xffe000fff8003ff8, 0x3ffe000ffe000f, 0xff8003ff8003ffe0, 0xffe000fff8003f, 0xf8003ffe000ffe00, 0xfff8003ff8003ff, 0xe000ffe000fff800, 0x3ff8003ffe000ffe, 0xfff8003ff8003, 0xffe000ffe000fff8, 0x3ff8003ffe000f, 0xfe000fff8003ff80, 0x3ffe000ffe000ff, 0xf8003ff8003ffe00, 0xfffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffc00000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffc0000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0], fw [0xffffff0000003f, 0xffffc000000fffff, 0xf0000003fffffc00, 0xffffff000000, 0x3fffffc000000fff, 0xfff0000003fffffc, 0xffffff0000, 0x3fffffc000000f, 0xfffff0000003ffff, 0xfc000000ffffff00, 0x3fffffc00000, 0xffffff0000003ff, 0xfffc000000ffffff, 0x3fffffc000, 0xffffff0000003, 0xfffffc000000ffff, 0xff0000003fffffc0, 0xffffff00000, 0x3fffffc000000ff, 0xffff0000003fffff, 0xc000000ffffff000, 0x3fffffc000000, 0xffffff0000003fff, 0xffc000000ffffff0, 0x3fffffc0000, 0xffffff0000003f, 0xffffc000000fffff, 0xf0000003fffffc00, 0xffffff000000, 0x3fffffc000000fff, 0xfff0000003fffffc, 0xffffff0000, 0x3fffffc000000f, 0xfffff0000003ffff, 0xfc000000ffffff00, 0x3fffffc00000, 0xffffff0000003ff, 0xfffc000000ffffff, 0x3fffffc000, 0xffffff0000003, 0xfffffc000000ffff, 0xff0000003fffffc0, 0xffffff00000, 0x3fffffc000000ff, 0xffff0000003fffff, 0xc000000ffffff000, 0x3fffffc000000, 0xffffff0000003fff, 0xffc000000ffffff0, 0x3fffffc0000, 0xffffff0000003f, 0xffffc000000fffff, 0xf0000003fffffc00, 0xffffff000000, 0x3fffffc000000fff, 0xfff0000003fffffc, 0xffffff0000, 0x3fffffc000000f, 0xfffff0000003ffff, 0xfc000000ffffff00, 0x3fffffc00000, 0xfffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffff00000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]]
def NN : ℕ → ℕ
  | 4 => 6
  | 5 => 99
  | 6 => 337
  | 7 => 403
  | 8 => 77
  | 9 => 1
  | _ => 0
def HTl4 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xd6130415aeb766f9, 0x6aea95256ab01d96, 0x5e334b8a45f4f269]]
def HTl5 : List ℕ := [fw [0x9e1205ff9dff659a, 0x9cccc70c9c2e0c24, 0x96e844c596b5219e, 0x942de59690412765, 0x90064184898c8905, 0x883bcdac85afed3e, 0x850f1b3e83c646c3, 0x836ea3057f7d5b93, 0x76e674b2759485e4, 0x71f9f6717181aaa8, 0x6f6c01e96d27af4a, 0x69f17d3d5f5df098, 0x5bee827b57a46774, 0x52b30fa251cdc066, 0x50d95ab74f9423ea, 0x4d8406564d212a5e, 0x4b0e4e274a3d76ce, 0x4a1a57564679354c, 0x3e0d3eb93b5fc517, 0x3aa025dc39b3ff03, 0x3941f41535f238bb, 0x3388d97c32a4dcdf, 0x305814462e3017b0, 0x233d29ef1e9fe556, 0x1e2fec501952138c, 0x180bbc8617cc47f5, 0x173ed53e1492d5ed, 0x141a75141003bb1c, 0xeaeba640e433ae5, 0xb838e330974ec83, 0x423f433032b2750, 0x218082200c222f6], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff5b130f, 0xfcba402bf73ef2bc, 0xf510414ff4702f23, 0xf2f36266ef5f49e2, 0xecce4480ec51a1e8, 0xe8b7a27be750291e, 0xe6c86301e408bbb2, 0xe0f76c63e0bcc596, 0xdeb770d2da5b887a, 0xcf126e2acb49f9d5, 0xc7a06657c741f65b, 0xc51b452ac3fc774e, 0xc294fdf1bdf17570, 0xbcbd911eb9fc45a5, 0xb242badbb0e9856b, 0xaf4b9224ae434d35, 0xa9702538a470ebcb, 0xa286cb2e9f9bf896]]
def HTl6 : List ℕ := [fw [0x34e1abe633682408, 0x33614bd933245c78, 0x32a4dcdf30d64cf9, 0x308da872304a3fc5, 0x3028f83b301c2899, 0x2f3978082ee2c668, 0x2cc726fe2c65663e, 0x2ba446f428bf4438, 0x27900fe22785ae54, 0x24323f212278e167, 0x227870b521fb6758, 0x21ad1df42110f758, 0x20e127791f66841b, 0x1f40c4011e25a600, 0x1dc951841d3e72e0, 0x1d2d1dc71c9b6767, 0x1bb06bb91b8759a3, 0x1927a33318db5a52, 0x1856a5f5179c32f6, 0x173f5e181589cc0d, 0x1458f92613ae6137, 0x12f73ec9128bbf4a, 0x11f2943a109745a5, 0x101c065f1000e153, 0xed493a50eacd48a, 0xdfd46ff0ad525ff, 0xa3033d00943f9c1, 0x8f3a010086c7898, 0x80ce32f079ea87e, 0x765d44f050aa75b, 0x35daee1027593f7, 0x102c4950085bb38], fw [0x644e01cd63296ba0, 0x631d080d62d35984, 0x62083910619ed8a3, 0x60b5ccf8604342fd, 0x5f9e59cb5f7f9f96, 0x5f576a9a5e39d4dc, 0x5da24f795d53fbbb, 0x5c628b245a6a6acc, 0x594c18f558234f35, 0x57c1fde155c525e8, 0x5591782654d753c6, 0x53ad2b5e53162b78, 0x51cc8abb5186d792, 0x514f815e4fe93476, 0x4f422df74f397160, 0x4f07f30b4d19f314, 0x4c4833744bfd9e19, 0x4bb279b74b6c058c, 0x4b3ee5254b232531, 0x4b1157684aafd19a, 0x4a34f058495d5634, 0x48e37ab247f1b2bb, 0x471e043f45a7eb41, 0x45445c68444071e4, 0x4343d94641e4ec49, 0x41a5234e4097d9f5, 0x3f584d353ee8aa41, 0x3e566d633bf4b69a, 0x3afdd0f43ab3be6c, 0x3a483eed39d2265c, 0x3881b4e937eabf0f, 0x35d7ec6d357d66a5], fw [0x9132e17590ebf103, 0x8f71141c8d9b9905, 0x8cb63f498c4abfca, 0x8b4ec5ec8ae3466d, 0x8aa821b589dbf1b4, 0x89adb2dd897b6846, 0x884ed29e87e428ef, 0x859fdbfe854da773, 0x850ed6ab83dd1143, 0x83903d36824a8e21, 0x822b791881140b38, 0x80c3ffbb8068691a, 0x7fcf02b47f818bf2, 0x7ec9a7db7df85ef0, 0x7dd7dacb7d622e7e, 0x7c6e0d1a7bbcf2bc, 0x7ac1c51579f414a9, 0x79890a5e7975edf8, 0x795a4bb877ce0cee, 0x75b18dad74fc0547, 0x73d0ae03738ec112, 0x73377cf171f07e36, 0x7124aeb270c1936c, 0x702730b96fe5dec7, 0x6fc9f3ca6f93148f, 0x6f86de4c6f683e39, 0x6ea4ca126d00dc0b, 0x6c0b6ca06b409329, 0x6ad513aa6873d6f4, 0x66ff383c66a529e4, 0x66604e7b65853c61, 0x651c6bf064fcb85b], fw [0xc2a20aa1c2875c59, 0xc1ee74d8c1c0579c, 0xc0f45ea5c0c73cf1, 0xc03a3a45bf28aa31, 0xbf035ce8bd9be38b, 0xbcfe02c3bc0a594f, 0xbbaca381bb9ed9d0, 0xb8a7aac1b81245d6, 0xb7ad925eb7403164, 0xb6e3fffeb68b3f40, 0xb5664685b4c58bd8, 0xb1b9baeab17f931e, 0xb0095eedaf822afc, 0xaf16ab7dae1dc1e1, 0xac440acdac1d9614, 0xab23f1efaa15df1b, 0xa8eb75f8a83c66d3, 0xa76318b0a72ab84f, 0xa6fe0926a62497a9, 0xa59b9991a4f764cb, 0xa3369712a3064ac7, 0xa286cb2ea26f8f4d, 0xa195938ea144aed4, 0xa0a422f79fdd3577, 0x9f7684079ed49cb3, 0x9db4762a9d8db0c8, 0x9d86aeb09c8f4466, 0x9bf59b9a9b77d5bd, 0x9afd877a9acff7d8, 0x997419919731fea1, 0x95465a2393dee0c6, 0x929a5ad291401c40], fw [0xee5776eeee33196b, 0xee146732eb81d524, 0xead9879bea9bf65c, 0xea857506e9a891a1, 0xe9767ba1e823ce66, 0xe7fbc4c7e7eff70b, 0xe697370ae5dec12a, 0xe3be329ce20bdb82, 0xe1fd96ebe1a05c03, 0xde47bee3ddb5b164, 0xdc5ec26adb8a1738, 0xdb739674db24ec43, 0xda7a68ebda48513d, 0xd9abaeaad79beecd, 0xd7811551d766e9a0, 0xd65adc6ed5778e3b, 0xd559ec59d41f4414, 0xd3a2e4e8d35af28f, 0xd33ed867d2edc435, 0xd228da65d1c334fa, 0xd177d345d0b19290, 0xd098c8dad075efd3, 0xd017614ecf5d0553, 0xce13836dcbe8eabc, 0xcb922724cb8b8b3b, 0xcb782574ca2411de, 0xca0469a2c8e6c032, 0xc8d8c4d0c8a5dc9d, 0xc7c175f4c7a3585e, 0xc741f65bc5c484ee, 0xc544d1afc49a7429, 0xc4109a87c38635b4], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffdf3e424, 0xfd39bfc4fcba402b, 0xfb177232fa913e5f, 0xf958b02ff94b45d1, 0xf69a4b0df6155c34, 0xf5fdca8af3a56a5f, 0xf20b62f6f18d0d6e, 0xf14fb144f1204932, 0xf11b261ef01d1cf0]]
def HTl7 : List ℕ := [fw [0x23a31e7b23900a99, 0x223ba51e21fa614f, 0x20f898cf1fb87c86, 0x1f5abf3c1e6e788b, 0x1e1067031cf2c939, 0x1cee22e31c2220fd, 0x1c03b2101bef2062, 0x1b0ad92019554715, 0x1824742e16de78dc, 0x13ba4e08136b674f, 0x10b05b8e0f54133e, 0xef375ed0ed493a5, 0xebe5a640d8bfc90, 0xd64601f0d2e2907, 0xcb6623d0c2097fe, 0xc0b04f10ba31def, 0xb91623d0b6a2386, 0xa3ba49208d84c77, 0x863c67707306ea4, 0x6409fe105ae3373, 0x5abb61c057d4ec2, 0x4eede2b04ce3f9d, 0x4b206dd03bc9119, 0x3b88f240343e59a, 0x2eb77b302e29d50, 0x23c688e02315353, 0x22d725b0206078c, 0x1fae65701b72eef, 0x197c220018e0fb4, 0x182442e012aba0a, 0x102c4950085bb38, 0x7095aa003048c3], fw [0x4d7d35824cb90e8b, 0x4caef5ba4c59d882, 0x49bee695490fd770, 0x48ee229848b9989c, 0x47fe28ec466f0a2e, 0x46030948428ce4e1, 0x4221e86b413b16dd, 0x4049f4a43fca33b6, 0x3e567b563e478ff3, 0x3b78d4c43af737f5, 0x38f5acae38f09b34, 0x38a33fab3863baa4, 0x385424fc380965fd, 0x36e3baa5365ec425, 0x36096fb335f34306, 0x35a49fc531bf61a0, 0x30ebdc263030e146, 0x2e6f09a22e365925, 0x2da8fcf02c8abf40, 0x2c23c68d2c0a3d06, 0x2ba446f42b99f8e1, 0x2aadb2302a1d545a, 0x29f8e831293ec3d1, 0x28bf4438286f56a4, 0x2813577b277074f1, 0x26f2fae226c165cc, 0x2643ebbd263fb447, 0x25afb748258b8185, 0x257898fc25323d39, 0x24dc726024b1beba, 0x24aca2812463add3, 0x24323f2123cac3dc], fw [0x7124aeb270cc5713, 0x708242ac6ee9cc8c, 0x6e98eed16dd701e0, 0x6d8a9fac6d37f3cd, 0x6bc012c26bb4a7a8, 0x6b5493436b409329, 0x6ad513aa6a3e27da, 0x69ae5cc268197cd5, 0x67762499669ed48c, 0x656a53ab64491226, 0x635591bc62054fe4, 0x61354c91612bb860, 0x60f8ba2860e73e70, 0x60b5ccf860a6ea7c, 0x5e35e5d45dd37b54, 0x5daf82835d53fbbb, 0x5d1793fd5ce327a3, 0x5c92ac7a5c1d0584, 0x5babf3c15b8d78e9, 0x5ae3c1635a98119d, 0x5a85bcee5a664754, 0x59cb988e594c18f5, 0x58fecdf756ed5e59, 0x564714e855a9063a, 0x559805c35552529a, 0x5529906954900aa1, 0x5486573f52f73881, 0x52240e3e5046227e, 0x4f59dbcd4eeea039, 0x4e9d3bc04e7de56f, 0x4e006b604dbe8bd9, 0x4da5553c4da02508], fw [0x9c27728397b17e3a, 0x9731fea1960c2cc9, 0x95e3848d95347568, 0x9422c6e491e41d6a, 0x911ff8fe900e9af1, 0x8f4350288e9e478f, 0x8e88641e8e5b551a, 0x8d792de58d1f8137, 0x8c1a4da689ba615a, 0x88ce03198887d0c0, 0x87d8c19b8774e330, 0x86c71317865b664a, 0x857d6f1984df8640, 0x83b16be5834d06fa, 0x831224ea804e824d, 0x7fcf02b47f0aba2c, 0x7e9b8a607e8d401d, 0x7d8c2fd97d548566, 0x7d4169007d323307, 0x7d25c6c07c6f1167, 0x7c48971b7bfb690e, 0x7b9987f67b4144ae, 0x7ac1c5157a93efb1, 0x7a93a79a7a87d972, 0x79d9cb51797d08b5, 0x795a4bb878f8bab4, 0x7802a22177165b70, 0x77097a6d7657a98e, 0x7595373b74a1a7d0, 0x748d0e7474502d9c, 0x73d0ae0373956ed2, 0x7352595471a42e4b], fw [0xc7237765c652d761, 0xc58bd2a4c570f5ca, 0xc34c51ffc2f42539, 0xc2ced7f0c1675e93, 0xc0642085c054b1e9, 0xbf177944bedbc9cc, 0xbeba840abcf0f50b, 0xbc859fc9bc123383, 0xbbfb1d32bb32646e, 0xbb2212eab9a09d0d, 0xb8d3503ab89106e0, 0xb51397f6b453d6a6, 0xb3d4d9f5b1cc377f, 0xb1c79c87afbbe38d, 0xaf95413eadf1de02, 0xade15a23ad33fa5d, 0xab733cb4ab4f8314, 0xab2e93b8aafeee6a, 0xaa955eb4aa932d1b, 0xaa15df1ba9e41df6, 0xa8d26f72a88f76de, 0xa82f2ea6a7a3302d, 0xa764dde4a6560feb, 0xa5fd9fcfa56d5033, 0xa5437b6fa511591e, 0xa45734bea341ff0f, 0xa2a017bba1592bd0, 0xa080664c9fddeeca, 0x9fb5ec7a9f487577, 0x9f18ecef9ec754c1, 0x9e9b72e09e0d3061, 0x9d8db0c89c69f10b], fw [0xf4ebc43af222f1f6, 0xf1c31eb6f19725cd, 0xf0a4ce33ef4d502c, 0xee355490ed81c3c9, 0xed7dc9c8ed740ca9, 0xecd10eb1ecb057f2, 0xebfdf451ebef496e, 0xebe4c800ea2d71ca, 0xe922b0cae86bebe8, 0xe79b9abbe6e1765b, 0xe4e0ab63e2f0a75a, 0xe0a746cfe02215fb, 0xe018638fde78c5f8, 0xde06798dddc4c243, 0xdda2d7e0dca65c41, 0xdc6edf09dc1d7dd9, 0xdb48acc8da30256e, 0xd844e280d4f07a00, 0xd4416adbd3e2dc56, 0xd32fbc57d2bedb49, 0xd241a0add1a09d99, 0xd1510547d0a3f0f6, 0xd096e0e7d0258531, 0xd017614ecfd48052, 0xcf570643cdef8ce6, 0xcd45569fcd2dde19, 0xcca43fd8cc744e93, 0xcc0e198bca829d0d, 0xca38e276ca0522fe, 0xc996565cc956d0ff, 0xc918dc4dc89da9a1, 0xc7b162f0c74fb286], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffe9f644b, 0xfc21ebfefc13cf5d, 0xfc085cccfbb66c7f, 0xfae0cbe4fa35e2f3, 0xf9e0d73cf9593d04, 0xf9249570f8fcb121, 0xf8d5f08ff86cf653, 0xf86a7110f7681a73, 0xf707a382f5d60285, 0xf5588876f51b2c4c]]
def HTl8 : List ℕ := [fw [0xddfba076d46f6bfe, 0xd3e2dc56ce045d7e, 0xcb1b2d8ecaeef26d, 0xc4202cf1c2e2f44c, 0xbfddae8bbefddf76, 0xb81f51aeade15a23, 0xa90ef677a88f76de, 0xa822afc6a7a3302d, 0xa1592bd099d7a7d1, 0x94eb740693da15f9, 0x930ecb309269c297, 0x8a26e1527f0aba2c, 0x7e8d401d7e5f22a2, 0x7d25c6c0726469d9, 0x71036ed56b419fa1, 0x617afd8b5f776ec9, 0x5d9713965d1793fd, 0x5a85bcee59cb988e, 0x594c18f54cb99da0, 0x49ce845046585fe9, 0x450691e544156fac, 0x3c6ebab339bebe0e, 0x39701acd38f09b34, 0x2c8abf40275b85a1, 0x25c5dc5720b99deb, 0x1fcf2d181fba9b6a, 0x1081dd450fec1306, 0xf5cdd4509773124, 0x8ba593305fcce5b, 0x582a9f7057d4ec2, 0x4ce3f9d043c10b2, 0x3bc9119022d725b], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffd3d7d4, 0xfeac46ecfe015dfb, 0xf58e99bef470493b, 0xf14d3ed1edf8ecd2, 0xed7dc9c8eb6715c3, 0xeaacf163ea2d71ca, 0xe8ac266be02215fb]]
def NB : ℕ → ℕ
  | 4 => 1
  | 5 => 2
  | 6 => 6
  | 7 => 7
  | 8 => 2
  | _ => 0
def HB : ℕ → ℕ
  | 4 => 0x45f4f269
  | 5 => 0x9f9bf89600c222f6
  | 6 => fw [0xf01d1cf0c38635b4, 0x91401c4064fcb85b, 0x357d66a50085bb38]
  | 7 => fw [0xf51b2c4c, 0xc74fb2869c69f10b, 0x71a42e4b4da02508, 0x23cac3dc003048c3]
  | 8 => 0xe02215fb022d725b
  | _ => 0
def HT (s b : ℕ) : ℕ :=
  match s with
  | 4 => HTl4.getD b 0
  | 5 => HTl5.getD b 0
  | 6 => HTl6.getD b 0
  | 7 => HTl7.getD b 0
  | 8 => HTl8.getD b 0
  | _ => 0
def PTl4 : List ℕ := [fw [0x1312001, 0xa340000231200063, 0x31001a3300006341]]
def PTl5 : List ℕ := [fw [0x4d351003925000, 0x8135001313300124, 0x340004534000a334, 0x1233000093300, 0x533500009350001, 0xb35200f830300453, 0x20003b10400ef331, 0x3b101001d34000, 0x4535000cb3310095, 0x254014135000db34, 0x7e25400123500, 0x147350003b102000, 0x7304001d35000b53, 0x120065254003b620, 0x7b350001435000, 0xac331011d3300105, 0x7310011250008434, 0x11d35000073500, 0xd51000023350001, 0x310013330400833, 0x31006333100c7220, 0x2a25400d573100, 0xf23500133350004f, 0x330004c342008334, 0x1004833100463420, 0x4531200e5340004, 0xd331003734000af3, 0x1500453300033330], fw [0xcd3, 0x5000002540053340, 0x3b100010510000, 0x44205004d34100af, 0x302001b34200ba34, 0xb834000d51010, 0xa3350001d330002, 0x3340009134100143, 0x30002c2050124350, 0x146330000932000, 0x6d34100ba35000b8, 0x350004e35000db35, 0x5c341012d3400, 0x131350007b330006, 0xd321003b72100de2, 0x54000e3100081330]]
def PTl6 : List ℕ := [fw [0xa0705018e36000, 0x9c26000b533000b3, 0x3200189360009a35, 0x1002810300a56430, 0x1853600057705002, 0x810400a0631005e2, 0x6500242020051000, 0xfd703000310000, 0x4100000027520003, 0x1030002101004726, 0x5000310400432650, 0x12620600e1b50002, 0x8703008c26000f22, 0x6003b26500b3100, 0x188206008726000, 0x1c26100bf1010034, 0x265008d206003126, 0x50030265002f2650, 0x14d2060003705000, 0x360200bf10000b46, 0x200026400152260, 0x28000010626000, 0xd0262012833000ff, 0x26000e1b40002860, 0x200a510500062600, 0x1e226005710000a, 0x10400e720600492, 0x200030000002000], fw [0xaf350000210000, 0xb226000692150064, 0x220005110100a500, 0x12f20200281050, 0xc3705005520200a, 0xa26500a6260001a2, 0x200a826000a3265, 0x1210018e35000, 0x5173100e1b200189, 0x3500185350015c32, 0x2810200031050, 0x8e2620002103014, 0x9360005110000a51, 0x1f3010057103, 0xfd100000210400, 0x57104002d36000fb, 0x3120086265000274, 0x1002810000511020, 0xa1330007d26500b, 0x3b2000a060200411, 0x100031020041103, 0xc363100bd26000, 0xb3750001b26000a4, 0x26000fd105007326, 0x5004171200b3b500, 0x51705005160300b, 0x471200a5703006d2, 0x6016e20600fd705], fw [0x93261000275100, 0xe16010002a5400b4, 0x103004d26100b410, 0x4004826101742600, 0xec312001f316003, 0x434100ef2650041a, 0x30028742003c301, 0x1f30300bf70300, 0x2753002d3410007, 0x20600e6265000020, 0x6003822000813010, 0x322150029206007, 0x8361005826000262, 0x600571050002650, 0x2021000c370400, 0x5110500db265001d, 0x210000374200ce26, 0x5004110500132100, 0x1121600f132100a, 0x7040008301000c3, 0x41002d3500057102, 0xc226500b126000, 0xc122600102600135, 0x3300051103010826, 0x10094705000c2010, 0x4110200b471400f, 0xd64300b374001572, 0x6004e2020041100], fw [0x2870500a136000, 0xbf10500e82600189, 0x3300028712018533, 0x13a26500d31020, 0xcd1020125204007, 0x4302014733000912, 0x61004626100c3102, 0xb3730004026100, 0xb3b40002810100bf, 0x102012a26500f920, 0x2005f20600e82400, 0xb41020071202006, 0xe206006320600c31, 0xbf705006c210, 0x10c251000210200, 0xf630400027430090, 0x2600185340000210, 0x5004220601303300, 0xb536000b3350005, 0x7742006020600d31, 0x1011026000cd101, 0x51b31010b26500, 0x3601005d2100037, 0x206004e31200e526, 0x3c30300417320, 0xcd1030071310001, 0x226000c310100c31, 0x300962610004330], fw [0x101105008226001, 0x4420200e825000b4, 0x100003826200a570, 0x500cd60300286130, 0x71214008b26100b, 0xf742002e26001452, 0x20000422000b4742, 0x6520600b373100, 0x286430101b010002, 0x742002d330007726, 0x100b920600682600, 0x517010080260004, 0x16020092206011c2, 0x6000577030149350, 0xaf33000a073200, 0x27260004c2160078, 0x2600032301003e30, 0x100b3720001f3020, 0x16126000e1105000, 0x3643009473100e32, 0x6000852060003703, 0x1730300d310500, 0xa010000cd105009d, 0x260009a33100d3b0, 0x3006433000b53500, 0xac20200b3340005, 0x330200bc26000c31, 0x500e1101018e330], fw [0x53312, 0x2654000225400, 0x5764300f02600070, 0x20600e823000e173, 0x10130350002c2600, 0x41631003733100d, 0x3732001f33200517, 0x41003a2600034331]]
def PTl7 : List ℕ := [fw [0x102001027600, 0x103000f276003d, 0x6020018260003273, 0x1003073200117600, 0x4730000e227001, 0x1740000d272000c2, 0x7600257010022330, 0x16331002c27000, 0x466000482600042, 0x100001c705002c37, 0x1001b70400406020, 0x25762001b500003, 0xb370000b227000a2, 0x2700326010027a65, 0x9276004434000, 0x25a65001d7300011, 0x75300173700032b2, 0x1bf0300082760, 0x40000007276000, 0x30000030a6000010, 0x45a030001705, 0x4661001210000, 0x366100062720000, 0x12a600032b5, 0x522700277640, 0x276500003665000, 0x1662000326500113, 0x2000022720025764], fw [0x12660000076200, 0x3535000401000004, 0x1010003101001a27, 0x6001db2000011020, 0x1010019272001, 0x8276003835000172, 0x7200162760037370, 0x1660003476200, 0xf3700034a650032, 0x7620012000001527, 0x6002136000276600, 0x307610022370001, 0x2662001037000142, 0x760013272002f761, 0x18371002fa0200, 0x2fa650004100002b, 0x3700011000002860, 0x6003060200282060, 0x327650030765003, 0x3370001166200116, 0x6500112650028602, 0x1a60000476400, 0x410200281010003, 0x1020018270000176, 0x5000410300353400, 0x11030003103001, 0xc7030034731002f7, 0x64001b7020001104], fw [0x12260001110200, 0x346500001703001b, 0x4020000b20001637, 0x23227001c7060, 0xd2700006270001, 0xb70500042600004b, 0x40004b2700022340, 0x1be41001520400, 0x11100003d7620000, 0xb40003c330004060, 0x60016306003da650, 0x383600040206000, 0x9360002933100456, 0x6001be430045206, 0x100002d37000, 0x117500010360001b, 0xf310011720001276, 0x10000b50001d0000, 0x12103001c000001, 0xb0000012104003d7, 0x6400041050020270, 0x3104003120400, 0x28705003d6500001, 0x10100001050032b4, 0x310500037520, 0x223500035370001, 0x17630011101003c3, 0x6000001060037360], fw [0xf360000227000, 0x1260002e2270004, 0x7620003762000176, 0x30003a65002d2270, 0x1b502002b217002, 0xa2210028100003c3, 0x7000093050035360, 0x35330001210500, 0x1260200047650003, 0x764001d100000176, 0x1001bf2100213700, 0x3c3500039270000, 0xc204001db50001c1, 0x1b100000a302, 0x45a06001e10100, 0x2e20700111040039, 0x2050012102001e10, 0x2004b26000047310, 0x1d1020003731001, 0xc103001b102001d1, 0x300262270001742, 0x1c104003d10000, 0x1b10300007310011, 0x1050011751003466, 0xa1000327600, 0x40a060006340003, 0x1270003026000373, 0x5000262040013270], fw [0x1bf54002135000, 0x29250001be050028, 0x102004b250002710, 0x1002510100016020, 0x1bf51001be53003, 0x660003637000117, 0x61000a207001be51, 0x12765003622700, 0x36500011a65003f, 0x270003c340004270, 0x3001be3200292300, 0x2f760001bf02001, 0x27420011764001bf, 0x1001e1040003651, 0x1105001d10500, 0x2c3030022360001c, 0x1060000661001b10, 0x5000010400007650, 0x1e1050000a60001, 0xe751004510000036, 0x60001d106002fb05, 0x1c101001d76200, 0x1c7130011b200037, 0x330001e100002776, 0x30030a0300427050, 0x4b500025763001, 0x62710025102001c1, 0x2001b101001bf04], fw [0x11730002f10400, 0x1b4050023207001b, 0x5040029240002620, 0x7001bf53001e7610, 0x25602002f105001, 0x2703004a37000162, 0x3002f751001ea65, 0x32a60000937000, 0x42612001b400001b, 0x4030001100001210, 0x1001e764002c2600, 0x28a060000764002, 0x260001be0200301, 0x1db400039260, 0x1be04001c71200, 0x4560200046320003, 0x632001e720000164, 0x3000076000153700, 0x632001d731001, 0xbf32001c7420004b, 0x20001b7310028105, 0x27104002510400, 0x3837000292600027, 0xb02003d660001be0, 0x30028106001be210, 0x271050028763001, 0x2763002c36100251, 0x50025752001c615], fw [0x482, 0x7000427060005370, 0x1b4010004a6000, 0x1bf41001c6160037, 0x3400032105001d66, 0xc370001bf050, 0x30105001be01002, 0x9270000b20700287, 0x4200277210009321]]
def PTl8 : List ℕ := [fw [0xf500000f2100, 0x7200000e100000, 0xe530000f430000f4, 0xe420000e400, 0xe610000e21000, 0x104000050500001, 0x50000f510000751, 0x1000000f6000, 0xe6400005010000, 0x5060000f650000f1, 0x76300001010, 0xf610000102000, 0x4010000f640000e, 0x300000e320000f20, 0x405000000000, 0x66000006650000, 0x26500004030000e5, 0x200005040000e510, 0x5000000f31000, 0xe200000f5300007, 0x5300006210000e31, 0xe410000e6200, 0xf520000f410000, 0xf620000f630000e4, 0x30000f3200005020, 0xe500000e63000, 0x65000001030000f, 0x5400007540000106], fw [0x4000000, 0xf300000e54000040, 0x400005030000f420, 0x4060000761000, 0xe600000e650000a, 0x6500004020000764]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 4 => PTl4.getD b 0
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | 7 => PTl7.getD b 0
  | 8 => PTl8.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 3900 (Sgen 3900 9 xsT PT) NN (idxGen NB HB HT) id poolT s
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
theorem h_5_72_12 : span (Z 5) 12 72 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_84_12 : span (Z 5) 12 84 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_96_3 : span (Z 5) 3 96 = true := by decide +kernel
theorem j_5_0_24 : span (Z 5) 24 0 = true := @span_join (Z 5) 12 0 12 h_5_0_12 h_5_12_12
theorem j_5_24_24 : span (Z 5) 24 24 = true := @span_join (Z 5) 12 24 12 h_5_24_12 h_5_36_12
theorem j_5_48_24 : span (Z 5) 24 48 = true := @span_join (Z 5) 12 48 12 h_5_48_12 h_5_60_12
theorem j_5_72_24 : span (Z 5) 24 72 = true := @span_join (Z 5) 12 72 12 h_5_72_12 h_5_84_12
theorem j_5_0_48 : span (Z 5) 48 0 = true := @span_join (Z 5) 24 0 24 j_5_0_24 j_5_24_24
theorem j_5_48_48 : span (Z 5) 48 48 = true := @span_join (Z 5) 24 48 24 j_5_48_24 j_5_72_24
theorem j_5_0_96 : span (Z 5) 96 0 = true := @span_join (Z 5) 48 0 48 j_5_0_48 j_5_48_48
theorem j_5_0_99 : span (Z 5) 99 0 = true := @span_join (Z 5) 96 0 3 j_5_0_96 h_5_96_3
theorem z_5 : span (Z 5) 99 0 = true := j_5_0_99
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
theorem h_6_336_1 : span (Z 6) 1 336 = true := by decide +kernel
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
theorem j_6_0_48 : span (Z 6) 48 0 = true := @span_join (Z 6) 24 0 24 j_6_0_24 j_6_24_24
theorem j_6_48_48 : span (Z 6) 48 48 = true := @span_join (Z 6) 24 48 24 j_6_48_24 j_6_72_24
theorem j_6_96_48 : span (Z 6) 48 96 = true := @span_join (Z 6) 24 96 24 j_6_96_24 j_6_120_24
theorem j_6_144_48 : span (Z 6) 48 144 = true := @span_join (Z 6) 24 144 24 j_6_144_24 j_6_168_24
theorem j_6_192_48 : span (Z 6) 48 192 = true := @span_join (Z 6) 24 192 24 j_6_192_24 j_6_216_24
theorem j_6_240_48 : span (Z 6) 48 240 = true := @span_join (Z 6) 24 240 24 j_6_240_24 j_6_264_24
theorem j_6_288_48 : span (Z 6) 48 288 = true := @span_join (Z 6) 24 288 24 j_6_288_24 j_6_312_24
theorem j_6_0_96 : span (Z 6) 96 0 = true := @span_join (Z 6) 48 0 48 j_6_0_48 j_6_48_48
theorem j_6_96_96 : span (Z 6) 96 96 = true := @span_join (Z 6) 48 96 48 j_6_96_48 j_6_144_48
theorem j_6_192_96 : span (Z 6) 96 192 = true := @span_join (Z 6) 48 192 48 j_6_192_48 j_6_240_48
theorem j_6_288_49 : span (Z 6) 49 288 = true := @span_join (Z 6) 48 288 1 j_6_288_48 h_6_336_1
theorem j_6_0_192 : span (Z 6) 192 0 = true := @span_join (Z 6) 96 0 96 j_6_0_96 j_6_96_96
theorem j_6_192_145 : span (Z 6) 145 192 = true := @span_join (Z 6) 96 192 49 j_6_192_96 j_6_288_49
theorem j_6_0_337 : span (Z 6) 337 0 = true := @span_join (Z 6) 192 0 145 j_6_0_192 j_6_192_145
theorem z_6 : span (Z 6) 337 0 = true := j_6_0_337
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
theorem h_7_396_7 : span (Z 7) 7 396 = true := by decide +kernel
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
theorem j_7_384_19 : span (Z 7) 19 384 = true := @span_join (Z 7) 12 384 7 h_7_384_12 h_7_396_7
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
theorem j_7_0_403 : span (Z 7) 403 0 = true := @span_join (Z 7) 384 0 19 j_7_0_384 j_7_384_19
theorem z_7 : span (Z 7) 403 0 = true := j_7_0_403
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
theorem h_8_72_5 : span (Z 8) 5 72 = true := by decide +kernel
theorem j_8_0_24 : span (Z 8) 24 0 = true := @span_join (Z 8) 12 0 12 h_8_0_12 h_8_12_12
theorem j_8_24_24 : span (Z 8) 24 24 = true := @span_join (Z 8) 12 24 12 h_8_24_12 h_8_36_12
theorem j_8_48_24 : span (Z 8) 24 48 = true := @span_join (Z 8) 12 48 12 h_8_48_12 h_8_60_12
theorem j_8_0_48 : span (Z 8) 48 0 = true := @span_join (Z 8) 24 0 24 j_8_0_24 j_8_24_24
theorem j_8_48_29 : span (Z 8) 29 48 = true := @span_join (Z 8) 24 48 5 j_8_48_24 h_8_72_5
theorem j_8_0_77 : span (Z 8) 77 0 = true := @span_join (Z 8) 48 0 29 j_8_0_48 j_8_48_29
theorem z_8 : span (Z 8) 77 0 = true := j_8_0_77
set_option maxRecDepth 1000000 in
theorem h_9_0_1 : span (Z 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z 9) 1 0 = true := h_9_0_1

set_option maxRecDepth 1000000 in
theorem lower : ∀ t : ℕ, HasCircuitSize 7 fT t → 10 ≤ t := by
  refine prove_base 7 3900 9 fT rowsT xsT poolT NN NB HB HT PT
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

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [15]⟩], 16⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_94557__k10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_94557__k10 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22706341762052623498866603901354054967 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22706341762052623498866603901354054967 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_94557__k10.upper, PEqualNP.Outside.V_meta_94557__k10.lower⟩
