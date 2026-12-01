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
namespace PEqualNP.Outside.V_meta_94245__k10
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0x111013305150537) 64) 0x1111113315151537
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
def rowsT : List ℕ := [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120, 0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 33, 36, 37, 40, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 80, 82, 84, 88, 90, 96, 97, 100, 101, 104, 112, 116, 120]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0xa012028, 0x120a0120280120a, 0x120280120a01202, 0x80120a0120280120, 0xa0120280120a0120, 0x280120a012028012, 0xa0120280120a012, 0x280120a01202801, 0x20a0120280120a01, 0x20280120a0120280, 0x120a0120280120a0, 0x120280120a012028, 0x120a0120280120a, 0x120280120a01202, 0x80120a0120280120, 0xa0120280120a0120, 0x280120a012028012, 0xa0120280120a012, 0x280120a01202801, 0x20a0120280120a01, 0x20280120a0120280, 0x120a0120280120a0, 0x120280120a012028, 0x120a0120280120a, 0x120280120a01202, 0x80120a0120280120, 0xa0120280120a0120, 0x280120a012028012, 0xa0120280120a012, 0x280120a01202801, 0x20a0120280120a01, 0x20280120a0120280, 0x120a0120280120a0, 0x120280120a012028, 0x120a0120280120a, 0x120280120a01202, 0x80120a0120280120, 0xa0120280120a0120, 0x280120a012028012, 0xa0120280120a012, 0x280120a01202801, 0x20a0120280120a01, 0x20280120a0120280, 0x120a0120280120a0, 0x120280120a012028, 0x120a0120280120a, 0x120280120a01202, 0x80120a0120280120, 0xa0120280120a0120, 0x280120a012028012, 0xa0120280120a012, 0x280120a01202801, 0x20a0120280120a01, 0x20280120a0120280, 0x120a0120280120a0, 0x120280120a012028, 0x120a0120280120a, 0x120280120a01202, 0x8012fffffffffff0, 0xffffff, 0xfffff00000000000, 0xfffffffffff00000, 0xffffffffff, 0xffffffffffff0000, 0xfffffffff, 0xfffffffffffff000, 0xffffffff, 0xffffffffffffff00, 0xfffffff, 0xffff00000000000f, 0xffffffffff000000, 0xfffffffffff, 0xfffffffffff00000, 0xffffffffff, 0xf00000000000ffff, 0xfffffff000000000, 0xfffffffffff000, 0xffffffff, 0xffffffffffffffff, 0xfffffffff0000000, 0xffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffff, 0xffffff0000000000, 0xfffffffffffffff, 0xffffffffffffffff, 0xff00000000000fff, 0xffffffffffffffff, 0xfff00000000000ff, 0xffffffffffffffff, 0xffff00000000000f, 0xffffffffffffffff, 0xfffff00000000000, 0xffffffffffffffff, 0xffffff0000000000, 0xfffffffffffffff, 0xfffffff000000000, 0xffffffffffffff, 0xffffffff00000000, 0xfffffffffffff, 0xfffffffff0000000, 0xfffffffffff0, 0xffffff, 0xfffff00000000000, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffff0000, 0xfffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfff00000000000ff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff000000, 0xfffffffffff], fw [0x944001, 0x2440094400124400, 0x9440012440094400, 0x1244009440012440, 0x944001244009440, 0x124400944001244, 0x94400124400944, 0x12440094400124, 0x4009440012440094, 0x4001244009440012, 0x4400944001244009, 0x4400124400944001, 0x2440094400124400, 0x9440012440094400, 0x1244009440012440, 0x944001244009440, 0x124400944001244, 0x94400124400944, 0x12440094400124, 0x4009440012440094, 0x4001244009440012, 0x4400944001244009, 0x4400124400944001, 0x2440094400124400, 0x9440012440094400, 0x1244009440012440, 0x944001244009440, 0x124400944001244, 0x94400124400944, 0x12440094400124, 0x4009440012440094, 0x4001244009440012, 0x4400944001244009, 0x4400124400944001, 0x2440094400124400, 0x9440012440094400, 0x1244009440012440, 0x944001244009440, 0x124400944001244, 0x94400124400944, 0x12440094400124, 0x4009440012440094, 0x4001244009440012, 0x4400944001244009, 0x4400124400944001, 0x2440094400124400, 0x9440012440094400, 0x1244009440012440, 0x944001244009440, 0x124400944001244, 0x94400124400944, 0x12440094400124, 0x4009440012440094, 0x4001244009440012, 0x4400944001244009, 0x4400124400944001, 0x2440094400124400, 0x9440012440094400, 0x1244ffffffffffff, 0xffffffffff000000, 0x0, 0xffffffffffffffff, 0xffffff0000000000, 0xfffffffffffffff, 0xfffffff000000000, 0xffffffffffffff, 0xffffffff00000000, 0xfffffffffffff, 0xfffffffff0000000, 0xf, 0xffffffffffffffff, 0xfffff00000000000, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff00000000000000, 0xffffffff, 0xfff00000000000ff, 0xffffffffffffffff, 0xffff00000000000f, 0xffffffffff000000, 0xfffffffffff, 0xfffffffffff00000, 0x0, 0xfffffffffff0000, 0xfffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffff00, 0xfffffff, 0xfffffffffffffff0, 0xffffff, 0xffffffffffffffff, 0xfffff, 0xffffffffffffffff, 0xf00000000000ffff, 0xffffffffffffffff, 0xff00000000000fff, 0xffffffffffffffff, 0xfff00000000000ff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffff, 0xffffff0000000000, 0xfffffffffffffff, 0xfffffff000000000, 0xfffffffffff000, 0xffffffff, 0xffffffffffffff00, 0xfffffff, 0xffff00000000000f, 0xffffffffffffffff, 0xffffffffffffffff], fw [0x4c218ab2, 0x4984c218ab24984c, 0x218ab24984c218ab, 0x24984c218ab24984, 0xc218ab24984c218a, 0xb24984c218ab2498, 0x4c218ab24984c218, 0xab24984c218ab249, 0x84c218ab24984c21, 0x8ab24984c218ab24, 0x984c218ab24984c2, 0x18ab24984c218ab2, 0x4984c218ab24984c, 0x218ab24984c218ab, 0x24984c218ab24984, 0xc218ab24984c218a, 0xb24984c218ab2498, 0x4c218ab24984c218, 0xab24984c218ab249, 0x84c218ab24984c21, 0x8ab24984c218ab24, 0x984c218ab24984c2, 0x18ab24984c218ab2, 0x4984c218ab24984c, 0x218ab24984c218ab, 0x24984c218ab24984, 0xc218ab24984c218a, 0xb24984c218ab2498, 0x4c218ab24984c218, 0xab24984c218ab249, 0x84c218ab24984c21, 0x8ab24984c218ab24, 0x984c218ab24984c2, 0x18ab24984c218ab2, 0x4984c218ab24984c, 0x218ab24984c218ab, 0x24984c218ab24984, 0xc218ab24984c218a, 0xb24984c218ab2498, 0x4c218ab24984c218, 0xab24984c218ab249, 0x84c218ab24984c21, 0x8ab24984c218ab24, 0x984c218ab24984c2, 0x18ab24984c218ab2, 0x4984c218ab24984c, 0x218ab24984c218ab, 0x24984c218ab24984, 0xc218ab24984c218a, 0xb24984c218ab2498, 0x4c218ab24984c218, 0xab24984c218ab249, 0x84c218ab24984c21, 0x8ab24984c218ab24, 0x984c218ab24984c2, 0x18ab24984c218ab2, 0x4984c218ab24984c, 0x218ab24984c218ab, 0x2498ffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0x0, 0x0, 0xfffffffffffffff, 0xffffffffffffffff, 0xff00000000000000, 0x0, 0xfffffffffffff, 0xffffffffffffffff, 0xfffffffffffffff0, 0x0, 0x0, 0xffffffffffffffff, 0xffffff0000000000, 0xffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffff00000000, 0xff, 0xffffffffffffffff, 0xfffffffffffffff0, 0x0, 0xfffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xf000000000000000, 0xfffffffff, 0xfffffffffffff000, 0xffffffff, 0xffffffffffffffff, 0xfffffffff0000000, 0x0, 0xffffff, 0xffffffffffffffff, 0xfffffffffff00000, 0x0, 0xffff, 0xffffffffffffffff, 0xfffffffffffff000, 0x0, 0xff, 0xffffffffffffffff, 0xffff000000000000, 0xffffff, 0xffffffffffffffff, 0xfffffffffff00000, 0x0, 0xfffffffffffffff, 0xffffffffffffffff, 0xff00000000000000, 0xffffffff, 0xffffffffffffffff, 0xfffffffff0000000, 0xf, 0xffffffffffffffff, 0xfffff00000000000], fw [0x90c60cc3, 0x8e090c60cc38e090, 0xc60cc38e090c60cc, 0x38e090c60cc38e09, 0xc60cc38e090c60c, 0xc38e090c60cc38e0, 0x90c60cc38e090c60, 0xcc38e090c60cc38e, 0x90c60cc38e090c6, 0xcc38e090c60cc38, 0xe090c60cc38e090c, 0x60cc38e090c60cc3, 0x8e090c60cc38e090, 0xc60cc38e090c60cc, 0x38e090c60cc38e09, 0xc60cc38e090c60c, 0xc38e090c60cc38e0, 0x90c60cc38e090c60, 0xcc38e090c60cc38e, 0x90c60cc38e090c6, 0xcc38e090c60cc38, 0xe090c60cc38e090c, 0x60cc38e090c60cc3, 0x8e090c60cc38e090, 0xc60cc38e090c60cc, 0x38e090c60cc38e09, 0xc60cc38e090c60c, 0xc38e090c60cc38e0, 0x90c60cc38e090c60, 0xcc38e090c60cc38e, 0x90c60cc38e090c6, 0xcc38e090c60cc38, 0xe090c60cc38e090c, 0x60cc38e090c60cc3, 0x8e090c60cc38e090, 0xc60cc38e090c60cc, 0x38e090c60cc38e09, 0xc60cc38e090c60c, 0xc38e090c60cc38e0, 0x90c60cc38e090c60, 0xcc38e090c60cc38e, 0x90c60cc38e090c6, 0xcc38e090c60cc38, 0xe090c60cc38e090c, 0x60cc38e090c60cc3, 0x8e090c60cc38e090, 0xc60cc38e090c60cc, 0x38e090c60cc38e09, 0xc60cc38e090c60c, 0xc38e090c60cc38e0, 0x90c60cc38e090c60, 0xcc38e090c60cc38e, 0x90c60cc38e090c6, 0xcc38e090c60cc38, 0xe090c60cc38e090c, 0x60cc38e090c60cc3, 0x8e090c60cc38e090, 0xc60cc38e090c60cc, 0x38e0ffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xf000000000000000, 0x0, 0x0, 0x0, 0xfffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0x0, 0x0, 0xffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffff00, 0x0, 0x0, 0x0, 0xfffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffff000000000, 0x0, 0xffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff000000, 0x0, 0x0, 0x0, 0xffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffff00, 0x0, 0x0, 0xffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xf000000000000000, 0x0, 0x0, 0xffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffffff0, 0x0, 0x0], fw [0xe0f80f03, 0xf00e0f80f03f00e0, 0xf80f03f00e0f80f0, 0x3f00e0f80f03f00e, 0xf80f03f00e0f80f, 0x3f00e0f80f03f00, 0xe0f80f03f00e0f80, 0xf03f00e0f80f03f0, 0xe0f80f03f00e0f8, 0xf03f00e0f80f03f, 0xe0f80f03f00e0f, 0x80f03f00e0f80f03, 0xf00e0f80f03f00e0, 0xf80f03f00e0f80f0, 0x3f00e0f80f03f00e, 0xf80f03f00e0f80f, 0x3f00e0f80f03f00, 0xe0f80f03f00e0f80, 0xf03f00e0f80f03f0, 0xe0f80f03f00e0f8, 0xf03f00e0f80f03f, 0xe0f80f03f00e0f, 0x80f03f00e0f80f03, 0xf00e0f80f03f00e0, 0xf80f03f00e0f80f0, 0x3f00e0f80f03f00e, 0xf80f03f00e0f80f, 0x3f00e0f80f03f00, 0xe0f80f03f00e0f80, 0xf03f00e0f80f03f0, 0xe0f80f03f00e0f8, 0xf03f00e0f80f03f, 0xe0f80f03f00e0f, 0x80f03f00e0f80f03, 0xf00e0f80f03f00e0, 0xf80f03f00e0f80f0, 0x3f00e0f80f03f00e, 0xf80f03f00e0f80f, 0x3f00e0f80f03f00, 0xe0f80f03f00e0f80, 0xf03f00e0f80f03f0, 0xe0f80f03f00e0f8, 0xf03f00e0f80f03f, 0xe0f80f03f00e0f, 0x80f03f00e0f80f03, 0xf00e0f80f03f00e0, 0xf80f03f00e0f80f0, 0x3f00e0f80f03f00e, 0xf80f03f00e0f80f, 0x3f00e0f80f03f00, 0xe0f80f03f00e0f80, 0xf03f00e0f80f03f0, 0xe0f80f03f00e0f8, 0xf03f00e0f80f03f, 0xe0f80f03f00e0f, 0x80f03f00e0f80f03, 0xf00e0f80f03f00e0, 0xf80f03f00e0f80f0, 0x3f00ffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfff0000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffff00000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffff0000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffff00000000, 0x0, 0x0, 0x0, 0x0, 0x0], fw [0xff000ffc, 0xff000ffc000ff, 0xffc000ff000ff, 0xc000ff000ffc000f, 0xf000ffc000ff000f, 0xfc000ff000ffc000, 0xff000ffc000ff000, 0xffc000ff000ffc00, 0xff000ffc000ff00, 0xffc000ff000ffc0, 0xff000ffc000ff0, 0xffc000ff000ffc, 0xff000ffc000ff, 0xffc000ff000ff, 0xc000ff000ffc000f, 0xf000ffc000ff000f, 0xfc000ff000ffc000, 0xff000ffc000ff000, 0xffc000ff000ffc00, 0xff000ffc000ff00, 0xffc000ff000ffc0, 0xff000ffc000ff0, 0xffc000ff000ffc, 0xff000ffc000ff, 0xffc000ff000ff, 0xc000ff000ffc000f, 0xf000ffc000ff000f, 0xfc000ff000ffc000, 0xff000ffc000ff000, 0xffc000ff000ffc00, 0xff000ffc000ff00, 0xffc000ff000ffc0, 0xff000ffc000ff0, 0xffc000ff000ffc, 0xff000ffc000ff, 0xffc000ff000ff, 0xc000ff000ffc000f, 0xf000ffc000ff000f, 0xfc000ff000ffc000, 0xff000ffc000ff000, 0xffc000ff000ffc00, 0xff000ffc000ff00, 0xffc000ff000ffc0, 0xff000ffc000ff0, 0xffc000ff000ffc, 0xff000ffc000ff, 0xffc000ff000ff, 0xc000ff000ffc000f, 0xf000ffc000ff000f, 0xfc000ff000ffc000, 0xff000ffc000ff000, 0xffc000ff000ffc00, 0xff000ffc000ff00, 0xffc000ff000ffc0, 0xff000ffc000ff0, 0xffc000ff000ffc, 0xff000ffc000ff, 0xffc000ff000ff, 0xc000ffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffff0000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0], fw [0xfffff000, 0xfffff000000ff, 0xfff000000fffff00, 0xfffff000000f, 0xffff000000fffff0, 0xfffff000000, 0xfffff000000fffff, 0xfffff00000, 0xfffff000000ffff, 0xf000000fffff0000, 0xfffff000000fff, 0xff000000fffff000, 0xfffff000000ff, 0xfff000000fffff00, 0xfffff000000f, 0xffff000000fffff0, 0xfffff000000, 0xfffff000000fffff, 0xfffff00000, 0xfffff000000ffff, 0xf000000fffff0000, 0xfffff000000fff, 0xff000000fffff000, 0xfffff000000ff, 0xfff000000fffff00, 0xfffff000000f, 0xffff000000fffff0, 0xfffff000000, 0xfffff000000fffff, 0xfffff00000, 0xfffff000000ffff, 0xf000000fffff0000, 0xfffff000000fff, 0xff000000fffff000, 0xfffff000000ff, 0xfff000000fffff00, 0xfffff000000f, 0xffff000000fffff0, 0xfffff000000, 0xfffff000000fffff, 0xfffff00000, 0xfffff000000ffff, 0xf000000fffff0000, 0xfffff000000fff, 0xff000000fffff000, 0xfffff000000ff, 0xfff000000fffff00, 0xfffff000000f, 0xffff000000fffff0, 0xfffff000000, 0xfffff000000fffff, 0xfffff00000, 0xfffff000000ffff, 0xf000000fffff0000, 0xfffff000000fff, 0xff000000fffff000, 0xfffff000000ff, 0xfff000000fffff00, 0xffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffff00000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]]
def NN : ℕ → ℕ
  | 4 => 20
  | 5 => 61
  | 6 => 208
  | 7 => 351
  | 8 => 76
  | 9 => 1
  | _ => 0
def HTl4 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfbe2640ae1ce4e66, 0xe0578faed79e0702, 0xba6201e4ad457b08, 0x9bf6a5cb981167af, 0x853288c3800592ea, 0x7654676075ca90d2, 0x70808c5e4aaa1c6d, 0x41d7f8f03f08b643, 0x285982382455721f, 0x1d56bfd1149810d2]]
def HTl5 : List ℕ := [fw [0xffffffffffffffff, 0xfffffffffcfb5777, 0xf8da8be1edae059c, 0xeb12f98dea454139, 0xea0d4a2fe97c965c, 0xe93c9a82e52f7f52, 0xe4a3c08fdae63845, 0xda2cbcebd91f4f08, 0xd79abed8cdb89e28, 0xca289609c83d9f08, 0xc4a1fdf0a75f919a, 0xa1d6508ca1b587f9, 0x9d2d8ccd9ca95ab3, 0x9aab254899983d18, 0x959114258d245427, 0x84c2fda080619fd3, 0x7d5289a87a92b63c, 0x7a08aa3174d6402b, 0x6bb8306365b85c52, 0x64480dfe635f742b, 0x624b1c1059fd26b5, 0x59c52fab59347bd8, 0x58e9f21957103dcf, 0x54ea187954e764ce, 0x49b5cbc644f7304e, 0x398db6fe313bd89b, 0x2d56897d29e057a1, 0x29d055b1295566d8, 0x27653191219e40fc, 0x1c278b4f18bf400c, 0x11e507900e76b516, 0xdc02e6f0c908bd8]]
def HTl6 : List ℕ := [fw [0x4edb5d6a4e945428, 0x4d1c8b724a5440d4, 0x49fa51464754c51c, 0x46741d7a45f4fee4, 0x438bc755407e4937, 0x3d379cf23c8cec52, 0x3912869837949850, 0x32d5518532cd72fe, 0x329d5a7b3282e63e, 0x320ca6a830668730, 0x2f2436972ef6a944, 0x2dcc2ebe2c81678f, 0x29364bbc28ec06fa, 0x283eb47327996f1d, 0x271d4c6f23b84319, 0x2325ad97201a555a, 0x1fe25e501fcec434, 0x1fc3aa2d1f51aa7d, 0x1e95b7831df9f4ab, 0x1ccbfdc01bc993c5, 0x194b7f741932d42d, 0x18e0beee185dd4cd, 0x17caef651755ae93, 0x16d323d414efcf5a, 0x14cdf6601440a6ff, 0x114cfdc61070ceaf, 0xf14ee8c0ef0ef54, 0xe9bff260e8b7d7b, 0xe3f0e5b0e12d0c5, 0x5ea44c202504820, 0x1cd2d6d0147885d, 0x89f7b4000f1ad0], fw [0x9d7a28c097b40457, 0x97ab70e0977379d6, 0x96ff218d96e2c603, 0x91af449d91673f2d, 0x90e61d7c90d21238, 0x8ed9be918d289871, 0x8c3a186c8abf2c95, 0x8a94aee7893f545e, 0x8898a46587b61889, 0x876a84d587368a32, 0x82c4a9ff82a8c1ea, 0x82574a3d8104e33d, 0x8091bad78028b426, 0x7eeee3d97ea274b9, 0x7e53e49d7d40b001, 0x7cdc22e77b4fd12e, 0x786f247577e31844, 0x77ab213a778360ef, 0x771a6d67723dbd2d, 0x6e6cc0b76da618b3, 0x6c15acdd6b324e42, 0x69b9186766dabb23, 0x65eb630d64698ce0, 0x62dfc7a8619af817, 0x614f505361140099, 0x60740fca605fbfc3, 0x6027c8b95f9714e6, 0x5e3952ef5d882294, 0x5d0342e85cd5cbb8, 0x5bf99ca1579500d0, 0x53f5c7d253a16564, 0x513eb63250973091], fw [0xef47feceec94085e, 0xea5c65f1e950f092, 0xe918f988e88845b5, 0xe876570de5c38103, 0xe5301ea0e4e166d1, 0xe43b2eabe2f8b0fa, 0xe287ef7fe0c3816c, 0xdfc05c0fdf60dae8, 0xdf09d568dda41e38, 0xdd5dfe2adc52166b, 0xdbae4d57dac423df, 0xd970fdded79cdfa0, 0xd297ad1fce472097, 0xcda5047bcd3b7496, 0xccd506d6cc4a160d, 0xcba27605cb0496fe, 0xcaa900f5c7de0efe, 0xc7a9e319c7a617f4, 0xc7156421c632a2bc, 0xc4f90513c4e9a756, 0xc44010c2c20c0dc5, 0xc0e3cd2ebe9342e1, 0xbdc4fa5bbd6f9034, 0xbcf442f3bb1a69ea, 0xba84395eb9d15496, 0xb804e452b7b82b7a, 0xb6c7c5f5b6c77a29, 0xb4f600a7aeee441a, 0xade51e64acf052b0, 0xa861a997a7e8f6ac, 0xa71b3e589f25a955, 0x9ed397ff9e8728df], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfebd1603feb4db3b, 0xf9c4b5a0f98cbe96, 0xf98b4616f916f16b, 0xf6580dccf5aaa896, 0xf5a67e7cf445ac04, 0xf2a40c4af168499b, 0xf154c561f11cce57, 0xf09e3ebaf08c1a84]]
def HTl7 : List ℕ := [fw [0x25fc7e7c249ca616, 0x2429343323c464bf, 0x2313d3f022cdbfa1, 0x21c275ff219723f3, 0x20cc722d204d1d7f, 0x202cefec1ff04316, 0x1fcec4341f0bab0a, 0x1e9c752a1e70f536, 0x1e1b738d1d4a0ce9, 0x1d35bce21d16f288, 0x1ccf2c681cb2e299, 0x1c9ab6cf1b547480, 0x1a9616bd1a8f7418, 0x19f8a154185c81ee, 0x17ec6e47178052d7, 0x177a82dc16faca37, 0x1687b26515ab834e, 0x1565172214ee1689, 0x14a1a76912f0d056, 0x124f19be124e7064, 0x120201441070ceaf, 0x1058ad1f1045f74f, 0xf7c7e080e491d57, 0xe344fa70da7ae7f, 0xd71f3c10d19a017, 0xc16c43b0b619ccb, 0xadec3600a79f9f2, 0xa0c89cb08fc6e70, 0x75622e807279ee7, 0x6c67d2f06a08e7f, 0x5c45f68041719fc, 0x2aa1af70099bb7e], fw [0x572c0f6d5709dc9d, 0x56c710a955eae192, 0x55e5119755851a35, 0x548a017654816dff, 0x541612095362360a, 0x50e610425053456f, 0x4f68dc7c4eb5d30a, 0x4e2abada4de70cc3, 0x4dbc1a9b4db75e2a, 0x4c39c7a64bf02d05, 0x4bed58864b17b805, 0x4744eb87472211e2, 0x46ae2a4d4645e2cb, 0x4551d8cb44711342, 0x442eee2342ef8560, 0x4122bba84078956d, 0x404fdf3b3fb76dbc, 0x3e420dfc3c411cb5, 0x3b8a960e386d5b8e, 0x36e43f0536b47e79, 0x36ac47fb36a8e4d3, 0x367d6b3435e527a2, 0x3545219434b91563, 0x3489ef5c33f9765c, 0x32688a0032494535, 0x311b5cc630e12af4, 0x306e4e02305cb5f9, 0x2defdba92d2e7573, 0x2d2da3d02ce1f8b3, 0x2c742b2f2c716f0a, 0x2c24ffea2a42528e, 0x28e5d655265383fc], fw [0x893f545e8917c319, 0x87d6160b87c66eea, 0x87677c4b86c284d2, 0x868b4d3485887158, 0x85030f4784f593fa, 0x84c7d62684b67dab, 0x84b40c1d84b07186, 0x83eba70f828f2ad6, 0x817d5b818084f1ba, 0x8028b4267df3181c, 0x7c6c65c47c1ff6a4, 0x7be7d2407ac04850, 0x7a98976b7a3b367d, 0x79ca401279178428, 0x74cf59c574b59cdb, 0x7497ef527438c899, 0x725f3c0f721bc290, 0x70c89c8f6cc2bdfd, 0x6cb1c80c6c7b1fb6, 0x6acb7ae76a40c57b, 0x6a17edc169ef4bd0, 0x69d134ef68c4c7c0, 0x68aa8df9683bd128, 0x661b6f13655e3dd3, 0x653ab6ab6537a6b6, 0x61fae53361eb7701, 0x6170cf35603a9dba, 0x5e5ad1d15c9a9e18, 0x5bf99ca15bf40567, 0x5a74f0ac5a72dde1, 0x59dd0e0d5937662a, 0x5915bfb55900def6], fw [0xb69ab2bfb5d32982, 0xb550dd28b535ad65, 0xb3c2382db2b13703, 0xaed3e200ae97519f, 0xae530c66ae2ac280, 0xae069d46adacce62, 0xad743bd9ac55f2f7, 0xac1dfbedac1b0ae2, 0xab6fd7efaa6dd49b, 0xa89662b6a859da8b, 0xa6db705da67e95f4, 0xa672dc1ea62dc6f4, 0xa626edb1a5e31c27, 0xa596ad07a459e052, 0xa40e4c9ea3c1dd7e, 0xa13184509efb1206, 0x9eead4cc9e5fa54c, 0x9e0ea5b59e097f11, 0x9e08ab2f9ddf4758, 0x9d92d8389d371731, 0x9d1ec9139c6ecf11, 0x9c61020a9c39d62c, 0x9c0ba0a59b64009d, 0x98c1941198b4dbc4, 0x97e19660976b6db1, 0x966de2c1960ad0e6, 0x946047ee942728b8, 0x93dab998922d742c, 0x9187b3588fddc191, 0x8efb3d738e185ad4, 0x8cf3b5638c5b974e, 0x8c52b2468a0f135d], fw [0xeaea483fe996898f, 0xe8dcdbbae763a846, 0xe74cc8bee71c5407, 0xe7173926e662cbad, 0xe4b96926e44daae2, 0xe3b14562e2dd495a, 0xe1d3a807df8f31d4, 0xdeac63c8dea119be, 0xde4d080edcf05274, 0xdcd7943fdc793470, 0xdc547b3ddc4da900, 0xdbfc4874dba1a5ec, 0xda87560eda3149f2, 0xd9cfd338d8fa462d, 0xd89f90dfd6a88ef9, 0xd4a8ac1bd45c3cfb, 0xd3e48afed20fbb75, 0xcececdfdce82551f, 0xcd253540ccf07059, 0xccd435a9cbe0b62f, 0xcb6147dfcb405062, 0xca77a585c9818f6c, 0xc9246b1bc646ee90, 0xc5cacd11c56c332e, 0xc4f5dbefc35b7bc4, 0xc32ab556c25635ca, 0xc228978fc01460a5, 0xbec6716ebeb32d68, 0xbdd6fe51bd7042a9, 0xbc402ea9bc022ec8, 0xbac2f344ba3888a7, 0xb8bbb216b84b60f8], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff578a70, 0xfe209cadfe10fddc, 0xfdd858ecfdc08a94, 0xfc418d0cfa26d7d3, 0xf8521520f805a600, 0xf7ee6ab4f6798cae, 0xf66a547bf51a7ff6, 0xf4da4101f4993cc9, 0xf38bdfc6f2f6a16c, 0xf2b15a9af154c561, 0xf11cce57f0e7fddc, 0xf08c1a84f07d9eae, 0xefab4e9feee5cb86, 0xee099c6fec9c8e45, 0xec962737ec95513b, 0xec34cce6ebed3d61]]
def HTl8 : List ℕ := [fw [0xdac4cf9ad3e48afe, 0xd2818068c17586fb, 0xbdd6fe51baabd2d7, 0xae2ac280a66817df, 0xa5e31c27a596ad07, 0x9e0ea5b5995f03b5, 0x94c1b54b926fb234, 0x8dfc9919868b4d34, 0x83eba70f7e1dda04, 0x7b259cfe792b46b8, 0x75a4a6bf756692a7, 0x712771e96dcf0750, 0x69ef4bd065d5b666, 0x63aa22406097da9d, 0x5fe2f2cf5debfb8d, 0x5dd732105d0fcc76, 0x5900def6560ac1b2, 0x55eae19250fb4c80, 0x4fb490554d1215cb, 0x488c2d81488b5c41, 0x4645e2cb43dad6d1, 0x4234be773fff5745, 0x3ebfc84f2d4af6c3, 0x2accda88243bdd6c, 0x1ff043161f5266b1, 0x1bfb523e197404a2, 0x185c81ee178052d7, 0x15ab834e10ec0f28, 0xf7c7e080dbc0d61, 0xcaa42820c7ef3de, 0x5c45f68046df004, 0x350096d00feb352], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfc32f99df5be090f, 0xf54358a8f3ba3c1f, 0xf2393e57f16bddd3, 0xef970e4aee099c6f, 0xeb7295c6e8364115, 0xdfafea64deac63c8]]
def NB : ℕ → ℕ
  | 4 => 1
  | 5 => 1
  | 6 => 4
  | 7 => 6
  | 8 => 2
  | _ => 0
def HB : ℕ → ℕ
  | 4 => 0x149810d2
  | 5 => 0xc908bd8
  | 6 => fw [0xf08c1a849e8728df, 0x50973091000f1ad0]
  | 7 => fw [0xebed3d61b84b60f8, 0x8a0f135d5900def6, 0x265383fc0099bb7e]
  | 8 => 0xdeac63c800feb352
  | _ => 0
def HT (s b : ℕ) : ℕ :=
  match s with
  | 4 => HTl4.getD b 0
  | 5 => HTl5.getD b 0
  | 6 => HTl6.getD b 0
  | 7 => HTl7.getD b 0
  | 8 => HTl8.getD b 0
  | _ => 0
def PTl4 : List ℕ := [fw [0xd30100083, 0x10000e3420008330, 0xf330001233100, 0x1b24200073400029, 0x3320009342000533, 0x20004331000b3420, 0xf3200012321000, 0x5342000733000032, 0x1300203310009332]]
def PTl5 : List ℕ := [fw [0x503410006, 0x3300092252007734, 0x2000925200a82030, 0x3d320000e203008, 0x3303000234200052, 0x30035330003d330, 0x93204005c35200, 0x8c21300123130043, 0x340003c331000233, 0x2120200033410, 0x393420036331000, 0x73510054213003b3, 0x5100133200035352, 0x4351003c25200, 0x272030013341003c, 0x3410041340000634, 0x36341002d2520, 0x11351003a204005, 0x9330006225200063, 0x2100433300011303, 0x6b241000335200, 0x2321400393320003, 0x3310026330003935, 0x10012203004d2520, 0x382520036252001, 0x3330002333000302, 0x5200952310032213]]
def PTl6 : List ℕ := [fw [0x16102000120400, 0x1664000d33300030, 0x33000ad75200ca30, 0x3003b351004d2040, 0x3b330002e24000a, 0xd751003d36100072, 0x62007f2630002203, 0x35205008710400, 0x69342003d3510081, 0x3400063331003833, 0x12422000167500, 0x8d2510033101006, 0xc26200b726100b63, 0x4000877510064262, 0xf203003300000, 0xad6500051321014b, 0x7500033753006126, 0x2005a351001b3130, 0x7a2040016101008, 0x7752003364100503, 0x5100ad6530014331, 0x15a320004134100, 0x1533100133200039, 0x215003d331001034, 0x200da31200ad7310, 0x336520026351008, 0x7731003035200e42, 0x400c6341002a351], fw [0x69352007936100, 0x7836300b72040016, 0x10300f0332008b26, 0x1012d202006f3620, 0x973310033742001, 0xd202003310500513, 0x310088340004f202, 0x2334100bf70300, 0x7f26100d6342014b, 0x70200f420300bf10, 0x1535100742610, 0x1334000ca342003, 0x83310010352003b3, 0x4100161040016100, 0x53362005236100, 0x8f204006926100c1, 0x331003375100ad64, 0x20097351011c3300, 0xbd352009433100c, 0x826100b034200113, 0x3100167410030361, 0x1d203000b34100, 0x2e362002d361006e, 0x20400a3332001920, 0x4006a204009c2020, 0x4341000333000a, 0x352008764200a62, 0x20149640006b331], fw [0xf136100a935100, 0x8765300102610122, 0x2040038251015533, 0x7a20300167300, 0x50303002e251014, 0xb100008710301497, 0x200000321011a204, 0x5b351010335100, 0x9b351000720300bf, 0x7520097341009435, 0x10088361008c3520, 0x3f3300101361003, 0x3740001675100bf6, 0x12003f3500087741, 0x4b26100b336200, 0xbf10400fc214012a, 0x33100fb214010135, 0x100da30201491000, 0x13826100c8203007, 0x341014975000d33, 0x51007526100d6302, 0x87100003034000, 0xbc261011a3320087, 0x6500088341003370, 0x2005d34100337310, 0x38361008e361006, 0xf3410016652006b2, 0x200166530016721], fw [0x3b262008825100, 0x2f262013a20300ad, 0x10000d3341003310, 0x40018361000b3310, 0x331000020261000, 0x43310006202006f2, 0x200e22400003320]]
def PTl7 : List ℕ := [fw [0x37612003230600, 0x3730000fb040009, 0x603000d260003ea0, 0x40003b20000b1010, 0x4b370001f763000, 0xa100003e204002fb, 0x1000473700037604, 0x9102003970200, 0x30663001d7620017, 0x1040040604004135, 0x1c305002f6630, 0x3b6600013270000, 0xa106000710100003, 0x1000082600003b30, 0x9106000900000, 0x1f76200306640030, 0x732000e360001d76, 0x1002f664002f7310, 0x73200007106002, 0x77420007000000bb, 0x2000031020007753, 0x32371003010400, 0x3564000357020003, 0x740002f104004226, 0x45270000d3500, 0x9660000c206000, 0x3106000300000097, 0x200177610027663], fw [0x9754002834000, 0xb103000a102001d, 0x6500034370003910, 0x3974300083610, 0x17b050006362001, 0xf100001d701000f1, 0x100366400007103, 0x39703003076100, 0xd272003c3600036, 0x732002f762000375, 0x4000b10200377500, 0xa1010048370000, 0x9103000310300307, 0x62003c3300027105, 0x2f761000310000, 0x710200242720036, 0x6300009a410009a6, 0x1001934000102040, 0x283700040100004, 0x1340002427000356, 0x6300031010036663, 0x1f660002336000, 0x27762001a250001a, 0x3520023350003610, 0x3220500446010, 0x30741001d104003, 0x71010035731002f7, 0x42003ba030027761], fw [0x1f261001c20300, 0x377020017743000b, 0x752004a340000a74, 0x1004b250003b7610, 0x30602000b106000, 0x9753003910500171, 0x2000a105000d204, 0x44702000ba3000, 0x7340003e6040037, 0x1050036104000710, 0x5003b10000193700, 0x3b7620006270003, 0x650000375100293, 0x600035104000d270, 0x1c361002933000, 0x2937000367620007, 0x7500000370000b76, 0x1004735000077200, 0xa7500038360000, 0x7760000f6600044b, 0x40002fb30000c205, 0x35762003e60300, 0x367610007751000f, 0x743001c270000f10, 0x20007b2000033300, 0x17a04002f105003, 0x5761000b75400283, 0x600034250000a743], fw [0xf662000774200, 0x3010100401050040, 0xa060017105001127, 0x28330000f6630, 0xa662001c331003, 0xb740002424000096, 0x6100406030003741, 0x1f752003e10500, 0x31360001d7510035, 0x760000f103000b73, 0x1003e10000076630, 0xa663000a720003, 0x7703000966400097, 0x12000f6500037100, 0xb104003220400, 0xa1030049360004a, 0x3300007664000773, 0x1000837000396130, 0x3663004a370000, 0x9104001f602004a3, 0x50001c2600017751, 0x29340001d74300, 0x162060007104003b, 0x1040003664000373, 0x20036750000fa020, 0x7730000f741003, 0xc340003c370000f1, 0x500031040049350], fw [0x37b51002835000, 0x27a05001f661001a, 0x270000f761001f74, 0x2000910000333500, 0x1d6630031370000, 0x37600029350001f1, 0x1000a7610006260, 0x7b40001766200, 0x9763001d103001c, 0x3710003105003976, 0x1d76000271000, 0x37500007740002, 0x7752001f61400077, 0x6200176630017721, 0xa760000976200, 0x1fa6100342600017, 0xa030003761001710, 0x3000776100322700, 0x39b610041330001, 0xe270003b650000f7, 0x310030100001f105, 0x1d742003666000, 0x3ea05001d1050003, 0x7620024250000bb1, 0xb742000a7310, 0x3c3500030b21000, 0x97430027712004a3, 0x6000037200043360], fw [0xd35200, 0x2f60200003400040, 0xa030003652001d73, 0x2001766000276640, 0x277310027602000, 0xf104003433200071, 0x333700041370, 0x34341002f75200, 0xba4000092610040, 0x203003a270000332, 0x27104001f6640, 0xb105000a104003, 0x2341001020700082, 0x7100091050041360]]
def PTl8 : List ℕ := [fw [0xe52000076000, 0x4020000e210000, 0x7310000f43000066, 0x20000e4200006630, 0x7200000103000, 0xf010000e3100005, 0x10000e200000741, 0x1050000e4300, 0xe5400004040000, 0x4030000f640000e4, 0xe0100007500, 0xf540000401000, 0xf200000e6100005, 0x600005050000406, 0x7430000f5300, 0x10200005000000, 0x5040000f300000e5, 0x40000001010, 0xf500000f40000, 0xf630000f420000e, 0x650000f320000f61, 0x1000000e5300, 0xf310000f600000, 0x1060000000000075, 0x2000050200006400, 0xf210000e64000, 0xf5100006510000f, 0x620000f650000e60], fw [0x5030000e300000e3, 0x20000e620000e410, 0x4050000f52000, 0x1040000e630000f, 0x410000e510000761]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 4 => PTl4.getD b 0
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | 7 => PTl7.getD b 0
  | 8 => PTl8.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 3696 (Sgen 3696 9 xsT PT) NN (idxGen NB HB HT) id poolT s
theorem z_0 : span (Z 0) 0 0 = true := rfl
theorem z_1 : span (Z 1) 0 0 = true := rfl
theorem z_2 : span (Z 2) 0 0 = true := rfl
theorem z_3 : span (Z 3) 0 0 = true := rfl
set_option maxRecDepth 1000000 in
theorem h_4_0_12 : span (Z 4) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_12_8 : span (Z 4) 8 12 = true := by decide +kernel
theorem j_4_0_20 : span (Z 4) 20 0 = true := @span_join (Z 4) 12 0 8 h_4_0_12 h_4_12_8
theorem z_4 : span (Z 4) 20 0 = true := j_4_0_20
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
theorem h_5_60_1 : span (Z 5) 1 60 = true := by decide +kernel
theorem j_5_0_24 : span (Z 5) 24 0 = true := @span_join (Z 5) 12 0 12 h_5_0_12 h_5_12_12
theorem j_5_24_24 : span (Z 5) 24 24 = true := @span_join (Z 5) 12 24 12 h_5_24_12 h_5_36_12
theorem j_5_48_13 : span (Z 5) 13 48 = true := @span_join (Z 5) 12 48 1 h_5_48_12 h_5_60_1
theorem j_5_0_48 : span (Z 5) 48 0 = true := @span_join (Z 5) 24 0 24 j_5_0_24 j_5_24_24
theorem j_5_0_61 : span (Z 5) 61 0 = true := @span_join (Z 5) 48 0 13 j_5_0_48 j_5_48_13
theorem z_5 : span (Z 5) 61 0 = true := j_5_0_61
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
theorem h_6_204_4 : span (Z 6) 4 204 = true := by decide +kernel
theorem j_6_0_24 : span (Z 6) 24 0 = true := @span_join (Z 6) 12 0 12 h_6_0_12 h_6_12_12
theorem j_6_24_24 : span (Z 6) 24 24 = true := @span_join (Z 6) 12 24 12 h_6_24_12 h_6_36_12
theorem j_6_48_24 : span (Z 6) 24 48 = true := @span_join (Z 6) 12 48 12 h_6_48_12 h_6_60_12
theorem j_6_72_24 : span (Z 6) 24 72 = true := @span_join (Z 6) 12 72 12 h_6_72_12 h_6_84_12
theorem j_6_96_24 : span (Z 6) 24 96 = true := @span_join (Z 6) 12 96 12 h_6_96_12 h_6_108_12
theorem j_6_120_24 : span (Z 6) 24 120 = true := @span_join (Z 6) 12 120 12 h_6_120_12 h_6_132_12
theorem j_6_144_24 : span (Z 6) 24 144 = true := @span_join (Z 6) 12 144 12 h_6_144_12 h_6_156_12
theorem j_6_168_24 : span (Z 6) 24 168 = true := @span_join (Z 6) 12 168 12 h_6_168_12 h_6_180_12
theorem j_6_192_16 : span (Z 6) 16 192 = true := @span_join (Z 6) 12 192 4 h_6_192_12 h_6_204_4
theorem j_6_0_48 : span (Z 6) 48 0 = true := @span_join (Z 6) 24 0 24 j_6_0_24 j_6_24_24
theorem j_6_48_48 : span (Z 6) 48 48 = true := @span_join (Z 6) 24 48 24 j_6_48_24 j_6_72_24
theorem j_6_96_48 : span (Z 6) 48 96 = true := @span_join (Z 6) 24 96 24 j_6_96_24 j_6_120_24
theorem j_6_144_48 : span (Z 6) 48 144 = true := @span_join (Z 6) 24 144 24 j_6_144_24 j_6_168_24
theorem j_6_0_96 : span (Z 6) 96 0 = true := @span_join (Z 6) 48 0 48 j_6_0_48 j_6_48_48
theorem j_6_96_96 : span (Z 6) 96 96 = true := @span_join (Z 6) 48 96 48 j_6_96_48 j_6_144_48
theorem j_6_0_192 : span (Z 6) 192 0 = true := @span_join (Z 6) 96 0 96 j_6_0_96 j_6_96_96
theorem j_6_0_208 : span (Z 6) 208 0 = true := @span_join (Z 6) 192 0 16 j_6_0_192 j_6_192_16
theorem z_6 : span (Z 6) 208 0 = true := j_6_0_208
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
theorem h_7_348_3 : span (Z 7) 3 348 = true := by decide +kernel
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
theorem j_7_336_15 : span (Z 7) 15 336 = true := @span_join (Z 7) 12 336 3 h_7_336_12 h_7_348_3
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
theorem j_7_288_63 : span (Z 7) 63 288 = true := @span_join (Z 7) 48 288 15 j_7_288_48 j_7_336_15
theorem j_7_0_192 : span (Z 7) 192 0 = true := @span_join (Z 7) 96 0 96 j_7_0_96 j_7_96_96
theorem j_7_192_159 : span (Z 7) 159 192 = true := @span_join (Z 7) 96 192 63 j_7_192_96 j_7_288_63
theorem j_7_0_351 : span (Z 7) 351 0 = true := @span_join (Z 7) 192 0 159 j_7_0_192 j_7_192_159
theorem z_7 : span (Z 7) 351 0 = true := j_7_0_351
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
  refine prove_base 7 3696 9 fT rowsT xsT poolT NN NB HB HT PT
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

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [15]⟩], 16⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_94245__k10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_94245__k10 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (1417521366998736940692220758757545271 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (1417521366998736940692220758757545271 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_94245__k10.upper, PEqualNP.Outside.V_meta_94245__k10.lower⟩
