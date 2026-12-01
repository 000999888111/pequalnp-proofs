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
namespace PEqualNP.Outside.V_meta_104641__k10
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0xfffffffffcececa0) 64) 0xff000000f0000000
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
def rowsT : List ℕ := [5, 7, 10, 11, 12, 13, 13, 14, 14, 15, 15, 18, 19, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 26, 27, 27, 27, 32, 33, 34, 35, 36, 37, 38, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 64, 65, 65, 66, 66, 66, 67, 67, 67, 67, 68, 68, 70, 70, 70, 70, 72, 72, 73, 73, 73, 76, 76, 76, 76, 80, 80, 81, 81, 81, 84, 84, 84, 84, 88, 88, 88, 89, 89, 89, 69, 71, 74, 75, 28, 29, 77, 30, 78, 31, 79, 82, 83, 28, 29, 85, 30, 86, 31, 87, 28, 56, 29, 57, 30, 58, 90, 31, 59, 91, 96, 97, 98, 99, 100, 101, 102, 103, 56, 104, 57, 105, 58, 106, 59, 107, 60, 108, 61, 109, 62, 110, 63, 111, 56, 112, 57, 113, 58, 114, 59, 115, 60, 116, 61, 117, 62, 118, 63, 119, 96, 69, 97, 74, 82, 98, 71, 75, 83, 99, 69, 100, 71, 78, 86, 102, 74, 104, 75, 77, 105, 77, 78, 92, 108, 82, 112, 83, 85, 113, 85, 86, 92, 116, 90, 92, 120, 91, 93, 121]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0xe0783c1, 0x7c6ccccccccaae33, 0x359af80e0700f1b3, 0x3333332ab8ccd66b], fw [0x248a45f, 0x3f8f0f0f0f0ccfc3, 0xc7e38000003cfe3c, 0x3c3c3c333f0f1f8e], fw [0x4bd1e8f, 0xc42ff00ff00f0257, 0xf9fcc0f0783f003f, 0xc03fc03c000fe7f3], fw [0xfd01ff2, 0x885555ffff00ffd, 0x59ff3f007fc00000, 0x3fffc03ff007fc], fw [0xfffe804, 0x110ffff555500fff, 0xfeac3fff8000003f, 0xffc000003ffff800], fw [0x9225128, 0xa25ffffffffff4a8, 0x3f, 0xffffffffc0000000], fw [0xfffffff, 0xfffaaaaaaaaff902, 0xa753ffffffffffc0, 0x0]]
def NN : ℕ → ℕ
  | 3 => 6
  | 4 => 49
  | 5 => 416
  | 6 => 1527
  | 7 => 1158
  | 8 => 70
  | 9 => 1
  | _ => 0
def HTl3 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xef8f603ddac8a703, 0xcfab281bc4e792bb, 0x5fe17c375fa8e6e1]]
def HTl4 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffff784590d, 0xf29ebea0eb4d9ba3, 0xe416e653e3f513ea, 0xe2c5ca87d6fc9189, 0xd231358fd169b529, 0xd105fccbc42c0545, 0xc129af54bc79eea3, 0xb86808bca96da2c7, 0xa52556ac9cef31c7, 0x9c16e7899bf6b743, 0x93756b52915fdad2, 0x8c16f4b4826fdbc0, 0x7f8488447c39c0be, 0x7949321377c3ef2f, 0x6facd8e16f9ad80d, 0x6f25d3cf6ec30f78, 0x6c0cd45e6867ec74, 0x62b845444749f410, 0x45f6469945850b47, 0x438c37f73bde82c8, 0x3b2255bc36f13201, 0x3213ab702f8a80c4, 0x2a75fc8427914006, 0x270ef2e51f34d63d, 0x9a44962074019b9]]
def HTl5 : List ℕ := [fw [0x2d28285f2cae1cd4, 0x2c3f61452c2c3d44, 0x2aa09e692a605487, 0x29741202295dba8b, 0x293ab119290505bc, 0x28909ab4275e8182, 0x25b8d74124ed92e5, 0x24a26b4523ffd95c, 0x2399ca0b23126865, 0x22d2274f22341434, 0x2160f55a21444d18, 0x213a5d2a20d1a2ff, 0x1fe59f3e1de36b16, 0x1bb8521f19fbbf38, 0x199b2a5b196fa60c, 0x193942af19268082, 0x182f198716032215, 0x158934db15813c2b, 0x156df2821547ed25, 0x14fe9761133b5431, 0x130898c212fd8dc4, 0x1238676e1145b4d5, 0x10d041a30dc295df, 0xd60e8750d292bf0, 0xc082d660b540851, 0xa9efb7e0966ed6f, 0x92f863f088129bf, 0x64d469605d7eb8a, 0x5d1d6450590befa, 0x535ff3104c1b628, 0x38dea1b0377978f, 0x351310302941a12], fw [0x5482453d52932e3c, 0x5245cced51b6b77d, 0x51b34dc54fe2cf25, 0x4fafa43d4f68317e, 0x4ee823d74e66af6c, 0x4c410b1b4b116d00, 0x4aedb2664a595273, 0x4a2a92174a190891, 0x49b105dd493dfd97, 0x488e709a4885b8bb, 0x4781c16c4778644c, 0x4749f4104712aa97, 0x46cdbdaf46bbed73, 0x4676053d45a33702, 0x458cfe1e4480478a, 0x41bace8e41290d0f, 0x41273f4e4102eb6a, 0x403b6b043f73c8e4, 0x3f6c49773f06f0e5, 0x3ea81e023df3c0f0, 0x3d77b3383d208a3e, 0x39f85d513956c35b, 0x37f80e4d3798b5a9, 0x36d13543365535c8, 0x3622adb8354c1358, 0x35288ddd34fcb5a0, 0x336dcb983356c190, 0x3214c26731fe0373, 0x31f5a37131f55df3, 0x3158006b314d1d59, 0x3091761d2ffdff84, 0x2efb9a7a2ec72085], fw [0x7c9e4d6d7c39c0be, 0x7bb82a6c7a7296d4, 0x794ed23c78f7c162, 0x78df46fe78808a8d, 0x7740b0cf76f22e63, 0x76b26abf767f3fdf, 0x762c880f72aef98f, 0x71a9627f717fc60b, 0x713cb34370e1e219, 0x707532dd700caf63, 0x7005fc3a6e882d8b, 0x6e38c4186e304995, 0x6de4ad466d3749d4, 0x6d1cffb86cfb3839, 0x6bb6f6166a546c47, 0x6a0f0e1269e2171f, 0x687a9e91682fdc3f, 0x67c36c526704a37b, 0x65f8192c64c3bd07, 0x64501c0c6283d94a, 0x621e04e761bc4bc0, 0x617382986154b325, 0x6102fa2a60a1dc44, 0x60129c775f933c5e, 0x5f1ea21c5dcd74ff, 0x5d87963d5c8f554a, 0x5c869d6b5c763793, 0x5bf21b935bf07c83, 0x5b4d31785ad4877b, 0x597d1ddb588f3ccb, 0x56a6da635676b4b7, 0x562db436557a9599], fw [0xa52556aca50faeaf, 0xa4dbd95ca468edfd, 0xa3baeb74a37d9156, 0xa377fa39a32890c6, 0xa2c9ee65a21d7198, 0xa135064ba058ba6a, 0x9fcecd049fa2f00d, 0x9f28a3509ee5449e, 0x9e0cc05e9dbeb385, 0x9d768dfb9d32f558, 0x9d1fa8ed9b73bab7, 0x9af002bc997a08ed, 0x995a08b099568f89, 0x98f6822598145316, 0x9803696e962d5e4d, 0x95ea617b95729708, 0x9537f9b7950cfc06, 0x94ace08c92278a1d, 0x9158d3399153e3c9, 0x90e429bc90b4a8ad, 0x8fdbfe1a8fb08013, 0x8f4fe4ee8d816363, 0x8d67e2878d2c3f1c, 0x8ce02bae8b1e9636, 0x8aa1f3578a5f77a7, 0x8987755688905044, 0x8810429d876d4635, 0x8729152186da9f12, 0x85d116b9839a4c3a, 0x836d40da83096ad2, 0x821045c081cf3a5e, 0x7fda1cc87dd0bd2f], fw [0xcb2dc53eca0edefd, 0xc96aff6ac889d41f, 0xc8189d28c7977451, 0xc77f2f05c7096cf1, 0xc6e6b210c6b7ae9f, 0xc696b122c60b3edb, 0xc58c10d7c5487060, 0xc510a7c8c4c862b9, 0xc4a4607ac47b9b71, 0xc4390db7c3f8c3d5, 0xc3677c98c2f7f514, 0xc2713011c2037b82, 0xc1b4b002c161b385, 0xc08de09bbf894d06, 0xbf490324be064e2f, 0xbd7fcadcbd0d9990, 0xbc5cfb97bc1bcd50, 0xbc15648abbe5d4c1, 0xb9c879d6b9a65dd9, 0xb9804802b83838db, 0xb7674018b6feb84e, 0xb6924803b5e21bf0, 0xb5337ce8b387184b, 0xb387169cb37d7ba4, 0xb2b05bcdb265858a, 0xb086e37fafdf615f, 0xafb7fffaaf14ad82, 0xae86d486ae671c43, 0xadf39951abd99eda, 0xabd5c2efaa815602, 0xa8ddc32ca8969db6, 0xa8724982a820267e], fw [0xebe5dde1eb74743e, 0xeb0e2cf4ea559ae5, 0xe94f16a7e88f3871, 0xe7d4878be6c4286b, 0xe6c220fbe6a65e84, 0xe65571bfe6103d9c, 0xe52392ece4917147, 0xe485f0c0e4767ded, 0xe203174bde3e804f, 0xddb144fedd373f7a, 0xdc9df8fcdc658e06, 0xdbd67896db884f95, 0xdb41c1f3dab10f05, 0xda997ccdda71139c, 0xd76384c9d72591bb, 0xd6c5fcd8d6a37d2b, 0xd66524cad60453e1, 0xd5e4b874d5e3a072, 0xd54093f2d5004a10, 0xd479138cd44ab801, 0xd438c9aad3f2a7f1, 0xd2bd9607d2a579d4, 0xd22fbef8d1626605, 0xd15ddf70d14aa7b0, 0xd1381782d1094609, 0xd097296bcfc2f81b, 0xcf6121e6cf38f5b6, 0xceb18ecdce9071f7, 0xce784968ce6f7bad, 0xcd29bfc3ccd5141a, 0xcc639027cc0df318, 0xcbd1c5c6cb9672c1], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfe66931ffe42e383, 0xfd043709fcff0a92, 0xfcd4b765fc764568, 0xfb18f84df8f90f38, 0xf8d22b8bf81e8b53, 0xf7cef8b5f7af7940, 0xf73cc0d1f56608ba, 0xf521f0fcf4f2db44, 0xf48ea23af3f5c02f, 0xf3c9b3cdf336ff5f, 0xf26c2428f12d6517, 0xefc327b9ef26ad1b, 0xeedb8435ee737657, 0xee61d757ed20efb1, 0xecc9b154ec5ac417, 0xec3e148dec14eb3d]]
def HTl6 : List ℕ := [fw [0x984e057097c10d1, 0x97ad9a708c180a0, 0x8ada03f08ad93a7, 0x876012e0870ce30, 0x843a836083a1b94, 0x8228e44080f015f, 0x7f0c08907e9e802, 0x7b047f407a8092f, 0x77e6cbb077add7e, 0x7762b37074debeb, 0x740fb2107095f73, 0x6e088c906a95b7d, 0x65c728a06498f67, 0x6330854060825bf, 0x607ee1f05b16ede, 0x5b0720f0577597b, 0x57010c00547b8ce, 0x528f50b04beae91, 0x480d519045f1355, 0x4555f4a044f9bd2, 0x42ef045042bca36, 0x3e2de14039b9989, 0x319d0f10314b216, 0x2ffe9df02f6577f, 0x2df658202d53bf5, 0x2c548a302ae8486, 0x2534c560227dd05, 0x1b5559401708fd4, 0xa77146009c6ca8, 0x715273005312f7, 0x50d9bd002d3bb4, 0x22671d001aab86], fw [0x1173d086115e0533, 0x114c694510f51445, 0x10e3681110c9fa10, 0x10ae562a10713d84, 0x106655d71055da6c, 0x10365cc0101ff575, 0xffa067e0f93125f, 0xf4df6e00f4d78ec, 0xeddedae0ed3bf81, 0xea30cea0e90abd0, 0xe85bc4d0e740178, 0xe59753f0e34b7d3, 0xe005a7b0dd7f522, 0xdb7ab370db0f108, 0xda902dd0d9860ce, 0xd9282710d7dba9e, 0xd51bf2b0d3f577f, 0xd2114530d0d2170, 0xcf0d5130cdc49ab, 0xcc625690c93d902, 0xc9005b30c4f4157, 0xc082d660bdc568d, 0xbcfaac70bca3a04, 0xba6746b0b9d6624, 0xb9a74b00b808d00, 0xb21f7d30b0e519a, 0xaffd2110aba9215, 0xa7d146e0a7402b3, 0xa571a170a3d70fb, 0x9fdda2809f0fb42, 0x9dce29909c13ec4, 0x9ae36570993a309], fw [0x1b20a8911ad730a8, 0x1abf2e891ab9a33b, 0x1aa67f3a1a5d4d2f, 0x1a02847319f6f837, 0x19b38b92198804a3, 0x198590641976a788, 0x196af868196534d6, 0x194fdb4819382ee9, 0x18ec655e18d0b8b6, 0x18be09c718b4ee1d, 0x188ce98c180eec70, 0x17efe9ba17d40bac, 0x17cde10e17af1cf0, 0x177f47b217779ec8, 0x1771cc7517656ffd, 0x1736cea917107c1b, 0x16fa812016b289c6, 0x16a8e7eb167be47e, 0x16435c44161c15d6, 0x1607d93015f7242b, 0x15e0e2ff15a4b4ff, 0x1530315d14ee4537, 0x14c7d4c714b51602, 0x145dc57a1446831a, 0x14330e2e1430001f, 0x140626f013f010eb, 0x13edb9731397318c, 0x13291e1d12f52295, 0x12ca75a412b418c9, 0x12b36d4f12a05475, 0x1273e09a1238676e, 0x12140c011206dfda], fw [0x25ce7ebf25af26c3, 0x25a4eaf9254b7739, 0x25226c5624da7e40, 0x24d41d0b24555fa4, 0x242eaf7523df749c, 0x2395ff5822ded25e, 0x22c99aff22badd9f, 0x22a3f19a227d13ee, 0x2245117721b53e58, 0x21822313216f085d, 0x215a79c52153ea6a, 0x2109832020ffd9c0, 0x20f5731620f54624, 0x20f3635b20c70a19, 0x20b7950f20ad39d5, 0x209a8ab220603860, 0x2031edd51fed5478, 0x1fb71d771fa86501, 0x1fa1a9251f3cf846, 0x1f39c2d81ef23593, 0x1ede62081ea83e4c, 0x1e8ef6f41e724272, 0x1e4b163f1e36fb6e, 0x1e1c4aca1e0ee94d, 0x1dea9a141d84bd6a, 0x1d75dc701d560a5b, 0x1d2dc51a1cf31f33, 0x1cd945c21c650444, 0x1c602a7c1c5f141e, 0x1c0383b51bfb7466, 0x1be68f5a1be1ab51, 0x1bc84a9d1bb3c8f6], fw [0x31afa22d31871584, 0x317d9454315d6c66, 0x3155938d30f6ee7f, 0x30eea96c3091761d, 0x307d576830100b6d, 0x3004fc922ff8a2be, 0x2f86041b2f6062ff, 0x2f43e4ea2ef528d5, 0x2eb5acfa2e92ece7, 0x2e50f6c12e4f11d4, 0x2dd3b4312db5097d, 0x2d4652582d366ea8, 0x2d1862052cee1595, 0x2cdb24172cd1f2ae, 0x2cd11a232cb9b275, 0x2c47fe942ba6f2e4, 0x2b46225f2b36a067, 0x2b2b7a5d2b2a74c8, 0x2af1edfc2ad0352b, 0x2a667c052a457ea3, 0x29d8fa6e28a623ee, 0x2855477a282435cc, 0x28213a8d28013d8f, 0x27fa9e5d27cf9cc1, 0x27a7741227991353, 0x275779e926ff3ff7, 0x26e2d06c26cb5a54, 0x26c73d1326b162e8, 0x269ed77526920d44, 0x265a97eb263e6646, 0x262f083326226579, 0x25f2b48225d4a69a], fw [0x3d2d25d63d208a3e, 0x3cf203ed3cc2c050, 0x3c97e0673c306a34, 0x3c14b0da3c02fa2d, 0x3b7ac71d3b5a732d, 0x3b3331a23b22eab9, 0x3aee375a3ae5883e, 0x3abbad103aa12fb0, 0x3a9ead3f3a82dd20, 0x3a5c66c23a451b92, 0x39f85d5139de8ae2, 0x39b992243976a0e9, 0x393806f239377bb7, 0x3927377638c42e90, 0x3840b62a380c1403, 0x37d8f7e337cbca21, 0x37a0a3c237968a2a, 0x3782b8103761bca1, 0x375904c2372b5d22, 0x371ff09336fe11eb, 0x36c226a03657611a, 0x36387a4b35f77de5, 0x35f2a642358d183d, 0x3563de6f354eb072, 0x353df056352fda95, 0x347e9dc4347352f9, 0x344fbe2733b18f29, 0x337534ab336849f3, 0x3355f892334666e1, 0x333a53e7326cd7f8, 0x325e25eb325a2b8e, 0x32448f4431d4a7a8], fw [0x4910920148fff308, 0x48bdfe0348af027d, 0x4880f974487dbe5a, 0x4878d6d848281ccc, 0x48164827480b7903, 0x47f75fd1476ba5fc, 0x4715f28147097ec1, 0x46db1ce845de080f, 0x45bebb4945bb60a4, 0x458728e5456a56ea, 0x45359d2d450bfaae, 0x44cf411044a7f62c, 0x44a3ac8144857b36, 0x447b0c29439b6a4a, 0x438015a5437df32f, 0x434b410c42c91da9, 0x42bafd46423ede9c, 0x421de83041eb2cc1, 0x4173be724172e315, 0x415364bf4108b3b2, 0x40ffefd340d8d791, 0x40d8d29140d0f8d3, 0x4054d1094045efcc, 0x403b6b044037cb5c, 0x402a8f6040040707, 0x3ff88e7d3fea855b, 0x3fb2d5a23f69790d, 0x3f5ef23e3f343916, 0x3edc69dc3ea81e02, 0x3e79a1203e65dd7a, 0x3e5d111b3de27374, 0x3d81882a3d6265cd], fw [0x53d026e45384ff44, 0x536acc5b534e4cf2, 0x5312d4c0530ce416, 0x52db956852b9ad92, 0x52892ab75233f7c8, 0x5222c3b0521a7400, 0x52140b3a51f4fc64, 0x51b6b77d51a8df8c, 0x50bf4fae505809e8, 0x50469de250435a41, 0x503ad595501ebf36, 0x4fd482c74fc72086, 0x4fafa43d4fa3d3e7, 0x4f7b432b4f6f0d50, 0x4f302cea4f2d978a, 0x4f0cfbf84f092106, 0x4f0774b54ef14a80, 0x4ee823d74ea0a49a, 0x4e995a244e4eca35, 0x4e470f754e2eb618, 0x4db4766d4d9ce435, 0x4d65a1104d5a778e, 0x4d48748e4c579701, 0x4bd90a4e4bc5cfc7, 0x4bbf47124b99b5e3, 0x4b86ec864a595273, 0x4a395efb4a313f73, 0x4a2c95514a28b65c, 0x4a19089149c78647, 0x49a33e1349857e69, 0x497c2254493a264c, 0x492092f84915088f], fw [0x5d7c3bf65d59024d, 0x5d436c065d30177e, 0x5cfc10935ce5969d, 0x5cc9fee15cb7205f, 0x5caaacbc5ca6a635, 0x5c8e21e65c8c0faf, 0x5c652c025bc70a31, 0x5b929fd95b8dccf6, 0x5b8a0bb25b75fc80, 0x5b74642d5b67f891, 0x5b5c019a5b46fc8a, 0x5b25a96b5b0f4e78, 0x5b0eb28f5ade4580, 0x5acfc1485aa51527, 0x5a60d26d5a4e565c, 0x59e6568359e61669, 0x59ab51885942e886, 0x5916c29659048394, 0x58f69bc458d92d09, 0x58b610e6586fd6c1, 0x58404e8a58265a6c, 0x5802223257e7963a, 0x57cfaf9857b96834, 0x5788c0a65780be84, 0x57732eb35765180d, 0x5713d80956d5aa36, 0x56c8640f569b6259, 0x568c874b5614e826, 0x55ab92795570eefd, 0x55522559553a9321, 0x54725b2254650a40, 0x544ddda45401fe53], fw [0x672b738167199f63, 0x666072156657b7a6, 0x6630e6156630c627, 0x65f1e46865e6577d, 0x65c19ecb65baf2c5, 0x65b20d1a658bc9b3, 0x656fa2b965479a3d, 0x64f6b13964ee157e, 0x64d3aee964c796d9, 0x645ec3b963d2ac61, 0x63bac77d638b2a4b, 0x634a36d96347b2f3, 0x63304ec56325b14c, 0x62d3baca62bc9411, 0x62af43a4628c8ce9, 0x624441f86239558f, 0x61ae42ca618290d5, 0x6173829861736206, 0x613696cc61293b85, 0x6121533360e6efe6, 0x60e1e2ec60e09772, 0x60d8377060b7c6c5, 0x6070c13d602cd16c, 0x600d85ad5ff52e07, 0x5fc0ec185fa8fb32, 0x5f8e06315f5c240f, 0x5f5130e55f44253a, 0x5f2558ae5eef74d3, 0x5eb6a3bf5e9d2a50, 0x5e9736f95e1bf9a1, 0x5e06726d5dff8b5c, 0x5dc5a9da5d961b01], fw [0x7107d89970bc2c62, 0x70958c6c704c2c3e, 0x70497c546fe57f69, 0x6fce0c066f867c93, 0x6f3014cc6f2be4a3, 0x6f1fd7946f0309dc, 0x6eee75576ee19bc8, 0x6edf3ab06e91d4a3, 0x6e440c256e374624, 0x6e364f556de984e4, 0x6dbbdbd76d8ab201, 0x6d6cbd7c6d5701f9, 0x6d4f82186d43ab3f, 0x6d3749d46d2bab4d, 0x6cc4a3886c73f3c8, 0x6c715dd56c675016, 0x6c5a47376c58a727, 0x6c1f1d796c02fa91, 0x6be247226bab6e5d, 0x6ba3ad2b6b7ee3e1, 0x6b3f3aa26afef0c0, 0x6ae0a6c66a6a4a95, 0x6a5e6ab36a495eb1, 0x6a37705a699a2ab6, 0x6992109c696aebfc, 0x6959130268daf150, 0x68bdcf6c68bc3cb7, 0x68a4208468954eab, 0x67e0260a67d91d34, 0x67b293056792dcf3, 0x6779a47f676aaf54, 0x675042906744d03d], fw [0x7aacdd9d7a9017f7, 0x7a67d9617a5d40bb, 0x7a086d1a79f400ff, 0x796e1dc67944176c, 0x793be6727918cd42, 0x78fb9c9078f4f0f8, 0x78f3012978e289a4, 0x78a58785789f3bab, 0x7894265d78123937, 0x7801bdfb77fc4cc4, 0x77e9db2a77a71651, 0x7771c0d677684cba, 0x775b141777409b81, 0x7711ba0276edddb8, 0x767afef27664b8d8, 0x76265d5275e2c7ea, 0x75d6f3df75c47b21, 0x75c02fc2756891a5, 0x74a3b6427485cb01, 0x747b2c9e745c6815, 0x7445589c744116ff, 0x73c2ab3f73ae85f9, 0x7384858873748941, 0x735ccfe2735739e8, 0x731c92cd731468b5, 0x72f5a9a5729c9fac, 0x726434b67241dec1, 0x7231cb7671d51f46, 0x71978bee7186f645, 0x717b1e567157420c, 0x7148227b7139e352, 0x712fa8d67118169e], fw [0x82c8580482b6f8ee, 0x82af473d8291cf08, 0x825fa21c82596ac7, 0x824e20078237dddd, 0x822bfcf68229c13b, 0x8214e17d81dab389, 0x8175c23b81731aee, 0x814d3bdb812860ec, 0x80f1f45380d434b6, 0x80ba0f3f80b8e5d8, 0x80b8b3cb80994b7c, 0x8094b8c88062edc8, 0x80374bd48031d549, 0x801fb9fb7fde190a, 0x7fda4bad7fd80c0d, 0x7fd350917fb8afed, 0x7fad7f4a7fa741d8, 0x7f5c0ea47f5b11b7, 0x7f4dbd577f2563f5, 0x7f0dd2427e92383c, 0x7e617c1b7e2ac209, 0x7e18adde7deb4792, 0x7dcb8afd7d8ebfaa, 0x7d7df54d7d40bacc, 0x7d02a67e7cc1523d, 0x7ca505347c949f48, 0x7c3122427c134736, 0x7c0ee44c7bffdcf2, 0x7be82d017be2247d, 0x7bd5f7d97b9b5bdf, 0x7b7049ad7b6b9941, 0x7b4bc6d07b20ac9b], fw [0x8e2e13118e01361b, 0x8e0112708da2e546, 0x8d6e35bd8d41665c, 0x8d3f5b848d3b6781, 0x8c98062e8c5a0546, 0x8c348f2a8c28f716, 0x8c1a5b318c006d62, 0x8bab714c8b7157f2, 0x8b69316a8b58cb92, 0x8b2097ac8b1bfb2f, 0x8b151e1a8ae5b6e8, 0x8ad4af928ad31082, 0x8aa1f3578a8d48ea, 0x8a2fc57789f466df, 0x89edfcad89e4e60a, 0x89d9c1c289b71b7a, 0x896a44b289258748, 0x8908cf6788e411fb, 0x88b1bc13885662b7, 0x8841dc9988236f8d, 0x8810429d8802e88e, 0x878a8de28787d6d2, 0x87540f68872cca7d, 0x87228f9e870c0d79, 0x86ae1295864f4f77, 0x8635f5a485c714a6, 0x85c1ce69852a0111, 0x84f210288495a83e, 0x847a7a1783d3a906, 0x839f8982839f705f, 0x838d56478364d93c, 0x833d4d4b832bdf0c], fw [0x98666df198341792, 0x97f0fa48975d3290, 0x96d52a6d96cb3758, 0x96ca69f296afc6cc, 0x96a60051969a6874, 0x968bad7d967ac994, 0x95ea617b95e4eb19, 0x959742b8954aac51, 0x95420531953e5b96, 0x951f932a95058ba6, 0x94ef67e794df1548, 0x94d2747594c42418, 0x946ef430942619dc, 0x93f7b43293ed492b, 0x93bfdc11938f621e, 0x936d63ef930db219, 0x9302ddb992d2afe7, 0x929850dc928e9aec, 0x92352d6a91f0a0f2, 0x91f0969891e627b3, 0x91d58b6c9195ec50, 0x912cfc6090f17c81, 0x909f6d6b909edfbf, 0x9097b38e9088ae22, 0x903747248fe2c355, 0x8fd261b78fbf3db6, 0x8fab20538f8e16ce, 0x8f8a786c8f847043, 0x8f7548fd8f4b7385, 0x8f4b374a8f3ad9a9, 0x8f2d886c8f0d1fa2, 0x8ecc875e8e8183bf], fw [0xa7631e8ca74edb6f, 0xa74ba1eea7445b80, 0xa71629eca6fb6959, 0xa6b8c42ea65ed67d, 0xa5f4ccfba5e13c56, 0xa55b3376a555eb34, 0xa5448eaea5362889, 0xa51a01a8a50faeaf, 0xa507c34aa4f90ad4, 0xa454fec3a433e634, 0xa3bce4d5a3953acf, 0xa35f8f20a327d29b, 0xa2e87ac5a266693b, 0xa206d411a2015892, 0xa1f7bd9aa160bd10, 0xa1559562a12a9dc3, 0xa1277f34a08bf67e, 0xa06f2fc0a056563f, 0x9fadf3029fa890e7, 0x9f8ea9349f3fbdae, 0x9f0e06509e948716, 0x9e5830039d2426eb, 0x9cea84129ce85b3d, 0x9ca77bf59c98009a, 0x9c916a279c307155, 0x9c0f58c69bff93b7, 0x9bde29e89bd69235, 0x9bd07cf09b34a5dc, 0x9ae147fd9adedbdc, 0x9ab45bed9a74c274, 0x99f6315b994fd7ae, 0x98fc4fa698f555ee], fw [0xb425a9b4b40652cd, 0xb3e211c1b3b8daf7, 0xb361c70cb322f253, 0xb31ea270b2fb31f0, 0xb2f5dd67b2d242cf, 0xb2c75e5db287147b, 0xb27b2449b245f1e6, 0xb245e452b243f6e5, 0xb20a5848b1ebfed1, 0xb1af808cb190c35f, 0xb11a3e28b0db1ff9, 0xb0d10912b0bc98c5, 0xb09bebf2b0827d01, 0xb0631c02b0422692, 0xb03ca5a4b019c427, 0xaffa65e3aff46d2d, 0xafe5124daf73a99e, 0xaf6e4cb7af4e7c18, 0xaf37e95aae437ff6, 0xad2593dbaca57236, 0xac96b9c0ac809025, 0xabd4ff71abcbc21b, 0xab7fe2d6ab5066d1, 0xab2cb190aafd3e0c, 0xaa9e5ef6aa8fa680, 0xaa890602aa6b8097, 0xaa319bcfaa2ffd09, 0xaa0fbd27a9f949d0, 0xa9f40307a9a60577, 0xa95983f1a8f62acc, 0xa8cd5036a892038b, 0xa83c0be3a7c58567], fw [0xbe88acc5be61568e, 0xbe3d3a11be3c9e80, 0xbe3278edbd515d21, 0xbd31f22abd2bd0c3, 0xbd289af6bcd93183, 0xbc6e5703bc6309c8, 0xbc433387bc223d3d, 0xbbfaed4abbf9fa05, 0xbbe56b28bbbb395e, 0xbbb77decbbad89b8, 0xbba7b2cbbba401b9, 0xbb89201ebb8831b9, 0xbb7475a0bb6c2cb1, 0xbaebd425bab95003, 0xba83eb63ba24c367, 0xb9c7d2ceb9c0b4a8, 0xb9a80734b99b8621, 0xb99870b6b98b74b1, 0xb974e863b9420ba6, 0xb8fc733cb8f20c3b, 0xb8cc47c9b8649adc, 0xb838e9d6b832badf, 0xb81db027b7ea3989, 0xb7af29d9b79393df, 0xb7755824b7562fc1, 0xb7041615b6b91173, 0xb64fda34b611b647, 0xb5cb5eb8b5c6b3fd, 0xb5b18d32b55089d8, 0xb531f095b511af15, 0xb4cb4855b49b8303, 0xb4961240b448cb61], fw [0xca02284cc9e23d35, 0xc9e18e82c8bfe989, 0xc882f5b3c8743d3d, 0xc863d095c85c9cec, 0xc84c3e5dc81436aa, 0xc77cd5d4c74bc404, 0xc730744ac7040a67, 0xc6f6e715c6600c62, 0xc626dcc4c6265bb1, 0xc5f7040dc5f6d078, 0xc5f596dec5ddc6bf, 0xc5a56d8bc4fa4125, 0xc4f29c66c4dc3477, 0xc4c862b9c4c5c730, 0xc4b25c82c48146ea, 0xc46584a4c4552b07, 0xc41f4871c3dc44f3, 0xc39cb3b4c38f748b, 0xc3736626c326cf0a, 0xc31092fbc308f85a, 0xc2bad32bc2b30ba0, 0xc2a3aefac23f42c6, 0xc1c263f8c17dbb55, 0xc178c5dbc1607571, 0xc11fbbcac10a1e1c, 0xc0cf51acc078e41e, 0xc06e00e9c06481aa, 0xc02a9b88bfdc5457, 0xbf3957c4bf32e403, 0xbf0f3480bf03ac67, 0xbefd6940beead912, 0xbebe9219be9c0439], fw [0xd6e5345cd6c04bcd, 0xd69805a7d641fa01, 0xd5ee47c7d5d26c56, 0xd5858ab1d5858654, 0xd520a07ad4c0a2d4, 0xd4bfb323d48a7f92, 0xd474e28bd46cbfe8, 0xd45aabb0d438c9aa, 0xd408334fd3f64d04, 0xd3f242aed3cc6349, 0xd3be6d5bd3a53f82, 0xd31f30e9d30ee9b8, 0xd2c0d548d2975f41, 0xd286238ad2670ee8, 0xd228c007d2214ef0, 0xd21cfacfd1ee4bd3, 0xd1483773d129b021, 0xd128e6e4d11d3176, 0xd0f16805d08f21a9, 0xd03cf211cf9be2a9, 0xcf8a04cecf214c30, 0xcf1c914ace69fe47, 0xce68a1d8ce5098db, 0xcdf6b4f8cdc7d89d, 0xcd79b4a9cd4fbbd0, 0xcd2fa240ccef545d, 0xcc7f54b9cc4de82a, 0xcc47eb71cc3ad1cc, 0xcc34b620cc158957, 0xcbb1f87ccb273488, 0xcadfcffcca9fbdcb, 0xca50ba8cca38a1d6], fw [0xe35004a0e308a4b1, 0xe2b3cf6fe2908f7f, 0xe23fb1c6e203df2e, 0xe193e1f5e1481989, 0xe1139945e0a13e90, 0xe097a25de0766e0c, 0xe06a8db2e052509f, 0xdff3bc15df87521e, 0xdf830911df69cb42, 0xdf045287de8d1745, 0xde037593ddf4c29e, 0xdda0ef11dd3295d9, 0xdd15f67ddd115142, 0xdc7b6360dc74abe8, 0xdc732c2bdc5d620f, 0xdc2637e7dc21d0ce, 0xdbd67896dbbec131, 0xdba4ad01db924bfc, 0xdb2f41aadaf37d12, 0xdad3b141daa4882f, 0xda8f2d33da631b5a, 0xda2b4a9fd9eeb634, 0xd9799d0bd96ab242, 0xd963ea01d956747d, 0xd9535d83d943a20e, 0xd91cf052d8c75f0d, 0xd8aff1a6d88d34c3, 0xd8816667d8747e75, 0xd866d08ed820b697, 0xd8085c75d7ec7405, 0xd7818536d7570c58, 0xd727b3bad717a1ef], fw [0xecc252b7ecaf40d7, 0xec974ff1ec8c01d2, 0xec755b62ec4a67eb, 0xec2c5ae1ec2a787e, 0xec1a11e0ec0ae337, 0xec069c34ebb732c1, 0xeba4f87eeb92d56b, 0xeb3f8f96eb127970, 0xeafb8666ead7814d, 0xeacab8d3eac8aae4, 0xea903cb1ea8778f5, 0xea6cfe36ea528ef1, 0xea4c9285ea1e6c3d, 0xe99de53ee97a646e, 0xe9752691e970f1fe, 0xe95380c1e93e641e, 0xe8e5a97de8c466b9, 0xe8355149e81758fd, 0xe80d39e4e773512e, 0xe74c6d81e71bd1ac, 0xe711518fe6c220fb, 0xe69c5224e669dde5, 0xe649d417e62e3e09, 0xe5b702c7e5ae4ae8, 0xe566d829e5623ad0, 0xe53cd144e4f9a105, 0xe4e6ca82e4b4944f, 0xe4917147e4809386, 0xe47e9462e43954c1, 0xe42cf66ae4074992, 0xe3f9c479e3c2033f, 0xe39d5265e35bf6ad], fw [0xf7d34cf1f7928494, 0xf7864f7cf73fe8a6, 0xf72d7abdf7173964, 0xf6fb3127f6911cde, 0xf68a8925f63e1024, 0xf5ec00f0f5d6cdeb, 0xf5c9460ff5b9c58a, 0xf57d4470f5794521, 0xf521f0fcf51eb1d9, 0xf50067dff4f2db44, 0xf4c771f3f4bba5ee, 0xf470678af42b045f, 0xf407de82f4000821, 0xf3cc1baaf3cb8674, 0xf3aaf6b8f35e342f, 0xf3438085f31589cb, 0xf3053737f2fdc792, 0xf2db57d4f2c05eb3, 0xf28dfbf5f26f164f, 0xf24a1097f2211afe, 0xf2082c0cf1cbcb44, 0xf1a94cfaf17f29a8, 0xf136b9cef12a591a, 0xf11b129ff1189b6e, 0xf100eb7df08d1c7f, 0xf050a72ef041526f, 0xf013049eef10ada3, 0xef047c05ee8de376, 0xee2b9723edb26662, 0xed9b4360ed29c307, 0xed1306bfed048d41, 0xed043b8aecff7990], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffebda08, 0xffe43c3affe3fe64, 0xffe0bdcaffdfb045, 0xffc524ecffb99f95, 0xff943c4bff32254b, 0xff303380ff10119e, 0xfebec399fe9ac2b1, 0xfe8761edfe83032e, 0xfe283811fe1c9f5a, 0xfddceb24fd97294a, 0xfd7305f6fd6d8efa, 0xfd53a1b8fd520fac, 0xfd292040fcec4c5b, 0xfcbc60c5fc9e4671, 0xfc914154fc562347, 0xfc2124d1fbf2fe87, 0xfbba76fcfba36de1, 0xfb81bbd6fb770325, 0xfb680df3fb3b76f6, 0xfb3354e4fb2799b2, 0xfb10d595faf08717, 0xfad2b1a7facf76ce, 0xfacf1423fab7e496, 0xfa7906c0fa6d111d, 0xf946fbe6f8f7c85e, 0xf8f3a062f8a7dfbb, 0xf870ca5bf8464f78, 0xf83ae58cf8039056]]
def HTl7 : List ℕ := [fw [0xdb73a3c0d6c7789, 0xd2860730d12b931, 0xcf1128e0cec8468, 0xca33d1e0c510add, 0xc4314f20c31a720, 0xc2504020c1a02c8, 0xbd931b10bd59a8f, 0xbcf0c5a0b4d1885, 0xb4083bf0a83d9a9, 0xa571a1709ec4d9e, 0x9dce29909832c38, 0x97e30fc0939707f, 0x87cc66907f0e97e, 0x7f0c08907e53a5e, 0x7d5dbdd0786726a, 0x755fe41074debeb, 0x7095f7306fbafb7, 0x6e1755306c14291, 0x6b3c35106295ee6, 0x5fe9fd905ccb2b6, 0x57a99ab0574c316, 0x5457c7d0475695c, 0x440e53e03a2d4d3, 0x302255c02e62abd, 0x2a106c7028d70b9, 0x28cb61d0262939b, 0x24e9eb201f525bc, 0x1e2c1af01e228ee, 0x1c2814e0179f345, 0x15f4097012daf45, 0xee2290002acb77, 0x24a03d0014a175], fw [0x1a5d4d2f19c3d91b, 0x19623de51959b474, 0x193522f518efc27f, 0x18ac5ceb18a4af8c, 0x188d3bae1856d4ee, 0x1813882d18076b7b, 0x17b20dde174be28b, 0x17489249173967d2, 0x172fb58417107c1b, 0x167b7f85165cb2db, 0x16435c4415dc41db, 0x15d6f75c15d5350d, 0x15ad5fed15a4b4ff, 0x1563b25615557241, 0x15417f09150de239, 0x149f99931490deec, 0x1474744a13e9ee42, 0x13d52709137c9bfd, 0x1368b1fe134e5f01, 0x13051ead12f79ae8, 0x12a054751291e107, 0x1266c6d21239bfe6, 0x111f534b111bdfe8, 0x1119e7d81118672c, 0x10ee4d5210ab844d, 0x107675f90ffa067e, 0xfd43f010faae35d, 0xf75bf8a0f738ac9, 0xf67ffe80f242156, 0xf14cca80ea98168, 0xe5ffb650e5081ca, 0xdc7e5500db7c355], fw [0x28b584e0282cea49, 0x2828447b27949300, 0x27212b43271e073c, 0x270b92a726652e74, 0x26615d26261b8ea0, 0x26100ec125fcfa06, 0x25d5aa3725c9d11b, 0x250bc65224f36de9, 0x24d1135d24cb2e0e, 0x2445c360239f535a, 0x238aa8ff236cdc6d, 0x2366836a235840ab, 0x234794d123400d0c, 0x2320362622f0f408, 0x22ca001d22ae1a78, 0x22aa0004228f1c51, 0x224fdac62240c833, 0x21de479e215199de, 0x211aa1df210a906a, 0x20ffecd11fe38cba, 0x1fe37f811fb71d77, 0x1fa865011f8c8f95, 0x1f88743a1f803135, 0x1f6fb0831f242df8, 0x1ea9b00f1e0ee94d, 0x1dd2a9391d62fa18, 0x1d62e1e31d336471, 0x1d0ab4291c8f73b3, 0x1c8867891c771e92, 0x1c5f48401c4df627, 0x1b677d091ae93038, 0x1aa0be0c1a99c6c5], fw [0x37cbca2137b3091a, 0x37383ff936daf06e, 0x36b7ef38366a308e, 0x3664d02b3658bf36, 0x36476de836387a4b, 0x361a9fb0352501b7, 0x350cad0034f97243, 0x34cd8b7034723fae, 0x346c00da3429494d, 0x3357d9303355f892, 0x332615c6331dee77, 0x32fd2ac7321dae5c, 0x315a27c73145ea1f, 0x3132f5be311b1c14, 0x305333cc2f531487, 0x2edfd6902ed6d4b0, 0x2eb5acfa2ea7b8f0, 0x2e4c208c2e4798ee, 0x2e4042bd2e3cbbf3, 0x2e02dd602d8752cb, 0x2d7359232d366ea8, 0x2d269e852cf96365, 0x2cf3e3162cc910a2, 0x2cb9b2752cae6d7c, 0x2bfbca202bcee05f, 0x2ba738502b6c45e3, 0x2b510e462b3d0246, 0x2b2a74c82b1e39da, 0x2b0432562addbbf8, 0x29bc78db2935ef06, 0x291f3d69290c58c9, 0x28fd1f1628d6a8b8], fw [0x44fc71ba44847bb1, 0x44835389444b9edb, 0x444563b544096e83, 0x43d0d9364312941e, 0x430ff64d42df4c36, 0x42b54cfe427c4049, 0x425312c5424aae1e, 0x41d3a62141a6eecd, 0x419b86aa419492f8, 0x40c7f31840c59650, 0x40ae96da40ae39be, 0x409d05a6400d0af6, 0x3ff88e7d3f69790d, 0x3f51c1a83f2c3f77, 0x3ed8dd393ece10cc, 0x3ec0dfd83e90aa3b, 0x3e8db5993e3ab293, 0x3dff4c233df61bd1, 0x3dc0dbda3d8d3447, 0x3d6265cd3d50943a, 0x3d322c4c3cfdb2b9, 0x3ce5a49d3ce2ee7a, 0x3cddccc13cdd704e, 0x3cd044e23cc887c5, 0x3c9385073c4c1bb4, 0x3c42f21d3bf9d105, 0x3bdfe3063b7299b2, 0x3b179e123a42a895, 0x3a37156339e9adc7, 0x39e26610393c8c5d, 0x393806f2392a442c, 0x38889dbd3880236a], fw [0x52be64b452ae5a99, 0x52a3ae1a521944d0, 0x51788fd351391bfb, 0x5129859a51028534, 0x50a607365097d257, 0x504c26c94f8fcdd4, 0x4f6f0d504f4775d2, 0x4f3208bb4f0774b5, 0x4ee823d74e6a81c4, 0x4e1c56d74ddf92fc, 0x4d54d6714d387595, 0x4d37ab444d03f275, 0x4cfedec94c30b749, 0x4be94dc74bd90a4e, 0x4bc55aad4b8b274f, 0x4b89f36c4b316255, 0x4b1e55aa4b1055c5, 0x4aaed2234a9a29b3, 0x4a395efb4a267e40, 0x4a19155e49e23a87, 0x49e060dd49c878ad, 0x49a33e13499b6d0f, 0x496f90f84950dca0, 0x492cea3748fff308, 0x48c8985248429d95, 0x481393fd471a85c3, 0x46f90a9346e1b5d3, 0x46d4341e46bb3f75, 0x4661993c4654ca93, 0x4640cd4245e94728, 0x459ac6a94595af69, 0x454d22c8453bac30], fw [0x645135d564238707, 0x640452e563b9531b, 0x639083e763773cb1, 0x631424ba62d50c89, 0x62562d7a61a5e721, 0x618cd68660daf14f, 0x60caa6a860b3731f, 0x60b315fa6060d706, 0x604f613c5fd9827e, 0x5fa8fb325f0a039c, 0x5eba9a295eb6a3bf, 0x5e92d07b5e8667b1, 0x5e6d35bb5e484dfc, 0x5d66da825ca57695, 0x5c1902a75b77db14, 0x5b5fb7fc5b46fc8a, 0x5aee35be5acfc148, 0x5acf95f65acbbd78, 0x5a8986e35a44c89a, 0x5a2575025a1def21, 0x59ee63e859d481fb, 0x597fd93e593a3a6d, 0x58f23b3958b1b250, 0x58936856586e38dd, 0x57e7334357b266ca, 0x57776c8b57381162, 0x5706c9cb56dd325c, 0x56ae429c555b39a5, 0x555a0f62554e1cee, 0x5504f9785474a823, 0x53e3a7a553e07b5f, 0x539e1b9753586511], fw [0x70bc2c627094e159, 0x70920e1b7061c20a, 0x705b33d57051c363, 0x6fefb3c36fe241c9, 0x6fce0c066fc77dd1, 0x6f6958f26f51bd01, 0x6f43a2176f2f5f95, 0x6edd2fbe6eae9856, 0x6e6d8f916e6c9cc8, 0x6e65773e6dff4a83, 0x6db57aed6d90da9a, 0x6d8ab2016d169f78, 0x6d056cce6c658988, 0x6c58a7276bf83743, 0x6bf0b1496bd6a8a8, 0x6ba201d16b2e32d3, 0x6b046e496ad9112a, 0x6aa948336a8df51e, 0x6a37705a69faf6af, 0x69c608c6699aee91, 0x69271f936915f912, 0x68daf1506851220b, 0x682766b767d91d34, 0x67c6d1446777fddc, 0x66e75e8566ddc4cf, 0x66ceeddc66a7b288, 0x6682b99366619b97, 0x66584915664a0ecb, 0x663b98c165dfd454, 0x65db9efa6588fc3a, 0x6524153664e6585f, 0x64a09f48647c044f], fw [0x7e0339747d9584e5, 0x7d8ebfaa7d7bee23, 0x7d29a3747d21ec6a, 0x7d1a785c7d02a67e, 0x7cfdf8da7c396c5a, 0x7c2ce4b97c1fe9fe, 0x7ba796147b70da9a, 0x7b4bc6d07b43f844, 0x7b20ac9b7a9017f7, 0x7a7f3a367a79929a, 0x7a663b407a4706c2, 0x79eeb89e796e1dc6, 0x790ebc477909ec70, 0x78fb9c9078e642c4, 0x78c7d088785f2800, 0x782a0a8f778d62af, 0x77409b8177179571, 0x77123ff5767514bc, 0x766ccd19766181e7, 0x76466dc176265d52, 0x76159a4575f644bd, 0x75c02fc275a819bc, 0x7596656b75864f6f, 0x75387bcc7506d0f8, 0x74bfd1cf73313c89, 0x731743c972f5a9a5, 0x72c88c54728cd81c, 0x72574ae07241dec1, 0x71d7413571d51f46, 0x71d4be8d71bd67e1, 0x714aaba97139e352, 0x71154e4870d4bf63], fw [0x898f90c48974d7e0, 0x895e06f489591dd2, 0x8943666c8908cf67, 0x887e108788671d7d, 0x8841dc9987f1ac9a, 0x877f854e87311c02, 0x872cca7d870bb650, 0x86e734ad86cd7be5, 0x86c5e0e686b30052, 0x864f4dde85f4dd3a, 0x85c714a685a0e860, 0x85654748852a08c2, 0x850f545384fb52cc, 0x84ca9b63845a2fa6, 0x842d8b2483f84b2d, 0x8399d520839409db, 0x838a787a8383552a, 0x82d62b3782a656f6, 0x828bcf5082853605, 0x8265e8e5825fa21c, 0x8235cc92822cc221, 0x8217418681f568bf, 0x81be915081aeb6a6, 0x81917c1b818df28c, 0x811b889380f8db66, 0x80a16caa80994b7c, 0x804b393580102e46, 0x7feb08fc7fda4bad, 0x7f936d167f6f98ae, 0x7f5c6c3a7f48200e, 0x7f25ee407e990956, 0x7e92383c7e522efb], fw [0x9925ccdc991358c1, 0x98c3ef4e98bd6119, 0x98781ccd9847e5e6, 0x9834179297e2be99, 0x97aafc6a970c4581, 0x96b64dd996a0d9a2, 0x9685c0579671d369, 0x9664d74c9643bebd, 0x961f1ef795e2e2ea, 0x9584db7995501834, 0x95137a1494c8eb7c, 0x94b8a5bb9486089d, 0x941f8ef69411980d, 0x940450bd9396e0a2, 0x936ae62c928e9aec, 0x926bd4e19175a9d5, 0x91264062911fb22d, 0x90192acb8fe12005, 0x8fddaf5f8f8f5b86, 0x8f7418018f1756af, 0x8f0f656b8f0d1fa2, 0x8e58eb978e3ee52f, 0x8e33c4e48e21f150, 0x8dac148e8d884846, 0x8ccd75358c98062e, 0x8bdea4928bbd0dba, 0x8b731b838b596e0d, 0x8b2097ac8aff0e8f, 0x8ae5b6e88aa86d7d, 0x8a5a3d858a4ca6f6, 0x8a4a20458a4160c0, 0x89dcce0089c18174], fw [0xa5d071b7a593044b, 0xa55aee1da4a70f20, 0xa46bd303a440f5f3, 0xa3b651e2a38bf10b, 0xa364df08a30e9f7f, 0xa2c54c1ba2b77c26, 0xa28a004ba25ee616, 0xa2520715a24de802, 0xa206d411a1ce5172, 0xa1c7c465a17e6bdd, 0xa160bd10a1589089, 0xa135c0f4a11ead00, 0xa114889ca0c37bc8, 0xa0be38dba0ac5741, 0xa085045fa03d070d, 0xa039d60b9ffc80d3, 0x9fea6c989fa1699b, 0x9ecf4b039ebc6888, 0x9eaeac4a9eaa5a47, 0x9e7ed4fc9e6f74db, 0x9e4ead829e424ee1, 0x9e15dd929df5555f, 0x9df4c5039def6734, 0x9d335f589cfe693d, 0x9c5654a79c31aeff, 0x9c0694ca9b279d2f, 0x9b15b8829ae147fd, 0x9ab669179a9b181b, 0x9a4f41679a3cf691, 0x9a33e3209a1d3de3, 0x99c33ac599bd4f5c, 0x9980183c992b7289], fw [0xb4189905b3d99e54, 0xb386d636b341e683, 0xb2fb31f0b27b2449, 0xb25ed127b245e452, 0xb239a5c5b1fa1b11, 0xb1833a50b0c9100b, 0xb0bdd534b03e2d74, 0xb0012b1eaff307d1, 0xafa8cc6baf801614, 0xaf7707b0af699f13, 0xaf5de15caf3c0637, 0xaf1b5b02aefbf966, 0xaec948a6aec0ad09, 0xae982ae0ae8b9037, 0xae2e8548ae1b9a85, 0xadd1b5a2ad47e6d8, 0xad414198acef455f, 0xacb5e4aeac8a4edf, 0xac76ef07ac12d471, 0xab6cdf03ab2e468a, 0xab1836afab0c2530, 0xaaf5db35aad24356, 0xaacac100aaae99eb, 0xaa5c6c25aa0fbd27, 0xa9eeb796a98d5a92, 0xa9060bc2a8f3c940, 0xa8c91c4fa87eb984, 0xa836acf3a7d784f7, 0xa7881b84a776b532, 0xa7727731a74689bf, 0xa6c91bb5a66d728b, 0xa6480933a61e9c20], fw [0xc55d5d93c4e9a2ac, 0xc4db5e54c4c862b9, 0xc47ce54ac46ca056, 0xc44ac737c3cbe3a2, 0xc3c62efdc3b50874, 0xc3b3b028c387d525, 0xc346c1a4c2b30ba0, 0xc246a53fc24384c8, 0xc2258cb0c21f8178, 0xc19bcd47c17087c8, 0xc14a76d8c04a20d1, 0xc034dd1dc00c227f, 0xbfb06ef7bf82016a, 0xbefaf903bec55754, 0xbec3e827bea2cf98, 0xbe5b72a8be2dcb49, 0xbde156cebcf9410b, 0xbcca00ffbcc5e3be, 0xbcbf5589bca0ff45, 0xbc223d3dbb8e15cb, 0xbb45a866bad2c3b6, 0xba269b9eb9c0b4a8, 0xb97d6af4b9181d8c, 0xb86df83bb833d824, 0xb8008590b7f80ab2, 0xb794fec5b73d4fc0, 0xb71e3facb6cc2367, 0xb699315db636a367, 0xb5c6f83ab55089d8, 0xb530e02fb4f0dc3e, 0xb4e335dab49ae496, 0xb46135efb4232ab6], fw [0xd6897b66d64845eb, 0xd641fa01d6297c8a, 0xd5e2ac96d5d08541, 0xd5c9f70cd59613a2, 0xd5416a7cd501e8bc, 0xd4f74330d498ecb4, 0xd474e28bd3f242ae, 0xd3802ed5d3610c78, 0xd33038cfd31f30e9, 0xd2fad57cd2f0aa98, 0xd2549848d10dd89f, 0xd0ba53bbd08183cb, 0xd05b0d6dcfff77f6, 0xcf51c3bfcf46a385, 0xcf403ebace890346, 0xcdd79e8ecdb3eb0f, 0xcd6439d0cd60634c, 0xcc5b4dc0cc50cfde, 0xcc4c8806cc112a87, 0xcc00a739cbacd7cf, 0xcb9cb8c4cb8a0ff4, 0xcae47090ca50ba8c, 0xca4e64d2c996efec, 0xc9450d8cc8e825c4, 0xc8e4b788c8dd5d50, 0xc897116fc863d095, 0xc84c3e5dc7e4f438, 0xc78278f4c75ff98e, 0xc719d0c1c6e11284, 0xc6ba191ac69fb8ca, 0xc67d3e46c676b011, 0xc6454c4cc6163c23], fw [0xe17e4804e14701db, 0xe110f5bfe0d1fc64, 0xe0af84b0e097a25d, 0xe081fb76e07ca7c3, 0xdf830911df7e7ff1, 0xdf45b001df1f39a3, 0xdecae924debefbd1, 0xdeb3ad0dde3fde0f, 0xdde40e29ddbaf36f, 0xdd764cfedd22e400, 0xdd14333ddd0ca1eb, 0xdc8ec353dc67c880, 0xdc2f195adc1fb037, 0xdbe5dd64db8d48b5, 0xdb62cd47db627022, 0xdb58d683db0924e9, 0xdad3b141dacde7bb, 0xdaa4882fdaa2532c, 0xda914e77da50d255, 0xda0a52f6d9f24734, 0xd9ea01f8d9c634c8, 0xd9b95dc4d9841dcd, 0xd97ebc50d969f451, 0xd951c343d9344d78, 0xd9129108d8fbf6ca, 0xd8c8cc97d8c6d47b, 0xd8ae8f75d8894a0a, 0xd883d0fdd82d0325, 0xd8085c75d8055081, 0xd7eb33f4d79d26e2, 0xd77b9ab6d7212eda, 0xd71dbb8cd6d7793c], fw [0xefe4fd2eefd4454a, 0xefd35520ef7c0da5, 0xef3d4605ef16ae99, 0xeeeb9464ee620e3d, 0xee5e7e30edf36d34, 0xedddf245ed77e67c, 0xecf3fdadecdea6dd, 0xec2a787eec069c34, 0xeba8eee8eb218b93, 0xeafb8666eaf4905d, 0xeac60ea0ea9f0deb, 0xea75b27aea00a4fe, 0xe9fa16c9e9a559d5, 0xe9a1dba8e9916e8c, 0xe9667f62e94cf39d, 0xe9355993e92a0fbb, 0xe8c7e284e8355149, 0xe8329e73e7e6f703, 0xe7b254d6e7a0755e, 0xe7331d59e6c1f40d, 0xe645448de62e3e09, 0xe6009172e5ae4ae8, 0xe59ba572e581bd15, 0xe5623ad0e55c8d9c, 0xe52eb833e4e8ec71, 0xe4e6ca82e4e03c4d, 0xe4c5a941e494b177, 0xe40e8589e40b3ffc, 0xe3b0647ae37aa9d5, 0xe337992ae2b3f040, 0xe2445b0be1e6a33b, 0xe1b4d6cee1a75a99], fw [0xfe83032efe67d9ce, 0xfdfbe9e3fdfa1b6c, 0xfde9b3effddeccb5, 0xfdb139b0fd7658ec, 0xfd26dfd9fcd3d000, 0xfcaf7fe1fbb0b3c5, 0xfb680df3fb63b293, 0xfb307c29fa7f2f59, 0xfa5d6a64fa5776cb, 0xfa42c73ef9cc57c0, 0xf8d13e1cf8c4fd67, 0xf8c4d134f8b2939c, 0xf8781c19f829caa3, 0xf7a7f0b3f79c8f52, 0xf6f6caa9f6b66d70, 0xf6b45d85f6ab6b38, 0xf6894350f665f41b, 0xf6130849f5cfcab1, 0xf5a2c3c1f528ecc2, 0xf50970c3f4ad4a45, 0xf49c5959f484c721, 0xf4823010f44f136e, 0xf3c66d33f3aaf6b8, 0xf37aaa5ff3469dd4, 0xf3438085f2e1806d, 0xf2b5c70af21a3880, 0xf1aab492f1a0b0b4, 0xf1669f3cf13f8a94, 0xf12a591af1189b6e, 0xf110dc0ff0df6c39, 0xf0659170f0506f1e, 0xf04c3d05f008f5e2], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffee1277ffe17d39, 0xffaead4cff828f20, 0xff0edd40fed005b6]]
def HTl8 : List ℕ := [fw [0xe4e6ca82e4e03c4d, 0xe17e4804e110f5bf, 0xdeb3ad0dde3fde0f, 0xdb62cd47d9b95dc4, 0xd969f451d3610c78, 0xc44ac737c04a20d1, 0xbefaf903b794fec5, 0xb5c6f83ab3d99e54, 0xb27b2449a836acf3, 0xa46bd303a364df08, 0xa114889ca085045f, 0x9e4ead829e15dd92, 0x9def673497e2be99, 0x9411980d8a5a3d85, 0x88671d7d842d8b24, 0x828536057e522efb, 0x7d9584e57cfdf8da, 0x7506d0f86d90da9a, 0x69c608c6699aee91, 0x6658491563773cb1, 0x5eba9a295b46fc8a, 0x5893685653e3a7a5, 0x4ddf92fc4d03f275, 0x4aaed223481393fd, 0x40c596503f69790d, 0x3df61bd13d6265cd, 0x3bf9d10537cbca21, 0x250bc6521ae93038, 0x1959b47418a4af8c, 0x15d6f75c13d52709, 0xf67ffe80c250402, 0xbcf0c5a02a106c7], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfa42c73ef8b2939c, 0xf528ecc2f3aaf6b8, 0xed77e67cea9f0deb]]
def NB : ℕ → ℕ
  | 3 => 1
  | 4 => 1
  | 5 => 7
  | 6 => 24
  | 7 => 19
  | 8 => 2
  | _ => 0
def HB : ℕ → ℕ
  | 3 => 0x5fa8e6e1
  | 4 => 0x74019b9
  | 5 => fw [0xec14eb3d, 0xcb9672c1a820267e, 0x7dd0bd2f557a9599, 0x2ec7208502941a12]
  | 6 => fw [0xf8039056ecff7990, 0xe35bf6add717a1ef, 0xca38a1d6be9c0439, 0xb448cb61a7c58567, 0x98f555ee8e8183bf, 0x832bdf0c7b20ac9b, 0x7118169e6744d03d, 0x5d961b015401fe53, 0x4915088f3d6265cd, 0x31d4a7a825d4a69a, 0x1bb3c8f61206dfda, 0x993a309001aab86]
  | 7 => fw [0xfed005b6, 0xf008f5e2e1a75a99, 0xd6d7793cc6163c23, 0xb4232ab6a61e9c20, 0x992b728989c18174, 0x7e522efb70d4bf63, 0x647c044f53586511, 0x453bac303880236a, 0x28d6a8b81a99c6c5, 0xdb7c3550014a175]
  | 8 => 0xea9f0deb02a106c7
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
def PTl3 : List ℕ := [fw [0x24330001, 0x1204000b23200133, 0x3100152030004331]]
def PTl4 : List ℕ := [fw [0xd340, 0x12431200ac20300, 0x7b221014d230002b, 0x20300412300069b1, 0x2015925000362200, 0x69b0200aa332006, 0x9a32002f230003c2, 0x1000a3210013243, 0x1a331004632300, 0x3932300343340050, 0x340003e34000d520, 0x40015323005b3200, 0x12323000a332010, 0x8321005023200043, 0x2300ffb03015e221, 0x3b330006900000, 0xb5314002a3500083, 0x340019c350001e33, 0x1009823101213120, 0x9720500ffa43003, 0xb252001d34300283, 0x1200222240038242]]
def PTl5 : List ℕ := [fw [0xc4362042020400, 0x8521600bb34201cc, 0xa4201c7a51026521, 0x3021735004873130, 0xa5341012032401c, 0x3253046d31201ff3, 0x510186a410367721, 0x81341000332000, 0x7d34100793410367, 0xb020068221031534, 0x2cf21204922030, 0x7f202031b205003, 0x934301ba36000323, 0x43003722101da221, 0x2833200ff22403, 0x5f221001930403b2, 0x205028422303aa33, 0x1019d350019c3200, 0x8221005b30203f, 0x3321018b35102512, 0x130357a520254213, 0x55000005b30301, 0xc220404d733001e6, 0x32103a4350014e32, 0x1027530301952010, 0x14c3610381331041, 0xb26001f531501423, 0x51031422101cd302], fw [0x342360033336103, 0x30350003422000f7, 0x360009f314002322, 0x16d331000a3020, 0x70232018121000e, 0x230400ff33000303, 0x12006c2210005220, 0x32736002ce20400, 0x87315015b362016a, 0x321015332101cc25, 0x88330005b3310, 0x2ab36004d932101f, 0x1a52016a35003ba2, 0x30025da5100c4352, 0x2f820501c431201, 0x2f32101e22210004, 0x21402ac33000c332, 0x273302029f3600, 0x16130300a131001b, 0xf212008736103f0b, 0x200065203045e204, 0x217242033820401, 0xa730101622600367, 0xa5201db203014a30, 0x301f1a4102553600, 0x20920301b1332015, 0xd301007e20104473, 0x1500cd3410056321], fw [0x190201008231302, 0x1b33100783340070, 0x314016a224006f32, 0x50186a31005e3450, 0x5b334013874000e, 0x726002f7260003b3, 0x2600303130020314, 0x475313002933102, 0x4832302a5b120227, 0x24102c726002c326, 0xa32103373600, 0x9312015b324008, 0x2b12004421200043, 0x2305f12200298303, 0x252221029726003, 0xb735002152230203, 0x313042a351000431, 0x201c7b0202ad3210, 0x603030004302038, 0xf360035636000673, 0x32042a36101ce321, 0x114221003726003, 0x48331010a315015b, 0x35201c7712036935, 0x3030a30300d63200, 0x25b331004834001b, 0x235403af204037b3, 0x4100e13410400221], fw [0x138340002d21302, 0x96313024a3410169, 0x3150159221016832, 0x4016531400772210, 0x852150246203015, 0x63130279321005e2, 0x210263313038e224, 0x1e7a41027022101, 0x49324015b3210082, 0xb130181214013932, 0x50223243033e2030, 0x157221003422100e, 0xe22402d536004083, 0x21001421204a0351, 0x11e32301ce30400, 0xee231044c2210005, 0x22100fc314010b32, 0x402d230402de3430, 0xfe346011434301c, 0xca50028b321050e3, 0x5100f43250018361, 0x9302045a36200, 0xcb36000383310033, 0x320042522100bf32, 0x400c933204562150, 0x18435004bd314042, 0xe331009931400a73, 0x2401b2221025e350], fw [0x17c331024332403, 0x8a3210362210008e, 0x3500181215016bb0, 0x1006033401f1a310, 0xf53300385313013, 0x8b40000632404233, 0x3200eb2210008201, 0x1d5314020233201, 0x86b020186a52008e, 0x3600055b02017ea1, 0x300b9220008f2500, 0x43b20300ab221016, 0xbb03016ba5300da3, 0x320138b430139243, 0x12032101f432100, 0x45321052b24201e8, 0x3120000323024622, 0x1834101113040, 0xb2213000b212013, 0x8a53002f23000183, 0x510085232017d332, 0x1bc31401e7a3105, 0xb931400852100435, 0x260019f36001a631, 0x400c5243019c3240, 0x2c32210599314043, 0xb204018732100a13, 0x120005242012b315], fw [0x14231300f921402, 0x8235100b03600190, 0x30200a3360020623, 0x2025036000303010, 0x30d315013e313002, 0x5303008d35200203, 0x100c03500258320, 0x2ed315005d35200, 0x5733100c5310004e, 0x31201a7332000d30, 0x102c6335057c3020, 0x40351003e321016, 0xa360008332300243, 0x6102a331501e9360, 0x1e351027634000, 0x7c324029b33401cc, 0xb120015312040530, 0x3004a30300053010, 0xe35100e1301028, 0x931501083020138b, 0x302393500002361, 0x352011b31202, 0x5db0302773140185, 0x2020224350047834, 0x3006031301792130, 0x58e252003630300f, 0x9220021335003b43, 0x40018b243024d323], fw [0x29c232031d30400, 0x55a5005422050008, 0x203017b301032221, 0x4055a34305593430, 0x322150370212010, 0x6331037832404693, 0x3000993010009301, 0x36631200ab20401, 0xcc650016a304045e, 0x232013d321034b31, 0x5008521400ec2050, 0x8e304028434000c, 0x5351007a202025db, 0x100bf3200424210]]
def PTl6 : List ℕ := [fw [0x228a60029332100, 0xa020401a830503b1, 0x227029c20400cf22, 0x10025730016ff020, 0x2be231042e205020, 0x6713002500002122, 0x21008a3210066b51, 0x22eb13030220400, 0xf83620020000019d, 0x214001f000016b30, 0x4014f32100d73400, 0x3bf20402b623102d, 0xf312016f401031f2, 0x50219206022eb14, 0x42216009122102, 0x3a33203f7a600107, 0x203003b31200cc35, 0x3ddb0300ca3300, 0x37c1000225b61019, 0xea23008820402b63, 0x1402453600440370, 0xb8221013921201, 0xf7713002f32101f9, 0x22100c434001f421, 0x3037cf4000283210, 0x231a6201db714041, 0x4a6001f52210225b, 0x20170b60007b223], fw [0x22fb52022634002, 0xb9b600056303007e, 0x2150055332026bb6, 0x10289a2304822050, 0x1523300287a24002, 0x8304003a23000903, 0x6000af321022d220, 0x30b34100be20403, 0xb3160185304015f, 0x20303a4360001022, 0x101b126001143610, 0x4f315016ff4000d, 0x6713027f204010d2, 0x50277a2300d6a52, 0x399204008920503, 0x6630302a2b510311, 0x21403fe204027a76, 0x1010a330010a3620, 0x16fe40022f202012, 0x4360003e304043c3, 0x60005f230034e312, 0xba3120241b2302, 0xdb33000a12030105, 0x372030420400d922, 0x10098206002d0000, 0x86370016fe54022, 0x221002b00003bf2, 0x6042230400a2231], fw [0x1a24202c420400, 0x2831400042070372, 0x6300014202002734, 0x102db30603bc2040, 0x1e8204025e360002, 0x634100243140066b, 0x4103202030013241, 0x127604005921602, 0x6935000e9205016f, 0xf500289b13018a32, 0x10287b1402463240, 0x1a3410027205034, 0x321303bd63503353, 0x30026d203006e000, 0x16321029c20600, 0xf5204025e3300065, 0x30203972060289b1, 0x4002e22102943120, 0x660000277b63013, 0x936000a723000d92, 0x30296a240453204, 0xb331200d6a6104, 0x713300027221038b, 0x63003c83600277b6, 0x102c722102967610, 0x215a130004343005, 0x7000000333201db2, 0x300273b63047d204], fw [0x238a62009820700, 0x843050173b5000d9, 0x206030d204005a31, 0x4000037001f92030, 0x4403600239205035, 0xd34102cc31201f22, 0x4035d3160407205, 0x2b604017637002, 0x3c20600d83120289, 0x7140440340010e20, 0x3010933001353120, 0x59217026f306027, 0xa751006e64000d6a, 0x41004534300b3330, 0x2caa6303da20500, 0x4221000950000232, 0x207003f34100d6b0, 0x1003e31401293050, 0x150620002a341003, 0xa331037034004013, 0x20167360002a301, 0x3ed33000b820502, 0xa2b1401383040013, 0x24002f9205008ea6, 0x1692300296b310, 0x17436000ce225033, 0x3150288221011d2, 0x5000e02030228603], fw [0x3ce230004cb0303, 0x12370027ab13015f, 0x20700d6b51041722, 0x6034620402ed3500, 0x3cd3300483205002, 0x2321031633002da3, 0x26024f3500206603, 0xdf000026ba2302, 0x3631300c72210084, 0x3410045330024e30, 0x400d600000073400, 0x2cd203005921501c, 0x3205012932100773, 0x100c1221019b330, 0x265205043f33201, 0x2b321007e2100196, 0x360037d214014c33, 0x11305016e2120, 0x1692210244204018, 0xb360047b340006d3, 0x2100d6a5102cab23, 0x13f313042e20601, 0xdb604037823001f0, 0x2210296751006333, 0x200a922101753300, 0x2933250037321033, 0xf20401e020301853, 0x60023220401da321], fw [0x45340016fa5000, 0xcc35400ca33100de, 0x22700db21703ec20, 0x503f760402052050, 0x2a2a23000c221017, 0x7312014420300fe2, 0x400c434202cc325, 0x38833000c134100, 0xc033102a520401d5, 0x350037ce50002073, 0x602a021201030000, 0x44a370029f240004, 0x3304022f602003a3, 0x40296a23000b310, 0x6ea40002933000, 0xb43320296b1401c7, 0x330021e340006f20, 0x6030132500642030, 0x3d3340008432001f, 0x4330027c305033ba, 0x6000b7204017d313, 0x10720503a534003, 0x1720400de22600a3, 0x3430287a23039e34, 0x10273a1200ec0000, 0x2f2221039e315030, 0xe34001b3360007b2, 0x3016e20700b7221], fw [0x1e0260010610100, 0xfd313006b73101d6, 0x320002063403f220, 0x401dd32000db2150, 0x37b35003c7b60003, 0x4321027f23001d72, 0x6003683700277706, 0xcd313039720500, 0xe7230028d3240059, 0x23200577250394b4, 0x1004535000ea3540, 0x1aa70601a9330022, 0xb20300e223000422, 0x170147314025f204, 0x3c763002f532500, 0xd524100d3242009f, 0x20501bb26000b231, 0x2032134001572050, 0x37b34000e234301e, 0x621201c223203432, 0x400df32102e5325, 0x26e33001f020501, 0x2700000592140459, 0x225000a201019520, 0x4005234000903400, 0x1e935100d3341016, 0x4603001630500c03, 0x4000cf3540004201], fw [0x2331011f23203, 0x1e20404062210254, 0x36004072060310a6, 0x3021920501862230, 0x12a3240129341014, 0x8330009572601162, 0x31024c3300264204, 0x3bf207001534001, 0x21354024336000f9, 0x2150090370003c24, 0x131220016f6010, 0x4d360026e340005, 0xd204006675102422, 0x60030c3050103b14, 0xb0210007e21601, 0x19321022630500d6, 0x101046a270023b36, 0x200f523001cd2210, 0x38ba64010b321018, 0x1220003c31201e56, 0x40034320019b320, 0x20b60037ce3000, 0x2d623037cb0200b1, 0x3600279204014a22, 0x102da32002253600, 0x4192240003301004, 0xcb02004e243028f3, 0x400ee2310378204], fw [0xac312020b20500, 0xa9313016e204028d, 0x3620014205034660, 0x4016033200e22210, 0x1932400092340016, 0xe205016e20601483, 0x5000b82060404214, 0x200203035530501, 0xe021201583430293, 0x320000522000db21, 0x4028960402263600, 0x1d5b5000aa302034, 0x6a04027b370014f3, 0x43012a3400312360, 0x2ed340013c25103, 0x7f302025e34002ef, 0xb03029c20702cb33, 0x1dba30006e6230, 0x258a12033123003b, 0xb20303e920503972, 0x402342040464230, 0x6b634023220503, 0xc830503bb20403c8, 0x370009035000d232, 0x1003c3300258a130, 0x3df73001ee221038, 0xbb1403b820301363, 0x4301a83400134332], fw [0x9f20702f134000, 0x14212043a30302ab, 0x36001b334002ed36, 0x2aa36200ec7320, 0x212206022fa02005, 0x52310025621008d2, 0x3022b2060272260, 0x2da352010931202, 0x18a6101133500197, 0x305047834100f921, 0x4023da0400d92070, 0x18e232035621202a, 0xc206017933100d43, 0x300052320023c203, 0x27a721025d22103, 0xdd360027ab14029d, 0x36200cf20700df72, 0x10096635000d3400, 0x1652510095624017, 0x13310095a0502973, 0x300206a60008a240, 0x40e340015d22100, 0x3a33202ff3240293, 0x3300096b0500d173, 0x2036e304014d2030, 0x37c500031235000e, 0xf32101f7a6003202, 0x4021a22100c9736], fw [0x2df370017a22001, 0xf7602002332103c5, 0x305019f231001831, 0x400a433001322140, 0x25d205047a33002f, 0x4340011035003272, 0x402073210473b04, 0x36e32102caa6003, 0x7b370019324102b9, 0x63000823210238a6, 0x45c302009f2060, 0x1333300238203016, 0x4a600084340019f3, 0x320301342026bb60, 0xc9634001632001, 0x3b1303dfb5000d2, 0x22401c6206019833, 0x10372a340414b030, 0x225b6002c336202f, 0xa342007022102087, 0x500c82040221312, 0x24f340039130402, 0x2fa600183231016f, 0xe31033870600f673, 0x10095a0602902120, 0x6320029673100a, 0xf25000dfb2100bd3, 0x21014521200f5260], fw [0x4e315002b70101, 0x3624048320401a9, 0x3210174304013f30, 0x301823040066b500, 0x17a23000ff623003, 0xa314009a24003373, 0x5003073400346a60, 0x20b20603b3a6000, 0x1f706010b3040048, 0x321029b330021a24, 0xf663503da2040, 0x13a3300171230003, 0xa31203a620503972, 0x70035314003e321, 0x3231402fc37000, 0x5d22101c52300352, 0x20500ec6340095a0, 0x3000420400422140, 0x3e530501b1221020, 0x52040025720037ce, 0x40018f3210000360, 0x394a63037cf5001, 0xc2210024cb300127, 0x725008f203001a31, 0x500183130430b030, 0x98203015424002e, 0x1372037cf0202020, 0x283221038ba63], fw [0x22e604019a31201, 0x9d23104233020047, 0x22103ddb6002efa5, 0x1010133000442400, 0x1d3150075313014, 0x5205045d20401707, 0x1600723130127623, 0x3cb33002b020503, 0x7ce0202cf220020b, 0x2070060324008f21, 0x3016f10103386030, 0x22b2070269340032, 0x6370024800000793, 0x320085204007e214, 0x180204044a30601, 0x5c221013a331014e, 0x32000f6a01015720, 0x60060321007b2210, 0x22220703c4205005, 0xe31300a020500333, 0x1005c3140376324, 0x3030100fc20401, 0x5b731032720301df, 0x330003a231015572, 0x1012a321022f6010, 0x18c32100e7221003, 0x9205041a33001507, 0x2100352210053312], fw [0x411a63018b22103, 0x6204017930400aa, 0x3150025a63031720, 0x5018d32400ac3200, 0x1fa23004cb01015, 0x5a600096b040127a, 0x401d3305012d206, 0x15b635021a24200, 0xb1330009b31501a8, 0x37000b13050066a3, 0x2015562301272040, 0x2027050017221032, 0x420400cf20300983, 0x4600fd312020f212, 0x1212060025a6000, 0xb132103e22600009, 0x3700084315004720, 0x3001722000253200, 0x1f6040095a0200b, 0x2320348360014d2, 0x2102e22320089346, 0x287630008431601, 0xbc34000472040129, 0x340004ca41031230, 0x4002d73003c83040, 0x10220602a320500c, 0x9b60006f22101ef2, 0x2102fd25003c1330], fw [0x42215003c30200, 0x57a6302592410138, 0x321002bb1300d233, 0x500d033502522310, 0x8430603f6302037, 0xc50500ec21303813, 0x400a6330004ca63, 0x47fb0300c432100, 0xc833500c1315020c, 0xb0100c0314037637, 0x2002720404362240, 0x7232001fb63007, 0x92050190312026e3, 0x50000035000b4320, 0x2efa60035820402, 0x4f360002e2030020, 0xb64001fb6403e537, 0x294303042c2300, 0xbc335037b360006, 0x7360036636201736, 0x10000420601d2a60, 0x170613036433002, 0x192070177215041a, 0x34002ed370038f33, 0x11433200aa3120, 0x15360036036200a, 0xe305001020400b13, 0x1500ae312000c231], fw [0x1e9a3001a420600, 0x7fb63007f7060184, 0x332013b330019734, 0x37c10100e92120, 0x5a204005823203b, 0xe240007fb6404403, 0x500067304037ca41, 0x96a2401c621400, 0x8432102b0207025e, 0x35001c0212008ea6, 0x301ff721043e2050, 0xd6a420053202000, 0x4221006eb53007c3, 0x21023da05006bb14, 0xf52700066b5201, 0x6d221044a340007f, 0xa2300a7204000a22, 0x1001d31400f33140, 0x6ba6001ada13022, 0xa3050310630004cb, 0x23037c1030320205, 0x3bf20502b120702, 0xb0206019e63403bc, 0x205047430403c020, 0x200ae340004cb210, 0x1452030392372001, 0x92040447a61005e2, 0x2000d3315004f332], fw [0x21fa6000dfa6303, 0x52200265221037c, 0xf53002da62010b30, 0x500e722001363210, 0x37ce3200d6b0300d, 0x6a630000310005c3, 0x4300d4320014e316, 0xac350001722401, 0x7371301cf2050009, 0x36003dd76001b520, 0x40025a6203f63400, 0x46332103f5330014, 0x533503f43300020a, 0x23023d7260480304, 0x367204031637000, 0x892210025b20021c, 0x321034b240006531, 0x200d92040095b630, 0x3f332013131300b, 0xd360022870500923, 0x300086350008eb23, 0xcf2040095b6402, 0x58620025b2310282, 0x206037ce51004f30, 0x103ab30303e53400, 0x269370016fe01008, 0xeb21001630401203, 0x14011e31400b9204], fw [0x103a6300d833000, 0xecb2400e821200ce, 0x243018d325017931, 0x203d120700482230, 0x4624002cab03024, 0xe360008f212000c2, 0x300270216019c340, 0x29c205032834001, 0xd3340042e20700e9, 0x20400dfb1300f6a2, 0x40124340018d3310, 0x57a6201d1231023, 0x2206037ce42016d3, 0x24015f2040029320, 0xca3400359b0302, 0x2d2430262331021e, 0x3300066a60016ff3, 0x10144204016ff410, 0x81221002e223013, 0x122500d6b0201df3, 0x1201072040162315, 0x96710016b33102, 0x22203037cf1202ea, 0x24100c9b64000935, 0x16331504737300, 0x3b3020447b50015, 0xe3150131243015c3, 0x1502ba360008e721], fw [0x4d321037c10401, 0x3837000113040096, 0xa23006c321018332, 0x1027362300ae3020, 0x43062301c320600c, 0x233000d6b61022a3, 0x4017622403d9205, 0x37cf42019831402, 0x17230012d20303b2, 0xb500003314027c30, 0x401dbb1201c32070, 0x226370004c30202f, 0x321033f20300e82, 0x13011824000ce221, 0x19831502db31204, 0x10321017623100ac, 0x33000f6b14024d33, 0x33533101243500, 0xffb6301ca330044, 0xb2600332230037cf, 0x30018d31501e2270, 0xf6b15009e31304, 0x7a340043835001c3, 0x2040173b41010131, 0x2006ea62020cb500, 0x3e1207006ba63028, 0xe73102e1320029d3, 0x12023d6240317206], fw [0xd163000ea35000, 0x17330007a2100150, 0xb13032720500d1a6, 0x3001e230015bb150, 0xb92210173a63015, 0x5b13001e22002cab, 0x20086340016fa52, 0xfd30400c9a2300, 0x221001633310225, 0xb62021862000c820, 0x204403300066b310, 0x636000af223005, 0x7a1201d3312018a3, 0x60023da020026240, 0x236000d834004, 0x720700fe205042e, 0x20403bc20701c733, 0x1027f205015ba240, 0x411a60002d720043, 0x230401473320150a, 0x63030b371028e634, 0x31b205025c20501, 0xa83060241a5101ca, 0x3120430a51003623, 0x22ea2103163400, 0x1c7321026f340009, 0xb34000ea32102b97, 0x360119b1301c7343], fw [0x4ca60030225004, 0x7e304019b34303b1, 0x2200103a62004d36, 0x20241a41021d3160, 0x863600022210016, 0xfe02027aa02010e2, 0x6047e3300473b05, 0x1c301026f30500, 0xf6a23030b315006e, 0x72103dd740000420, 0x5016f403019c3500, 0x30c340016332501c, 0x7320009f2040173b, 0x53000930400eca13, 0x1f7313016f50001, 0x2222102ef7200043, 0x3600199330000721, 0x923002dc2200, 0x16f1050065340005, 0xa2050205230016ff, 0x1037a2410127721, 0x22020303dd75000, 0xaa30500f4340016f, 0xf3003bc20601e5a6, 0x11334001ed3340, 0x2dd2040013210021, 0xf6030056325036f3, 0x2015bb14004f341], fw [0x270214020734000, 0x2c321029663000aa, 0x3400316360034934, 0x2005b210044a3050, 0xb6340003a301008, 0x36001aab6100cc3, 0x40019b3210056312, 0x54301016ff1200, 0x42232031e2030024, 0x3210203205032931, 0x2007b36101f7b410, 0x3e120401aab6303e, 0x1205021920401f7a, 0x4103e12060136241, 0x1243700127a6200, 0x4630103d12040081, 0x20603d120503d120, 0x60218b4203e53060, 0x663510355340018, 0x9203018a304003e2, 0x10019eb14004c702, 0x33b732003830103, 0x20260000b3210018, 0x3010316350022e31, 0x4016ff5203283500, 0x2a2a21035220401a, 0xaa21018e21403623, 0x2000b43300323207], fw [0xe52030208a6302, 0x31b0301e5b1400b5, 0x3500335304013835, 0x1923001cd2050, 0x7e2320066a42024, 0xf33001d5b53006a2, 0x40027e3150360303, 0x28931401dbb1402, 0x88331006e240016a, 0x34002dd203013b34, 0x33b6310173a210, 0x29234002d627000a, 0x23600002312009e3, 0x6000db210001d332, 0x15ba23009673001, 0xe9a620160330035d, 0x3150056324013836, 0x44524001293060, 0x150a6201e5a63007, 0x73410180250008b2, 0x10021b3300074210, 0x97360009136002, 0x2fa42004ca51046c, 0x330016fe3000b233, 0x4e26201d5a630, 0x4072040327206014, 0x3340016fe5104532, 0x500be2030360312], fw [0x196312016fe5300e, 0x7240022ea23024e3, 0x500de3700178330, 0x24e370033734000, 0xa205031b20400b3, 0x3400200204002430, 0x4000c20201ee2050, 0x45624000e2240018, 0xc24101ae223034f3, 0x30018b3200091252, 0x208b5100ce36001, 0xf7b130066a6100ac, 0x340021e37001e620, 0x4014923201df3260, 0x1712040030204021, 0x8a63008421003172, 0x701b8315016fe52, 0x12321035462302, 0x88203005e2430000, 0x340024632501e9b5, 0x2003920401e5b130, 0x1993400377206026, 0x936000f520500c52, 0x400173a61001e221]]
def PTl7 : List ℕ := [fw [0x3cb60000ce6200, 0x35a500014a710011, 0xa500008b60000470, 0x500127040016e140, 0x2a1000002000000, 0x4603001872100377, 0x2600010000005721, 0xee52000ef6100, 0x19221000ee42001f, 0x2030027730000a50, 0x1000ce52000cf610, 0x26b70001a221000, 0xce42000ae120016e, 0x12001f6060041204, 0x2b203000bb3100, 0x127300007b300034, 0xb500014b60003570, 0x3003672000356240, 0x116060014604002, 0x1b600041605000ae, 0x520012a30000af16, 0xb5000, 0x41000005704000a, 0xe42000ef530008a7, 0x3cb3000406040, 0x346210015a72000, 0xcf60001bb0300336, 0x310006a700017a50], fw [0x41203002ba0400, 0xa10300070000042, 0xf30002b6060005b0, 0x3000600000297400, 0xba21003f100000, 0xb6210023604003e7, 0x15000e1040016f03, 0xef50002a32100, 0xb600016e150007, 0x3040026704000500, 0xd1040008a500, 0x42b020019a60000, 0xef62000c10400421, 0xb7030036624, 0x1703003d73600, 0x4000003c7360035, 0xa20000cf620041a0, 0x50040a04001d2210, 0x1ba720016f63002, 0x1721003b726000e5, 0x6001f605001e603, 0x7b05003a73600, 0x42e02001a2300031, 0xb50000a104002860, 0x3000ee6200030000, 0x16f62000c506001, 0x6040008a40002ba, 0x70039101000af12], fw [0xa106001b10000, 0x16e50003f4050012, 0xb600020a71000ef6, 0xaf140016f160, 0x27a40003e612000, 0xc5000017a51001ea, 0x7100090000023a03, 0xee63003d60600, 0x26b300017a71001c, 0x1000010607000af5, 0x60000a500035a700, 0xae630006a20000, 0x5716001aa71003d6, 0x310001b70001d705, 0x10705003c63200, 0x1b40001f607002e, 0xb60002ab40000e10, 0x3003ff65003b6200, 0x2b207001c321000, 0xd1030001a400022a, 0x60003a6340009605, 0x8b50002733000, 0x16f530000b100011, 0x604000ae13003ff5, 0x40013705003cb400, 0x9604001ab60004, 0x1607001e10000080, 0xaf500037623], fw [0xa000001d70400, 0x1aa3000057050000, 0xb200045b200041a0, 0x7004240400236060, 0x93700009100001, 0x9a610000716000af, 0x20001da03003a603, 0xae20001a62100, 0x1603000ea600016, 0x104000ce530033b7, 0x2ab500019b410, 0x196210021b21001, 0xf603000e101001a7, 0x14000d1060000b70, 0x1b304004163500, 0xc101002b6030041, 0xa060041604000ef6, 0x40017a610019a510, 0x427500030604001, 0x65010033b60003fe, 0x600029340003f505, 0xcf64004063500, 0x13a70000ce430016, 0x4000019a21002b20, 0x4003f406000ef510, 0xee130017b41000, 0xce13002060300347, 0x6000cf51001aa21], fw [0xba40001c70300, 0xe105000ae53001f, 0x1000002603000061, 0x30042e60000d1050, 0xce500019a31000, 0xc105003d1000041a, 0x40003737003da50, 0x41603002e73000, 0x19b610005b100016, 0xe13000ce23002b60, 0x70006a50002e3210, 0xe0000002100001, 0x7a60001d621000af, 0x60000cf530002721, 0x15a50000172600, 0x2a721000d000000d, 0x710003ea60000c00, 0x2eb4000077040, 0x2704000a105000, 0x8b03000760400161, 0x30045a500030100, 0x42f02000810000, 0x2b50000b0000023, 0x60700425040017a3, 0x10027b600035b700, 0x2ca030042406001, 0xd60500123210017b, 0x610005a710000b40], fw [0x1eb500045a7000, 0x2a50002b6040031, 0x100000e501000b60, 0x60016e52001aa700, 0x36310034603004, 0x2e30000420400236, 0x5000c5010023203, 0xc321001970400, 0x42f50000f7060002, 0x624000e5030016f3, 0x2000f60600016230, 0x16106000ee53002, 0xe3300007731001c7, 0x70013603001a101, 0x34b70000672600, 0xf7020016f060009, 0x360000a100002070, 0x3001aa610016f140, 0x1bb50001b303000, 0xa50600257100016e, 0x420006a300035204, 0xce03000573600, 0x100000016e620033, 0x1000016f56000ba7, 0x16e6300077300, 0x406030002b62004, 0x5b70000a5030045b, 0x500027b30000d720], fw [0xc4030001b2000, 0xa40300401000017, 0xb51000fa70002973, 0x12b05001c7210, 0x2ca02003da70002, 0xda50002ea40000a1, 0x2000af400016105, 0xe4010042f4000, 0x11221000a4020017, 0x10203002161, 0x300056060045a300, 0xc4010014704001, 0x6f5200086200045a, 0x400029b600016000, 0x1b704000930400, 0x35a0400076050007, 0x6350019a700022a5, 0x1272100306060, 0x66240003704000, 0xb6030029b40000a4, 0x600150000019a30, 0x16e02001fa0400, 0x9731000ce400005, 0x6350042e400014b2, 0x1003c1000041a030, 0x1da210004614000, 0x8760000f6040013a, 0x600016500002db40], fw [0x35203001c60500, 0x1b703000d716000d, 0x1020010606000af5, 0x40002a60000c7210, 0xc103003ff03002, 0xaa510027b500026b, 0x50000c100003ff40, 0x21704000ef4300, 0x27230019a410016, 0xf02001c000000832, 0x100165060034b400, 0x1ab510012330001, 0xa614002410300027, 0x3000e4030019b51, 0x7a710001a5000, 0xe500001d604000a, 0x726000ee03001b00, 0x1a000000cf430, 0x165030014231000, 0xe102001d60600343, 0x200016e53002a730, 0x2e721000d10100, 0xaf43000e4020018, 0x1000017a41001900, 0xc10200096350, 0x1cb21002e100001, 0x1a700003706002d6, 0x30000c4020001a70], fw [0xaf10001f00000, 0x1832100425000008, 0x7230007b040002b5, 0x20005321000f6020, 0x28a700016406000, 0x2b70000460400107, 0x600022210024105, 0x1a332001670600, 0x10737000a405000e, 0xf650007a30001310, 0x2a33000201000, 0x5605000a623000, 0x9b700006b30000cf, 0x650026a61000ef54, 0x293300022a4000, 0x5706003fe020034, 0xa70000af30000370, 0x7000231400047130, 0x236030004221003, 0x47200005614000cf, 0x540035604001d000, 0x14b30000f72600, 0x2eb30002d230000a, 0xf1500036050017a4, 0x1d203000ee400, 0xe7210012100003, 0xf5000002b60003d2, 0x300171000035b20], fw [0x7100001870700, 0x11a0400046060010, 0x6340009321001bb7, 0x2300000032030, 0xa720016403000, 0xe50500102210016f, 0x420011621002ba05, 0x406060022a7000, 0x1473600106030003, 0x204000e406000ae4, 0xc505003fe400, 0x251050004b51002, 0x9b70000d50000227, 0x20000c4060016100, 0x3cb700045a6000, 0x16f40002eb210035, 0xa030021000001360, 0x5000322100164020, 0x1e703000e405000, 0xf62400097040031b, 0x30002ab600041606, 0x6a600016e0600, 0x23100000e6230013, 0x731000c4050012b0, 0x4002d221000a5050, 0x12731001c603002, 0xeb70000d613000ef, 0x40001a2310020000], fw [0x4a730002b1300, 0x197320001b61003d, 0x6030016e40002b20, 0x5002600000356030, 0x2b140001b63003, 0x5a6000047040030a, 0x700028b720016f15, 0x10605001873700, 0x34a200017b600014, 0x6310008b210003a2, 0x4001e7060015a700, 0x250000018705001, 0x2b300016f54000ab, 0x600015a400002a73, 0x177370001a7100, 0x8a41002b706002d, 0x1000000b62002410, 0x40034b2000136350, 0x93150018704000, 0x5a7200126350008a, 0x6000161020000b63, 0x30605001f20400, 0x8b420022b600022, 0x730003d604000933, 0x272400093050, 0x307050024000003, 0xaa700016f430019b, 0x600016e320011704], fw [0x8b610006b6300, 0x2ab210018635002d, 0x7b15003ff5, 0x6b64002c0000, 0x165050005b64001, 0x11000002a2100027, 0x14000ee50003fe50, 0x3f603002170700, 0xae600016f100007, 0x3210028605000360, 0x60001b50000fb700, 0x4b630005b65002, 0xab30000f603003da, 0x30008a73001c737, 0x17634000560300, 0x271000004b640009, 0xa610007a740029b3, 0x2774000290000, 0x3ff020028000000, 0x6a73001640500270, 0xb1000004621, 0x3b74000262100, 0x1a7320005a74001a, 0x100000c6200004a7, 0xb300003b710, 0x2da70002da30001, 0x70700087210029b, 0x50001d6030025104], fw [0x29100002ff4100, 0x1f60400241010027, 0x34000022010009b3, 0x2232000126050, 0x9b140034606000, 0x4a040002a620022b, 0x40001f7310009b15, 0x17b30000360300, 0x116030002a520040, 0x6050045b600017a3, 0x126040035b600, 0x1c6350003621003, 0xff600013b7200106, 0x2100056040035b50, 0x16f50000bb4200, 0x360400187030007, 0xb70002da210000a7, 0x10006b600004b700, 0x411000008626002, 0x1100001a6310016e, 0x30009a240007305, 0x9721001b60300, 0x20b7000036070009, 0x770002c105002e00, 0x8b6300196340, 0xcf40001d736000, 0xcf50002d621000bb, 0x400007b140020706], fw [0x22624002170300, 0x2ba060042350000a, 0xe50002b605002c50, 0x357040018b210, 0x8a720022b70003, 0x9a60000a101000ab, 0x6300077210028604, 0x7a73000ce2000, 0x31b400006a72000b, 0xa710025500001510, 0x266300005b210, 0x8a52002fe42001, 0xf63500057260005a, 0x730006a400008a42, 0x1a604002510100, 0x976000247150024, 0x1020004a71003a25, 0x1c70500097150, 0x2b72003a606002, 0x23300017b700027b, 0x700004a210003a23, 0x34a50001aa6000, 0x2f1040020b500009, 0x705000e100002272, 0x7001d631002fe010, 0x5303003e705000, 0x2a720008b700001a, 0x720000a100045b30], fw [0x1f707000770500, 0x2b2060011b700006, 0xb700035321002c10, 0x2000cf4200342210, 0x10b71001fa03001, 0x4a70000830300332, 0x31002b7370002601, 0xaf46003fa6000, 0xcf63002a736000a, 0xe460004605002973, 0x2002873100277320, 0xaf420042e50000, 0x86030009b21000ba, 0x500009a23000e404, 0x10a210009b0400, 0x33b50001aa50002c, 0x101003cb500026b6, 0xc40400037050, 0x24613000db62000, 0xcb1300267370008b, 0x720002604000bb61, 0x5624000c10600, 0x3a2100143210012, 0x305000cf200012b2, 0x10034a40001a6300, 0xbb630001a20003, 0x9a20002571500251, 0x20028606000a404], fw [0xf704002ab7000, 0x2fe21000ee430022, 0xb30000aa12001e70, 0x4003210100073300, 0x296340028635002, 0x76310014b61001eb, 0x700003601000f703, 0xaf23001910000, 0x22a300013b60002c, 0x6100019604000570, 0x30045a200000a400, 0x17060007a70000, 0xce60002f1000017b, 0x50000ef030040a70, 0x40204000ef4100, 0x16603002e7360000, 0xa200014b700021b5, 0xee410027b400, 0x1bb600000100002, 0x2b20002da6000011, 0xcf03000ae43, 0x26631000510000, 0x26100000cf410022, 0xa2000141000009b6, 0x9a3000412050, 0x8b40000ce41000, 0xef420022b500014b, 0x50001d100002d736], fw [0x31b600018b6000, 0x2da4000186030039, 0xb50000ae26000af6, 0x3003a100000ce640, 0x11a210000a30002, 0xff6400337040005a, 0x7000352200008360, 0x17b710013b7000, 0x213210006b400000, 0xa70000fb500006b2, 0x3271500321020, 0x15603000ce63000, 0xfa72002e63400156, 0x600281000030603, 0xae14000ea6200, 0x2623003a650001d, 0xa700003100000ee6, 0x1610100307360, 0xca62001bb04004, 0x2b50002d632000ef, 0x230012304000ee20, 0x3a030019a5000, 0x2302002f101000b, 0xa72002c6130007b2, 0x1000a4000005b700, 0x15b61000bb70000, 0x3a04002b6350031b, 0x70002a6340034703], fw [0x30205000160600, 0x370300356200013, 0x6040000a60000973, 0x9b05002eb500, 0x257050014a73003, 0xfe03004120700087, 0x30008a51000ee65, 0x2a70000af5300, 0x2f50400101000006, 0xb50000ef20003261, 0x30003602000ce650, 0x20704000ae30004, 0x5b40000862300357, 0x21000ee210013a73, 0xef13000a50000, 0x42f600012a73002b, 0xa030004602003063, 0x4000ce2100147210, 0x12705000c400001, 0xa03000470300082, 0x200011a71000e400, 0x41206000ae1500, 0x34726001c7040013, 0x7040009a60003373, 0x6000cf1300112040, 0xb2210017b40001, 0xa23000ee64003a6, 0x40007b60002b100], fw [0x1ab61003, 0xa050012b70001c7, 0x60033b30003aa50]]
def PTl8 : List ℕ := [fw [0x705000010100, 0xf320000e210000, 0x4020000f31000010, 0x40000004010, 0x4050000505000, 0x5020000e4200001, 0x40000e010000f41, 0xe4100, 0xf2100001050000, 0xf630000e310000e5, 0x10000f450000e520, 0xe620000102000, 0x1030000f6000005, 0x60000e600000e40, 0xf650000e3000, 0xf420000e640000, 0xe050000f520000f5, 0x10000e630000e610, 0xa600000f02000, 0xe320000f350000e, 0x350000f300000f61, 0x4030000b5100, 0x1060000b520000, 0xf010000a610000e6, 0x50000e020000e450, 0x5030000e43000, 0xf400000f620000f, 0x500005010000500], fw [0x504000, 0x406000040400006, 0x20000f640000f43]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 3 => PTl3.getD b 0
  | 4 => PTl4.getD b 0
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | 7 => PTl7.getD b 0
  | 8 => PTl8.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 110 (Sgen 110 9 xsT PT) NN (idxGen NB HB HT) id poolT s
theorem z_0 : span (Z 0) 0 0 = true := rfl
theorem z_1 : span (Z 1) 0 0 = true := rfl
theorem z_2 : span (Z 2) 0 0 = true := rfl
set_option maxRecDepth 1000000 in
theorem h_3_0_6 : span (Z 3) 6 0 = true := by decide +kernel
theorem z_3 : span (Z 3) 6 0 = true := h_3_0_6
set_option maxRecDepth 1000000 in
theorem h_4_0_12 : span (Z 4) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_12_12 : span (Z 4) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_24_12 : span (Z 4) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_36_12 : span (Z 4) 12 36 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_48_1 : span (Z 4) 1 48 = true := by decide +kernel
theorem j_4_0_24 : span (Z 4) 24 0 = true := @span_join (Z 4) 12 0 12 h_4_0_12 h_4_12_12
theorem j_4_24_24 : span (Z 4) 24 24 = true := @span_join (Z 4) 12 24 12 h_4_24_12 h_4_36_12
theorem j_4_0_48 : span (Z 4) 48 0 = true := @span_join (Z 4) 24 0 24 j_4_0_24 j_4_24_24
theorem j_4_0_49 : span (Z 4) 49 0 = true := @span_join (Z 4) 48 0 1 j_4_0_48 h_4_48_1
theorem z_4 : span (Z 4) 49 0 = true := j_4_0_49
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
theorem h_5_408_8 : span (Z 5) 8 408 = true := by decide +kernel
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
theorem j_5_0_48 : span (Z 5) 48 0 = true := @span_join (Z 5) 24 0 24 j_5_0_24 j_5_24_24
theorem j_5_48_48 : span (Z 5) 48 48 = true := @span_join (Z 5) 24 48 24 j_5_48_24 j_5_72_24
theorem j_5_96_48 : span (Z 5) 48 96 = true := @span_join (Z 5) 24 96 24 j_5_96_24 j_5_120_24
theorem j_5_144_48 : span (Z 5) 48 144 = true := @span_join (Z 5) 24 144 24 j_5_144_24 j_5_168_24
theorem j_5_192_48 : span (Z 5) 48 192 = true := @span_join (Z 5) 24 192 24 j_5_192_24 j_5_216_24
theorem j_5_240_48 : span (Z 5) 48 240 = true := @span_join (Z 5) 24 240 24 j_5_240_24 j_5_264_24
theorem j_5_288_48 : span (Z 5) 48 288 = true := @span_join (Z 5) 24 288 24 j_5_288_24 j_5_312_24
theorem j_5_336_48 : span (Z 5) 48 336 = true := @span_join (Z 5) 24 336 24 j_5_336_24 j_5_360_24
theorem j_5_384_32 : span (Z 5) 32 384 = true := @span_join (Z 5) 24 384 8 j_5_384_24 h_5_408_8
theorem j_5_0_96 : span (Z 5) 96 0 = true := @span_join (Z 5) 48 0 48 j_5_0_48 j_5_48_48
theorem j_5_96_96 : span (Z 5) 96 96 = true := @span_join (Z 5) 48 96 48 j_5_96_48 j_5_144_48
theorem j_5_192_96 : span (Z 5) 96 192 = true := @span_join (Z 5) 48 192 48 j_5_192_48 j_5_240_48
theorem j_5_288_96 : span (Z 5) 96 288 = true := @span_join (Z 5) 48 288 48 j_5_288_48 j_5_336_48
theorem j_5_0_192 : span (Z 5) 192 0 = true := @span_join (Z 5) 96 0 96 j_5_0_96 j_5_96_96
theorem j_5_192_192 : span (Z 5) 192 192 = true := @span_join (Z 5) 96 192 96 j_5_192_96 j_5_288_96
theorem j_5_0_384 : span (Z 5) 384 0 = true := @span_join (Z 5) 192 0 192 j_5_0_192 j_5_192_192
theorem j_5_0_416 : span (Z 5) 416 0 = true := @span_join (Z 5) 384 0 32 j_5_0_384 j_5_384_32
theorem z_5 : span (Z 5) 416 0 = true := j_5_0_416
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
theorem h_6_1524_3 : span (Z 6) 3 1524 = true := by decide +kernel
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
theorem j_6_1512_15 : span (Z 6) 15 1512 = true := @span_join (Z 6) 12 1512 3 h_6_1512_12 h_6_1524_3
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
theorem j_6_1488_39 : span (Z 6) 39 1488 = true := @span_join (Z 6) 24 1488 15 j_6_1488_24 j_6_1512_15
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
theorem j_6_1440_87 : span (Z 6) 87 1440 = true := @span_join (Z 6) 48 1440 39 j_6_1440_48 j_6_1488_39
theorem j_6_0_192 : span (Z 6) 192 0 = true := @span_join (Z 6) 96 0 96 j_6_0_96 j_6_96_96
theorem j_6_192_192 : span (Z 6) 192 192 = true := @span_join (Z 6) 96 192 96 j_6_192_96 j_6_288_96
theorem j_6_384_192 : span (Z 6) 192 384 = true := @span_join (Z 6) 96 384 96 j_6_384_96 j_6_480_96
theorem j_6_576_192 : span (Z 6) 192 576 = true := @span_join (Z 6) 96 576 96 j_6_576_96 j_6_672_96
theorem j_6_768_192 : span (Z 6) 192 768 = true := @span_join (Z 6) 96 768 96 j_6_768_96 j_6_864_96
theorem j_6_960_192 : span (Z 6) 192 960 = true := @span_join (Z 6) 96 960 96 j_6_960_96 j_6_1056_96
theorem j_6_1152_192 : span (Z 6) 192 1152 = true := @span_join (Z 6) 96 1152 96 j_6_1152_96 j_6_1248_96
theorem j_6_1344_183 : span (Z 6) 183 1344 = true := @span_join (Z 6) 96 1344 87 j_6_1344_96 j_6_1440_87
theorem j_6_0_384 : span (Z 6) 384 0 = true := @span_join (Z 6) 192 0 192 j_6_0_192 j_6_192_192
theorem j_6_384_384 : span (Z 6) 384 384 = true := @span_join (Z 6) 192 384 192 j_6_384_192 j_6_576_192
theorem j_6_768_384 : span (Z 6) 384 768 = true := @span_join (Z 6) 192 768 192 j_6_768_192 j_6_960_192
theorem j_6_1152_375 : span (Z 6) 375 1152 = true := @span_join (Z 6) 192 1152 183 j_6_1152_192 j_6_1344_183
theorem j_6_0_768 : span (Z 6) 768 0 = true := @span_join (Z 6) 384 0 384 j_6_0_384 j_6_384_384
theorem j_6_768_759 : span (Z 6) 759 768 = true := @span_join (Z 6) 384 768 375 j_6_768_384 j_6_1152_375
theorem j_6_0_1527 : span (Z 6) 1527 0 = true := @span_join (Z 6) 768 0 759 j_6_0_768 j_6_768_759
theorem z_6 : span (Z 6) 1527 0 = true := j_6_0_1527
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
theorem h_7_1152_6 : span (Z 7) 6 1152 = true := by decide +kernel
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
theorem j_7_768_390 : span (Z 7) 390 768 = true := @span_join (Z 7) 384 768 6 j_7_768_384 h_7_1152_6
theorem j_7_0_1158 : span (Z 7) 1158 0 = true := @span_join (Z 7) 768 0 390 j_7_0_768 j_7_768_390
theorem z_7 : span (Z 7) 1158 0 = true := j_7_0_1158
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
  refine prove_base 7 110 9 fT rowsT xsT poolT NN NB HB HT PT
    ⟨fun i => (5 : ℕ).testBit i.val, fun i => (69 : ℕ).testBit i.val, by decide +kernel⟩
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

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 15]⟩], 16⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_104641__k10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_104641__k10 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919986947365861975155596591104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919986947365861975155596591104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_104641__k10.upper, PEqualNP.Outside.V_meta_104641__k10.lower⟩
