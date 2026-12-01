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
namespace PEqualNP.Outside.V_meta_110546__k10
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xfffffefcfffffcfc) 64) 0xfffffefcfffffcf8) 64) 0xfffffefcfffffcfc) 64) 0xfffffefcfffff8f8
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
def fT : BFn 8 := fun x => (bigNat_0 : ℕ).testBit (tableIndex x)
def rowsT : List ℕ := [0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 8, 8, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 32, 32, 32, 33, 33, 33, 33, 40, 40, 40, 40, 64, 64, 64, 65, 65, 65, 72, 72, 72, 73, 73, 73, 73, 96, 96, 96, 97, 97, 97, 97, 104, 104, 104, 104, 128, 128, 129, 129, 129, 130, 130, 130, 130, 130, 130, 136, 136, 136, 137, 137, 137, 137, 160, 160, 160, 161, 161, 161, 161, 168, 168, 168, 168, 192, 192, 192, 193, 193, 193, 200, 200, 200, 201, 201, 201, 201, 224, 224, 224, 225, 225, 225, 225, 232, 232, 232, 232, 4, 16, 3, 5, 17, 3, 6, 18, 34, 66, 12, 24, 11, 13, 25, 41, 11, 14, 26, 42, 74, 138, 34, 36, 48, 35, 37, 41, 49, 41, 42, 44, 56, 66, 68, 80, 67, 69, 81, 74, 76, 88, 75, 77, 89, 105, 98, 100, 112, 99, 101, 105, 113, 105, 106, 108, 120, 132, 144, 131, 133, 145, 131, 134, 138, 146, 162, 194, 138, 140, 152, 139, 141, 153, 169, 162, 164, 176, 163, 165, 169, 177, 169, 170, 172, 184, 194, 196, 208, 195, 197, 209, 202, 204, 216, 203, 205, 217, 233, 226, 228, 240, 227, 229, 233, 241, 233, 234, 236, 248]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0x1f1e381, 0xf1e01e0f8f1c0f80, 0x7c0f03c78e03c780, 0x381e3c701e00f01c], fw [0x2122492, 0x1227f2109124909f, 0xc4f900000000000f, 0xc0000000003f03e0], fw [0x4244924, 0x244824a122492120, 0x8912400000000000, 0x0], fw [0xf41fc0f, 0x41fc407a0fe07a0f, 0xff003c07f03c07f0, 0x1e03f81e03ffc00], fw [0x8889248, 0x8890894444924441, 0x1224800000000000, 0x0], fw [0xfff000f, 0xff01007ff8007ff2, 0x20403ff8003ff800, 0x1ffc001ffc00000], fw [0xffffff0, 0x2007fffff8004, 0x803fffffc00000, 0x1fffffe00000000], fw [0xfffffff, 0xffffff8000000008, 0x3fffffffffff, 0xfe00000000000000]]
def NN : ℕ → ℕ
  | 4 => 42
  | 5 => 405
  | 6 => 1010
  | 7 => 632
  | 8 => 104
  | 9 => 1
  | _ => 0
def HTl4 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff3e940efd81e0f6, 0xf0b41e97e4e08221, 0xdc99d33dd6c474f2, 0xd630df6dcddeb900, 0xcd73c0f3ca02ba49, 0xb6f26d17b11afd92, 0xaf98e8e3aeab2134, 0xad146c19a84a9ed6, 0x98971fc294f487c1, 0x8cc8b0f88ac81664, 0x8387881e7ac731e4, 0x796387f67726f30c, 0x6b5e82a756c01b70, 0x52e87de7485512ce, 0x4418512c44091117, 0x36f34b87355261dc, 0x32c97a39275385bc, 0x1da001e21d56bddd, 0x15a00218130d7990, 0x12c5639a10923446, 0x457c36801abb249]]
def HTl5 : List ℕ := [fw [0x295dc27a2853bde2, 0x27c5405027b9a097, 0x2797d8bf274cbef2, 0x262bd69a25ff7121, 0x25b2ad2025ab1aee, 0x252fc12f2519dd72, 0x251341c1247c3fd9, 0x2403fea322126f03, 0x21d39ee821d35623, 0x21b9803321802845, 0x2146096a2141be66, 0x20c4ce3c20b9c46c, 0x202b46da2016a30b, 0x1f26abeb1e3e7f22, 0x1b7f7c3b1b28acef, 0x1b068cce1a14add4, 0x179d932b16eeea46, 0x1666b22715c40dbe, 0x154eb36e1501c292, 0x132e2cab12ec3ec8, 0x12d184861276e52a, 0xfbde3010fbd5078, 0xd3f44070cffffdd, 0xc53c0500ba6b74c, 0xa8daf170a734ff1, 0xa13d56809e91cb4, 0x94d4891086440f3, 0x77cf1d807754436, 0x5665ba7051e138d, 0x510500b04fa463e, 0x426e3ce02ae1742, 0x1151de30069d985], fw [0x4dbaaec64c2f2a79, 0x4bc021064b7790eb, 0x4b1d69204a40cfca, 0x49eb309c49e847cc, 0x499c74b6481d8905, 0x47c67d1a476a3b5b, 0x45e0b6c44540231f, 0x44f30eec44eca053, 0x4034c3f23ff1b23c, 0x3fa177733f8b079c, 0x3f53777a3f3ba02c, 0x3f209dfd3e99a1e0, 0x3e30ced23e066823, 0x3dcb87093d7a5997, 0x3d6636353cd9cef5, 0x3cd857873cc6baa8, 0x3bfe84ef3b44a431, 0x3b3e45b53a2b9bfc, 0x3a1ac5a2386d91ee, 0x3834c42837fae844, 0x37c912c436b08962, 0x3654a33635a23ba0, 0x355a25aa3559bcf8, 0x35542ece34d881ca, 0x33cb380d3326f656, 0x3319309531ad307b, 0x303a1c002fa04669, 0x2f8bd0d92f11c8d7, 0x2efd25082c72dbd3, 0x2baefc6a2b5ec9f9, 0x2a4ff45029ee07e9, 0x29e90ef229dc7e6e], fw [0x76ab479f763a8cc8, 0x757d3ff775349fe5, 0x74e910b17484d51a, 0x7414cead730f2fe2, 0x72e7f03f72a33d53, 0x709b89427069e3ce, 0x70297a7c6f7cd80a, 0x6d9cca906d3b7650, 0x6cac0bcc6b54279a, 0x6b4a31886ae9d4de, 0x6a1b6e5b69e1f79a, 0x69b8b2876911a502, 0x681e1e8466c5d5f5, 0x66bfe7eb669dd327, 0x65a012136581b53e, 0x64d36a1764c104ec, 0x64378aa6618009df, 0x607b0df06041656c, 0x603d6d5d5e2156a5, 0x5dc589cf5d699a9e, 0x5c0d66c15b15ac76, 0x59f46a5259b92fe3, 0x57e723ec57792508, 0x5720733756015daa, 0x5572e018556d516b, 0x555e3c4954c738c1, 0x545be36f539200b8, 0x5386948d534f53ba, 0x52443404516888c1, 0x5167f17650713548, 0x5049403e5012387d, 0x4f2ff67b4e87f970], fw [0x9b3da36c99dee266, 0x98746140985c76b6, 0x980349719802b39f, 0x98008b5c9682e359, 0x9676c65995f654cf, 0x95876e559534e9f6, 0x939fa315930d230d, 0x92c61bd390fe3a7e, 0x90ac6b41906562da, 0x904669e1900ef8f5, 0x8fd3fb528f9d7b9a, 0x8f3c03908f1403a3, 0x8e7799618e7105b2, 0x8e0265ce8deafa9e, 0x8d6376b48d629891, 0x8c8299f38c57216f, 0x8bd1c3118b4e4203, 0x8ae6025889da0674, 0x8959e0b1879d5263, 0x867ea12b862437ef, 0x85f37fb784d3a9df, 0x8404f4138176c3b7, 0x8107ba44809cc237, 0x7f74fd387f67db28, 0x7e9d3d977e7ac905, 0x7d2bbb8d7c7c3bcd, 0x7c3e40817c00d14a, 0x7bcd175e7b4dbacd, 0x7b4b00017b285002, 0x7ab9e5457a3aa82a, 0x78d2758378ccf390, 0x783e9ffb77d6fffc], fw [0xcb88945bcadf60e6, 0xc9f0cf6fc85a0766, 0xc521f943c475edfb, 0xc4456b0dc425112e, 0xc2ab0ff2c1da0cb6, 0xc1d644fec19ebaad, 0xc10fa1c0c0f827f5, 0xc0c7ebe7c0492ff3, 0xbfe456c6bec7486e, 0xbd9b5398bd1de4f1, 0xbc8536cbbb1d4727, 0xbaa29fa7b972b728, 0xb9000a98b8c37e4c, 0xb89d6d3bb780c4a7, 0xb75371e7b6e73b76, 0xb5f6e9b2b529ec9b, 0xb50d44e1b4d4b388, 0xb3613a2fb2a48723, 0xb28fc640b2374d21, 0xb184aa77b114b09c, 0xb10a4873b095540b, 0xb08d8e39b018c334, 0xb0017e83af02547d, 0xae479b6fad6a4a69, 0xad5cd874aadecc03, 0xaa57d22aaa199a24, 0xa90a3163a7dc8ce0, 0xa69f44bba4537734, 0xa2caf212a20e3288, 0xa194541ba1159827, 0x9f4cd5809deeff17, 0x9d5bf3f49cf548d8], fw [0xf21b9349f0e141ba, 0xf0bea2c6f08a4b30, 0xf06381abf01d700b, 0xeff675a8ef081239, 0xede83c61ed32909c, 0xed038113eb1368c3, 0xeb11e30beade40eb, 0xea1c4cc6e9f331d3, 0xe99edfbae910a40d, 0xe8898fbae7f643d0, 0xe771586ee652c478, 0xe62a6a9fe605c5d5, 0xe5ba0795e4f34bfd, 0xe4d3d840e4c4d656, 0xe45fbe6ce302ca95, 0xe1be016de1a443a4, 0xe12e8762e1142cf0, 0xdf9f6b68de51caa1, 0xdbac0d50daa20c65, 0xda50def3d9b01bc4, 0xd963c6dad8916a8c, 0xd8128b50d7c9b508, 0xd7111b78d683c08a, 0xd5864a76d58026a3, 0xd4b289d1d467993e, 0xd41e6972d3021a32, 0xd22daaf3d22ab42a, 0xd1af0726d0b032aa, 0xd0877e02cfefb5f1, 0xcf30fab5cf18cb7b, 0xcd4a4cddcca2f815, 0xcc2bb5bccb9d382a], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffff7260b, 0xff2e954dfceb4c90, 0xfcdebb04faaf8af5, 0xfa9f7de2f9eb5701, 0xf8b20e1cf7f7f44b, 0xf7a11bc9f741526b, 0xf4883ccef4410e6d, 0xf4014250f3ca57a5, 0xf3b8a6f7f3800558, 0xf30857a1f2748219, 0xf2657e2ff235b1fe]]
def HTl6 : List ℕ := [fw [0xe1624610dbf5129, 0xda82ad80da74ace, 0xda6a5200d87a6cf, 0xd75ab1a0d730300, 0xd1d6b960cf64e89, 0xce231270cc49625, 0xc87f3e80c67d0f7, 0xc532d280acdd05b, 0xaa2264c0a8b05e5, 0xa4e73ca09bc8e3c, 0x9ba9e4209aa40a2, 0x99c9eeb0956fdc3, 0x93dea3b09378397, 0x934b05b092a5eee, 0x9143195089be15c, 0x89652af087b0e5e, 0x86955eb083e8580, 0x81e710507b895ba, 0x797a1e20784e4b3, 0x73e12b3071fd448, 0x709245006f48081, 0x6af95d106adcc07, 0x6ac407506aa5bdb, 0x6718921052818fe, 0x52617dc04918a05, 0x4639a6803f6646b, 0x3e42de603bd0ddf, 0x3a8ef05039a368c, 0x39277ab037de4ae, 0x317be7203020e1e, 0x2ea0f260273e21b, 0x9586da00162a49], fw [0x1e3e7f221dfdcc4d, 0x1dfbdce01de52044, 0x1d967bf51d6ab151, 0x1d49d3821d43da68, 0x1d2011181d0af8de, 0x1ce830ce1cc66f0c, 0x1c8019161c76a61d, 0x1c642fb11bd8c734, 0x1b57da6c1ab815be, 0x1a9c1fd51a6a6b2f, 0x1a35ddde1a2e5fa7, 0x1a14add4195ddfc9, 0x190321c618aab682, 0x18944dd51856c5ec, 0x17ea063017c02044, 0x17be8cfc17a89527, 0x17a5e0f3179ad238, 0x1731a2b2171cfee3, 0x1717f976170717e1, 0x16bc773216872fbb, 0x1669ae4f15f4dba0, 0x15e7963615e0798e, 0x1593a0951499f56f, 0x13a2137513611211, 0x13540cf313112333, 0x12b931cf1257d2a5, 0x122be63011945a4a, 0x10ee8b1310ba4c65, 0x10929be20fa57178, 0xf7a30160f366805, 0xf19f9390e95a156, 0xe5ab61e0e48138d], fw [0x2cbe943a2ca89778, 0x2c852c022c612a5a, 0x2c4b3cb42bfb76c7, 0x2bf0a4402be20aa1, 0x2bde01902bd0ec62, 0x2bc12f522b9da0d5, 0x2b67a13f2ac565f0, 0x2a1adeb129821991, 0x29638e0c28ada8fd, 0x2890b0f0283abed0, 0x281211f527fb1db7, 0x27add65e274077d8, 0x27036c9c26922cb1, 0x267f54e92610f183, 0x25cc3e97252fed1c, 0x2508189324acf130, 0x24a7225f24792784, 0x243393f92412fd03, 0x240e1c58239bba88, 0x235f5069235e1f90, 0x2314e2c122fe9b95, 0x22a5d94e229bd80e, 0x21dec5bd2198ebe7, 0x213bd0ce21202567, 0x20fac1d220b9c46c, 0x207b654120655f47, 0x206477942032dd80, 0x20233006200cbe52, 0x1f9d1f1a1f94b274, 0x1f800ea51f737d19, 0x1f0c0a701eccc45b, 0x1e7332cc1e5e64b6], fw [0x3cc7df6e3cbe13b3, 0x3ca96fe43c4c80d2, 0x3c0065e63bf96ac4, 0x3b8a815c3ad038e6, 0x3a4ae75e3a37c267, 0x398b8a6e39588b27, 0x394ba8ec391c80fb, 0x38fb743738ee3ac7, 0x386bb496380aea60, 0x377303f7376c3bf1, 0x36b7d56136a7d34b, 0x366a401935c9f34f, 0x35664696350ba73a, 0x34c74ca434ab4217, 0x349fc4fb347ec680, 0x3420686a3401874d, 0x33c4858a333d16b9, 0x332d0299330d07ef, 0x32dbc09132a484b0, 0x329dfe7c3287fc0b, 0x324f6ee132406ecb, 0x323c3ece321d40e1, 0x32117fdb31f8d3d2, 0x31cbab0f31a3ca49, 0x313a5b4430e808d8, 0x30da229a303710ee, 0x2fa3879a2fa04669, 0x2f29d28e2f2041a6, 0x2ece940f2ebf5360, 0x2e76bc112e56455e, 0x2e55617c2e515146, 0x2de2e6892cfdd768], fw [0x4c1e9db24b9d6284, 0x4b9896134b2c4ab5, 0x4b2bb4e34b21e9c4, 0x4ae33dd64ac2e130, 0x4a84a2634a0213ec, 0x49546e3249294daa, 0x48ea909148c098aa, 0x48b06f99486bd49d, 0x485c12ff48476f30, 0x47bb251a4750ca47, 0x46f7d2f9469c73e2, 0x4673d14346362451, 0x4630f46f45fc3bba, 0x45ef1d1745ea97ad, 0x45842ca2457176a8, 0x454e0ed2454a225e, 0x453c4c864534ab80, 0x44a3674543d56c85, 0x436f6b2543572323, 0x4335865142fcfc96, 0x42c67cde426504d4, 0x41bc9662412b6712, 0x410e4b3b410742bb, 0x40f6842040d247c8, 0x3f8022b33f55f45a, 0x3f435e5d3f0ae30d, 0x3efac4553ec401cc, 0x3e931abb3e774347, 0x3e302c443df2bf8f, 0x3dcf77563dbd6eff, 0x3d4c91453d274339, 0x3d0307b83ce7129c], fw [0x61709cb3612e63f0, 0x60c590e260bfbfca, 0x5fbcd7185f160683, 0x5e6c80f45e306975, 0x5dd307c55d429b68, 0x5d3ecaa75d2ef569, 0x5d131b8f5c63fef2, 0x5c34444c5c1de9ba, 0x5bf345b75b78fa9e, 0x5aa38a995a5dd4d4, 0x595dd5ec586ae825, 0x5857e91557ec2c31, 0x57bc9cfe577c7878, 0x573de10a570617ec, 0x56f3e0a956949910, 0x5675894e5633a424, 0x5627825256015daa, 0x55cf5c5455b44793, 0x55670956554695d2, 0x54cbe5a754b7584d, 0x54977f2353691f9f, 0x5352244d52be4ec5, 0x52b2cfa652350879, 0x523373155232fa90, 0x51e9f27051a68ae7, 0x519f9d8d5191e718, 0x515cf1c55118005b, 0x50fac62a50d9bdb3, 0x501a4e644fcd686e, 0x4f3d96f14eecd07b, 0x4dc2826a4ccce8d9, 0x4c82c9f94c1e9dee], fw [0x725416a571f3db31, 0x71c0411d7145900a, 0x711cbb8070c454dc, 0x70a4c840709e3ad3, 0x7037e9ff70071d1f, 0x6f828dcc6f82573c, 0x6ee86be76e1182e9, 0x6dce19296d9cf821, 0x6d8cb9e36d23db11, 0x6ca51f1d6c9bb86c, 0x6c97d6ff6c88b2de, 0x6c8078626c475cc9, 0x6bec7f906ba488fd, 0x6b602bfa6ab8a0b1, 0x6a7c732b6a796d7b, 0x6a1a386969297753, 0x68c1f75268aa1ac2, 0x6852eddf6816453a, 0x67d2439867ca037a, 0x66f66f6266d71937, 0x668a3b7366413911, 0x6609670465a4b705, 0x64adabbb645b8aef, 0x64492efc63be554f, 0x63b68f7d6395082f, 0x6361fea16341c478, 0x633cd9b7632a7fc7, 0x62aaf4d46273839d, 0x622b9843620243ee, 0x61e5060b61d0623c, 0x61b5600d61a0d924, 0x6197c2bb6185dbc5], fw [0x80734e217fefe9ab, 0x7fa48c5d7f643aa8, 0x7f31e8887ee09115, 0x7eb341727e2afd16, 0x7de5822e7daa6e86, 0x7d82607e7d1ca496, 0x7d19d0b37c726273, 0x7b99eec07b8308aa, 0x7af726907af0c4e3, 0x7abfd6a97ab72667, 0x7ab328507a68a8fe, 0x7a5856a87a30649b, 0x7a2350df79c9d916, 0x79bb354579b53547, 0x79b3816479b0aa5a, 0x7893ab8c7870986c, 0x784afa87779eef3f, 0x775bfad1774e1272, 0x7714a72e76965885, 0x76936c007687372b, 0x767d879275f8b999, 0x75e415ca75a55059, 0x7582726c752d8ab0, 0x75030dfa74ff4642, 0x74d8f61474c7bbf1, 0x745ff69e7441542a, 0x7438a304742bde92, 0x74155f8f73f0ed2b, 0x73b6950b73737fbb, 0x737231377334fee5, 0x72d3733672aad524, 0x728af216726998ce], fw [0x902752078ffa8f43, 0x8fe80ed98f84dbb7, 0x8f40cddc8f34ece2, 0x8f090f778e5e01d2, 0x8e5d53438de8e9aa, 0x8dd225098dcb0da9, 0x8d958f0c8d79e037, 0x8c4988738c36edbb, 0x8bc08d098bbb0ae1, 0x8bbaa6148bba6bd0, 0x8ba667128a5fc46f, 0x8a46b2558a3a1cbc, 0x8a2e0c6389d8ae3c, 0x89a8cf88892a6315, 0x891b240c88a927e7, 0x8834d4238814bdc1, 0x88033b9887db8b15, 0x870303ea86f98326, 0x86db1b0286acce1d, 0x8691cd8e86659941, 0x86078ebf85f655f4, 0x857b66c3855f1394, 0x855943988553b56e, 0x84d8086a84be5ef0, 0x8469d28c842cf431, 0x84160ff283d933ee, 0x83b10088835d7d47, 0x8318b73582f099aa, 0x82a3ff62827b7df9, 0x8241ccbf82253677, 0x81d2f55e815b36a4, 0x813d8a7280942bf0], fw [0xa170e45da15e2e02, 0xa131ffa7a0a73d75, 0xa05b91e0a0108d3b, 0x9fd2ea839fce59a2, 0x9f207ab19e91a128, 0x9d9a268f9d268f04, 0x9d2545c39cc7e0fe, 0x9bc9e0079bb290fe, 0x9bae29839b1b94e0, 0x9b0ee36d9ac081ab, 0x9a9a59b29a95b690, 0x9a8065db9a6bc20c, 0x99d2ee4099d14dea, 0x99536be3994009af, 0x992ec719990ab95c, 0x98746140985fe437, 0x97ffa93697fcd984, 0x97e787bf97e087a6, 0x97c961f597b4321f, 0x976c1f3997520a14, 0x974cb21e973d6645, 0x96be348c96a990bd, 0x9666915895f654cf, 0x95a3f1f29592fb4f, 0x956eea329566f483, 0x95625fd694e702b1, 0x94039d3993f3e224, 0x93742b949348f75b, 0x92cb7a0b92911c25, 0x920114f491c31db0, 0x91bec9579135afa0, 0x90a93ec49061e3d2], fw [0xaf2bffd2af175c03, 0xae9d707dae2215c6, 0xade58b79adc87f26, 0xad8b4357ad1e6cea, 0xacc8fedaac738397, 0xac66ac6fac2d27b3, 0xabdb0f60ab60f620, 0xab498456ab313b7a, 0xab1e98e9aaa85641, 0xaa8f3b01aa7a44e6, 0xaa63798aaa4ac07c, 0xaa321473aa251023, 0xa9f6438da9e0efda, 0xa9981b30a98d6c76, 0xa97b36faa967c5fb, 0xa936c741a92944a7, 0xa913633ba8e9ee48, 0xa89ee97ba89c30c7, 0xa7e225b5a78f12fd, 0xa760df3aa72a4394, 0xa6f358e9a6cd09b2, 0xa6b29413a6a58b3b, 0xa6a3f8d9a63158e5, 0xa61ebe8ba5eab6f1, 0xa5cdbcb5a59d835d, 0xa58233e3a55eb342, 0xa544948da5155019, 0xa40a42fea3fde383, 0xa3fbc267a3e7a40a, 0xa37e86f2a2eab16a, 0xa231137da20ae997, 0xa1fc9d38a1bc8993], fw [0xbf482dedbf3ad4f8, 0xbf22c89cbede10d3, 0xbed2d9c7becfb88b, 0xbea39a65be8c89d1, 0xbe6a3510bdd2657c, 0xbdb6b056bda26d5a, 0xbd9c5130bd86d68f, 0xbd0779febccd1bd5, 0xbc775f50bc73a476, 0xbc19d226bb85fc9e, 0xbb3cd835bb0cdecb, 0xbaf138c6ba8f0e18, 0xb9f69674b9769b21, 0xb917a569b90b8869, 0xb8b910f1b839514a, 0xb823477db7d1cd4e, 0xb7c0f9c2b7beee80, 0xb75f3db5b74fe50d, 0xb6c83aadb6346525, 0xb5d71881b59442d9, 0xb55e8318b529ec9b, 0xb4958078b487ed94, 0xb42440c9b40702e6, 0xb3f25f17b3d9c8aa, 0xb392fc8eb38ac57b, 0xb2b22799b2957bc9, 0xb2196adeb1ed3cb8, 0xb1ebc4bcb1707acb, 0xb14419d1b0dca13a, 0xb0a02237b082d2f3, 0xb0238abfaff75aa1, 0xafba7d64af51aa56], fw [0xd19a8a1dd197168d, 0xd1678061d13afd88, 0xd11b2d8cd069c25c, 0xd063e65ad047a59a, 0xcfcb2198cfc1519e, 0xcea87d7acea2306b, 0xce10e0a0cdd49999, 0xcd55ad92cc4a64b0, 0xcc31289fcc2bb5bc, 0xcbd85697cb323134, 0xcb2a0b70cafbbe37, 0xcac6946aca17eb85, 0xc97df7acc9554dd6, 0xc93406cbc8ed0efd, 0xc8ddf694c877b4ad, 0xc867eb2bc7fa3638, 0xc74939f3c706aa27, 0xc6f07753c6ea9f03, 0xc684497ac65c2171, 0xc6572deac63f11eb, 0xc6154007c60eaee2, 0xc6028165c59cfe3c, 0xc5842e59c5354a68, 0xc50e80aac4a2f498, 0xc415d80cc3678ce5, 0xc355edb3c2e6e440, 0xc2e651b7c2c2182b, 0xc1610a95c132182f, 0xc050d1ffc035d5c5, 0xc0337fc4c029011c, 0xc022c494bf8a0ae8, 0xbf7cc18fbf5dbeeb], fw [0xe00ae685dfa5a3f2, 0xdf9bdd12df11ab2e, 0xde87cb38de20086a, 0xde1a3f82ddea813e, 0xddbfe1a0ddb8b8b2, 0xdd47ed1bdd178417, 0xdd121031dd057fad, 0xdcd60526dc86c3b9, 0xdc390624dc27b9ff, 0xdbf6b2fadbaaa675, 0xdb94cca8db7d9af4, 0xdb7cbf21db69a017, 0xdb2fe371daee418f, 0xdae2a1d6dac0d9fe, 0xda761b70d9bc72d0, 0xd9b0b1cad98c604c, 0xd9223438d8d4b426, 0xd8cecaf8d85fb18b, 0xd858c26ed842deb1, 0xd83c4300d81aa8d0, 0xd807fb16d7a54118, 0xd7415f21d66af697, 0xd5e5e330d56ba99a, 0xd55aa7e5d5248850, 0xd51d55d0d4ec4d09, 0xd4e16fbcd46abfa5, 0xd4587781d4498953, 0xd3f3c7e4d3e2c5ab, 0xd39e6b14d37d337f, 0xd3544819d331bce6, 0xd2889e4fd24fad2a, 0xd2130baed1f6b3c0], fw [0xf1a9482ff1a145db, 0xf18ef812f1878aee, 0xf1126449f0fb9fa8, 0xf0ecc31df08f3774, 0xefefbbe7efcced45, 0xeec6f02deec077cc, 0xee31fa3aee1d566b, 0xedd0265eed43c6e1, 0xecc642c7ec11915b, 0xeb343cbbea6e409e, 0xea0bda9be9f380eb, 0xe97da475e931095e, 0xe8f5234ae889b35b, 0xe8023a3fe7ea2baf, 0xe769dd83e75cdb65, 0xe6dd7ed4e6da2d1d, 0xe67ad4dae649a94c, 0xe6428ca4e637d677, 0xe5fc22dae5f5b3ab, 0xe5dd62e0e5d2520a, 0xe586f4f5e5548692, 0xe54eb116e4ea824b, 0xe4d631bae484b143, 0xe4300b66e3bef397, 0xe3a18dd4e392a3dc, 0xe38cea05e3631d3f, 0xe3541c01e330e973, 0xe31b44e5e2d2c116, 0xe224942ee20b30dc, 0xe1e84d27e183fd91, 0xe15d23a7e0914983, 0xe03fa830e0176e48], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff62a902ff582bb8, 0xff213a21fed8cf27, 0xfed7a422feb77492, 0xfeac9aa1fe40cf60, 0xfdde591dfd9be174, 0xfd69d109fcc6b833, 0xfc69844efc5d89dd, 0xfb76ce99faef7e59, 0xfa5e7718fa3c4891, 0xf918829af909b803, 0xf8f33abbf8d407b4, 0xf8be2de7f89864d1, 0xf869245ef85f6533, 0xf833b88ff82fb055, 0xf81b0c86f7e6e576, 0xf79f7caff710ff1d, 0xf6fdc885f6fc5b4e, 0xf6e8bc3cf6a08d8c, 0xf622365ff5a49430, 0xf5a2d9cef50f0446, 0xf4e843f6f3b062fa, 0xf32cdd07f30c984f, 0xf30217d3f2ca78b2, 0xf2600510f21c41cf, 0xf1fb7191f1e0a87f]]
def HTl7 : List ℕ := [fw [0x1add1e731ac87aa4, 0x197d7e5118cdb849, 0x17c02044168affe5, 0x1665dafb159c84e1, 0x158fe832158c2953, 0x15549987150e074f, 0x14c9da6814c0c3ff, 0x14155eb113e8c10e, 0x126ea178123f07c7, 0x11596ab9103c1cd3, 0x103306690f8d0036, 0xf5d45900ecd4837, 0xea1fbe20e162461, 0xcf64e890c3bbbe9, 0xb93e9690b80ea59, 0xb152d750a2f1930, 0xa1ce1ed09bd9a54, 0x9508396092a5eee, 0x8dd48d708900a9a, 0x86f971607f4e6eb, 0x7e0599107c08067, 0x797a1e20713f728, 0x55e09bd055c7459, 0x5132b0c04c89ed1, 0x495071d0485f309, 0x423c76e0406898b, 0x3fbfd4003f1e5bc, 0x3aacfa403434fa8, 0x2f669b20215d1bf, 0x1e7537001d86f71, 0x1763ba100eb83ae, 0xe85aea00907db5], fw [0x3209925931dc42b6, 0x30ab61c230541339, 0x3045a5da300a6d2a, 0x2f8b10992ec2f004, 0x2e2027d42e19c627, 0x2ddc29942d91aa42, 0x2d8157ec2d5965df, 0x2d2a8d522d0824c2, 0x2cf2da5a2cdc82a8, 0x2b9999b02b53906c, 0x2aebf3992a3da872, 0x29bf59c929bbf975, 0x29b0386f2921badd, 0x28ce519d28ab73b0, 0x2788f7e22754dfd6, 0x27099b5126bdfd6c, 0x269c80ff265e0029, 0x26470a95260d7928, 0x25d3d668257d17e9, 0x251cdc7524e94261, 0x2467c18823cdc984, 0x23c73c17237cba24, 0x23761f3c2360eb43, 0x22ab8f1022ab5880, 0x22116d2b213a842d, 0x20c5f96520b5bb27, 0x2073511320233006, 0x1fc0d8431fb1b422, 0x1da26ebf1beaf896, 0x1bd31c061b71c56c, 0x1b6b9c051b3f467e, 0x1afb44dc1af268db], fw [0x4ccce8d94c690af3, 0x4c1e9db24b9d6284, 0x4b1089034b0988ea, 0x4a7b0b584a75b362, 0x49fc803849e735d0, 0x48ea909148bbfc93, 0x48aedf714897eb76, 0x488b611a46e10212, 0x44ec1ef444e7ca9b, 0x43d24008438ae516, 0x437c99bb42addcfb, 0x426fa020425dee26, 0x423210bb41b84f6f, 0x41a0cc8041870316, 0x418654874138cc06, 0x4111eaee40fb264d, 0x40928e5d3f7289b7, 0x3f69e0383f5feeff, 0x3f32a2eb3ee40c25, 0x3dcfad033d570da7, 0x3d4c91453d01af80, 0x3cbe13b33ca96fe4, 0x3c4425503b2c3cdc, 0x3a534f0c3a2c052e, 0x3a22846a3a041c46, 0x398e9a853986b0fa, 0x39309003391f5738, 0x388814d8382b4424, 0x37a761ad36867e8b, 0x35cd00a635a47f3d, 0x354e37bb348437e8, 0x3399ea2532cd8da1], fw [0x63c9237b62e37ea8, 0x6273839d62575945, 0x625501166185dbc5, 0x610e8cbd60b4449b, 0x5f9c84db5f8fadb3, 0x5f644c295f28fd7e, 0x5e9527f65e89f764, 0x5e72859a5e5a3cbe, 0x5e479a2d5dd15785, 0x5db83c455d8c7ace, 0x5cc292ff5cc11c74, 0x5ca4383e5c5fc885, 0x5c5245eb5c34444c, 0x5c12ef8c5bc7eabf, 0x5bc5320b5b8af41a, 0x5b0b26f95a89e07e, 0x59f60af659ce8c7f, 0x5913b83558f6bdf9, 0x58ab352758776168, 0x56a7883656a582cc, 0x5613b2ae5578523c, 0x5533eadb55259e7c, 0x54e9d4aa54e58ad7, 0x54d530db54a641eb, 0x5499e5a153d03eb9, 0x5391fe4b52b4d091, 0x5235087951f0d055, 0x50e44a9e50c327d3, 0x5057051b50542bc1, 0x4f6e0a044f40a4d4, 0x4ef2e14b4ed72ac7, 0x4e37e4b14da9671f], fw [0x7c7e4f1a7c551a24, 0x7bddf6507b23377c, 0x7a5856a87a197897, 0x79b19cbc79ad4abe, 0x7937b026792dee2d, 0x792b82a978ad2f9d, 0x78641e64773ed950, 0x7702f33c7687372b, 0x767eeef775ff9266, 0x75eb196f756bbcde, 0x7460054373cab63d, 0x735ed709735c8108, 0x734bc5d8732b0aa5, 0x7263d63c72071217, 0x71cc9ba9713e4289, 0x70d6b8eb70326420, 0x70307b426ff61d19, 0x6fa2aaa06f9ca5ba, 0x6d1f97b86afd1f23, 0x6ae7efc46a689333, 0x69f13bf1698c6505, 0x695d66696930e591, 0x68e2739368c1f752, 0x6852eddf67be81bc, 0x67b0eed867606a88, 0x6730042a66e1205d, 0x66d380c166bbfdd2, 0x66b3c6bf65be7d0d, 0x6598b64665163dfc, 0x6514c60064f8a9d0, 0x64997c0f646d1b15, 0x644a5ea96405a27e], fw [0x9892e055987d87d6, 0x985fe4379813838f, 0x97e087a697590caa, 0x974cb21e96f9f6fc, 0x96e7f4db96ca8f18, 0x96bba520967d1d45, 0x9644462995fbc25a, 0x95eb37ba954d9572, 0x9534322094acfed5, 0x9333e7c992cea536, 0x92b48b38923aac72, 0x90f1475f90e1b9f6, 0x9040855b90082fb9, 0x8fff066a8f620768, 0x8e92a15b8e58e4b5, 0x8def32048dd98824, 0x8ce961458ce57414, 0x8cb48ef58c498873, 0x8b88b2cf8b43aa14, 0x8b30fc5a8931f450, 0x890ee47488154e4d, 0x880a7100878178c5, 0x87728a978708f908, 0x86c76c5886a634c3, 0x85a8f2c3853c0cf2, 0x851fb50484442ed0, 0x839ccbb2838ce79e, 0x8370a6de82f422dc, 0x81cb31af8139e1e4, 0x80edb849807eaed6, 0x8013c97c7f5a29e3, 0x7f0157db7e5b3278], fw [0xb78c9ba7b6e60f1e, 0xb6ce33e5b6bb78ea, 0xb6a6e5edb640bfb1, 0xb62b0f5db6131065, 0xb608eda4b529cda3, 0xb4958078b33f2b88, 0xb2b1fc9bb24a3b65, 0xb1e075d6b1d59be5, 0xb1075a61b0c4e2b8, 0xb08ba52eb0641b0b, 0xafba7d64af4569d3, 0xae9fcfddaca3805e, 0xac59a8b2abe72f2b, 0xab78813eab0fe6ba, 0xaacfd394aac87df3, 0xaa3a0061aa26c9c9, 0xa9f6438da9c98ed0, 0xa8e9ee48a8cbdb12, 0xa838058aa6d9643e, 0xa6359993a509a9c3, 0xa4d24973a4ca471f, 0xa4b08c32a441533a, 0xa2dccb26a2c8f78a, 0xa1eff171a1e97910, 0xa0f927a29fef440b, 0x9e5d3dff9d34dbdf, 0x9c1e248e9bd5f88a, 0x9bb2b49f9b0ee36d, 0x9a61eadc9a068018, 0x9972aa90996b8de8, 0x9960d7bb9925241e, 0x991eb4ef99066424], fw [0xce53db6bcde116fd, 0xcdc52114ccdf828c, 0xcc2c2305cb7fc72b, 0xcae92183cac3d377, 0xca5aa3f1ca40fab5, 0xc9b030fac91ddcdf, 0xc8c230e5c817f51c, 0xc78bac1fc6f037d8, 0xc6ea9f03c6cb14b4, 0xc67d0e32c63a2472, 0xc5bc1180c59cfe3c, 0xc580d3e4c4bd5b89, 0xc413af6cc3e34da4, 0xc2ce72b7c2a33155, 0xc24f1626c242fa78, 0xc1bea295c1a04537, 0xc13f25a0c115af3f, 0xc0e9f986c0d04c0d, 0xc0b0a80ec05e7275, 0xc01f4fc8c006a3bf, 0xbfed9764bfa75802, 0xbf5dbeebbf3d8f01, 0xbee7f287bd777509, 0xbd6b7ce8bd4fb6a9, 0xbce39f81bcd341e1, 0xbc7fff02bc66eb7a, 0xbc6084d6bc5db19a, 0xbba40f9dbb477244, 0xbac0a321ba6713f2, 0xba48d587ba32258f, 0xb9d6cd46b9d541b4, 0xb9d35d1ab8511a3d], fw [0xe7d44356e7a7c7bf, 0xe76ba5d9e738ab28, 0xe6ed86c9e67a83d0, 0xe66617f8e65603d8, 0xe636092ee604c1d0, 0xe5b6ac9de565400d, 0xe528a23ae4bdf22c, 0xe4300b66e40323d9, 0xe360122de1f7954e, 0xe1e8549fe17f469d, 0xe059a677e026d8a7, 0xdfe79579dfd1a2ef, 0xdf743df3df19a57f, 0xdf0c2160df089617, 0xddee672fdc5ae26a, 0xda697917da2c6ddb, 0xd9b0b1cad9a85628, 0xd858ee5bd80bacd6, 0xd7d0239ed7a228c3, 0xd7897fe2d7371d97, 0xd6dd38a7d6c4bbc7, 0xd68720cfd63de400, 0xd5be876fd55e9a34, 0xd4c1ed26d464d20d, 0xd43ec45cd3e2c5ab, 0xd3b08728d3a46680, 0xd38e6086d35bdebf, 0xd34c3145d335bf91, 0xd1f5c59ad1678061, 0xd124de1fd0bf7d34, 0xd093b290cfef704b, 0xcee017b5ce80dbab], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfff5ea18fe4aeb03, 0xfe423ac1fe0c3f15, 0xfdebe26ffc21225c, 0xfc1391d0fb94d5dc, 0xfb85143efa79cb86, 0xfa20d438f9c57521, 0xf91d75f1f91398ec, 0xf8be2de7f8ad2de1, 0xf89a77e7f7cc6884, 0xf79f7caff6802462, 0xf65e8790f5df2aff, 0xf4f27e64f4e597a1, 0xf41f855ff3fb4907, 0xf326da39f27ef599, 0xf1ed030bf1592d83, 0xf11bc0cef0f87895, 0xf0e438a9f0759284, 0xf0504478f01013db, 0xefe714f2efd27123, 0xefc2b385efadfbc5, 0xeec077ccedf93a25, 0xedbc3a14ed73e89d, 0xed60c3a6ed3cdd83, 0xecb48badec352f1c, 0xec173c06ec172a30, 0xeb155944ea953d30, 0xe9e0d6a0e9d0d48a, 0xe9934158e7f04de3]]
def HTl8 : List ℕ := [fw [0x9a61ac6c99a38514, 0x97590caa9382a7bb, 0x8f83e3ae8b34ae1a, 0x817cdcaf7a19391c, 0x78e512c4773cb0b0, 0x74c9467b743eb083, 0x7412faca738773b9, 0x72d0594672669045, 0x70947e2c7078b7ed, 0x69f735296852cee7, 0x67be81bc62e37ea8, 0x626e6b175fcc81a2, 0x5c12ef8c576a547e, 0x5605cc6a4efef9ce, 0x4e37e4b14b0988ea, 0x4a75b36241183348, 0x3f7289b73d4c9145, 0x38d1f4073416b98d, 0x333ccac02d8157ec, 0x29b0386f27890687, 0x26540be9246743cd, 0x22cbabe41cb56649, 0x1c0b74d71beaf896, 0x1b6b9c051a896bcc, 0x1a0a21a118c1b78a, 0x1821ab14159c84e1, 0x128d4d6d0f5d4590, 0xeb3f55e09ce8410, 0x8a153800812d5ee, 0x5ddd1d50519d199, 0x495071d040d4be2, 0x380065f02970b48], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfff5ea18fc1391d0, 0xf6a59afaf4e150ae, 0xf461cd45f292e177, 0xf25ba42af0759284, 0xefe714f2eb544563, 0xead062ece2b411d8, 0xe0538e91de7c91ab, 0xd9700bd4d790c2c7, 0xd39c5252ce949d44, 0xce1b6a1acae92183, 0xc597a2b7c13f25a0, 0xbac0a321ba3cf867, 0xb83c2c4bb7be085c, 0xb724fe7fb6d3d0e3, 0xb51054afb49f3ce0, 0xb3b97ef4ad80d0a3, 0xad15a35aaac87df3, 0xa81b7fa8a40d39ed, 0xa2ebb4c9a2d6fd09, 0xa065dec79f402b74]]
def NB : ℕ → ℕ
  | 4 => 1
  | 5 => 7
  | 6 => 16
  | 7 => 10
  | 8 => 2
  | _ => 0
def HB : ℕ → ℕ
  | 4 => 0x1abb249
  | 5 => fw [0xf235b1fe, 0xcb9d382a9cf548d8, 0x77d6fffc4e87f970, 0x29dc7e6e0069d985]
  | 6 => fw [0xf1e0a87fe0176e48, 0xd1f6b3c0bf5dbeeb, 0xaf51aa56a1bc8993, 0x9061e3d280942bf0, 0x726998ce6185dbc5, 0x4c1e9dee3ce7129c, 0x2cfdd7681e5e64b6, 0xe48138d00162a49]
  | 7 => fw [0xe7f04de3ce80dbab, 0xb8511a3d99066424, 0x7e5b32786405a27e, 0x4da9671f32cd8da1, 0x1af268db00907db5]
  | 8 => 0x9f402b7402970b48
  | _ => 0
def HT (s b : ℕ) : ℕ :=
  match s with
  | 4 => HTl4.getD b 0
  | 5 => HTl5.getD b 0
  | 6 => HTl6.getD b 0
  | 7 => HTl7.getD b 0
  | 8 => HTl8.getD b 0
  | _ => 0
def PTl4 : List ℕ := [fw [0x2e32, 0x10026325005a3020, 0x83130067213002, 0xa320004423200a23, 0x520004205004b301, 0x235000e634201, 0x2240083214009b, 0x343001d204004b33, 0x10025351006e3430, 0xa7351005635400f, 0xc3400049352002a3, 0x5000cb340000c343, 0x69302003634100, 0xeb35100a431300a2, 0x3210036321003635, 0x10078324006f3120, 0x813410059314000, 0x2240053314004e3, 0x13002a304004b315]]
def PTl5 : List ℕ := [fw [0x12434101ef21501, 0xea215012f3030248, 0x3630069651013231, 0x302f435100653610, 0x15eb030115351035, 0xa324018d35301b73, 0x61027734001b1360, 0x28c33102e930302, 0x7735000b533001bc, 0x331026161401a936, 0x1003f205003a2260, 0x3822602c9240007, 0xf000004632001043, 0x1302763310031301, 0x2a221032831500, 0xca750017236101db, 0x35102bc321011531, 0x402ad36200323030, 0x933410248331016, 0xe361017532103043, 0x15030135301db313, 0xd205000532000, 0xbe314001a2210069, 0x75001c9361016631, 0x3015eb0200aa3130, 0x148360009f35102d, 0x67500248353008c2, 0x62007f7320096314], fw [0x2c020400f520600, 0xf2205005a314010d, 0x330002020401f836, 0x251362036c3600, 0x342361004e205022, 0x131300de20502a52, 0x500d720600fc312, 0x7fb20003520400, 0xc0206000b3120252, 0x75000d4351007235, 0x1017e313017d3230, 0xce361005a312023, 0x233102bb361001f3, 0x25006a352012a202, 0x33231300ba32000, 0x6535100e021400e1, 0x32101a7341008e70, 0x202ec331016c3140, 0x1d03610012215008, 0xe71201cf36002133, 0x3101093020200361, 0x3a4341007f74201, 0x935000f0330007b, 0x2260036341007520, 0x5003235300313510, 0x1f233100f3340014, 0x6331034c36001413, 0x140138360007f651], fw [0x61313002536101, 0x83302025b3210058, 0x20500a9352019935, 0x1025131400a43150, 0xa3352001e36200a, 0x6312013b30300183, 0x620196301008b343, 0x3e323003931300, 0x813230033205013c, 0x2600076342019030, 0x3016f3510261b040, 0x3dc360007536202d, 0x6b23006960100182, 0x500112040063352, 0xad321034c35003, 0xb922000573120066, 0x320023e350004935, 0x1004732400443650, 0x3e3520037315003, 0x5353015e710002f3, 0x3401363510024343, 0x22354002132501, 0x5e75000d4341001a, 0x35400ce351001535, 0x3012735101cf3140, 0xe354001e312000, 0x83650011352037a3, 0x52023e32300b7351], fw [0x1e1313007e34100, 0x2a2200274221013c, 0x354013b33500cb35, 0x2e532102493620, 0xb0302013132301c, 0x1321006135100e13, 0x1301253430059302, 0x11c353008135201, 0x1b35102083210118, 0x34300a8351007935, 0x1011f34103073500, 0x23e3030114354010, 0x9330004931400ca7, 0x5401fc361008e751, 0x8e750010834201, 0x133510101323027b, 0x32102a9313015d36, 0x100fc351007b3300, 0x723520363202009, 0x7205006636002e12, 0x5005b360000f303, 0x3e34200d032503, 0x8c30100da34101f3, 0x33000c935300c536, 0x300c535302617200, 0x7421400c1352006, 0x635000ba34200cb3, 0x3000b335300d6361], fw [0x3131300f120501, 0x1a32101f0342007f, 0x65301de342032e74, 0x15e75101283130, 0x1d1353009e205015, 0xe75401cb31400696, 0x53016a3610168352, 0xc5303030730300, 0x2836000373140220, 0x3140175323002f33, 0x101ac34203213410, 0x1a7342020e314034, 0xc3030138350034c3, 0x40009c205001d313, 0xb340028322501, 0x9735300ca64102ef, 0x35000b4321005e36, 0xe33140252b020, 0xe1314018f35200f, 0x735200e135102f73, 0x31012435101a6214, 0x261750018331200, 0xc13240115361013b, 0x33400b3331024933, 0x20079321013b3630, 0x3e3620167350016, 0x534000f932001383, 0x402e93500302314], fw [0x1b5351028935402, 0x8636501c9312008e, 0xb2400ce31301c935, 0x1007b30500723230, 0xf03600081302003, 0xd313003b31400383, 0x1500663030033334, 0x11a30401ac32100, 0x5b304002e32400dd, 0x3600252740009e36, 0x1000a261021e3230, 0x1c9341025e36500b, 0x43040016324020d3, 0x23008835300d0324, 0x205323000931301, 0x8a33400c23130072, 0x31301d435001be35, 0x1001e324006a3230, 0x1832100ab314006, 0x5313010236000ca6, 0x5300313610091360, 0x21e324006975202, 0x2935101c9313008e, 0xb230212323007a36, 0x2720401383300, 0x2093240175352020, 0x5352007931402527, 0x3000363120032331], fw [0x20, 0xd352017d20400313, 0x4100843240318313, 0x64263007331400, 0xa831401f0323006b, 0x3130118360005c32, 0x4000934101233030, 0x6d36102a635001d, 0xe352010a36001073, 0x6001163140226351]]
def PTl6 : List ℕ := [fw [0x26000007c31400, 0xe6b1201aa20500cb, 0x7610026763007a30, 0x40026762020e7150, 0x250000206760011, 0x335000cb76200257, 0x520025751012f371, 0x8b304009470501, 0x2e3710004341012c, 0x3710188715022534, 0xfd66301163710, 0x19d76001ca365001, 0xc00000dd324001c7, 0x6101fb37000fd760, 0xfa66400bf76201, 0xc8364015a334000f, 0x37100ac370002660, 0x400bf763000c3730, 0xa3720168361011, 0x3303018871601c13, 0x6400bd76200a6370, 0xd4315019a32001, 0x797600154313007b, 0x3300095a4100cbb1, 0x201cb20600cd3140, 0x15233500e666400c, 0xc23200a2361015d3, 0x70017d660017b660], fw [0xbf303009f30301, 0x8860400fd7610026, 0x6640130664001cb4, 0x30228370011b3240, 0x5530300bd76501d, 0x3331001575100bfb, 0x21015637100fa762, 0x15237300c727101, 0xfd35402253700112, 0xb120025660002535, 0x1011533500156040, 0x1c66200b5b2100d, 0x836300f2370000f3, 0x4100913040187360, 0xe6761003b66000, 0xc353000a3520015, 0x66300fa750010a33, 0x400e676200bd7640, 0x11d3610185314018, 0x4323018133401033, 0x3400ca3320187370, 0x1a5303002670301, 0x7332400fc335019f, 0x660002f330020eb4, 0x2008727002683600, 0x11266401e0270011, 0x166400f530300f33, 0x1400f033500ef321], fw [0x68371003b74100, 0xd137001f2303014f, 0x27100e0303001132, 0x1009476000e6b130, 0x65371004a663026, 0x436000df304002f3, 0x70013e3600055350, 0x1ca370013433500, 0x8c3400171351001c, 0x7640130b12005536, 0x3135301313140, 0xbd734005437100b, 0xc715002c20200ca3, 0x710187303019b335, 0x1b622100b5b5001, 0x12761002670200a6, 0x304006c350012933, 0x4002b35301127620, 0x267120111762005, 0x3320002574101d03, 0x4013b6630228303, 0x20c321002620502, 0xc351000325000c3, 0x3040120335003b70, 0x10208353011c3340, 0x4a752004a75100c, 0xb75000a5303011d3, 0x51011e30300f4303], fw [0x1f2304000c32300, 0xa30200bd75000f3, 0x3040065351013322, 0x1024e353014f2410, 0x24b3420112765019, 0x83710106330002e3, 0x7100cb76000d8272, 0x112b13015533401, 0x53335010735000d3, 0x2320054351010431, 0x4013b76100947020, 0x4a7410116361000, 0xb371001c76300a63, 0x60001c74301bf324, 0x23b35200fd76400, 0xc9272007a37101e7, 0x27000bdb02011176, 0x5012136100fa7650, 0x25b51010437100f, 0xdb1200d030401307, 0x6101473350172206, 0x14633400b5b2001, 0x30762006c304004a, 0x653002534100ed31, 0x301b436201263300, 0xab370004520500d, 0x83710186371001cb, 0x41004222500e6765], fw [0x44220004d32001, 0x1274100bc7130089, 0x206013b764010c37, 0x100b5a4001662700, 0x13bb12017bb12010, 0xb30300002200179b, 0x1201323030104351, 0x95663009466301, 0x5c761004b371010c, 0x313015c762024d35, 0x1cb310130b130, 0x172324005230200b, 0xfb030087260011d3, 0x71014b36100fd731, 0x12a313007f35100, 0xa53710125304020e, 0x704019d604007a35, 0x100f827201117450, 0x1c75400bf76000e, 0xd351012a37100753, 0x5100a63030099371, 0x6e20600f535001, 0x7d66300e6741020e, 0x760017b66300a922, 0x1001720401796640, 0x9d270024a360015, 0xcb12000031002222, 0x7000593200068341], fw [0x16531301abb1202, 0x4f760003035400bc, 0xb54002e364019232, 0x1002d36100b57520, 0x1653710031320013, 0xb731002c363002a3, 0x51000f361025d250, 0x15cb13002733501, 0x58313019db230130, 0x7410023364002236, 0x1002135400233400, 0x1c7040021341002, 0x361001f351001e3, 0x130158371001b371, 0x1d364001c34300, 0x25712001b351001a, 0x3410019314001831, 0x3000b37000163250, 0x25d260017b761017, 0x9761001237300133, 0x210012353015d350, 0x16b303009575200, 0x103630094751000e, 0x3410273303000d31, 0x5019f66200083650, 0x73760166323000, 0x6352000235300313, 0x230188b23018b335], fw [0x5a313003133400, 0x583130059340003d, 0x36200bcb52001137, 0x4026000523540, 0x1b57610051352000, 0x3260004f334002b3, 0x3401ef663004d365, 0x4c314002336000, 0x213510051303000c, 0x3030048361002733, 0x400f4360007b3120, 0x1c9323025d240002, 0x5765027336000473, 0x5400243210045373, 0x43361004536300, 0x2e3010042361002b, 0x373001b3130179b1, 0x30268304007b3600, 0x2737301b5b12003, 0xc36401f8370019d7, 0x6200123310012204, 0xec205018732100, 0x3a35401a92410039, 0x3750010205003537, 0x3000f31200353130, 0xd313000c331000, 0xa32300bf75200333, 0x4200323130065301], fw [0x1cb42004f33100, 0x8035101abb13025d, 0x270007f314007e31, 0x50269604004a7650, 0x7c362007d364007, 0xb353010822100313, 0x60007835100af204, 0x77364007632400, 0x45334017b731002b, 0x3300074364000b30, 0x1007235101797410, 0xb361001b341003, 0xe3230026761004f3, 0x730025754005d370, 0x19a304014030300, 0x3d323001c760006a, 0x351006931500bc75, 0x4000f35100273030, 0xc363000a362003, 0x1330003b765008c3, 0x210183320021a205, 0x231702001c76500, 0x613730035334014e, 0x2200062353006a35, 0x2337000043210, 0x5f3130021361001, 0x5765005a363005b3, 0x54017f304017f370], fw [0x89373002565000, 0x7f31300aa352007c, 0x32300a835200a731, 0x400a432400a33140, 0x7a31300a0325006, 0x5360022830400593, 0x6000433410000321, 0x4a754003f35300, 0x4e33000e1371003e, 0x352027335000bd76, 0x25537000983130, 0x6b334007f371006, 0xa313009336200bcb, 0x4200bfb2000fa760, 0x92324011e36000, 0x15706008f315008e, 0x3650059330001f31, 0x4008d31500313630, 0x613340041330008, 0x9335008b35001633, 0x300bc765001b361, 0x1833400fa74001, 0x4035001cc20401f3, 0x331003b754016336, 0x15d30400853510, 0x843620140360002, 0xb363001331400543, 0x1300103340027363], fw [0xcf352005833500, 0x7c352002f35000bc, 0xa6100a7313016b36, 0x7536100442210, 0x963500026706009, 0x4713025d20302643, 0x3006b35301f6304, 0x68351006a34100, 0x97765006536100bc, 0x71401f335100c036, 0x400d137200d12210, 0xa7361010f330009, 0x1313005237200923, 0x2300bc3540044301, 0x5c32100c820600, 0x6135300403010225, 0x330004231401b573, 0x1003f33400433510, 0x3e324003f363003, 0xe362008933400bd3, 0x400231b230095705, 0x54361002832100, 0xb13650108203004f, 0x363003731401b731, 0x3006b36000923720, 0x1ab741003632100a, 0xf35200ae32400323, 0x3500ad32400ac354], fw [0x3f373003e37202, 0x28360010135000f9, 0x3520007231000320, 0x40092362007c3240, 0xf735100f6352018, 0x7350020673400f23, 0x5200f13420091351, 0xef32300ee35100, 0xed364008931300a2, 0x37001fc313024f76, 0x1011431400703010, 0xed3410015705013, 0xe37000e9351006f3, 0x23000b3600026a05, 0x133371009775400, 0xe434100e331500bf, 0x7030051350004026, 0x1026830301fd3700, 0x6b363006a31200d, 0xe34300f134100bcb, 0x43006a36100dd325, 0xb031300bc76400, 0x4027000963600051, 0x360002830401b237, 0x44271007f3610, 0x17e3700040271006, 0x1363020430400d53, 0x64007a36100d2364], fw [0xed361006b37300, 0xaa321006c36000a8, 0x321006a303012332, 0x5006a3710025b120, 0x19d71201bf20500b, 0xf72000bc70500a13, 0x14009f313011e324, 0x166221009f35100, 0xe035000df360017f, 0x3210060321009460, 0x3015d36000fc3130, 0x702610225350001, 0x5b120093324001d3, 0x20111760025d202, 0x1632400b035101, 0x5d30300c33600091, 0x3140091361017726, 0x7027100133240, 0xbf350000f31300b, 0x5765000d314000c3, 0x34000a3240025663, 0xa5351010931400, 0xcb71301083640084, 0x324006c32100b570, 0x3009f34101023510, 0x10034200ff36500c, 0x3350013e34000cb7, 0x6500433710133370], fw [0xd4335004ab1200, 0x7b302004e33100d0, 0x3140228321014a31, 0x4005d32101483520, 0x49323001f370009, 0x137100fd754011e3, 0x230104361017f360, 0x122371002531200, 0x9d22101403520101, 0x3210041331004d32, 0x10189220003d3240, 0xda341003bb12002, 0xa37000be314006a3, 0x600025761013c354, 0x25762023171201, 0xc35100b73010136, 0x31300b6334026031, 0x300fab0200ed3710, 0x2f3400009207003, 0x831200cd351013e3, 0x500034323007c372, 0x3133100bdb4100, 0xb031400e03600027, 0x37000b036100af32, 0x300c632101662600, 0xfc334002b331020, 0xe70501273150026b, 0x2301753600029313], fw [0x7a314001560301, 0x11b51016a3150007, 0x320011e304007632, 0x1016334000257640, 0x14f2510140323011, 0x3360027337000233, 0x300bf7500021313, 0x164361012a36101, 0x87304004a660004a, 0x76100f7321007720, 0x500e660300b03710, 0x742050105371011, 0x1763004a76200683, 0x1300673130025b41, 0x66334008136000, 0x65312015b3650021, 0x3710174205003a36, 0x2013633400032210, 0x523700015b1300b, 0x7261015731500dc3, 0x13012a3510225360, 0x5933100da31300, 0x9f37100bc60300da, 0x35100fc37300fa76, 0x3008e20201513410, 0x5431401db226003, 0xb76100b727101052, 0x40003b762014d354], fw [0x19735100a531301, 0x58361014f26100a1, 0x33400a0324002675, 0x200f9370026c2020, 0x257310191364007, 0x93020095b210094b, 0x120099314001c703, 0xda371011c31401, 0x8d35100157410136, 0x36300bd73001c120, 0x5008b33100d03710, 0x3b764020eb5400b, 0xd740003bb1301193, 0x140118314024f750, 0xfab03011835101, 0x3b750018336400b5, 0xb60013b754018031, 0x3011531500313040, 0x266050083331002, 0xf360008e21200823, 0x1300052700003272, 0x95664017535300, 0x9466402042260015, 0x702010a314017336, 0x20130760004b3610, 0x16f315011e362011, 0xd341000a31401393, 0x210228350013e330], fw [0x273340020e764, 0x194270020e75400, 0xc231301183710003, 0x27000bfb2300a635, 0x1ae31401c92050, 0x7b35000be334006, 0xb3040095b3101ec2, 0x500b5b230140362, 0xcb664020eb5201, 0x3f31302322700015, 0x70100b231400ea20, 0x6013f351003e3140, 0x957620094761015, 0x2363009776100957, 0x6101a03650094762, 0x3d314006c37001, 0x3832402643400136, 0x335013637300ae32, 0x300bf664017f3500, 0x19931400bd663020, 0xe765012d31402696, 0x3017f303012c314]]
def PTl7 : List ℕ := [fw [0x11762001176000, 0x3750003c3700003, 0x3410044205002777, 0x2000c000000b3210, 0x173500022774004, 0x371004333000217, 0x7500036630020380, 0x36120067b6000, 0x1b370001f7750003, 0x6730002280000a00, 0x5a360002b6740, 0x1e764001eb02005, 0x33400066671001b3, 0x800067740001c380, 0x3d704001f77400, 0x3c37100462040066, 0xb300013304002e30, 0x3001a734002a7020, 0xa7060003371001, 0xe506001970400227, 0x72001ee640021772, 0x3000003a20300, 0x1975100037620011, 0x7120003760001ef6, 0x2002438000276750, 0x43370001e403004, 0x3321001ef32002d2, 0x80001e100001ee62], fw [0x2b771002e38000, 0x442800011750005f, 0x6020012b510003b0, 0x1001338000063800, 0xe3700066b50005, 0xf770001a000001b3, 0x3001e101001a712, 0x4d371002777100, 0x59380001ee420011, 0x6630067b30002538, 0x3b1200190000, 0x197620067b50002, 0x3756001267300292, 0x210011673001b360, 0x35202002777600, 0x1ee5300643050020, 0x3700022734000c66, 0x20021745001e1040, 0x4f3800055270000, 0x3761004022100202, 0x820012603004a270, 0x2b772000c67200, 0x23605000b3040003, 0xb51001e730000a70, 0x2000f37000083210, 0x120000022775001, 0x2713001100000527, 0x14000a6730011713], fw [0x1e652000ab4200, 0x67330003d370001f, 0x6730022000002276, 0x2002100000217130, 0x21762001e662002, 0x7702000c712000a7, 0x6100083700011761, 0x1a770000c76000, 0xe380003d702001e, 0xe610017360000a71, 0x30017370002b7410, 0x3a51001ab41000, 0xe35000253040011b, 0x51000c7630019760, 0xc713000230200, 0x1ef520049321005c, 0x221001f762000375, 0x1002a74500033010, 0x1a662001e751001, 0xe7500012706002b6, 0x70000a7140018380, 0xb380003db6000, 0x2e36000153300019, 0x663001a672002b77, 0x5001e10500037130, 0x277560041303001, 0x27700019673000ab, 0x120022712003a270], fw [0x3db70001030200, 0x33120003776002a, 0x7720067350002a60, 0x4004a203000f3040, 0x2a6030003a71002, 0x2b410021b51001f6, 0x700015321000a754, 0xe330001b35000, 0xd382002a7060019, 0x7130051706001b30, 0x400127020052a050, 0x33610027000003, 0xa240000b37000093, 0x5400677020055271, 0x21663002032100, 0xa7700012b120055, 0x2800011b12005528, 0x1000836500216730, 0x73640027612001, 0x2765000636400392, 0x80001ef500019714, 0x17380005336000, 0x1fb410005375001e, 0x7400004375000235, 0x1002370700013640, 0x133500000353002, 0xb712001f663000c7, 0x5100053020006382], fw [0x1a731001ee0100, 0x3b130046a040011, 0x312000f350000d36, 0x1c38200533500, 0x11776004c208001, 0x9754001ef01005d2, 0x71002ab510003351, 0x12b130011b1300, 0x1276100117510003, 0xb610067730000c77, 0x6005d28100253600, 0x11613002a673005, 0xa370003b28200163, 0x540022b510003765, 0xcb32002b66000, 0x15353000c7530018, 0x3820015350001274, 0x10011741000ab430, 0x14353000a764002, 0x53210011a4100113, 0x610067360002b000, 0x27673001036100, 0x2b762000f3610057, 0x2210019b42003525, 0x2771300036130, 0x442210066702000, 0xd364000c743003a2, 0x60000d3400017340], fw [0x1ee40005260500, 0x1231300533700011, 0x3130024220001135, 0x10025305003d7130, 0x3d772002d270004, 0x380002176000197, 0x70000f3210027716, 0x51751001534000, 0x12b530051603002b, 0x7130025370000b30, 0x5001d26000133700, 0x1ef020067760004, 0x1380000a60300127, 0x71001ee310011771, 0x2221000cb1200, 0x1ee5000113410037, 0x206001a776000932, 0x10067750002e3700, 0x1ab12000c773001, 0xa751001977600117, 0x65003a202000ab13, 0x1d353004674500, 0x243210019b43002b, 0xb510025303003622, 0x10043380000a7740, 0xc7650011b61000, 0xd3700011a7100163, 0x80000d3210022660], fw [0x21770002037100, 0x1e501001fb430022, 0x765000a675000522, 0x100277140003b020, 0x1ef410003313002, 0x2670005a34000262, 0x80001f771004a280, 0x64360003526000, 0x1c314001ef600011, 0x371001ef61001d37, 0x1001e103000f3600, 0x2a7050003674001, 0xf765004335000293, 0x20046771003d770, 0x1a312005a38000, 0x1e75400227760021, 0x776003d673003527, 0x21b1300413500, 0x1ab42001d270001, 0xef310003a4100173, 0x210033380000c703, 0x19b13001a77100, 0x3a280001f7760019, 0x774001ee63005275, 0x6001e765001ee600, 0x1fb13001f751001, 0xa76000392700066b, 0x70001a7650035203], fw [0x1e504000128000, 0x466040011b020051, 0x6050008372003b30, 0x2005467000547620, 0x51673000a772001, 0x5370000e32100182, 0x210010221001e401, 0x21313000432100, 0x3d705002c380001e, 0xf64000c3120023b6, 0x30053330001ef530, 0x5d2800012674003, 0x52800011674000b3, 0x30021b530003101, 0x37302001ef5400, 0x1ee5100292050052, 0x772001e4020022b4, 0x377000133600, 0x1ef43000a313000, 0x3b71000377200227, 0x71001ee650003a61, 0x21771002371500, 0xc67400143800027, 0x7700031280000c77, 0x4427000303020, 0x526030046672005, 0x1772001330300237, 0x17003c3800064380], fw [0x46b31006437000, 0x3740001e4040043, 0x360001e102000c77, 0x5000228200127750, 0x362800051714000, 0xd380002e305001ef, 0x30001e6630019772, 0x5a303001733000, 0x653800008380001e, 0xe41000a776000c77, 0x1001ee30001d2800, 0x37221001ee02000, 0x374100533800003b, 0x410054663002ab53, 0x19313000a77100, 0x43800011101002c, 0x2210066b60001831, 0x4006430400117700, 0x5a3500054673001, 0x2772001177200037, 0x75002e304001a673, 0x3b03005220500, 0xe3400041304004a, 0x2600027b63001f70, 0x4004420300153600, 0x673020023603005, 0x2673001967500403, 0x8100037710027774], fw [0xd2200, 0x1a7750011740000, 0xf3800009280001ef, 0x400032280000d350, 0x5f672005271600, 0xf303001f7720041, 0x3600067b02001e76, 0x5d27000153800, 0x1a774001e761002, 0x7603001274500547, 0x14001e4060067770, 0x64303001977100, 0x1e500000b3600022, 0x6730021674006228, 0x41370001ef420, 0x100003b280000, 0xc7410006302000a7, 0x40011612001ef63, 0x1eb01004660200, 0x1c221001d2400043, 0x3400011a61001277, 0x6001177500082810, 0x37120011b03000, 0xe3600006221000a7, 0x51000d3030014370]]
def PTl8 : List ℕ := [fw [0x405000010100, 0x6730000e500000, 0xf340000502000050, 0x500004000000f750, 0xf630000504000, 0xf650000e6000004, 0x10000f530000f74, 0xe760000e6400, 0x5000000f500000, 0xb4100007720000f7, 0x10300007650, 0xf300000e34000, 0xe7300007760000b, 0x2100007520000e30, 0x732000034200, 0xf100000f620000, 0xe720000b20000075, 0x40000f640000e210, 0x5030000e10000, 0x5010000e3200007, 0x6200007420000f72, 0xe520000e4100, 0xe610000b400000, 0xe7400007640000e3, 0x10000e5300004060, 0xf600000f76000, 0xe650000b420000f, 0x3200005060000107], fw [0x6610, 0x6710000e70000, 0xe540000f520000f, 0x610000e420000000, 0x760000010600, 0xf410000f420000, 0x1000000e510000e6, 0x300001050000f540, 0x4020000f21000, 0x7340000e4000007, 0x7500007740000507, 0xe75000040400, 0xf200000f710000, 0x4030000f310000e7, 0x1000010400001020, 0x7700000407000, 0xf510000e200000f, 0x730000e620000f40]]
def PT (s b : ℕ) : ℕ :=
  match s with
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
theorem z_3 : span (Z 3) 0 0 = true := rfl
set_option maxRecDepth 1000000 in
theorem h_4_0_12 : span (Z 4) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_12_12 : span (Z 4) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_24_12 : span (Z 4) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_36_6 : span (Z 4) 6 36 = true := by decide +kernel
theorem j_4_0_24 : span (Z 4) 24 0 = true := @span_join (Z 4) 12 0 12 h_4_0_12 h_4_12_12
theorem j_4_24_18 : span (Z 4) 18 24 = true := @span_join (Z 4) 12 24 6 h_4_24_12 h_4_36_6
theorem j_4_0_42 : span (Z 4) 42 0 = true := @span_join (Z 4) 24 0 18 j_4_0_24 j_4_24_18
theorem z_4 : span (Z 4) 42 0 = true := j_4_0_42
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
theorem h_5_396_9 : span (Z 5) 9 396 = true := by decide +kernel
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
theorem j_5_384_21 : span (Z 5) 21 384 = true := @span_join (Z 5) 12 384 9 h_5_384_12 h_5_396_9
theorem j_5_0_48 : span (Z 5) 48 0 = true := @span_join (Z 5) 24 0 24 j_5_0_24 j_5_24_24
theorem j_5_48_48 : span (Z 5) 48 48 = true := @span_join (Z 5) 24 48 24 j_5_48_24 j_5_72_24
theorem j_5_96_48 : span (Z 5) 48 96 = true := @span_join (Z 5) 24 96 24 j_5_96_24 j_5_120_24
theorem j_5_144_48 : span (Z 5) 48 144 = true := @span_join (Z 5) 24 144 24 j_5_144_24 j_5_168_24
theorem j_5_192_48 : span (Z 5) 48 192 = true := @span_join (Z 5) 24 192 24 j_5_192_24 j_5_216_24
theorem j_5_240_48 : span (Z 5) 48 240 = true := @span_join (Z 5) 24 240 24 j_5_240_24 j_5_264_24
theorem j_5_288_48 : span (Z 5) 48 288 = true := @span_join (Z 5) 24 288 24 j_5_288_24 j_5_312_24
theorem j_5_336_48 : span (Z 5) 48 336 = true := @span_join (Z 5) 24 336 24 j_5_336_24 j_5_360_24
theorem j_5_0_96 : span (Z 5) 96 0 = true := @span_join (Z 5) 48 0 48 j_5_0_48 j_5_48_48
theorem j_5_96_96 : span (Z 5) 96 96 = true := @span_join (Z 5) 48 96 48 j_5_96_48 j_5_144_48
theorem j_5_192_96 : span (Z 5) 96 192 = true := @span_join (Z 5) 48 192 48 j_5_192_48 j_5_240_48
theorem j_5_288_96 : span (Z 5) 96 288 = true := @span_join (Z 5) 48 288 48 j_5_288_48 j_5_336_48
theorem j_5_0_192 : span (Z 5) 192 0 = true := @span_join (Z 5) 96 0 96 j_5_0_96 j_5_96_96
theorem j_5_192_192 : span (Z 5) 192 192 = true := @span_join (Z 5) 96 192 96 j_5_192_96 j_5_288_96
theorem j_5_0_384 : span (Z 5) 384 0 = true := @span_join (Z 5) 192 0 192 j_5_0_192 j_5_192_192
theorem j_5_0_405 : span (Z 5) 405 0 = true := @span_join (Z 5) 384 0 21 j_5_0_384 j_5_384_21
theorem z_5 : span (Z 5) 405 0 = true := j_5_0_405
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
theorem h_6_1008_2 : span (Z 6) 2 1008 = true := by decide +kernel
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
theorem j_6_960_50 : span (Z 6) 50 960 = true := @span_join (Z 6) 48 960 2 j_6_960_48 h_6_1008_2
theorem j_6_0_192 : span (Z 6) 192 0 = true := @span_join (Z 6) 96 0 96 j_6_0_96 j_6_96_96
theorem j_6_192_192 : span (Z 6) 192 192 = true := @span_join (Z 6) 96 192 96 j_6_192_96 j_6_288_96
theorem j_6_384_192 : span (Z 6) 192 384 = true := @span_join (Z 6) 96 384 96 j_6_384_96 j_6_480_96
theorem j_6_576_192 : span (Z 6) 192 576 = true := @span_join (Z 6) 96 576 96 j_6_576_96 j_6_672_96
theorem j_6_768_192 : span (Z 6) 192 768 = true := @span_join (Z 6) 96 768 96 j_6_768_96 j_6_864_96
theorem j_6_0_384 : span (Z 6) 384 0 = true := @span_join (Z 6) 192 0 192 j_6_0_192 j_6_192_192
theorem j_6_384_384 : span (Z 6) 384 384 = true := @span_join (Z 6) 192 384 192 j_6_384_192 j_6_576_192
theorem j_6_768_242 : span (Z 6) 242 768 = true := @span_join (Z 6) 192 768 50 j_6_768_192 j_6_960_50
theorem j_6_0_768 : span (Z 6) 768 0 = true := @span_join (Z 6) 384 0 384 j_6_0_384 j_6_384_384
theorem j_6_0_1010 : span (Z 6) 1010 0 = true := @span_join (Z 6) 768 0 242 j_6_0_768 j_6_768_242
theorem z_6 : span (Z 6) 1010 0 = true := j_6_0_1010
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
theorem h_7_624_8 : span (Z 7) 8 624 = true := by decide +kernel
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
theorem j_7_0_96 : span (Z 7) 96 0 = true := @span_join (Z 7) 48 0 48 j_7_0_48 j_7_48_48
theorem j_7_96_96 : span (Z 7) 96 96 = true := @span_join (Z 7) 48 96 48 j_7_96_48 j_7_144_48
theorem j_7_192_96 : span (Z 7) 96 192 = true := @span_join (Z 7) 48 192 48 j_7_192_48 j_7_240_48
theorem j_7_288_96 : span (Z 7) 96 288 = true := @span_join (Z 7) 48 288 48 j_7_288_48 j_7_336_48
theorem j_7_384_96 : span (Z 7) 96 384 = true := @span_join (Z 7) 48 384 48 j_7_384_48 j_7_432_48
theorem j_7_480_96 : span (Z 7) 96 480 = true := @span_join (Z 7) 48 480 48 j_7_480_48 j_7_528_48
theorem j_7_576_56 : span (Z 7) 56 576 = true := @span_join (Z 7) 48 576 8 j_7_576_48 h_7_624_8
theorem j_7_0_192 : span (Z 7) 192 0 = true := @span_join (Z 7) 96 0 96 j_7_0_96 j_7_96_96
theorem j_7_192_192 : span (Z 7) 192 192 = true := @span_join (Z 7) 96 192 96 j_7_192_96 j_7_288_96
theorem j_7_384_192 : span (Z 7) 192 384 = true := @span_join (Z 7) 96 384 96 j_7_384_96 j_7_480_96
theorem j_7_0_384 : span (Z 7) 384 0 = true := @span_join (Z 7) 192 0 192 j_7_0_192 j_7_192_192
theorem j_7_384_248 : span (Z 7) 248 384 = true := @span_join (Z 7) 192 384 56 j_7_384_192 j_7_576_56
theorem j_7_0_632 : span (Z 7) 632 0 = true := @span_join (Z 7) 384 0 248 j_7_0_384 j_7_384_248
theorem z_7 : span (Z 7) 632 0 = true := j_7_0_632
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
theorem h_8_72_12 : span (Z 8) 12 72 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_8_84_12 : span (Z 8) 12 84 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_8_96_8 : span (Z 8) 8 96 = true := by decide +kernel
theorem j_8_0_24 : span (Z 8) 24 0 = true := @span_join (Z 8) 12 0 12 h_8_0_12 h_8_12_12
theorem j_8_24_24 : span (Z 8) 24 24 = true := @span_join (Z 8) 12 24 12 h_8_24_12 h_8_36_12
theorem j_8_48_24 : span (Z 8) 24 48 = true := @span_join (Z 8) 12 48 12 h_8_48_12 h_8_60_12
theorem j_8_72_24 : span (Z 8) 24 72 = true := @span_join (Z 8) 12 72 12 h_8_72_12 h_8_84_12
theorem j_8_0_48 : span (Z 8) 48 0 = true := @span_join (Z 8) 24 0 24 j_8_0_24 j_8_24_24
theorem j_8_48_48 : span (Z 8) 48 48 = true := @span_join (Z 8) 24 48 24 j_8_48_24 j_8_72_24
theorem j_8_0_96 : span (Z 8) 96 0 = true := @span_join (Z 8) 48 0 48 j_8_0_48 j_8_48_48
theorem j_8_0_104 : span (Z 8) 104 0 = true := @span_join (Z 8) 96 0 8 j_8_0_96 h_8_96_8
theorem z_8 : span (Z 8) 104 0 = true := j_8_0_104
set_option maxRecDepth 1000000 in
theorem h_9_0_1 : span (Z 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z 9) 1 0 = true := h_9_0_1

set_option maxRecDepth 1000000 in
theorem lower : ∀ t : ℕ, HasCircuitSize 8 fT t → 10 ≤ t := by
  refine prove_base 8 110 9 fT rowsT xsT poolT NN NB HB HT PT
    ⟨fun i => (0 : ℕ).testBit i.val, fun i => (4 : ℕ).testBit i.val, by decide +kernel⟩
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

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 16]⟩], 17⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 8 (fun x : Fin 8 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_110546__k10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_110546__k10 : PEqualNP.MetaComplexity.HasCircuitSize 8 (fun x : Fin 8 → Bool => (0xFFFFFEFCFFFFFCFCFFFFFEFCFFFFFCF8FFFFFEFCFFFFFCFCFFFFFEFCFFFFF8F8 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 8 (fun x : Fin 8 → Bool => (0xFFFFFEFCFFFFFCFCFFFFFEFCFFFFFCF8FFFFFEFCFFFFFCFCFFFFFEFCFFFFF8F8 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_110546__k10.upper, PEqualNP.Outside.V_meta_110546__k10.lower⟩
